// RSA implementation from scratch in Go.
// Implements key generation, encryption, decryption, and digital signatures
// using only the standard library (math/big, crypto/rand).
package main

import (
	"crypto/rand"
	"errors"
	"fmt"
	"math/big"
)

// ── Sentinel big.Int values ──────────────────────────────────────────────────

var (
	bigZero = big.NewInt(0)
	bigOne  = big.NewInt(1)
	bigTwo  = big.NewInt(2)
)

// ── Key types ────────────────────────────────────────────────────────────────

// PublicKey holds (n, e): the modulus and public exponent.
type PublicKey struct {
	N *big.Int // n = p × q
	E *big.Int // public exponent, typically 65537
}

// PrivateKey extends PublicKey with the private exponent and CRT parameters.
type PrivateKey struct {
	PublicKey
	D    *big.Int // d ≡ e⁻¹ (mod λ(n))
	P    *big.Int // prime p
	Q    *big.Int // prime q
	Dp   *big.Int // d mod (p−1)  — CRT optimisation
	Dq   *big.Int // d mod (q−1)  — CRT optimisation
	Qinv *big.Int // q⁻¹ mod p    — CRT optimisation
}

// KeyPair bundles both keys.
type KeyPair struct {
	Public  *PublicKey
	Private *PrivateKey
}

// ── Primality: Miller-Rabin ──────────────────────────────────────────────────

// millerRabin runs k rounds of the Miller-Rabin probabilistic primality test.
// A composite passes all k rounds with probability ≤ 4^(-k).
func millerRabin(n *big.Int, k int) bool {
	switch n.Cmp(bigTwo) {
	case -1:
		return false
	case 0:
		return true
	}
	if new(big.Int).And(n, bigOne).Sign() == 0 {
		return false // even and > 2
	}

	// Write n−1 as 2^r · d where d is odd.
	d := new(big.Int).Sub(n, bigOne)
	r := 0
	for new(big.Int).And(d, bigOne).Sign() == 0 {
		d.Rsh(d, 1)
		r++
	}
	nMinus1 := new(big.Int).Sub(n, bigOne)

	for i := 0; i < k; i++ {
		// Pick random witness a ∈ [2, n−2].
		max := new(big.Int).Sub(n, big.NewInt(4))
		a, _ := rand.Int(rand.Reader, max)
		a.Add(a, bigTwo)

		x := new(big.Int).Exp(a, d, n)
		if x.Cmp(bigOne) == 0 || x.Cmp(nMinus1) == 0 {
			continue
		}
		composite := true
		for j := 0; j < r-1; j++ {
			x.Exp(x, bigTwo, n)
			if x.Cmp(nMinus1) == 0 {
				composite = false
				break
			}
		}
		if composite {
			return false
		}
	}
	return true
}

// generatePrime returns a random prime of exactly `bits` bits.
func generatePrime(bits int) (*big.Int, error) {
	for {
		p, err := rand.Int(rand.Reader, new(big.Int).Lsh(bigOne, uint(bits)))
		if err != nil {
			return nil, err
		}
		p.SetBit(p, bits-1, 1) // force MSB so the number is exactly `bits` bits long
		p.SetBit(p, 0, 1)      // force LSB (odd)
		if millerRabin(p, 20) {
			return p, nil
		}
	}
}

// ── Number-theory helpers ────────────────────────────────────────────────────

// gcd returns gcd(a, b) via the iterative Euclidean algorithm.
func gcd(a, b *big.Int) *big.Int {
	a, b = new(big.Int).Set(a), new(big.Int).Set(b)
	for b.Sign() != 0 {
		a, b = b, new(big.Int).Mod(a, b)
	}
	return a
}

// lcm returns lcm(a, b) = a·b / gcd(a,b).
func lcm(a, b *big.Int) *big.Int {
	return new(big.Int).Div(new(big.Int).Mul(a, b), gcd(a, b))
}

// extGCD returns (g, x, y) such that a·x + b·y = g = gcd(a, b).
func extGCD(a, b *big.Int) (g, x, y *big.Int) {
	if b.Sign() == 0 {
		return new(big.Int).Set(a), new(big.Int).SetInt64(1), new(big.Int).SetInt64(0)
	}
	g, x1, y1 := extGCD(b, new(big.Int).Mod(a, b))
	x = new(big.Int).Set(y1)
	y = new(big.Int).Sub(x1, new(big.Int).Mul(new(big.Int).Quo(a, b), y1))
	return g, x, y
}

// modInverse returns a⁻¹ mod m using the extended Euclidean algorithm.
// Returns an error when gcd(a, m) ≠ 1.
func modInverse(a, m *big.Int) (*big.Int, error) {
	g, x, _ := extGCD(new(big.Int).Mod(a, m), m)
	if g.Cmp(bigOne) != 0 {
		return nil, errors.New("modular inverse does not exist: inputs are not coprime")
	}
	result := new(big.Int).Mod(x, m)
	if result.Sign() < 0 {
		result.Add(result, m)
	}
	return result, nil
}

// modExp computes base^exp mod m using the square-and-multiply algorithm.
// This is O(log exp) multiplications.
func modExp(base, exp, mod *big.Int) *big.Int {
	result := new(big.Int).SetInt64(1)
	base = new(big.Int).Mod(base, mod)
	exp = new(big.Int).Set(exp)

	for exp.Sign() > 0 {
		if new(big.Int).And(exp, bigOne).Sign() != 0 { // if lowest bit is set
			result.Mul(result, base)
			result.Mod(result, mod)
		}
		exp.Rsh(exp, 1)         // exp >>= 1
		base.Mul(base, base)    // base = base²
		base.Mod(base, mod)
	}
	return result
}

// ── Key generation ───────────────────────────────────────────────────────────

// GenerateKeyPair produces an RSA key pair with `bits`-bit modulus.
// It uses Carmichael's totient λ(n) = lcm(p−1, q−1) for the private exponent.
func GenerateKeyPair(bits int) (*KeyPair, error) {
	if bits < 512 {
		return nil, errors.New("key size must be at least 512 bits")
	}

	var p, q *big.Int
	var err error

	// Generate two distinct primes of half the target bit length.
	for {
		p, err = generatePrime(bits / 2)
		if err != nil {
			return nil, fmt.Errorf("prime p generation failed: %w", err)
		}
		q, err = generatePrime(bits / 2)
		if err != nil {
			return nil, fmt.Errorf("prime q generation failed: %w", err)
		}
		if p.Cmp(q) != 0 {
			break
		}
	}

	// n = p · q  (the RSA modulus)
	n := new(big.Int).Mul(p, q)

	// λ(n) = lcm(p−1, q−1)  (Carmichael's totient)
	p1 := new(big.Int).Sub(p, bigOne)
	q1 := new(big.Int).Sub(q, bigOne)
	lambda := lcm(p1, q1)

	// Public exponent e = 65537 = 2¹⁶ + 1  (Fermat prime F₄).
	// Its binary representation 10000000000000001 has only two 1-bits,
	// making modular exponentiation fast.
	e := big.NewInt(65537)

	if gcd(e, lambda).Cmp(bigOne) != 0 {
		return nil, errors.New("gcd(e, λ(n)) ≠ 1; try different primes")
	}

	// d ≡ e⁻¹ (mod λ(n))
	d, err := modInverse(e, lambda)
	if err != nil {
		return nil, fmt.Errorf("failed to compute private exponent: %w", err)
	}

	// CRT parameters speed up private-key operations by ~4×.
	dp, _ := modInverse(e, p1) // dp = d mod (p−1)
	dq, _ := modInverse(e, q1) // dq = d mod (q−1)
	qInv, _ := modInverse(q, p) // qInv = q⁻¹ mod p

	pub := &PublicKey{N: n, E: e}
	priv := &PrivateKey{
		PublicKey: *pub,
		D:         d,
		P:         p,
		Q:         q,
		Dp:        dp,
		Dq:        dq,
		Qinv:      qInv,
	}
	return &KeyPair{Public: pub, Private: priv}, nil
}

// ── Core RSA operations ──────────────────────────────────────────────────────

// Encrypt computes ciphertext c = m^e mod n.
// The plaintext m must be in [0, n−1].
func Encrypt(pub *PublicKey, m *big.Int) (*big.Int, error) {
	if m.Sign() < 0 || m.Cmp(pub.N) >= 0 {
		return nil, errors.New("plaintext out of range [0, n−1]")
	}
	return modExp(m, pub.E, pub.N), nil
}

// Decrypt recovers plaintext using the Chinese Remainder Theorem, which is
// roughly 4× faster than naive m = c^d mod n.
//
// CRT steps:
//   m_p = c^dp mod p
//   m_q = c^dq mod q
//   h   = qInv · (m_p − m_q) mod p
//   m   = m_q + h · q
func Decrypt(priv *PrivateKey, c *big.Int) (*big.Int, error) {
	if c.Sign() < 0 || c.Cmp(priv.N) >= 0 {
		return nil, errors.New("ciphertext out of range [0, n−1]")
	}

	mp := modExp(c, priv.Dp, priv.P)
	mq := modExp(c, priv.Dq, priv.Q)

	h := new(big.Int).Sub(mp, mq)
	h.Mul(h, priv.Qinv)
	h.Mod(h, priv.P)
	if h.Sign() < 0 {
		h.Add(h, priv.P)
	}

	m := new(big.Int).Mul(h, priv.Q)
	m.Add(m, mq)
	return m, nil
}

// DecryptNaive computes m = c^d mod n directly, without CRT.
// Included for demonstration; Decrypt() should be preferred.
func DecryptNaive(priv *PrivateKey, c *big.Int) (*big.Int, error) {
	if c.Sign() < 0 || c.Cmp(priv.N) >= 0 {
		return nil, errors.New("ciphertext out of range [0, n−1]")
	}
	return modExp(c, priv.D, priv.N), nil
}

// Sign produces a digital signature s = m^d mod n.
// In practice m would be the hash of a document.
func Sign(priv *PrivateKey, m *big.Int) (*big.Int, error) {
	return Decrypt(priv, m)
}

// Verify recovers the original value from a signature: v = s^e mod n.
// If v equals the expected message/hash the signature is valid.
func Verify(pub *PublicKey, sig *big.Int) (*big.Int, error) {
	return Encrypt(pub, sig)
}

// ── Byte-level helpers ───────────────────────────────────────────────────────

// EncryptBytes converts data to a big.Int and encrypts it.
// The message must be smaller than n, so this is only suitable for short
// payloads (e.g., symmetric-key wrapping, not arbitrary-length data).
func EncryptBytes(pub *PublicKey, data []byte) (*big.Int, error) {
	m := new(big.Int).SetBytes(data)
	return Encrypt(pub, m)
}

// DecryptToBytes decrypts and returns the plaintext bytes.
func DecryptToBytes(priv *PrivateKey, c *big.Int) ([]byte, error) {
	m, err := Decrypt(priv, c)
	if err != nil {
		return nil, err
	}
	return m.Bytes(), nil
}

// ── Demo helpers ─────────────────────────────────────────────────────────────

func printBanner() {
	fmt.Println("┌──────────────────────────────────────────┐")
	fmt.Println("│      RSA from Scratch — Go Demo          │")
	fmt.Println("│  Implements: keygen · enc · dec · sign   │")
	fmt.Println("└──────────────────────────────────────────┘")
	fmt.Println()
}

func textbookDemo() {
	fmt.Println("━━━ Textbook Example (p=61, q=53) ━━━")

	p := big.NewInt(61)
	q := big.NewInt(53)
	n := new(big.Int).Mul(p, q) // 3233

	p1 := new(big.Int).Sub(p, bigOne) // 60
	q1 := new(big.Int).Sub(q, bigOne) // 52
	phi := new(big.Int).Mul(p1, q1)   // φ(n) = 3120
	lambda := lcm(p1, q1)             // λ(n) = 780

	e := big.NewInt(17)
	d, _ := modInverse(e, lambda) // d = 413

	fmt.Printf("  Step 1 — Choose primes:   p = %v, q = %v\n", p, q)
	fmt.Printf("  Step 2 — Modulus:         n = p × q = %v\n", n)
	fmt.Printf("  Step 3 — Euler's totient: φ(n) = (p−1)(q−1) = %v\n", phi)
	fmt.Printf("  Step 3'— Carmichael:      λ(n) = lcm(p−1, q−1) = %v\n", lambda)
	fmt.Printf("  Step 4 — Public exp:      e = %v\n", e)
	fmt.Printf("  Step 5 — Private exp:     d = e⁻¹ mod λ(n) = %v\n", d)
	fmt.Printf("  Public key:  (n=%v, e=%v)\n", n, e)
	fmt.Printf("  Private key: (n=%v, d=%v)\n\n", n, d)

	pub := &PublicKey{N: n, E: e}
	priv := &PrivateKey{PublicKey: *pub, D: d, P: p, Q: q,
		Dp: new(big.Int), Dq: new(big.Int), Qinv: new(big.Int)}
	// Use CRT fields as zero (fallback to naive for this demo).
	dp, _ := modInverse(e, p1)
	dq, _ := modInverse(e, q1)
	qInv, _ := modInverse(q, p)
	priv.Dp, priv.Dq, priv.Qinv = dp, dq, qInv

	m := big.NewInt(65) // ASCII 'A'
	fmt.Printf("  Plaintext m = %v  (ASCII 'A')\n", m)

	c, _ := Encrypt(pub, m)
	fmt.Printf("  Encrypt:  c = m^e mod n = %v^%v mod %v = %v\n", m, e, n, c)

	dec, _ := Decrypt(priv, c)
	fmt.Printf("  Decrypt:  m = c^d mod n = %v^%v mod %v = %v\n", c, d, n, dec)
	fmt.Printf("  ✓ Correct: %v\n", m.Cmp(dec) == 0)
}

func realDemo() {
	fmt.Println("━━━ Real RSA-2048 ━━━")
	fmt.Print("  Generating 2048-bit key pair ... ")

	kp, err := GenerateKeyPair(2048)
	if err != nil {
		fmt.Printf("FAILED: %v\n", err)
		return
	}
	fmt.Println("done")
	fmt.Printf("  Modulus bit-length: %d\n", kp.Public.N.BitLen())
	fmt.Printf("  Public exponent  e: %v\n", kp.Public.E)

	message := []byte("Hello, RSA!")
	fmt.Printf("\n  Plaintext:  %q\n", message)

	c, err := EncryptBytes(kp.Public, message)
	if err != nil {
		fmt.Printf("  Encryption failed: %v\n", err)
		return
	}
	// Show first 8 bytes of ciphertext.
	cb := c.Bytes()
	preview := cb
	if len(preview) > 8 {
		preview = cb[:8]
	}
	fmt.Printf("  Ciphertext: 0x%x... (%d bytes)\n", preview, len(cb))

	dec, err := DecryptToBytes(kp.Private, c)
	if err != nil {
		fmt.Printf("  Decryption failed: %v\n", err)
		return
	}
	fmt.Printf("  Decrypted:  %q\n", dec)
	fmt.Printf("  ✓ Correct:  %v\n", string(dec) == string(message))
}

func signatureDemo() {
	fmt.Println("━━━ Digital Signatures (RSA-1024) ━━━")
	fmt.Print("  Generating 1024-bit key pair ... ")

	kp, err := GenerateKeyPair(1024)
	if err != nil {
		fmt.Printf("FAILED: %v\n", err)
		return
	}
	fmt.Println("done")

	// In production you would hash the document with SHA-256 etc.
	// Here we use a fixed value to keep output deterministic.
	docHash, _ := new(big.Int).SetString("deadbeef0123456789abcdef", 16)
	fmt.Printf("\n  Document hash: 0x%x\n", docHash)

	sig, err := Sign(kp.Private, docHash)
	if err != nil {
		fmt.Printf("  Signing failed: %v\n", err)
		return
	}
	sigBytes := sig.Bytes()
	fmt.Printf("  Signature:     0x%x... (%d bytes)\n", sigBytes[:8], len(sigBytes))

	recovered, err := Verify(kp.Public, sig)
	if err != nil {
		fmt.Printf("  Verification failed: %v\n", err)
		return
	}
	fmt.Printf("  Recovered:     0x%x\n", recovered)
	fmt.Printf("  ✓ Valid:       %v\n", docHash.Cmp(recovered) == 0)
}

// ── Entry point ──────────────────────────────────────────────────────────────

func main() {
	printBanner()
	textbookDemo()
	fmt.Println()
	realDemo()
	fmt.Println()
	signatureDemo()
}
