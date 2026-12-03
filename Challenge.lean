module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section

namespace OeisA277860

/-- The binomial product `C(4k, 2k+1) * C(2k, k)`. -/
def t (k : ℕ) : ℕ := Nat.choose (4 * k) (2 * k + 1) * Nat.choose (2 * k) k

/-- The sequence `A277860(n) = sum_{k=0}^{n-1} C(4k, 2k+1) * C(2k, k) * 48^(n-1-k)`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, t k * 48 ^ (n - 1 - k)

/-- The rational partial sum `sum_{k=0}^{m-1} C(4k, 2k+1) * C(2k, k) / 48^k`. -/
def S (m : ℕ) : ℚ := ∑ k ∈ Finset.range m, (t k : ℚ) / 48 ^ k

/-- Rational congruence modulo `p^e`: `x - y = p^e * u / v` with `p` not dividing `v`. -/
def QCong (x y : ℚ) (p e : ℕ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x - y = (p : ℚ) ^ e * u / v

/-- First conjunct of Sun's conjecture: for every prime `p > 3` and positive integer `n`,
`(S(pn) - (p/3) S(n)) * 48^n / ((pn)^2 C(4n, 2n) C(2n, n)) == (5/3) B_{p-2}(1/3) (mod p)`. -/
theorem oeis_a277860_series (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) (hn : 0 < n) :
    QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n /
        (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ)))
      (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  sorry

/-- Second conjunct of Sun's conjecture: for every prime `p > 3`,
`a(p) == (5/12) p^2 B_{p-2}(1/3) (mod p^3)`. -/
theorem oeis_a277860_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : QCong (a p : ℚ)
      (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 := by
  sorry

/-- Zhi-Wei Sun's full supercongruence conjecture for OEIS A277860. -/
theorem oeis_a277860 : (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 0 < n →
      QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n /
          (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ)))
        (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → QCong (a p : ℚ)
        (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3) := by
  sorry

end OeisA277860

end
