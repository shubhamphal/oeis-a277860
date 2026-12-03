module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Supercongruences for OEIS A277860 (Zhi-Wei Sun's Conjecture 17)

For `k : ℕ`, let `t(k) = C(4k, 2k+1) * C(2k, k)`, and for `n : ℕ` define the sequence
`a(n) = sum_{k=0}^{n-1} t(k) * 48^(n-1-k)` (OEIS A277860, proposed by Zhi-Wei Sun on
November 2, 2016) and the normalized partial sums `S(m) = sum_{k=0}^{m-1} t(k) / 48^k` in `ℚ`.

We prove both conjectures stated in OEIS A277860 (Conjecture 17 of Zhi-Wei Sun, 2019; open
equation (1.3) of Chen Wang and Zhi-Wei Sun, 2022):
1. For every prime `p > 3` and every integer `n > 0`,
   `(S(p*n) - (p/3) * S(n)) * 48^n / ((p*n)^2 * C(4n, 2n) * C(2n, n)) == (5/3) * B_{p-2}(1/3)`
   modulo `p`, where `(p/3)` is the Legendre symbol and `B_{p-2}` is the Bernoulli polynomial.
2. For every prime `p > 3`, `a(p) == (5/12) * p^2 * B_{p-2}(1/3)` modulo `p^3`.
-/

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

open Finset
open Polynomial hiding bernoulli sum_bernoulli

-- Section 1: p-local rational congruences, Legendre symbol, and harmonic sums

private def PInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = (u : ℚ) / v

private lemma iPr {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
private lemma ndM {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ a * b := fun h => ((iPr hp).dvd_or_dvd h).elim ha hb
private lemma ndP {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (n : ℕ) :
    ¬ (p : ℤ) ∣ a ^ n := mt (iPr hp).dvd_of_dvd_pow ha
private lemma ndS {p : ℕ} {m : ℤ} (hm0 : 0 < m) (hmp : m < (p : ℤ)) : ¬ (p : ℤ) ∣ m :=
  fun h => absurd (Int.le_of_dvd hm0 h) (by omega)
private lemma nd2 {p : ℕ} (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 2 := ndS (by omega) (by omega)
private lemma nd3 {p : ℕ} (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 3 := ndS (by omega) (by omega)
private lemma nd6 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 6 := ndM hp (nd2 hp3) (nd3 hp3)
private lemma v_ne_zero {p : ℕ} {v : ℤ} (hv : ¬ (p : ℤ) ∣ v) : (v : ℚ) ≠ 0 :=
  fun h => hv (Int.cast_eq_zero.mp h ▸ dvd_zero _)

private lemma pZ {p : ℕ} (hp : p.Prime) (m : ℤ) : PInt p (m : ℚ) :=
  ⟨m, 1, (iPr hp).not_dvd_one, by simp⟩
private lemma pN {p : ℕ} (hp : p.Prime) (m : ℕ) : PInt p (m : ℚ) := by simpa using pZ hp m
private lemma p0 {p : ℕ} (hp : p.Prime) : PInt p 0 := by simpa using pZ hp 0
private lemma p1 {p : ℕ} (hp : p.Prime) : PInt p 1 := by simpa using pZ hp 1
private lemma pNg {p : ℕ} {x : ℚ} (hx : PInt p x) : PInt p (-x) := by
  rcases hx with ⟨u, v, hv, rfl⟩; exact ⟨-u, v, hv, by push_cast; ring⟩
private lemma pAd {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x + y) := by
  rcases hx, hy with ⟨⟨u, v, hv, rfl⟩, ⟨a, b, hb, rfl⟩⟩
  have := v_ne_zero hv; have := v_ne_zero hb
  exact ⟨u * b + a * v, v * b, ndM hp hv hb, by push_cast; field_simp⟩
private lemma pSb {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x - y) := sub_eq_add_neg x y ▸ pAd hp hx (pNg hy)
private lemma pMl {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (x * y) := by
  rcases hx, hy with ⟨⟨u, v, hv, rfl⟩, ⟨a, b, hb, rfl⟩⟩
  exact ⟨u * a, v * b, ndM hp hv hb, by push_cast; ring⟩

private def pRg (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := PInt p; mul_mem' := pMl hp; one_mem' := p1 hp
  add_mem' := pAd hp; zero_mem' := p0 hp; neg_mem' := pNg

private lemma pPw {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (n : ℕ) : PInt p (x ^ n) :=
  (pRg p hp).pow_mem hx n
private lemma pIv {p : ℕ} {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : PInt p (m : ℚ)⁻¹ :=
  ⟨1, m, hm, (one_div _).symm⟩
private lemma pIn {p : ℕ} {m : ℕ} (hm : ¬ p ∣ m) : PInt p (m : ℚ)⁻¹ := by
  simpa using pIv (p := p) (m := m) fun h => hm (Int.ofNat_dvd.mp h)
private lemma pIl {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) : PInt p (k : ℚ)⁻¹ :=
  pIn fun h => absurd (Nat.le_of_dvd hk0 h) hkp.not_ge
private lemma pI2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) : PInt p ((k : ℚ) ^ 2)⁻¹ :=
  inv_pow (k : ℚ) 2 ▸ pPw hp (pIl hk0 hkp) 2
private lemma pDv {p : ℕ} (hp : p.Prime) {x : ℚ} {m : ℤ} (hx : PInt p x) (hm : ¬ (p : ℤ) ∣ m) :
    PInt p (x / (m : ℚ)) := div_eq_mul_inv x (m : ℚ) ▸ pMl hp hx (pIv hm)
private lemma p2i {p : ℕ} (hp3 : 3 < p) : PInt p (1 / 2) := by simpa using pIv (nd2 hp3)
private lemma p3i {p : ℕ} (hp3 : 3 < p) : PInt p (1 / 3) := by simpa using pIv (nd3 hp3)
private lemma pSm {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PInt p (f i)) : PInt p (∑ i ∈ s, f i) := sum_mem (S := pRg p hp) hf
private lemma pPr {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PInt p (f i)) : PInt p (∏ i ∈ s, f i) := prod_mem (S := pRg p hp) hf

private lemma qcP {x y : ℚ} {p e : ℕ} :
    QCong x y p e ↔ ∃ z : ℚ, PInt p z ∧ x - y = (p : ℚ) ^ e * z :=
  ⟨fun ⟨u, v, hv, h⟩ => ⟨u / v, ⟨u, v, hv, rfl⟩, by rw [h, mul_div_assoc]⟩,
   fun ⟨_, ⟨u, v, hv, rfl⟩, h⟩ => ⟨u, v, hv, by rw [h, mul_div_assoc]⟩⟩
private lemma qcO {p e : ℕ} {x y w : ℚ} (hw : PInt p w) (h : x - y = (p : ℚ) ^ e * w) :
    QCong x y p e := qcP.mpr ⟨w, hw, h⟩
private lemma qcZ {x : ℚ} {p : ℕ} : QCong x 0 p 0 ↔ PInt p x := by simp [QCong, PInt]
private lemma qcR {p e : ℕ} (hp : p.Prime) (x : ℚ) : QCong x x p e := qcO (p0 hp) (by simp)
private lemma qcE {p e : ℕ} (hp : p.Prime) {x y : ℚ} (h : x = y) : QCong x y p e := h ▸ qcR hp x
private lemma qcW {p e : ℕ} {x y x' y' : ℚ} (h : QCong x' y' p e) (hx : x = x') (hy : y = y') :
    QCong x y p e := hx ▸ hy ▸ h
private lemma qcS {x y : ℚ} {p e : ℕ} (h : QCong x y p e) : QCong y x p e := by
  rcases qcP.mp h with ⟨w, hw, h⟩; exact qcO (pNg hw) (by linarith)
private lemma qcT {p e : ℕ} (hp : p.Prime) {x y z : ℚ} (h₁ : QCong x y p e) (h₂ : QCong y z p e) :
    QCong x z p e := by
  rcases qcP.mp h₁, qcP.mp h₂ with ⟨⟨a, ha, e₁⟩, ⟨b, hb, e₂⟩⟩
  exact qcO (pAd hp ha hb) (by linear_combination e₁ + e₂)
private lemma qcM {p e₁ e₂ : ℕ} (hp : p.Prime) (he : e₁ ≤ e₂) {x y : ℚ} (h : QCong x y p e₂) :
    QCong x y p e₁ := by
  rcases qcP.mp h with ⟨w, hw, h⟩; exact qcO (pMl hp (pPw hp (pN hp p) (e₂ - e₁)) hw)
    (by rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_of_le he])
private lemma qcA {p e : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : QCong x₁ y₁ p e) (h₂ : QCong x₂ y₂ p e) : QCong (x₁ + x₂) (y₁ + y₂) p e := by
  rcases qcP.mp h₁, qcP.mp h₂ with ⟨⟨a, ha, e₁⟩, ⟨b, hb, e₂⟩⟩
  exact qcO (pAd hp ha hb) (by linear_combination e₁ + e₂)
private lemma qcNg {x y : ℚ} {p e : ℕ} (h : QCong x y p e) : QCong (-x) (-y) p e := by
  rcases qcP.mp h with ⟨w, hw, h⟩; exact qcO (pNg hw) (by linarith)
private lemma qcB {p e : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : QCong x₁ y₁ p e) (h₂ : QCong x₂ y₂ p e) : QCong (x₁ - x₂) (y₁ - y₂) p e := by
  simpa only [sub_eq_add_neg] using qcA hp h₁ (qcNg h₂)
private lemma qcL {p e : ℕ} (hp : p.Prime) {c x y : ℚ} (hc : PInt p c) (h : QCong x y p e) :
    QCong (c * x) (c * y) p e := by
  rcases qcP.mp h with ⟨w, hw, h⟩; exact qcO (pMl hp hc hw) (by linear_combination c * h)
private lemma qcRt {p e : ℕ} (hp : p.Prime) {c x y : ℚ} (hc : PInt p c) (h : QCong x y p e) :
    QCong (x * c) (y * c) p e := by simpa only [mul_comm] using qcL hp hc h
private lemma qcMl {p e : ℕ} (hp : p.Prime) {x₁ y₁ x₂ y₂ : ℚ} (hx₁ : PInt p x₁) (hy₂ : PInt p y₂)
    (h₁ : QCong x₁ y₁ p e) (h₂ : QCong x₂ y₂ p e) : QCong (x₁ * x₂) (y₁ * y₂) p e :=
  qcT hp (qcL hp hx₁ h₂) (qcRt hp hy₂ h₁)
private lemma qcPp {p e d : ℕ} {x y : ℚ} (h : QCong x y p e) :
    QCong ((p : ℚ) ^ d * x) ((p : ℚ) ^ d * y) p (d + e) := by
  rcases qcP.mp h with ⟨w, hw, h⟩
  exact qcO hw (by rw [pow_add]; linear_combination (p : ℚ) ^ d * h)
private lemma qcMp {p e : ℕ} {x y : ℚ} (h : QCong x y p e) :
    QCong ((p : ℚ) * x) ((p : ℚ) * y) p (e + 1) := by
  simpa only [Nat.add_comm, pow_one] using qcPp (d := 1) h
private lemma qcCp {p e d : ℕ} (hp : p.Prime) {x y : ℚ}
    (h : QCong ((p : ℚ) ^ d * x) ((p : ℚ) ^ d * y) p (d + e)) : QCong x y p e := by
  rcases qcP.mp h with ⟨w, hw, h⟩
  refine qcO hw (mul_left_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne_zero)) ?_)
  rw [← mul_assoc, ← pow_add, ← h, mul_sub]
private lemma qcC1 {p e : ℕ} (hp : p.Prime) {x y : ℚ}
    (h : QCong ((p : ℚ) * x) ((p : ℚ) * y) p (e + 1)) : QCong x y p e :=
  qcCp (d := 1) hp (by simpa only [Nat.add_comm, pow_one] using h)
private lemma qc12 {p : ℕ} (hp : p.Prime) {x y w : ℚ} (hw : PInt p w)
    (h : QCong x (y + p * w) p 2) : QCong x y p 1 :=
  qcT hp (qcM hp (by omega) h) (qcO hw (by ring))
private lemma qcong_sq_of_qcong {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PInt p x) (hy : PInt p y) (h : QCong x y p 1) : QCong (x ^ 2) (y ^ 2) p 1 := by
  simpa only [sq] using qcMl hp hx hy h h
private lemma qcSm {p e : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (h : ∀ i ∈ s, QCong (f i) (g i) p e) : QCong (∑ i ∈ s, f i) (∑ i ∈ s, g i) p e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact qcR hp 0
  | insert a s ha ih =>
    simpa [ha] using qcA hp (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))
private lemma pQc {p e : ℕ} (hp : p.Prime) {x y : ℚ} (hy : PInt p y) (h : QCong x y p e) :
    PInt p x := by
  rcases qcP.mp h with ⟨w, hw, h⟩
  exact (show y + p ^ e * w = x by linarith) ▸ pAd hp hy (pMl hp (pPw hp (pN hp p) e) hw)

private lemma pI1p {p : ℕ} {x : ℚ} (hx : PInt p x) :
    PInt p (1 + p * x)⁻¹ ∧ 1 + (p : ℚ) * x ≠ 0 := by
  rcases hx with ⟨u, v, hv, rfl⟩
  have hd : ¬ (p : ℤ) ∣ v + p * u := fun h => hv ((dvd_add_left (dvd_mul_right _ u)).mp h)
  have e : 1 + (p : ℚ) * (u / v) = (v + p * u : ℤ) / (v : ℚ) := by
    have := v_ne_zero hv; push_cast; field_simp
  exact ⟨⟨v, v + p * u, hd, by rw [e, inv_div]⟩, e ▸ div_ne_zero (v_ne_zero hd) (v_ne_zero hv)⟩

private lemma qcong_inv_one_add_p {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) :
    QCong (1 + (p : ℚ) * x)⁻¹ (1 - (p : ℚ) * x) p 2 := by
  obtain ⟨hi, h0⟩ := pI1p hx; exact qcO (pMl hp (pPw hp hx 2) hi) (by field_simp; ring)

private lemma qcong_inv_one_add_p_cube {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PInt p x) (hy : PInt p y) :
    QCong (1 + (p : ℚ) * x + (p : ℚ) ^ 2 * y)⁻¹
      (1 - (p : ℚ) * x + (p : ℚ) ^ 2 * (x ^ 2 - y)) p 3 := by
  obtain ⟨hi, h0⟩ := pI1p (pAd hp hx (pMl hp (pN hp p) hy))
  rw [show 1 + (p : ℚ) * (x + p * y) = 1 + p * x + p ^ 2 * y by ring] at hi h0
  let R := pRg p hp
  have hw : -x ^ 3 + 2 * x * y - p * y * (x ^ 2 - y) ∈ R :=
    R.sub_mem (R.add_mem (R.neg_mem (R.pow_mem hx 3)) (R.mul_mem (R.mul_mem (pN hp 2) hx) hy))
      (R.mul_mem (R.mul_mem (pN hp p) hy) (R.sub_mem (R.pow_mem hx 2) hy))
  exact qcO (pMl hp hw hi) (by field_simp; ring)

private lemma qcong_geom_sub_mod_p2 {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk0 : 0 < k) (hkp : k < p) (a : ℤ) :
    QCong (((a : ℚ) * p - k)⁻¹) (-(k : ℚ)⁻¹ - (a : ℚ) * p * ((k : ℚ) ^ 2)⁻¹) p 2 := by
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  refine qcW (qcL hp (pNg (pIl hk0 hkp))
    (qcong_inv_one_add_p hp (pMl hp (pNg (pZ hp a)) (pIl hk0 hkp)))) ?_ (by field_simp; ring)
  rw [← inv_neg, ← mul_inv]; congr 1; field_simp; ring

private lemma qcong_geom_add_mod_p2 {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk0 : 0 < k) (hkp : k < p) (a : ℤ) :
    QCong (((a : ℚ) * p + k)⁻¹) ((k : ℚ)⁻¹ - (a : ℚ) * p * ((k : ℚ) ^ 2)⁻¹) p 2 :=
  qcW (qcNg (qcong_geom_sub_mod_p2 hp hk0 hkp (-a)))
    (by push_cast; rw [← inv_neg]; congr 1; ring) (by push_cast; ring)

private lemma qsi1 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    QCong ((p - k : ℕ) : ℚ)⁻¹ (-(k : ℚ)⁻¹) p 1 :=
  qc12 hp (pNg (pI2 hp hk0 hkp)) (qcW (qcong_geom_sub_mod_p2 hp hk0 hkp 1)
    (by rw [Nat.cast_sub hkp.le]; ring) (by ring))

private lemma qsi2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    QCong (((p - k : ℕ) : ℚ) ^ 2)⁻¹ ((k : ℚ) ^ 2)⁻¹ p 1 := by
  simpa [inv_pow] using qcong_sq_of_qcong hp (pIl (by omega) (by omega)) (pNg (pIl hk0 hkp))
    (qsi1 hp hk0 hkp)

private lemma prod_one_add_p_mod_p2 {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (c : ι → ℚ) (hc : ∀ i ∈ s, PInt p (c i)) :
    QCong (∏ i ∈ s, (1 + (p : ℚ) * c i)) (1 + (p : ℚ) * ∑ i ∈ s, c i) p 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qcR hp 1
  | insert a s ha ih =>
    have hca := hc a (mem_insert_self a s); have hcs := fun i hi => hc i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha]
    exact qcT hp (qcL hp (pAd hp (p1 hp) (pMl hp (pN hp p) hca)) (ih hcs))
      (qcO (pMl hp hca (pSm hp s c hcs)) (by ring))

private lemma prod_one_add_p_mod_p3 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {ι : Type*}
    (s : Finset ι) (c : ι → ℚ) (hc : ∀ i ∈ s, PInt p (c i)) :
    QCong (∏ i ∈ s, (1 + (p : ℚ) * c i))
      (1 + (p : ℚ) * (∑ i ∈ s, c i) +
        (p : ℚ) ^ 2 / 2 * ((∑ i ∈ s, c i) ^ 2 - ∑ i ∈ s, c i ^ 2)) p 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qcR hp 1
  | insert a s ha ih =>
    have hca := hc a (mem_insert_self a s); have hcs := fun i hi => hc i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    exact qcT hp (qcL hp (pAd hp (p1 hp) (pMl hp (pN hp p) hca)) (ih hcs))
      (qcO (pDv hp (pMl hp hca (pSb hp (pPw hp (pSm hp s c hcs) 2)
        (pSm hp s _ fun i hi => pPw hp (hcs i hi) 2))) (ndS (m := 2) (by omega) (by omega)))
        (by push_cast; ring))

private lemma zn0 {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 :=
  fun h => absurd (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k p).mp h)) hkp.not_ge
private lemma zi0 {p : ℕ} {v : ℤ} (hv : ¬ (p : ℤ) ∣ v) : (v : ZMod p) ≠ 0 :=
  fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp h)

private def redQ (p : ℕ) (x : ℚ) : ZMod p :=
  (x.num : ZMod p) * ((x.den : ZMod p))⁻¹

private lemma redQ_eq_of_div {p : ℕ} (hp : p.Prime) {x : ℚ} {u v : ℤ}
    (hv : ¬ (p : ℤ) ∣ v) (hx : x = (u : ℚ) / v) :
    redQ p x = (u : ZMod p) * (v : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (x.num : ℚ) / x.den = u / v := hx ▸ Rat.num_div_den x
  have := v_ne_zero hv; have : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have heq : x.num * v = u * x.den := by
    exact_mod_cast (by field_simp at h1; linarith : (x.num : ℚ) * v = u * x.den)
  have hd : ¬ (p : ℤ) ∣ x.den := fun hd =>
    ((iPr hp).dvd_or_dvd (heq ▸ dvd_mul_of_dvd_right hd u)).elim
      (fun hn => (iPr hp).not_isUnit
        ((Int.isCoprime_iff_gcd_eq_one.mpr x.reduced :
          IsCoprime x.num x.den).isUnit_of_dvd' hn hd)) hv
  rw [redQ, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_eq_div_iff (by exact_mod_cast zi0 hd) (zi0 hv)]
  simpa using congr_arg (Int.cast (R := ZMod p)) heq

private lemma redQ_int {p : ℕ} (hp : p.Prime) (m : ℤ) : redQ p (m : ℚ) = (m : ZMod p) := by
  simpa using redQ_eq_of_div hp (iPr hp).not_dvd_one (div_one (m : ℚ)).symm
private lemma redQ_nat {p : ℕ} (hp : p.Prime) (m : ℕ) : redQ p (m : ℚ) = (m : ZMod p) := by
  simpa using redQ_int hp m
private lemma redQ_zero {p : ℕ} (hp : p.Prime) : redQ p 0 = 0 := by simpa using redQ_int hp 0
private lemma redQ_one {p : ℕ} (hp : p.Prime) : redQ p 1 = 1 := by simpa using redQ_int hp 1
private lemma rAd {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    redQ p (x + y) = redQ p x + redQ p y := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hx, hy with ⟨⟨u, v, hv, rfl⟩, ⟨a, b, hb, rfl⟩⟩
  have := v_ne_zero hv; have := v_ne_zero hb; have := zi0 hv; have := zi0 hb
  rw [redQ_eq_of_div hp hv rfl, redQ_eq_of_div hp hb rfl,
    redQ_eq_of_div hp (ndM hp hv hb) (u := u * b + a * v) (by push_cast; field_simp)]
  push_cast; field_simp
private lemma rNg {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) : redQ p (-x) = -redQ p x := by
  rcases hx with ⟨u, v, hv, rfl⟩
  rw [redQ_eq_of_div hp hv rfl, redQ_eq_of_div hp hv (u := -u) (by push_cast; ring)]
  push_cast; ring
private lemma redQ_sub {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    redQ p (x - y) = redQ p x - redQ p y := by
  rw [sub_eq_add_neg, rAd hp hx (pNg hy), rNg hp hy, sub_eq_add_neg]
private lemma redQ_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    redQ p (x * y) = redQ p x * redQ p y := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hx, hy with ⟨⟨u, v, hv, rfl⟩, ⟨a, b, hb, rfl⟩⟩
  rw [redQ_eq_of_div hp hv rfl, redQ_eq_of_div hp hb rfl,
    redQ_eq_of_div hp (ndM hp hv hb) (u := u * a) (by push_cast; ring)]
  push_cast; rw [mul_inv]; ring
private lemma rPw {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) :
    ∀ n : ℕ, redQ p (x ^ n) = redQ p x ^ n
  | 0 => by simpa using redQ_one hp
  | n + 1 => by rw [pow_succ, pow_succ, redQ_mul hp (pPw hp hx n) hx, rPw hp hx n]
private lemma rIn {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    redQ p (k : ℚ)⁻¹ = (k : ZMod p)⁻¹ := by
  simpa using redQ_eq_of_div hp (ndS (m := k) (by omega) (by omega)) (one_div (k : ℚ)).symm
private lemma rI2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    redQ p ((k : ℚ) ^ 2)⁻¹ = ((k : ZMod p) ^ 2)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← inv_pow, rPw hp (pIl hk0 hkp) 2, rIn hp hk0 hkp, inv_pow]
private lemma rSm {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PInt p (f i)) : redQ p (∑ i ∈ s, f i) = ∑ i ∈ s, redQ p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact redQ_zero hp
  | insert a s ha ih =>
    have hs := fun i hi => hf i (mem_insert_of_mem hi)
    rw [sum_insert ha, sum_insert ha, rAd hp (hf a (mem_insert_self a s)) (pSm hp s f hs), ih hs]

private lemma qc1 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    QCong x y p 1 ↔ redQ p x = redQ p y := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h => ?_, fun e => ?_⟩
  · rcases qcP.mp h with ⟨w, hw, h⟩; have hs := redQ_sub hp hx hy
    rw [h, pow_one, redQ_mul hp (pN hp p) hw, redQ_nat hp p, ZMod.natCast_self, zero_mul] at hs
    exact sub_eq_zero.mp hs.symm
  · rcases pSb hp hx hy with ⟨u, v, hv, huv⟩
    have h0 : (u : ZMod p) * (v : ZMod p)⁻¹ = 0 := by
      rw [← redQ_eq_of_div hp hv huv, redQ_sub hp hx hy, e, sub_self]
    rcases (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp
      ((mul_eq_zero.mp h0).resolve_right (inv_ne_zero (zi0 hv))) with ⟨k, hk⟩
    exact ⟨k, v, hv, by rw [huv, hk, pow_one]; push_cast; ring⟩

private lemma ic1 {k n : ℕ} (h : k ∈ Icc 1 n) : 0 < k := (mem_Icc.mp h).1
private lemma icp {k p : ℕ} (h : k ∈ Icc 1 (p - 1)) : k < p := by have := mem_Icc.mp h; omega
private lemma oddP {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Odd p := hp.odd_of_ne_two (by omega)
private lemma p2h {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : p = 2 * ((p - 1) / 2) + 1 := by
  obtain ⟨k, hk⟩ := oddP hp hp3; omega
private lemma pm3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : p % 3 ≠ 0 := fun h => by
  have := (hp.dvd_iff_eq (by omega)).mp (Nat.dvd_of_mod_eq_zero h); omega
private lemma icS (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext; simp; omega
private lemma rgS (n : ℕ) : range (n + 1) = insert 0 (Icc 1 n) := by ext; simp; omega
private lemma sSp {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b) (f : ℕ → M) :
    ∑ k ∈ Icc 1 b, f k = (∑ k ∈ Icc 1 a, f k) + ∑ k ∈ Icc (a + 1) b, f k := by
  rw [← sum_union (disjoint_left.mpr fun _ h₁ h₂ => by simp_all; omega)]
  congr 1; ext; simp; omega
private lemma sRf {M : Type*} [AddCommMonoid M] {p r : ℕ} (hr : r < p) (f : ℕ → M) :
    ∑ k ∈ Icc (p - r) (p - 1), f k = ∑ j ∈ Icc 1 r, f (p - j) :=
  sum_bij (fun k _ => p - k) (fun _ h => by simp_all; omega) (fun _ h₁ _ h₂ _ => by simp_all; omega)
    (fun j h => ⟨p - j, by simp_all; omega, by simp_all; omega⟩)
    fun k h => by rw [mem_Icc] at h; rw [show p - (p - k) = k by omega]
private lemma sSh {M : Type*} [AddCommMonoid M] (a m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Icc (a + 1) (a + m), f k = ∑ j ∈ Icc 1 m, f (a + j) :=
  sum_bij (fun k _ => k - a) (fun _ h => by simp_all; omega) (fun _ h₁ _ h₂ _ => by simp_all; omega)
    (fun j h => ⟨a + j, by rw [mem_Icc] at h ⊢; omega, Nat.add_sub_cancel_left a j⟩)
    fun _ h => by rw [Nat.add_sub_cancel' (by simp_all; omega)]

private lemma ls3E {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    legendreSym 3 (p : ℤ) = if p % 3 = 1 then 1 else -1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; have := pm3 hp hp3
  rw [legendreSym, quadraticChar_apply, quadraticCharFun, Int.cast_natCast,
    show (p : ZMod 3) = (p % 3 : ℕ) by rw [← ZMod.natCast_mod]]
  rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [h]
  · simp [IsSquare.one]
  · have : ¬ IsSquare (2 : ZMod 3) := by rintro ⟨r, hr⟩; fin_cases r <;> cases hr
    have h20 : ((2 : ℕ) : ZMod 3) ≠ 0 := fun e => by cases e
    have h2s : ¬ IsSquare ((2 : ℕ) : ZMod 3) := this
    rw [if_neg h20, if_neg h2s]; norm_num

private lemma neg_three_pow_half_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (p : ℤ) ∣ ((-3 : ℤ) ^ ((p - 1) / 2) - legendreSym 3 (p : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : p ≠ 2 := by omega
  have hls : legendreSym p (-3) = legendreSym 3 p := by
    rw [show (-3 : ℤ) = -1 * (3 : ℕ) by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2,
      ZMod.χ₄_eq_neg_one_pow (hp.eq_two_or_odd.resolve_left hp2),
      legendreSym.quadratic_reciprocity' (show (3 : ℕ) ≠ 2 by omega) hp2,
      show 3 / 2 = 1 from rfl, one_mul,
      ← mul_assoc, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_mul]
  have := p2h hp hp3
  rw [show (p - 1) / 2 = p / 2 by omega, ← hls, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    sub_eq_zero]
  simpa using (legendreSym.eq_pow p (-3)).symm

private lemma ls3S {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (legendreSym 3 (p : ℤ) : ℚ) ^ 2 = 1 := by rw [ls3E hp hp3]; split_ifs <;> norm_num
private lemma legendreSym_three_pint {p : ℕ} (hp : p.Prime) :
    PInt p (legendreSym 3 (p : ℤ) : ℚ) := pZ hp _

private def fq (p : ℕ) (a : ℤ) : ℚ := ((a : ℚ) ^ (p - 1) - 1) / p

private lemma fqP {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : PInt p (fq p a) := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ a ^ (p - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    exact sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one (zi0 ha))
  rcases hd with ⟨k, hk⟩
  exact (show (k : ℚ) = fq p a by
    rw [fq, show (a : ℚ) ^ (p - 1) - 1 = p * k by exact_mod_cast hk,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]) ▸ pZ hp k

private lemma pow_pred_eq_fq {p : ℕ} (hp : p.Prime) (a : ℤ) :
    (a : ℚ) ^ (p - 1) = 1 + (p : ℚ) * fq p a := by
  rw [fq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]; ring
private lemma powF {p : ℕ} (hp : p.Prime) (a : ℤ) : (a : ℚ) ^ p = a * (1 + p * fq p a) := by
  rw [← pow_pred_eq_fq hp a, ← pow_succ', Nat.sub_add_cancel hp.pos]
private lemma n3p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (-3 : ℚ) ^ p = -3 * (1 + p * fq p 3) := by
  simpa [(oddP hp hp3).neg_pow, neg_mul] using congr_arg Neg.neg (powF hp 3)
private lemma t2p {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ((2 : ℚ) ^ r) ^ p = 2 ^ r * (1 + p * fq p 2) ^ r := by
  rw [← pow_mul, mul_comm, pow_mul, show (2 : ℚ) = (2 : ℤ) from rfl, powF hp 2, mul_pow]

private lemma neg_three_pow_half_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((-3 : ℚ) ^ ((p - 1) / 2))
      ((legendreSym 3 (p : ℤ) : ℚ) *
        (1 + (p : ℚ) / 2 * fq p 3 - (p : ℚ) ^ 2 / 8 * fq p 3 ^ 2)) p 3 := by
  set m := (p - 1) / 2; set χ := (legendreSym 3 p : ℚ); set q3 := fq p 3
  have := p2h hp hp3; have hχ2 := ls3S hp hp3
  rcases neg_three_pow_half_mod_p hp hp3 with ⟨r, hr⟩
  set u := χ * r; have hu : PInt p u := pMl hp (pZ hp _) (pZ hp r)
  have hx : (-3 : ℚ) ^ m = χ * (1 + p * u) := by
    have e : (-3 : ℚ) ^ m - χ = p * r := by dsimp [χ]; exact_mod_cast hr
    linear_combination e - p * r * hχ2
  have h1 : ((-3 : ℚ) ^ m) ^ 2 = 1 + p * q3 := by
    rw [← pow_mul, show m * 2 = p - 1 by omega, Even.neg_pow ⟨m, by omega⟩]
    simpa using pow_pred_eq_fq hp 3
  rw [hx, mul_pow, hχ2, one_mul] at h1
  have hrel : 2 * u + p * u ^ 2 = q3 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith)
  have hu2 := qcong_sq_of_qcong hp hu (pMl hp (p2i hp3) (fqP hp (nd3 hp3)))
    (qcO (pMl hp (p2i hp3) (pNg (pPw hp hu 2))) (by linarith))
  rw [hx]; refine qcL hp (pZ hp _) (qcW (qcA hp (qcR hp 1) (qcMp (qcL hp (p2i hp3)
    (qcB hp (qcR hp q3) (qcMp hu2))))) (by linear_combination (p : ℚ) / 2 * hrel) (by ring))

private def harm (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (k : ℚ)⁻¹
private def harm2 (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, ((k : ℚ) ^ 2)⁻¹

private lemma harm_zero : harm 0 = 0 := by simp [harm]
private lemma harm_succ (n : ℕ) : harm (n + 1) = harm n + ((n + 1 : ℕ) : ℚ)⁻¹ := by
  rw [harm, harm, icS, sum_insert (by simp), add_comm]
private lemma hmP {p n : ℕ} (hp : p.Prime) (hn : n < p) : PInt p (harm n) :=
  pSm hp _ _ fun _ hk => pIl (ic1 hk) (lt_of_le_of_lt (mem_Icc.mp hk).2 hn)
private lemma h2P {p n : ℕ} (hp : p.Prime) (hn : n < p) : PInt p (harm2 n) :=
  pSm hp _ _ fun _ hk => pI2 hp (ic1 hk) (lt_of_le_of_lt (mem_Icc.mp hk).2 hn)

private lemma harm2_pred_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm2 (p - 1)) 0 p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgd : (g : ZMod p) ^ (p - 3) ≠ 1 := fun h1 => by
    have h := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1) : g ^ (p - 3) = 1)
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hm : ((g : ZMod p) ^ (p - 3) - 1) * ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (p - 3) = 0 := by
    rw [sub_mul, one_mul, mul_sum, sub_eq_zero]; simp_rw [← mul_pow]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  rw [qc1 hp (h2P hp (by omega)) (p0 hp), redQ_zero hp, harm2,
    rSm hp _ _ fun _ hk => pI2 hp (ic1 hk) (icp hk),
    ← (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hgd)]
  refine sum_bij (fun k hk => Units.mk0 (k : ZMod p) (zn0 (ic1 hk) (icp hk)))
    (fun _ _ => mem_univ _)
    (fun a ha b hb h => by
      simpa [Nat.mod_eq_of_lt (icp ha), Nat.mod_eq_of_lt (icp hb)] using
        (ZMod.natCast_eq_natCast_iff' a b p).mp (congr_arg Units.val h))
    (fun u _ => ⟨u.1.val, mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h =>
      u.ne_zero ((ZMod.val_eq_zero _).mp h), by have := u.1.val_lt; omega⟩,
      Units.ext (ZMod.natCast_zmod_val _)⟩) fun k hk => ?_
  rw [rI2 hp (ic1 hk) (icp hk)]; apply inv_eq_of_mul_eq_one_right
  simpa [← pow_add, show 2 + (p - 3) = p - 1 by omega] using
    ZMod.pow_card_sub_one_eq_one (zn0 (ic1 hk) (icp hk))

private lemma harm_pred_mod_p2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm (p - 1)) 0 p 2 := by
  have hrev := sRf (p := p) (r := p - 1) (by omega) fun k => (k : ℚ)⁻¹
  rw [Nat.sub_sub_self hp.pos] at hrev
  have hd : harm (p - 1) =
      1 / 2 * (p * ∑ k ∈ Icc 1 (p - 1), (k : ℚ)⁻¹ * ((p - k : ℕ) : ℚ)⁻¹) := by
    rw [show harm (p - 1) = 1 / 2 * (harm (p - 1) + harm (p - 1)) by ring, mul_sum]
    congr 1; rw [harm]; conv_lhs => arg 2; rw [hrev]
    rw [← sum_add_distrib]; refine sum_congr rfl fun k hk => ?_
    have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ic1 hk).ne'
    have : ((p - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt (icp hk)).ne'
    field_simp; rw [Nat.cast_sub (icp hk).le]; ring
  rw [hd]; refine qcW (qcL hp (p2i hp3) (qcMp (qcT hp (z := 0)
    (qcSm hp _ _ (fun k : ℕ => -((k : ℚ) ^ 2)⁻¹) fun k hk =>
      qcW (qcL hp (pIl (ic1 hk) (icp hk)) (qsi1 hp (ic1 hk) (icp hk))) rfl (by ring)) ?_)))
    rfl (by ring)
  rw [sum_neg_distrib]; exact qcW (qcNg (harm2_pred_mod_p hp hp3)) rfl neg_zero

private lemma rHp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : redQ p (harm (p - 1)) = 0 := by
  simpa [redQ_zero hp] using (qc1 hp (hmP hp (by omega)) (p0 hp)).mp
    (qcM hp (by omega) (harm_pred_mod_p2 hp hp3))

private lemma harm2_half_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm2 ((p - 1) / 2)) 0 p 1 := by
  set m := (p - 1) / 2; have := p2h hp hp3
  have hs : harm2 (p - 1) = harm2 m + ∑ j ∈ Icc 1 m, (((p - j : ℕ) : ℚ) ^ 2)⁻¹ := by
    rw [harm2, harm2, sSp (a := m) (by omega), show m + 1 = p - m by omega, sRf (by omega)]
  have ht : QCong (harm2 (p - 1)) (2 * harm2 m) p 1 := by
    rw [hs, two_mul]; exact qcA hp (qcR hp _) (qcSm hp _ _ _ fun j hj =>
      qsi2 hp (ic1 hj) (by have := mem_Icc.mp hj; omega))
  exact qcW (qcL hp (p2i hp3) (qcT hp (qcS ht) (harm2_pred_mod_p hp hp3))) (by ring) (by ring)

private lemma harm_reflect_mod_p {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r ≤ p - 1) :
    QCong (harm (p - 1 - r)) (harm r) p 1 := by
  have h0 := qcM hp (by omega : 1 ≤ 2) (harm_pred_mod_p2 hp hp3)
  rw [harm, sSp (a := p - 1 - r) (by omega), ← harm, show p - 1 - r + 1 = p - r by omega,
    sRf (by omega)] at h0
  refine qcW (qcB hp h0 (x₂ := ∑ j ∈ Icc 1 r, ((p - j : ℕ) : ℚ)⁻¹) (y₂ := -harm r) ?_)
    (by ring) (by ring)
  rw [harm, ← sum_neg_distrib]
  exact qcSm hp _ _ _ fun j hj => qsi1 hp (ic1 hj) (by have := mem_Icc.mp hj; omega)

private lemma p_mul_harm_mul_pred_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∀ a : ℕ, 1 ≤ a → QCong ((p : ℚ) * harm (a * p - 1)) (harm (a - 1)) p 3
  | 0, ha => absurd ha (by omega)
  | 1, _ => by simpa [harm_zero] using qcMp (harm_pred_mod_p2 hp hp3)
  | a + 2, _ => by
    set b := a + 1; have hbp : 1 ≤ b * p := Nat.mul_pos (by omega) hp.pos
    have h1p : (b + 1) * p - 1 = b * p + (p - 1) := by rw [add_mul, one_mul]; omega
    have hsp : harm ((b + 1) * p - 1) = harm (b * p - 1) + ((b * p : ℕ) : ℚ)⁻¹ +
        ∑ k ∈ Icc 1 (p - 1), ((b * p + k : ℕ) : ℚ)⁻¹ := by
      rw [harm, harm, h1p, sSp (a := b * p) (by omega), sSh,
        show Icc 1 (b * p) = insert (b * p) (Icc 1 (b * p - 1)) by
          simpa [Nat.sub_add_cancel hbp] using icS (b * p - 1),
        sum_insert (by simp; omega), add_comm ((b * p : ℕ) : ℚ)⁻¹]
    have hb0 : QCong (∑ k ∈ Icc 1 (p - 1), ((b * p + k : ℕ) : ℚ)⁻¹) 0 p 2 := by
      refine qcT hp (qcSm hp _ _ (fun k : ℕ => (k : ℚ)⁻¹ - b * p * ((k : ℚ) ^ 2)⁻¹) fun k hk => by
        simpa [Nat.cast_add, Nat.cast_mul] using qcong_geom_add_mod_p2 hp (ic1 hk) (icp hk) b) ?_
      rw [sum_sub_distrib, ← mul_sum, ← harm, ← harm2]
      exact qcW (qcB hp (harm_pred_mod_p2 hp hp3)
        (qcL hp (pN hp b) (qcMp (harm2_pred_mod_p hp hp3)))) (by ring) (by ring)
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [show a + 2 = b + 1 from rfl, hsp, mul_add, mul_add, Nat.add_sub_cancel, harm_succ a,
      show (p : ℚ) * ((b * p : ℕ) : ℚ)⁻¹ = (b : ℚ)⁻¹ by push_cast; field_simp]
    simpa [b] using qcA hp (qcA hp (p_mul_harm_mul_pred_mod_p3 hp hp3 b (by omega))
      (qcR hp (b : ℚ)⁻¹)) (qcMp hb0)

-- Section 2: Bernoulli polynomials, Lehmer, Morley, and finite polylogarithms

private noncomputable abbrev bP (n : ℕ) : ℚ[X] := Polynomial.bernoulli n

private lemma odd2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : Odd (p - 2) := by
  obtain ⟨k, hk⟩ := oddP hp hp3; exact ⟨k - 1, by omega⟩

private lemma bP_sub {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (x : ℚ) :
    (bP (p - 2)).eval (1 - x) = -(bP (p - 2)).eval x := by
  simp [bP, Polynomial.bernoulli_eval_one_sub, (odd2 hp hp3).neg_one_pow]

private lemma bP_pmul {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {t : ℚ} (ht : PInt p t) :
    QCong ((bP (p - 2)).eval (p * t)) 0 p 1 := by
  have hb : ∀ i < p - 1, PInt p (bernoulli i) := fun i hi => by
    induction i using Nat.strong_induction_on with | h i ih =>
    have hs := sum_bernoulli (i + 1); rw [sum_range_succ, Nat.choose_succ_self_right] at hs
    have : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [show bernoulli i = ((if i + 1 = 1 then 1 else 0) -
      ∑ k ∈ range i, (i + 1).choose k * bernoulli k) / (i + 1 : ℕ) by field_simp; linarith]
    exact pDv hp (pSb hp (by split_ifs; exacts [p1 hp, p0 hp]) (pSm hp _ _ fun k hk =>
      pMl hp (pN hp _) (ih k (mem_range.mp hk) (lt_trans (mem_range.mp hk) hi))))
      (ndS (by omega) (by omega))
  rw [bP, Polynomial.bernoulli_def, eval_finsetSum, rgS, sum_insert (by simp), eval_monomial,
    pow_zero, Nat.sub_zero, bernoulli_eq_zero_of_odd (odd2 hp hp3) (by omega), zero_mul, mul_one,
    zero_add]
  refine qcW (qcSm hp _ _ (fun _ => 0) fun i hi => ?_) rfl sum_const_zero.symm
  rw [mem_Icc] at hi; rw [eval_monomial]
  exact qcO (pMl hp (pMl hp (pMl hp (pN hp _) (hb (p - 2 - i) (by omega)))
    (pPw hp (pN hp p) (i - 1))) (pPw hp ht i))
    (by rw [sub_zero, mul_pow, show (p : ℚ) ^ i = p ^ (i - 1) * p by
      rw [← pow_succ, Nat.sub_add_cancel hi.1]]; ring)

private lemma h2_bern {p d : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : d = 3 ∨ d = 6) :
    QCong (harm2 (p / d)) ((legendreSym 3 p : ℚ) / 2 * (bP (p - 2)).eval (1 / (d : ℚ))) p 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd0 : 0 < d := by rcases hd with rfl | rfl <;> omega
  have hdn : ¬ (p : ℤ) ∣ d := by rcases hd with rfl | rfl; exacts [nd3 hp3, nd6 hp hp3]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hdZ : (d : ZMod p) ≠ 0 := by exact_mod_cast zi0 hdn
  have := pm3 hp hp3; have := p2h hp hp3
  set q := p / d; set a := p % d
  have hap : ∀ n, ((p - 2 : ℕ) : ℚ) * ∑ r ∈ range n, ((a : ℚ) + d * r) ^ (p - 3) =
      d ^ (p - 3) * ((bP (p - 2)).eval ((a : ℚ) / d + n) - (bP (p - 2)).eval ((a : ℚ) / d)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h1 := Polynomial.bernoulli_eval_one_add (p - 3 + 1) ((a : ℚ) / d + n)
      rw [Nat.add_sub_cancel, show p - 3 + 1 = p - 2 by omega] at h1
      have : (d : ℚ) ^ (p - 3) * (a / d + n) ^ (p - 3) = (a + d * n) ^ (p - 3) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [sum_range_succ, mul_add, ih, Nat.cast_succ,
        show (a : ℚ) / d + (n + 1) = 1 + (a / d + n) by ring, h1]
      linear_combination -((p - 2 : ℕ) : ℚ) * this
  have hf := congr_arg ((d : ℚ) ^ 2 * ·) (hap q)
  rw [← mul_assoc, ← mul_assoc, ← pow_add, show 2 + (p - 3) = p - 1 by omega,
    show (a : ℚ) / d + q = p * (d : ℚ)⁻¹ by
      field_simp; exact_mod_cast (add_comm a (d * q)).trans (Nat.div_add_mod p d)] at hf
  set S := ∑ r ∈ range q, ((a : ℚ) + d * r) ^ (p - 3)
  set Bt := (bP (p - 2)).eval (p * (d : ℚ)⁻¹); set Ba := (bP (p - 2)).eval ((a : ℚ) / d)
  have hfr : ∀ r : ℕ, PInt p ((a : ℚ) + d * r) := fun r =>
    pAd hp (pN hp a) (pMl hp (pN hp d) (pN hp r))
  have hSp : PInt p S := pSm hp _ _ fun r _ => pPw hp (hfr r) _
  have hBt0 := bP_pmul hp hp3 (by simpa using pIv hdn)
  have hBtp := pQc hp (p0 hp) hBt0
  have hL : PInt p ((d : ℚ) ^ 2 * (p - 2 : ℕ) * S) :=
    pMl hp (pMl hp (pPw hp (pN hp d) 2) (pN hp _)) hSp
  have hBap : PInt p Ba :=
    (show Bt - ((d : ℚ) ^ (p - 1))⁻¹ * (d ^ 2 * (p - 2 : ℕ) * S) = Ba by
    rw [hf, inv_mul_cancel_left₀ (pow_ne_zero _ hdQ)]; ring) ▸
    pSb hp hBtp (pMl hp (by simpa using pIv (ndP hp hdn _)) hL)
  have hS : (d : ZMod p) ^ 2 * redQ p S = redQ p (harm2 q) := by
    rw [rSm hp _ _ fun r _ => pPw hp (hfr r) (p - 3), mul_sum,
      harm2, rSm hp _ _ fun k hk =>
        pI2 hp (ic1 hk) (lt_of_le_of_lt (mem_Icc.mp hk).2 (Nat.div_lt_self hp.pos (by omega)))]
    refine sum_bij (fun r _ => q - r) (fun _ h => by rw [mem_range] at h; rw [mem_Icc]; omega)
      (fun _ h₁ _ h₂ _ => by rw [mem_range] at h₁ h₂; omega)
      (fun k h => ⟨q - k, by rw [mem_Icc] at h; rw [mem_range]; omega,
        by rw [mem_Icc] at h; omega⟩) fun r hr => ?_
    rw [mem_range] at hr; set k := q - r
    have hk : k < p := lt_of_le_of_lt (Nat.sub_le q r) (Nat.div_lt_self hp.pos (by omega))
    have hu : (a : ZMod p) + d * r = -(d * k) := by
      have : a + d * r + d * k = p := by
        have h1 : d * q + a = p := Nat.div_add_mod p d
        have h2 : d * r + d * k = d * q := by rw [← mul_add]; congr 1; omega
        omega
      linear_combination (by simpa using congr_arg (Nat.cast (R := ZMod p)) this :
        (a : ZMod p) + d * r + d * k = 0)
    rw [rPw hp (hfr r),
      rAd hp (pN hp a) (pMl hp (pN hp d) (pN hp r)), redQ_mul hp (pN hp d) (pN hp r),
      redQ_nat hp, redQ_nat hp, redQ_nat hp, hu, rI2 hp (by omega) hk, eq_comm]
    apply inv_eq_of_mul_eq_one_right
    rw [show (k : ZMod p) ^ 2 * (d ^ 2 * (-(d * k)) ^ (p - 3)) =
      (-(d * k)) ^ (2 + (p - 3)) by rw [pow_add]; ring, show 2 + (p - 3) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr (mul_ne_zero hdZ (zn0 (by omega) hk)))
  have hr := congr_arg (redQ p) hf
  rw [redQ_mul hp (pMl hp (pPw hp (pN hp d) 2) (pN hp _)) hSp,
    redQ_mul hp (pPw hp (pN hp d) 2) (pN hp _), rPw hp (pN hp d), redQ_nat hp d, redQ_nat hp,
    Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self, zero_sub, Nat.cast_ofNat, mul_right_comm,
    hS, redQ_mul hp (pPw hp (pN hp d) _) (pSb hp hBtp hBap), rPw hp (pN hp d), redQ_nat hp d,
    ZMod.pow_card_sub_one_eq_one hdZ, one_mul, redQ_sub hp hBtp hBap,
    (qc1 hp hBtp (p0 hp)).mp hBt0, redQ_zero hp, zero_sub] at hr
  have hba : Ba = legendreSym 3 p * (bP (p - 2)).eval (1 / (d : ℚ)) := by
    dsimp only [Ba]; rw [ls3E hp hp3]
    rcases (by rcases hd with rfl | rfl <;> omega : a = 1 ∨ a = d - 1) with h | h <;> rw [h]
    · rw [if_pos (by rcases hd with rfl | rfl <;> omega)]; simp
    · rw [if_neg (by rcases hd with rfl | rfl <;> omega), Nat.cast_sub hd0, Nat.cast_one,
        show ((d : ℚ) - 1) / d = 1 - 1 / d by field_simp, bP_sub hp hp3]; push_cast; ring
  have hbp : PInt p ((bP (p - 2)).eval (1 / (d : ℚ))) :=
    (show (legendreSym 3 p : ℚ) * Ba = _ by rw [hba, ← mul_assoc, ← sq, ls3S hp hp3, one_mul]) ▸
      pMl hp (pZ hp _) hBap
  have hcb : PInt p ((legendreSym 3 p : ℚ) * (bP (p - 2)).eval (1 / (d : ℚ))) :=
    pMl hp (pZ hp _) hbp
  have h2q : PInt p (2 : ℚ)⁻¹ := pIl (k := 2) (by omega) (by omega)
  rw [div_eq_mul_inv, mul_right_comm, qc1 hp (h2P hp (Nat.div_lt_self hp.pos (by omega)))
    (pMl hp hcb h2q), redQ_mul hp hcb h2q, ← hba, show redQ p Ba = redQ p (harm2 q) * 2 by
      linear_combination hr,
    show redQ p 2⁻¹ = 2⁻¹ by simpa using rIn hp (k := 2) (by omega) (by omega),
    mul_inv_cancel_right₀ (by exact_mod_cast zi0 (nd2 hp3))]

private lemma harm2_third_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm2 (p / 3))
      ((1 / 2 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 :=
  qcW (h2_bern hp hp3 (Or.inl rfl)) rfl (by push_cast; ring)

private lemma bernoulli_third_pint {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    PInt p ((Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) :=
  pQc (e := 0) hp (pMl hp (pMl hp (pN hp 2) (pZ hp (legendreSym 3 p)))
    (pQc hp (h2P hp (Nat.div_lt_self hp.pos (by omega))) (qcS (harm2_third_mod_p hp hp3))))
    (qcE hp (by push_cast; linear_combination -(bP (p - 2)).eval (1 / 3) * ls3S hp hp3))

private lemma bP_dbl (n : ℕ) (x : ℚ) :
    (2 : ℚ) ^ n * ((bP n).eval x + (bP n).eval (x + 1 / 2)) = 2 * (bP n).eval (2 * x) := by
  let Q : ℕ → ℚ[X] := fun m =>
    C ((2 : ℚ) ^ m) * (bP m + (bP m).comp (X + C (1 / 2))) - C 2 * (bP m).comp (C 2 * X)
  have hd : ∀ m, (Q (m + 1)).derivative = C (2 * (m + 1 : ℚ)) * Q m := fun m =>
    Polynomial.funext fun y => by
      simp only [Q, bP, derivative_sub, derivative_mul, derivative_C, derivative_add,
        derivative_comp, derivative_X, Polynomial.derivative_bernoulli_add_one, pow_succ, eval_sub,
        eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_natCast, eval_one, eval_zero]; ring
  have hi : ∀ m, (Q (m + 1)).eval (1 / 2) = (Q (m + 1)).eval 0 := fun m => by
    have hs := Polynomial.bernoulli_eval_one_add (m + 1) 0
    simp only [Q, bP, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X]
    norm_num at hs ⊢; rw [hs]; rcases m with _ | m <;> simp [zero_pow]; ring
  have h0 : ∀ m, Q m = 0 := fun m => by
    induction m with
    | zero => exact Polynomial.funext fun _ => by simp [Q, bP]; ring
    | succ m ih =>
      have hc : Q (m + 1) = C ((Q (m + 1)).eval 0) := by
        simpa only [coeff_zero_eq_eval_zero] using
          eq_C_of_derivative_eq_zero (by rw [hd m, ih, mul_zero])
      set c := 2 * ((m + 1 : ℕ) + 1 : ℚ) * (Q (m + 1)).eval 0
      have he := congr_arg (eval (1 / 2)) (eq_C_of_derivative_eq_zero (p := Q (m + 2) - C c * X)
        (by rw [derivative_sub, hd (m + 1), hc, ← C_mul, derivative_C_mul_X, sub_self]))
      simp only [coeff_zero_eq_eval_zero, eval_sub, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
        hi (m + 1)] at he
      rw [hc, (mul_eq_zero.mp (by linarith : c = 0)).resolve_left (by positivity), C_0]
  have := congr_arg (eval x) (h0 n)
  simp only [Q, eval_sub, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_zero] at this
  linarith

private lemma harm2_sixth_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm2 (p / 6))
      ((5 / 2 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  have hd := congr_arg (2 * ·) (bP_dbl (p - 2) (1 / 6))
  rw [show (1 / 6 : ℚ) + 1 / 2 = 1 - 1 / 3 by norm_num, show (2 : ℚ) * (1 / 6) = 1 / 3 by norm_num,
    bP_sub hp hp3, ← mul_assoc, ← pow_succ', show p - 2 + 1 = p - 1 by omega,
    show (2 : ℚ) = (2 : ℤ) from rfl, pow_pred_eq_fq hp 2] at hd; push_cast at hd
  set b6 := (bP (p - 2)).eval (1 / 6); set b3 := (bP (p - 2)).eval (1 / 3)
  have hb3 := bernoulli_third_pint hp hp3
  obtain ⟨hi, h0⟩ := pI1p (fqP hp (nd2 hp3))
  have hb6 : b6 - b3 = (1 + p * fq p 2)⁻¹ * (4 * b3) := by field_simp; linarith
  have h6 : QCong b6 (5 * b3) p 1 := qcO (pMl hp (pNg (pMl hp (pMl hp (pN hp 4) hb3)
    (fqP hp (nd2 hp3)))) hi) (by field_simp; linarith)
  exact qcT hp (h2_bern hp hp3 (Or.inr rfl))
    (qcW (qcL hp (pDv hp (pZ hp _) (nd2 hp3)) h6) rfl (by push_cast; ring))

private lemma lehmer_quotient_sum_mod_p2 {p d : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hd0 : 0 < d) (hd : ¬ (p : ℤ) ∣ (d : ℤ)) :
    QCong (∑ k ∈ Icc 1 (p - 1), ((d * k / p : ℕ) : ℚ) / k)
      ((d : ℚ) * fq p d - (p : ℚ) * d / 2 * fq p d ^ 2 -
        (p : ℚ) / (2 * d) *
          ∑ k ∈ Icc 1 (p - 1), (((d * k / p : ℕ) : ℚ) / k) ^ 2) p 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdZ : (d : ZMod p) ≠ 0 := by exact_mod_cast zi0 hd
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have hbij : ∏ k ∈ Icc 1 (p - 1), ((d * k % p : ℕ) : ℚ) = ∏ k ∈ Icc 1 (p - 1), (k : ℚ) :=
    prod_bij (fun k _ => d * k % p)
      (fun k hk => mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => mul_ne_zero hdZ (zn0 (ic1 hk) (icp hk))
        (by rw [← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)]),
        by have := Nat.mod_lt (d * k) hp.pos; omega⟩)
      (fun a ha b hb h => by
        have hz : (d : ZMod p) * a = d * b := by
          simpa using (ZMod.natCast_eq_natCast_iff' (d * a) (d * b) p).mpr h
        simpa [Nat.mod_eq_of_lt (icp ha), Nat.mod_eq_of_lt (icp hb)] using
          (ZMod.natCast_eq_natCast_iff' a b p).mp (mul_left_cancel₀ hdZ hz))
      (fun j hj => ⟨((d : ZMod p)⁻¹ * j).val, mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h =>
        mul_ne_zero (inv_ne_zero hdZ) (zn0 (ic1 hj) (icp hj)) ((ZMod.val_eq_zero _).mp h),
        by have := ((d : ZMod p)⁻¹ * j).val_lt; omega⟩, by
        simpa [Nat.mod_eq_of_lt (icp hj)] using (ZMod.natCast_eq_natCast_iff' _ j p).mp
          (by rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hdZ])⟩) fun _ _ => rfl
  let c : ℕ → ℚ := fun k => -((d * k / p : ℕ) / (d * (k : ℚ)))
  have hpid : (d : ℚ) ^ (p - 1) * ∏ k ∈ Icc 1 (p - 1), (1 + p * c k) = 1 := by
    apply mul_right_cancel₀ (prod_ne_zero_iff.mpr fun k hk => Nat.cast_ne_zero.mpr (ic1 hk).ne' :
      ∏ k ∈ Icc 1 (p - 1), (k : ℚ) ≠ 0)
    conv_rhs => rw [one_mul, ← hbij]
    rw [show (d : ℚ) ^ (p - 1) = ∏ _ ∈ Icc 1 (p - 1), (d : ℚ) by simp, mul_assoc,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ic1 hk).ne'
    have : (p : ℚ) * (d * k / p : ℕ) + (d * k % p : ℕ) = d * k := by
      exact_mod_cast Nat.div_add_mod (d * k) p
    dsimp only [c]; field_simp; linarith
  set S₁ := ∑ k ∈ Icc 1 (p - 1), ((d * k / p : ℕ) : ℚ) / k
  set S₂ := ∑ k ∈ Icc 1 (p - 1), (((d * k / p : ℕ) : ℚ) / k) ^ 2
  set qd := fq p d; have hqd := fqP hp hd
  have hf : ∀ k ∈ Icc 1 (p - 1), PInt p (((d * k / p : ℕ) : ℚ) / k) := fun k hk =>
    div_eq_mul_inv _ (k : ℚ) ▸ pMl hp (pN hp _) (pIl (ic1 hk) (icp hk))
  have h1p := pSm hp _ _ hf; have h2p := pSm hp _ _ fun k hk => pPw hp (hf k hk) 2
  have hex := qcL hp (pPw hp (pN hp d) (p - 1)) (prod_one_add_p_mod_p3 hp (by omega) _ c fun k hk =>
    by rw [show c k = -(((d * k / p : ℕ) : ℚ) / k) / d by dsimp [c]; ring]
       exact pDv hp (pNg (hf k hk)) hd)
  rw [hpid, show (d : ℚ) ^ (p - 1) = 1 + p * qd by simpa using pow_pred_eq_fq hp d,
    show ∑ k ∈ Icc 1 (p - 1), c k = -S₁ / d by
      simp only [c, S₁, neg_div, Finset.sum_div, ← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring,
    show ∑ k ∈ Icc 1 (p - 1), c k ^ 2 = S₂ / d ^ 2 by
      simp only [c, S₂, Finset.sum_div]; exact sum_congr rfl fun _ _ => by ring] at hex
  rcases qcP.mp hex with ⟨w, hw, he⟩
  have hdi : PInt p (d : ℚ)⁻¹ := by simpa using pIv hd
  let R := pRg p hp
  have hst : QCong S₁ (d * qd - p * qd * S₁ + p / (2 * d) * (S₁ ^ 2 - S₂)) p 2 :=
    qcO (pMl hp (pN hp d) (R.add_mem hw (R.mul_mem (p2i hp3) (R.mul_mem (R.pow_mem hdi 2)
      (R.mul_mem hqd (R.sub_mem (R.pow_mem h1p 2) h2p))))))
      (by change S₁ - _ = (p : ℚ) ^ 2 * (d * (w + 1 / 2 * ((d : ℚ)⁻¹ ^ 2 * (qd * (S₁ ^ 2 - S₂)))))
          apply mul_left_cancel₀ (mul_ne_zero hdQ (Nat.cast_ne_zero.mpr hp.ne_zero))
          simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev] at he ⊢
          linear_combination (d : ℚ) ^ 2 * he + (p ^ 2 / 2 * (S₁ ^ 2 - S₂) * d * (d : ℚ)⁻¹ -
            (1 + p * qd) * p * S₁ * d) * mul_inv_cancel₀ hdQ)
  have h1 : QCong S₁ (d * qd) p 1 := qc12 hp (R.sub_mem (R.mul_mem (R.mul_mem (p2i hp3) hdi)
    (R.sub_mem (R.pow_mem h1p 2) h2p)) (R.mul_mem hqd h1p)) (qcW hst rfl (by ring))
  exact qcT hp hst (qcW (qcA hp (qcB hp (qcR hp (d * qd - p / (2 * d) * S₂))
    (qcL hp hqd (qcMp h1))) (qcL hp (pMl hp (p2i hp3) hdi)
      (qcMp (qcong_sq_of_qcong hp h1p (pMl hp (pN hp d) hqd) h1)))) (by ring) (by field_simp; ring))

private lemma sTl (p u : ℕ) (f : ℕ → ℚ) :
    (∑ k ∈ Icc 1 (p - 1), if u < k then f k else 0) = ∑ k ∈ Icc (u + 1) (p - 1), f k := by
  rw [← sum_filter]; congr 1; ext; simp; omega

private lemma hTl {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : n < p) :
    QCong (∑ k ∈ Icc (n + 1) (p - 1), (k : ℚ)⁻¹) (-harm n) p 2 := by
  have h := harm_pred_mod_p2 hp hp3; rw [harm, sSp (a := n) (by omega), ← harm] at h
  exact qcW (qcB hp h (qcR hp (harm n))) (by ring) (by ring)

private lemma harm_half_mod_p2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm ((p - 1) / 2)) (-2 * fq p 2 + (p : ℚ) * fq p 2 ^ 2) p 2 := by
  set m := (p - 1) / 2; have := p2h hp hp3
  have hq : ∀ k ∈ Icc 1 (p - 1), 2 * k / p = if m < k then 1 else 0 := fun k hk => by
    rw [mem_Icc] at hk; split_ifs; exacts [Nat.div_eq_of_lt_le (by omega) (by omega),
      Nat.div_eq_of_lt (by omega)]
  have hL := lehmer_quotient_sum_mod_p2 (d := 2) hp hp3 (by omega) (nd2 hp3); push_cast at hL
  rw [show ∑ k ∈ Icc 1 (p - 1), ((2 * k / p : ℕ) : ℚ) / k = ∑ k ∈ Icc (m + 1) (p - 1), (k : ℚ)⁻¹ by
      rw [← sTl p m]; exact sum_congr rfl fun k hk => by rw [hq k hk]; split_ifs <;> simp,
    show ∑ k ∈ Icc 1 (p - 1), (((2 * k / p : ℕ) : ℚ) / k) ^ 2 = harm2 (p - 1) - harm2 m by
      conv_rhs => rw [harm2, sSp (a := m) (by omega), ← harm2, add_sub_cancel_left]
      rw [← sTl p m]; exact sum_congr rfl fun k hk => by rw [hq k hk]; split_ifs <;> simp [inv_pow]]
    at hL
  have h0 := qcL hp (pPw hp (p2i hp3) 2)
    (qcMp (qcB hp (harm2_pred_mod_p hp hp3) (harm2_half_mod_p hp hp3)))
  exact qcW (qcNg (qcT hp (qcS (hTl hp hp3 (by omega)))
    (qcT hp (z := 2 * fq p 2 - p * fq p 2 ^ 2) hL
      (qcW (qcB hp (qcR hp (2 * fq p 2 - p * fq p 2 ^ 2)) h0) (by ring) (by ring)))))
    (by ring) (by ring)

private lemma harm_third_mod_p2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (harm (p / 3))
      (-(3 / 2 : ℚ) * fq p 3 + (3 / 4 : ℚ) * p * fq p 3 ^ 2 -
        (1 / 6 : ℚ) * p * (legendreSym 3 (p : ℤ) : ℚ) *
          (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 2 := by
  set t1 := p / 3; set t2 := 2 * p / 3; have := pm3 hp hp3; have ht2 : t2 + 1 = p - t1 := by omega
  have hq : ∀ k ∈ Icc 1 (p - 1),
      ((3 * k / p : ℕ) : ℚ) = (if t1 < k then 1 else 0) + if t2 < k then 1 else 0 := fun k hk => by
    rw [mem_Icc] at hk; by_cases c1 : t1 < k
    · by_cases c2 : t2 < k
      · simp [c1, c2, Nat.div_eq_of_lt_le (by omega : 2 * p ≤ 3 * k) (by omega)]; norm_num
      · simp [c1, c2, Nat.div_eq_of_lt_le (by omega : 1 * p ≤ 3 * k) (by omega)]
    · simp [c1, show ¬ t2 < k by omega, Nat.div_eq_of_lt (by omega : 3 * k < p)]
  have h1 : QCong (∑ k ∈ Icc 1 (p - 1), ((3 * k / p : ℕ) : ℚ) / k)
      (-2 * harm t1 - p * harm2 t1) p 2 := by
    rw [show ∑ k ∈ Icc 1 (p - 1), ((3 * k / p : ℕ) : ℚ) / k =
        (∑ k ∈ Icc (t1 + 1) (p - 1), (k : ℚ)⁻¹) + ∑ j ∈ Icc 1 t1, ((p - j : ℕ) : ℚ)⁻¹ by
      rw [← sRf (r := t1) (by omega) fun k => (k : ℚ)⁻¹, ← ht2, ← sTl p t1, ← sTl p t2,
        ← sum_add_distrib]
      exact sum_congr rfl fun k hk => by rw [hq k hk]; split_ifs <;> ring]
    refine qcW (qcA hp (hTl hp hp3 (by omega))
      (y₂ := -harm t1 - p * harm2 t1) ?_) rfl (by ring)
    rw [harm, harm2, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    refine qcSm hp _ _ _ fun j hj => ?_; rw [mem_Icc] at hj; rw [Nat.cast_sub (by omega)]
    simpa using qcong_geom_sub_mod_p2 hp hj.1 (by omega) 1
  have h2 : QCong (∑ k ∈ Icc 1 (p - 1), (((3 * k / p : ℕ) : ℚ) / k) ^ 2) (2 * harm2 t1) p 1 := by
    rw [show ∑ k ∈ Icc 1 (p - 1), (((3 * k / p : ℕ) : ℚ) / k) ^ 2 =
        harm2 (p - 1) - harm2 t1 + 3 * ∑ j ∈ Icc 1 t1, (((p - j : ℕ) : ℚ) ^ 2)⁻¹ by
      rw [show harm2 (p - 1) - harm2 t1 = ∑ k ∈ Icc (t1 + 1) (p - 1), ((k : ℚ) ^ 2)⁻¹ by
        rw [harm2, sSp (a := t1) (by omega), ← harm2, add_sub_cancel_left],
        ← sRf (r := t1) (by omega) fun k => ((k : ℚ) ^ 2)⁻¹, ← ht2, ← sTl p t1, ← sTl p t2,
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_; rw [hq k hk]; split_ifs
      · rw [← inv_pow]; ring
      · rw [← inv_pow]; ring
      · omega
      · ring]
    refine qcW (qcA hp (qcB hp (harm2_pred_mod_p hp hp3) (qcR hp _)) (qcL hp (pN hp 3)
      (qcSm hp _ _ _ fun j hj => qsi2 hp (ic1 hj) (by have := mem_Icc.mp hj; omega))))
      rfl (by rw [harm2]; ring)
  rcases qcP.mp h1, qcP.mp (lehmer_quotient_sum_mod_p2 (d := 3) hp hp3 (by omega) (nd3 hp3)),
    qcP.mp h2, qcP.mp (harm2_third_mod_p hp hp3) with
    ⟨⟨w1, p1', e1⟩, ⟨w2, p2', e2⟩, ⟨w3, p3', e3⟩, ⟨w4, p4', e4⟩⟩
  push_cast at e2; let R := pRg p hp; have i2 := p2i hp3; have i3 := p3i hp3
  exact qcO (R.mul_mem i2 (R.add_mem (R.sub_mem p1' p2') (R.sub_mem
    (R.mul_mem (R.mul_mem i2 i3) p3') (R.mul_mem (pN hp 2) (R.mul_mem i3 p4')))))
    (by linear_combination (e1 - e2 + p / 6 * e3 - 2 * p / 3 * e4) / 2)

private lemma cPrd {p r : ℕ} (hp : p.Prime) (hr : r ≤ p - 1) :
    (((p - 1).choose r : ℕ) : ℚ) = (-1) ^ r * ∏ k ∈ Icc 1 r, (1 + p * -(k : ℚ)⁻¹) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : ((r + 1 : ℕ) : ℚ) * (p - 1).choose (r + 1) = (p - 1 - r : ℕ) * (p - 1).choose r := by
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq (p - 1) r] :
        (r + 1) * (p - 1).choose (r + 1) = (p - 1 - r) * (p - 1).choose r)
    apply mul_left_cancel₀ (by positivity : ((r + 1 : ℕ) : ℚ) ≠ 0)
    rw [hs, ih (by omega), icS, prod_insert (by simp), pow_succ, Nat.cast_sub (by omega),
      Nat.cast_sub hp.pos]; push_cast; field_simp; ring

private lemma morley_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (((p - 1).choose ((p - 1) / 2) : ℕ) : ℚ)
      ((-1 : ℚ) ^ ((p - 1) / 2) * (1 + (p : ℚ) * fq p 2) ^ 2) p 3 := by
  set m := (p - 1) / 2; have hq2 := fqP hp (nd2 hp3); have := p2h hp hp3
  rw [cPrd hp (by omega)]; refine qcL hp (pPw hp (pNg (p1 hp)) m) ?_
  have hex := prod_one_add_p_mod_p3 hp (by omega) (Icc 1 m) (fun k => -(k : ℚ)⁻¹)
    fun k hk => pNg (pIl (ic1 hk) (by have := mem_Icc.mp hk; omega))
  simp only [sum_neg_distrib, neg_sq] at hex; simp_rw [inv_pow] at hex; rw [← harm, ← harm2] at hex
  have hh := harm_half_mod_p2 hp hp3
  have hsq := qcong_sq_of_qcong hp (hmP hp (by omega)) (pMl hp (pZ hp (-2)) hq2)
    (qc12 hp (pPw hp hq2 2) hh)
  exact qcT hp hex (qcW (qcA hp (qcA hp (qcR hp 1) (qcNg (qcMp hh)))
    (qcL hp (p2i hp3) (qcMp (qcMp (qcB hp hsq (harm2_half_mod_p hp hp3))))))
    (by ring) (by push_cast; ring))

private lemma cp_p2 {p k : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p) :
    QCong (((p.choose k : ℕ) : ℚ) / p) ((-1) ^ (k - 1) / k * (1 - p * harm (k - 1))) p 2 := by
  have hid := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
  rw [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hk0] at hid
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
  rw [show ((p.choose k : ℕ) : ℚ) / p = (k : ℚ)⁻¹ * (p - 1).choose (k - 1) by
    field_simp; exact_mod_cast hid.symm, cPrd hp (by omega)]
  have hex := prod_one_add_p_mod_p2 hp (Icc 1 (k - 1)) (fun j => -(j : ℚ)⁻¹)
    fun j hj => pNg (pIl (ic1 hj) (by have := mem_Icc.mp hj; omega))
  rw [sum_neg_distrib, ← harm] at hex
  exact qcW (qcL hp (pIl hk0 hkp) (qcL hp (pPw hp (pNg (p1 hp)) _) hex)) rfl (by ring)

private lemma harm_two_mul_sub_eq {k : ℕ} (hk : 0 < k) :
    2 * harm (2 * k) - harm k = 2 * harm (2 * k - 1) - harm (k - 1) := by
  rcases k with _ | r; · omega
  have : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, harm_succ (2 * r + 1), harm_succ r,
    Nat.add_sub_cancel,
    Nat.add_sub_cancel]; push_cast; field_simp; ring

private lemma harm_half_sub_mod_p {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : k ≤ (p - 1) / 2) :
    QCong (harm ((p - 1) / 2 - k))
      (-2 * fq p 2 + 2 * harm (2 * k) - harm k) p 1 := by
  set m := (p - 1) / 2; have := p2h hp hp3
  induction k with
  | zero => simpa [harm_zero] using qc12 hp (pPw hp (fqP hp (nd2 hp3)) 2) (harm_half_mod_p2 hp hp3)
  | succ r ih =>
    have hs := harm_succ (m - (r + 1)); rw [show m - (r + 1) + 1 = m - r by omega] at hs
    have ht : QCong ((m - r : ℕ) : ℚ)⁻¹ (-2 * ((2 * r + 1 : ℕ) : ℚ)⁻¹) p 1 := qcO
      (pMl hp (pIl (k := m - r) (by omega) (by omega)) (pIl (k := 2 * r + 1) (by omega) (by omega)))
      (by have : ((m - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have : ((2 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have : 2 * ((m - r : ℕ) : ℚ) + ((2 * r + 1 : ℕ) : ℚ) = p :=
            by exact_mod_cast (by omega : 2 * (m - r) + (2 * r + 1) = p)
          field_simp; linarith)
    have h2 := harm_two_mul_sub_eq (k := r + 1) (by omega)
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, harm_succ (2 * r), Nat.add_sub_cancel] at h2
    exact qcW (qcB hp (ih (by omega)) ht) (by linarith) (by linarith)

-- Quadratic extension R[sqrt(-3)] and finite polylogarithm functional equations

private structure Q3R (R : Type*) where
  re : R
  im : R

private lemma q3e {R : Type*} {z w : Q3R R} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

private instance {R : Type*} [CommRing R] : Zero (Q3R R) := ⟨⟨0, 0⟩⟩
private instance {R : Type*} [CommRing R] : One (Q3R R) := ⟨⟨1, 0⟩⟩
private instance {R : Type*} [CommRing R] : Add (Q3R R) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance {R : Type*} [CommRing R] : Neg (Q3R R) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance {R : Type*} [CommRing R] : Sub (Q3R R) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private instance {R : Type*} [CommRing R] : Mul (Q3R R) :=
  ⟨fun z w => ⟨z.re * w.re - 3 * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩

private lemma zRe {R : Type*} [CommRing R] : (0 : Q3R R).re = 0 := rfl
private lemma zIm {R : Type*} [CommRing R] : (0 : Q3R R).im = 0 := rfl
private lemma oRe {R : Type*} [CommRing R] : (1 : Q3R R).re = 1 := rfl
private lemma oIm {R : Type*} [CommRing R] : (1 : Q3R R).im = 0 := rfl
private lemma aRe {R : Type*} [CommRing R] (z w : Q3R R) : (z + w).re = z.re + w.re := rfl
private lemma aIm {R : Type*} [CommRing R] (z w : Q3R R) : (z + w).im = z.im + w.im := rfl
private lemma nRe {R : Type*} [CommRing R] (z : Q3R R) : (-z).re = -z.re := rfl
private lemma nIm {R : Type*} [CommRing R] (z : Q3R R) : (-z).im = -z.im := rfl
private lemma sRe {R : Type*} [CommRing R] (z w : Q3R R) : (z - w).re = z.re - w.re := rfl
private lemma sIm {R : Type*} [CommRing R] (z w : Q3R R) : (z - w).im = z.im - w.im := rfl
private lemma mRe {R : Type*} [CommRing R] (z w : Q3R R) :
    (z * w).re = z.re * w.re - 3 * z.im * w.im := rfl
private lemma mIm {R : Type*} [CommRing R] (z w : Q3R R) :
    (z * w).im = z.re * w.im + z.im * w.re := rfl

private instance {R : Type*} [CommRing R] : CommRing (Q3R R) where
  add := (· + ·); zero := 0; neg := Neg.neg; sub := (· - ·); mul := (· * ·); one := 1
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  add_assoc _ _ _ := q3e (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := q3e (zero_add _) (zero_add _)
  add_zero _ := q3e (add_zero _) (add_zero _)
  add_comm _ _ := q3e (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := q3e (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := q3e (neg_add_cancel _) (neg_add_cancel _)
  left_distrib _ _ _ := q3e (by simp only [mRe, aRe, aIm]; ring)
    (by simp only [mIm, aRe, aIm]; ring)
  right_distrib _ _ _ := q3e (by simp only [mRe, aRe, aIm]; ring)
    (by simp only [mIm, aRe, aIm]; ring)
  zero_mul _ := q3e (by simp only [mRe, zRe, zIm]; ring) (by simp only [mIm, zRe, zIm]; ring)
  mul_zero _ := q3e (by simp only [mRe, zRe, zIm]; ring) (by simp only [mIm, zRe, zIm]; ring)
  mul_assoc _ _ _ := q3e (by simp only [mRe, mIm]; ring) (by simp only [mRe, mIm]; ring)
  one_mul _ := q3e (by simp only [mRe, oRe, oIm]; ring) (by simp only [mIm, oRe, oIm]; ring)
  mul_one _ := q3e (by simp only [mRe, oRe, oIm]; ring) (by simp only [mIm, oRe, oIm]; ring)
  mul_comm _ _ := q3e (by simp only [mRe]; ring) (by simp only [mIm]; ring)

private def q3c {R : Type*} [CommRing R] : R →+* Q3R R where
  toFun a := ⟨a, 0⟩; map_one' := rfl; map_zero' := rfl
  map_mul' _ _ := q3e (by simp only [mRe]; ring) (by simp only [mIm]; ring)
  map_add' _ _ := q3e rfl (add_zero 0).symm

private def q3j {R : Type*} [CommRing R] : Q3R R →+* Q3R R where
  toFun z := ⟨z.re, -z.im⟩; map_one' := q3e rfl neg_zero; map_zero' := q3e rfl neg_zero
  map_mul' _ _ := q3e (by simp only [mRe]; ring) (by simp only [mIm]; ring)
  map_add' z w := q3e rfl (neg_add z.im w.im)

private lemma cRe {R : Type*} [CommRing R] (a : R) : (q3c a).re = a := rfl
private lemma cIm {R : Type*} [CommRing R] (a : R) : (q3c a).im = 0 := rfl
private lemma jRe {R : Type*} [CommRing R] (z : Q3R R) : (q3j z).re = z.re := rfl
private lemma jIm {R : Type*} [CommRing R] (z : Q3R R) : (q3j z).im = -z.im := rfl
private lemma jcE {R : Type*} [CommRing R] (a : R) : q3j (q3c a) = q3c a := q3e rfl neg_zero
private lemma cmR {R : Type*} [CommRing R] (a : R) (z : Q3R R) : (q3c a * z).re = a * z.re := by
  simp only [mRe, cRe, cIm]; ring
private lemma cmI {R : Type*} [CommRing R] (a : R) (z : Q3R R) : (q3c a * z).im = a * z.im := by
  simp only [mIm, cRe, cIm]; ring
private lemma smR {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Q3R R) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum (AddMonoidHom.mk' Q3R.re fun _ _ => rfl) f s
private lemma smI {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → Q3R R) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum (AddMonoidHom.mk' Q3R.im fun _ _ => rfl) f s

private abbrev Q3 := Q3R ℚ

private def Q3P (p : ℕ) (z : Q3) : Prop := PInt p z.re ∧ PInt p z.im
private def Q3C (z w : Q3) (p e : ℕ) : Prop := QCong z.re w.re p e ∧ QCong z.im w.im p e

private def q3Rg (p : ℕ) (hp : p.Prime) : Subring Q3 where
  carrier := Q3P p; one_mem' := ⟨p1 hp, p0 hp⟩; zero_mem' := ⟨p0 hp, p0 hp⟩
  add_mem' h1 h2 := ⟨pAd hp h1.1 h2.1, pAd hp h1.2 h2.2⟩
  neg_mem' h := ⟨pNg h.1, pNg h.2⟩
  mul_mem' h1 h2 := ⟨pSb hp (pMl hp h1.1 h2.1) (pMl hp (pMl hp (pN hp 3) h1.2) h2.2),
    pAd hp (pMl hp h1.1 h2.2) (pMl hp h1.2 h2.1)⟩

private lemma q3p1 {p : ℕ} (hp : p.Prime) : Q3P p 1 := (q3Rg p hp).one_mem
private lemma q3pQ {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : PInt p q) : Q3P p (q3c q) := ⟨hq, p0 hp⟩
private lemma q3pN {p : ℕ} {z : Q3} (h : Q3P p z) : Q3P p (-z) := ⟨pNg h.1, pNg h.2⟩
private lemma q3pB {p : ℕ} (hp : p.Prime) {z w : Q3} : Q3P p z → Q3P p w → Q3P p (z - w) :=
  (q3Rg p hp).sub_mem
private lemma q3pM {p : ℕ} (hp : p.Prime) {z w : Q3} : Q3P p z → Q3P p w → Q3P p (z * w) :=
  (q3Rg p hp).mul_mem
private lemma q3pP {p : ℕ} (hp : p.Prime) {z : Q3} (h : Q3P p z) (n : ℕ) : Q3P p (z ^ n) :=
  (q3Rg p hp).pow_mem h n

private lemma q3T {p e : ℕ} (hp : p.Prime) {a b c : Q3} (h₁ : Q3C a b p e) (h₂ : Q3C b c p e) :
    Q3C a c p e := ⟨qcT hp h₁.1 h₂.1, qcT hp h₁.2 h₂.2⟩
private lemma q3L {p e : ℕ} (hp : p.Prime) {c z w : Q3} (hc : Q3P p c) (h : Q3C z w p e) :
    Q3C (c * z) (c * w) p e :=
  ⟨qcB hp (qcL hp hc.1 h.1) (qcL hp (pMl hp (pN hp 3) hc.2) h.2),
   qcA hp (qcL hp hc.1 h.2) (qcL hp hc.2 h.1)⟩
private lemma q3Sm {p e : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f g : ι → Q3)
    (h : ∀ i ∈ s, Q3C (f i) (g i) p e) : Q3C (∑ i ∈ s, f i) (∑ i ∈ s, g i) p e :=
  ⟨by simp only [smR]; exact qcSm hp s _ _ fun i hi => (h i hi).1,
   by simp only [smI]; exact qcSm hp s _ _ fun i hi => (h i hi).2⟩

private def q3S (p : ℕ) (f : ℕ → ℚ) (x : Q3) : Q3 := ∑ k ∈ Icc 1 (p - 1), q3c (f k) * x ^ k
private def q3L1 (p : ℕ) (x : Q3) : Q3 := q3S p (fun k => (k : ℚ)⁻¹) x
private def q3L2 (p : ℕ) (x : Q3) : Q3 := ∑ k ∈ Icc 1 (p - 1), q3c ((k : ℚ) ^ 2)⁻¹ * x ^ k
private def q3G (p : ℕ) (x : Q3) : Q3 := q3S p (fun k => harm (k - 1) / k) x
private def q3Qp (p : ℕ) (x : Q3) : Q3 := q3c (p : ℚ)⁻¹ * (x ^ p + (1 - x) ^ p - 1)

private lemma q3Sp {p : ℕ} (hp : p.Prime) {f : ℕ → ℚ} (hf : ∀ k, 0 < k → k < p → PInt p (f k))
    {x : Q3} (hx : Q3P p x) : Q3P p (q3S p f x) :=
  sum_mem (S := q3Rg p hp) fun k hk => q3pM hp (q3pQ hp (hf k (ic1 hk) (icp hk))) (q3pP hp hx k)
private lemma q3L1p {p : ℕ} (hp : p.Prime) {x : Q3} : Q3P p x → Q3P p (q3L1 p x) :=
  q3Sp hp fun _ => pIl
private lemma q3L2p {p : ℕ} (hp : p.Prime) {x : Q3} : Q3P p x → Q3P p (q3L2 p x) :=
  q3Sp hp fun _ => pI2 hp
private lemma q3L2_j (p : ℕ) (z : Q3) : q3L2 p (q3j z) = q3j (q3L2 p z) := by
  simp only [q3L2, map_sum, map_mul, map_pow, jcE]

private def rQ3 (p : ℕ) (z : Q3) : Q3R (ZMod p) := ⟨redQ p z.re, redQ p z.im⟩

private def r3H {p : ℕ} (hp : p.Prime) : q3Rg p hp →+* Q3R (ZMod p) where
  toFun z := rQ3 p z.1
  map_one' := q3e (redQ_one hp) (redQ_zero hp)
  map_zero' := q3e (redQ_zero hp) (redQ_zero hp)
  map_add' z w := q3e (rAd hp z.2.1 w.2.1) (rAd hp z.2.2 w.2.2)
  map_mul' z w := q3e (by
      change redQ p (z.1.re * w.1.re - (3 : ℕ) * z.1.im * w.1.im) = _
      rw [redQ_sub hp (pMl hp z.2.1 w.2.1) (pMl hp (pMl hp (pN hp 3) z.2.2) w.2.2),
        redQ_mul hp z.2.1 w.2.1, redQ_mul hp (pMl hp (pN hp 3) z.2.2) w.2.2,
        redQ_mul hp (pN hp 3) z.2.2, redQ_nat hp 3, Nat.cast_ofNat]; rfl)
    (by change redQ p (z.1.re * w.1.im + z.1.im * w.1.re) = _
        rw [rAd hp (pMl hp z.2.1 w.2.2) (pMl hp z.2.2 w.2.1),
          redQ_mul hp z.2.1 w.2.2, redQ_mul hp z.2.2 w.2.1]; rfl)

private lemma r3c {p : ℕ} (hp : p.Prime) (q : ℚ) : rQ3 p (q3c q) = q3c (redQ p q) :=
  q3e rfl (redQ_zero hp)
private lemma r3N {p : ℕ} (hp : p.Prime) {z : Q3} (hz : Q3P p z) : rQ3 p (-z) = -rQ3 p z :=
  (r3H hp).map_neg ⟨z, hz⟩
private lemma r3M {p : ℕ} (hp : p.Prime) {z w : Q3} (hz : Q3P p z) (hw : Q3P p w) :
    rQ3 p (z * w) = rQ3 p z * rQ3 p w := (r3H hp).map_mul ⟨z, hz⟩ ⟨w, hw⟩
private lemma r3P {p : ℕ} (hp : p.Prime) {z : Q3} (hz : Q3P p z) (n : ℕ) :
    rQ3 p (z ^ n) = rQ3 p z ^ n := (r3H hp).map_pow ⟨z, hz⟩ n
private lemma r31s {p : ℕ} (hp : p.Prime) {x : Q3} (hx : Q3P p x) :
    1 - rQ3 p x = rQ3 p (1 - x) := ((r3H hp).map_one ▸ (r3H hp).map_sub 1 ⟨x, hx⟩).symm
private lemma r3Sm {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → Q3)
    (hf : ∀ i ∈ s, Q3P p (f i)) : rQ3 p (∑ i ∈ s, f i) = ∑ i ∈ s, rQ3 p (f i) :=
  q3e (by simp only [rQ3, smR]; exact rSm hp s _ fun i hi => (hf i hi).1)
    (by simp only [rQ3, smI]; exact rSm hp s _ fun i hi => (hf i hi).2)

private lemma q3c1 {p : ℕ} (hp : p.Prime) {z w : Q3} (hz : Q3P p z) (hw : Q3P p w) :
    Q3C z w p 1 ↔ rQ3 p z = rQ3 p w :=
  ⟨fun h => q3e ((qc1 hp hz.1 hw.1).mp h.1) ((qc1 hp hz.2 hw.2).mp h.2),
   fun h => ⟨(qc1 hp hz.1 hw.1).mpr (congr_arg Q3R.re h),
     (qc1 hp hz.2 hw.2).mpr (congr_arg Q3R.im h)⟩⟩

private noncomputable def pS (p : ℕ) (c : ℕ → ZMod p) : (ZMod p)[X] :=
  ∑ k ∈ Icc 1 (p - 1), C (c k) * X ^ k
private noncomputable def pL1 (p : ℕ) : (ZMod p)[X] := pS p fun k => (k : ZMod p)⁻¹
private noncomputable def pL2 (p : ℕ) : (ZMod p)[X] := pS p fun k => ((k : ZMod p) ^ 2)⁻¹

private lemma pSc {p : ℕ} (c : ℕ → ZMod p) {n : ℕ} (hn : p ≤ n) : (pS p c).coeff n = 0 := by
  rw [pS, finsetSum_coeff]
  exact sum_eq_zero fun k hk => by rw [coeff_C_mul_X_pow, if_neg ((icp hk).trans_le hn).ne']
private lemma pScc {p : ℕ} (c : ℕ → ZMod p) {V : (ZMod p)[X]} (hV : V.natDegree ≤ 1) {n : ℕ}
    (hn : p ≤ n) : ((pS p c).comp V).coeff n = 0 := by
  rw [pS, Polynomial.sum_comp, finsetSum_coeff]
  refine sum_eq_zero fun k hk => coeff_eq_zero_of_natDegree_lt ?_
  rw [mul_comp, C_comp, pow_comp, X_comp]
  have := (natDegree_C_mul_le (c k) (V ^ k)).trans
    (natDegree_pow_le.trans (Nat.mul_le_mul_left k hV)); have := icp hk; omega
private lemma pS0 {p : ℕ} (c : ℕ → ZMod p) : (pS p c).eval 0 = 0 := by
  simp only [pS, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_eq_zero fun k hk => by simp [zero_pow (ic1 hk).ne']

private lemma evS {p : ℕ} (hp : p.Prime) {f : ℕ → ℚ} {c : ℕ → ZMod p}
    (hf : ∀ k, 0 < k → k < p → PInt p (f k)) (hc : ∀ k, 0 < k → k < p → redQ p (f k) = c k)
    {x : Q3} (hx : Q3P p x) : (pS p c).eval₂ q3c (rQ3 p x) = rQ3 p (q3S p f x) := by
  rw [pS, q3S, eval₂_finsetSum, r3Sm hp _ _ fun k hk =>
    q3pM hp (q3pQ hp (hf k (ic1 hk) (icp hk))) (q3pP hp hx k)]
  exact sum_congr rfl fun k hk => by
    simp [eval₂_mul, r3M hp (q3pQ hp (hf k (ic1 hk) (icp hk))) (q3pP hp hx k), r3c hp,
      hc k (ic1 hk) (icp hk), r3P hp hx k]

private lemma pEq {p : ℕ} (hp : p.Prime) {P Q : (ZMod p)[X]} (a : ZMod p)
    (hP : ∀ n, p ≤ n → P.coeff n = 0) (hQ : ∀ n, p ≤ n → Q.coeff n = 0)
    (ha : P.eval a = Q.eval a) (hd : P.derivative = Q.derivative) : P = Q := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : P - Q = C ((P - Q).coeff 0) := by
    ext (_ | m); · simp
    rw [coeff_C_succ, coeff_sub, sub_eq_zero]
    by_cases h : m + 1 < p
    · exact mul_right_cancel₀ (zn0 (by omega) h)
        (by simpa [coeff_derivative] using congr_arg (·.coeff m) hd)
    · rw [hP _ (by omega), hQ _ (by omega)]
  have h0 := congr_arg (eval a) hc; rw [eval_sub, ha, sub_self, eval_C] at h0
  exact sub_eq_zero.mp (by rw [hc, ← h0, C_0])

private lemma pZ2 {p : ℕ} (hp : p.Prime) {P : (ZMod p)[X]} (hP : ∀ n, 2 * p ≤ n → P.coeff n = 0)
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) (hd : P.derivative = 0) : P = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hf : P = C (P.coeff 0) + C (P.coeff p) * X ^ p := by
    ext n; simp only [coeff_add, coeff_C, coeff_C_mul_X_pow]
    by_cases a : n = 0; · subst a; simp [hp.ne_zero.symm]
    by_cases b : n = p; · subst b; simp [hp.ne_zero]
    simp only [a, b, ↓reduceIte, add_zero]
    by_cases c : 2 * p ≤ n; · exact hP n c
    rcases n with _ | m; · omega
    have hm := congr_arg (·.coeff m) hd; simp only [coeff_derivative, coeff_zero] at hm
    refine (mul_eq_zero.mp hm).resolve_right fun hz => ?_
    rcases (ZMod.natCast_eq_zero_iff (m + 1) p).mp (by simpa using hz) with ⟨_ | _ | q, _⟩ <;>
      [omega; omega; nlinarith]
  have c0 : P.coeff 0 = 0 := by rw [hf] at h0; simpa [zero_pow hp.ne_zero] using h0
  rw [hf, c0] at h1 ⊢; simp [show P.coeff p = 0 by simpa using h1]

private lemma oX0 {p : ℕ} [Fact p.Prime] : (1 - X : (ZMod p)[X]) ≠ 0 :=
  fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_arg (eval 0) h)
private lemma xpE {p : ℕ} (hp : p.Prime) : (X : (ZMod p)[X]) * X ^ (p - 1) = X ^ p := by
  rw [← pow_succ', Nat.sub_add_cancel hp.pos]
private lemma oxpE {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime] :
    (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
  rw [← pow_succ', Nat.sub_add_cancel hp.pos, sub_eq_add_neg, add_pow_char, one_pow,
    (oddP hp hp3).neg_pow, ← sub_eq_add_neg]
private lemma d1X {p : ℕ} : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!

private lemma pL1_1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (pL1 p).eval 1 = 0 := by
  rw [← rHp hp hp3, harm, rSm hp _ _ fun _ hk => pIl (ic1 hk) (icp hk), pL1, pS, eval_finsetSum]
  exact sum_congr rfl fun k hk => by simp [rIn hp (ic1 hk) (icp hk)]

private lemma pL2_1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (pL2 p).eval 1 = 0 := by
  rw [← show redQ p (harm2 (p - 1)) = 0 by simpa [redQ_zero hp] using
    (qc1 hp (h2P hp (by omega)) (p0 hp)).mp (harm2_pred_mod_p hp hp3), harm2,
    rSm hp _ _ fun _ hk => pI2 hp (ic1 hk) (icp hk), pL2, pS, eval_finsetSum]
  exact sum_congr rfl fun k hk => by simp [rI2 hp (ic1 hk) (icp hk)]

private lemma pSd {p : ℕ} [Fact p.Prime] (a : ℕ → ZMod p) :
    (pS p fun k => a k * (k : ZMod p)⁻¹).derivative =
      ∑ j ∈ range (p - 1), C (a (j + 1)) * X ^ j := by
  rw [pS, derivative_sum]
  refine sum_bij (fun k _ => k - 1) (fun _ h => by simp_all; omega)
    (fun _ h₁ _ h₂ _ => by simp_all; omega)
    (fun j h => ⟨j + 1, by rw [mem_range] at h; rw [mem_Icc]; omega, rfl⟩) fun k hk => ?_
  rw [derivative_C_mul_X_pow, mul_assoc, inv_mul_cancel₀ (zn0 (ic1 hk) (icp hk)), mul_one,
    Nat.sub_add_cancel (ic1 hk)]

private lemma pPart {p : ℕ} [Fact p.Prime] (a : ℕ → ZMod p) (ha0 : a 0 = 0) :
    (1 - X) * (pS p fun k => a (k - 1) * (k : ZMod p)⁻¹).derivative =
      pS p (fun k => a k - a (k - 1)) - C (a (p - 1)) * X ^ (p - 1) := by
  rw [pSd]; simp only [Nat.add_sub_cancel]
  have h1 := sum_range_succ' (fun j => C (a j) * X ^ j) (p - 1)
  have h2 := sum_range_succ (fun j => C (a j) * X ^ j) (p - 1)
  rw [ha0, C_0, zero_mul, add_zero] at h1
  have hs : pS p (fun k => a k - a (k - 1)) =
      ∑ j ∈ range (p - 1), (C (a (j + 1)) - C (a j)) * X ^ (j + 1) :=
    sum_bij (fun k _ => k - 1) (fun _ h => by simp_all; omega)
      (fun _ h₁ _ h₂ _ => by simp_all; omega)
      (fun j h => ⟨j + 1, by rw [mem_range] at h; rw [mem_Icc]; omega, rfl⟩)
      fun k hk => by simp [C_sub, Nat.sub_add_cancel (ic1 hk)]
  simp_rw [sub_mul] at hs; rw [sum_sub_distrib] at hs
  rw [sub_mul, one_mul, mul_sum, hs, show ∑ j ∈ range (p - 1), X * (C (a j) * X ^ j) =
    ∑ j ∈ range (p - 1), C (a j) * X ^ (j + 1) from sum_congr rfl fun _ _ => by rw [pow_succ]; ring]
  linear_combination h1 - h2

private lemma pL1d {p : ℕ} [Fact p.Prime] : (1 - X) * (pL1 p).derivative = 1 - X ^ (p - 1) := by
  have hd := pSd (p := p) fun _ => 1; simp only [one_mul, C_1] at hd
  rw [pL1, hd]; linear_combination -mul_geom_sum (X : (ZMod p)[X]) (p - 1)

private lemma pL2d {p : ℕ} [Fact p.Prime] : X * (pL2 p).derivative = pL1 p := by
  rw [show pL2 p = pS p fun k => (k : ZMod p)⁻¹ * (k : ZMod p)⁻¹ by simp only [pL2, sq, mul_inv],
    pSd, mul_sum, pL1, pS]
  exact sum_bij (fun j _ => j + 1) (fun _ h => by rw [mem_range] at h; rw [mem_Icc]; omega)
    (fun _ _ _ _ => Nat.succ.inj)
    (fun k h => ⟨k - 1, by simp_all; omega, Nat.sub_add_cancel (ic1 h)⟩)
    fun _ _ => by rw [pow_succ]; ring

private lemma pL1_1s {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : (pL1 p).comp (1 - X) = pL1 p := by
  have : Fact p.Prime := ⟨hp⟩
  refine pEq hp 0 (fun _ => pScc _ d1X) (fun _ => pSc _)
    (by have z : (pL1 p).eval 0 = 0 := pS0 _; simp [pL1_1 hp hp3, z])
    (mul_left_cancel₀ (mul_ne_zero X_ne_zero oX0) ?_)
  have h1 := congr_arg (·.comp (1 - X)) (pL1d (p := p))
  simp only [mul_comp, sub_comp, one_comp, X_comp, pow_comp, sub_sub_cancel] at h1
  rw [derivative_comp, derivative_sub, derivative_one, derivative_X, zero_sub, neg_one_mul,
    show X * (1 - X) * -(pL1 p).derivative.comp (1 - X) =
      -(1 - X) * (X * (pL1 p).derivative.comp (1 - X)) by ring, h1, mul_assoc, pL1d]
  linear_combination oxpE hp hp3 + xpE hp

private lemma pL2_cd {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime] :
    (1 - X) * (pL2 p).derivative.comp (1 - X) = pL1 p := by
  have h := congr_arg (·.comp (1 - X)) (pL2d (p := p))
  rwa [mul_comp, X_comp, pL1_1s hp hp3] at h

private lemma pG_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    pS p (fun k => redQ p (harm (k - 1)) * (k : ZMod p)⁻¹) = -((pL2 p).comp (1 - X)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine pEq hp 0 (fun _ => pSc _) (fun _ h => by simp [pL2, pScc _ d1X h])
    (by simp [pS0, pL2_1 hp hp3]) (mul_left_cancel₀ oX0 ?_)
  rw [derivative_neg, derivative_comp, derivative_sub, derivative_one, derivative_X, zero_sub,
    neg_one_mul, neg_neg, pL2_cd hp hp3,
    pPart (fun j => redQ p (harm j)) (by rw [harm_zero, redQ_zero hp]),
    rHp hp hp3, C_0, zero_mul, sub_zero, pL1]
  refine sum_congr rfl fun k hk => ?_; congr 2; dsimp only
  have hk' : harm k = harm (k - 1) + (k : ℚ)⁻¹ := by
    simpa [Nat.sub_add_cancel (ic1 hk)] using harm_succ (k - 1)
  rw [hk', rAd hp (hmP hp (by have := icp hk; omega)) (pIl (ic1 hk) (icp hk)),
    rIn hp (ic1 hk) (icp hk), add_sub_cancel_left]

private lemma p_C4 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    C (2 : ZMod p)⁻¹ * pL1 p ^ 2 + X ^ p * pL2 p + (1 - X ^ p) * (pL2 p).comp (1 - X) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2Z : (2 : ZMod p) ≠ 0 := by exact_mod_cast zi0 (nd2 hp3)
  have z1 : (pL1 p).eval 0 = 0 := pS0 _; have z2 : (pL2 p).eval 0 = 0 := pS0 _
  refine pZ2 hp (fun n hn => ?_) (by simp [zero_pow hp.ne_zero, pL2_1 hp hp3, z1, z2])
    (by simp [pL1_1 hp hp3, pL2_1 hp hp3, z2]) (mul_left_cancel₀ oX0 ?_)
  · have h1 : (C (2 : ZMod p)⁻¹ * pL1 p ^ 2).coeff n = 0 := by
      by_cases h0 : pL1 p = 0; · simp [h0]
      have : (pL1 p).natDegree < p := (natDegree_lt_iff_degree_lt h0).mpr
        ((degree_lt_iff_coeff_zero _ _).mpr fun _ => pSc _)
      have := (natDegree_C_mul_le (2 : ZMod p)⁻¹ (pL1 p ^ 2)).trans natDegree_pow_le
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [sub_mul, h1, coeff_X_pow_mul', show p ≤ n by omega, pL2, pSc _ (show p ≤ n - p by omega),
      pScc _ d1X (show p ≤ n by omega), pScc _ d1X (show p ≤ n - p by omega)]
  · have hxp : (X ^ p : (ZMod p)[X]).derivative = 0 := by simp [derivative_X_pow]
    simp only [derivative_add, derivative_mul, derivative_sub, derivative_comp, derivative_pow,
      derivative_C, derivative_one, derivative_X, hxp, zero_mul, zero_add, sub_zero,
      mul_zero, show 2 - 1 = 1 from rfl, pow_one]
    rw [show C (2 : ZMod p)⁻¹ * (C ((2 : ℕ) : ZMod p) * pL1 p * (pL1 p).derivative) =
        pL1 p * (pL1 p).derivative by
          rw [← mul_assoc, ← mul_assoc, ← C_mul, Nat.cast_ofNat, inv_mul_cancel₀ h2Z, C_1, one_mul],
      show X ^ p * (pL2 p).derivative = X ^ (p - 1) * pL1 p by
        rw [← pL2d, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]]
    linear_combination pL1 p * pL1d (p := p) - (1 - X ^ p) * pL2_cd hp hp3 - pL1 p * xpE hp

private def altH (n : ℕ) : ℚ := ∑ i ∈ Icc 1 n, (-1 : ℚ) ^ i / i
private lemma altH_s (n : ℕ) : altH (n + 1) = altH n + (-1) ^ (n + 1) / (n + 1 : ℕ) := by
  rw [altH, altH, icS, sum_insert (by simp), add_comm]
private lemma altHp {p n : ℕ} (hp : p.Prime) (hn : n < p) : PInt p (altH n) :=
  pSm hp _ _ fun i hi => div_eq_mul_inv ((-1 : ℚ) ^ i) i ▸
    pMl hp (pPw hp (pNg (p1 hp)) i) (pIl (ic1 hi) (lt_of_le_of_lt (mem_Icc.mp hi).2 hn))

private lemma altH_eq : ∀ n : ℕ, altH n = harm (n / 2) - harm n
  | 0 => by simp [altH, harm_zero]
  | r + 1 => by
    rw [altH_s, altH_eq r, harm_succ]
    rcases Nat.even_or_odd (r + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs := harm_succ (k - 1); rw [show k - 1 + 1 = k by omega] at hs
      rw [show (r + 1) / 2 = k by omega, show r / 2 = k - 1 by omega, Even.neg_one_pow ⟨k, hk⟩, hs,
        show ((r + 1 : ℕ) : ℚ) = 2 * k by rw [hk]; push_cast; ring]; field_simp; ring
    · rw [show (r + 1) / 2 = r / 2 by omega, Odd.neg_one_pow ⟨k, hk⟩]; ring

private lemma rAlt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    redQ p (altH (p - 1)) = -2 * redQ p (fq p 2) := by
  have hq2 := fqP hp (nd2 hp3)
  rw [altH_eq, redQ_sub hp (hmP hp (by omega)) (hmP hp (by omega)), rHp hp hp3, sub_zero,
    (qc1 hp (hmP hp (by omega)) (pMl hp (pZ hp (-2)) hq2)).mp
      (qc12 hp (pPw hp hq2 2) (by push_cast; exact harm_half_mod_p2 hp hp3)),
    redQ_mul hp (pZ hp (-2)) hq2, redQ_int hp (-2)]; simp

private lemma r_alt_t {p k : ℕ} (hp : p.Prime) (h1 : 0 < k) (h2 : k < p) :
    redQ p ((-1 : ℚ) ^ k / k) = (-1) ^ k * (k : ZMod p)⁻¹ := by
  rw [div_eq_mul_inv, redQ_mul hp (pPw hp (pNg (p1 hp)) k) (pIl h1 h2), rPw hp (pNg (p1 hp)),
    rNg hp (p1 hp), redQ_one hp, rIn hp h1 h2]

private lemma pL1_hf {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    C (2 : ZMod p) * (pL1 p).comp (C 2⁻¹ * (1 - X)) =
      pL1 p + (pL1 p).comp (-X) + C (2 * redQ p (fq p 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2Z : (2 : ZMod p) ≠ 0 := by exact_mod_cast zi0 (nd2 hp3)
  set U : (ZMod p)[X] := C 2⁻¹ * (1 - X)
  have hU : U.natDegree ≤ 1 := by dsimp only [U]; compute_degree!
  have hm : (pL1 p).eval (-1) = -2 * redQ p (fq p 2) := by
    rw [← rAlt hp hp3, altH, rSm hp _ _ fun k hk => div_eq_mul_inv ((-1 : ℚ) ^ k) k ▸
      pMl hp (pPw hp (pNg (p1 hp)) k) (pIl (ic1 hk) (icp hk)), pL1, pS, eval_finsetSum]
    exact sum_congr rfl fun k hk => by
      simp only [eval_mul, eval_C, eval_pow, eval_X, r_alt_t hp (ic1 hk) (icp hk), mul_comm]
  refine pEq hp 1 (fun _ h => by simp [pL1, pScc _ hU h])
    (fun n h => by simp [pL1, pSc _ h, pScc _ (by compute_degree! : (-X : _).natDegree ≤ 1) h,
      coeff_C, show n ≠ 0 by omega])
    (by have z1 : (pL1 p).eval 0 = 0 := pS0 _; simp [U, pL1_1 hp hp3, hm, z1])
    (mul_left_cancel₀ (mul_ne_zero (oX0 (p := p)) fun h : (1 + X : (ZMod p)[X]) = 0 =>
      (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congr_arg (eval 0) h)) ?_)
  have hdU := congr_arg (·.comp U) (pL1d (p := p))
  have h1U : 1 - U = C 2⁻¹ * (1 + X) := by
    rw [sub_eq_iff_eq_add, ← mul_add, show (1 + X + (1 - X) : (ZMod p)[X]) = C 2 by
      rw [C_ofNat]; ring, ← C_mul, inv_mul_cancel₀ h2Z, C_1]
  have hUp : U ^ (p - 1) = (1 - X) ^ (p - 1) := by
    rw [mul_pow, ← C_pow, ZMod.pow_card_sub_one_eq_one (inv_ne_zero h2Z), C_1, one_mul]
  simp only [mul_comp, sub_comp, one_comp, X_comp, pow_comp, h1U, hUp] at hdU
  have hdN := congr_arg (·.comp (-X)) (pL1d (p := p))
  simp only [mul_comp, sub_comp, one_comp, X_comp, pow_comp, sub_neg_eq_add,
    show (-X : (ZMod p)[X]) ^ (p - 1) = X ^ (p - 1) from
      Even.neg_pow ⟨(p - 1) / 2, by have := p2h hp hp3; omega⟩ X] at hdN
  simp only [U, derivative_add, derivative_mul, derivative_comp, derivative_sub, derivative_neg,
    derivative_C, derivative_one, derivative_X, zero_mul, zero_add, zero_sub, add_zero,
    mul_neg, mul_one, neg_one_mul]
  rw [show (1 - X) * (1 + X) * (C 2 * (-C 2⁻¹ * (pL1 p).derivative.comp (C 2⁻¹ * (1 - X)))) =
      -C 2 * (1 - X) * (C 2⁻¹ * (1 + X) * (pL1 p).derivative.comp U) by ring, hdU, C_ofNat,
    show (1 - X) * (1 + X) * ((pL1 p).derivative + -(pL1 p).derivative.comp (-X)) =
      (1 + X) * ((1 - X) * (pL1 p).derivative) - (1 - X) * ((1 + X) * (pL1 p).derivative.comp (-X))
      by ring, pL1d, hdN]
  linear_combination 2 * oxpE hp hp3 + 2 * xpE hp

private lemma pB_m1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    pS p (fun j => redQ p (altH (j - 1)) * (j : ZMod p)⁻¹) =
      -C 2 * (pL2 p).comp (C 2⁻¹ * (1 - X)) + (pL2 p).comp (1 - X) -
        C (2 * redQ p (fq p 2)) * pL1 p - C (redQ p (fq p 2) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2Z : (2 : ZMod p) ≠ 0 := by exact_mod_cast zi0 (nd2 hp3)
  set q2 := redQ p (fq p 2); set U : (ZMod p)[X] := C 2⁻¹ * (1 - X)
  have hU : U.natDegree ≤ 1 := by dsimp only [U]; compute_degree!
  have hL1 := mul_left_cancel₀ h2Z (by simpa [pL1, pS0] using congr_arg (eval 0) (pL1_hf hp hp3))
  have hc4 := congr_arg (eval (2 : ZMod p)⁻¹) (p_C4 hp hp3)
  simp only [eval_add, eval_mul, eval_sub, eval_comp, eval_pow, eval_C, eval_one, eval_X, eval_zero,
    pL1, show (1 : ZMod p) - 2⁻¹ = 2⁻¹ by field_simp; ring, ZMod.pow_card, hL1] at hc4
  have h22 : (2 : ZMod p)⁻¹ + 2⁻¹ = 1 := by field_simp; ring
  have hL2 : (pL2 p).eval 2⁻¹ = -2⁻¹ * q2 ^ 2 := by
    linear_combination hc4 - (pL2 p).eval 2⁻¹ * h22
  refine pEq hp 0 (fun _ => pSc _) (fun n h => by simp only [neg_mul, coeff_sub, coeff_add,
      coeff_neg, coeff_C_mul, pL1, pL2, pScc _ hU h, pScc _ d1X h, pSc _ h, coeff_C,
      if_neg (show n ≠ 0 by omega), mul_zero, neg_zero, add_zero, sub_zero])
    (by have z1 : (pL1 p).eval 0 = 0 := pS0 _
        simp only [U, eval_sub, eval_add, eval_mul, eval_neg, eval_comp, eval_C, eval_one, eval_X,
          sub_zero, mul_one, hL2, pL2_1 hp hp3, z1, pS0]; field_simp; ring)
    (mul_left_cancel₀ oX0 ?_)
  have h2U : U * (pL2 p).derivative.comp U = (pL1 p).comp U := by
    simpa [mul_comp] using congr_arg (·.comp U) (pL2d (p := p))
  have hdU : U.derivative = -C 2⁻¹ := by simp [U]
  have hr : (1 - X) * (-C 2 * (pL2 p).comp U + (pL2 p).comp (1 - X) - C (2 * q2) * pL1 p -
      C (q2 ^ 2)).derivative = (pL1 p).comp (-X) + C (2 * q2) * X ^ (p - 1) := by
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_neg, derivative_comp,
      derivative_C, derivative_one, derivative_X, hdU, zero_mul, zero_add, sub_zero]
    calc _ = C 2 * (U * (pL2 p).derivative.comp U) - (1 - X) * (pL2 p).derivative.comp (1 - X) -
          C (2 * q2) * ((1 - X) * (pL1 p).derivative) := by dsimp only [U]; ring
      _ = _ := by rw [h2U, pL2_cd hp hp3, pL1d, pL1_hf hp hp3]; ring
  rw [hr, pPart (fun j => redQ p (altH j)) (by simp [altH, redQ_zero hp]), rAlt hp hp3,
    show pS p (fun k => redQ p (altH k) - redQ p (altH (k - 1))) = (pL1 p).comp (-X) by
      simp only [pL1, pS, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
      refine sum_congr rfl fun k hk => ?_
      rw [show altH k = altH (k - 1) + (-1) ^ k / k by
          simpa [Nat.sub_add_cancel (ic1 hk)] using altH_s (k - 1),
        rAd hp (altHp hp (by have := icp hk; omega)) (div_eq_mul_inv ((-1 : ℚ) ^ k) k ▸
          pMl hp (pPw hp (pNg (p1 hp)) k) (pIl (ic1 hk) (icp hk))), add_sub_cancel_left,
        r_alt_t hp (ic1 hk) (icp hk), C_mul, C_pow, C_neg, C_1, mul_comm ((-1) ^ k), mul_assoc,
        ← mul_pow, neg_one_mul]]
  simp only [q2, C_mul, C_neg, C_ofNat]; ring

private lemma ev1 {p : ℕ} (hp : p.Prime) {x : Q3} :
    Q3P p x → (pL1 p).eval₂ q3c (rQ3 p x) = rQ3 p (q3L1 p x) :=
  evS hp (fun _ => pIl) fun _ => rIn hp
private lemma ev2 {p : ℕ} (hp : p.Prime) {x : Q3} :
    Q3P p x → (pL2 p).eval₂ q3c (rQ3 p x) = rQ3 p (q3L2 p x) :=
  evS hp (fun _ => pI2 hp) fun _ => rI2 hp

private lemma q3G_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : Q3} (hx : Q3P p x) :
    Q3C (q3G p x) (-q3L2 p (1 - x)) p 1 := by
  have h1x := q3pB hp (q3p1 hp) hx
  have hf : ∀ k, 0 < k → k < p → PInt p (harm (k - 1) / k) := fun k h1 h2 =>
    div_eq_mul_inv (harm (k - 1)) k ▸ pMl hp (hmP hp (by omega)) (pIl h1 h2)
  rw [q3G, q3c1 hp (q3Sp hp hf hx) (q3pN (q3L2p hp h1x)), ← evS hp hf (fun k h1 h2 => by
    rw [div_eq_mul_inv, redQ_mul hp (hmP hp (by omega)) (pIl h1 h2), rIn hp h1 h2]) hx,
    pG_eq hp hp3, eval₂_neg, eval₂_comp, eval₂_sub, eval₂_one, eval₂_X, r31s hp hx, ev2 hp h1x,
    r3N hp (q3L2p hp h1x)]

private lemma q3_C2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : Q3} (hx : Q3P p x) :
    Q3C (q3Qp p x) (-q3L1 p (1 - x) - q3c (p : ℚ) * q3L2 p x) p 2 := by
  have h1x := q3pB hp (q3p1 hp) hx
  have hb := (Commute.all (-(1 - x)) (1 : Q3)).add_pow p
  rw [show -(1 - x) + 1 = x by ring, sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
    Nat.cast_one, mul_one, mul_one, (oddP hp hp3).neg_pow, ← Nat.sub_add_cancel hp.pos, rgS,
    sum_insert (by simp), Nat.sub_add_cancel hp.pos, pow_zero, one_pow, Nat.choose_zero_right,
    Nat.cast_one, mul_one] at hb
  have hbin : q3Qp p x = q3S p (fun k => (p.choose k : ℚ) / p * (-1) ^ k) (1 - x) := by
    rw [q3Qp, show x ^ p + (1 - x) ^ p - 1 =
      ∑ k ∈ Icc 1 (p - 1), (-(1 - x)) ^ k * 1 ^ (p - k) * (p.choose k : Q3) by
        linear_combination hb, mul_sum, q3S]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← map_natCast q3c,
      show (-1 : Q3) = q3c (-1) from rfl, ← map_pow, div_eq_mul_inv, map_mul, map_mul]; ring
  have hst : Q3C (q3Qp p x) (-q3L1 p (1 - x) + q3c (p : ℚ) * q3G p (1 - x)) p 2 := by
    rw [hbin, show -q3L1 p (1 - x) + q3c (p : ℚ) * q3G p (1 - x) =
        q3S p (fun k => -(k : ℚ)⁻¹ * (1 - p * harm (k - 1))) (1 - x) by
      simp only [q3L1, q3G, q3S, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => q3e (by simp only [aRe, nRe, cmR]; ring)
        (by simp only [aIm, nIm, cmI]; ring)]
    refine q3Sm hp _ _ _ fun k hk => ?_
    have hc := qcW (qcRt hp (pPw hp (pNg (p1 hp)) k) (cp_p2 hp (ic1 hk) (icp hk))) rfl
      (by rw [mul_right_comm, div_mul_eq_mul_div, ← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by
        have := ic1 hk; omega, Odd.neg_one_pow ⟨k - 1, rfl⟩, neg_div, one_div])
    simpa only [mul_comm] using q3L hp (q3pP hp h1x k) (⟨hc, qcR hp 0⟩ : Q3C (q3c _) (q3c _) p 2)
  have hG := q3G_p hp hp3 h1x; rw [sub_sub_cancel] at hG
  exact q3T hp hst ⟨qcW (qcA hp (qcR hp (-q3L1 p (1 - x)).re) (qcMp hG.1))
      (by simp only [aRe, cmR]) (by simp only [sRe, nRe, cmR]; ring),
    qcW (qcA hp (qcR hp (-q3L1 p (1 - x)).im) (qcMp hG.2))
      (by simp only [aIm, cmI]) (by simp only [sIm, nIm, cmI]; ring)⟩

private lemma q3Qpp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : Q3} (hx : Q3P p x) :
    Q3P p (q3Qp p x) := by
  have hr := q3pB hp (q3pN (q3L1p hp (q3pB hp (q3p1 hp) hx)))
    (q3pM hp (q3pQ hp (pN hp p)) (q3L2p hp hx))
  exact ⟨pQc hp hr.1 (q3_C2 hp hp3 hx).1, pQc hp hr.2 (q3_C2 hp hp3 hx).2⟩

private lemma q3_C4 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : Q3} (hx : Q3P p x) :
    Q3C (q3c (1 / 2) * q3Qp p x ^ 2) (-(x ^ p * q3L2 p x) - (1 - x ^ p) * q3L2 p (1 - x)) p 1 := by
  let R := q3Rg p hp; have h1x := q3pB hp (q3p1 hp) hx; have hqp := q3Qpp hp hp3 hx
  have hc2 := q3_C2 hp hp3 hx; have hL2 := q3L2p hp hx
  have hqr : rQ3 p (q3Qp p x) = -rQ3 p (q3L1 p x) := by
    rw [(q3c1 hp hqp (q3pN (q3L1p hp h1x))).mp
      ⟨qc12 hp (pNg hL2.1) (qcW hc2.1 rfl (by simp only [sRe, cmR]; ring)),
       qc12 hp (pNg hL2.2) (qcW hc2.2 rfl (by simp only [sIm, cmI]; ring))⟩,
      r3N hp (q3L1p hp h1x), ← ev1 hp h1x, ← r31s hp hx, ← ev1 hp hx,
      ← eval₂_X q3c (rQ3 p x), ← eval₂_one q3c, ← eval₂_sub, ← eval₂_comp, pL1_1s hp hp3, eval₂_X]
  let a : R := ⟨q3c (1 / 2), q3pQ hp (p2i hp3)⟩ * ⟨q3Qp p x, hqp⟩ ^ 2
  let b : R := -(⟨x, hx⟩ ^ p * ⟨q3L2 p x, hL2⟩) - (1 - ⟨x, hx⟩ ^ p) * ⟨_, q3L2p hp h1x⟩
  change Q3C a.1 b.1 p 1; rw [q3c1 hp a.2 b.2]; change r3H hp a = r3H hp b
  simp only [a, b, map_mul, map_pow, map_sub, map_neg, map_one]
  change rQ3 p (q3c (1 / 2)) * rQ3 p (q3Qp p x) ^ 2 =
    -(rQ3 p x ^ p * rQ3 p (q3L2 p x)) - (1 - rQ3 p x ^ p) * rQ3 p (q3L2 p (1 - x))
  rw [r3c hp, show redQ p (1 / 2) = 2⁻¹ by simpa using rIn hp (k := 2) (by omega) (by omega), hqr,
    neg_sq]
  have he := congr_arg (eval₂ q3c (rQ3 p x)) (p_C4 hp hp3)
  simp only [eval₂_add, eval₂_mul, eval₂_sub, eval₂_comp, eval₂_pow, eval₂_C, eval₂_one, eval₂_X,
    eval₂_zero, r31s hp hx, ev1 hp hx, ev2 hp hx, ev2 hp h1x] at he
  linear_combination he

private lemma q3_Bm1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : Q3} (hx : Q3P p x) :
    Q3C (q3S p (fun j => altH (j - 1) / j) x)
      (q3c (-2) * q3L2 p (q3c (1 / 2) * (1 - x)) + q3L2 p (1 - x) -
        q3c (2 * fq p 2) * q3L1 p x - q3c (fq p 2 ^ 2)) p 1 := by
  let R := q3Rg p hp; have h1x := q3pB hp (q3p1 hp) hx; have hq2 := fqP hp (nd2 hp3)
  have hux := q3pM hp (q3pQ hp (p2i hp3)) h1x
  have hf : ∀ j, 0 < j → j < p → PInt p (altH (j - 1) / j) := fun j h1 h2 =>
    div_eq_mul_inv (altH (j - 1)) j ▸ pMl hp (altHp hp (by omega)) (pIl h1 h2)
  let b : R := ⟨q3c (-2), q3pQ hp (pZ hp (-2))⟩ * ⟨_, q3L2p hp hux⟩ + ⟨_, q3L2p hp h1x⟩ -
    ⟨q3c (2 * fq p 2), q3pQ hp (pMl hp (pN hp 2) hq2)⟩ * ⟨_, q3L1p hp hx⟩ -
    ⟨q3c (fq p 2 ^ 2), q3pQ hp (pPw hp hq2 2)⟩
  change Q3C _ b.1 p 1; rw [q3c1 hp (q3Sp hp hf hx) b.2, ← evS hp hf (fun j h1 h2 => by
    rw [div_eq_mul_inv, redQ_mul hp (altHp hp (by omega)) (pIl h1 h2), rIn hp h1 h2]) hx,
    pB_m1 hp hp3]
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_neg, eval₂_comp, eval₂_C, eval₂_one, eval₂_X,
    r31s hp hx, show q3c (2 : ZMod p)⁻¹ * rQ3 p (1 - x) = rQ3 p (q3c (1 / 2) * (1 - x)) by
      rw [r3M hp (q3pQ hp (p2i hp3)) h1x, r3c hp, show redQ p (1 / 2) = 2⁻¹ by
        simpa using rIn hp (k := 2) (by omega) (by omega)],
    ev2 hp hux, ev2 hp h1x, ev1 hp hx]
  symm; change r3H hp b = _; simp only [b, map_sub, map_add, map_mul]
  simp only [r3H, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← map_mul q3c]
  rw [r3c hp, r3c hp, r3c hp, show (-2 : ℚ) = -(2 : ℕ) by norm_num, rNg hp (pN hp 2),
    show (2 : ℚ) * fq p 2 = (2 : ℕ) * fq p 2 by norm_num,
    redQ_mul hp (pN hp 2) hq2, redQ_nat hp 2, Nat.cast_ofNat, rPw hp hq2 2, map_neg]

-- Section 3: Mattarei-Tauraso evaluation and the seven cyclotomic harmonic sums

private def w6 : Q3 := ⟨1 / 2, 1 / 2⟩
private def s3 : Q3 := ⟨0, 1⟩

private lemma w6p {p : ℕ} (hp3 : 3 < p) : Q3P p w6 := ⟨p2i hp3, p2i hp3⟩
private lemma w6_3 : w6 ^ 3 = -1 := by
  refine q3e ?_ ?_ <;> norm_num [pow_succ, pow_zero, w6, mRe, mIm, nRe, nIm, oRe, oIm]
private lemma w6_mod (k : ℕ) : w6 ^ k = w6 ^ (k % 6) := by
  have h6 : w6 ^ 6 = 1 := by rw [show 6 = 3 * 2 from rfl, pow_mul, w6_3, neg_one_sq]
  conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul, h6, one_pow, one_mul]
private lemma nw6_mod (k : ℕ) : (-w6) ^ k = (-w6) ^ (k % 3) := by
  have h3 : (-w6) ^ 3 = 1 := by rw [show (-w6) ^ 3 = -w6 ^ 3 by ring, w6_3, neg_neg]
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
private lemma nw6_re (k : ℕ) : 2 * ((-w6) ^ k).re = (if 3 ∣ k then 3 else 0) - 1 := by
  rw [nw6_mod]; simp only [Nat.dvd_iff_mod_eq_zero]; have := Nat.mod_lt k (by omega : 0 < 3)
  interval_cases (k % 3) <;> norm_num [pow_succ, pow_zero, w6, mRe, mIm, nRe, nIm, oRe, oIm]

private lemma w6_pr {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    w6 ^ p = ⟨1 / 2, (legendreSym 3 p : ℚ) / 2⟩ := by
  have := p2h hp hp3; have := pm3 hp hp3; rw [w6_mod, ls3E hp hp3]
  rcases (by omega : p % 6 = 1 ∨ p % 6 = 5) with h | h <;> rw [h]
  · rw [if_pos (by omega)]; exact q3e (by simp [w6]) (by simp [w6])
  · rw [if_neg (by omega)]
    refine q3e ?_ ?_ <;> norm_num [pow_succ, pow_zero, w6, mRe, mIm, oRe, oIm]

private lemma ow6_pr {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (1 + w6) ^ p = q3c ((legendreSym 3 p : ℚ) * (-3) ^ ((p - 1) / 2)) *
      ⟨3 / 2, (legendreSym 3 p : ℚ) / 2⟩ := by
  have h2m := p2h hp hp3; have := pm3 hp hp3
  have hz2 : (1 + w6) ^ 2 = q3c (-3) * -w6 := q3e
    (by rw [cmR]; norm_num [sq, w6, aRe, aIm, mRe, nRe, oRe, oIm])
    (by rw [cmI]; norm_num [sq, w6, aRe, aIm, mIm, nIm, oRe, oIm])
  conv_lhs => rw [h2m, pow_add, pow_one, pow_mul, hz2, mul_pow, ← map_pow, mul_assoc]
  rw [nw6_mod, ls3E hp hp3]; rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
  · rw [if_pos h, show (p - 1) / 2 % 3 = 0 by omega, pow_zero, one_mul, Int.cast_one, one_mul]
    congr 1; refine q3e ?_ ?_ <;> norm_num [aRe, aIm, oRe, oIm, w6]
  · rw [if_neg (by omega), show (p - 1) / 2 % 3 = 2 by omega, Int.cast_neg, Int.cast_one,
      neg_one_mul, map_neg, neg_mul, neg_mul_eq_mul_neg]; congr 1
    refine q3e ?_ ?_ <;> norm_num [sq, mRe, mIm, aRe, aIm, nRe, nIm, oRe, oIm, w6]

private lemma sDvd (n d r : ℕ) (hd : 0 < d) :
    ∑ k ∈ Icc 1 n, (if d ∣ k then (d : ℚ) else 0) * ((k : ℚ) ^ r)⁻¹ =
      d * ((d : ℚ) ^ r)⁻¹ * ∑ j ∈ Icc 1 (n / d), ((j : ℚ) ^ r)⁻¹ := by
  rw [mul_sum]; simp_rw [ite_mul, zero_mul]; rw [← sum_filter]
  refine sum_bij (fun k _ => k / d) (fun k hk => by
      rcases mem_filter.mp hk with ⟨h1, j, rfl⟩; rw [mem_Icc] at h1 ⊢
      rw [Nat.mul_div_cancel_left j hd]
      exact ⟨by rcases j with _ | j <;> simp_all, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩)
    (fun a ha b hb h => by
      rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2,
        ← Nat.mul_div_cancel' (mem_filter.mp hb).2, h])
    (fun j hj => ⟨d * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (ic1 hj),
      by linarith [(Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hj).2]⟩,
      dvd_mul_right d j⟩, Nat.mul_div_cancel_left j hd⟩) fun k hk => ?_
  conv_lhs => rw [← Nat.mul_div_cancel' (mem_filter.mp hk).2]
  rw [Nat.cast_mul, mul_pow, mul_inv, mul_assoc]

private lemma dvP {p d : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : d = 3 ∨ d = 6) :
    (p - 1) / d = p / d := by
  have := p2h hp hp3; have := pm3 hp hp3; rcases hd with rfl | rfl <;> omega

private lemma L2_w6 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (2 * (q3L2 p w6).re) ((1 / 4 : ℚ) * legendreSym 3 p * (bP (p - 2)).eval (1 / 3)) p 1 := by
  have hw : ∀ k, 2 * (w6 ^ k).re =
      (if 6 ∣ k then 6 else 0) - (if 3 ∣ k then 3 else 0) -
        (if 2 ∣ k then 2 else 0) + 1 := fun k => by
    rw [w6_mod]; simp only [Nat.dvd_iff_mod_eq_zero,
      show (3 ∣ k) ↔ k % 6 = 0 ∨ k % 6 = 3 by omega,
      show (2 ∣ k) ↔ k % 6 = 0 ∨ k % 6 = 2 ∨ k % 6 = 4 by omega]
    have := Nat.mod_lt k (by omega : 0 < 6)
    interval_cases (k % 6) <;> norm_num [pow_succ, pow_zero, w6, mRe, mIm, oRe, oIm]
  have h6 := sDvd (p - 1) 6 2 (by omega); have h3 := sDvd (p - 1) 3 2 (by omega)
  have h2 := sDvd (p - 1) 2 2 (by omega)
  rw [dvP hp hp3 (Or.inr rfl)] at h6; rw [dvP hp hp3 (Or.inl rfl)] at h3
  rw [← harm2] at h6 h3 h2; norm_num at h6 h3 h2
  rw [show 2 * (q3L2 p w6).re = 1 / 6 * harm2 (p / 6) - 1 / 3 * harm2 (p / 3) -
      1 / 2 * harm2 ((p - 1) / 2) + harm2 (p - 1) by
    rw [← h6, ← h3, ← h2, q3L2, harm2, smR, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [cmR, mul_left_comm, hw]; split_ifs <;> ring]
  exact qcW (qcA hp (qcB hp (qcB hp (qcL hp (pMl hp (p2i hp3) (p3i hp3)) (harm2_sixth_mod_p hp hp3))
    (qcL hp (p3i hp3) (harm2_third_mod_p hp hp3))) (qcL hp (p2i hp3) (harm2_half_mod_p hp hp3)))
    (harm2_pred_mod_p hp hp3)) (by ring) (by ring)

private lemma q3L2_one_add_omega6_div3_re {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (2 * (q3L2 p ⟨1 / 2, 1 / 6⟩).re)
      (-(1 / 4 : ℚ) * fq p 3 ^ 2 +
        (1 / 18 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
          (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  set χ := (legendreSym 3 p : ℚ); set q3 := fq p 3; set B := (bP (p - 2)).eval (1 / 3)
  set m := (p - 1) / 2; set z : Q3 := 1 + w6; set u : Q3 := ⟨1 / 2, -1 / 6⟩
  have hχ2 := ls3S hp hp3; have i2 := p2i hp3; have i3 := p3i hp3; have hq3 := fqP hp (nd3 hp3)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzp : Q3P p z := (q3Rg p hp).add_mem (q3p1 hp) (w6p hp3)
  have hup : Q3P p u := ⟨i2, pDv hp (pZ hp (-1)) (nd6 hp hp3)⟩
  have hzu : z * u = 1 := by refine q3e ?_ ?_ <;> norm_num [z, u, w6, mRe, mIm, aRe, aIm, oRe, oIm]
  have h1u : 1 - u = q3j u := by refine q3e ?_ ?_ <;> norm_num [u, sRe, sIm, oRe, oIm, jRe, jIm]
  have h1z : 1 - z = -w6 := by simp [z]
  have hL1 : QCong (q3L1 p (-w6)).re
      (-(3 / 4) * q3 + 3 / 8 * p * q3 ^ 2 - 1 / 12 * p * χ * B) p 2 :=
    qcW (qcL hp i2 (qcB hp (harm_third_mod_p2 hp hp3) (harm_pred_mod_p2 hp hp3)))
      (by have hs := sDvd (p - 1) 3 1 (by omega)
          simp only [pow_one, Nat.cast_ofNat] at hs
          have h2 : 2 * (q3L1 p (-w6)).re = harm (p / 3) - harm (p - 1) := by
            rw [harm, harm, ← dvP hp hp3 (Or.inl rfl),
              show ∑ j ∈ Icc 1 ((p - 1) / 3), (j : ℚ)⁻¹ = 3 * 3⁻¹ * ∑ j ∈ Icc 1 ((p - 1) / 3),
                (j : ℚ)⁻¹ by ring, ← hs, q3L1, q3S, smR, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun k _ => by rw [cmR, mul_left_comm, nw6_re]; split_ifs <;> ring
          linarith) (by ring)
  have hn3 : QCong (χ * (-3) ^ m) (1 + p / 2 * q3 - p ^ 2 / 8 * q3 ^ 2) p 3 :=
    qcW (qcL hp (pZ hp _) (neg_three_pow_half_mod_p3 hp hp3)) rfl
      (by linear_combination -(1 + (p : ℚ) / 2 * q3 - p ^ 2 / 8 * q3 ^ 2) * hχ2)
  have hQp : QCong (q3Qp p z).re (3 / 4 * q3 - 3 / 16 * p * q3 ^ 2) p 2 := qcC1 hp
    (qcW (qcL hp (pMl hp (pN hp 3) i2) (qcB hp hn3 (qcR hp 1)))
      (by rw [q3Qp, h1z, (oddP hp hp3).neg_pow, ow6_pr hp hp3, w6_pr hp hp3]
          simp only [cmR, sRe, aRe, nRe, oRe]; field_simp; ring) (by ring))
  have hc2 := (q3_C2 hp hp3 hzp).1; rw [h1z] at hc2
  have ha : QCong (q3L2 p z).re (-(3 / 16) * q3 ^ 2 + 1 / 12 * χ * B) p 1 :=
    qcC1 hp (qcW (qcNg (qcA hp (qcT hp (qcS hc2) hQp) hL1)) (by simp only [sRe, nRe, cmR]; ring)
      (by ring))
  have hn2 : QCong (χ * (-3) ^ m) (1 + p / 2 * q3) p 2 := qcT hp (qcM hp (by omega) hn3)
    (qcO (pNg (pMl hp (pPw hp i2 3) (pPw hp hq3 2))) (by ring))
  set α := χ * (-3) ^ m * (1 + p * q3)⁻¹
  have hupE : u ^ p = q3c α * ⟨1 / 2, -χ / 6⟩ := by
    have h3 : (3 : ℚ) ^ p = 3 * (1 + p * q3) := by simpa using powF hp 3
    rw [show u = q3c (3 : ℚ)⁻¹ * q3j z by
        refine q3e ?_ ?_ <;> norm_num [u, z, w6, cmR, cmI, jRe, jIm, aRe, aIm, oRe, oIm],
      mul_pow, ← map_pow, inv_pow, h3, mul_inv, ← map_pow, ow6_pr hp hp3, map_mul q3j, jcE]
    exact q3e (by simp only [cmR, jRe]; ring) (by simp only [cmI, jIm]; ring)
  have hα : QCong α (1 - p / 2 * q3) p 2 := qcT hp
    (qcMl hp (pMl hp (pZ hp _) (pPw hp (pZ hp (-3)) m)) (pSb hp (p1 hp) (pMl hp (pN hp p) hq3))
      hn2 (qcong_inv_one_add_p hp hq3)) (qcO (pNg (pMl hp i2 (pPw hp hq3 2))) (by ring))
  have hα1 : QCong α 1 p 1 := qc12 hp (pNg (pMl hp i2 hq3)) (qcW hα rfl (by ring))
  have hLp := q3L2p hp hup
  have hinv : QCong (3 / 2 * (q3L2 p u).re - 3 * (χ / 2) * (q3L2 p u).im) (q3L2 p z).re p 1 := by
    have h1 : Q3C (z ^ p * q3L2 p u) (q3L2 p z) p 1 := by
      have hr := sRf (p := p) (r := p - 1) (by omega) fun j => q3c ((j : ℚ) ^ 2)⁻¹ * z ^ (p - j)
      rw [Nat.sub_sub_self hp.pos] at hr
      rw [show z ^ p * q3L2 p u = ∑ j ∈ Icc 1 (p - 1), q3c (((p - j : ℕ) : ℚ) ^ 2)⁻¹ * z ^ j by
        rw [q3L2, mul_sum]; refine (sum_congr rfl fun k hk => ?_).trans (hr.trans
          (sum_congr rfl fun j hj => by rw [Nat.sub_sub_self (icp hj).le]))
        rw [mul_left_comm]; congr 1; conv_lhs => rw [← Nat.sub_add_cancel (icp hk).le, pow_add,
          mul_assoc, ← mul_pow, hzu, one_pow, mul_one]]
      exact q3Sm hp _ _ _ fun j hj => by
        simpa only [mul_comm] using q3L hp (q3pP hp hzp j)
          (⟨qsi2 hp (ic1 hj) (icp hj), qcR hp 0⟩ : Q3C (q3c _) (q3c _) p 1)
    have h1' := h1.1; rw [ow6_pr hp hp3, mul_assoc, cmR] at h1'
    have hw : Q3P p ⟨3 / 2, χ / 2⟩ := ⟨by simpa [div_eq_mul_inv] using pMl hp (pN hp 3) i2,
      by simpa [div_eq_mul_inv] using pMl hp (pZ hp _) i2⟩
    exact qcT hp (qcW (qcRt hp (q3pM hp hw hLp).1
      (qcS (qc12 (y := 1) hp (pMl hp i2 hq3) (qcW hn2 rfl (by ring)))))
      (by simp only [mRe]; ring) rfl) h1'
  have hl4 : QCong (1 / 2 * (q3Qp p u ^ 2).re) (1 / 8 * q3 ^ 2) p 1 := by
    have hq : QCong ((α - 1) / p) (-(1 / 2) * q3) p 1 :=
      qcC1 hp (qcW (qcB hp hα (qcR hp 1)) (by field_simp) (by ring))
    have hqp := pMl hp (pNg i2) hq3
    rw [show q3Qp p u = q3c ((α - 1) / p) by
        rw [q3Qp, h1u, ← map_pow, hupE, map_mul q3j, jcE]
        exact q3e (by simp only [cmR, sRe, aRe, jRe, oRe, cRe]; ring)
          (by simp only [cmI, sIm, aIm, jIm, oIm, cIm]; ring),
      ← map_pow, cRe]
    exact qcW (qcL hp i2 (qcong_sq_of_qcong hp (pQc hp hqp hq) hqp hq)) rfl (by ring)
  have hr4 : QCong (-(u ^ p * q3L2 p u) - (1 - u ^ p) * q3L2 p (1 - u)).re
      (-(q3L2 p u).re - χ * (q3L2 p u).im) p 1 :=
    qcW (qcB hp (qcR hp (-(q3L2 p u).re)) (qcRt hp (pMl hp (pZ hp _) hLp.2) hα1))
      (by rw [h1u, q3L2_j, hupE]
          simp only [sRe, sIm, nRe, mRe, cmI, jRe, jIm, oRe, oIm]; ring) (by ring)
  have hc4 := (q3_C4 hp hp3 hup).1; rw [cmR] at hc4
  rw [show (⟨1 / 2, 1 / 6⟩ : Q3) = q3j u from q3e rfl (by norm_num [u, jIm]), q3L2_j, jRe]
  exact qcW (qcB hp (qcL hp (pMl hp (pN hp 2) i3) (qcT hp hinv ha))
    (qcT hp (qcS hr4) (qcT hp (qcS hc4) hl4))) (by ring) (by ring)

private def cycU1 (p : ℕ) : ℚ := ∑ k ∈ Icc 1 ((p - 1) / 2), (-3 : ℚ) ^ k / k
private def cycV1 (p : ℕ) : ℚ := ∑ k ∈ Icc 1 ((p - 1) / 2), ((-3 : ℚ)⁻¹) ^ k / k
private def cycU2 (p : ℕ) : ℚ := ∑ k ∈ Icc 1 ((p - 1) / 2), (-3 : ℚ) ^ k / (k : ℚ) ^ 2
private def cycV2 (p : ℕ) : ℚ := ∑ k ∈ Icc 1 ((p - 1) / 2), ((-3 : ℚ)⁻¹) ^ k / (k : ℚ) ^ 2
private def cycUH2 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 ((p - 1) / 2), (-3 : ℚ) ^ k * harm (2 * k - 1) / k
private def cycVH2 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 ((p - 1) / 2), ((-3 : ℚ)⁻¹) ^ k * harm (2 * k - 1) / k
private def cycNm3 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 ((p - 1) / 2), (-3 : ℚ) ^ k * harm (k - 1) / k
private def cycNi3 (p : ℕ) : ℚ :=
  ∑ k ∈ Icc 1 ((p - 1) / 2), ((-3 : ℚ)⁻¹) ^ k * harm (k - 1) / k

private lemma pi3 {p : ℕ} (hp3 : 3 < p) : PInt p (-3)⁻¹ := by simpa [neg_div] using pNg (p3i hp3)

private lemma evSum (n : ℕ) (f : ℕ → ℚ) {s : Q3} {a : ℚ} (hsq : s ^ 2 = q3c a) :
    (∑ j ∈ Icc 1 n, q3c (f j) * (s ^ j + (-s) ^ j)).re =
      ∑ k ∈ Icc 1 (n / 2), 2 * f (2 * k) * a ^ k := by
  induction n using Nat.strong_induction_on with | h n ih =>
  rcases n with _ | _ | m
  · simp [zRe]
  · simp [zRe]
  · rw [icS (m + 1), icS m, sum_insert (by simp), sum_insert (by simp), aRe, aRe, ih m (by omega),
      show (m + 2) / 2 = m / 2 + 1 by omega, icS (m / 2), sum_insert (by simp)]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show m + 2 = 2 * (k + 1) by omega, show m + 1 = 2 * k + 1 by omega,
        show m / 2 + 1 = k + 1 by omega, Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel, mul_zero, zRe,
        zero_add, Even.neg_pow ⟨k + 1, by omega⟩, ← two_mul, pow_mul, hsq, ← map_pow, cmR,
        ← map_ofNat q3c 2, cmR, cRe]; ring
    · rw [show m + 2 = 2 * (k + 1) + 1 by omega, show m + 1 = 2 * (k + 1) by omega,
        show m / 2 + 1 = k + 1 by omega, Odd.neg_pow ⟨k + 1, rfl⟩, add_neg_cancel, mul_zero, zRe,
        zero_add, Even.neg_pow ⟨k + 1, by omega⟩, ← two_mul, pow_mul, hsq, ← map_pow, cmR,
        ← map_ofNat q3c 2, cmR, cRe]; ring

private lemma evRe {n : ℕ} (f : ℕ → ℚ) {s : Q3} {a : ℚ} (hsq : s ^ 2 = q3c a) :
    (q3S (2 * n + 1) f s + q3S (2 * n + 1) f (-s)).re = ∑ k ∈ Icc 1 n, 2 * f (2 * k) * a ^ k := by
  simp only [q3S, Nat.add_sub_cancel, ← sum_add_distrib, ← mul_add, evSum _ _ hsq,
    Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

private lemma binEv (n : ℕ) {s : Q3} {a : ℚ} (hsq : s ^ 2 = q3c a) :
    ((1 + s) ^ n + (1 - s) ^ n).re = 2 + ∑ k ∈ Icc 1 (n / 2), 2 * n.choose (2 * k) * a ^ k := by
  have hb : ∀ u : Q3, (1 + u) ^ n = 1 + ∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * u ^ j := fun u => by
    rw [add_comm, (Commute.all u 1).add_pow, rgS, sum_insert (by simp)]; simp only [pow_zero,
      one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
    congr 1; exact sum_congr rfl fun _ _ => by rw [map_natCast, mul_comm]
  rw [sub_eq_add_neg, hb s, hb (-s), aRe, aRe, aRe, oRe,
    show 1 + (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * s ^ j).re +
      (1 + (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * (-s) ^ j).re) =
      2 + (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * (s ^ j + (-s) ^ j)).re by
        rw [show (1 : ℚ) + (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * s ^ j).re +
            (1 + (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * (-s) ^ j).re) =
          2 + ((∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * s ^ j).re +
            (∑ j ∈ Icc 1 n, q3c (n.choose j : ℚ) * (-s) ^ j).re) by ring,
          ← aRe, ← sum_add_distrib]; simp only [mul_add], evSum _ _ hsq]

private lemma s3_sq : s3 ^ 2 = q3c (-3) := by
  refine q3e ?_ ?_ <;> norm_num [sq, s3, mRe, mIm, nRe, nIm, cRe, cIm]

private lemma s3_pr {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ((1 + s3) ^ p + (1 - s3) ^ p).re = 2 ^ p := by
  have h1 : 1 + s3 = q3c 2 * w6 := by
    refine q3e ?_ ?_ <;> simp [s3, w6, aRe, aIm, oRe, oIm, cmR, cmI]
  have h2 : 1 - s3 = q3c 2 * q3j w6 := by
    simpa [map_add, map_one, map_mul, jcE, show q3j s3 = -s3 from q3e rfl rfl, sub_eq_add_neg]
      using congr_arg q3j h1
  simp only [h1, h2, mul_pow, ← map_pow, w6_pr hp hp3, aRe, cmR, jRe]; ring

private lemma cyc_cp {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {a : ℚ} (ha : PInt p a) :
    QCong (∑ k ∈ Icc 1 ((p - 1) / 2), 2 * ((p.choose (2 * k) : ℚ) / p) * a ^ k)
      (-((∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k / k) -
        p * ∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k * harm (2 * k - 1) / k)) p 2 := by
  have := p2h hp hp3; rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
  refine qcSm hp _ _ _ fun k hk => ?_; rcases mem_Icc.mp hk with ⟨h1, h2⟩
  have hc := cp_p2 hp (k := 2 * k) (by omega) (by omega)
  rw [Odd.neg_one_pow ⟨k - 1, by omega⟩] at hc
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact qcW (qcRt hp (pPw hp ha k) (qcL hp (pN hp 2) hc)) (by ring) (by push_cast; field_simp)

private lemma cyc_eq_E1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycU1 p - (p : ℚ) * cycUH2 p) (-2 * fq p 2) p 2 := by
  have hb := binEv p s3_sq; have := p2h hp hp3
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [s3_pr hp hp3, show p / 2 = (p - 1) / 2 by omega, show (2 : ℚ) = (2 : ℤ) from rfl,
    powF hp 2] at hb; push_cast at hb
  have hc := cyc_cp hp hp3 (pZ hp (-3)); push_cast at hc
  rw [show ∑ k ∈ Icc 1 ((p - 1) / 2), 2 * ((p.choose (2 * k) : ℚ) / p) * (-3) ^ k = 2 * fq p 2 by
    rw [show ∑ k ∈ Icc 1 ((p - 1) / 2), 2 * ((p.choose (2 * k) : ℚ) / p) * (-3) ^ k =
      (∑ k ∈ Icc 1 ((p - 1) / 2), 2 * (p.choose (2 * k) : ℚ) * (-3) ^ k) / p by
        rw [Finset.sum_div]; exact sum_congr rfl fun _ _ => by ring]; field_simp; linarith] at hc
  simpa [cycU1, cycUH2] using qcNg (qcS hc)

private lemma cyc_eq_E3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycV1 p - (p : ℚ) * cycVH2 p)
      (-2 * fq p 2 + fq p 3 + (p : ℚ) * (fq p 2 * fq p 3 - (3 / 4 : ℚ) * fq p 3 ^ 2)) p 2 := by
  set u : Q3 := ⟨0, 1 / 3⟩; set m := (p - 1) / 2; set χ := (legendreSym 3 p : ℚ)
  set q2 := fq p 2; set q3 := fq p 3
  have hq2 := fqP hp (nd2 hp3); have hq3 := fqP hp (nd3 hp3); have := p2h hp hp3
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu : u ^ 2 = q3c (-3)⁻¹ := by
    refine q3e ?_ ?_ <;> norm_num [sq, u, mRe, mIm, nRe, nIm, cRe, cIm]
  have h1 : q3c 3 * (1 + u) = q3c 2 * (1 + w6) := by
    refine q3e ?_ ?_ <;> norm_num [u, w6, aRe, aIm, oRe, oIm, cmR, cmI]
  have h2 : q3c 3 * (1 - u) = q3c 2 * q3j (1 + w6) := by
    simpa [map_mul, map_add, map_one, jcE, show q3j u = -u from q3e rfl rfl, sub_eq_add_neg]
      using congr_arg q3j h1
  have e1 := congr_arg (fun z => (z ^ p).re) h1; have e2 := congr_arg (fun z => (z ^ p).re) h2
  simp only [mul_pow, ← map_pow, cmR, jRe, ow6_pr hp hp3] at e1 e2
  have hs : (3 : ℚ) ^ p * ((1 + u) ^ p + (1 - u) ^ p).re = 3 * 2 ^ p * (χ * (-3) ^ m) := by
    rw [aRe]; linarith
  have f2 := powF hp 2; have f3 := powF hp 3; push_cast at f2 f3; rw [f2, f3] at hs
  have h30 : 1 + (p : ℚ) * q3 ≠ 0 := by
    rw [← show (3 : ℚ) ^ (p - 1) = 1 + p * q3 by simpa using pow_pred_eq_fq hp 3]; positivity
  have hn3 : QCong (χ * (-3) ^ m) (1 + p / 2 * q3 - p ^ 2 / 8 * q3 ^ 2) p 3 :=
    qcW (qcL hp (pZ hp _) (neg_three_pow_half_mod_p3 hp hp3)) rfl
      (by linear_combination -(1 + (p : ℚ) / 2 * q3 - p ^ 2 / 8 * q3 ^ 2) * ls3S hp hp3)
  have hi3 : QCong (1 + p * q3)⁻¹ (1 - p * q3 + p ^ 2 * q3 ^ 2) p 3 := by
    simpa using qcong_inv_one_add_p_cube hp hq3 (p0 hp)
  let R := pRg p hp
  have hm := qcB hp (qcL hp (pMl hp (pN hp 2) (pAd hp (p1 hp) (pMl hp (pN hp p) hq2)))
    (qcMl hp (pMl hp (pZ hp _) (pPw hp (pZ hp (-3)) m)) (R.add_mem (R.sub_mem R.one_mem
      (R.mul_mem (pN hp p) hq3)) (R.mul_mem (R.pow_mem (pN hp p) 2) (R.pow_mem hq3 2))) hn3 hi3))
    (qcR hp 2)
  rcases qcP.mp hm with ⟨w, hw, he⟩
  have hq : PInt p (1 / 4) := by convert pPw hp (p2i hp3) 2 using 1; norm_num
  have hpQ := pN hp p
  have hl : QCong ((((1 + u) ^ p + (1 - u) ^ p).re - 2) / p)
      (2 * q2 - q3 - p * (q2 * q3 - 3 / 4 * q3 ^ 2)) p 2 := qcO
    (R.add_mem hw (R.mul_mem hq (R.mul_mem (R.pow_mem hq3 2) (R.sub_mem (R.add_mem
      (R.add_mem (R.mul_mem (pN hp 3) hq2) (R.mul_mem (pN hp 5) hq3))
      (R.mul_mem hpQ (R.sub_mem (R.mul_mem (R.mul_mem (pN hp 5) hq2) hq3) (R.pow_mem hq3 2))))
      (R.mul_mem (R.mul_mem (R.pow_mem hpQ 2) hq2) (R.pow_mem hq3 2))))))
    (by have : ((1 + u) ^ p + (1 - u) ^ p).re =
          2 * (1 + p * q2) * (χ * (-3) ^ m * (1 + p * q3)⁻¹) := by field_simp; linarith
        apply mul_left_cancel₀ hp0; rw [mul_sub, mul_div_cancel₀ _ hp0, this]
        push_cast at he; linear_combination he)
  have hb := binEv p hu
  rw [show (((1 + u) ^ p + (1 - u) ^ p).re - 2) / p =
      ∑ k ∈ Icc 1 m, 2 * ((p.choose (2 * k) : ℚ) / p) * (-3)⁻¹ ^ k by
    rw [hb, show p / 2 = m by omega, add_sub_cancel_left, Finset.sum_div]
    exact sum_congr rfl fun _ _ => by ring] at hl
  exact qcW (qcNg (qcT hp (qcS (cyc_cp hp hp3 (pi3 hp3))) hl)) (neg_neg _).symm (by ring)

private lemma pRat {p t : ℕ} (hp : p.Prime) (ht : t < p) (a b : ℕ) :
    QCong ((∏ j ∈ Icc 1 t, (1 + p * (-(a : ℚ) * (j : ℚ)⁻¹))) *
      (∏ j ∈ Icc 1 t, (1 + p * ((b : ℚ) * (j : ℚ)⁻¹)))⁻¹) (1 - p * (a + b) * harm t) p 2 := by
  have f := fun c : ℚ => fun hc : PInt p c => prod_one_add_p_mod_p2 hp (Icc 1 t)
    (fun j => c * (j : ℚ)⁻¹) fun j hj =>
      pMl hp hc (pIl (ic1 hj) (lt_of_le_of_lt (mem_Icc.mp hj).2 ht))
  have h1 := f (-a) (pNg (pN hp a)); have h2 := f b (pN hp b)
  rw [← mul_sum, ← harm] at h1 h2; rcases qcP.mp h2 with ⟨w, hw, he⟩; have hH := hmP hp ht
  have hi : QCong (∏ j ∈ Icc 1 t, (1 + p * ((b : ℚ) * (j : ℚ)⁻¹)))⁻¹ (1 - p * b * harm t) p 2 := by
    rw [show ∏ j ∈ Icc 1 t, (1 + p * ((b : ℚ) * (j : ℚ)⁻¹)) = 1 + p * (b * harm t + p * w) by
      linarith]
    exact qcT hp (qcong_inv_one_add_p hp (pAd hp (pMl hp (pN hp b) hH) (pMl hp (pN hp p) hw)))
      (qcO (pNg hw) (by ring))
  exact qcT hp (qcMl hp (pQc hp (pAd hp (p1 hp) (pMl hp (pN hp p) (pMl hp (pNg (pN hp a)) hH))) h1)
    (pSb hp (p1 hp) (pMl hp (pMl hp (pN hp p) (pN hp b)) hH)) h1 hi)
    (qcO (pMl hp (pMl hp (pN hp a) (pN hp b)) (pPw hp hH 2)) (by ring))

private lemma cShf {p d s t : ℕ} (hs : s < d) (ht : t < p) :
    (((d * p - 1).choose (s * p + t) : ℕ) : ℚ) = (d * p - 1).choose (s * p) * (-1) ^ t *
      ((∏ j ∈ Icc 1 t, (1 + p * (-((d - s : ℕ) : ℚ) * (j : ℚ)⁻¹))) *
        (∏ j ∈ Icc 1 t, (1 + p * ((s : ℚ) * (j : ℚ)⁻¹)))⁻¹) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hc : ((s * p + (t + 1) : ℕ) : ℚ) * (d * p - 1).choose (s * p + (t + 1)) =
        ((d - s) * p - (t + 1) : ℕ) * (d * p - 1).choose (s * p + t) := by
      rw [show (d - s) * p - (t + 1) = d * p - 1 - (s * p + t) by rw [Nat.sub_mul]; omega]
      exact_mod_cast (by
        have := Nat.choose_succ_right_eq (d * p - 1) (s * p + t); rw [Nat.add_assoc] at this
        linarith : (s * p + (t + 1)) * (d * p - 1).choose (s * p + (t + 1)) = _)
    have : ((t + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have : 1 + (p : ℚ) * (s * ((t + 1 : ℕ) : ℚ)⁻¹) ≠ 0 := by positivity
    apply mul_left_cancel₀ (by positivity : ((s * p + (t + 1) : ℕ) : ℚ) ≠ 0)
    rw [hc, ih (by omega), icS, prod_insert (by simp), prod_insert (by simp), mul_inv, pow_succ,
      show ((s * p + (t + 1) : ℕ) : ℚ) = (t + 1 : ℕ) * (1 + p * (s * ((t + 1 : ℕ) : ℚ)⁻¹)) by
        push_cast; field_simp; ring,
      show (((d - s) * p - (t + 1) : ℕ) : ℚ) = -(t + 1 : ℕ) *
        (1 + p * (-((d - s : ℕ) : ℚ) * ((t + 1 : ℕ) : ℚ)⁻¹)) by
        rw [Nat.cast_sub (le_trans ht.le (Nat.le_mul_of_pos_left p (by omega))), Nat.cast_mul]
        field_simp; ring]
    field_simp

private lemma cdp {p d q r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hd : d ≤ p) (hq : q < d)
    (hr0 : 0 < r) (hrp : r < p) : QCong ((((d * p).choose (q * p + r) : ℕ) : ℚ) / p)
      (d * (d - 1).choose q * (-1) ^ (r - 1) * ((q * p + r : ℕ) : ℚ)⁻¹ *
        (1 - p * d * harm (r - 1))) p 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hf : (((d * p).choose (q * p + r) : ℕ) : ℚ) / p =
      d * ((q * p + r : ℕ) : ℚ)⁻¹ * (d * p - 1).choose (q * p + (r - 1)) := by
    have h := Nat.add_one_mul_choose_eq (d * p - 1) (q * p + (r - 1))
    rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) hp.pos),
      show q * p + (r - 1) + 1 = q * p + r by omega] at h
    have : ((q * p + r : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; rw [mul_comm (p : ℚ)]; exact_mod_cast h.symm
  have hblk : ∀ s < d, s < p →
      QCong (((d * p - 1).choose (s * p) : ℕ) : ℚ) ((d - 1).choose s) p 2 := by
    intro s hs hsp; induction s with
    | zero => simp [qcR hp]
    | succ s ih =>
      have hc : (((s + 1) * p : ℕ) : ℚ) * (d * p - 1).choose ((s + 1) * p) =
          ((d - 1 - s) * p : ℕ) * (d * p - 1).choose (s * p + (p - 1)) := by
        have h := Nat.choose_succ_right_eq (d * p - 1) (s * p + (p - 1))
        rw [show s * p + (p - 1) + 1 = (s + 1) * p by rw [add_mul, one_mul]; omega,
          show d * p - 1 - (s * p + (p - 1)) = (d - 1 - s) * p by
            rw [Nat.sub_mul, Nat.sub_mul, one_mul]; omega] at h
        exact_mod_cast (by linarith : (s + 1) * p * _ = _)
      have : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have heq : (((d * p - 1).choose ((s + 1) * p) : ℕ) : ℚ) =
          (d * p - 1).choose (s * p) * ((d - 1 - s : ℕ) / (s + 1 : ℕ)) *
            ((∏ j ∈ Icc 1 (p - 1), (1 + p * (-((d - s : ℕ) : ℚ) * (j : ℚ)⁻¹))) *
              (∏ j ∈ Icc 1 (p - 1), (1 + p * ((s : ℚ) * (j : ℚ)⁻¹)))⁻¹) :=
        mul_left_cancel₀ (mul_ne_zero this hp0) (by
          rw [← Nat.cast_mul, hc, cShf (by omega) (by omega),
            Even.neg_one_pow ⟨(p - 1) / 2, by have := p2h hp hp3; omega⟩]; push_cast; field_simp)
      have hpr := pRat hp (t := p - 1) (by omega) (d - s) s
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)] at hpr
      have hp1 : QCong _ 1 p 2 := qcT hp hpr (qcW (qcB hp (qcR hp 1) (qcM hp (by omega : 2 ≤ 3)
        (qcL hp (pN hp d) (qcMp (harm_pred_mod_p2 hp hp3))))) (by ring) (by ring))
      have hrp : PInt p ((d - 1 - s : ℕ) / (s + 1 : ℕ)) := by
        simpa using pDv hp (pN hp (d - 1 - s)) (ndS (m := (s + 1 : ℕ)) (by omega) (by omega))
      rw [heq]; refine qcW (qcMl hp (pMl hp (pN hp _) hrp) (p1 hp)
        (qcRt hp hrp (ih (by omega) (by omega))) hp1) rfl ?_
      rw [mul_one]; symm; field_simp
      exact_mod_cast (by linarith [Nat.choose_succ_right_eq (d - 1) s] :
        (d - 1).choose s * (d - 1 - s) = (s + 1) * (d - 1).choose (s + 1))
  have hnd : ¬ (p : ℤ) ∣ (q * p + r : ℕ) := fun h => ndS (p := p) (m := r) (by omega) (by omega)
    (by push_cast at h; exact (dvd_add_right (dvd_mul_left _ _)).mp h)
  have hpr := pRat hp (t := r - 1) (by omega) (d - q) q
  rw [← Nat.cast_add, Nat.sub_add_cancel hq.le] at hpr; rw [hf, cShf hq (by omega)]
  exact qcW (qcL hp (pMl hp (pN hp d) (by simpa using pIv hnd))
    (qcMl hp (pMl hp (pN hp _) (pPw hp (pNg (p1 hp)) _))
      (pSb hp (p1 hp) (pMl hp (pMl hp (pN hp p) (pN hp d)) (hmP hp (by omega))))
      (qcRt hp (pPw hp (pNg (p1 hp)) _) (hblk q hq (by omega))) hpr))
    (by push_cast; ring) (by push_cast; ring)

-- Section 3b: Triangular cascade for all seven cyclotomic harmonic sums

private lemma cycP {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    PInt p (cycU1 p) ∧ PInt p (cycV1 p) ∧ PInt p (cycU2 p) ∧ PInt p (cycV2 p) ∧
    PInt p (cycUH2 p) ∧ PInt p (cycVH2 p) ∧ PInt p (cycNm3 p) ∧ PInt p (cycNi3 p) := by
  have := p2h hp hp3; have m3 := pZ hp (-3); have i3 := pi3 hp3
  have fk : ∀ k ∈ Icc 1 ((p - 1) / 2), PInt p (k : ℚ)⁻¹ := fun k hk =>
    pIl (ic1 hk) (by have := mem_Icc.mp hk; omega)
  have fg : ∀ {a} (f : ℕ → ℚ), (∀ k ∈ Icc 1 ((p - 1) / 2), PInt p (f k)) → PInt p a →
      PInt p (∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k * f k) := fun f hf ha =>
    pSm hp _ _ fun k hk => pMl hp (pPw hp ha k) (hf k hk)
  have fh : ∀ {a} (g : ℕ → ℕ), (∀ k ≤ (p - 1) / 2, g k < p) → PInt p a →
      PInt p (∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k * harm (g k) / k) := fun g hg ha =>
    pSm hp _ _ fun k hk => pMl hp (pMl hp (pPw hp ha k) (hmP hp (hg k (mem_Icc.mp hk).2))) (fk k hk)
  push_cast at m3
  have fk2 : ∀ k ∈ Icc 1 ((p - 1) / 2), PInt p ((k : ℚ) ^ 2)⁻¹ := fun k hk =>
    pI2 hp (ic1 hk) (by have := mem_Icc.mp hk; omega)
  exact ⟨fg _ fk m3, fg _ fk i3, fg _ fk2 m3, fg _ fk2 i3, fh _ (fun _ _ => by omega) m3,
    fh _ (fun _ _ => by omega) i3, fh _ (fun _ _ => by omega) m3, fh _ (fun _ _ => by omega) i3⟩

private lemma cycU1_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycU1 p) (-2 * fq p 2) p 1 :=
  qcT hp (qcO (cycP hp hp3).2.2.2.2.1 (by ring)) (qcM hp (by omega) (cyc_eq_E1 hp hp3))

private lemma cycV1_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycV1 p) (-2 * fq p 2 + fq p 3) p 1 := by
  have q2 := fqP hp (nd2 hp3); have q3 := fqP hp (nd3 hp3)
  exact qcT hp (qcO (cycP hp hp3).2.2.2.2.2.1 (by ring)) (qc12 hp (pSb hp (pMl hp q2 q3)
    (pMl hp (pMl hp (pN hp 3) (pPw hp (p2i hp3) 2)) (pPw hp q3 2)))
    (qcW (cyc_eq_E3 hp hp3) rfl (by ring)))

private lemma cycN {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {s u0 : Q3} {a cL c1 : ℚ}
    (hsp : Q3P p s) (hj : q3j s = -s) (hsq : s ^ 2 = q3c a) (hu : q3c (1 / 2) * (1 + s) = u0)
    (hL2 : QCong (2 * (q3L2 p u0).re) cL p 1)
    (h1 : QCong (∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k / k) c1 p 1) :
    QCong (∑ k ∈ Icc 1 ((p - 1) / 2), a ^ k * harm (k - 1) / k)
      (-2 * cL - 2 * fq p 2 * c1 - 2 * fq p 2 ^ 2) p 1 := by
  set m := (p - 1) / 2; have h2m := p2h hp hp3
  have hus : q3c (1 / 2) * (1 - s) = q3j u0 := by
    simpa [map_mul, map_add, map_one, jcE, hj, sub_eq_add_neg] using congr_arg q3j hu
  have hb := qcA hp (q3_Bm1 hp hp3 hsp).1 (q3_Bm1 hp hp3 (q3pN hsp)).1
  have hl : ∀ f, (q3S p f s).re + (q3S p f (-s)).re = ∑ k ∈ Icc 1 m, 2 * f (2 * k) * a ^ k :=
    fun f => by rw [← aRe]; conv_lhs => rw [h2m]; exact evRe f hsq
  have hG := qcA hp (q3G_p hp hp3 hsp).1 (q3G_p hp hp3 (q3pN hsp)).1
  rw [q3G, q3G, hl, show ∑ k ∈ Icc 1 m, 2 * (harm (2 * k - 1) / (2 * k : ℕ)) * a ^ k =
    ∑ k ∈ Icc 1 m, a ^ k * harm (2 * k - 1) / k from sum_congr rfl fun _ _ => by push_cast; ring,
    nRe, nRe, sub_neg_eq_add] at hG
  rw [hl, show ∑ k ∈ Icc 1 m, 2 * (altH (2 * k - 1) / (2 * k : ℕ)) * a ^ k =
      (∑ k ∈ Icc 1 m, a ^ k * harm (k - 1) / k) - ∑ k ∈ Icc 1 m, a ^ k * harm (2 * k - 1) / k by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by
        rw [altH_eq, show (2 * k - 1) / 2 = k - 1 by omega]; push_cast; ring,
    hus, sub_neg_eq_add, hu, q3L2_j] at hb
  have hL1 : (q3L1 p s).re + (q3L1 p (-s)).re = ∑ k ∈ Icc 1 m, a ^ k / k := by
    rw [q3L1, q3L1, hl]; exact sum_congr rfl fun _ _ => by push_cast; ring
  rcases qcP.mp hb, qcP.mp hG, qcP.mp hL2, qcP.mp h1 with
    ⟨⟨w1, p1', e1⟩, ⟨w2, p2', e2⟩, ⟨w3, p3', e3⟩, ⟨w4, p4', e4⟩⟩
  simp only [sRe, aRe, cmR, cRe, jRe] at e1; let R := pRg p hp
  exact qcO (R.sub_mem (R.sub_mem (R.add_mem p1' p2') (R.mul_mem (pN hp 2) p3'))
    (R.mul_mem (R.mul_mem (pN hp 2) (fqP hp (nd2 hp3))) p4'))
    (by linear_combination e1 + e2 - 2 * e3 - 2 * fq p 2 * e4 - 2 * fq p 2 * hL1)

private lemma cycNm3_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycNm3 p)
      (2 * fq p 2 ^ 2 - (1 / 2 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 :=
  qcW (cycN hp hp3 (s := s3) ⟨p0 hp, p1 hp⟩ (q3e rfl rfl) s3_sq
    (by refine q3e ?_ ?_ <;> simp [s3, w6, cmR, cmI, aRe, aIm, oRe, oIm])
    (L2_w6 hp hp3) (cycU1_mod_p hp hp3)) rfl (by ring)

private lemma cycNi3_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycNi3 p)
      (2 * fq p 2 ^ 2 - 2 * fq p 2 * fq p 3 + (1 / 2 : ℚ) * fq p 3 ^ 2 -
        (1 / 9 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
          (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 :=
  qcW (cycN hp hp3 (s := ⟨0, 1 / 3⟩) (u0 := ⟨1 / 2, 1 / 6⟩) ⟨p0 hp, p3i hp3⟩ (q3e rfl rfl)
    (by refine q3e ?_ ?_ <;> norm_num [sq, mRe, mIm, nRe, nIm, cRe, cIm])
    (by refine q3e ?_ ?_ <;> norm_num [cmR, cmI, aRe, aIm, oRe, oIm])
    (q3L2_one_add_omega6_div3_re hp hp3) (cycV1_mod_p hp hp3)) rfl (by ring)

private lemma spH {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (f : ℕ → ℚ) :
    ∑ k ∈ Icc 1 (p - 1), f k =
      (∑ k ∈ Icc 1 ((p - 1) / 2), f k) + ∑ j ∈ Icc 1 ((p - 1) / 2), f (p - j) := by
  have := p2h hp hp3
  rw [sSp (a := (p - 1) / 2) (by omega), show (p - 1) / 2 + 1 = p - (p - 1) / 2 by omega,
    sRf (by omega)]

private lemma n3s {p j : ℕ} (h : j ≤ p) : (-3 : ℚ) ^ (p - j) = (-3) ^ p * (-3)⁻¹ ^ j := by
  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero j (by norm_num)), ← pow_add,
    Nat.sub_add_cancel h]

private lemma hRf1 {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h1 : 0 < r) (h2 : r < p) :
    QCong (harm (p - r - 1)) (harm (r - 1) + (r : ℚ)⁻¹) p 1 := by
  simpa [show p - 1 - r = p - r - 1 by omega, show harm r = harm (r - 1) + (r : ℚ)⁻¹ by
    simpa [Nat.sub_add_cancel h1] using harm_succ (r - 1)] using
    harm_reflect_mod_p hp hp3 (r := r) (by omega)

private lemma cycU2_add_cycV2_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycU2 p + cycV2 p)
      (-(1 / 2 : ℚ) * fq p 3 ^ 2 + (10 / 9 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  set q2 := fq p 2; set q3 := fq p 3; set x : Q3 := q3c (-3)
  have hq2 := fqP hp (nd2 hp3); have hq3 := fqP hp (nd3 hp3); have i3 := pi3 hp3
  have m3 : PInt p (-3) := pNg (pN hp 3); have hxp := q3pQ hp m3; have := p2h hp hp3
  have hp3m : QCong ((-3 : ℚ) ^ p) (-3) p 1 :=
    n3p hp hp3 ▸ qcO (pMl hp m3 hq3) (by ring)
  have h1x : 1 - x = q3c 4 := by rw [← map_one q3c, ← map_sub]; norm_num
  have h4p := t2p hp 2; norm_num at h4p
  have hQp : QCong (q3Qp p x).re (8 * q2 - 3 * q3) p 1 := by
    have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [q3Qp, h1x, ← map_pow, ← map_pow, cmR, sRe, aRe, cRe, cRe, oRe, n3p hp hp3, h4p]
    exact qcO (pMl hp (pN hp 4) (pPw hp hq2 2)) (by field_simp; ring)
  have hsr : ∀ f, (q3S p f x).re = ∑ k ∈ Icc 1 (p - 1), f k * (-3) ^ k := fun f => by
    simp only [q3S, smR, x, ← map_pow, cmR, cRe]
  have hL2 : QCong (q3L2 p x).re (cycU2 p - 3 * cycV2 p) p 1 := by
    rw [show q3L2 p x = q3S p _ x from rfl, hsr, spH hp hp3, cycU2, cycV2, sub_eq_add_neg, mul_sum,
      ← sum_neg_distrib]
    simp_rw [div_eq_inv_mul]
    refine qcA hp (qcR hp _) (qcSm hp _ _ _ fun j hj => ?_)
    have h1 := ic1 hj; have h2 : j < p := by have := mem_Icc.mp hj; omega
    rw [n3s h2.le]; exact qcW (qcMl hp (pI2 hp (by omega) (by omega))
      (pMl hp m3 (pPw hp i3 j)) (qsi2 hp h1 h2) (qcRt hp (pPw hp i3 j) hp3m)) rfl (by ring)
  have hG : QCong (q3G p x).re (cycNm3 p + 3 * cycNi3 p + 3 * cycV2 p) p 1 := by
    rw [q3G, hsr, spH hp hp3, show ∑ k ∈ Icc 1 ((p - 1) / 2), harm (k - 1) / k * (-3) ^ k =
        cycNm3 p from sum_congr rfl fun _ _ => by ring, add_assoc, cycNi3, cycV2, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine qcA hp (qcR hp _) (qcSm hp _ _ _ fun j hj => ?_)
    have h1 := ic1 hj; have h2 : j < p := by have := mem_Icc.mp hj; omega
    have hji := pIl h1 h2; rw [div_eq_mul_inv, mul_right_comm, n3s h2.le]
    exact qcW (qcMl hp (pMl hp (hmP hp (n := p - j - 1) (by omega))
      (pIl (p := p) (by omega) (by omega)))
      (pMl hp m3 (pPw hp i3 j)) (qcMl hp (hmP hp (n := p - j - 1) (by omega)) (pNg hji)
        (hRf1 hp hp3 h1 h2) (qsi1 hp h1 h2)) (qcRt hp (pPw hp i3 j) hp3m)) (by ring) (by ring)
  have hL4 : QCong (q3L2 p (1 - x)).re (-(cycNm3 p + 3 * cycNi3 p + 3 * cycV2 p)) p 1 :=
    qcT hp (qcW (qcNg (qcS (q3G_p hp hp3 hxp).1)) (by rw [nRe, neg_neg]) rfl) (qcNg hG)
  have him : (q3Qp p x).im = 0 := by
    rw [q3Qp, h1x, ← map_pow, ← map_pow, cmI, sIm, aIm, cIm, cIm, oIm]; ring
  have hl4 : QCong (q3c (1 / 2) * q3Qp p x ^ 2).re (1 / 2 * (8 * q2 - 3 * q3) ^ 2) p 1 := by
    rw [cmR, sq, mRe, him, mul_zero, sub_zero, ← sq]
    exact qcL hp (p2i hp3) (qcong_sq_of_qcong hp (q3Qpp hp hp3 hxp).1
      (pSb hp (pMl hp (pN hp 8) hq2) (pMl hp (pN hp 3) hq3)) hQp)
  have cp := cycP hp hp3; let R := pRg p hp
  have hc4 := (q3_C4 hp hp3 hxp).1
  have hxr : x ^ p = q3c ((-3) ^ p) := (map_pow q3c (-3) p).symm
  have h1r : 1 - x ^ p = q3c (1 - (-3) ^ p) := by rw [hxr, ← map_one q3c, ← map_sub]
  rw [h1r, hxr, sRe, nRe, cmR, cmR, cmR] at hc4
  have hr4 := qcB hp (qcNg (qcMl hp (pPw hp m3 p)
    (R.sub_mem cp.2.2.1 (R.mul_mem (pN hp 3) cp.2.2.2.1))
    hp3m hL2)) (qcMl hp (R.sub_mem R.one_mem (pPw hp m3 p)) (R.neg_mem (R.add_mem (R.add_mem
      cp.2.2.2.2.2.2.1 (R.mul_mem (pN hp 3) cp.2.2.2.2.2.2.2)) (R.mul_mem (pN hp 3) cp.2.2.2.1)))
    (qcB hp (qcR hp 1) hp3m) hL4)
  rw [cmR] at hl4
  exact qcW (qcL hp (p3i hp3) (qcB hp (qcT hp (qcS hr4) (qcT hp (qcS hc4) hl4))
    (qcL hp (pN hp 4) (qcA hp (cycNm3_mod_p hp hp3) (qcL hp (pN hp 3) (cycNi3_mod_p hp hp3))))))
    (by ring) (by ring)

private lemma cyc_eq_E2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycUH2 p - 3 * cycVH2 p)
      (-2 * fq p 2 ^ 2 + 3 * fq p 2 * fq p 3 - (3 / 4 : ℚ) * fq p 3 ^ 2) p 1 := by
  set m := (p - 1) / 2; set q2 := fq p 2; set q3 := fq p 3
  have := p2h hp hp3; have hq3 := fqP hp (nd3 hp3); have m3 : PInt p (-3) := pNg (pN hp 3)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hs1 : (1 + s3) ^ 2 = q3c (-2) * (1 - s3) := q3e
    (by rw [cmR]; norm_num [sq, s3, mRe, aRe, aIm, sRe, oRe, oIm])
    (by rw [cmI]; norm_num [sq, s3, mIm, aRe, aIm, sIm, oRe, oIm])
  have hs2 : (1 - s3) ^ 2 = q3c (-2) * (1 + s3) := by
    simpa [map_pow, map_add, map_sub, map_one, map_mul, jcE, show q3j s3 = -s3 from q3e rfl rfl,
      sub_eq_add_neg] using congr_arg q3j hs1
  have hb := binEv (2 * p) s3_sq
  rw [pow_mul, pow_mul, hs1, hs2, mul_pow, mul_pow, ← map_pow, ← mul_add, cmR,
    add_comm ((1 - s3) ^ p),
    s3_pr hp hp3, (oddP hp hp3).neg_pow, neg_mul, ← mul_pow, show (2 : ℚ) * 2 = 2 ^ 2 by norm_num,
    t2p hp 2, Nat.mul_div_cancel_left p (by omega), ← Nat.sub_add_cancel hp.pos, icS (p - 1),
    sum_insert (by simp), Nat.sub_add_cancel hp.pos, Nat.choose_self, Nat.cast_one, mul_one,
    spH hp hp3, show ∑ j ∈ Icc 1 m, 2 * ((2 * p).choose (2 * (p - j)) : ℚ) * (-3) ^ (p - j) =
      (-3 : ℚ) ^ p * ∑ k ∈ Icc 1 m, 2 * ((2 * p).choose (2 * k) : ℚ) * (-3)⁻¹ ^ k by
      rw [mul_sum]; refine sum_congr rfl fun k hk => ?_; have := mem_Icc.mp hk
      rw [show 2 * (p - k) = 2 * p - 2 * k by omega, Nat.choose_symm (by omega), n3s (by omega)]
      ring] at hb
  have hcs : ∀ {a : ℚ}, PInt p a →
      QCong (∑ k ∈ Icc 1 m, 2 * (((2 * p).choose (2 * k) : ℚ) / p) * a ^ k)
        (-2 * ((∑ k ∈ Icc 1 m, a ^ k / k) -
          2 * p * ∑ k ∈ Icc 1 m, a ^ k * harm (2 * k - 1) / k)) p 2 := fun ha => by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]; refine qcSm hp _ _ _ fun k hk => ?_
    have := mem_Icc.mp hk; have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc := cdp hp hp3 (d := 2) (q := 0) (r := 2 * k) (by omega) (by omega) (by omega) (by omega)
    simp only [zero_mul, zero_add, Nat.choose_zero_right,
      show (-1 : ℚ) ^ (2 * k - 1) = -1 from Odd.neg_one_pow ⟨k - 1, by omega⟩] at hc
    exact qcW (qcRt hp (pPw hp ha k) (qcL hp (pN hp 2) hc)) (by ring) (by push_cast; field_simp)
  have hcb := qcA hp (hcs m3) (qcL hp (pPw hp m3 p) (hcs (pi3 hp3)))
  rw [show (∑ k ∈ Icc 1 m, 2 * (((2 * p).choose (2 * k) : ℚ) / p) * (-3) ^ k) + (-3) ^ p *
        ∑ k ∈ Icc 1 m, 2 * (((2 * p).choose (2 * k) : ℚ) / p) * (-3)⁻¹ ^ k =
        -8 * q2 + 6 * q3 - 4 * p * q2 ^ 2 by
      apply mul_left_cancel₀ hp0
      have hf : ∀ a : ℚ, p * ∑ k ∈ Icc 1 m, 2 * (((2 * p).choose (2 * k) : ℚ) / p) * a ^ k =
        ∑ k ∈ Icc 1 m, 2 * (2 * p).choose (2 * k) * a ^ k := fun _ => by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by field_simp
      rw [mul_add, hf, mul_left_comm, hf]; rw [n3p hp hp3] at hb ⊢; linear_combination -hb,
    n3p hp hp3, ← cycU1, ← cycUH2, ← cycV1, ← cycVH2] at hcb
  rcases qcP.mp hcb, qcP.mp (cyc_eq_E1 hp hp3), qcP.mp (cyc_eq_E3 hp hp3),
    qcP.mp (cycV1_mod_p hp hp3)
    with ⟨⟨w0, p0', e0⟩, ⟨w1, p1', e1⟩, ⟨w2, p2', e2⟩, ⟨w3, p3', e3⟩⟩
  let R := pRg p hp
  exact qcO (R.mul_mem (p2i hp3) (R.add_mem (R.sub_mem (R.sub_mem (R.mul_mem (pN hp 2) p1')
    (R.mul_mem (pN hp 6) (R.add_mem p2' (R.mul_mem hq3 p3')))) p0')
    (R.mul_mem (R.mul_mem (pN hp 12) hq3) (cycP hp hp3).2.2.2.2.2.1)))
    (mul_left_cancel₀ hp0 (by linear_combination (-e0 + 2 * e1 - 6 * e2 - 6 * p * q3 * e3) / 2))

private lemma c3p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (((3 * p).choose p : ℕ) : ℚ) 3 p 3 := by
  have h1 := Nat.add_one_mul_choose_eq (3 * p - 1) (p - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hp.pos] at h1
  rw [show (3 * p).choose p = 3 * (3 * p - 1).choose (0 * p + (p - 1)) from
    Nat.eq_of_mul_eq_mul_left hp.pos (by simp only [zero_mul, zero_add]; linarith),
    Nat.cast_mul, cShf (by omega) (by omega)]
  simp only [zero_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero,
    prod_const_one, inv_one, mul_one, Nat.cast_one, one_mul,
    show (-1 : ℚ) ^ (p - 1) = 1 from Even.neg_one_pow ⟨(p - 1) / 2, by have := p2h hp hp3; omega⟩]
  have hp3' := prod_one_add_p_mod_p3 hp (by omega) (Icc 1 (p - 1)) (fun j => -(3 : ℚ) * (j : ℚ)⁻¹)
    fun j hj => pMl hp (pZ hp (-3)) (pIl (ic1 hj) (icp hj))
  rw [← mul_sum, ← harm,
    show ∑ j ∈ Icc 1 (p - 1), (-(3 : ℚ) * (j : ℚ)⁻¹) ^ 2 = 9 * harm2 (p - 1) by
    rw [harm2, mul_sum]; exact sum_congr rfl fun _ _ => by ring] at hp3'
  have hh := harm_pred_mod_p2 hp hp3
  simpa using qcL hp (pN hp 3) (qcT hp (z := 1) hp3' (qcW (qcA hp (qcA hp (qcR hp 1)
    (qcL hp (pZ hp (-3)) (qcMp hh))) (qcL hp (p2i hp3) (qcMp (qcMp (qcB hp
      (qcL hp (pN hp 9) (qcong_sq_of_qcong hp (hmP hp (by omega)) (p0 hp) (qcM hp (by omega) hh)))
      (qcL hp (pN hp 9) (harm2_pred_mod_p hp hp3))))))) (by push_cast; ring) (by ring)))

private lemma cyc_eq_E4 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((cycU2 p + cycV2 p) + (8 / 3 : ℚ) * cycUH2 p)
      ((8 / 3 : ℚ) * fq p 2 ^ 2 - (1 / 2 : ℚ) * fq p 3 ^ 2) p 1 := by
  set m := (p - 1) / 2; set q2 := fq p 2; set q3 := fq p 3
  have := p2h hp hp3; have hq2 := fqP hp (nd2 hp3); have hq3 := fqP hp (nd3 hp3)
  have m3 : PInt p (-3) := pNg (pN hp 3); have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let g : ℕ → ℚ := fun r => ((3 * p).choose (2 * r) : ℚ) / p
  have hc1 : (1 + s3) ^ 3 = q3c (-8) := by
    refine q3e ?_ ?_ <;>
      norm_num [pow_succ, pow_zero, s3, mRe, mIm, aRe, aIm, nRe, nIm, oRe, oIm, cRe, cIm]
  have hc2 : (1 - s3) ^ 3 = q3c (-8) := by
    simpa [map_pow, map_add, map_one, jcE, show q3j s3 = -s3 from q3e rfl rfl, sub_eq_add_neg]
      using congr_arg q3j hc1
  have hb := binEv (3 * p) s3_sq
  rw [pow_mul, pow_mul, hc1, hc2, ← map_pow, (oddP hp hp3).neg_pow, aRe, cRe,
    show 3 * p / 2 = p + m by omega, sSp (a := p) (by omega), sSh, ← Nat.sub_add_cancel hp.pos,
    icS (p - 1), sum_insert (by simp), Nat.sub_add_cancel hp.pos, spH hp hp3,
    show (3 * p).choose (2 * p) = (3 * p).choose p from
      (show 2 * p = 3 * p - p by omega) ▸ Nat.choose_symm (by omega)] at hb
  have hsum : (-(8 : ℚ) ^ p - 1 - (3 * p).choose p * (-3) ^ p) / p =
      (∑ k ∈ Icc 1 m, g k * (-3) ^ k) + (-3) ^ p * (∑ k ∈ Icc 1 m, g (p - k) * (-3)⁻¹ ^ k) +
      (-3) ^ p * ∑ k ∈ Icc 1 m, g (p + k) * (-3) ^ k := by
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℚ) hp0)
    have hf : ∀ (h : ℕ → ℕ) (a : ℚ) (c : ℚ), (∀ k ∈ Icc 1 m, (-3 : ℚ) ^ h k = c * a ^ k) →
        2 * p * (c * ∑ k ∈ Icc 1 m, g (h k) * a ^ k) =
          ∑ k ∈ Icc 1 m, 2 * ((3 * p).choose (2 * h k) : ℚ) * (-3) ^ h k := fun h a c he => by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun k hk => by rw [he k hk]; dsimp [g]; field_simp
    rw [mul_assoc (2 : ℚ) p, mul_div_cancel₀ _ hp0, mul_add, mul_add,
      ← one_mul (∑ k ∈ Icc 1 m, g k * (-3) ^ k),
      hf (fun k => k) (-3) 1 fun _ _ => (one_mul _).symm,
      hf (p - ·) (-3)⁻¹ ((-3) ^ p) fun _ hk => n3s (by have := mem_Icc.mp hk; omega),
      hf (p + ·) (-3) ((-3) ^ p) fun _ _ => pow_add _ _ _]; linarith
  have h8p := t2p hp 3; norm_num at h8p
  have hlhs : QCong ((-(8 : ℚ) ^ p - 1 - (3 * p).choose p * (-3) ^ p) / p)
      (-24 * q2 + 9 * q3 - 24 * p * q2 ^ 2) p 2 := qcC1 hp (qcT hp
    (by rw [mul_div_cancel₀ _ hp0]; exact qcB hp (qcR hp _) (qcRt hp (pPw hp m3 p) (c3p hp hp3)))
    (by rw [h8p, n3p hp hp3]; exact qcO (pMl hp (pZ hp (-8)) (pPw hp hq2 3)) (by push_cast; ring)))
  have href : ∀ (q : ℕ), q < 2 → ∀ {a : ℚ}, PInt p a →
      QCong (∑ k ∈ Icc 1 m, (((3 * p).choose (q * p + (p - 2 * k)) : ℚ) / p) * a ^ k)
        (3 * Nat.choose 2 q * (-(1 / 2) * (∑ k ∈ Icc 1 m, a ^ k / k) +
          (1 - q / 2) / 2 * p * (∑ k ∈ Icc 1 m, a ^ k / k ^ 2) +
          3 / 2 * p * ∑ k ∈ Icc 1 m, a ^ k * harm (2 * k - 1) / k)) p 2 := fun q hq a ha => by
    simp only [mul_add, mul_sum, ← sum_add_distrib]; refine qcSm hp _ _ _ fun k hk => ?_
    have := mem_Icc.mp hk; have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc := cdp hp hp3 (d := 3) (q := q) (r := p - 2 * k)
      (by omega) (by omega) (by omega) (by omega)
    rw [Even.neg_one_pow ⟨m - k, by omega⟩, mul_one] at hc
    have ki := pIl (p := p) (k := 2 * k) (by omega) (by omega)
    have ki2 := pI2 hp (k := 2 * k) (by omega) (by omega)
    have hH := pAd hp (hmP hp (n := 2 * k - 1) (by omega)) ki
    have hd : QCong ((q * p + (p - 2 * k) : ℕ) : ℚ)⁻¹
        (-((2 * k : ℕ) : ℚ)⁻¹ - (q + 1 : ℕ) * p * (((2 * k : ℕ) : ℚ) ^ 2)⁻¹) p 2 := by
      simpa [show ((q * p + (p - 2 * k) : ℕ) : ℚ) = (q + 1 : ℤ) * p - (2 * k : ℕ) by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring] using
        qcong_geom_sub_mod_p2 hp (k := 2 * k) (by omega) (by omega) (q + 1)
    have hbr := qcB hp (qcR hp 1) (qcL hp (pN hp 3)
      (qcMp (hRf1 hp hp3 (r := 2 * k) (by omega) (by omega))))
    have hpr := qcT hp (qcMl hp
      (pQc hp (pSb hp (pNg ki) (pMl hp (pMl hp (pN hp _) (pN hp p)) ki2)) hd)
      (pSb hp (p1 hp) (pMl hp (pN hp 3) (pMl hp (pN hp p) hH))) hd hbr)
      (qcO (y := -(2 * (k : ℚ))⁻¹ + (1 - q / 2) * p / (2 * k ^ 2) +
          3 * p * harm (2 * k - 1) / (2 * k))
        (w := ((3 * (q + 1) : ℕ) : ℚ) * (((2 * k : ℕ) : ℚ) ^ 2)⁻¹ *
          (harm (2 * k - 1) + ((2 * k : ℕ) : ℚ)⁻¹))
        (pMl hp (pMl hp (pN hp (3 * (q + 1))) ki2) hH)
        (by rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> (push_cast; field_simp; ring)))
    exact qcW (qcRt hp (pPw hp ha k) (qcT hp (by simpa only [mul_assoc] using hc)
      (qcW (qcL hp (pMl hp (pN hp 3) (pN hp (Nat.choose 2 q))) hpr) (by ring) rfl)))
      rfl (by ring)
  have hSa : QCong (∑ k ∈ Icc 1 m, g k * (-3) ^ k)
      (-(3 / 2) * cycU1 p + 9 / 2 * p * cycUH2 p) p 2 := by
    rw [cycU1, cycUH2, mul_sum, mul_sum, ← sum_add_distrib]; refine qcSm hp _ _ _ fun k hk => ?_
    have := mem_Icc.mp hk
    have hc := cdp hp hp3 (d := 3) (q := 0) (r := 2 * k) (by omega) (by omega) (by omega) (by omega)
    simp only [zero_mul, zero_add, Nat.choose_zero_right,
      show (-1 : ℚ) ^ (2 * k - 1) = -1 from Odd.neg_one_pow ⟨k - 1, by omega⟩] at hc
    exact qcW (qcRt hp (pPw hp m3 k) hc) rfl (by push_cast; ring)
  have hSb : QCong (∑ k ∈ Icc 1 m, g (p - k) * (-3)⁻¹ ^ k)
      (-3 * cycV1 p + 3 / 2 * p * cycV2 p + 9 * p * cycVH2 p) p 2 :=
    qcW (href 1 (by omega) (pi3 hp3)) (sum_congr rfl fun k hk => by
      simp only [g, show 2 * (p - k) = 1 * p + (p - 2 * k) by have := mem_Icc.mp hk; omega])
      (by norm_num [cycV1, cycV2, cycVH2]; ring)
  have hSc : QCong (∑ k ∈ Icc 1 m, g (p + k) * (-3) ^ k)
      (-(3 / 2) * cycU1 p + 3 / 2 * p * cycU2 p + 9 / 2 * p * cycUH2 p) p 2 :=
    qcW (href 0 (by omega) m3) (sum_congr rfl fun k hk => by
      have := mem_Icc.mp hk; simp only [g, zero_mul, zero_add]
      rw [show 2 * (p + k) = 3 * p - (p - 2 * k) by omega, Nat.choose_symm (by omega)])
      (by norm_num [cycU1, cycU2, cycUH2]; ring)
  have htot := qcT hp (qcS hlhs) (hsum ▸ qcA hp (qcA hp hSa (qcL hp (pPw hp m3 p) hSb))
    (qcL hp (pPw hp m3 p) hSc))
  rw [n3p hp hp3] at htot
  rcases qcP.mp htot, qcP.mp (cyc_eq_E1 hp hp3), qcP.mp (cyc_eq_E3 hp hp3),
    qcP.mp (cyc_eq_E2 hp hp3), qcP.mp (cycU1_mod_p hp hp3), qcP.mp (cycV1_mod_p hp hp3) with
    ⟨⟨w0, p0', e0⟩, ⟨w1, p1', e1⟩, ⟨w2, p2', e2⟩, ⟨w3, p3', e3⟩, ⟨w4, p4', e4⟩, ⟨w5, p5', e5⟩⟩
  have cp := cycP hp hp3; let R := pRg p hp; have i2 := p2i hp3; have i3 := p3i hp3
  exact qcO (R.mul_mem (pN hp 2) (R.mul_mem (R.pow_mem i3 2) (R.add_mem
    (R.add_mem (R.add_mem (R.add_mem (R.add_mem p0' (R.mul_mem (pN hp 3) p1'))
      (R.mul_mem (pN hp 9) p2')) (R.mul_mem (pN hp 6) p3'))
      (R.mul_mem hq3 (R.add_mem (R.mul_mem (R.mul_mem (pN hp 9) i2) p4')
        (R.mul_mem (pN hp 9) p5'))))
    (R.neg_mem (R.mul_mem (R.mul_mem (pN hp 9) i2) (R.mul_mem hq3 (R.add_mem
      (R.add_mem cp.2.2.1 cp.2.2.2.1) (R.add_mem (R.mul_mem (pN hp 3) cp.2.2.2.2.1)
        (R.mul_mem (pN hp 6) cp.2.2.2.2.2.1)))))))))
    (mul_left_cancel₀ hp0 (by linear_combination 2 / 9 * (e0 + 3 * e1 + 9 * e2 + 6 * p * e3 +
      9 / 2 * p * q3 * e4 + 9 * p * q3 * e5)))

private lemma cycUH2_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycUH2 p)
      (fq p 2 ^ 2 - (5 / 12 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 :=
  qcW (qcL hp (pMl hp (pN hp 3) (pPw hp (p2i hp3) 3))
    (qcB hp (cyc_eq_E4 hp hp3) (cycU2_add_cycV2_mod_p hp hp3))) (by ring) (by ring)

private lemma cycU1_mod_p2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycU1 p)
      (-2 * fq p 2 + (p : ℚ) * fq p 2 ^ 2 - (5 / 12 : ℚ) * p * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 2 :=
  qcW (qcA hp (cyc_eq_E1 hp hp3) (qcMp (cycUH2_mod_p hp hp3))) (by ring) (by ring)

private lemma cycVH2_mod_p {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycVH2 p)
      ((fq p 2 - (1 / 2 : ℚ) * fq p 3) ^ 2 - (5 / 36 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 :=
  qcW (qcL hp (p3i hp3) (qcB hp (cycUH2_mod_p hp hp3) (cyc_eq_E2 hp hp3))) (by ring) (by ring)

private lemma cycV1_mod_p2 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (cycV1 p)
      (-2 * fq p 2 + fq p 3 + (p : ℚ) * fq p 2 ^ 2 - (1 / 2 : ℚ) * p * fq p 3 ^ 2 -
        (5 / 36 : ℚ) * p * (legendreSym 3 (p : ℤ) : ℚ) *
          (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 2 :=
  qcW (qcA hp (cyc_eq_E3 hp hp3) (qcMp (cycVH2_mod_p hp hp3))) (by ring) (by ring)

private lemma odd_half {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : p = 2 * ((p - 1) / 2) + 1 := by
  obtain ⟨r, hr⟩ := hp.odd_of_ne_two (by omega); omega

private lemma nd30 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {b : ℕ}
    (hb : b ∣ 576 ∨ (5 < p ∧ b ∣ 15)) : ¬ (p : ℤ) ∣ b := fun h => by
  have h6 := ndM hp (ndS (m := 2) (by omega) (by omega)) (ndS (m := 3) (by omega) (by omega))
  rcases hb with hb | ⟨_, hb⟩
  · exact h6 ((iPr hp).dvd_of_dvd_pow (h.trans ((Int.ofNat_dvd.mpr hb).trans (by norm_num : (576 :
      ℤ) ∣ 6 ^ 6))))
  · exact ndM hp h6 (ndS (m := 5) (by omega) (by omega))
      (h.trans ((Int.ofNat_dvd.mpr hb).trans (by norm_num : (15 : ℤ) ∣ 6 * 5)))

private lemma pNo {p : ℕ} (hp : p.Prime) (n : ℕ) [n.AtLeastTwo] : PInt p (ofNat(n)) :=
  Nat.cast_ofNat (R := ℚ) (n := n) ▸ pN hp n

private lemma pF1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b k : ℕ) [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (1 / ofNat(b)) :=
  ⟨1, b, nd30 hp hp3 (Or.inl ⟨k, h.symm⟩),
    by rw [Int.cast_one, Int.cast_natCast]; exact congrArg (1 / ·) (Nat.cast_ofNat (n := b)).symm⟩

private lemma pFo {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a b k : ℕ) [a.AtLeastTwo] [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (ofNat(a) / ofNat(b)) :=
  ⟨a, b, nd30 hp hp3 (Or.inl ⟨k, h.symm⟩),
    by
      simp only [Int.cast_natCast]
      exact congrArg₂ (· / ·) (Nat.cast_ofNat (n := a)).symm (Nat.cast_ofNat (n := b)).symm⟩

private lemma pFn1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b k : ℕ) [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (-1 / ofNat(b)) := by
  rw [neg_div]; exact pNg (pF1 hp hp3 b k h)

private lemma pFno {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a b k : ℕ) [a.AtLeastTwo] [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (-ofNat(a) / ofNat(b)) := by
  rw [neg_div]; exact pNg (pFo hp hp3 a b k h)

private lemma pFi {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b k : ℕ) [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (ofNat(b) : ℚ)⁻¹ := by simpa using pF1 hp hp3 b k h

private lemma pFni {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (b k : ℕ) [b.AtLeastTwo]
    (h : b * k = 576) : PInt p (-ofNat(b) : ℚ)⁻¹ := by
  rw [inv_neg]; exact pNg (pFi hp hp3 b k h)

private lemma fq2P {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : PInt p (fq p 2) :=
  fqP hp fun h => nd30 hp hp3 (Or.inl ⟨288, rfl⟩) h

private lemma fq3P {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : PInt p (fq p 3) :=
  fqP hp fun h => nd30 hp hp3 (Or.inl ⟨192, rfl⟩) h

private lemma fq48P {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : PInt p (fq p 48) :=
  fqP hp fun h => nd30 hp hp3 (Or.inl ⟨12, rfl⟩) h

private lemma pLa1 {p : ℕ} (hp : p.Prime) (c a : ℕ) [c.AtLeastTwo] :
    PInt p (ofNat(c) * (a : ℚ) + 1) := pAd hp (pMl hp (pNo hp c) (pN hp a)) (p1 hp)

private lemma pLa2 {p : ℕ} (hp : p.Prime) (c a d : ℕ) [c.AtLeastTwo] [d.AtLeastTwo] :
    PInt p (ofNat(c) * (a : ℚ) + ofNat(d)) :=
  pAd hp (pMl hp (pNo hp c) (pN hp a)) (pNo hp d)

private lemma p1p {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) : PInt p (1 + p * x) :=
  pAd hp (p1 hp) (pMl hp (pN hp p) hx)

private lemma p2p {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y) :
    PInt p (1 + p * x + (p : ℚ) ^ 2 * y) :=
  pAd hp (p1p hp hx) (pMl hp (pPw hp (pN hp p) 2) hy)

private lemma pIs {p s : ℕ} (hp : p.Prime) (h1 : 1 ≤ s) (h2 : s < p) : PInt p ((s : ℚ) ^ 2)⁻¹ := by
  rw [← inv_pow]; exact pPw hp (pIl h1 h2) 2

private lemma nz1p {p : ℕ} {x : ℚ} (hx : PInt p x) : 1 + (p : ℚ) * x ≠ 0 := fun h => by
  rcases hx with ⟨u, v, hv, rfl⟩; have := v_ne_zero hv; field_simp at h
  exact hv ⟨-u, by exact_mod_cast show (v : ℚ) = p * (-u) by linarith⟩

private lemma Icc_succ (n : ℕ) : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
  ext s; simp only [mem_Icc, mem_insert]; omega

private lemma sum_Icc_succ (f : ℕ → ℚ) (n : ℕ) :
    ∑ s ∈ Icc 1 (n + 1), f s = ∑ s ∈ Icc 1 n, f s + f (n + 1) := by
  rw [Icc_succ, sum_insert (by simp), add_comm]

private lemma prod_Icc_succ (f : ℕ → ℚ) (n : ℕ) :
    ∏ s ∈ Icc 1 (n + 1), f s = (∏ s ∈ Icc 1 n, f s) * f (n + 1) := by
  rw [Icc_succ, prod_insert (by simp), mul_comm]

private lemma harm_sub1 {k : ℕ} (hk : 1 ≤ k) : harm k = harm (k - 1) + (k : ℚ)⁻¹ := by
  simpa [Nat.sub_add_cancel hk] using harm_succ (k - 1)

private lemma qR {p e : ℕ} (hp : p.Prime) {x y x' y' : ℚ} (h : QCong x y p e)
    (hx : x' = x := by ring1) (hy : y = y' := by ring1) : QCong x' y' p e :=
  qcT hp (qcE hp hx) (qcT hp h (qcE hp hy))

private lemma qY {p e : ℕ} (hp : p.Prime) {x y y' : ℚ} (h : QCong x y p e)
    (hy : y = y' := by ring1) : QCong x y' p e := qcT hp h (qcE hp hy)

private lemma qcD1 {p : ℕ} (hp : p.Prime) {x y z : ℚ} (hz : PInt p z)
    (h : QCong x (y + p * z) p 2) : QCong x y p 1 :=
  qcT hp (qcM hp (by omega) h) (qcP.mpr ⟨z, hz, by ring⟩)

private lemma qcMp2 {p e : ℕ} {x y : ℚ} (h : QCong x y p e) :
    QCong ((p : ℚ) ^ 2 * x) ((p : ℚ) ^ 2 * y) p (e + 2) := by
  simpa [add_comm 2 e] using qcPp (d := 2) h

private lemma qcSq {p e : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y)
    (h : QCong x y p e) : QCong (x ^ 2) (y ^ 2) p e := by simpa [sq] using qcMl hp hx hy h h

private lemma qc1M {p : ℕ} (hp : p.Prime) {u v x y : ℚ} (hx : PInt p x) (hy : PInt p y)
    (hu : QCong u (1 + p * x) p 2) (hv : QCong v (1 + p * y) p 2) :
    QCong (u * v) (1 + p * (x + y)) p 2 :=
  qcT hp (qcMl hp (pQc hp (p1p hp hx) hu) (p1p hp hy) hu hv)
    (qcP.mpr ⟨x * y, pMl hp hx hy, by ring⟩)

private lemma qc1Iv {p : ℕ} (hp : p.Prime) {u x : ℚ} (hx : PInt p x)
    (hu : QCong u (1 + p * x) p 2) : QCong u⁻¹ (1 + p * (-x)) p 2 := by
  rcases qcP.mp hu with ⟨w, hw, h⟩; rw [show u = 1 + p * (x + p * w) by linarith]
  exact qcT hp (qcong_inv_one_add_p hp (pAd hp hx (pMl hp (pN hp p) hw)))
    (qcP.mpr ⟨-w, pNg hw, by ring⟩)

private lemma qc2M {p : ℕ} (hp : p.Prime) {u v a1 a2 b1 b2 : ℚ}
    (ha1 : PInt p a1) (ha2 : PInt p a2) (hb1 : PInt p b1) (hb2 : PInt p b2)
    (hu : QCong u (1 + p * a1 + (p : ℚ) ^ 2 * a2) p 3)
    (hv : QCong v (1 + p * b1 + (p : ℚ) ^ 2 * b2) p 3) :
    QCong (u * v) (1 + p * (a1 + b1) + (p : ℚ) ^ 2 * (a2 + b2 + a1 * b1)) p 3 :=
  qcT hp (qcMl hp (pQc hp (p2p hp ha1 ha2) hu) (p2p hp hb1 hb2) hu hv)
    (qcP.mpr ⟨a1 * b2 + a2 * b1 + p * a2 * b2, pAd hp (pAd hp (pMl hp ha1 hb2) (pMl hp ha2 hb1))
      (pMl hp (pMl hp (pN hp p) ha2) hb2), by ring⟩)

private lemma qc2Iv {p : ℕ} (hp : p.Prime) {u x y : ℚ} (hx : PInt p x) (hy : PInt p y)
    (hu : QCong u (1 + p * x + (p : ℚ) ^ 2 * y) p 3) :
    QCong u⁻¹ (1 + p * (-x) + (p : ℚ) ^ 2 * (x ^ 2 - y)) p 3 := by
  rcases qcP.mp hu with ⟨w, hw, h⟩; rw [show u = 1 + p * x + (p : ℚ) ^ 2 * (y + p * w) by linarith]
  exact qcT hp (qcong_inv_one_add_p_cube hp hx (pAd hp hy (pMl hp (pN hp p) hw)))
    (qcP.mpr ⟨-w, pNg hw, by ring⟩)

private lemma prod_one_add_p2 {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (hc : ∀ i ∈ s, PInt p (c i)) :
    QCong (∏ i ∈ s, (1 + (p : ℚ) ^ 2 * c i)) (1 + (p : ℚ) ^ 2 * ∑ i ∈ s, c i) p 3 := by
  induction s using cons_induction with
  | empty => simpa using qcR hp 1
  | cons a s ha ih =>
    simp only [prod_cons, sum_cons]; have hcs := fun i hi => hc i (mem_cons_of_mem hi)
    have hca := hc a (mem_cons_self a s)
    exact qcT hp (qcL hp (pAd hp (p1 hp) (pMl hp (pPw hp (pN hp p) 2) hca)) (ih hcs))
      (qcP.mpr ⟨p * c a * ∑ i ∈ s, c i, pMl hp (pMl hp (pN hp p) hca) (pSm hp s c hcs), by ring⟩)

private lemma qcK1 {p : ℕ} (hp : p.Prime) {u v k x y : ℚ} (hk : PInt p k) (hx : PInt p x)
    (hy : PInt p y) (hu : QCong u (k * (1 + p * x)) p 2) (hv : QCong v (1 + p * y) p 2) :
    QCong (u * v) (k * (1 + p * (x + y))) p 2 :=
  qcT hp (qcMl hp (pQc hp (pMl hp hk (p1p hp hx)) hu) (p1p hp hy) hu hv)
    (qcP.mpr ⟨k * x * y, pMl hp (pMl hp hk hx) hy, by ring⟩)

private lemma qcKM {p : ℕ} (hp : p.Prime) {u v k₁ k₂ x y : ℚ} (hk₁ : PInt p k₁) (hk₂ : PInt p k₂)
    (hx : PInt p x) (hy : PInt p y) (hu : QCong u (k₁ * (1 + p * x)) p 2)
    (hv : QCong v (k₂ * (1 + p * y)) p 2) : QCong (u * v) (k₁ * k₂ * (1 + p * (x + y))) p 2 :=
  qcT hp (qcMl hp (pQc hp (pMl hp hk₁ (p1p hp hx)) hu) (pMl hp hk₂ (p1p hp hy)) hu hv)
    (qcP.mpr ⟨k₁ * k₂ * x * y, pMl hp (pMl hp (pMl hp hk₁ hk₂) hx) hy, by ring⟩)

private lemma pow1p2 {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (n : ℕ) :
    QCong ((1 + (p : ℚ) * x) ^ n) (1 + p * (n * x)) p 2 := by
  simpa [prod_const, sum_const, nsmul_eq_mul] using
    prod_one_add_p_mod_p2 hp (range n) (fun _ => x) (fun _ _ => hx)

private lemma inv_sub_p {p j : ℕ} (hp : p.Prime) (h1 : 1 ≤ j) (h2 : j < p) :
    QCong ((p - j : ℕ) : ℚ)⁻¹ (-(j : ℚ)⁻¹) p 1 :=
  qcP.mpr ⟨((p - j : ℕ) : ℚ)⁻¹ * (j : ℚ)⁻¹, pMl hp (pIl (by omega) (by omega)) (pIl h1 h2), by
    have : (j : ℚ) ≠ 0 := by positivity
    have : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; rw [Nat.cast_sub h2.le]; ring⟩

private lemma neg3_inv (n : ℕ) : ((-3 : ℚ) ^ n)⁻¹ = (-1) ^ n * ((3 : ℚ) ^ n)⁻¹ := by
  rw [show (-3 : ℚ) = -1 * 3 by norm_num, mul_pow, mul_inv, ← inv_pow (-1 : ℚ), inv_neg, inv_one]

private lemma nd_c2k {p k : ℕ} (hp : p.Prime) (hk : 2 * k < p) : ¬(p : ℤ) ∣ (2 * k).choose k := mt
  Int.ofNat_dvd.1 fun d => (@Nat.rec (fun n => n < p → ¬p ∣ n.factorial) (fun _ => hp.not_dvd_one)
    (fun m i l x => (hp.dvd_mul.1 x).elim (l.not_ge ∘ Nat.le_of_dvd m.succ_pos) (i <| by omega)) _
    hk) (Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2*k) ▸ (d.mul_right _).mul_right _)

private lemma sum_Icc_sh (f : ℕ → ℚ) (c n : ℕ) :
    ∑ j ∈ Icc (c + 1) (c + n), f j = ∑ k ∈ Icc 1 n, f (c + k) :=
  sum_nbij (fun j => j - c) (fun _ h => by rw [mem_Icc] at h ⊢; omega)
    (fun _ a _ b h => by simp only [mem_coe, mem_Icc] at a b h; omega)
    (fun k h => ⟨c + k, by simp only [mem_coe, mem_Icc] at h ⊢; omega, Nat.add_sub_cancel_left c k⟩)
    (fun _ h => by rw [mem_Icc] at h; rw [Nat.add_sub_of_le (by omega)])

private lemma sum_Icc_rev (f : ℕ → ℚ) (c n : ℕ) (hc : n ≤ c) (h1 : 1 ≤ c := by omega) :
    ∑ j ∈ Icc (c - n) (c - 1), f j = ∑ k ∈ Icc 1 n, f (c - k) :=
  sum_nbij (fun j => c - j) (fun _ h => by rw [mem_Icc] at h ⊢; omega)
    (fun _ a _ b h => by simp only [mem_coe, mem_Icc] at a b h; omega)
    (fun k h => ⟨c - k, by simp only [mem_coe, mem_Icc] at h ⊢; omega,
      Nat.sub_sub_self (by simp only [mem_coe, mem_Icc] at h; omega)⟩)
    (fun _ h => by rw [mem_Icc] at h; congr 1; omega)

private def qchoose (x : ℚ) (k : ℕ) : ℚ :=
  ∏ j ∈ range k, (x - j) / ((j : ℚ) + 1)

private def sumT (n : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ range n, qchoose x k * qchoose (-1 - x) k / (2 * (k : ℚ) + 1)

private def termV6 (k : ℕ) : ℚ :=
  (((6 * k).choose (3 * k) * (3 * k).choose k : ℕ) : ℚ) /
    ((432 : ℚ) ^ k * (2 * (k : ℚ) + 1))

private def sumV6 (n : ℕ) : ℚ := ∑ k ∈ range n, termV6 k

private lemma qchoose_succ (x : ℚ) (k : ℕ) :
    qchoose x (k + 1) = qchoose x k * ((x - k) / ((k : ℚ) + 1)) :=
  prod_range_succ _ k

private lemma fact_choose_q (m r : ℕ) (hr : r ≤ m) :
    ((m.choose r : ℕ) : ℚ) * ((r.factorial : ℕ) : ℚ) * (((m - r).factorial : ℕ) : ℚ) =
      ((m.factorial : ℕ) : ℚ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr

private lemma choose_succ_left_q (m r : ℕ) (hr : r ≤ m) :
    (((m + 1).choose r : ℕ) : ℚ) = (m + 1) / (m + 1 - r) * m.choose r := by
  have f1 := fact_choose_q (m + 1) r (by omega); have f0 := fact_choose_q m r hr
  rw [show m + 1 - r = m - r + 1 by omega, Nat.factorial_succ (m - r), Nat.factorial_succ m] at f1
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith [show (r : ℚ) ≤ m by exact_mod_cast hr])]
  apply mul_right_cancel₀ (by positivity : (r.factorial : ℚ) * (m - r).factorial ≠ 0)
  push_cast [Nat.cast_sub hr] at f1 f0; linear_combination f1 - (m + 1) * f0

private lemma choose_succ_both_q (m r : ℕ) :
    (((m + 1).choose (r + 1) : ℕ) : ℚ) = (m + 1) / (r + 1) * m.choose r := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  exact_mod_cast (Nat.add_one_mul_choose_eq m r).symm

private lemma choose_step_two (k : ℕ) :
    (((2 * (k + 1)).choose (k + 1) : ℕ) : ℚ) * ((k : ℚ) + 1) =
      2 * (2 * (k : ℚ) + 1) * (((2 * k).choose k : ℕ) : ℚ) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, choose_succ_both_q,
    choose_succ_left_q _ _ (by omega)]
  have : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast; rw [show 2 * (k : ℚ) + 1 - k = k + 1 by ring]; field_simp; ring

private lemma choose_step_two_div (k : ℕ) :
    (((2 * k + 2).choose (k + 1) : ℕ) : ℚ) = 2 * (2 * k + 1) / (k + 1) * (2 * k).choose k := by
  have h := choose_step_two k; rw [show 2 * (k + 1) = 2 * k + 2 by omega] at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith

private lemma sumV6_eq_sumT (n : ℕ) : sumV6 n = sumT n (-1 / 6) := by
  refine sum_congr rfl fun k hk => ?_; clear hk
  suffices h : (((6 * k).choose (3 * k) * (3 * k).choose k : ℕ) : ℚ) / 432 ^ k =
      qchoose (-1 / 6) k * qchoose (-1 - (-1 / 6)) k by rw [termV6, ← h, div_div]
  induction k with
  | zero => simp [qchoose]
  | succ k ih =>
    have fs (m : ℕ) : ((m + 1).factorial : ℚ) = (m + 1) * m.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have f61 := fact_choose_q (6 * k + 6) (3 * k + 3) (by omega)
    have f60 := fact_choose_q (6 * k) (3 * k) (by omega)
    have f31 := fact_choose_q (3 * k + 3) (k + 1) (by omega)
    have f30 := fact_choose_q (3 * k) k (by omega)
    rw [show 6 * k + 6 - (3 * k + 3) = 3 * k + 3 by omega] at f61
    rw [show 6 * k - 3 * k = 3 * k by omega] at f60
    rw [show 3 * k + 3 - (k + 1) = 2 * k + 2 by omega] at f31
    rw [show 3 * k - k = 2 * k by omega] at f30; simp only [fs] at f61 f31
    set P3 : ℚ := (3 * k + 3) * (3 * k + 2) * (3 * k + 1)
    set P6 : ℚ := (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1)
    have h6 : ((6 * k + 6).choose (3 * k + 3) : ℚ) * P3 ^ 2 = (6 * k).choose (3 * k) * P6 :=
      mul_right_cancel₀ (by positivity : ((3 * k).factorial : ℚ) ^ 2 ≠ 0)
        (by dsimp [P3, P6]; push_cast at f61 f60 ⊢; linear_combination f61 - P6 * f60)
    have h3 : ((3 * k + 3).choose (k + 1) : ℚ) * ((k + 1) * (2 * k + 2) * (2 * k + 1)) =
        (3 * k).choose k * P3 :=
      mul_right_cancel₀ (by positivity : (k.factorial : ℚ) * (2 * k).factorial ≠ 0)
        (by dsimp [P3]; push_cast at f31 f30 ⊢; linear_combination f31 - P3 * f30)
    have hr : (((6 * k + 6).choose (3 * k + 3) * (3 * k + 3).choose (k + 1) : ℕ) : ℚ) =
        ((6 * k).choose (3 * k) * (3 * k).choose k : ℕ) *
          (12 * (6 * k + 1) * (6 * k + 5) / (k + 1) ^ 2) := by
      rw [mul_div_assoc', eq_div_iff (by positivity)]
      apply mul_right_cancel₀ (by positivity : P3 ^ 2 * ((2 * k + 2) * (2 * k + 1)) ≠ 0)
      have h63 := congr_arg₂ (· * ·) h6 h3; dsimp [P3, P6] at h63 ⊢
      push_cast; linear_combination (k + 1) * h63
    rw [qchoose_succ, qchoose_succ, mul_mul_mul_comm, ← ih, show 6 * (k + 1) = 6 * k + 6 by omega,
      show 3 * (k + 1) = 3 * k + 3 by omega, hr, pow_succ]; field_simp; ring

private lemma qchoose_absorb (y : ℚ) (k : ℕ) :
    ((k : ℚ) + 1) * qchoose (y + 1) (k + 1) = (y + 1) * qchoose y k := by
  induction k with
  | zero => simp [qchoose]
  | succ k ih =>
    rw [qchoose_succ (y + 1), qchoose_succ y]; push_cast; have : (k : ℚ) + 1 ≠ 0 := by positivity
    have : (k : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp; linear_combination (y - k) * ih

private lemma qchoose_shift (y : ℚ) (k : ℕ) :
    (y + 1 - k) * qchoose (y + 1) k = (y + 1) * qchoose y k := by
  have h := qchoose_absorb y k; rw [qchoose_succ] at h; have : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp at h; linarith

private lemma sumT_shift (n : ℕ) (hn : 1 ≤ n) (x : ℚ) :
    (2 * x + 1) * sumT n x - (2 * x - 1) * sumT n (x - 1) =
      2 * qchoose (x + (n : ℚ) - 1) (n - 1) * qchoose ((n : ℚ) - 1 - x) (n - 1) := by
  have hf (y : ℚ) (k : ℕ) : qchoose (-1 - y) k = (-1) ^ k * qchoose (y + k) k := by
    induction k with
    | zero => simp [qchoose]
    | succ k ih =>
      rw [qchoose_succ, ih, pow_succ, Nat.cast_succ, ← add_assoc]
      have := qchoose_absorb (y + k) k; field_simp; linarith
  rcases n with _ | m; · omega
  clear hn; induction m with
  | zero => simp [sumT, qchoose]; ring
  | succ k ih =>
    have hst : (2 * x + 1) * (qchoose x (k + 1) * qchoose (-1 - x) (k + 1)) -
        (2 * x - 1) * (qchoose (x - 1) (k + 1) * qchoose (-1 - (x - 1)) (k + 1)) =
        (2 * (k + 1) + 1) * (2 * qchoose (x + k + 1) (k + 1) * qchoose (k + 1 - x) (k + 1) - 2 *
          qchoose (x + k) k * qchoose (k - x) k) := by
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have qa (z : ℚ) : qchoose (z + 1) (k + 1) = (z + 1) / (k + 1) * qchoose z k := by
        rw [div_mul_eq_mul_div, eq_div_iff hk1]; linarith [qchoose_absorb z k]
      rw [show qchoose x (k + 1) = x / (k + 1) * qchoose (x - 1) k by simpa using qa (x - 1),
        qchoose_succ (x - 1), hf x, hf (x - 1), Nat.cast_succ, ← add_assoc,
        show x - 1 + (k + 1) = x + k by ring, qchoose_succ (x + k), qa (x + k),
        show k + 1 - x = -1 - (x - k - 2) by ring, hf (x - k - 2),
        show x - k - 2 + ↑(k + 1) = x - 1 by push_cast; ring, qchoose_succ (x - 1),
        show (k : ℚ) - x = -1 - (x - k - 1) by ring, hf (x - k - 1),
        show x - k - 1 + k = x - 1 by ring, pow_succ (-1 : ℚ)]; field_simp; ring
    have hs := congr_arg (· / (2 * (↑(k + 1) : ℚ) + 1)) hst
    rw [sub_div, mul_div_assoc, mul_div_assoc, Nat.cast_succ, mul_div_cancel_left₀ _
      (by positivity)] at hs
    simp only [Nat.add_sub_cancel, sumT, Nat.cast_succ, ← add_assoc, add_sub_cancel_right] at ih ⊢
    rw [sum_range_succ _ (k + 1), sum_range_succ _ (k + 1)]
    simp only [Nat.cast_succ, ← mul_div_assoc] at hs ⊢; linear_combination ih + hs

private lemma sumT_ptv_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {tv : ℚ}
    (htv_p : PInt p tv) :
    QCong ((2 * ((p : ℚ) * tv) + 1) * sumT p ((p : ℚ) * tv)) (1 + 2 * tv) p 3 := by
  have hpQ := pN hp p
  set m := (p - 1) / 2; have h2m : p = 2 * m + 1 := odd_half hp hp3
  have hp2m : (p : ℚ) = 2 * m + 1 := by exact_mod_cast h2m
  have hqp (k : ℕ) (hk : 1 ≤ k) : qchoose (p * tv) k * qchoose (-1 - p * tv) k =
      -(p * tv / k) * (1 + p * tv / k) *
        ∏ s ∈ Icc 1 (k - 1), (1 + (p : ℚ) ^ 2 * (-tv ^ 2 * ((s : ℚ) ^ 2)⁻¹)) := by
    rcases k with _ | r; · omega
    clear hk; induction r with
    | zero => simp [qchoose]; ring
    | succ r ih =>
      simp only [Nat.add_sub_cancel] at ih ⊢; have : (r : ℚ) + 1 ≠ 0 := by positivity
      have : (r : ℚ) + 1 + 1 ≠ 0 := by positivity
      rw [qchoose_succ _ (r + 1), qchoose_succ _ (r + 1), mul_mul_mul_comm, ih, prod_Icc_succ]
      push_cast; field_simp; ring
  have htv2 := pPw hp htv_p 2
  have hcp (n : ℕ) (hn : n < p) : ∀ s ∈ Icc 1 n, PInt p (-tv ^ 2 * ((s : ℚ) ^ 2)⁻¹) := fun s hs =>
    pMl hp (pNg htv2) (pIs hp (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega))
  have p2 := pNo hp 2; have p4 := pNo hp 4; have pm2 := pNg p2
  have h2pt := pAd hp (pMl hp p2 (pMl hp hpQ htv_p)) (p1 hp)
  have hmip := pIl (p := p) (k := m) (by omega) (by omega); set mr : ℚ := -2 * (1 + p + (p : ℚ) ^ 2)
  have hmi3 : QCong (m : ℚ)⁻¹ mr p 3 := qcP.mpr ⟨(m : ℚ)⁻¹, hmip, by
    have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); dsimp [mr]; field_simp; rw [hp2m]; ring⟩
  have hmi2 : QCong (m : ℚ)⁻¹ (-2 + p * (-2)) p 2 :=
    qcT hp (qcM hp (by omega) hmi3) (qcP.mpr ⟨-2, pm2, by dsimp [mr]; ring⟩)
  have hmi1 : QCong (m : ℚ)⁻¹ (-2) p 1 := qcD1 hp pm2 hmi2
  have hmi_sq : QCong ((m : ℚ) ^ 2)⁻¹ 4 p 1 :=
    qcT hp (by simpa [inv_pow] using qcSq hp hmip pm2 hmi1) (qcE hp (by norm_num))
  have hmid : QCong ((2 * (p * tv) + 1) * (qchoose (p * tv) m * qchoose (-1 - p * tv) m / p))
      (2 * tv + 2 * p * tv + 2 * (p : ℚ) ^ 2 * tv - 4 * (p : ℚ) ^ 2 * tv ^ 2) p 3 := by
    rw [hqp m (by omega)]; have hhm1 : QCong (harm2 (m - 1)) (-4) p 1 := by
      have hh := harm2_half_mod_p hp hp3
      have hms := sum_Icc_succ (fun s => ((s : ℚ) ^ 2)⁻¹) (m - 1)
      rw [Nat.sub_add_cancel (by omega)] at hms; rw [harm2, hms, ← harm2] at hh
      simpa [sub_eq_add_neg] using qcB hp hh hmi_sq
    have pm2t := pMl hp pm2 htv_p; have p4t2 := pMl hp p4 htv2
    have hpr : QCong (∏ s ∈ Icc 1 (m - 1), (1 + (p : ℚ) ^ 2 * (-tv ^ 2 * ((s : ℚ) ^ 2)⁻¹)))
        (1 + p * 0 + (p : ℚ) ^ 2 * (4 * tv ^ 2)) p 3 :=
      qcT hp (prod_one_add_p2 hp _ _ (hcp (m - 1) (by omega))) (by
        rw [← mul_sum]; exact qY hp (qcA hp (qcR hp 1) (qcMp2 (qcL hp (pNg htv2) hhm1))))
    have hf1 : QCong (1 + p * tv * (m : ℚ)⁻¹) (1 + p * (-2 * tv) + (p : ℚ) ^ 2 * (-2 * tv)) p 3 :=
      qY hp (qcA hp (qcR hp 1) (qcT hp (qcE hp (by ring)) (qcL hp htv_p (qcMp hmi2))))
    have hrhs := qcT hp (qc2M hp pm2t pm2t (p0 hp) p4t2 hf1 hpr)
      (qcE hp (by ring) : QCong _ (1 + p * (-2 * tv) + (p : ℚ) ^ 2 * (-2 * tv + 4 * tv ^ 2)) p 3)
    have hlhs : QCong ((2 * (p * tv) + 1) * (-tv * (m : ℚ)⁻¹))
        (2 * tv * (1 + p * (1 + 2 * tv) + (p : ℚ) ^ 2 * (1 + 2 * tv))) p 3 :=
      qcT hp (qcL hp h2pt (qcL hp (pNg htv_p) hmi3))
        (qcP.mpr ⟨4 * tv ^ 2, p4t2, by dsimp [mr]; ring⟩)
    have h12 := pAd hp (p1 hp) (pMl hp p2 htv_p); have hp0 : (p : ℚ) ≠ 0 := by positivity
    refine qcT hp (qcE hp (show _ = (2 * (p * tv) + 1) * (-tv * (m : ℚ)⁻¹) * ((1 + p * tv * (m :
        ℚ)⁻¹) * ∏ s ∈ Icc 1 (m - 1), _) by simp only [div_eq_mul_inv]; field_simp))
      (qcT hp (qcMl hp (pMl hp h2pt (pMl hp (pNg htv_p) hmip)) (p2p hp pm2t (pAd hp pm2t p4t2)) hlhs
        hrhs) (qR hp (qcL hp (pMl hp p2 htv_p) (qc2M hp h12 h12 pm2t
        (pAd hp pm2t p4t2) (qcR hp _) (qcR hp _)))))
  set Sreg := (Icc 1 (p - 1)).erase m
  have h2k1_p : ∀ k ∈ Sreg, PInt p (2 * (k : ℚ) + 1)⁻¹ := fun k hk => by
    simp only [Sreg, mem_erase, mem_Icc] at hk; have hnd : ¬ (p : ℤ) ∣ 2 * k + 1 := by
      rcases lt_or_gt_of_ne hk.1 with h | h
      · exact ndS (by omega) (by omega)
      · rw [show (2 * k + 1 : ℤ) = p + (2 * k + 1 - p) by omega, dvd_add_right dvd_rfl]
        exact ndS (by omega) (by omega)
    simpa using pIv hnd
  have hsv : QCong (∑ k ∈ Sreg, (2 * (k : ℚ) + 1)⁻¹) (-1) p 2 := by
    have h2H (n : ℕ) : harm (2 * n) =
        ∑ k ∈ range n, (2 * (k : ℚ) + 1)⁻¹ + ∑ j ∈ Icc 1 n, (2 * (j : ℚ))⁻¹ := by
      induction n with
      | zero => simp [harm_zero]
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, harm_succ, harm_succ, ih,
          sum_range_succ, sum_Icc_succ]; push_cast; ring
    have hsp : insert 0 Sreg = range m ∪ Icc (m + 1) (p - 1) := by
      ext k; simp only [Sreg, mem_insert, mem_erase, mem_Icc, mem_union, mem_range]; omega
    have htl : QCong (∑ k ∈ Icc (m + 1) (p - 1), (2 * (k : ℚ) + 1)⁻¹)
        (∑ j ∈ Icc 1 m, (2 * (j : ℚ))⁻¹ - p / 4 * harm2 m) p 2 := by
      rw [show p - 1 = m + m by omega, sum_Icc_sh, harm2, mul_sum, ← sum_sub_distrib]
      refine qcSm hp _ _ _ fun j hj => ?_; rw [mem_Icc] at hj
      rw [show 2 * ((m + j : ℕ) : ℚ) + 1 = 1 * p + (2 * j : ℕ) by push_cast; linarith]
      exact qcT hp (qcong_geom_add_mod_p2 hp (k := 2 * j) (by omega) (by omega) 1)
        (qcE hp (by push_cast; rw [mul_pow]; ring))
    have hf : QCong (∑ k ∈ insert 0 Sreg, (2 * (k : ℚ) + 1)⁻¹) 0 p 2 := by
      rw [hsp, sum_union (disjoint_left.mpr fun _ a b => by
        simp only [mem_range, mem_Icc] at a b; omega)]
      refine qcT hp (qcA hp (qcR hp _) htl) ?_
      rw [← add_sub_assoc, ← h2H m, show 2 * m = p - 1 by omega]
      simpa [div_eq_mul_inv, mul_comm (p : ℚ), mul_assoc] using
        qcB hp (harm_pred_mod_p2 hp hp3) (qcL hp (pF1 hp hp3 4 144 rfl) (qcMp (harm2_half_mod_p hp
          hp3)))
    rw [sum_insert (by simp [Sreg])] at hf; simpa using qcB hp hf (qcR hp 1)
  have hm_in : m ∈ Icc 1 (p - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hh1s : ∑ k ∈ Sreg, (k : ℚ)⁻¹ = harm (p - 1) - (m : ℚ)⁻¹ := by
    unfold harm; linarith [add_sum_erase _ (fun k : ℕ => (k : ℚ)⁻¹) hm_in]
  have hh2s : ∑ k ∈ Sreg, ((k : ℚ) ^ 2)⁻¹ = harm2 (p - 1) - ((m : ℚ) ^ 2)⁻¹ := by
    unfold harm2; linarith [add_sum_erase _ (fun k : ℕ => ((k : ℚ) ^ 2)⁻¹) hm_in]
  have knz {k : ℕ} (hk : k ∈ Sreg) : (k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp (mem_of_mem_erase hk)).1; omega)
  have hs1 : QCong (∑ k ∈ Sreg, ((k : ℚ) * (2 * k + 1))⁻¹) (4 + 2 * p) p 2 := by
    rw [show ∑ k ∈ Sreg, ((k : ℚ) * (2 * k + 1))⁻¹ = harm (p - 1) - (m : ℚ)⁻¹ - 2 * ∑ k ∈ Sreg, (2 *
        (k : ℚ) + 1)⁻¹ by
      rw [← hh1s, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun k hk => ?_
      have := knz hk; have : (2 : ℚ) * k + 1 ≠ 0 := by positivity
      field_simp; ring]
    exact qY hp (qcB hp (qcB hp (harm_pred_mod_p2 hp hp3) hmi2) (qcL hp p2 hsv))
  have hs2 : QCong (∑ k ∈ Sreg, ((k : ℚ) ^ 2 * (2 * k + 1))⁻¹) (-12) p 1 := by
    rw [show ∑ k ∈ Sreg, ((k : ℚ) ^ 2 * (2 * k + 1))⁻¹ = harm2 (p - 1) - ((m : ℚ) ^ 2)⁻¹ - 2 * (harm
        (p - 1) - (m : ℚ)⁻¹) + 4 * ∑ k ∈ Sreg, (2 * (k : ℚ) + 1)⁻¹ by
      rw [← hh1s, ← hh2s, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      have := knz hk; have : (2 : ℚ) * k + 1 ≠ 0 := by positivity
      field_simp; ring]
    exact qcT hp (qcA hp (qcB hp (qcB hp (harm2_pred_mod_p hp hp3) hmi_sq) (qcL hp p2 (qcB hp (qcM
      hp (by omega) (harm_pred_mod_p2 hp hp3)) hmi1))) (qcL hp p4 (qcM hp (by omega) hsv))) (qcE hp
      (by norm_num))
  have hreg_s : QCong (∑ k ∈ Sreg, (2 * (p * tv) + 1) * (qchoose (p * tv) k * qchoose (-1 - p * tv)
      k / (2 * k + 1)))
      (-(2 * (p * tv) + 1) * tv * (p * ∑ k ∈ Sreg, ((k : ℚ) * (2 * k + 1))⁻¹) - tv ^ 2 * ((p : ℚ) ^
        2 * ∑ k ∈ Sreg, ((k : ℚ) ^ 2 * (2 * k + 1))⁻¹)) p 3 := by
    simp only [mul_sum, ← sum_sub_distrib]; refine qcSm hp _ _ _ fun k hk => ?_
    have hkI := mem_Icc.mp (mem_of_mem_erase hk); rw [hqp k hkI.1]
    have hki := pIl (p := p) hkI.1 (by omega); have hvi := h2k1_p k hk
    have hpr : QCong (∏ s ∈ Icc 1 (k - 1), (1 + (p : ℚ) ^ 2 * (-tv ^ 2 * ((s : ℚ) ^ 2)⁻¹)))
        1 p 2 := qcT hp (qcM hp (by omega) (prod_one_add_p2 hp _ _ (hcp (k - 1) (by omega))))
      (qcP.mpr ⟨_, pSm hp _ _ (hcp (k - 1) (by omega)), by ring⟩)
    have hcf := pMl hp (pMl hp (pMl hp h2pt (pMl hp (pNg htv_p) hki)) (p1p hp (pMl hp htv_p
      hki))) hvi
    exact qcT hp (qcE hp (by simp only [div_eq_mul_inv, mul_assoc]; ring))
      (qcT hp (qcL hp hcf (qcMp hpr)) (qcP.mpr ⟨-2 * tv ^ 3 * ((k : ℚ)⁻¹) ^ 2 * (2 * (k : ℚ) + 1)⁻¹,
        pMl hp (pMl hp (pMl hp pm2 (pPw hp htv_p 3)) (pPw hp hki 2)) hvi,
        by simp only [mul_inv, inv_pow]; ring⟩))
  have hreg : QCong _ (-4 * p * tv - 2 * (p : ℚ) ^ 2 * tv + 4 * (p : ℚ) ^ 2 * tv ^ 2) p 3 :=
    qcT hp hreg_s (qcT hp (qcB hp (qcL hp (pMl hp (pNg h2pt) htv_p) (qcMp hs1)) (qcL hp htv2 (qcMp2
      hs2))) (qcP.mpr ⟨-4 * tv ^ 2, pMl hp (pNg p4) htv2, by ring⟩))
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [sumT, mul_sum, hr, sum_insert (by simp), ← add_sum_erase _ _ hm_in, ← hp2m]
  simp only [qchoose, prod_range_zero, Nat.cast_zero, mul_zero, zero_add, mul_one, div_one]
  exact qY hp (qcA hp (qcR hp _) (qcA hp hmid hreg))

private lemma sumV6_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (sumV6 p) ((legendreSym 3 (p : ℤ) : ℚ) -
      (25 / 24 : ℚ) * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 := by
  have h2m := odd_half hp hp3; have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have : p % 3 ≠ 0 := fun h => by
      rcases (hp.dvd_iff_eq (by omega)).mp (Nat.dvd_of_mod_eq_zero h) with rfl; omega
    omega
  set r0 : ℕ := if p % 6 = 1 then p / 6 else (5 * p - 1) / 6
  set tv : ℚ := if p % 6 = 1 then -1 / 6 else -5 / 6; have hrt : (r0 : ℚ) + p * tv = -1 / 6 := by
    rcases hp6 with h | h <;> simp only [r0, tv, h, ↓reduceIte, show ¬ (5 = 1) by omega]
    · linarith [show (6 : ℚ) * (p / 6 : ℕ) + 1 = p by exact_mod_cast (by omega : 6 * (p / 6) + 1 =
      p)]
    · linarith [show (6 : ℚ) * ((5 * p - 1) / 6 : ℕ) + 1 = 5 * p by
        exact_mod_cast (by omega : 6 * ((5 * p - 1) / 6) + 1 = 5 * p)]
  have hr0_lt : r0 < p := by rcases hp6 with h | h <;> simp [r0, h] <;> omega
  have htv_p : PInt p tv := by
    rcases hp6 with h | h <;> simp only [tv, h, ↓reduceIte]
    · exact pFn1 hp hp3 6 96 rfl
    · rw [if_neg (by omega)]; exact pFno hp hp3 5 6 96 rfl
  have htele0 : (2 / 3 : ℚ) * sumV6 p = (2 * (p * tv) + 1) * sumT p (p * tv) +
      2 * ∑ j ∈ Icc 1 r0, qchoose (j - 1 + p * (tv + 1)) (p - 1) *
        qchoose (p - j - 1 + p * (-tv)) (p - 1) := by
    suffices ∀ r : ℕ, (2 * (r + p * tv) + 1) * sumT p (r + p * tv) =
        (2 * (p * tv) + 1) * sumT p (p * tv) + 2 * ∑ j ∈ Icc 1 r,
          qchoose (j - 1 + p * (tv + 1)) (p - 1) * qchoose (p - j - 1 + p * (-tv)) (p - 1) by
      have h := this r0; rw [hrt, ← sumV6_eq_sumT] at h; linarith
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      have hs := sumT_shift p hp.pos (↑(r + 1) + p * tv); rw [sum_Icc_succ, mul_add]
      rw [show (↑(r + 1) : ℚ) + p * tv - 1 = r + p * tv by push_cast; ring,
        show (↑(r + 1) : ℚ) + p * tv + p - 1 = ↑(r + 1) - 1 + p * (tv + 1) by ring,
        show (p : ℚ) - 1 - (↑(r + 1) + p * tv) = p - ↑(r + 1) - 1 + p * (-tv) by ring] at hs
      push_cast at hs ⊢; linarith
  have hfac {u : ℚ} (hu : PInt p u) (a : ℕ) (ha1 : 1 ≤ a) (hap : a < p) :
      QCong (qchoose (a - 1 + p * u) (p - 1) / p) (u * (a : ℚ)⁻¹) p 1 := by
    rcases a with _ | a; · omega
    clear ha1; induction a with
    | zero =>
      have hq (r : ℕ) : qchoose (p * u) (r + 1) = (-1) ^ r * (p * u / (r + 1 : ℕ)) *
          ∏ j ∈ Icc 1 r, (1 + p * (-u * (j : ℚ)⁻¹)) := by
        induction r with
        | zero => simp [qchoose]
        | succ r ih =>
          have : (r : ℚ) + 1 ≠ 0 := by positivity
          have : (r : ℚ) + 1 + 1 ≠ 0 := by positivity
          rw [qchoose_succ, ih, prod_Icc_succ, pow_succ (-1 : ℚ)]; push_cast; field_simp; ring
      have h0 := hq (p - 2); rw [show p - 2 + 1 = p - 1 by omega,
        Odd.neg_one_pow ⟨(p - 1) / 2 - 1, by omega⟩] at h0
      have : (p : ℚ) ≠ 0 := by positivity
      simp only [zero_add, Nat.cast_one, sub_self, inv_one, mul_one, h0]
      rw [show -1 * (p * u / (p - 1 : ℕ)) * _ / p = -(u * ((p - 1 : ℕ) : ℚ)⁻¹) *
        ∏ j ∈ Icc 1 (p - 2), (1 + p * (-u * (j : ℚ)⁻¹)) by field_simp]
      have hc : ∀ j ∈ Icc 1 (p - 2), PInt p (-u * (j : ℚ)⁻¹) := fun j hj =>
        pMl hp (pNg hu) (pIl (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega))
      exact qR hp (qcL hp hu (qcMl hp (pNg (pIl (k := p - 1) (by omega) (by omega))) (p1 hp)
        (by simpa using qcNg (inv_sub_p hp le_rfl hp.one_lt))
        (qcD1 hp (pSm hp _ _ hc) (prod_one_add_p_mod_p2 hp _ _ hc))))
    | succ a ih =>
      have hs := qchoose_shift (a + p * u) (p - 1)
      have ha2i := pIl (p := p) (k := a + 2) (by omega) hap
      have hwp := pMl hp (pSb hp hu (p1 hp)) ha2i
      set w := 1 + (p : ℚ) * ((u - 1) * ((a + 2 : ℕ) : ℚ)⁻¹)
      have hwi : QCong w⁻¹ 1 p 1 := qcD1 hp (pNg hwp) (qc1Iv hp hwp (qcR hp w))
      have hw0 : w ≠ 0 := nz1p hwp; have : ((a + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [show (a : ℚ) + p * u + 1 - (p - 1 : ℕ) = (a + 2 : ℕ) * w by
        dsimp [w]; rw [Nat.cast_sub hp.pos]; push_cast; field_simp; ring] at hs
      rw [show qchoose (↑(a + 1 + 1) - 1 + p * u) (p - 1) / p = ((a + 1 + p * u) * ((a + 2 : ℕ) :
          ℚ)⁻¹ * w⁻¹) * (qchoose (↑(a + 1) - 1 + p * u) (p - 1) / p) by
        rw [show (↑(a + 1 + 1) : ℚ) - 1 + p * u = a + p * u + 1 by push_cast; ring,
          show (↑(a + 1) : ℚ) - 1 + p * u = a + p * u by push_cast; ring,
          show (a : ℚ) + 1 + p * u = a + p * u + 1 by ring]; field_simp; linear_combination hs]
      have h1 : QCong ((a + 1 + p * u) * ((a + 2 : ℕ) : ℚ)⁻¹)
          ((a + 1) * ((a + 2 : ℕ) : ℚ)⁻¹) p 1 :=
        qcP.mpr ⟨u * ((a + 2 : ℕ) : ℚ)⁻¹, pMl hp hu ha2i, by ring⟩
      have ha1p := pAd hp (pN hp a) (p1 hp)
      have hrat : QCong ((a + 1 + p * u) * ((a + 2 : ℕ) : ℚ)⁻¹ * w⁻¹)
          ((a + 1) * ((a + 2 : ℕ) : ℚ)⁻¹) p 1 := by
        simpa using qcMl hp (pQc hp (pMl hp ha1p ha2i) h1) (p1 hp) h1 hwi
      refine qcT hp (qcMl hp (pQc hp (pMl hp ha1p ha2i) hrat) (pMl hp hu (pIl (by omega)
        (by omega))) hrat (ih (by omega))) (qcE hp ?_)
      have : (a : ℚ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
  have htm : QCong (∑ j ∈ Icc 1 r0, qchoose (j - 1 + p * (tv + 1)) (p - 1) * qchoose (p - j - 1 + p
      * (-tv)) (p - 1)) ((p : ℚ) ^ 2 * tv * (tv + 1) * harm2 r0) p 3 := by
    rw [harm2, mul_sum]; refine qcSm hp _ _ _ fun j hj => ?_
    rw [mem_Icc] at hj; have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hf1 := hfac (pAd hp htv_p (p1 hp)) j hj.1 (by omega)
    have hf2 := qcT hp (hfac (pNg htv_p) (p - j) (by omega) (by omega))
      (by simpa using qcL hp (pNg htv_p) (inv_sub_p hp hj.1 (by omega)))
    rw [Nat.cast_sub (by omega : j ≤ p)] at hf2; have hji := pIl (p := p) hj.1 (by omega)
    exact qcT hp (qcE hp (show _ = (p : ℚ) ^ 2 * ((_ / p) * (_ / p)) by field_simp))
      (qcT hp (qcMp2 (qcMl hp (pQc hp (pMl hp (pAd hp htv_p (p1 hp)) hji) hf1) (pMl hp htv_p hji)
        hf1 hf2)) (qcE hp (by rw [← inv_pow]; ring)))
  have hhr0 : QCong (harm2 r0) (5 / 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
    have h6 := harm2_sixth_mod_p hp hp3; rw [ls3E hp hp3] at h6; rcases hp6 with h | h
    · simp only [r0, h, ↓reduceIte, show p % 3 = 1 by omega] at h6 ⊢
      exact qcT hp h6 (qcE hp (by push_cast; ring))
    · simp only [r0, h, show ¬ (5 = 1) by omega, ↓reduceIte,
        show (5 * p - 1) / 6 = p - 1 - p / 6 by omega]
      simp only [show p % 3 = 2 by omega, show ¬ (2 = 1) by omega, ↓reduceIte] at h6; set k := p / 6
      have hs := qcB hp (harm2_pred_mod_p hp hp3) (qcSm hp (Icc 1 k) _ (fun j => ((j : ℚ) ^ 2)⁻¹)
        fun j hj => by
          rw [mem_Icc] at hj; simpa [inv_pow] using qcSq hp (pIl (k := p - j) (by omega) (by omega))
            (pNg (pIl hj.1 (by omega))) (inv_sub_p hp hj.1 (by omega)))
      rw [harm2, show Icc 1 (p - 1) = Icc 1 (p - 1 - k) ∪ Icc (p - k) (p - 1) by
        ext; simp only [mem_Icc, mem_union]; omega, sum_union (disjoint_left.mpr fun _ a b => by
        simp only [mem_Icc] at a b; omega), sum_Icc_rev _ p k (by omega)] at hs
      exact qcT hp (by simpa [harm2] using hs) (qcT hp (qcNg h6) (qcE hp (by push_cast; ring)))
  have htt : tv * (tv + 1) = -5 / 36 := by rcases hp6 with h | h <;> simp [tv, h] <;> norm_num
  have h12t : 1 + 2 * tv = 2 / 3 * (legendreSym 3 p : ℚ) := by
    rw [ls3E hp hp3]; rcases hp6 with h | h <;>
      simp [tv, h, show p % 3 = (p % 6) % 3 by omega] <;> norm_num
  have ht2 := qcT hp (qcL hp (pNo hp 2) htm) (qcT hp (qcE hp (by
    rw [show 2 * ((p : ℚ) ^ 2 * tv * (tv + 1) * harm2 r0) = 2 * (tv * (tv + 1)) * ((p : ℚ) ^ 2 *
      harm2 r0) by ring, htt]; ring)) (qcL hp (pNg (pFo hp hp3 5 18 32 rfl)) (qcMp2 hhr0)))
  have h23 := qcA hp (sumT_ptv_mod_p3 hp hp3 htv_p) ht2; rw [← htele0, h12t] at h23
  exact qR hp (qcL hp (pFo hp hp3 3 2 288 rfl) h23)

private def wzF0 (n j : ℕ) : ℚ :=
  if j < 2 * n then
    (-1 : ℚ) ^ (j + 1) * (2 * (n : ℚ)) / ((48 : ℚ) ^ n * (3 : ℚ) ^ j) *
      (((2 * n + 2 * j).choose (n + j) : ℕ) : ℚ) * (((n + j).choose j : ℕ) : ℚ) *
      (((4 * n - 2 - 2 * j).choose (2 * n - 1 - j) : ℕ) : ℚ)
  else 0

private def wzL0 (n j : ℕ) : ℚ :=
  2 * harm (2 * n + 2 * j) - harm (n + j) - harm j +
    2 * harm (2 * n - 1 - j) - 2 * harm (4 * n - 2 - 2 * j)

private def wzA (n : ℕ) : ℚ := -2 * ∑ j ∈ range (2 * n), wzF0 n j * wzL0 n j

private lemma wzF0_eq (n j a b c d : ℕ) (h : j < 2 * n ∧ 2 * n + 2 * j = a ∧ n + j = b ∧
    4 * n - 2 - 2 * j = c ∧ 2 * n - 1 - j = d) :
    wzF0 n j = (-1) ^ (j + 1) * (2 * n) / (48 ^ n * 3 ^ j) *
      a.choose b * b.choose j * c.choose d := by
  rcases h with ⟨hj, rfl, rfl, rfl, rfl⟩; simp [wzF0, hj]

private lemma wzL0_eq (n j a b d e : ℕ)
    (h : 2 * n + 2 * j = a ∧ n + j = b ∧ 2 * n - 1 - j = d ∧ 4 * n - 2 - 2 * j = e) :
    wzL0 n j = 2 * harm a - harm b - harm j + 2 * harm d - 2 * harm e := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private lemma wz_rat_j0 (m : ℚ) (hm : 1 ≤ m) :
    let fn := (2 * m + 1) * (4 * m + 1) * (4 * m - 1) / (6 * m * (2 * m + 1) * (2 * m))
    let g1 := -(4 * m - 3) / (2 * m * (2 * m)) * (-(2 * m + 1) * (2 * m - 1) / (3 * (4 * m - 3)))
    let dln := 2 / (2 * m + 1) + 2 * (1 / (2 * m + 1) + 1 / (2 * m)) -
      2 * (1 / (4 * m + 2) + 1 / (4 * m + 1) + 1 / (4 * m) + 1 / (4 * m - 1))
    let dl0 := 2 / (2 * m + 1) - 1 + 2 / (4 * m - 2) + 2 / (4 * m - 3) - 2 / (2 * m - 1)
    (fn - 1 = g1) ∧
    (-2 * fn * dln = -2 * g1 * (dl0 + 1 - 2 / (4 * m - 3) + 1 / (2 * m)) - (4 * m - 1) / (m * (2 * m
      + 1))) := by
  intro fn g1 dln dl0; dsimp only [dln, dl0]
  have : m ≠ 0 := by linarith
  have : 2 * m + 1 ≠ 0 := by linarith
  have : 2 * m - 1 ≠ 0 := by linarith
  have : 4 * m + 1 ≠ 0 := by linarith
  have : 4 * m - 1 ≠ 0 := by linarith
  have : 4 * m - 3 ≠ 0 := by linarith
  rw [show fn = (4 * m + 1) * (4 * m - 1) / (12 * m ^ 2) by dsimp [fn]; field_simp; ring,
    show g1 = (2 * m + 1) * (2 * m - 1) / (12 * m ^ 2) by dsimp [g1]; field_simp; ring,
    show 4 * m + 2 = 2 * (2 * m + 1) by ring, show 4 * m - 2 = 2 * (2 * m - 1) by ring]
  constructor <;> (field_simp; ring)

private lemma wz_rat_mid (m j : ℚ) (_hm : 1 ≤ m) (hj1 : 1 ≤ j) (hj2 : j + 2 ≤ 2 * m) :
    let fn := (2 * m + 2 * j + 1) * (4 * m + 1 - 2 * j) * (4 * m - 1 - 2 * j) /
      (6 * m * (2 * m + 1 - j) * (2 * m - j))
    let g0 := -(j * (4 * m - 1 - 2 * j)) / (2 * m * (2 * m + 1 - j))
    let g1 := (2 * m + 2 * j + 1) * (2 * m - 1 - j) / (6 * m * (2 * m - j))
    let dln := 2 / (2 * m + 2 * j + 1) + 2 * (1 / (2 * m + 1 - j) + 1 / (2 * m - j)) -
      2 * (1 / (4 * m + 2 - 2 * j) + 1 / (4 * m + 1 - 2 * j) +
        1 / (4 * m - 2 * j) + 1 / (4 * m - 1 - 2 * j))
    let dlj := 2 / (2 * m + 2 * j + 1) - 1 / (j + 1) - 2 / (2 * m - 1 - j) +
      2 / (4 * m - 2 - 2 * j) + 2 / (4 * m - 3 - 2 * j)
    (fn - 1 = g1 - g0) ∧
    (fn * dln = g1 * (dlj + 1 / (j + 1) - 2 / (4 * m - 3 - 2 * j) + 1 / (2 * m - j)) -
      g0 * (1 / j - 2 / (4 * m - 1 - 2 * j) + 1 / (2 * m + 1 - j))) := by
  intro fn g0 g1 dln dlj
  have d0 : m ≠ 0 := by linarith
  have d1 : j ≠ 0 := by linarith
  have d3 : 2 * m + 2 * j + 1 ≠ 0 := by linarith
  have d4 : 2 * m + 1 - j ≠ 0 := by linarith
  have d5 : 2 * m - j ≠ 0 := by linarith
  have d6 : 2 * m - 1 - j ≠ 0 := by linarith
  have d7 : 4 * m + 1 - 2 * j ≠ 0 := by linarith
  have d8 : 4 * m - 1 - 2 * j ≠ 0 := by linarith
  refine ⟨by dsimp only [fn, g0, g1]; field_simp; ring, ?_⟩
  set u := 2 * m + 2 * j + 1; set a := 2 * m + 1 - j; set b := 2 * m - j; set c := 2 * m - 1 - j
  set p1 := 4 * m + 1 - 2 * j; set p2 := 4 * m - 1 - 2 * j; set D := 6 * m * a ^ 2 * b ^ 2
  have mv {n k x r : ℚ} (hk : k ≠ 0) (hx : x ≠ 0) (h : n * D = r * (k * x)) :
      n / k * (1 / x) * D = r := by
    rw [div_mul_div_comm, mul_one, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hk hx)]; exact h
  have dF : 6 * m * a * b ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) d0) d4) d5
  have dg : 2 * m * a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) d0) d4
  have hd1 : dln = 2 * (1 / u) - 2 * (1 / p1) - 2 * (1 / p2) + (1 / a + 1 / b) := by
    dsimp only [dln, u, p1, p2, a, b]; rw [show 4 * m + 2 - 2 * j = 2 * (2 * m + 1 - j) by ring,
      show 4 * m - 2 * j = 2 * (2 * m - j) by ring]; field_simp; ring
  have hd2 : dlj + 1 / (j + 1) - 2 / (4 * m - 3 - 2 * j) + 1 / b = 2 / u - 1 / c + 1 / b := by
    rw [show dlj + 1 / (j + 1) - 2 / (4 * m - 3 - 2 * j) + 1 / b = 2 / u - 2 / c + 2 / (2 * c) + 1 /
      b by dsimp [dlj, u, b, c]; congr 4; ring]; field_simp; ring
  have t1 := mv dF d3 (n := u * p1 * p2) (r := p1 * p2 * a * b) (by dsimp [D]; ring)
  have t2 := mv dF d7 (n := u * p1 * p2) (r := u * p2 * a * b) (by dsimp [D]; ring)
  have t3 := mv dF d8 (n := u * p1 * p2) (r := u * p1 * a * b) (by dsimp [D]; ring)
  have t4 : fn * (1 / a + 1 / b) * D = u * p1 * p2 * (a + b) := by
    rw [one_div_add_one_div d4 d5]; change u * p1 * p2 / (6 * m * a * b) * _ * _ = _
    dsimp only [D]; field_simp
  have e2 : g1 * (2 / u - 1 / c + 1 / b) * D = a ^ 2 * ((2 * c - u) * b + u * c) := by
    change u * c / (6 * m * b) * _ * _ = _; dsimp only [D]; field_simp
  have r2 := mv dg d8 (n := -(j * p2)) (r := -3 * j * a * b ^ 2) (by dsimp [D]; ring)
  have r13 : g0 * (1 / j + 1 / a) * D = -3 * b ^ 2 * p2 * (a + j) := by
    rw [one_div_add_one_div d1 d4]; change -(j * p2) / (2 * m * a) * _ * _ = _
    dsimp only [D]; field_simp; ring
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero dF d4) d5); rw [hd1, hd2]
  dsimp only [fn, g0, u, a, b, c, p1, p2] at t1 t2 t3 t4 e2 r2 r13 ⊢
  linear_combination 2 * t1 - 2 * t2 - 2 * t3 + t4 - e2 + r13 - 2 * r2

private lemma wz_rat_end (m : ℚ) (hm : 1 ≤ m) :
    let fm := 6 * m ^ 2 * (2 * m + 1) / (6 * m - 1)
    let fn := (6 * m - 1) * 3 * 1 / (6 * m * 2 * 1)
    let g0 := -((2 * m - 1) * 1) / (2 * m * 2)
    let dln := 2 / (6 * m - 1) + 2 * (1 / 2 + 1 / 1) - 2 * (1 / 4 + 1 / 3 + 1 / 2 + 1 / 1)
    let f2m := -(6 * m + 1) * (2 * m + 1) / 6
    (fn - 1 = -g0) ∧
    (-2 * fm * (fn * dln) = -(2 / 9) - 2 * f2m * (1 - 1 / (3 * (2 * m + 1))) + 2 * (g0 * fm) * (1 /
      (2 * m - 1) - 2 / 1 + 1 / 2)) := by
  intro fm fn g0 dln f2m; dsimp only [fm, fn, g0, dln, f2m]
  have : m ≠ 0 := by linarith
  have : 2 * m - 1 ≠ 0 := by linarith
  have : 2 * m + 1 ≠ 0 := by linarith
  have : 6 * m - 1 ≠ 0 := by linarith
  constructor <;> (field_simp; ring)

private lemma ivEq (a b : ℚ) (h : a = b) : a⁻¹ = b⁻¹ := h ▸ rfl

private lemma wzF0_step_n {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (hj : j < 2 * m) : wzF0 (m + 1) j =
    (2 * m + 2 * j + 1) * (4 * m + 1 - 2 * j) * (4 * m - 1 - 2 * j) /
      (6 * m * (2 * m + 1 - j) * (2 * m - j)) * wzF0 m j := by
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hjQ : (j : ℚ) < 2 * m := by exact_mod_cast hj
  have h2' := choose_step_two_div (2 * m - 1 - j)
  rw [show 2 * (2 * m - 1 - j) + 2 = 2 * (2 * m - j) by omega,
    show 2 * m - 1 - j + 1 = 2 * m - j by omega,
    show 2 * (2 * m - 1 - j) = 4 * m - 2 - 2 * j by omega] at h2'
  rw [wzF0_eq (m + 1) j (2 * (m + j) + 2) (m + j + 1) (2 * (2 * m - j) + 2) (2 * m - j + 1)
    (by omega),
    wzF0, if_pos hj, choose_step_two_div (m + j), choose_succ_left_q (m + j) j (by omega),
    choose_step_two_div (2 * m - j), h2', show 2 * (m + j) = 2 * m + 2 * j by omega,
    pow_succ (48 : ℚ)]
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * m), Nat.cast_sub (by omega : j ≤ 2 * m - 1),
    Nat.cast_sub (by omega : 1 ≤ 2 * m)]
  have : 2 * (m : ℚ) + 1 - j ≠ 0 := by linarith
  have : 2 * (m : ℚ) - j ≠ 0 := by linarith
  have : (m : ℚ) + j + 1 ≠ 0 := by positivity
  have : (m : ℚ) + 1 ≠ 0 := by positivity
  rw [show (m : ℚ) + j + 1 - j = m + 1 by ring, show 2 * (m : ℚ) - 1 - j + 1 = 2 * m - j by ring,
    show 2 * (m : ℚ) - j + 1 = 2 * m + 1 - j by ring]; field_simp; ring

private lemma wzF0_step_j {m : ℕ} (j : ℕ) (hj : j + 1 < 2 * m) : wzF0 m (j + 1) =
    -(2 * m + 2 * j + 1) * (2 * m - 1 - j) / (3 * (j + 1) * (4 * m - 3 - 2 * j)) * wzF0 m j := by
  have hj2 : (j : ℚ) + 2 ≤ 2 * m := by exact_mod_cast hj
  have hbk := choose_step_two_div (2 * m - 2 - j)
  rw [show 2 * (2 * m - 2 - j) + 2 = 4 * m - 2 - 2 * j by omega,
    show 2 * m - 2 - j + 1 = 2 * m - 1 - j by omega,
    show 2 * (2 * m - 2 - j) = 4 * m - 2 - 2 * (j + 1) by omega] at hbk
  rw [wzF0_eq m (j + 1) (2 * (m + j) + 2) (m + j + 1) (4 * m - 2 - 2 * (j + 1)) (2 * m - 2 - j)
    (by omega),
    wzF0, if_pos (by omega), choose_step_two_div (m + j), choose_succ_both_q (m + j) j,
    show 2 * (m + j) = 2 * m + 2 * j by omega, hbk, pow_succ (-1 : ℚ), pow_succ (3 : ℚ)]
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * m - 2), Nat.cast_sub (by omega : 2 ≤ 2 * m)]
  have e1 : 4 * (m : ℚ) - 3 - 2 * j ≠ 0 := by linarith
  have e2 : 2 * (m : ℚ) - 1 - j ≠ 0 := by linarith
  have : (m : ℚ) + j + 1 ≠ 0 := by positivity
  rw [show 2 * (m : ℚ) - 2 - j + 1 = 2 * m - 1 - j by ring,
    show 2 * (2 * (m : ℚ) - 2 - j) + 1 = 4 * m - 3 - 2 * j by ring]
  apply mul_right_cancel₀ (mul_ne_zero e1 e2); field_simp

private lemma wzL0_step_n {m : ℕ} (j : ℕ) (hj : j < 2 * m) : wzL0 (m + 1) j = wzL0 m j +
    (2 / (2 * m + 2 * j + 1) + 2 * (1 / (2 * m + 1 - j) + 1 / (2 * m - j)) - 2 * (1 / (4 * m + 2 -
      2 * j) + 1 / (4 * m + 1 - 2 * j) + 1 / (4 * m - 2 * j) + 1 / (4 * m - 1 - 2 * j))) := by
  rw [wzL0_eq (m + 1) j (2 * m + 2 * j + 1 + 1) (m + j + 1) (2 * m - 1 - j + 1 + 1)
    (4 * m - 2 - 2 * j + 1 + 1 + 1 + 1)
      (by omega), wzL0]; simp only [harm_succ, div_eq_mul_inv, one_mul]
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m),
    Nat.cast_sub (by omega : 2 * j ≤ 4 * m - 2), Nat.cast_sub (by omega : 2 ≤ 4 * m)]
  set a : ℚ := 4 * m - 2 - 2 * j
  rw [ivEq (2 * m + 2 * j + 1 + 1) (2 * (m + j + 1)) (by ring), mul_inv,
    ivEq (2 * m - 1 - j + 1 + 1) (2 * m + 1 - j) (by ring),
    ivEq (2 * m - 1 - j + 1) (2 * m - j) (by ring),
    ivEq (a + 3 + 1) (4 * m + 2 - 2 * j) (by ring), ivEq (a + 2 + 1) (4 * m + 1 - 2 * j) (by ring),
    ivEq (a + 1 + 1) (4 * m - 2 * j) (by ring), ivEq (a + 1) (4 * m - 1 - 2 * j) (by ring)]; ring

private lemma wzL0_step_j {m : ℕ} (j : ℕ) (hj : j + 1 < 2 * m) : wzL0 m (j + 1) = wzL0 m j +
    (2 / (2 * m + 2 * j + 1) - 1 / (j + 1) - 2 / (2 * m - 1 - j) + 2 / (4 * m - 2 - 2 * j) + 2 /
      (4 * m - 3 - 2 * j)) := by
  unfold wzL0; rw [show 2 * m + 2 * (j + 1) = 2 * m + 2 * j + 1 + 1 by omega,
    show m + (j + 1) = m + j + 1 by omega, harm_succ, harm_succ, harm_succ (m + j), harm_succ j,
    harm_sub1 (by omega : 1 ≤ 2 * m - 1 - j),
    show 4 * m - 2 - 2 * j = 4 * m - 2 - 2 * (j + 1) + 1 + 1 by omega, harm_succ, harm_succ,
    show 2 * m - 1 - j - 1 = 2 * m - 1 - (j + 1) by omega]
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m),
    Nat.cast_sub (by omega : 2 * (j + 1) ≤ 4 * m - 2), Nat.cast_sub (by omega : 2 ≤ 4 * m)]
  rw [ivEq (2 * m + 2 * j + 1 + 1) (2 * (m + j + 1)) (by ring), mul_inv,
    ivEq (4 * m - 2 - 2 * (j + 1) + 1 + 1) (4 * m - 2 - 2 * j) (by ring),
    ivEq (4 * m - 2 - 2 * (j + 1) + 1) (4 * m - 3 - 2 * j) (by ring)]
  simp only [div_eq_mul_inv]; ring

private lemma sumS_step (m : ℕ) (hm : 1 ≤ m) :
    wzA (m + 1) - wzA m = (t m : ℚ) / 48 ^ m - (2 / 9 : ℚ) * termV6 m := by
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have h2c := choose_step_two_div
  let G0 (j : ℕ) : ℚ := -(j * (4 * m - 1 - 2 * j)) / (2 * m * (2 * m + 1 - j)) * wzF0 m j
  let K0 (j : ℕ) : ℚ :=
    if j = 0 then -((t m : ℚ) / 48 ^ m)
    else if j < 2 * m then
      -2 * G0 j * (wzL0 m j + 1 / j - 2 / (4 * m - 1 - 2 * j) + 1 / (2 * m + 1 - j))
    else -(2 / 9) * termV6 m + 2 * (wzF0 (m + 1) (2 * m) * wzL0 (m + 1) (2 * m) + wzF0 (m + 1) (2 *
      m + 1) * wzL0 (m + 1) (2 * m + 1))
  have htj : ∀ j ∈ range (2 * m),
      -2 * (wzF0 (m + 1) j * wzL0 (m + 1) j - wzF0 m j * wzL0 m j) = K0 (j + 1) - K0 j := by
    intro j hj; rw [mem_range] at hj; by_cases hj0 : j = 0
    · subst hj0
      have hF0 : (t m : ℚ) / 48 ^ m = -((4 * m - 1) / (m * (2 * m + 1))) * wzF0 m 0 := by
        rw [t, wzF0_eq m 0 (2 * m) m (4 * m - 2) (2 * m - 1) (by omega)]
        have h41 : ((4 * m).choose (2 * m + 1) : ℚ) * (2 * m + 1) =
            (4 * m).choose (2 * m) * (2 * m) := by
          exact_mod_cast (show 4 * m - 2 * m = 2 * m by omega) ▸
            Nat.choose_succ_right_eq (4 * m) (2 * m)
        have h40 := h2c (2 * m - 1)
        rw [show 2 * (2 * m - 1) + 2 = 4 * m by omega, show 2 * m - 1 + 1 = 2 * m by omega,
          show 2 * (2 * m - 1) = 4 * m - 2 by omega, Nat.cast_sub (by omega)] at h40
        apply mul_left_cancel₀ (by positivity : (2 : ℚ) * m + 1 ≠ 0)
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_mul, Nat.cast_one]
        rw [mul_div_assoc', mul_left_comm, ← mul_assoc _ (2 * (m : ℚ) + 1), h41, h40]
        push_cast; field_simp; ring
      rcases wz_rat_j0 m hm1 with ⟨hr1, hr2⟩
      simp only [K0, ↓reduceIte, show ¬ (1 = 0) by omega, show 1 < 2 * m by omega, G0]
      rw [wzF0_step_n hm 0 hj, wzF0_step_j 0 (by omega), wzL0_step_n 0 hj, wzL0_step_j 0 (by omega),
        hF0]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, zero_add, sub_zero, one_mul,
        mul_one, div_one, add_sub_cancel_right, show (4 : ℚ) * m - 1 - 2 = 4 * m - 3 by ring]
      linear_combination -2 * wzF0 m 0 * wzL0 m 0 * hr1 + wzF0 m 0 * hr2
    · by_cases hj1 : j + 1 < 2 * m
      · have hj2 : (j : ℚ) + 2 ≤ 2 * m := by exact_mod_cast hj1
        have s4 : 4 * (m : ℚ) - 1 - 2 * (j + 1) = 4 * m - 3 - 2 * j := by ring
        have s2 : 2 * (m : ℚ) + 1 - (j + 1) = 2 * m - j := by ring
        have hG1 : G0 (j + 1) =
            (2 * m + 2 * j + 1) * (2 * m - 1 - j) / (6 * m * (2 * m - j)) * wzF0 m j := by
          simp only [G0, wzF0_step_j j hj1, Nat.cast_succ, s4, s2]
          have e1 : 4 * (m : ℚ) - 3 - 2 * j ≠ 0 := by linarith
          have e2 : 2 * (m : ℚ) - j ≠ 0 := by linarith
          have e3 : 2 * (m : ℚ) - 1 - j ≠ 0 := by linarith
          have : (j : ℚ) + 1 ≠ 0 := by positivity
          apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero e1 e2) e3); field_simp; ring
        rcases wz_rat_mid m j hm1 (by exact_mod_cast (by omega : 1 ≤ j)) hj2 with ⟨hr1, hr2⟩
        simp only [K0, if_neg hj0, if_pos hj, if_neg j.succ_ne_zero, if_pos hj1]
        rw [hG1, wzF0_step_n hm j hj, wzL0_step_n j hj, wzL0_step_j j hj1]; simp only [G0,
          Nat.cast_succ, s4, s2]
        linear_combination -2 * wzF0 m j * wzL0 m j * hr1 - 2 * wzF0 m j * hr2
      · obtain rfl : j = 2 * m - 1 := by omega
        have hjn : 2 * m - 1 + 1 = 2 * m := by omega
        have hcs : (3 * m).choose (2 * m) = (3 * m).choose m := by
          rw [show 2 * m = 3 * m - m by omega]; exact Nat.choose_symm (by omega)
        have h432 : (48 : ℚ) ^ m * 3 ^ (2 * m) = 432 ^ m := by rw [pow_mul, ← mul_pow]; norm_num
        have hFm : wzF0 m (2 * m - 1) = 6 * m ^ 2 * (2 * m + 1) / (6 * m - 1) * termV6 m := by
          have hc6 := h2c (3 * m - 1); have hc3 := choose_succ_both_q (3 * m - 1) (2 * m - 1)
          rw [show 2 * (3 * m - 1) + 2 = 6 * m by omega, show 3 * m - 1 + 1 = 3 * m by omega,
            show 2 * (3 * m - 1) = 6 * m - 2 by omega] at hc6
          rw [show 3 * m - 1 + 1 = 3 * m by omega, hjn] at hc3
          rw [wzF0_eq m (2 * m - 1) (6 * m - 2) (3 * m - 1) 0 0 (by omega), termV6, hjn,
            Even.neg_one_pow ⟨m, by omega⟩, show (48 : ℚ) ^ m * 3 ^ (2 * m - 1) = 432 ^ m / 3 by
              rw [← h432, show (3 : ℚ) ^ (2 * m) = 3 ^ (2 * m - 1) * 3 by
                rw [← pow_succ, hjn]]; ring, Nat.choose_self, ← hcs, Nat.cast_mul, hc6, hc3]
          push_cast [Nat.cast_sub (by omega : 1 ≤ 3 * m), Nat.cast_sub (by omega : 1 ≤ 2 * m)]
          have : 2 * (m : ℚ) + 1 ≠ 0 := by positivity
          have e1 : 6 * (m : ℚ) - 1 ≠ 0 := by linarith
          simp only [sub_add_cancel]; rw [show 2 * (3 * (m : ℚ) - 1) + 1 = 6 * m - 1 by ring,
            div_mul_eq_mul_div (6 * (m : ℚ) ^ 2 * (2 * m + 1)), eq_div_iff e1]; field_simp; ring
        have hF2m : wzF0 (m + 1) (2 * m) = -(6 * m + 1) * (2 * m + 1) / 6 * termV6 m := by
          rw [wzF0_eq (m + 1) (2 * m) (2 * (3 * m) + 2) (3 * m + 1) 2 1 (by omega), termV6,
            Odd.neg_one_pow ⟨m, rfl⟩, show (48 : ℚ) ^ (m + 1) * 3 ^ (2 * m) = 48 * 432 ^ m by
              rw [pow_succ', mul_assoc, h432], h2c (3 * m),
            choose_succ_left_q (3 * m) (2 * m) (by omega), hcs, show Nat.choose 2 1 = 2 from rfl]
          have : 3 * (m : ℚ) + 1 ≠ 0 := by positivity
          have : (m : ℚ) + 1 ≠ 0 := by positivity
          push_cast; rw [show 3 * (m : ℚ) + 1 - 2 * m = m + 1 by ring]; field_simp; ring
        have hF21 : wzF0 (m + 1) (2 * m + 1) = -wzF0 (m + 1) (2 * m) := by
          rw [wzF0_eq (m + 1) (2 * m + 1) (2 * (3 * m + 1) + 2) (3 * m + 1 + 1) 0 0 (by omega),
            wzF0_eq (m + 1) (2 * m) (2 * (3 * m + 1)) (3 * m + 1) 2 1 (by omega), h2c (3 * m + 1),
            choose_succ_both_q (3 * m + 1) (2 * m), Nat.choose_self,
            show Nat.choose 2 1 = 2 from rfl, pow_succ (-1 : ℚ) (2 * m + 1), pow_succ (3 : ℚ)]
          have : 3 * (m : ℚ) + 1 + 1 ≠ 0 := by positivity
          push_cast; field_simp; ring
        have hdL2 : wzL0 (m + 1) (2 * m + 1) =
            wzL0 (m + 1) (2 * m) + (1 - 1 / (3 * (2 * m + 1))) := by
          rw [wzL0_eq (m + 1) (2 * m + 1) (6 * m + 2 + 1 + 1) (3 * m + 1 + 1) 0 0 (by omega),
            wzL0_eq (m + 1) (2 * m) (6 * m + 2) (3 * m + 1) 1 2 (by omega)]
          simp only [harm_succ, harm_zero]; push_cast
          rw [ivEq (6 * m + 3 + 1) (2 * (3 * m + 1 + 1)) (by ring), mul_inv,
            ivEq (6 * m + 2 + 1) (3 * (2 * m + 1)) (by ring)]; norm_num; ring
        rcases wz_rat_end m hm1 with ⟨hr1, hr2⟩
        simp only [K0, if_neg hj0, if_pos hj, hjn, if_neg (by omega : 2 * m ≠ 0), lt_irrefl,
          ↓reduceIte, G0]
        rw [wzF0_step_n hm _ hj, wzL0_step_n _ hj, hF21, hdL2, hFm, hF2m, Nat.cast_sub (by omega : 1
          ≤ 2 * m)]
        push_cast; rw [show 2 * (m : ℚ) + 2 * (2 * m - 1) + 1 = 6 * m - 1 by ring,
          show 4 * (m : ℚ) + 1 - 2 * (2 * m - 1) = 3 by ring,
          show 4 * (m : ℚ) - 1 - 2 * (2 * m - 1) = 1 by ring,
          show 2 * (m : ℚ) + 1 - (2 * m - 1) = 2 by ring, sub_sub_cancel,
          show 4 * (m : ℚ) + 2 - 2 * (2 * m - 1) = 4 by ring,
          show 4 * (m : ℚ) - 2 * (2 * m - 1) = 2 by ring]
        linear_combination -2 * (6 * m ^ 2 * (2 * m + 1) / (6 * m - 1)) * termV6 m *
          wzL0 m (2 * m - 1) * hr1 + termV6 m * hr2
  have hsum := sum_range_sub K0 (2 * m); rw [← sum_congr rfl htj] at hsum
  simp only [K0, ↓reduceIte, show 2 * m ≠ 0 by omega, lt_irrefl, mul_sub, sum_sub_distrib,
    ← mul_sum] at hsum
  unfold wzA; rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ]
  linarith

private lemma sumS_eq_wz (n : ℕ) (hn : 1 ≤ n) :
    S n = (2 / 9 : ℚ) * sumV6 n + wzA n := by
  rcases n with _ | k; · omega
  clear hn; induction k with
  | zero =>
    simp [S, t, sumV6, termV6, wzA, sum_range_succ, wzF0, wzL0, harm_succ, harm_zero, show
      Nat.choose 4 2 = 6 from rfl]; norm_num
  | succ k ih =>
    rw [S, sum_range_succ, ← S, sumV6, sum_range_succ, ← sumV6]
    linarith [sumS_step (k + 1) (by omega)]

private lemma sumS_five :
    QCong (S 5) ((5 / 12 : ℚ) * (5 : ℚ) ^ 2 *
      (Polynomial.bernoulli (5 - 2)).eval (1 / 3 : ℚ)) 5 3 := by
  have hc (m r v : ℕ) (hr : r ≤ m := by omega)
      (h : v * r.factorial * (m - r).factorial = m.factorial := by norm_num [Nat.factorial]) :
      m.choose r = v := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos r.factorial_pos (m -
    r).factorial_pos) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr, ← h,
      mul_assoc])
  rw [show S 5 = 100625 / 165888 by
      simp only [S, sum_range_succ, sum_range_zero, t, hc 4 3 4, hc 2 1 2, hc 8 5 56, hc 4 2 6,
        hc 12 7 792, hc 6 3 20, hc 16 9 11440, hc 8 4 70]; norm_num,
    show (Polynomial.bernoulli (5 - 2)).eval (1 / 3 : ℚ) = 1 / 27 by
      simp only [Polynomial.bernoulli_def, sum_range_succ, sum_range_zero, bernoulli_eq_zero_of_odd
        (⟨1, rfl⟩ : Odd 3) (by omega)]; norm_num]
  exact ⟨293, 165888, by norm_num, by norm_num⟩

private lemma harm_small :
    harm 1 = 1 ∧ harm 2 = 3 / 2 ∧ harm 3 = 11 / 6 ∧ harm 4 = 25 / 12 ∧ harm 5 = 137 / 60 := by
  norm_num [harm_succ, harm_zero]

private lemma p_mul_harm_ap_mod_p3 {p b : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((p : ℚ) * harm (b * p)) (harm b) p 3 := by
  rcases b with _ | c; · simpa [harm_zero] using qcR hp 0
  have : (p : ℚ) ≠ 0 := by positivity
  rw [harm_sub1 (Nat.mul_pos c.succ_pos hp.pos), mul_add, harm_succ]
  exact qcA hp (p_mul_harm_mul_pred_mod_p3 hp hp3 (c + 1) (by omega))
    (qcE hp (by push_cast; field_simp))

private lemma harm_split_add (N r : ℕ) :
    harm (N + r) = harm N + ∑ s ∈ Icc 1 r, ((N + s : ℕ) : ℚ)⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih => rw [← add_assoc, harm_succ, ih, sum_Icc_succ, add_assoc, add_assoc]

private lemma sum_ap_add_inv {p a r : ℕ} (hp : p.Prime) (hr : r < p) :
    QCong (∑ s ∈ Icc 1 r, ((a * p + s : ℕ) : ℚ)⁻¹) (harm r - a * p * harm2 r) p 2 := by
  rw [harm, harm2, mul_sum, ← sum_sub_distrib]; refine qcSm hp _ _ _ fun s hs => ?_
  rw [mem_Icc] at hs; simpa using qcong_geom_add_mod_p2 hp hs.1 (by omega) a

private lemma p_mul_harm_ap_add {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r < p) :
    QCong ((p : ℚ) * harm (a * p + r)) (harm a + p * harm r) p 2 := by
  rw [harm_split_add, mul_add]; exact qcA hp (qcM hp (by omega) (p_mul_harm_ap_mod_p3 hp hp3))
    (qcT hp (qcM hp (by omega) (qcMp (sum_ap_add_inv hp hr))) (qcP.mpr ⟨-a * harm2 r, pMl hp (pNg
      (pN hp a)) (h2P hp hr), by ring⟩))

private lemma p_mul_harm_ap_half_mod_p3 {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((p : ℚ) * harm (a * p + (p - 1) / 2)) (harm a + p * harm ((p - 1) / 2)) p 3 := by
  rw [harm_split_add, mul_add]
  refine qcA hp (p_mul_harm_ap_mod_p3 hp hp3) (qcT hp (qcMp (sum_ap_add_inv hp (by omega))) ?_)
  simpa [mul_sub, sq, mul_assoc, mul_left_comm (p : ℚ)] using
    qcB hp (qcR hp _) (qcL hp (pN hp a) (qcMp2 (harm2_half_mod_p hp hp3)))

private lemma p_mul_harm_ap_sub {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha1 : 1 ≤ a)
    (hr : r < p) : QCong ((p : ℚ) * harm (a * p - 1 - r)) (harm (a - 1) + p * harm r) p 2 := by
  induction r with
  | zero => simpa [harm_zero] using qcM hp (by omega) (p_mul_harm_mul_pred_mod_p3 hp hp3 a ha1)
  | succ r ih =>
    have hle : r + 1 < a * p := by have := Nat.mul_le_mul_right p ha1; omega
    have h1 := ih (by omega)
    rw [harm_sub1 (by omega), show a * p - 1 - r - 1 = a * p - 1 - (r + 1) by omega,
      show a * p - 1 - r = a * p - (r + 1) by omega, mul_add] at h1
    have hg : QCong ((a * p - (r + 1) : ℕ) : ℚ)⁻¹ (-((r + 1 : ℕ) : ℚ)⁻¹) p 1 := by
      rw [Nat.cast_sub hle.le, Nat.cast_mul]
      exact qcD1 hp (pMl hp (pNg (pN hp a)) (pIs hp (by omega) hr)) (by
        simpa [sub_eq_add_neg, mul_comm (a : ℚ), mul_assoc] using
          qcong_geom_sub_mod_p2 hp (by omega) hr a)
    exact qcT hp (qcE hp (by ring)) (qcT hp (qcB hp h1 (qcMp hg)) (qcE hp
      (by rw [harm_succ]; ring)))

private lemma wol_prod {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {c : ℚ} (hc : PInt p c) :
    QCong (∏ j ∈ Icc 1 (p - 1), (1 + p * (c * (j : ℚ)⁻¹))) 1 p 3 := by
  refine qcT hp (prod_one_add_p_mod_p3 hp (by omega) _ _ fun j hj => pMl hp hc (pIl (mem_Icc.mp
    hj).1 (by have := (mem_Icc.mp hj).2; omega))) ?_
  rw [← mul_sum, ← harm, show ∑ j ∈ Icc 1 (p - 1), (c * (j : ℚ)⁻¹) ^ 2 = c ^ 2 * harm2 (p - 1) by
    rw [harm2, mul_sum]; exact sum_congr rfl fun _ _ => by rw [← inv_pow]; ring]
  have hh1 := harm_pred_mod_p2 hp hp3; have hc2 := pPw hp hc 2
  have h2 := qcL hp hc2 (qcMp2 (qcB hp (qcSq hp (hmP hp (n := p - 1) (by omega)) (p0 hp) (qcM hp
    (by omega : 1 ≤ 2) hh1)) (harm2_pred_mod_p hp hp3)))
  exact qR hp (qcA hp (qcA hp (qcR hp 1) (qcL hp hc (qcMp hh1))) (qcL hp
    (pF1 hp hp3 2 288 rfl) h2))

private lemma choose_2p_p_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (((2 * p).choose p : ℕ) : ℚ) 2 p 3 := by
  have hc := Nat.add_one_mul_choose_eq (2 * p - 1) (p - 1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hp.pos, show 2 * p - 1 = p + (p - 1)
    by omega] at hc
  have h2 (t : ℕ) : (((p + t).choose t : ℕ) : ℚ) = ∏ j ∈ Icc 1 t, (1 + p * (1 * (j : ℚ)⁻¹)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, choose_succ_both_q, ih, prod_Icc_succ]; push_cast; field_simp; ring
  rw [Nat.eq_of_mul_eq_mul_left hp.pos (by linarith : p * (2 * p).choose p =
    p * (2 * (p + (p - 1)).choose (p - 1))), Nat.cast_mul, h2, Nat.cast_ofNat]
  simpa using qcL hp (pNo hp 2) (wol_prod hp hp3 (p1 hp))

private lemma choose_odd_half_mod_p3 {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : a ≤ 2) :
    QCong ((((2 * a + 1) * p - 1).choose (a * p + (p - 1) / 2) : ℕ) : ℚ)
      (((2 * a).choose a : ℚ) * (-1) ^ ((p - 1) / 2) * (1 + p * fq p 2) ^ (4 * a + 2)) p 3 := by
  set m := (p - 1) / 2; have h2m := odd_half hp hp3; have h1q := p1p hp (fq2P hp hp3)
  have hms : (-1 : ℚ) ^ m * (-1) ^ m = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨m, by omega⟩
  have f0 {n : ℕ} (h : 1 ≤ n) : (n.factorial : ℚ) = (n - 1).factorial * n := by
    conv_lhs => rw [← Nat.sub_add_cancel h, Nat.factorial_succ]
    rw [Nat.sub_add_cancel h]; push_cast; ring
  induction a with
  | zero => simpa using morley_mod_p3 hp hp3
  | succ b ih =>
    have hfp (c : ℕ) (hc : 1 ≤ c) (t : ℕ) : ((c * p + t).factorial : ℚ) =
        (c * p - 1).factorial * (c * p) * t.factorial * ∏ j ∈ Icc 1 t, (1 + p * (c * (j : ℚ)⁻¹)) :=
        by
      induction t with
      | zero => simpa [mul_comm, mul_assoc] using f0 (Nat.mul_pos hc hp.pos)
      | succ t it =>
        rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, it, Nat.factorial_succ t, prod_Icc_succ]
        push_cast; field_simp; ring
    set P0 : ℚ := ∏ s ∈ Icc 1 m, (1 + (p : ℚ) ^ 2 * (-((b : ℚ) + 1) ^ 2 * ((s : ℚ) ^ 2)⁻¹))
    have hfd : (((b + 1) * p + m).factorial : ℚ) =
        (b * p + m).factorial * ((b + 1) * p) * (-1) ^ m * m.factorial ^ 2 * P0 := by
      suffices ∀ t ≤ m, (((b + 1) * p + t).factorial : ℚ) =
          ((b + 1) * p - 1 - t).factorial * ((b + 1) * p) * (-1) ^ t * t.factorial ^ 2 *
            ∏ s ∈ Icc 1 t, (1 + (p : ℚ) ^ 2 * (-((b : ℚ) + 1) ^ 2 * ((s : ℚ) ^ 2)⁻¹)) by
        simpa [P0, show (b + 1) * p - 1 - m = b * p + m by rw [Nat.succ_mul]; omega] using this m
          le_rfl
      intro t ht; induction t with
      | zero => simpa [mul_comm, mul_assoc] using f0 (Nat.mul_pos b.succ_pos hp.pos)
      | succ t it =>
        have hle : t + 1 < (b + 1) * p := by rw [Nat.succ_mul]; omega
        rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, it (by omega), f0 (by omega : 1 ≤ (b +
          1) * p - 1 - t), show (b + 1) * p - 1 - t - 1 = (b + 1) * p - 1 - (t + 1) by omega,
          show (b + 1) * p - 1 - t = (b + 1) * p - (t + 1) by omega, Nat.cast_sub hle.le,
          Nat.factorial_succ t, pow_succ (-1 : ℚ), prod_Icc_succ]
        have : (t : ℚ) + 1 ≠ 0 := by positivity
        push_cast; field_simp; ring
    have hP0 : P0 ≠ 0 := fun hz => (by positivity : (((b + 1) * p + m).factorial : ℚ) ≠ 0)
      (by rw [hfd, hz, mul_zero])
    set Q1 := ∏ j ∈ Icc 1 (p - 1), (1 + (p : ℚ) * ((2 * b + 1 : ℕ) * (j : ℚ)⁻¹))
    set Q2 := ∏ j ∈ Icc 1 (p - 1), (1 + (p : ℚ) * ((2 * b + 2 : ℕ) * (j : ℚ)⁻¹))
    have hrat : ((((2 * (b + 1) + 1) * p - 1).choose ((b + 1) * p + m) : ℕ) : ℚ) =
        ((2 * b + 1) * p - 1).choose (b * p + m) *
          (2 * (2 * b + 1) / (b + 1) * (Q1 * Q2 * (P0 ^ 2)⁻¹ * ((p - 1).choose m : ℚ) ^ 2)) := by
      have hm_eq : (b + 1) * p = b * p + p ∧ (2 * b + 1) * p = 2 * (b * p) + p ∧
          (2 * b + 2) * p = 2 * (b * p) + 2 * p ∧ (2 * (b + 1) + 1) * p = 2 * (b * p) + 3 * p :=
        ⟨by ring, by ring, by ring, by ring⟩
      have : b * p = 0 ∨ b * p = p := by rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp
      have hf1 := fact_choose_q ((2 * (b + 1) + 1) * p - 1) ((b + 1) * p + m) (by omega)
      have hf0 := fact_choose_q ((2 * b + 1) * p - 1) (b * p + m) (by omega)
      have hfm := fact_choose_q (p - 1) m (by omega)
      rw [show (2 * (b + 1) + 1) * p - 1 - ((b + 1) * p + m) = (b + 1) * p + m by omega,
        mul_assoc, ← sq, show (2 * (b + 1) + 1) * p - 1 = (2 * b + 2) * p + (p - 1) by omega,
        hfp (2 * b + 2) (by omega), show (2 * b + 2) * p - 1 = (2 * b + 1) * p + (p - 1) by omega,
        hfp (2 * b + 1) (by omega), hfd, ← hf0, ← hfm,
        show (2 * b + 1) * p - 1 - (b * p + m) = b * p + m by omega,
        show p - 1 - m = m by omega, mul_assoc ((p - 1).choose m : ℚ), ← sq,
        mul_assoc (((2 * b + 1) * p - 1).choose _ : ℚ), ← sq,
        show (((b * p + m).factorial : ℚ) * ((b + 1) * p) * (-1) ^ m * m.factorial ^ 2 * P0) ^ 2 =
          (b * p + m).factorial ^ 2 * ((b + 1) * p) ^ 2 * m.factorial ^ 4 * P0 ^ 2 by
          linear_combination ((b * p + m).factorial : ℚ) ^ 2 * ((b + 1) * p) ^ 2 *
            m.factorial ^ 4 * P0 ^ 2 * hms] at hf1
      have : (p : ℚ) ≠ 0 := by positivity
      apply mul_right_cancel₀ (by positivity :
        ((b * p + m).factorial : ℚ) ^ 2 * ((b + 1) * p) ^ 2 * m.factorial ^ 4 * P0 ^ 2 ≠ 0)
      rw [show (2 * (b + 1) + 1) * p - 1 = (2 * b + 2) * p + (p - 1) by omega, hf1]
      dsimp only [Q1, Q2]; generalize (∏ j ∈ Icc 1 (p - 1),
        (1 + (p : ℚ) * ((2 * b + 1 : ℕ) * (j : ℚ)⁻¹))) = q1,
        (∏ j ∈ Icc 1 (p - 1), (1 + (p : ℚ) * ((2 * b + 2 : ℕ) * (j : ℚ)⁻¹))) = q2
      field_simp; push_cast; ring
    have hdp := pNg (pPw hp (pAd hp (pN hp b) (p1 hp)) 2)
    have hPm : QCong P0 1 p 3 := qcT hp (prod_one_add_p2 hp _ _ fun s hs => pMl hp hdp (pIs hp
      (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega))) (by
      rw [← mul_sum]; simpa [harm2, mul_left_comm ((p : ℚ) ^ 2)] using
        qcA hp (qcR hp 1) (qcL hp hdp (qcMp2 (harm2_half_mod_p hp hp3))))
    have hDi : QCong (P0 ^ 2)⁻¹ 1 p 3 := by
      simpa using qc2Iv hp (p0 hp) (p0 hp) (by simpa using qcSq hp (pQc hp (p1 hp) hPm) (p1 hp) hPm)
    have m1 {u v y : ℚ} (hy : PInt p y) (hu : QCong u 1 p 3) (hv : QCong v y p 3) :
        QCong (u * v) y p 3 := by simpa using qcMl hp (pQc hp (p1 hp) hu) hy hu hv
    have h4 := m1 (pPw hp h1q 4) (m1 (p1 hp) (m1 (p1 hp) (wol_prod hp hp3 (pN hp (2 * b + 1)))
      (wol_prod hp hp3 (pN hp (2 * b + 2)))) hDi)
      (qcT hp (qcSq hp (pN hp _) (pMl hp (pPw hp (pNg (p1 hp)) m) (pPw hp h1q 2)) (morley_mod_p3 hp
        hp3)) (qcE hp (by linear_combination (1 + p * fq p 2) ^ 4 * hms)))
    have hcp : PInt p (2 * (2 * (b : ℚ) + 1) / (b + 1)) := by
      simpa using pDv hp (pZ hp (2 * (2 * b + 1))) (ndS (m := b + 1) (by omega) (by omega))
    rw [hrat]; refine qcT hp (qcMl hp (pN hp _) (pMl hp hcp (pPw hp h1q 4)) (ih (by omega)) (qcL hp
      hcp h4)) (qcE hp ?_)
    rw [show 4 * (b + 1) + 2 = (4 * b + 2) + 4 by omega, pow_add]
    have : (b : ℚ) + 1 ≠ 0 := by positivity
    field_simp; linear_combination
      (1 + (p : ℚ) * fq p 2) ^ (4 * b + 2) * (1 + p * fq p 2) ^ 4 * (choose_step_two b).symm

private lemma choose_mid_prod_eq (p a r : ℕ) (ha : 1 ≤ a) :
    (((a * p + r).choose ((a - 1) * p + r) : ℕ) : ℚ) = (a * p).choose p *
      ∏ s ∈ Icc 1 r, (1 + p * (((a - 1) * p + s : ℕ) : ℚ)⁻¹) := by
  have hap := Nat.mul_le_mul_right p ha
  rw [show (a - 1) * p + r = a * p + r - p by rw [Nat.sub_mul, one_mul]; omega,
    Nat.choose_symm (by omega)]
  induction r with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, choose_succ_left_q _ _ (by omega), ih, prod_Icc_succ, show ((a * p + t : ℕ) :
      ℚ) + 1 - p = ((a - 1) * p + (t + 1) : ℕ) by
        push_cast [Nat.cast_sub ha]; ring]
    have : (((a - 1) * p + (t + 1) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp; push_cast [Nat.cast_sub ha]; ring

private lemma choose_mid_ca {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    QCong (((a * p).choose p : ℕ) : ℚ) a p 3 := by
  rcases (by omega : a = 1 ∨ a = 2) with rfl | rfl
  · simpa using qcR hp 1
  · simpa using choose_2p_p_mod_p3 hp hp3

private lemma ap_inv_p {p b s : ℕ} (hs1 : 1 ≤ s) (hsp : s < p) :
    PInt p ((b * p + s : ℕ) : ℚ)⁻¹ := by
  simpa using pIv (m := b * p + s) (by
    rw [dvd_add_right (dvd_mul_left _ _)]; exact ndS (by omega) (by omega))

private lemma choose_mid_half_mod_p3 {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 2) : QCong (((a * p + (p - 1) / 2).choose ((a - 1) * p + (p - 1) / 2) : ℕ) : ℚ)
      (a * (1 - 2 * p * fq p 2 + 3 * (p : ℚ) ^ 2 * fq p 2 ^ 2)) p 3 := by
  set m := (p - 1) / 2; rw [choose_mid_prod_eq p a m ha1]; have hq2 := fq2P hp hp3
  have hcp : ∀ s ∈ Icc 1 m, PInt p (((a - 1) * p + s : ℕ) : ℚ)⁻¹ := fun s hs =>
    ap_inv_p (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega)
  have hs1 : QCong (∑ s ∈ Icc 1 m, (((a - 1) * p + s : ℕ) : ℚ)⁻¹)
      (-2 * fq p 2 + p * fq p 2 ^ 2) p 2 := qcT hp (sum_ap_add_inv hp (by omega)) (by
    simpa [mul_assoc, mul_left_comm (p : ℚ)] using
      qcB hp (harm_half_mod_p2 hp hp3) (qcL hp (pN hp (a - 1)) (qcMp (harm2_half_mod_p hp hp3))))
  have hsq := qcSq hp (pSm hp _ _ hcp) (pMl hp (pNg (pNo hp 2)) hq2) (qcD1 hp (pPw hp hq2 2) hs1)
  have hs2 : QCong (∑ s ∈ Icc 1 m, (((a - 1) * p + s : ℕ) : ℚ)⁻¹ ^ 2) 0 p 1 :=
    qcT hp (qcSm hp (Icc 1 m) _ (fun s => ((s : ℚ) ^ 2)⁻¹) fun s hs => by
      have hI := mem_Icc.mp hs; rw [← inv_pow (s : ℚ)]
      exact qcSq hp (hcp s hs) (pIl hI.1 (by omega))
        (qcD1 hp (pMl hp (pNg (pN hp (a - 1))) (pIs hp hI.1 (by omega)))
          (by simpa [sub_eq_add_neg, mul_comm _ (p : ℚ), mul_assoc] using
            qcong_geom_add_mod_p2 hp hI.1 (by omega) (a - 1 : ℕ)))) (harm2_half_mod_p hp hp3)
  have hr : QCong _ (1 + p * (-2 * fq p 2) + (p : ℚ) ^ 2 * (3 * fq p 2 ^ 2)) p 3 :=
    qcT hp (prod_one_add_p_mod_p3 hp (by omega) _ _ hcp) (qY hp (qcA hp (qcA hp (qcR hp 1) (qcMp
      hs1)) (qcT hp (qcE hp (by ring)) (qcL hp (pF1 hp hp3 2 288 rfl) (qcMp2 (qcB hp hsq hs2))))))
  exact qY hp (qcMl hp (pN hp _) (p2p hp (pMl hp (pNg (pNo hp 2)) hq2) (pMl hp (pNo hp 3) (pPw
    hp hq2 2))) (choose_mid_ca hp hp3 ha1 ha2) hr)

private lemma choose_mid_reg_mod_p2 {p a r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 2) (hr : r < p) :
    QCong (((a * p + r).choose ((a - 1) * p + r) : ℕ) : ℚ) (a * (1 + p * harm r)) p 2 := by
  rw [choose_mid_prod_eq p a r ha1]
  have hs1 := qcT hp (qcM hp (by omega : 1 ≤ 2) (sum_ap_add_inv hp (a := a - 1) hr))
    (qcP.mpr ⟨-(a - 1 : ℕ) * harm2 r, pMl hp (pNg (pN hp _)) (h2P hp hr), by ring⟩)
  exact qcMl hp (pN hp _) (p1p hp (hmP hp hr)) (qcM hp (by omega) (choose_mid_ca hp hp3 ha1 ha2))
    (qcT hp (prod_one_add_p_mod_p2 hp _ _ fun s hs => ap_inv_p (mem_Icc.mp hs).1
      (by have := (mem_Icc.mp hs).2; omega)) (qcA hp (qcR hp 1) (qcMp hs1)))

private lemma choose_odd_half_mod_p2 {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : a ≤ 2) :
    QCong ((((2 * a + 1) * p - 1).choose (a * p + (p - 1) / 2) : ℕ) : ℚ)
      ((2 * a).choose a * (-1) ^ ((p - 1) / 2) * (1 + p * ((4 * a + 2) * fq p 2))) p 2 :=
  qcT hp (qcM hp (by omega) (choose_odd_half_mod_p3 hp hp3 ha))
    (qcL hp (pMl hp (pN hp _) (pPw hp (pNg (p1 hp)) _))
      (by simpa using pow1p2 hp (fq2P hp hp3) (4 * a + 2)))

private lemma pK_nc {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a m k : ℕ) :
    PInt p (((2 * a).choose a : ℚ) * (-1) ^ m * (2 * k).choose k / 16 ^ k) := by
  rw [div_eq_mul_inv, ← inv_pow]; exact pMl hp (pMl hp (pMl hp (pN hp _) (pPw hp (pNg (p1 hp)) m))
    (pN hp _)) (pPw hp (pFi hp hp3 16 36 rfl) k)

private lemma pK_ca {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (a m k : ℕ) (h1 : 1 ≤ k)
    (h2 : 2 * k < p) :
    PInt p ((2 * (a : ℚ) + 1) * (2 * a).choose a * (-1) ^ m * 16 ^ k / (2 * k * (2 * k).choose k))
    := by
  simp only [div_eq_mul_inv, mul_inv]
  exact pMl hp (pMl hp (pMl hp (pMl hp (pLa1 hp 2 a) (pN hp _)) (pPw hp (pNg (p1 hp)) m)) (pPw
    hp (pNo hp 16) k)) (pMl hp (pMl hp (pFi hp hp3 2 288 rfl) (pIl h1 (by omega)))
      (by simpa using pIv (nd_c2k hp h2)))

private lemma choose_nc_mod_p2 {p a k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : a ≤ 2)
    (hkm : k ≤ (p - 1) / 2) :
    QCong ((((2 * a + 1) * p - 1 - 2 * k).choose (a * p + (p - 1) / 2 - k) : ℕ) : ℚ)
      ((2 * a).choose a * (-1) ^ ((p - 1) / 2) * (2 * k).choose k / 16 ^ k * (1 + p * ((4 * a + 2) *
        fq p 2 + (2 * a + 1) * (harm k - harm (2 * k))))) p 2 := by
  set m := (p - 1) / 2; have h2m := odd_half hp hp3
  have hap : (2 * a + 1) * p = 2 * (a * p) + p := by ring
  set c : ℚ := 2 * a + 1; have hcp : PInt p c := pLa1 hp 2 a
  have h4a := pMl hp (pLa2 hp 4 a 2) (fq2P hp hp3); induction k with
  | zero => simpa [harm_zero] using choose_odd_half_mod_p2 hp hp3 ha
  | succ t ih =>
    set M := a * p + m - (t + 1)
    have hp1 := pMl hp (pNg hcp) (pIl (k := 2 * t + 1) (by omega) (by omega))
    have hp2 := pMl hp (pNg hcp) (pIl (k := 2 * t + 2) (by omega) (by omega))
    have ue (x : ℚ) (d : ℕ) (hd : 1 ≤ d) (h : x + d = (2 * a + 1) * p) :
        x = -(d : ℚ) * (1 + p * (-c * (d : ℚ)⁻¹)) := by
      have : (d : ℚ) ≠ 0 := by positivity
      dsimp [c]; field_simp; linarith
    have hs := congr_arg (2 * ·) (choose_step_two M)
    set u1 := 1 + (p : ℚ) * (-c * ((2 * t + 1 : ℕ) : ℚ)⁻¹)
    set u2 := 1 + (p : ℚ) * (-c * ((2 * t + 2 : ℕ) : ℚ)⁻¹); have hu20 : u2 ≠ 0 := nz1p hp2
    have hst : ((2 * M).choose M : ℚ) = (2 * t + 1 : ℕ) / (8 * (t + 1)) *
        ((2 * (M + 1)).choose (M + 1) * (u1 * u2⁻¹)) := by
      rw [← mul_left_comm, ue (2 * (M + 1)) (2 * t + 1) (by omega) (by exact_mod_cast (by omega :
          2 * (M + 1) + (2 * t + 1) = (2 * a + 1) * p)), show 2 * (2 * (2 * (M : ℚ) + 1) * (2 *
        M).choose M) = 4 * (2 * M + 1) * (2 * M).choose M by ring,
        ue (2 * M + 1) (2 * t + 2) (by omega) (by exact_mod_cast (by omega :
          2 * M + 1 + (2 * t + 2) = (2 * a + 1) * p))] at hs
      have : (t : ℚ) + 1 ≠ 0 := by positivity
      field_simp; dsimp only [u1, u2]; push_cast at hs ⊢; linear_combination hs
    have hu12 := qc1M hp hp1 (pNg hp2) (qcR hp u1) (qc1Iv hp hp2 (qcR hp u2))
    have hX := pAd hp h4a (pMl hp hcp (pSb hp (hmP hp (n := t) (by omega)) (hmP hp (n := 2 * t)
      (by omega))))
    have hrp : PInt p ((2 * t + 1 : ℕ) / (8 * ((t : ℚ) + 1))) := by
      rw [div_eq_mul_inv, mul_inv, show (t : ℚ) + 1 = (t + 1 : ℕ) by push_cast; rfl]
      exact pMl hp (pN hp _) (pMl hp (pFi hp hp3 8 72 rfl) (pIl (by omega) (by omega)))
    change QCong (((2 * a + 1) * p - 1 - 2 * (t + 1)).choose M : ℚ) _ p 2
    rw [show (2 * a + 1) * p - 1 - 2 * (t + 1) = 2 * M by omega, hst,
      show 2 * (M + 1) = (2 * a + 1) * p - 1 - 2 * t by omega, show M + 1 = a * p + m - t by omega]
    refine qcT hp (qcL hp hrp (qcK1 hp (pK_nc hp hp3 a m t) hX (pAd hp hp1 (pNg hp2)) (ih
      (by omega)) hu12)) (qcE hp ?_)
    have hk1 : (t : ℚ) + 1 ≠ 0 := by positivity
    rw [show harm (t + 1) - harm (2 * (t + 1)) = harm t - harm (2 * t) + ((2 * t + 2 : ℕ) : ℚ)⁻¹ -
        ((2 * t + 1 : ℕ) : ℚ)⁻¹ by
      rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega, harm_succ, harm_succ, harm_succ]
      push_cast; rw [show 2 * (t : ℚ) + 1 + 1 = 2 * (t + 1) by ring]; field_simp; ring,
      pow_succ (16 : ℚ)]
    have hrt : (2 * t + 1 : ℕ) / (8 * ((t : ℚ) + 1)) * ((2 * t).choose t / 16 ^ t) =
        (2 * (t + 1)).choose (t + 1) / (16 ^ t * 16) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      push_cast; linear_combination -8 * (16 : ℚ) ^ t * choose_step_two t
    set Z := 1 + (p : ℚ) * ((4 * a + 2) * fq p 2 + c * (harm t - harm (2 * t) + ((2 * t + 2 : ℕ) :
      ℚ)⁻¹ - ((2 * t + 1 : ℕ) : ℚ)⁻¹))
    dsimp only [Z, c]; linear_combination ((2 * a).choose a : ℚ) * (-1) ^ m * Z * hrt

private lemma choose_ca_mod_p2 {p a k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : a ≤ 2)
    (hk1 : 1 ≤ k) (hkm : k ≤ (p - 1) / 2) :
    QCong (((((2 * a + 1) * p - 1 + 2 * k).choose (a * p + (p - 1) / 2 + k) : ℕ) : ℚ) / p)
      ((2 * a + 1) * (2 * a).choose a * (-1) ^ ((p - 1) / 2) * 16 ^ k / (2 * k * (2 * k).choose k) *
        (1 + p * ((4 * a + 2) * fq p 2 + (2 * a + 1) * (harm (k - 1) - harm (2 * k - 1))))) p 2 :=
        by
  set m := (p - 1) / 2; have h2m := odd_half hp hp3; have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hap : (2 * a + 1) * p = 2 * (a * p) + p := by ring
  set c : ℚ := 2 * a + 1; have hcp : PInt p c := pLa1 hp 2 a
  have h4a := pMl hp (pLa2 hp 4 a 2) (fq2P hp hp3); rcases k with _ | r; · omega
  clear hk1; induction r with
  | zero =>
    set M := a * p + m; have hs := congr_arg (2 * ·) (choose_step_two M); have := nz1p hcp
    rw [show (2 * a + 1) * p - 1 + 2 * 1 = 2 * (M + 1) by omega,
      show a * p + m + 1 = M + 1 by omega, show (((2 * (M + 1)).choose (M + 1) : ℕ) : ℚ) / p =
        4 * c * ((2 * M).choose M * (1 + p * c)⁻¹) by
        rw [← mul_left_comm, show 2 * ((M : ℚ) + 1) = 1 + p * c by
            dsimp [c]; exact_mod_cast (by rw [mul_comm p]; omega : 2 * (M + 1) = 1 + p * (2 * a +
              1)),
          show 2 * (2 * (2 * (M : ℚ) + 1) * (2 * M).choose M) =
            4 * (2 * M + 1) * (2 * M).choose M by ring,
          show 2 * (M : ℚ) + 1 = c * p by
            dsimp [c]; exact_mod_cast (by omega : 2 * M + 1 = _)] at hs
        field_simp; linear_combination hs, show 2 * M = (2 * a + 1) * p - 1 by omega]
    refine qcT hp (qcL hp (pMl hp (pNo hp 4) hcp) (qcK1 hp (pMl hp (pN hp _) (pPw hp (pNg (p1
      hp)) m)) h4a (pNg hcp) (choose_odd_half_mod_p2 hp hp3 ha)
      (by simpa [sub_eq_add_neg] using qcong_inv_one_add_p hp hcp))) (qcE hp ?_)
    simp only [Nat.sub_self, show 2 * 1 - 1 = 1 from rfl, harm_succ, harm_zero, show Nat.choose (2 *
      1) 1 = 2 from rfl, c]; push_cast; ring
  | succ r ih =>
    set s := r + 1; set M := a * p + m + s
    have hp1 := pMl hp hcp (pIl (k := 2 * s) (by omega) (by omega))
    have hp2 := pMl hp hcp (pIl (k := 2 * s + 1) (by omega) (by omega))
    have ue (x : ℚ) (d : ℕ) (hd : 1 ≤ d) (h : x = d + p * (2 * a + 1)) :
        x = (d : ℚ) * (1 + p * (c * (d : ℚ)⁻¹)) := by
      have : (d : ℚ) ≠ 0 := by positivity
      dsimp [c]; field_simp; linarith
    have hs := congr_arg (2 * ·) (choose_step_two M)
    set u1 := 1 + (p : ℚ) * (c * ((2 * s : ℕ) : ℚ)⁻¹)
    set u2 := 1 + (p : ℚ) * (c * ((2 * s + 1 : ℕ) : ℚ)⁻¹); have hu20 : u2 ≠ 0 := nz1p hp2
    have hst : ((2 * (M + 1)).choose (M + 1) : ℚ) / p = 8 * s / (2 * s + 1 : ℕ) *
        (((2 * M).choose M / p) * (u1 * u2⁻¹)) := by
      rw [← mul_left_comm, ue (2 * (M + 1)) (2 * s + 1) (by omega)
          (by exact_mod_cast (by rw [mul_comm p]; omega : 2 * (M + 1) = 2 * s + 1 + p * (2 * a +
          1))), show 2 * (2 * (2 * (M : ℚ) + 1) * (2 * M).choose M) = 4 * (2 * M + 1) * (2 *
          M).choose M by ring,
        ue (2 * M + 1) (2 * s) (by omega) (by exact_mod_cast (by rw [mul_comm p]; omega :
          2 * M + 1 = 2 * s + p * (2 * a + 1)))] at hs
      have : ((2 * s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp; dsimp only [u1, u2]; push_cast at hs ⊢; linear_combination hs
    have hu12 := qc1M hp hp1 (pNg hp2) (qcR hp u1) (qc1Iv hp hp2 (qcR hp u2))
    have hX := pAd hp h4a (pMl hp hcp (pSb hp (hmP hp (n := s - 1) (by omega)) (hmP hp (n := 2 * s -
      1) (by omega))))
    have hrp := pMl hp (pMl hp (pNo hp 8) (pN hp s)) (pIl (k := 2 * s + 1) (by omega) (by omega))
    rw [show (2 * a + 1) * p - 1 + 2 * (s + 1) = 2 * (M + 1) by omega,
      show a * p + m + (s + 1) = M + 1 by omega, hst,
      show 2 * M = (2 * a + 1) * p - 1 + 2 * s by omega]
    refine qcT hp (qcL hp hrp (qcK1 hp (pK_ca hp hp3 a m s (by omega) (by omega)) hX (pAd hp hp1
      (pNg hp2)) (ih (by omega)) hu12)) (qcE hp ?_)
    have : (s : ℚ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel, show 2 * (s + 1) - 1 = 2 * s + 1 by omega, pow_succ (16 : ℚ),
      show harm s - harm (2 * s + 1) = harm (s - 1) - harm (2 * s - 1) +
          ((2 * s : ℕ) : ℚ)⁻¹ - ((2 * s + 1 : ℕ) : ℚ)⁻¹ by
        rw [harm_sub1 (by omega), show 2 * s + 1 = 2 * s - 1 + 1 + 1 by omega, harm_succ, harm_succ,
          show 2 * s - 1 + 1 = 2 * s by omega]; push_cast; field_simp; ring]
    have := Nat.choose_pos (by omega : s ≤ 2 * s)
    have := Nat.choose_pos (by omega : s + 1 ≤ 2 * (s + 1))
    have hrt : 8 * (s : ℚ) / (2 * s + 1 : ℕ) * (16 ^ s / (2 * s * (2 * s).choose s)) =
        16 ^ s * 16 / (2 * ↑(s + 1) * (2 * (s + 1)).choose (s + 1)) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      push_cast; linear_combination 16 * s * 16 ^ s * choose_step_two s
    set Z := 1 + (p : ℚ) * ((4 * a + 2) * fq p 2 + c * (harm (s - 1) - harm (2 * s - 1) + ((2 * s :
      ℕ) : ℚ)⁻¹ - ((2 * s + 1 : ℕ) : ℚ)⁻¹))
    dsimp only [Z, c]; linear_combination c * (2 * a).choose a * (-1) ^ m * Z * hrt

private lemma choose_nc_ca {p a1 a2 k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : a1 + a2 = 2)
    (hk1 : 1 ≤ k) (hkm : k ≤ (p - 1) / 2) :
    QCong ((((2 * a1 + 1) * p - 1 - 2 * k).choose (a1 * p + (p - 1) / 2 - k) : ℚ) * (((2 * a2 + 1) *
        p - 1 + 2 * k).choose (a2 * p + (p - 1) / 2 + k) / p))
      ((2 * a2 + 1) * (2 * a1).choose a1 * (2 * a2).choose a2 * (2 * (k : ℚ))⁻¹ * (1 + p * (12 * fq
        p 2 + 6 * (harm (k - 1) - harm (2 * k - 1)) + (2 * a1 + 1) * (2 * (k : ℚ))⁻¹))) p 2 := by
  set m := (p - 1) / 2; set q2 := fq p 2; set E := harm (k - 1) - harm (2 * k - 1)
  have h2m := odd_half hp hp3; have hq2 := fq2P hp hp3
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEp := pSb hp (hmP hp (n := k - 1) (by omega)) (hmP hp (n := 2 * k - 1) (by omega))
  have h2ki : PInt p (2 * (k : ℚ))⁻¹ := by
    rw [mul_inv]; exact pMl hp (pFi hp hp3 2 288 rfl) (pIl hk1 (by omega))
  have hnc := choose_nc_mod_p2 hp hp3 (a := a1) (by omega) hkm
  rw [show harm k - harm (2 * k) = E + (2 * (k : ℚ))⁻¹ by
    rw [harm_sub1 hk1, harm_sub1 (k := 2 * k) (by omega)]
    dsimp [E]; push_cast; field_simp; ring] at hnc
  refine qcT hp (qcKM hp (pK_nc hp hp3 a1 m k) (pK_ca hp hp3 a2 m k hk1 (by omega)) (pAd hp (pMl hp
    (pLa2 hp 4 a1 2) hq2) (pMl hp (pLa1 hp 2 a1) (pAd hp hEp h2ki)))
    (pAd hp (pMl hp (pLa2 hp 4 a2 2) hq2) (pMl hp (pLa1 hp 2 a2) hEp)) hnc
    (choose_ca_mod_p2 hp hp3 (a := a2)
    (by omega) hk1 hkm)) (qcE hp ?_)
  have := Nat.choose_pos (by omega : k ≤ 2 * k)
  have hms : (-1 : ℚ) ^ m * (-1) ^ m = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨m, by omega⟩
  rw [show ((2 * a1).choose a1 : ℚ) * (-1) ^ m * (2 * k).choose k / 16 ^ k * ((2 * a2 + 1) * (2 *
      a2).choose a2 * (-1) ^ m * 16 ^ k / (2 * k * (2 * k).choose k)) = (2 * a2 + 1) * (2 *
      a1).choose a1 * (2 * a2).choose a2 * (2 * (k : ℚ))⁻¹ by
    field_simp; rw [sq, hms]; ring]
  congr 2; linear_combination (p : ℚ) * (4 * q2 + 2 * E) * (by exact_mod_cast ha : (a1 : ℚ) + a2 =
    2)

private lemma wz_pow48 {p : ℕ} (hp : p.Prime) :
    (3 : ℚ) ^ p = 3 * (1 + p * fq p 3) ∧
      (48 : ℚ) ^ p = 48 * ((1 + p * fq p 2) ^ 4 * (1 + p * fq p 3)) := by
  have pw (c : ℤ) : (c : ℚ) ^ p = c * (1 + p * fq p c) := by
    rw [← pow_pred_eq_fq hp c, ← pow_succ', Nat.sub_add_cancel hp.pos]
  refine ⟨by exact_mod_cast pw 3, ?_⟩
  rw [show (48 : ℚ) = 2 ^ 4 * 3 by norm_num, mul_pow, ← pow_mul, mul_comm 4 p, pow_mul,
    show (2 : ℚ) ^ p = _ by exact_mod_cast pw 2, show (3 : ℚ) ^ p = _ by exact_mod_cast pw 3]; ring

private lemma wz_n3_inv3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((legendreSym 3 (p : ℤ) : ℚ) * ((-3 : ℚ) ^ ((p - 1) / 2))⁻¹)
      (1 + p * (-(1 / 2) * fq p 3) + (p : ℚ) ^ 2 * (3 / 8 * fq p 3 ^ 2)) p 3 := by
  set χ := (legendreSym 3 (p : ℤ) : ℚ); have hχ2 := ls3S hp hp3; have hq3 := fq3P hp hp3
  have : χ ≠ 0 := fun h => by simp [χ, h] at hχ2
  rw [show χ * ((-3 : ℚ) ^ ((p - 1) / 2))⁻¹ = (χ * (-3) ^ ((p - 1) / 2))⁻¹ by
    rw [mul_inv]; congr 1; field_simp; linarith]
  exact qY hp (qc2Iv hp (pMl hp (pF1 hp hp3 2 288 rfl) hq3) (pMl hp (pNg (pF1 hp hp3 8 72 rfl)) (pPw
    hp hq3
    2)) (qcT hp (qcL hp (legendreSym_three_pint hp) (neg_three_pow_half_mod_p3 hp hp3)) (qcE hp
      (by linear_combination (1 + (p : ℚ) / 2 * fq p 3 - (p : ℚ) ^ 2 / 8 * fq p 3 ^ 2) *
      hχ2))))

private lemma wzA_reg_term {p k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
    let m := (p - 1) / 2; let g (j : ℕ) := -2 * (wzF0 p j * wzL0 p j)
    let u := (-3 : ℚ) ^ k; let v := ((-3 : ℚ)⁻¹) ^ k; let d := u / k - 4 * (v / k)
    QCong ((g (m - k) + g (p + m - k)) + (g (m + k) + g (p + m + k)))
      (legendreSym 3 p * (2 / 9 * p * d + (p : ℚ) ^ 2 * (4 / 3 * fq p 2 * d - 7 / 18 * fq p 3 * (u /
        k) + 55 / 18 * fq p 3 * (v / k) - 8 / 9 * harm (2 * k - 1) * d + 10 / 9 * harm (k - 1) * d +
        13 / 18 * (u / k ^ 2 + v / k ^ 2)))) p 3 := by
  have hp3 : 3 < p := by omega
  intro m g u v _; rw [mem_Icc] at hk; have h2m := odd_half hp hp3
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpQ := pN hp p; have p2 := pNo hp 2; have hq2 := fq2P hp hp3; have hq3 := fq3P hp hp3
  set χ := (legendreSym 3 (p : ℤ) : ℚ); have hχp := legendreSym_three_pint hp
  have hχ2 := ls3S hp hp3
  rcases wz_pow48 hp with ⟨h3p, h48p⟩; rcases harm_small with ⟨hh1, hh2, hh3, hh4, hh5⟩
  set H1 := harm (k - 1); set H2 := harm (2 * k - 1)
  set D := 2 * H2 - H1; set E := H1 - H2; set G := 5 * H1 - 4 * H2
  have hH1 := hmP hp (n := k - 1) (by omega); have hH2 := hmP hp (n := 2 * k - 1) (by omega)
  have hDp := pSb hp (pMl hp p2 hH2) hH1; have hEp := pSb hp hH1 hH2
  have hki := pIl (p := p) hk.1 (by omega)
  have h2ki : PInt p (2 * (k : ℚ))⁻¹ := by rw [mul_inv]; exact pMl hp (pFi hp hp3 2 288 rfl) hki
  have hHmk : QCong (harm (m - k)) (-2 * fq p 2 + D) p 1 := by
    simpa [D, add_sub_assoc, harm_two_mul_sub_eq hk.1] using harm_half_sub_mod_p hp hp3 hk.2
  have hrfl : QCong (harm (m + k)) (harm (m - k)) p 1 :=
    qcS (by simpa [show p - 1 - (m + k) = m - k by omega] using
      harm_reflect_mod_p hp hp3 (r := m + k) (by omega))
  have hHpk := qcT hp hrfl hHmk
  have hL3 (b r1 r2 : ℕ) (hb : b ≤ 1) (h1 : r1 < p) (h2 : r2 < p)
      (hr : QCong (harm r2) (harm r1) p 1) :
      QCong ((p : ℚ) * (2 * harm ((1 - b) * p + r2) - harm ((b + 1) * p + r1) - harm (b * p + r1)))
        (2 * harm (1 - b) - harm (b + 1) - harm b) p 2 :=
    qcT hp (qcE hp (by ring)) (qcT hp (qcB hp (qcB hp (qcL hp p2 (p_mul_harm_ap_add hp hp3 (a := 1 -
      b) h2)) (p_mul_harm_ap_add hp hp3 (a := b + 1) h1)) (p_mul_harm_ap_add hp hp3 (a := b) h1))
      (qR hp (qcA hp (qcR hp (2 * harm (1 - b) - harm (b + 1) - harm b))
        (qcL hp p2 (qcMp (qcB hp hr (qcR hp (harm r1))))))))
  have hL2 (a1 a2 : ℕ) (ha2 : 1 ≤ a2) :
      QCong ((p : ℚ) * (2 * harm (a1 * p + (2 * k - 1)) - 2 * harm (a2 * p - 1 - 2 * k)))
        (2 * harm a1 - 2 * harm (a2 - 1) - p * (k : ℚ)⁻¹) p 2 :=
    qcT hp (qcE hp (by ring)) (qcT hp (qcB hp (qcL hp p2 (p_mul_harm_ap_add hp hp3 (r := 2 * k - 1)
      (by omega))) (qcL hp p2 (p_mul_harm_ap_sub hp hp3 ha2 (r := 2 * k) (by omega)))) (qcE hp (by
        rw [harm_sub1 (k := 2 * k) (by omega), Nat.cast_mul]; push_cast; field_simp; ring)))
  have hLs (b : ℕ) (hb : b ≤ 1) :
      QCong ((p : ℚ) * wzL0 p (b * p + (m - k))) ((1 - 2 * b) / 3 + p * (k : ℚ)⁻¹) p 2 := by
    rw [show wzL0 p (b * p + (m - k)) = 2 * harm ((2 * b + 3) * p - 1 - 2 * k) -
        harm ((b + 1) * p + (m - k)) - harm (b * p + (m - k)) + 2 * harm ((1 - b) * p + (m + k)) -
        2 * harm ((3 - 2 * b) * p + (2 * k - 1)) by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> exact wzL0_eq _ _ _ _ _ _ (by omega)]
    refine qR hp (qcB hp (hL3 b (m - k) (m + k) hb (by omega) (by omega) hrfl)
      (hL2 (3 - 2 * b) (2 * b + 3) (by omega))) (by ring) ?_
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      norm_num [harm_zero, hh1, hh2, hh3, hh4] <;> ring
  have hLa (b : ℕ) (hb : b ≤ 1) :
      QCong ((p : ℚ) * wzL0 p (b * p + (m + k))) ((25 + 6 * b) / 15 + p * (-(k : ℚ)⁻¹)) p 2 := by
    rw [show wzL0 p (b * p + (m + k)) = 2 * harm ((2 * b + 3) * p + (2 * k - 1)) -
        harm ((b + 1) * p + (m + k)) - harm (b * p + (m + k)) + 2 * harm ((1 - b) * p + (m - k)) -
        2 * harm ((3 - 2 * b) * p - 1 - 2 * k) by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> exact wzL0_eq _ _ _ _ _ _ (by omega)]
    refine qR hp (qcA hp (hL3 b (m + k) (m - k) hb (by omega) (by omega) (qcS hrfl))
      (hL2 (2 * b + 3) (3 - 2 * b) (by omega))) (by ring) ?_
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      norm_num [harm_zero, hh1, hh2, hh3, hh4, hh5] <;> ring
  have hi2 : QCong ((1 + (p : ℚ) * fq p 2) ^ 4)⁻¹ (1 + p * (-4 * fq p 2)) p 2 := by
    simpa using qc1Iv hp (pMl hp (pNo hp 4) hq2) (by simpa using pow1p2 hp hq2 4)
  have hn3i : QCong (χ * ((-3 : ℚ) ^ m)⁻¹) (1 + p * (-(1 / 2) * fq p 3)) p 2 :=
    qcT hp (qcM hp (by omega) (wz_n3_inv3 hp hp3))
      (qcP.mpr ⟨3 / 8 * fq p 3 ^ 2, pMl hp (pFo hp hp3 3 8 72 rfl) (pPw hp hq3 2), by ring⟩)
  have hdb (b : ℕ) : QCong (((1 + (p : ℚ) * fq p 2) ^ 4)⁻¹ * (((1 + p * fq p 3) ^ (b + 1))⁻¹ * (χ *
      ((-3 : ℚ) ^ m)⁻¹)))
      (1 + p * (-4 * fq p 2 - (b + 3 / 2) * fq p 3)) p 2 := by
    have pb := pMl hp (pNg (pN hp (b + 1))) hq3; have p3h := pMl hp (pNg (pF1 hp hp3 2 288 rfl)) hq3
    have hib : QCong ((1 + (p : ℚ) * fq p 3) ^ (b + 1))⁻¹ (1 + p * (-(b + 1 : ℕ) * fq p 3)) p 2 :=
      qY hp (qc1Iv hp (pMl hp (pN hp (b + 1)) hq3) (pow1p2 hp hq3 (b + 1)))
    exact qcT hp (qc1M hp (pMl hp (pNg (pNo hp 4)) hq2) (pAd hp pb p3h) hi2 (qc1M hp pb p3h hib
      hn3i))
      (qcE hp (by push_cast; ring))
  have hblk (b a1 a2 r : ℕ) (hb : b ≤ 1) (ha : a1 + a2 = 2) (hr : r < p)
      (hHr : QCong (harm r) (-2 * fq p 2 + D) p 1) (z cL sL : ℚ) (hzp : PInt p z)
      (hcL : PInt p cL) (hsL : PInt p sL) (hL : QCong ((p : ℚ) * wzL0 p (b * p + r)) (cL + p * sL) p
      2)
      (hz : (-1 : ℚ) ^ (r + 1) * ((3 : ℚ) ^ r)⁻¹ = -z * ((-3 : ℚ) ^ m)⁻¹)
      (hF : (2 * p + 2 * (b * p + r)).choose (p + (b * p + r)) * (4 * p - 2 - 2 * (b * p +
          r)).choose (2 * p - 1 - (b * p + r)) = ((2 * a1 + 1) * p - 1 - 2 * k).choose (a1 * p + m -
        k) * ((2 * a2 + 1) * p - 1 + 2 * k).choose (a2 * p + m + k)) :
      QCong (g (b * p + r)) (χ * p * (z / k) * ((-1) ^ b * (2 * a2 + 1) * (2 * a1).choose a1 * (2 *
        a2).choose a2 * (b + 1) / (24 * 3 ^ b)) * (cL + p * (cL * (6 * fq p 2 - (b + 3 / 2) * fq p 3
          + G + (2 * a1 + 1) * (2 * (k : ℚ))⁻¹) + sL))) p 3 := by
    have hmd := qcT hp (choose_mid_reg_mod_p2 hp hp3 (a := b + 1) (by omega) (by omega) hr)
      (qcL hp (pN hp (b + 1)) (qcA hp (qcR hp 1) (qcMp hHr)))
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hmd
    have pX1 := pAd hp (pAd hp (pMl hp (pNo hp 12) hq2) (pMl hp (pNo hp 6) hEp)) (pMl hp (pLa1 hp 2
      a1)
      h2ki)
    have pX2 := pAd hp (pMl hp (pNg p2) hq2) hDp
    have pX3 := pSb hp (pMl hp (pNg (pNo hp 4)) hq2) (pMl hp (pAd hp (pN hp b) (pFo hp hp3 3 2 288
      rfl)) hq3)
    have pK1 := pMl hp (pMl hp (pMl hp (pLa1 hp 2 a2) (pN hp ((2 * a1).choose a1))) (pN hp ((2 *
      a2).choose a2))) h2ki
    have pK := pMl hp pK1 (pAd hp (pN hp b) (p1 hp))
    have h123 := qcK1 hp pK (pAd hp pX1 pX2) pX3 (qcKM hp pK1 (pAd hp (pN hp b) (p1 hp)) pX1 pX2
      (choose_nc_ca hp hp3 ha hk.1 hk.2) hmd) (hdb b)
    set X := 6 * fq p 2 - (b + 3 / 2) * fq p 3 + G + (2 * a1 + 1) * (2 * (k : ℚ))⁻¹
    have hXe : 12 * fq p 2 + 6 * E + (2 * a1 + 1) * (2 * (k : ℚ))⁻¹ + (-2 * fq p 2 + D) +
        (-4 * fq p 2 - (b + 3 / 2) * fq p 3) = X := by dsimp [X, G, D, E]; ring
    have pX : PInt p X := hXe ▸ pAd hp (pAd hp pX1 pX2) pX3; rw [hXe] at h123
    set K := (2 * (a2 : ℚ) + 1) * (2 * a1).choose a1 * (2 * a2).choose a2 * (2 * (k : ℚ))⁻¹ *
      (b + 1)
    have hfl : QCong _ (K * (cL + p * (cL * X + sL))) p 2 := qcT hp
      (qcMl hp (pQc hp (pMl hp pK (p1p hp pX)) h123) (pAd hp hcL (pMl hp hpQ hsL)) h123 hL)
      (qcP.mpr ⟨K * X * sL, pMl hp (pMl hp pK pX) hsL, by dsimp [K]; ring⟩)
    have hcb : PInt p ((-1 : ℚ) ^ b / (12 * 3 ^ b)) := by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simpa using pF1 hp hp3 12 48 rfl
      · rw [show (-1 : ℚ) ^ 1 / (12 * 3 ^ 1) = -1 / 36 by norm_num]; exact pFn1 hp hp3 36 16 rfl
    set D0 := ((1 + (p : ℚ) * fq p 2) ^ 4)⁻¹ *
      (((1 + p * fq p 3) ^ (b + 1))⁻¹ * (χ * ((-3 : ℚ) ^ m)⁻¹))
    have hn3 : (-1 : ℚ) ^ (b * p + r + 1) / (48 ^ p * 3 ^ (b * p + r)) =
        -((-1) ^ b / (48 * 3 ^ b)) * z * χ * D0 := by
      dsimp only [D0]; rw [h48p, add_assoc, pow_add (-1 : ℚ), pow_add (3 : ℚ), mul_comm b p,
        pow_mul (-1 : ℚ), Odd.neg_one_pow ⟨m, h2m⟩, pow_mul (3 : ℚ), h3p, mul_pow,
        pow_succ' (1 + (p : ℚ) * fq p 3)]; simp only [div_eq_mul_inv, mul_inv]
      linear_combination (-1 : ℚ) ^ b * 48⁻¹ * ((3 : ℚ) ^ b)⁻¹ * ((1 + p * fq p 2) ^ 4)⁻¹ *
        (1 + p * fq p 3)⁻¹ * ((1 + p * fq p 3) ^ b)⁻¹ * (hz + z * ((-3 : ℚ) ^ m)⁻¹ * hχ2)
    have : b * p + r < 2 * p := by rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega
    set C1 := (((2 * a1 + 1) * p - 1 - 2 * k).choose (a1 * p + m - k) : ℚ)
    set C2 := (((2 * a2 + 1) * p - 1 + 2 * k).choose (a2 * p + m + k) : ℚ)
    have hFc : ((2 * p + 2 * (b * p + r)).choose ((b + 1) * p + r) : ℚ) *
        (4 * p - 2 - 2 * (b * p + r)).choose (2 * p - 1 - (b * p + r)) = C1 * C2 := by
      rw [show (b + 1) * p + r = p + (b * p + r) by rw [Nat.succ_mul]; omega]
      dsimp only [C1, C2]; exact_mod_cast hF
    rw [show g (b * p + r) = (-1 : ℚ) ^ b / (12 * 3 ^ b) * z * χ * (p * (C1 * (C2 / p) *
        ((b + 1) * p + r).choose (b * p + r) * D0 * (p * wzL0 p (b * p + r)))) by
      dsimp only [g]; rw [wzF0, if_pos this, mul_div_right_comm, hn3,
        show p + (b * p + r) = (b + 1) * p + r by rw [Nat.succ_mul]; omega,
        mul_right_comm _ (((b + 1) * p + r).choose _ : ℚ), mul_assoc _ ((2 * p + _).choose _ : ℚ),
        hFc]; simp only [div_eq_mul_inv, mul_inv]
      linear_combination (-1 : ℚ) ^ b * ((3 : ℚ) ^ b)⁻¹ * 12⁻¹ * z * χ * D0 * C1 * C2 *
        ((b + 1) * p + r).choose (b * p + r) * p * wzL0 p (b * p + r) * (mul_inv_cancel₀ hp0).symm]
    exact qcT hp (qcL hp (pMl hp (pMl hp hcb hzp) hχp) (qcMp hfl))
      (qcE hp (by dsimp only [K]; simp only [div_eq_mul_inv, mul_inv]; ring))
  have hn3m : (-1 : ℚ) ^ (m - k + 1) * ((3 : ℚ) ^ (m - k))⁻¹ = -u * ((-3 : ℚ) ^ m)⁻¹ := by
    have hu0 : u ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_succ (-1 : ℚ), mul_neg, mul_one, neg_mul, ← neg3_inv,
      show (-3 : ℚ) ^ m = (-3) ^ (m - k) * u by rw [← pow_add, Nat.sub_add_cancel hk.2],
      mul_inv, neg_mul, mul_left_comm u, mul_inv_cancel₀ hu0, mul_one]
  have hn3p : (-1 : ℚ) ^ (m + k + 1) * ((3 : ℚ) ^ (m + k))⁻¹ = -v * ((-3 : ℚ) ^ m)⁻¹ := by
    dsimp [v]; rw [pow_succ (-1 : ℚ), pow_add, pow_add, mul_inv, inv_pow, neg3_inv k, neg3_inv m]
    ring
  have fc {a b c d e f x y : ℕ} (h1 : a = e) (h2 : b = f) (h3 : c = x) (h4 : d = y) :
      a.choose b * c.choose d = e.choose f * x.choose y := by subst h1 h2 h3 h4; rfl
  have hup := pPw hp (pNg (pNo hp 3)) k; have hvp := pPw hp (pFni hp hp3 3 192 rfl) k
  have hB1 := hblk 0 1 1 (m - k) (by omega) rfl (by omega) hHmk u (1 / 3) (k : ℚ)⁻¹ hup (pF1 hp hp3
    3 192 rfl)
    hki (by simpa using hLs 0 (by omega)) hn3m (fc (by omega) (by omega) (by omega) (by omega))
  have hB2 := hblk 0 1 1 (m + k) (by omega) rfl (by omega) hHpk v (5 / 3) (-(k : ℚ)⁻¹) hvp
    (pFo hp hp3 5 3 192 rfl) (pNg hki) (qcT hp (hLa 0 (by omega)) (qcE hp (by norm_num))) hn3p
    (by rw [mul_comm]; exact fc (by omega) (by omega) (by omega) (by omega))
  have hB3 := hblk 1 2 0 (m - k) le_rfl rfl (by omega) hHmk u (-1 / 3) (k : ℚ)⁻¹ hup
    (pFn1 hp hp3 3 192 rfl)
    hki (qcT hp (hLs 1 le_rfl) (qcE hp (by norm_num))) hn3m
    (fc (by omega) (by omega) (by omega) (by omega))
  have hB4 := hblk 1 0 2 (m + k) le_rfl rfl (by omega) hHpk v (31 / 15) (-(k : ℚ)⁻¹) hvp
    ⟨31, 15, nd30 hp hp3 (Or.inr ⟨hp5, by norm_num⟩), by norm_num⟩ (pNg hki)
    (qcT hp (hLa 1 le_rfl) (qcE hp (by norm_num))) hn3p
    (by rw [mul_comm]; exact fc (by omega) (by omega) (by omega) (by omega))
  simp only [zero_mul, zero_add, one_mul, show p + (m - k) = p + m - k by omega, ← add_assoc,
    show Nat.choose (2 * 1) 1 = 2 from rfl, show Nat.choose (2 * 2) 2 = 6 from rfl,
    Nat.choose_zero_right] at hB1 hB2 hB3 hB4
  refine qcT hp (qcA hp (qcA hp hB1 hB3) (qcA hp hB2 hB4)) (qcE hp ?_)
  push_cast; dsimp only [χ, G, H1, H2]; simp only [div_eq_mul_inv, sq, mul_inv]; ring

private lemma wzA_sing_mod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    let m := (p - 1) / 2; let g (j : ℕ) := -2 * (wzF0 p j * wzL0 p j)
    let q2 := fq p 2; let q3 := fq p 3
    QCong (g m + g (p + m)) ((legendreSym 3 (p : ℤ) : ℚ) * (-(2 / 9) + p * (-(4 / 3) * q2 +
      8 / 9 * q3) + (p : ℚ) ^ 2 * (-(10 / 3) * q2 ^ 2 + 16 / 3 * q2 * q3 - 65 / 36 * q3 ^ 2)))
      p 3 := by
  intro m g q2 q3; have hp3 : 3 < p := by omega
  have h2m := odd_half hp hp3; have hpQ := pN hp p
  set χ := (legendreSym 3 (p : ℤ) : ℚ)
  have hχp := legendreSym_three_pint hp; have hχ2 := ls3S hp hp3
  have hq2 := fq2P hp hp3; have hq3 := fq3P hp hp3; have hq2_1 := p1p hp hq2
  rcases wz_pow48 hp with ⟨h3p, h48p⟩; rcases harm_small with ⟨hh1, hh2, _, hh4, _⟩
  have hq22 := pPw hp hq2 2; have hq32 := pPw hp hq3 2
  have hi3 : QCong (1 + (p : ℚ) * q3)⁻¹ (1 + p * (-q3) + (p : ℚ) ^ 2 * q3 ^ 2) p 3 :=
    qY hp (qc2Iv hp hq3 (p0 hp) (by simpa using qcR hp (1 + p * q3)))
  have hq3i := pQc hp (p2p hp (pNg hq3) hq32) hi3
  have hq2i : PInt p ((1 + (p : ℚ) * q2) ^ 4)⁻¹ := by
    rw [← inv_pow]; exact pPw hp (pQc hp (p1p hp (pNg hq2))
      (by simpa [sub_eq_add_neg] using qcong_inv_one_add_p hp hq2)) 4
  have hq2_6 : QCong ((1 + (p : ℚ) * q2) ^ 6)
      (1 + p * (6 * q2) + (p : ℚ) ^ 2 * (15 * q2 ^ 2)) p 3 :=
    qcT hp (by simpa [prod_const] using
      prod_one_add_p_mod_p3 hp (by omega) (range 6) (fun _ => q2) (fun _ _ => hq2))
      (qcE hp (by simp; ring))
  have hq2_12 : QCong ((1 + (p : ℚ) * q2) ^ 12 * (1 - 2 * p * q2 + 3 * (p : ℚ) ^ 2 * q2 ^ 2) * ((1
      + p * q2) ^ 4)⁻¹) ((1 + p * q2) ^ 6) p 3 := by
    have : 1 + (p : ℚ) * q2 ≠ 0 := nz1p hq2
    refine qcT hp (qcE hp (show _ = (1 + p * q2) ^ 6 * ((1 + p * q2) ^ 2 * (1 - 2 * p * q2 + 3 *
      (p : ℚ) ^ 2 * q2 ^ 2)) by field_simp)) ?_
    simpa using qcL hp (pPw hp hq2_1 6) (qcP.mpr ⟨q2 ^ 3 * (4 + 3 * p * q2), pMl hp (pPw hp hq2 3)
      (pAd hp (pNo hp 4) (pMl hp (pMl hp (pNo hp 3) hpQ) hq2)), by ring⟩ : QCong _ 1 p 3)
  have hms : (-1 : ℚ) ^ m * (-1) ^ m = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨m, by omega⟩
  have hmb (b : ℕ) (hb : b ≤ 1) :
      let a1 := b + 1; let a2 := 1 - b
      QCong ((((2 * a1 + 1) * p - 1).choose (a1 * p + m) : ℚ) * ((2 * a2 + 1) * p - 1).choose (a2
        * p + m) * (a1 * p + m).choose (b * p + m) * ((1 + p * q2) ^ 4)⁻¹) ((2 * a1).choose a1 *
        (2 * a2).choose a2 * a1 * (1 + p * q2) ^ 6) p 3 := by
    intro a1 a2; have hm1 := choose_mid_half_mod_p3 hp hp3 (a := a1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hm1
    have h12 : QCong _ (((2 * a1).choose a1 : ℚ) * (2 * a2).choose a2 * (1 + p * q2) ^ 12) p 3 :=
      qcT hp (qcMl hp (pN hp _) (pMl hp (pMl hp (pN hp _) (pPw hp (pNg (p1 hp)) m))
        (pPw hp hq2_1 _)) (choose_odd_half_mod_p3 hp hp3 (a := a1) (by omega))
        (choose_odd_half_mod_p3 hp hp3 (a := a2) (by omega))) (qcE hp (by
          have h12e : (1 + (p : ℚ) * q2) ^ (4 * a1 + 2) * (1 + p * q2) ^ (4 * a2 + 2) =
            (1 + p * q2) ^ 12 := by rw [← pow_add, show 4 * a1 + 2 + (4 * a2 + 2) = 12 by omega]
          calc _ = ((2 * a1).choose a1 : ℚ) * (2 * a2).choose a2 * ((-1) ^ m * (-1) ^ m) *
                ((1 + p * q2) ^ (4 * a1 + 2) * (1 + p * q2) ^ (4 * a2 + 2)) := by ring
            _ = _ := by dsimp only [q2] at h12e ⊢; rw [hms, h12e]; ring))
    have hmp : PInt p ((a1 : ℚ) * (1 - 2 * p * q2 + 3 * (p : ℚ) ^ 2 * q2 ^ 2)) :=
      pMl hp (pN hp a1) (pAd hp (pSb hp (p1 hp) (pMl hp (pMl hp (pNo hp 2) hpQ) hq2))
        (pMl hp (pMl hp (pNo hp 3) (pPw hp hpQ 2)) hq22))
    exact qcT hp (qcRt hp hq2i (qcMl hp (pMl hp (pN hp _) (pN hp _)) hmp h12 hm1))
      (qcT hp (qcE hp (by ring)) (qcL hp (pMl hp (pMl hp (pN hp _) (pN hp _)) (pN hp a1)) hq2_12))
  have hLm : QCong ((p : ℚ) * wzL0 p m) 1 p 3 := by
    rw [wzL0_eq p m (2 * p + 2 * m) (1 * p + m) (1 * p + m) (2 * p + 2 * m) (by omega)]
    exact qR hp (qcB hp (p_mul_harm_ap_half_mod_p3 hp hp3 (a := 1)) (qcR hp (p * harm m)))
      (by dsimp [m]; ring) (by rw [hh1]; dsimp [m]; ring)
  have hLpm : QCong ((p : ℚ) * wzL0 p (p + m)) (5 / 3) p 3 := by
    rw [wzL0_eq p (p + m) (5 * p - 1) (2 * p + m) m (1 * p - 1)
      (by omega), show p + m = 1 * p + m by omega]
    exact qR hp (qcB hp (qcA hp (qcB hp (qcB hp (qcL hp (pNo hp 2)
      (p_mul_harm_mul_pred_mod_p3 hp hp3 5 (by omega))) (p_mul_harm_ap_half_mod_p3 hp hp3
      (a := 2))) (p_mul_harm_ap_half_mod_p3 hp hp3 (a := 1))) (qcR hp (2 * (p * harm m))))
      (qcL hp (pNo hp 2) (p_mul_harm_mul_pred_mod_p3 hp hp3 1 (by omega)))) (by dsimp [m]; ring)
      (by norm_num [hh4, hh2, hh1, harm_zero]; dsimp [m]; ring)
  have hrp : PInt p ((1 + (p : ℚ) * q3)⁻¹ * ((-3 : ℚ) ^ m)⁻¹) :=
    pMl hp hq3i (by rw [← inv_pow]; exact pPw hp (pFni hp hp3 3 192 rfl) m)
  set Z := (1 + (p : ℚ) * q2) ^ 6 * ((1 + p * q3)⁻¹ * ((-3 : ℚ) ^ m)⁻¹)
  have hTm : QCong (g m) (1 / 3 * Z) p 3 := by
    set B0 := (((3 * p - 1).choose (p + m) : ℚ) * (3 * p - 1).choose (p + m) *
      (p + m).choose m) * ((1 + p * q2) ^ 4)⁻¹
    have h0 : QCong B0 (4 * (1 + p * q2) ^ 6) p 3 := by
      simpa [B0, ← mul_assoc] using
        qcT hp (hmb 0 (by omega)) (qcE hp (by norm_num [show Nat.choose 2 1 = 2 from rfl]))
    rw [show g m = 1 / 12 * (B0 * ((1 + p * q3)⁻¹ * ((-3 : ℚ) ^ m)⁻¹) * (p * wzL0 p m)) by
      dsimp [g, B0]; rw [wzF0_eq p m (3 * p - 1) (p + m) (3 * p - 1) (p + m) (by omega), h48p,
        pow_succ (-1 : ℚ), neg3_inv m]; simp only [div_eq_mul_inv, mul_inv]; ring]
    exact qcT hp (qcL hp (pF1 hp hp3 12 48 rfl) (qcMl hp (pMl hp (pQc hp (pMl hp (pNo hp 4) (pPw hp
      hq2_1 6))
      h0) hrp) (p1 hp) (qcRt hp hrp h0) hLm)) (qcE hp (by dsimp [Z]; ring))
  have hTpm : QCong (g (p + m)) (-(5 / 9) * (1 + p * q3)⁻¹ * Z) p 3 := by
    set B1 := (((5 * p - 1).choose (2 * p + m) : ℚ) * (p - 1).choose m *
      (2 * p + m).choose (p + m)) * ((1 + p * q2) ^ 4)⁻¹
    have h1 : QCong B1 (12 * (1 + p * q2) ^ 6) p 3 := by
      simpa [B1, one_mul] using qcT hp (hmb 1 le_rfl)
        (qcE hp (by norm_num [show Nat.choose 4 2 = 6 from rfl]))
    have hr2 := pMl hp hq3i hrp
    rw [show g (p + m) = -(1 / 36) * (B1 * ((1 + p * q3)⁻¹ * ((1 + p * q3)⁻¹ * ((-3 : ℚ) ^ m)⁻¹))
        * (p * wzL0 p (p + m))) by
      dsimp [g, B1]; rw [wzF0_eq p (p + m) (5 * p - 1) (2 * p + m) (p - 1) m (by omega), h48p,
        pow_add (3 : ℚ), h3p, show p + m + 1 = m + 2 * (m + 1) by omega, pow_add (-1 : ℚ),
        (Even.neg_one_pow ⟨m + 1, by ring⟩ : (-1 : ℚ) ^ (2 * (m + 1)) = 1), neg3_inv m]
      simp only [div_eq_mul_inv, mul_inv]; ring]
    exact qcT hp (qcL hp (pNg (pF1 hp hp3 36 16 rfl)) (qcMl hp (pMl hp (pQc hp (pMl hp (pNo hp 12)
      (pPw hp hq2_1
      6)) h1) hr2) (pFo hp hp3 5 3 192 rfl) (qcRt hp hr2 h1) hLpm))
      (qcE hp (by dsimp [Z]; ring))
  have ha : QCong _ (1 + p * (6 * q2 - q3) + (p : ℚ) ^ 2 * (15 * q2 ^ 2 - 6 * q2 * q3 + q3 ^ 2))
      p 3 := qY hp (qc2M hp (pMl hp (pNo hp 6) hq2) (pMl hp (pNo hp 15) hq22) (pNg hq3) hq32 hq2_6
        hi3)
  have pqm {c1 c2 c3 : ℚ} (h1 : PInt p c1) (h2 : PInt p c2) (h3 : PInt p c3) :
      PInt p (c1 * q2 ^ 2 - c2 * q2 * q3 + c3 * q3 ^ 2) :=
    pAd hp (pSb hp (pMl hp h1 hq22) (pMl hp (pMl hp h2 hq2) hq3)) (pMl hp h3 hq32)
  have hb : QCong (χ * Z) (1 + p * (6 * q2 - 3 / 2 * q3) + (p : ℚ) ^ 2 * (15 * q2 ^ 2 - 9 * q2 *
      q3 + 15 / 8 * q3 ^ 2)) p 3 :=
    qcT hp (qcE hp (by dsimp [Z]; ring)) (qY hp (qc2M hp (pSb hp (pMl hp (pNo hp 6) hq2) hq3)
      (by simpa using pqm (pNo hp 15) (pNo hp 6) (p1 hp)) (pMl hp (pNg (pF1 hp hp3 2 288 rfl)) hq3)
        (pMl hp (pFo hp hp3 3 8 72 rfl) hq32)
      ha (wz_n3_inv3 hp hp3)))
  have hf : QCong (-(9 / 2) * (1 / 3 - 5 / 9 * (1 + (p : ℚ) * q3)⁻¹))
      (1 + p * (-(5 / 2) * q3) + (p : ℚ) ^ 2 * (5 / 2 * q3 ^ 2)) p 3 :=
    qY hp (qcL hp (pNg (pFo hp hp3 9 2 288 rfl)) (qcB hp (qcR hp _) (qcL hp (pFo hp hp3 5 9 64 rfl)
      hi3)))
  exact qcT hp (qcA hp hTm hTpm) (qcT hp (qcE hp (by
      linear_combination -(1 / 3 - 5 / 9 * (1 + (p : ℚ) * q3)⁻¹) * Z * hχ2)) (qY hp (qcL hp (pMl
    hp hχp (pNg (pFo hp hp3 2 9 64 rfl))) (qc2M hp (pMl hp (pNg (pFo hp hp3 5 2 288 rfl)) hq3) (pMl
      hp (pFo hp hp3 5 2 288 rfl) hq32) (pSb
      hp (pMl hp (pNo hp 6) hq2) (pMl hp (pFo hp hp3 3 2 288 rfl) hq3)) (pqm (pNo hp 15) (pNo hp 9)
        (pFo hp hp3 15 8 72 rfl)) hf hb))))

private lemma wzA_mod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    QCong (wzA p) (-(2 / 9 : ℚ) * (legendreSym 3 (p : ℤ) : ℚ) +
      (35 / 54 : ℚ) * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 := by
  have hp3 : 3 < p := by omega
  set m := (p - 1) / 2; have h2m := odd_half hp hp3
  set χ := (legendreSym 3 (p : ℤ) : ℚ); set q2 := fq p 2; set q3 := fq p 3
  have hχp := legendreSym_three_pint hp; have hχ2 := ls3S hp hp3
  have hq2 := fq2P hp hp3; have hq3 := fq3P hp hp3
  let g (j : ℕ) := -2 * (wzF0 p j * wzL0 p j)
  have hsing := wzA_sing_mod_p3 hp hp5
  have dj {s t : Finset ℕ} (h : ∀ x ∈ s, x ∉ t) : Disjoint s t := disjoint_left.mpr h
  have hpart : wzA p = (g m + g (p + m)) +
      ∑ k ∈ Icc 1 m, ((g (m - k) + g (p + m - k)) + (g (m + k) + g (p + m + k))) := by
    change -2 * ∑ j ∈ range (2 * p), _ = _; rw [mul_sum]; change ∑ j ∈ range (2 * p), g j = _
    rw [show range (2 * p) = insert m (insert (p + m) ((Icc (m - m) (m - 1) ∪ Icc (m + 1) (m + m)) ∪
        (Icc (p + m - m) (p + m - 1) ∪ Icc (p + m + 1) (p + m + m)))) by
        ext j; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega,
      sum_insert (by simp only [mem_insert, mem_union, mem_Icc]; omega),
      sum_insert (by simp only [mem_union, mem_Icc]; omega),
      sum_union (dj fun _ a b => by simp only [mem_union, mem_Icc] at a b; omega),
      sum_union (dj fun _ a b => by simp only [mem_Icc] at a b; omega),
      sum_union (dj fun _ a b => by simp only [mem_Icc] at a b; omega),
      sum_Icc_rev g m m le_rfl, sum_Icc_sh g m m, sum_Icc_rev g (p + m) m (by omega),
      sum_Icc_sh g (p + m) m]; simp only [sum_add_distrib]; ring
  have hreg := qcT hp (qcSm hp (Icc 1 m) _ _ fun k hk => wzA_reg_term hp hp5 hk)
    (qcE hp (show _ = χ * (2 / 9 * p * (cycU1 p - 4 * cycV1 p) + (p : ℚ) ^ 2 * (4 / 3 * q2 * (cycU1
        p - 4 * cycV1 p) - 7 / 18 * q3 * cycU1 p + 55 / 18 * q3 * cycV1 p - 8 / 9 * (cycUH2 p - 4 *
          cycVH2 p) + 10 / 9 * (cycNm3 p - 4 * cycNi3 p) + 13 / 18 * (cycU2 p + cycV2 p))) by
      unfold cycU1 cycV1 cycU2 cycV2 cycUH2 cycVH2 cycNm3 cycNi3
      simp only [m, sub_eq_add_neg, mul_add, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring))
  have d4 {e u v x y} (hu : QCong u x p e) (hv : QCong v y p e) := qcB hp hu (qcL hp (pNo hp 4) hv)
  have hsub := qcL hp hχp (qcA hp (qcL hp (pFo hp hp3 2 9 64 rfl) (qcMp (d4 (cycU1_mod_p2 hp hp3)
    (cycV1_mod_p2
    hp hp3)))) (qcMp2 (qcA hp (qcA hp (qcB hp (qcA hp (qcB hp (qcL hp (pMl hp (pFo hp hp3 4 3 192
      rfl) hq2) (d4
      (cycU1_mod_p hp hp3) (cycV1_mod_p hp hp3))) (qcL hp (pMl hp (pFo hp hp3 7 18 32 rfl) hq3)
        (cycU1_mod_p hp
      hp3))) (qcL hp (pMl hp (pFo hp hp3 55 18 32 rfl) hq3) (cycV1_mod_p hp hp3))) (qcL hp (pFo hp
        hp3 8 9 64 rfl) (d4
      (cycUH2_mod_p hp hp3) (cycVH2_mod_p hp hp3)))) (qcL hp (pFo hp hp3 10 9 64 rfl) (d4
        (cycNm3_mod_p hp hp3)
      (cycNi3_mod_p hp hp3)))) (qcL hp (pFo hp hp3 13 18 32 rfl) (cycU2_add_cycV2_mod_p hp hp3)))))
  rw [hpart]; refine qcT hp (qcA hp hsing (qcT hp hreg (qcT hp (qcE hp (by ring)) hsub))) (qcE hp
    ?_)
  dsimp only [q2, q3, χ] at hχ2 ⊢
  linear_combination 35 / 54 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) * hχ2

private theorem sumS_prime_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (S p) ((5 / 12 : ℚ) * (p : ℚ) ^ 2 *
      (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 := by
  rcases eq_or_ne p 5 with rfl | hp5
  · exact sumS_five
  · have : p ≠ 4 := by rintro rfl; exact Nat.not_prime_mul one_lt_two.ne' one_lt_two.ne' hp
    rw [sumS_eq_wz p hp.pos]; exact qY hp (qcA hp (qcL hp (pFo hp hp3 2 9 64 rfl) (sumV6_mod_p3 hp
      hp3)) (wzA_mod_p3 hp (by omega)))

private theorem termA_prime_mod_p3 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong (a p : ℚ) ((5 / 12 : ℚ) * (p : ℚ) ^ 2 *
      (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 := by
  rw [show (a p : ℚ) = 48 ^ (p - 1) * S p by
    rw [a, S, Nat.cast_sum, mul_sum]; refine sum_congr rfl fun k hk => ?_
    rw [show (48 : ℚ) ^ (p - 1) = 48 ^ (p - 1 - k) * 48 ^ k by
      rw [← pow_add, Nat.sub_add_cancel (by have := mem_range.mp hk; omega)]]
    push_cast; field_simp]
  refine qcT hp (qcL hp (pPw hp (pNo hp 48) (p - 1)) (sumS_prime_mod_p3 hp hp3)) ?_
  have h48 : QCong ((48 : ℚ) ^ (p - 1)) 1 p 1 :=
    qcP.mpr ⟨fq p 48, fq48P hp hp3, by
      rw [show (48 : ℚ) ^ (p - 1) = _ from pow_pred_eq_fq hp 48]; ring⟩
  exact qR hp (qcRt hp (pMl hp (pFo hp hp3 5 12 48 rfl)
    (bernoulli_third_pint hp hp3)) (qcMp2 h48))

/-! ### Section 5: Order-1 Zeilberger evaluations and `p`-adic linear independence -/

private def PUn (p : ℕ) (x : ℚ) : Prop := x ≠ 0 ∧ PInt p x ∧ PInt p x⁻¹
private lemma pu1 {p : ℕ} (hp : p.Prime) : PUn p 1 := ⟨one_ne_zero, p1 hp, by simpa using p1 hp⟩
private lemma puNg {p : ℕ} {x : ℚ} (hx : PUn p x) : PUn p (-x) :=
  ⟨neg_ne_zero.mpr hx.1, pNg hx.2.1, by rw [inv_neg]; exact pNg hx.2.2⟩
private lemma puI {p : ℕ} {x : ℚ} (hx : PUn p x) : PUn p x⁻¹ :=
  ⟨inv_ne_zero hx.1, hx.2.2, by rw [inv_inv]; exact hx.2.1⟩
private lemma puM {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PUn p x) (hy : PUn p y) : PUn p (x * y) :=
  ⟨mul_ne_zero hx.1 hy.1, pMl hp hx.2.1 hy.2.1, by
    rw [mul_inv]; exact pMl hp hx.2.2 hy.2.2⟩
private lemma puDv {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PUn p x) (hy : PUn p y) : PUn p (x / y) := by
  rw [div_eq_mul_inv]; exact puM hp hx (puI hy)
private lemma puP {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PUn p x) (n : ℕ) : PUn p (x ^ n) :=
  ⟨pow_ne_zero n hx.1, pPw hp hx.2.1 n, by rw [← inv_pow]; exact pPw hp hx.2.2 n⟩
private lemma puZ {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) :
    PUn p (m : ℚ) := ⟨v_ne_zero hm, pZ hp m, pIv hm⟩
private lemma puN {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : ¬ p ∣ m) : PUn p (m : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr fun h => hm (h ▸ dvd_zero p), pN hp m, pIn hm⟩
private lemma puPr {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, PUn p (f i)) : PUn p (∏ i ∈ s, f i) :=
  ⟨prod_ne_zero_iff.mpr fun i hi => (hf i hi).1, pPr hp s f fun i hi => (hf i hi).2.1,
   by rw [← prod_inv_distrib]; exact pPr hp s _ fun i hi => (hf i hi).2.2⟩
private lemma qcCu {p e : ℕ} (hp : p.Prime) {u x y : ℚ}
    (hu : PUn p u) (h : QCong (u * x) (u * y) p e) : QCong x y p e := by
  have h1 := qcL hp hu.2.2 h; rwa [← mul_assoc, inv_mul_cancel₀ hu.1, one_mul,
       ← mul_assoc, inv_mul_cancel₀ hu.1, one_mul] at h1
private lemma qcI {p K : ℕ} (hp : p.Prime) {a b : ℚ} (ha : PUn p a) (hb : PUn p b)
    (h : QCong a b p K) : QCong a⁻¹ b⁻¹ p K :=
  qcCu hp (puM hp ha hb) (by
    rw [mul_right_comm, mul_inv_cancel₀ ha.1, one_mul, mul_inv_cancel_right₀ hb.1]; exact qcS h)
private lemma qcNt {p k : ℕ} (hp : p.Prime) : QCong (k : ℚ) 0 p 1 ↔ p ∣ k :=
  ⟨fun ⟨u, v, hv, he⟩ => by
    rw [sub_zero, pow_one] at he
    have hq : (k : ℚ) * v = p * u := by have := v_ne_zero hv; field_simp at he; linarith
    exact Int.natCast_dvd_natCast.mp (((iPr hp).dvd_or_dvd ⟨u, by exact_mod_cast hq⟩).resolve_right
      hv),
   fun ⟨q, hq⟩ => ⟨q, 1, ndS (by have := hp.one_lt; omega) (by have := hp.one_lt; omega),
     by rw [hq]; push_cast; ring⟩⟩
private lemma qcRd {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (hr : redQ p x = 0) :
    QCong x 0 p 1 := by
  have : Fact p.Prime := ⟨hp⟩; rcases hx with ⟨a, b, hb, hab⟩; rw [redQ_eq_of_div hp hb hab] at hr
  have hbz : (b : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ((div_eq_zero_iff.mp hr).resolve_right hbz)
    with ⟨q, rfl⟩
  exact ⟨q, b, hb, by rw [hab, pow_one]; push_cast; ring⟩
private lemma nd48 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ¬(p : ℤ) ∣ 48 := by
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  exact show ¬(p : ℤ) ∣ 2 * (2 * (2 * (2 * 3))) from
    ndM hp h2 (ndM hp h2 (ndM hp h2 (ndM hp h2 (ndS (by omega) (by omega)))))
private lemma puQ {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hy : PUn p y) (h : QCong x y p 1) : PUn p x := by
  rcases qcP.mp h with ⟨w, hw, hxy⟩; rw [pow_one] at hxy
  have hwu : PInt p (w * y⁻¹) := pMl hp hw hy.2.2
  have hxeq : x = y * (1 + (p : ℚ) * (w * y⁻¹)) := by
    have hy0 := hy.1; have : x = y + (p : ℚ) * w := by linarith
    rw [this]; field_simp
  have h1nz : (1 : ℚ) + (p : ℚ) * (w * y⁻¹) ≠ 0 := by
    intro h0; rcases hwu with ⟨a, b, hb, hab⟩; have hb0 := v_ne_zero hb; rw [hab] at h0
    have hq : (b : ℚ) = (p : ℚ) * (-a) := by field_simp at h0; linarith
    exact hb ⟨-a, by exact_mod_cast hq⟩
  refine ⟨by rw [hxeq]; exact mul_ne_zero hy.1 h1nz, pQc hp hy.2.1 h, ?_⟩
  rw [hxeq, mul_inv]; exact pMl hp hy.2.2 (pQc hp
    (pSb hp (p1 hp) (pMl hp (pN hp p) hwu)) (qcong_inv_one_add_p hp hwu))
private lemma nfP {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ e m : ℕ, ¬ p ∣ m ∧ n = p ^ e * m := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn; by_cases hd : p ∣ n
    · rcases hd with ⟨k, rfl⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hn
      rcases ih k (lt_mul_of_one_lt_left hk0 hp.one_lt) hk0 with ⟨e, m, hm, rfl⟩
      exact ⟨e + 1, m, hm, by rw [pow_succ']; ring⟩
    · exact ⟨0, n, hd, by simp⟩
private lemma pfU {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (hne : x ≠ 0) :
    ∃ (e : ℕ) (u : ℚ), PUn p u ∧ x = (p : ℚ) ^ e * u := by
  rcases hx with ⟨a, b, hb, rfl⟩; have ha : a ≠ 0 := fun h => hne (by simp [h])
  rcases nfP hp a.natAbs (Int.natAbs_pos.mpr ha) with ⟨e, m, hm, habs⟩
  have hm' : ¬ (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  have hu := puDv hp (puZ hp hm') (puZ hp hb); rcases Int.natAbs_eq a with h1 | h1
  · exact ⟨e, (m : ℚ) / (b : ℚ), hu, by rw [h1, habs]; push_cast; ring⟩
  · exact ⟨e, -((m : ℚ) / (b : ℚ)), puNg hu, by rw [h1, habs]; push_cast; ring⟩
private lemma pnVp {p R : ℕ} (hp : p.Prime) (N : ℕ) (f : ℕ → ℕ)
    (hpos : ∀ j < N, 0 < f j) (hbd : ∀ j < N, f j < p ^ (R + 1)) :
    ∃ u : ℚ, PUn p u ∧ (∏ j ∈ range N, (f j : ℚ)) =
      (p : ℚ) ^ (∑ s ∈ Icc 1 R, ((range N).filter fun j => p ^ s ∣ f j).card) * u := by
  induction N with
  | zero =>
    refine ⟨1, pu1 hp, ?_⟩
    have hz : ∑ s ∈ Icc 1 R, ((range 0).filter fun j => p ^ s ∣ f j).card = 0 :=
      sum_eq_zero fun _ _ => rfl
    rw [hz]; simp
  | succ N ih =>
    rcases ih (fun j hj => hpos j (by omega)) (fun j hj => hbd j (by omega)) with ⟨u, hu, hpr⟩
    rcases nfP hp (f N) (hpos N (by omega)) with ⟨e, m, hm, hfm⟩
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by
      have := hpos N (by omega); rw [h, mul_zero] at hfm; omega
    have heR : e ≤ R := by
      by_contra hlt
      have h1 := Nat.pow_le_pow_right hp.pos (show R + 1 ≤ e by omega)
      have h2 : p ^ e ≤ f N := hfm ▸ Nat.le_mul_of_pos_right _ hm0; have := hbd N (by omega); omega
    have hdvd : ∀ s, p ^ s ∣ f N ↔ s ≤ e := fun s => by
      rw [hfm]; constructor
      · intro h; by_contra hlt
        have hs : p ^ s = p ^ e * p ^ (s - e) := by rw [← pow_add]; congr 1; omega
        rw [hs] at h; have h1 : p ^ (s - e) ∣ m :=
          (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).mp h
        exact hm (dvd_trans (dvd_pow_self p (by omega)) h1)
      · intro h; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p h) m
    have hsum : ∑ s ∈ Icc 1 R, ((range (N + 1)).filter fun j => p ^ s ∣ f j).card =
        (∑ s ∈ Icc 1 R, ((range N).filter fun j => p ^ s ∣ f j).card) + e := by
      have h1 : ∀ s ∈ Icc 1 R, ((range (N + 1)).filter fun j => p ^ s ∣ f j).card =
          ((range N).filter fun j => p ^ s ∣ f j).card + if s ≤ e then 1 else 0 := by
        intro s _; rw [range_add_one, filter_insert]; by_cases h : p ^ s ∣ f N
        · rw [if_pos h, if_pos ((hdvd s).mp h), card_insert_of_notMem (by simp)]
        · rw [if_neg h, if_neg (mt (hdvd s).mpr h), add_zero]
      rw [sum_congr rfl h1, sum_add_distrib]; congr 1
      have hfilt : ((Icc 1 R).filter fun s => s ≤ e) = Icc 1 e := by
        ext s; simp only [mem_filter, mem_Icc]; omega
      rw [← sum_filter, hfilt, sum_const, Nat.card_Icc]; simp
    refine ⟨u * (m : ℚ), puM hp hu (puN hp hm), ?_⟩
    rw [prod_range_succ, hpr, hfm, hsum, pow_add]; push_cast; ring
private def pch (a : ℚ) (k : ℕ) : ℚ := ∏ j ∈ range k, (a + (j : ℚ))
private lemma pcS (a : ℚ) (k : ℕ) : pch a (k + 1) = pch a k * (a + (k : ℚ)) := prod_range_succ _ k
private lemma pcSL (a : ℚ) (k : ℕ) : pch a (k + 1) = a * pch (a + 1) k := by
  rw [pch, pch, prod_range_succ', Nat.cast_zero, add_zero, mul_comm]; congr 1
  exact prod_congr rfl fun j _ => by push_cast; ring
private lemma pc1 (k : ℕ) : pch 1 k = (k.factorial : ℚ) := by
  induction k with
  | zero => simp [pch]
  | succ k ih => rw [pcS, ih, Nat.factorial_succ]; push_cast; ring
private lemma pcQ (k : ℕ) : pch (1 / 4) k * pch (3 / 4) k * (64 : ℚ) ^ k =
      ((4 * k).choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) * (k.factorial : ℚ) ^ 2 := by
    have h2 : pch (1 / 4) k * pch (3 / 4) k * (64 : ℚ) ^ k * ((2 * k).factorial : ℚ) =
        ((4 * k).factorial : ℚ) := by
      induction k with
      | zero => simp [pch]
      | succ k ih =>
        rw [pcS, pcS, pow_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ,
            show 4 * (k + 1) = (((4 * k + 1) + 1) + 1) + 1 by omega,
            Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; linear_combination (4 * (k : ℚ) + 1) * (4 * (k : ℚ) + 2) *
          (4 * (k : ℚ) + 3) * (4 * (k : ℚ) + 4) * ih
    have hc : ∀ m : ℕ, ((2 * m).choose m : ℚ) * (m.factorial : ℚ) ^ 2 =
        ((2 * m).factorial : ℚ) := by
      intro m; have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at h
      exact_mod_cast (show (2 * m).choose m * (m.factorial ^ 2) = (2 * m).factorial by
        simpa [sq, mul_assoc] using h)
    have hc4 := hc (2 * k); rw [show 2 * (2 * k) = 4 * k by omega] at hc4
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)) :
      ((2 * k).factorial : ℚ) ≠ 0)
    linear_combination h2 - hc4 - ((4 * k).choose (2 * k) : ℚ) * ((2 * k).factorial : ℚ) * hc k
private def uTm (y : ℚ) (k : ℕ) : ℚ :=
  pch ((1 - y) / 4) k * pch ((3 - y) / 4) k / (pch (1 - y) k * pch 1 k) * (4 / 3 : ℚ) ^ k
private def fTm (y : ℚ) (k : ℕ) : ℚ := 2 * (y - (k : ℚ)) / (y + 2 * (k : ℚ) + 1) * uTm y k
private lemma uTerm_zero_val (k : ℕ) :
    uTm 0 k = ((4 * k).choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ) / (48 : ℚ) ^ k := by
  have hfnz : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _); unfold uTm
  have h64 : (64 : ℚ) ^ k ≠ 0 := by positivity
  have h64 : (48 : ℚ) ^ k * (4 : ℚ) ^ k = (64 : ℚ) ^ k * (3 : ℚ) ^ k := by
    rw [← mul_pow, ← mul_pow]; norm_num
  have : (3 : ℚ) ^ k ≠ 0 := by positivity
  have : (48 : ℚ) ^ k ≠ 0 := by positivity
  rw [sub_zero, sub_zero, pc1, div_pow]; field_simp; linear_combination (3 : ℚ) ^ k * pcQ k +
    pch (1 / 4) k * pch (3 / 4) k * h64
private lemma uZ0 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (k : ℕ) : PInt p (uTm 0 k) := by
  rw [uTerm_zero_val, div_eq_mul_inv, ← inv_pow]
  exact pMl hp (pMl hp (pN hp _) (pN hp _)) (pPw hp (pIv (nd48 hp hp3)) k)
private lemma fTerm_zero_val (k : ℕ) : fTm 0 k = -((t k : ℚ) / (48 : ℚ) ^ k) := by
  unfold fTm t; rw [uTerm_zero_val]
  have hc : ((4 * k).choose (2 * k + 1) : ℚ) * (2 * (k : ℚ) + 1) =
      ((4 * k).choose (2 * k) : ℚ) * (2 * (k : ℚ)) := by
    rcases k with _ | m
    · simp
    · have h := Nat.choose_succ_right_eq (4 * (m + 1)) (2 * (m + 1))
      rw [show 4 * (m + 1) - 2 * (m + 1) = 2 * (m + 1) by omega] at h
      exact_mod_cast h
  have : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
  push_cast; field_simp; linear_combination ((2 * k).choose k : ℚ) * hc
private lemma sfZ (m : ℕ) : ∑ k ∈ range m, fTm 0 k = -S m := by
  unfold S; rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => fTerm_zero_val k
private lemma uRc {y : ℚ} {k : ℕ} (h : 1 - y + (k : ℚ) ≠ 0) :
    12 * ((k : ℚ) + 1) * ((k : ℚ) + 1 - y) * uTm y (k + 1) =
      (4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * uTm y k := by
  unfold uTm; rw [pcS, pcS, pcS, pcS, pow_succ]; have : (1 : ℚ) + (k : ℚ) ≠ 0 := by positivity
  by_cases hp1 : pch (1 - y) k = 0
  · simp [hp1]
  · have : pch 1 k ≠ 0 := pc1 k ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp; ring
private lemma uOV (M k : ℕ) (hk : M / 2 < k) : uTm (2 * (M : ℚ) + 1) k = 0 := by
  unfold uTm; rcases Nat.even_or_odd' M with ⟨q, rfl | rfl⟩
  · have h0 : pch ((1 - (2 * ((2 * q : ℕ) : ℚ) + 1)) / 4) k = 0 :=
      prod_eq_zero (i := q) (mem_range.mpr (by omega)) (by push_cast; ring)
    rw [h0]; simp
  · have h0 : pch ((3 - (2 * ((2 * q + 1 : ℕ) : ℚ) + 1)) / 4) k = 0 :=
      prod_eq_zero (i := q) (mem_range.mpr (by omega)) (by push_cast; ring)
    rw [h0]; simp
private lemma wzA1 {M k : ℕ} (hk : k ≤ (M + 1) / 2) :
    let y : ℚ := 2 * M + 1
    let g1 := fun n : ℕ => -6 * n * y / (M + 1 + n) * uTm (y + 2) n
    let g2 := fun n : ℕ => -6 * n * y / (y + 1 - n) * uTm (y + 2) n
    let g3 := fun n : ℕ => -6 * n * y * (M + 2 + n) / (y + 1 - n) * uTm (y + 2) n
    2 * y * fTm (y + 2) k - 3 * (M + 1) * fTm y k = g1 (k + 1) - g1 k ∧
      2 * y * uTm (y + 2) k - (3 * M + 2) * uTm y k = g2 (k + 1) - g2 k ∧
      2 * y * (M + 2 + k) * uTm (y + 2) k -
        (3 * M + 4) * (M + 1 + k) * uTm y k = g3 (k + 1) - g3 k := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · obtain rfl : k = 0 := by omega
    norm_num [fTm, uTm, pch]
  · intro y g1 g2 g3; have hy : y = 2 * M + 1 := rfl
    have hM1 : (1 : ℚ) ≤ M := Nat.one_le_cast.mpr hM
    have hkM : (k : ℚ) ≤ M := Nat.cast_le.mpr (by omega)
    have hp1 : pch ((1 - (y + 2)) / 4) (k + 1) = -(y + 1) / 4 * pch ((3 - y) / 4) k := by
      rw [pcSL]; congr 1 <;> ring
    have hp2 : pch ((3 - (y + 2)) / 4) (k + 1) = (4 * k + 1 - y) / 4 * pch ((1 - y) / 4) k := by
      rw [pcS, mul_comm]; congr 1 <;> ring
    have hp3 : (k - y) * pch (1 - (y + 2)) (k + 1) = (y + 1) * y * pch (1 - y) k := by
      rw [pcSL, show 1 - (y + 2) + 1 = -y by ring]
      have h1 := pcS (-y) k; have h2 := pcSL (-y) k
      rw [show -y + 1 = 1 - y by ring] at h2; linear_combination (y + 1) * (h1 - h2)
    have hynz : y ≠ 0 := by rw [hy]; positivity
    have hy1nz : y + 1 ≠ 0 := by rw [hy]; positivity
    have hpynz : pch (1 - y) k ≠ 0 := prod_ne_zero_iff.mpr fun j hj => by
      have : (j : ℚ) < k := Nat.cast_lt.mpr (mem_range.mp hj); linarith
    have : pch 1 k ≠ 0 := pc1 k ▸ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp3snz : pch (1 - (y + 2)) (k + 1) ≠ 0 := fun h0 =>
      mul_ne_zero (mul_ne_zero hy1nz hynz) hpynz (by rw [h0, mul_zero] at hp3; exact hp3.symm)
    have : pch (1 - (y + 2)) k ≠ 0 := fun h0 => hp3snz (by rw [pcS, h0, zero_mul])
    by_cases h4k : 4 * k = 2 * M + 2
    · have : 1 ≤ k := by omega
      have hMe : (M : ℚ) = 2 * k - 1 := by
        have hq : (M : ℚ) + 1 = 2 * k := by exact_mod_cast (show M + 1 = 2 * k by omega)
        linarith
      have hye : y = 4 * k - 1 := by rw [hy, hMe]; ring
      have hu0 : uTm y k = 0 := uOV M k (by omega)
      have hu2 : uTm (y + 2) (k + 1) = 0 := by
        rw [show y + 2 = 2 * ↑(M + 1) + 1 by rw [hy]; push_cast; ring]
        exact uOV (M + 1) (k + 1) (by omega)
      have : (k : ℚ) ≠ 0 := by positivity
      have : 3 * (k : ℚ) + 1 ≠ 0 := by positivity
      refine ⟨?_, ?_, ?_⟩ <;>
        (dsimp only [g1, g2, g3, fTm]; rw [hu0, hu2]; simp only [hye, hMe, mul_zero, sub_zero,
          show 4 * (k : ℚ) - 1 + 2 + 2 * k + 1 = 2 * (3 * k + 1) by ring,
          show 2 * (k : ℚ) - 1 + 1 + k = 3 * k by ring,
          show 4 * (k : ℚ) - 1 + 1 - k = 3 * k by ring]; field_simp; ring)
    have h4nz : y + 1 - 4 * k ≠ 0 := fun h0 => h4k (by
      exact_mod_cast (show 4 * (k : ℚ) = 2 * M + 2 by linarith))
    have hB : uTm (y + 2) (k + 1) = (4 * k + 1 - y) * (y - k) * uTm y k / (12 * (k + 1) * y) := by
      have hky : (k : ℚ) - y ≠ 0 := by linarith
      unfold uTm; rw [hp1, hp2, show pch (1 - (y + 2)) (k + 1) = (y + 1) * y * pch (1 - y) k / (k -
        y) from (eq_div_iff hky).mpr (by linarith [hp3]), pcS 1 k,
        pow_succ, show (1 : ℚ) + k = k + 1 by ring]; field_simp; ring
    have hA : uTm (y + 2) k = (y + 1 - k) * (y - k) * uTm y k / (y * (y + 1 - 4 * k)) := by
      rw [eq_div_iff (mul_ne_zero hynz h4nz)]
      have hq1 : (y + 1 - 4 * k) * pch ((1 - (y + 2)) / 4) k = (y + 1) * pch ((3 - y) / 4) k := by
        linarith [pcS ((1 - (y + 2)) / 4) k, hp1]
      have hq3 : (y + 1 - k) * (y - k) * pch (1 - (y + 2)) k = (y + 1) * y * pch (1 - y) k := by
        rw [pcS] at hp3; linear_combination hp3
      unfold uTm; rw [show pch ((3 - (y + 2)) / 4) k = pch ((1 - y) / 4) k by congr 1; ring]
      field_simp; linear_combination y * pch ((1 - y) / 4) k * pch (1 - y) k * hq1 -
        pch ((1 - y) / 4) k * pch ((3 - y) / 4) k * hq3
    have hd4 : 2 * (M : ℚ) + 2 - 4 * k ≠ 0 := fun h => h4nz (by linarith)
    have : 2 * (M : ℚ) + 2 - k ≠ 0 := by linarith
    have : 2 * (M : ℚ) + 1 - k ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [g1, g2, g3, fTm]; push_cast; rw [hA, hB]; dsimp only [y]
       simp only [show 2 * (M : ℚ) + 1 + 1 - 4 * k = 2 * M + 2 - 4 * k by ring,
         show 2 * (M : ℚ) + 1 + 1 - k = 2 * M + 2 - k by ring,
         show 2 * (M : ℚ) + 1 + 1 - (k + 1) = 2 * M + 1 - k by ring,
         show 2 * (M : ℚ) + 1 + 2 * k + 1 = 2 * M + 2 * k + 2 by ring,
         show 2 * (M : ℚ) + 1 + 2 + 2 * k + 1 = 2 * M + 2 * k + 4 by ring]
       generalize hD : 2 * (M : ℚ) + 2 - 4 * k = D4, hE : 2 * (M : ℚ) + 2 - k = E1,
         hF : 2 * (M : ℚ) + 1 - k = E2
       have : D4 ≠ 0 := hD ▸ hd4; have : E1 ≠ 0 := by linarith
       have : E2 ≠ 0 := by linarith
       field_simp; subst hD hE hF; ring)
private def sumF (M : ℕ) : ℚ := ∑ k ∈ range (M / 2 + 1), fTm (2 * M + 1) k
private def sumU (M : ℕ) : ℚ := ∑ k ∈ range (M / 2 + 1), uTm (2 * M + 1) k
private def sumW (M : ℕ) : ℚ := ∑ k ∈ range (M / 2 + 1), (M + 1 + k) * uTm (2 * M + 1) k
private lemma wzR {M : ℕ} {a1 a0 : ℚ} {f1 f0 g : ℕ → ℚ} (ha1 : a1 ≠ 0) (hg0 : g 0 = 0)
    (hgN : g ((M + 1) / 2 + 1) = 0) (hf0 : ∀ k, M / 2 < k → f0 k = 0)
    (hst : ∀ k ≤ (M + 1) / 2, a1 * f1 k - a0 * f0 k = g (k + 1) - g k) :
    ∑ k ∈ range ((M + 1) / 2 + 1), f1 k = a0 / a1 * ∑ k ∈ range (M / 2 + 1), f0 k := by
  set N := (M + 1) / 2 + 1; have ht : ∑ k ∈ range N, (a1 * f1 k - a0 * f0 k) = g N - g 0 :=
    (sum_congr rfl fun k hk => hst k (mem_range_succ_iff.mp hk)).trans (sum_range_sub g N)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hgN, hg0, sub_zero,
    ← sum_subset (range_mono (show M / 2 + 1 ≤ N by omega))
      (fun k _ hk => hf0 k (by rw [mem_range] at hk; omega))] at ht
  apply mul_left_cancel₀ ha1; field_simp; linarith
private lemma sumF_eq (M : ℕ) : sumF M = (3 : ℚ) ^ M / (2 * M).choose M := by
  induction M with
  | zero => norm_num [sumF, fTm, uTm, pch]
  | succ M ih =>
    have hy : 2 * ((M + 1 : ℕ) : ℚ) + 1 = 2 * M + 1 + 2 := by push_cast; ring
    have hr := wzR (M := M) (a1 := 2 * (2 * (M : ℚ) + 1)) (a0 := 3 * (M + 1))
      (g := fun n : ℕ => -6 * n * (2 * M + 1) / (M + 1 + n) * uTm (2 * M + 1 + 2) n)
      (by positivity) (by simp) (by rw [← hy, uOV (M + 1) ((M + 1) / 2 + 1) (by omega), mul_zero])
      (fun k hk => by simp [fTm, uOV M k hk]) (fun k hk => (wzA1 hk).1)
    change sumF (M + 1) = _
    unfold sumF at ih ⊢; simp only [hy]; rw [hr, ih, pow_succ]
    have : ((2 * M).choose M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have : ((2 * (M + 1)).choose (M + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp; linear_combination choose_step_two M
private lemma sumU_eq (M : ℕ) : sumU M = (3 / 4 : ℚ) ^ M * pch (2 / 3) M / pch (1 / 2) M := by
  induction M with
  | zero => norm_num [sumU, uTm, pch]
  | succ M ih =>
    have hy : 2 * ((M + 1 : ℕ) : ℚ) + 1 = 2 * M + 1 + 2 := by push_cast; ring
    have hr := wzR (M := M) (a1 := 2 * (2 * (M : ℚ) + 1)) (a0 := 3 * M + 2)
      (g := fun n : ℕ => -6 * n * (2 * M + 1) / (2 * M + 1 + 1 - n) * uTm (2 * M + 1 + 2) n)
      (by positivity) (by simp) (by rw [← hy, uOV (M + 1) ((M + 1) / 2 + 1) (by omega), mul_zero])
      (uOV M) (fun k hk => (wzA1 hk).2.1)
    unfold sumU at ih ⊢; simp only [hy]; rw [hr, ih, pow_succ, pcS, pcS]
    have : pch (1 / 2) M ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by positivity
    field_simp; ring
private lemma sumW_eq (M : ℕ) :
    sumW M = 3 * (3 / 4 : ℚ) ^ M * pch (1 / 3) (M + 1) / pch (1 / 2) M := by
  induction M with
  | zero => norm_num [sumW, uTm, pch]
  | succ M ih =>
    have hy : 2 * ((M + 1 : ℕ) : ℚ) + 1 = 2 * M + 1 + 2 := by push_cast; ring
    have hr := wzR (M := M) (a1 := 2 * (2 * (M : ℚ) + 1)) (a0 := 3 * M + 4)
      (f1 := fun k => ((M : ℚ) + 2 + k) * uTm (2 * M + 1 + 2) k)
      (f0 := fun k => ((M : ℚ) + 1 + k) * uTm (2 * M + 1) k)
      (g := fun n : ℕ => -6 * n * (2 * M + 1) * (M + 2 + n) / (2 * M + 1 + 1 - n) * uTm (2 * M + 1 +
        2) n)
      (by positivity) (by simp) (by rw [← hy, uOV (M + 1) ((M + 1) / 2 + 1) (by omega), mul_zero])
      (fun k hk => by simp [uOV M k hk])
      (fun k hk => by simpa only [mul_assoc] using (wzA1 hk).2.2)
    unfold sumW at ih ⊢
    rw [show ∑ k ∈ range ((M + 1) / 2 + 1), (↑(M + 1) + 1 + (k : ℚ)) * uTm (2 * ↑(M + 1) + 1) k =
      ∑ k ∈ range ((M + 1) / 2 + 1), ((M : ℚ) + 2 + k) * uTm (2 * M + 1 + 2) k from
        sum_congr rfl fun k _ => by rw [hy]; push_cast; ring,
      hr, ih, pow_succ, pcS (1 / 3) (M + 1), pcS (1 / 2) M]
    have : pch (1 / 2) M ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by positivity
    push_cast; field_simp; ring
private lemma pcL (d b : ℚ) (k : ℕ) (f : ℕ → ℚ) (hf : ∀ j < k, b + j = d * f j) :
    pch b k = d ^ k * ∏ j ∈ range k, f j := by
  rw [pch, show d ^ k = ∏ _ ∈ range k, d by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun j hj => hf j (mem_range.mp hj)
private lemma uTerm_odd_pint {p c r M k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hc : c = 1 ∨ (c = 3 ∧ p % 3 = 1)) (hr : 1 ≤ r) (hM : 2 * M + 1 = c * p ^ r)
    (hk : k ≤ M / 2) : PInt p (uTm (2 * M + 1) k) := by
  have hc3 : c ≤ 3 := by rcases hc with rfl | ⟨rfl, _⟩ <;> omega
  have hpr0 : 0 < p ^ r := Nat.pow_pos hp.pos; set yN := c * p ^ r
  have : c * p ^ r ≤ 3 * p ^ r := Nat.mul_le_mul_right _ hc3
  have : yN < p ^ (r + 1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) hpr0
  have : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  rcases pnVp (R := r) hp k (fun j => yN - (4 * j + 1)) (fun _ _ => by omega)
    (fun _ _ => by omega) with ⟨u1, hu1, hp1⟩
  rcases pnVp (R := r) hp k (fun j => yN - (4 * j + 3)) (fun _ _ => by omega)
    (fun _ _ => by omega) with ⟨u2, hu2, hp2⟩
  rcases pnVp (R := r) hp k (fun j => yN - (j + 1)) (fun _ _ => by omega)
    (fun _ _ => by omega) with ⟨u3, hu3, hp3'⟩
  rcases pnVp (R := r) hp k (fun j => j + 1) (fun _ _ => by omega)
    (fun _ _ => by omega) with ⟨u4, hu4, hp4⟩
  set cf := fun s (f : ℕ → ℕ) => ((range k).filter fun j => p ^ s ∣ f j).card
  have hle : ∑ s ∈ Icc 1 r, cf s (fun j => yN - (j + 1)) + ∑ s ∈ Icc 1 r, cf s (· + 1) ≤
      ∑ s ∈ Icc 1 r, cf s (fun j => yN - (4 * j + 1)) +
        ∑ s ∈ Icc 1 r, cf s (fun j => yN - (4 * j + 3)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; refine sum_le_sum fun s hs => ?_
    rw [mem_Icc] at hs; set D := p ^ s; have hD0 : 0 < D := Nat.pow_pos hp.pos
    have hfl : ∀ a b, (∀ j < k, a * j + b < yN) →
        cf s (fun j => yN - (a * j + b)) = cf s (fun j => a * j + b) := fun a b hb =>
      congr_arg card (Finset.filter_congr fun j hj => by
        have hps : D ∣ yN := dvd_mul_of_dvd_right (Nat.pow_dvd_pow p hs.2) c; exact ⟨fun h => by
          have := Nat.dvd_sub hps h; rwa [Nat.sub_sub_self (hb j (mem_range.mp hj)).le] at this,
          Nat.dvd_sub hps⟩)
    rw [show (fun j => yN - (j + 1)) = (fun j => yN - (1 * j + 1)) by simp only [one_mul],
      hfl 1 1 (fun _ _ => by omega), hfl 4 1 (fun _ _ => by omega), hfl 4 3 (fun _ _ => by omega)]
    simp only [one_mul]; by_cases hsr : s = r
    · subst hsr; rw [show cf s (· + 1) = 0 from card_eq_zero.mpr (filter_eq_empty_iff.mpr
        fun j hj h => by
          have := Nat.le_of_dvd (Nat.succ_pos j) h; rw [mem_range] at hj; dsimp [D] at this; omega),
          add_zero]
      exact Nat.zero_le _
    · have hDo : Odd D := (hp.odd_of_ne_two (by omega)).pow
      have hcnt : ∀ n, ((Icc 1 n).filter (D ∣ ·)).card = n / D := fun n => by
        rw [← card_range (n / D)]; refine (card_bij (fun q _ => D * (q + 1))
          (fun q hq => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hD0 (by omega),
            (Nat.mul_le_mul_left D (by rw [mem_range] at hq; omega)).trans (Nat.mul_div_le n D)⟩,
            dvd_mul_right _ _⟩)
          (fun _ _ _ _ h => by have := Nat.eq_of_mul_eq_mul_left hD0 h; omega)
          (fun m hm => ?_)).symm
        rcases mem_filter.mp hm with ⟨hm1, q, rfl⟩; rw [mem_Icc] at hm1
        have : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hm1
        exact ⟨q - 1, mem_range.mpr (Nat.sub_lt_left_of_lt_add this (by
          have : q ≤ n / D := (Nat.le_div_iff_mul_le hD0).mpr (by linarith [hm1.2]); omega)), by
            congr 1; omega⟩
      have hc0 : cf s (· + 1) = k / D := by
        rw [← hcnt k]; exact card_bij (fun j _ => j + 1)
          (fun j hj => by simp only [mem_filter, mem_range, mem_Icc] at hj ⊢; exact ⟨by omega,
            hj.2⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => by
            simp only [mem_filter, mem_Icc] at hm
            exact ⟨m - 1, mem_filter.mpr ⟨mem_range.mpr (by omega),
              by have := hm.2; rwa [← Nat.sub_add_cancel hm.1.1] at this⟩, by omega⟩)
      set S := (Icc 1 (4 * k)).filter (D ∣ ·)
      have hev : (S.filter (· % 2 = 0)).card = 2 * k / D := by
        rw [← hcnt (2 * k)]; exact card_bij (fun m _ => m / 2) (fun m hm => by
            simp only [S, mem_filter, mem_Icc] at hm ⊢
            exact ⟨by omega, hDo.coprime_two_right.dvd_of_dvd_mul_left
              (by rw [show 2 * (m / 2) = m by omega]; exact hm.1.2)⟩)
          (fun _ ha _ hb _ => by simp only [S, mem_filter] at ha hb; omega)
          (fun m hm => by
            simp only [mem_filter, mem_Icc] at hm
            exact ⟨2 * m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),
              dvd_mul_of_dvd_right hm.2 2⟩, by omega⟩, by omega⟩)
      have hb1 : ∀ r0, r0 = 1 ∨ r0 = 3 → cf s (fun j => 4 * j + r0) = (S.filter (· % 4 = r0)).card
        :=
        fun r0 hr0 => card_bij (fun j _ => 4 * j + r0)
          (fun j hj => by simp only [S, mem_filter, mem_range, mem_Icc] at hj ⊢; exact ⟨⟨by omega,
            hj.2⟩, by omega⟩)
          (fun _ _ _ _ _ => by omega) (fun m hm => by
            simp only [S, mem_filter, mem_Icc] at hm
            exact ⟨m / 4, mem_filter.mpr ⟨mem_range.mpr (by omega),
              by have := hm.1.2; rwa [← show 4 * (m / 4) + r0 = m by omega] at this⟩, by omega⟩)
      have hpart : S = (S.filter (· % 4 = 1) ∪ S.filter (· % 4 = 3)) ∪ S.filter (· % 2 = 0) := by
        ext m; simp only [mem_union, mem_filter]; refine ⟨fun h => ?_, by tauto⟩
        rcases (show m % 4 = 1 ∨ m % 4 = 3 ∨ m % 2 = 0 by omega) with g | g | g <;> tauto
      have htot := hcnt (4 * k); change S.card = _ at htot
      rw [hpart, card_union_of_disjoint (disjoint_left.mpr fun _ a b => by
          simp only [mem_union, mem_filter] at a b; omega),
        card_union_of_disjoint (disjoint_left.mpr fun _ a b => by
          simp only [mem_filter] at a b; omega),
        ← hb1 1 (Or.inl rfl), ← hb1 3 (Or.inr rfl), hev] at htot
      have hd : ∀ n, 2 * (n / D) ≤ 2 * n / D := fun n => (Nat.le_div_iff_mul_le hD0).mpr
        (by linarith [Nat.div_mul_le_self n D])
      have := hd k; have := hd (2 * k); rw [show 2 * (2 * k) = 4 * k by ring] at this; omega
  unfold uTm; rw [show (2 : ℚ) * M + 1 = yN by exact_mod_cast hM,
    pcL (-1 / 4) _ k (fun j => ((yN - (4 * j + 1) : ℕ) : ℚ)) (fun j hj => by
      rw [Nat.cast_sub (by omega)]; push_cast; ring),
    pcL (-1 / 4) _ k (fun j => ((yN - (4 * j + 3) : ℕ) : ℚ)) (fun j hj => by
      rw [Nat.cast_sub (by omega)]; push_cast; ring),
    pcL (-1) _ k (fun j => ((yN - (j + 1) : ℕ) : ℚ)) (fun j hj => by
      rw [Nat.cast_sub (by omega)]; push_cast; ring),
    show pch 1 k = ∏ j ∈ range k, ((j + 1 : ℕ) : ℚ) from prod_congr rfl fun _ _ => by
      push_cast; ring,
    hp1, hp2, hp3', hp4]
  set e1 := ∑ s ∈ Icc 1 r, cf s (fun j => yN - (4 * j + 1))
  set e2 := ∑ s ∈ Icc 1 r, cf s (fun j => yN - (4 * j + 3))
  set e3 := ∑ s ∈ Icc 1 r, cf s (fun j => yN - (j + 1)); set e4 := ∑ s ∈ Icc 1 r, cf s (· + 1)
  have hpe : (p : ℚ) ^ e1 * p ^ e2 = p ^ (e1 + e2 - (e3 + e4)) * (p ^ e3 * p ^ e4) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hle]
  have hm1 : (-1 : ℚ) ^ k * (-1) ^ k = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨k, by omega⟩
  rw [show (-1 / 4 : ℚ) ^ k * (p ^ e1 * u1) * ((-1 / 4) ^ k * (p ^ e2 * u2)) /
      ((-1) ^ k * (p ^ e3 * u3) * (p ^ e4 * u4)) * (4 / 3) ^ k =
      p ^ (e1 + e2 - (e3 + e4)) * (u1 * u2 * u3⁻¹ * u4⁻¹ * (-1 / 12) ^ k) by
    have := hu3.1; have := hu4.1; have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [div_pow, div_pow, show (-1 / 12 : ℚ) ^ k = (-1) ^ k / (4 ^ k * 3 ^ k) by
      rw [div_pow, ← mul_pow]; norm_num]; field_simp
    linear_combination u1 * u2 * hpe]
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  exact pMl hp (pPw hp (pN hp p) _)
    (pMl hp (pMl hp (pMl hp (pMl hp hu1.2.1 hu2.2.1) hu3.2.2) hu4.2.2) (pPw hp (pDv hp (pZ hp (-1))
        (ndM hp h2 (ndM hp h2 (ndS (m := 3) (by omega) (by omega))))) k))
private lemma sumUW_val {p c r M : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hc : c = 1 ∨ (c = 3 ∧ p % 3 = 1)) (_hr : 1 ≤ r) (hM : 2 * M + 1 = c * p ^ r) :
    (p % 3 = 1 → (∃ uU, PUn p uU ∧ sumU M = uU) ∧ (∃ uW, PUn p uW ∧ sumW M = p ^ r * uW)) ∧
    (p % 3 = 2 → c = 1 → (∃ uU, PUn p uU ∧ sumU M = p ^ ((r + 1) / 2) * uU) ∧
      (∃ uW, PUn p uW ∧ sumW M = p ^ (r / 2) * uW)) := by
  have hpr0 : 0 < p ^ r := Nat.pow_pos hp.pos; have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hco : Odd c := ⟨c / 2, by rcases hc with rfl | ⟨rfl, _⟩ <;> rfl⟩
  have hbd : ∀ a ≤ 2, ∀ j < M + 1, 3 * j + a < p ^ (r + 1) := fun a _ j _ => by
    rw [pow_succ']; rcases hpo with ⟨_, _⟩; rcases hc with rfl | ⟨rfl, _⟩
    · linarith [Nat.mul_le_mul_right (p ^ r) (show 5 ≤ p by omega)]
    · linarith [Nat.mul_le_mul_right (p ^ r) (show 7 ≤ p by omega)]
  rcases pnVp (R := r) hp M (fun j => 2 * j + 1) (fun _ _ => by omega)
    (fun j hj => lt_of_le_of_lt (by omega) (hbd 1 (by omega) j (by omega))) with ⟨u0, hu0, hp0⟩
  rcases pnVp (R := r) hp M (fun j => 3 * j + 2) (fun _ _ => by omega)
    (fun j hj => hbd 2 (by omega) j (by omega)) with ⟨u2, hu2, hp2⟩
  rcases pnVp (R := r) hp (M + 1) (fun j => 3 * j + 1) (fun _ _ => by omega)
    (hbd 1 (by omega)) with ⟨u1, hu1, hp1⟩
  have hc0 : ∀ s ∈ Icc 1 r, ((range M).filter fun j => p ^ s ∣ 2 * j + 1).card =
      (c * p ^ (r - s) - 1) / 2 := fun s hs => by
    rw [mem_Icc] at hs; have hps0 : 0 < p ^ s := Nat.pow_pos hp.pos
    have hsp : c * p ^ r = c * p ^ (r - s) * p ^ s := by rw [mul_assoc, ← pow_add,
      Nat.sub_add_cancel hs.2]
    have hK := Nat.odd_iff.mp (hco.mul (hpo.pow (n := r - s)))
    have hps2 := Nat.odd_iff.mp (hpo.pow (n := s)); rw [← card_range ((c * p ^ (r - s) - 1) / 2)]
    refine (card_bij (fun t _ => ((2 * t + 1) * p ^ s - 1) / 2) (fun t ht => ?_) (fun a _ b _ h =>
      ?_)
      (fun j hj => ?_)).symm
    · rw [mem_range] at ht
      have ho := Nat.odd_iff.mp (Odd.mul ⟨t, rfl⟩ (hpo.pow (n := s)))
      have hlt : (2 * t + 1) * p ^ s < c * p ^ r := hsp ▸ Nat.mul_lt_mul_of_pos_right (by omega)
        hps0
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), 2 * t + 1, by
        linarith [show 2 * (((2 * t + 1) * p ^ s - 1) / 2) + 1 = (2 * t + 1) * p ^ s by omega]⟩
    · have ha := Nat.odd_iff.mp (Odd.mul ⟨a, rfl⟩ (hpo.pow (n := s)))
      have hb := Nat.odd_iff.mp (Odd.mul ⟨b, rfl⟩ (hpo.pow (n := s)))
      have := Nat.eq_of_mul_eq_mul_right hps0 (show (2 * a + 1) * p ^ s = (2 * b + 1) * p ^ s by
        omega)
      omega
    · rcases mem_filter.mp hj with ⟨hj1, q, hq⟩; rw [mem_range] at hj1
      have hqo : q % 2 = 1 := by
        have := congr_arg (· % 2) hq; rw [Nat.mul_mod, hps2] at this; omega
      have hlt : q < c * p ^ (r - s) := Nat.lt_of_mul_lt_mul_right (a := p ^ s) (by linarith)
      exact ⟨(q - 1) / 2, mem_range.mpr (by omega), by
        rw [show 2 * ((q - 1) / 2) + 1 = q by omega, mul_comm, ← hq]; omega⟩
  have hc3 : ∀ a N, (a = 2 ∧ N = M) ∨ (a = 1 ∧ N = M + 1) → ∀ s ∈ Icc 1 r,
      ((range N).filter fun j => p ^ s ∣ 3 * j + a).card =
      (c * p ^ (r - s) - 1) / 2 + if p ^ s % 3 = a then 1 else 0 := fun a N haN s hs => by
    rw [mem_Icc] at hs; have hps0 : 0 < p ^ s := Nat.pow_pos hp.pos
    have hsp : c * p ^ r = c * p ^ (r - s) * p ^ s := by rw [mul_assoc, ← pow_add,
      Nat.sub_add_cancel hs.2]
    have hps3 : p ^ s % 3 = 1 ∨ p ^ s % 3 = 2 := by
      have : ¬3 ∣ p ^ s := mt Nat.prime_three.dvd_of_dvd_pow fun h => by
        rcases (hp.dvd_iff_eq (by omega)).mp h with rfl; omega
      omega
    set K := (c * p ^ (r - s) - 1) / 2; have hK : c * p ^ (r - s) = 2 * K + 1 := by
      have := Nat.odd_iff.mp (hco.mul (hpo.pow (n := r - s))); omega
    have h3c : 3 * (c * p ^ r) = (6 * K + 3) * p ^ s := by rw [hsp, ← mul_assoc, hK]; ring
    set b := if p ^ s % 3 = a then 1 else 2; rw [← card_range (K + if p ^ s % 3 = a then 1 else 0)]
    refine (card_bij (fun i _ => (p ^ s * (3 * i + b) - a) / 3) (fun i hi => ?_)
      (fun x hx y hy h => ?_) (fun j hj => ?_)).symm
    · rw [mem_range] at hi; have hq : 3 * i + b ≤ 3 * K + 1 := by
        dsimp [b]; split_ifs at hi ⊢ <;> omega
      have hmd : p ^ s * (3 * i + b) % 3 = a := by
        rw [Nat.mul_mod]; dsimp [b]; rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          rcases hps3 with h | h <;> simp [h]
      have hge : a ≤ p ^ s * (3 * i + b) := by
        have : 1 ≤ p ^ s * (3 * i + b) := Nat.mul_pos hps0 (by dsimp [b]; split_ifs <;> omega)
        rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hle : 2 * (p ^ s * (3 * i + b)) + 1 ≤ 3 * (c * p ^ r) := by
        linarith [Nat.mul_le_mul_left (p ^ s) hq]
      exact mem_filter.mpr ⟨mem_range.mpr (by rcases haN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega),
        by rw [show 3 * ((p ^ s * (3 * i + b) - a) / 3) + a = p ^ s * (3 * i + b) by omega]; exact
          dvd_mul_right _ _⟩
    · have hm : ∀ z, p ^ s * (3 * z + b) % 3 = a ∧ a ≤ p ^ s * (3 * z + b) := fun z =>
        ⟨by rw [Nat.mul_mod]; dsimp [b]; rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            rcases hps3 with g | g <;> simp [g],
         by have h1 := Nat.mul_pos hps0 (show 1 ≤ 3 * z + b by dsimp [b]; split_ifs <;> omega)
            have : a = 1 ∨ a = 2 := by rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
            rcases this with rfl | rfl
            · exact h1
            · have : p ^ s * (3 * z + b) ≠ 1 := fun g => by
                have := congr_arg (· % 3) g; rw [Nat.mul_mod] at this; dsimp [b] at this
                rcases hps3 with h' | h' <;> simp [h'] at this
              omega⟩
      have : p ^ s * (3 * x + b) = p ^ s * (3 * y + b) := by
        have e : ∀ W, W % 3 = a ∧ a ≤ W → 3 * ((W - a) / 3) + a = W := fun _ ⟨_, _⟩ => by omega
        have e1 := e _ (hm x); have e2 := e _ (hm y); rw [← e1, ← e2, h]
      have := Nat.eq_of_mul_eq_mul_left hps0 this; omega
    · rcases mem_filter.mp hj with ⟨hj1, q, hq⟩; rw [mem_range] at hj1
      have hq0 : 1 ≤ q := Nat.pos_of_ne_zero fun h => by
        simp [h] at hq; rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have hqhi : q ≤ 3 * K + 1 := by
        have : 2 * (p ^ s * q) ≤ 3 * (c * p ^ r) := by rcases haN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          omega
        have := Nat.lt_of_mul_lt_mul_right (a := p ^ s) (show 2 * q * p ^ s < (6 * K + 4) * p ^ s by
          linarith)
        omega
      have hqm : q % 3 = b := by
        have := congr_arg (· % 3) hq; rw [Nat.mul_add_mod, Nat.mul_mod] at this; dsimp [b]
        rcases haN with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hps3 with g | g <;> simp [g] at this ⊢ <;>
          omega
      exact ⟨(q - b) / 3, mem_range.mpr (by dsimp [b] at hqm; split_ifs at hqm ⊢ <;> omega), by
        rw [show 3 * ((q - b) / 3) + b = q by
          dsimp [b] at hqm ⊢; split_ifs at hqm ⊢ <;> omega, ← hq]
        omega⟩
  rw [sum_congr rfl hc0] at hp0
  rw [sum_congr rfl (hc3 2 M (Or.inl ⟨rfl, rfl⟩)), sum_add_distrib] at hp2
  rw [sum_congr rfl (hc3 1 (M + 1) (Or.inr ⟨rfl, rfl⟩)), sum_add_distrib] at hp1
  set dU := ∑ s ∈ Icc 1 r, if p ^ s % 3 = 2 then 1 else 0
  set dW := ∑ s ∈ Icc 1 r, if p ^ s % 3 = 1 then 1 else 0
  have h2u : PUn p 2 := puZ hp (ndS (m := 2) (by omega) (by omega))
  have hvU := puM hp (puP hp (puI h2u) M) (puM hp hu2 (puI hu0))
  have hvW := puM hp (puP hp (puI h2u) M) (puM hp hu1 (puI hu0))
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have := hu0.1; have h4 : (4 : ℚ) ^ M = 2 ^ M * 2 ^ M := by rw [← mul_pow]; norm_num
  have hsU : sumU M = p ^ dU * ((2 : ℚ)⁻¹ ^ M * (u2 * u0⁻¹)) := by
    rw [sumU_eq, pcL 3⁻¹ _ M (fun j => ((3 * j + 2 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring),
      pcL 2⁻¹ _ M (fun j => ((2 * j + 1 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring),
      hp2, hp0, pow_add (p : ℚ), div_pow, h4, inv_pow, inv_pow]; field_simp
  have hsW : sumW M = p ^ dW * ((2 : ℚ)⁻¹ ^ M * (u1 * u0⁻¹)) := by
    rw [sumW_eq, pcL 3⁻¹ _ (M + 1) (fun j => ((3 * j + 1 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring),
      pcL 2⁻¹ _ M (fun j => ((2 * j + 1 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring),
      hp1, hp0, pow_add (p : ℚ), pow_succ 3⁻¹, div_pow, h4, inv_pow, inv_pow]; field_simp
  refine ⟨fun h1 => ?_, fun h2 _ => ?_⟩
  · have hps : ∀ s, p ^ s % 3 = 1 := fun s => by
      induction s with | zero => rfl | succ s ih => rw [pow_succ, Nat.mul_mod, ih, h1]
    exact ⟨⟨_, hvU, by rw [hsU, show dU = 0 from sum_eq_zero fun s _ => by simp [hps s], pow_zero,
      one_mul]⟩,
      ⟨_, hvW, by rw [hsW, show dW = r by simp [dW, hps]]⟩⟩
  · have hps : ∀ s, p ^ s % 3 = if s % 2 = 0 then 1 else 2 := fun s => by
      induction s with | zero => rfl | succ s ih => rw [pow_succ, Nat.mul_mod, ih, h2]; split_ifs
        <;> omega
    have hc2 : ∀ k, (∑ s ∈ Icc 1 k, if s % 2 = 1 then 1 else 0) = (k + 1) / 2 ∧
        (∑ s ∈ Icc 1 k, if s % 2 = 0 then 1 else 0) = k / 2 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
          ext; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), sum_insert (by simp), ih.1, ih.2]; split_ifs <;> omega
    exact ⟨⟨_, hvU, by
        rw [hsU, ← (hc2 r).1]; congr 2; exact sum_congr rfl fun s _ => by
          rw [hps s]; split_ifs <;> omega⟩,
      ⟨_, hvW, by
        rw [hsW, ← (hc2 r).2]; congr 2; exact sum_congr rfl fun s _ => by
          rw [hps s]; split_ifs <;> omega⟩⟩
private lemma sumUW_ratio_mod_p {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hp1 : p % 3 = 1)
    (hr : 1 ≤ r) {u1 u2 : ℚ} (hu1 : PUn p u1) (_hu2 : PUn p u2)
    (h1 : sumW ((p ^ r - 1) / 2) = p ^ r * u1 * sumU ((p ^ r - 1) / 2))
    (h2 : sumW ((3 * p ^ r - 1) / 2) = p ^ r * u2 * sumU ((3 * p ^ r - 1) / 2)) :
    QCong u2 (2 * u1) p 1 := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  set S : ℕ → ℕ → Finset ℕ := fun a d =>
    (Ioc ((3 * p ^ d - 1) / 2) ((9 * p ^ d - 1) / 2)).filter (· % 3 = a)
  have hS : ∀ d, ∃ v : ℚ, PUn p v ∧ QCong v 2 p 1 ∧ ∏ m ∈ S 1 d, (m : ℚ) = v * ∏ m ∈ S 2 d, (m : ℚ)
    := by
    intro d; induction d with
    | zero =>
      exact ⟨2, puZ hp (ndS (m := 2) (by omega) (by omega)), qcR hp 2, by
        rw [show S 1 0 = {4} by
          ext; simp only [S, pow_zero, mem_filter, mem_Ioc, mem_singleton]; omega,
          show S 2 0 = {2} by
            ext; simp only [S, pow_zero, mem_filter, mem_Ioc, mem_singleton]; omega]
        norm_num⟩
    | succ d ih =>
      rcases ih with ⟨v, hv, hv2, hve⟩
      have hpd0 := Nat.odd_iff.mp (hpo.pow (n := d)); have hp0 := Nat.odd_iff.mp hpo
      have hpd1 := Nat.odd_iff.mp (hpo.pow (n := d + 1))
      have hsp : ∀ a, a = 1 ∨ a = 2 → ∏ m ∈ S a (d + 1), (m : ℚ) =
          (∏ m ∈ (S a (d + 1)).filter (¬p ∣ ·), (m : ℚ)) * (p ^ p ^ d * ∏ m ∈ S a d, (m : ℚ)) := by
        intro a ha; rw [← prod_filter_mul_prod_filter_not (S a (d + 1)) (¬p ∣ ·)]
        simp only [not_not]; congr 1; have hcd : (S a d).card = p ^ d := by
          set q0 := (3 * p ^ d - 1) / 2; rw [← card_range (p ^ d)]
          exact (card_bij (fun i _ => q0 + 3 * i + if a = 1 then 3 else 1) (fun i hi => by
              simp only [S, mem_range, mem_filter, mem_Ioc] at hi ⊢; rcases ha with rfl | rfl <;>
              simp <;> omega)
            (fun _ _ _ _ _ => by omega)
            (fun m hm => by simp only [S, mem_filter, mem_Ioc] at hm; exact ⟨(m - q0 - 1) / 3,
              mem_range.mpr (by omega), by rcases ha with rfl | rfl <;> simp <;> omega⟩)).symm
        rw [← hcd, ← prod_const, ← prod_mul_distrib]
        refine (prod_bij (fun m _ => p * m) (fun m hm => ?_)
          (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp.pos) (fun m hm => ?_)
          (fun _ _ => by push_cast; rfl)).symm
        · simp only [S, mem_filter, mem_Ioc, pow_succ' p d] at hm ⊢
          have h1 : 1 ≤ p ^ d := Nat.pow_pos hp.pos; have ha1 : 2 * m ≥ 3 * p ^ d + 1 := by omega
          have ha2 : 2 * m + 1 ≤ 9 * p ^ d := by omega
          have hb1 : 2 * (p * m) ≥ 3 * (p * p ^ d) + p := by nlinarith
          have hb2 : 2 * (p * m) + p ≤ 9 * (p * p ^ d) := by nlinarith
          exact ⟨⟨⟨by omega, by omega⟩, by rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod, hm.2]⟩,
            dvd_mul_right _ _⟩
        · simp only [S, mem_filter, mem_Ioc, pow_succ' p d] at hm; rcases hm.2 with ⟨q, rfl⟩
          have h1 : 2 * (p * q) ≥ 3 * (p * p ^ d) := by omega
          have h2 : 2 * (p * q) ≤ 9 * (p * p ^ d) := by omega
          have : 2 * q ≥ 3 * p ^ d := by nlinarith
          have : 2 * q ≤ 9 * p ^ d := by nlinarith
          exact ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
            by have := hm.1.2; rw [Nat.mul_mod, hp1] at this; omega⟩, rfl⟩
      have hcop : ∀ a, a = 1 ∨ a = 2 → PUn p (∏ m ∈ (S a (d + 1)).filter (¬p ∣ ·), (m : ℚ)) ∧
          redQ p (∏ m ∈ (S a (d + 1)).filter (¬p ∣ ·), (m : ℚ)) =
            (∏ r ∈ Icc 1 (p - 1), (r : ZMod p)) ^ p ^ d := fun a ha => by
        set T := (S a (d + 1)).filter (¬p ∣ ·)
        refine ⟨puPr hp T _ fun m hm => puN hp (mem_filter.mp hm).2, ?_⟩
        have hred : ∀ U : Finset ℕ, redQ p (∏ m ∈ U, (m : ℚ)) = ∏ m ∈ U, (m : ZMod p) := fun U => by
          induction U using Finset.cons_induction with
          | empty => simp [redQ_one hp]
          | cons x U _ ihU => rw [prod_cons, prod_cons, redQ_mul hp (pN hp x)
              (pPr hp U _ fun m _ => pN hp m), redQ_nat hp, ihU]
        rw [hred]; set q0 := (3 * p ^ (d + 1) - 1) / 2; set sh := if a = 1 then 3 else 1
        set f := fun i => q0 + 3 * i + sh
        rw [show ∏ m ∈ T, (m : ZMod p) = ∏ i ∈ (range (p ^ (d + 1))).filter (fun i => ¬p ∣ f i), (f
          i : ZMod p) from
          (prod_bij (fun i _ => f i)
            (fun i hi => by simp only [T, S, f, sh, mem_filter, mem_range, mem_Ioc] at hi ⊢
                            exact ⟨by rcases ha with rfl | rfl <;> simp <;> omega, hi.2⟩)
            (fun _ _ _ _ _ => by dsimp [f] at *; omega)
            (fun m hm => by simp only [T, S, mem_filter, mem_Ioc] at hm
                            have he : f ((m - q0 - 1) / 3) = m := by
                              dsimp [f, sh]; rcases ha with rfl | rfl <;> simp <;> omega
                            exact ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), he.symm ▸ hm.2⟩,
                              he⟩)
            (fun _ _ => rfl)).symm, pow_succ]
        generalize p ^ d = M; induction M with
        | zero => simp
        | succ M ihM =>
          rw [show ((range ((M + 1) * p)).filter fun i => ¬p ∣ f i) =
              (range (M * p)).filter (fun i => ¬p ∣ f i) ∪
              (Ico (M * p) (M * p + p)).filter (fun i => ¬p ∣ f i) by
                ext i; simp only [mem_union, mem_filter, mem_range, mem_Ico, add_mul,
                  one_mul]; exact ⟨fun ⟨a, b⟩ => by
                    by_cases i < M * p <;> [exact Or.inl ⟨‹_›, b⟩; exact Or.inr ⟨by omega, b⟩], fun
                  h => h.elim (fun ⟨a, b⟩ => ⟨by omega, b⟩) (fun ⟨a, b⟩ => ⟨by omega, b⟩)⟩,
            prod_union (disjoint_left.mpr fun _ a b => by
              simp only [mem_filter, mem_range, mem_Ico] at a b; omega),
            ihM, pow_succ]; congr 1
          have : Fact p.Prime := ⟨hp⟩; have h3 : (3 : ZMod p) ≠ 0 := fun h =>
            absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp h)) (by omega)
          refine prod_bij (fun i _ => (f i : ZMod p).val) (fun i hi => ?_) (fun x hx y hy h => ?_)
            (fun r hr => ?_) (fun _ _ => (ZMod.natCast_zmod_val _).symm)
          · have h0 : (f i : ZMod p).val ≠ 0 := mt (ZMod.val_eq_zero _).mp
              (mt (ZMod.natCast_eq_zero_iff _ p).mp (mem_filter.mp hi).2)
            have := ZMod.val_lt (f i : ZMod p); rw [mem_Icc]; omega
          · simp only [mem_filter, mem_Ico] at hx hy
            have hz := ZMod.val_injective p h; simp only [f, Nat.cast_add, Nat.cast_mul,
              Nat.cast_ofNat] at hz
            have hi : (x : ZMod p) = y := sub_eq_zero.mp ((mul_eq_zero.mp
              (show (3 : ZMod p) * (x - y) = 0 by linear_combination hz)).resolve_left h3)
            have hd : ((x - M * p : ℕ) : ZMod p) = (y - M * p : ℕ) := by
              rw [Nat.cast_sub hx.1.1, Nat.cast_sub hy.1.1, hi]
            have := congr_arg ZMod.val hd
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this; omega
          · rw [mem_Icc] at hr
            set z : ZMod p := (r - q0 - sh - 3 * ↑(M * p)) * 3⁻¹
            have hze : (f (M * p + z.val) : ZMod p) = r := by
              simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
              dsimp [z]; rw [mul_add, mul_comm (_ - _) (3 : ZMod p)⁻¹, ← mul_assoc (3 : ZMod p) 3⁻¹,
                mul_inv_cancel₀ h3, one_mul]; push_cast; ring
            exact ⟨M * p + z.val, mem_filter.mpr ⟨mem_Ico.mpr
              ⟨by omega, by linarith [ZMod.val_lt z]⟩,
              fun hd => by have h0 := hze ▸ (ZMod.natCast_eq_zero_iff _ p).mpr hd
                           have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp
                             h0); omega⟩,
              by rw [hze, ZMod.val_natCast_of_lt (by omega)]⟩
      rcases hcop 1 (Or.inl rfl) with ⟨uA, rA⟩; rcases hcop 2 (Or.inr rfl) with ⟨uB, rB⟩
      have hAB : QCong ((∏ m ∈ (S 1 (d + 1)).filter (¬p ∣ ·), (m : ℚ)) * (∏ m ∈ (S 2 (d + 1)).filter
        (¬p ∣ ·), (m : ℚ))⁻¹) 1 p 1 := by
        simpa using qcA hp (qcRd hp (pSb hp (pMl hp uA.2.1 uB.2.2) (p1 hp)) (by
          rw [redQ_sub hp (pMl hp uA.2.1 uB.2.2) (p1 hp), redQ_mul hp uA.2.1 uB.2.2, rA, ← rB,
            ← redQ_mul hp uB.2.1 uB.2.2, mul_inv_cancel₀ uB.1, redQ_one hp, sub_self])) (qcR hp 1)
      refine ⟨_, puM hp hv (puM hp uA (puI uB)), by simpa using qcMl hp hv.2.1 (p1 hp) hv2 hAB, ?_⟩
      rw [hsp 1 (Or.inl rfl), hsp 2 (Or.inr rfl), hve]; have := uB.1; field_simp
  rcases hS r with ⟨v, _, hv2, hve⟩; set M1 := (p ^ r - 1) / 2; set M2 := (3 * p ^ r - 1) / 2
  have := Nat.odd_iff.mp (hpo.pow (n := r)); have : 0 < p ^ r := Nat.pow_pos hp.pos
  have hrat : ∀ M, sumW M * ∏ j ∈ range M, ((3 * j + 2 : ℕ) : ℚ) =
      sumU M * ∏ j ∈ range (M + 1), ((3 * j + 1 : ℕ) : ℚ) := fun M => by
    rw [sumW_eq, sumU_eq,
      pcL 3⁻¹ (1 / 3) (M + 1) (fun j => ((3 * j + 1 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring),
      pcL 3⁻¹ (2 / 3) M (fun j => ((3 * j + 2 : ℕ) : ℚ)) (fun _ _ => by push_cast; ring), pow_succ
        3⁻¹]
    have : pch (1 / 2) M ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by positivity
    field_simp
  have hI : ∀ a d, (a = 1 ∧ d = 1) ∨ (a = 2 ∧ d = 0) →
      ∏ j ∈ range (M2 + d), ((3 * j + a : ℕ) : ℚ) =
      (∏ j ∈ range (M1 + d), ((3 * j + a : ℕ) : ℚ)) * ∏ m ∈ S a r, (m : ℚ) := fun a d had => by
    rw [← prod_range_mul_prod_Ico _ (show M1 + d ≤ M2 + d by omega)]; congr 1
    exact prod_bij (fun j _ => 3 * j + a) (fun j hj => by
        simp only [S, mem_Ico, mem_filter, mem_Ioc] at hj ⊢; rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        <;> omega)
      (fun _ _ _ _ _ => by omega)
      (fun m hm => by simp only [S, mem_filter, mem_Ioc] at hm
                      exact ⟨m / 3, mem_Ico.mpr (by rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                        omega), by omega⟩)
      (fun _ _ => rfl)
  have hr1 := hrat M1; have hr2 := hrat M2
  have i2 := hI 2 0 (Or.inr ⟨rfl, rfl⟩); simp only [add_zero] at i2
  rw [h1] at hr1; rw [h2, hI 1 1 (Or.inl ⟨rfl, rfl⟩), i2, hve] at hr2
  rcases (sumUW_val hp hp3 (Or.inl rfl) hr (show 2 * M1 + 1 = 1 * p ^ r by omega)).1 hp1 with ⟨⟨_,
    w1, e1⟩, _⟩
  rcases (sumUW_val hp hp3 (Or.inr ⟨rfl, hp1⟩) hr (show 2 * M2 + 1 = 3 * p ^ r by omega)).1 hp1 with
    ⟨⟨_, w2, e2⟩, _⟩
  have hP2 : ∏ j ∈ range M1, ((3 * j + 2 : ℕ) : ℚ) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => by
    positivity
  have hS2 : ∏ m ∈ S 2 r, (m : ℚ) ≠ 0 := prod_ne_zero_iff.mpr fun m hm =>
    Nat.cast_ne_zero.mpr (by simp only [S, mem_filter, mem_Ioc] at hm; omega)
  have hpr : (p : ℚ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [show u2 = v * u1 from mul_right_cancel₀
    (mul_ne_zero hpr (mul_ne_zero (e2 ▸ w2.1) (mul_ne_zero (e1 ▸ w1.1) (mul_ne_zero hP2 hS2))))
    (by linear_combination sumU M1 * hr2 - v * sumU M2 * (∏ m ∈ S 2 r, (m : ℚ)) * hr1)]
  exact qcRt hp hu1.2.1 hv2
private lemma sumUW_vanish {p E : ℕ} (hp : p.Prime) (hp3 : 3 < p) {h00 h01 h10 h11 : ℚ}
    (hh00 : PInt p h00) (hh01 : PInt p h01) (hh10 : PInt p h10) (hh11 : PInt p h11)
    (heval : ∀ c r M : ℕ, (c = 1 ∨ (c = 3 ∧ p % 3 = 1)) → 1 ≤ r → r ≤ 2 * E + 3 →
      2 * M + 1 = c * p ^ r → let y : ℚ := ↑(c * p ^ r)
      QCong ((h00 + h01 * y - (M + 1) * (h10 + h11 * y)) * sumU M +
        (h10 + h11 * y) * sumW M) 0 p (2 * r)) :
    QCong h00 0 p E ∧ QCong h10 0 p E := by
  have h2i : PInt p (1 / 2) := pDv hp (p1 hp) (ndS (m := 2) (by omega) (by omega))
  set A0 := h00 - 1 / 2 * h10; set A1 := h01 - 1 / 2 * h10 - 1 / 2 * h11
  have hA1 : PInt p A1 := pSb hp (pSb hp hh01 (pMl hp h2i hh10)) (pMl hp h2i hh11)
  have hlin : ∀ c r M : ℕ, (c = 1 ∨ (c = 3 ∧ p % 3 = 1)) → 1 ≤ r → r ≤ 2 * E + 3 →
      2 * M + 1 = c * p ^ r → let y : ℚ := ↑(c * p ^ r)
      QCong ((A0 + A1 * y) * sumU M + (h10 + h11 * y) * sumW M) 0 p (2 * r) := by
    intro c r M hc hr hre hM y; have hM' : (M : ℚ) + 1 = (y + 1) / 2 := by
      linarith [show 2 * (M : ℚ) + 1 = y by dsimp [y]; exact_mod_cast hM]
    have hd : QCong (1 / 2 * h11 * y ^ 2 * sumU M) 0 p (2 * r) := qcP.mpr
      ⟨1 / 2 * h11 * c ^ 2 * sumU M, pMl hp (pMl hp (pMl hp h2i hh11) (pPw hp (pN hp c) 2))
        (pSm hp _ _ fun k hk => uTerm_odd_pint hp hp3 hc hr hM (mem_range_succ_iff.mp hk)),
       by dsimp [y]; push_cast; rw [pow_mul']; ring⟩
    exact qcT hp (qcE hp (show (A0 + A1 * y) * sumU M + (h10 + h11 * y) * sumW M =
        (h00 + h01 * y - (M + 1) * (h10 + h11 * y)) * sumU M + (h10 + h11 * y) * sumW M +
        1 / 2 * h11 * y ^ 2 * sumU M by dsimp [A0, A1]; rw [hM']; ring))
      (by simpa only [add_zero] using qcA hp (heval c r M hc hr hre hM) hd)
  suffices h : QCong A0 0 p E ∧ QCong h10 0 p E from
    ⟨by rw [show h00 = A0 + 1 / 2 * h10 by dsimp [A0]; ring]; simpa using qcA hp h.1 (qcL hp h2i
      h.2), h.2⟩
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have : ¬3 ∣ p := fun h => by rcases (hp.dvd_iff_eq (by omega)).mp h with rfl; omega
  rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with hp1 | hp2
  · set r := E + 1
    have hget : ∀ c s, (c = 1 ∨ c = 3) → 1 ≤ s → s ≤ 2 * E + 3 → ∃ u, PUn p u ∧
        sumW ((c * p ^ s - 1) / 2) = p ^ s * u * sumU ((c * p ^ s - 1) / 2) ∧
        QCong (A0 + p ^ s * (c * A1 + u * h10)) 0 p (2 * s) := fun c s hcs hs hse => by
      have hc' : c = 1 ∨ (c = 3 ∧ p % 3 = 1) := hcs.imp id fun h => ⟨h, hp1⟩
      set M := (c * p ^ s - 1) / 2; have hM : 2 * M + 1 = c * p ^ s := by
        have := Nat.odd_iff.mp (hpo.pow (n := s)); rcases hcs with rfl | rfl <;> omega
      rcases (sumUW_val hp hp3 hc' hs hM).1 hp1 with ⟨⟨uU, huU, hU⟩, ⟨uW, huW, hW⟩⟩
      have hWU : sumW M = p ^ s * (uW * uU⁻¹) * sumU M := by rw [hW, hU]; have := huU.1; field_simp
      have hl := hlin c s M hc' hs hse hM; dsimp only at hl; rw [hWU, hU] at hl
      have hc0 : QCong (A0 + p ^ s * (c * A1 + uW * uU⁻¹ * h10) + p ^ (2 * s) * (c * (uW * uU⁻¹) *
        h11)) 0 p (2 * s) :=
        qcCu hp huU (qcT hp (qcE hp (show uU * _ = (A0 + A1 * ↑(c * p ^ s)) * uU +
          (h10 + h11 * ↑(c * p ^ s)) * (p ^ s * (uW * uU⁻¹) * uU) by
            push_cast; rw [pow_mul']; ring))
          (by simpa only [mul_zero] using hl))
      have hdr : QCong ((p : ℚ) ^ (2 * s) * (c * (uW * uU⁻¹) * h11)) 0 p (2 * s) := qcP.mpr
        ⟨_, pMl hp (pMl hp (pN hp c) (pMl hp huW.2.1 huU.2.2)) hh11, by ring⟩
      exact ⟨_, puM hp huW (puI huU), hWU, by simpa using qcB hp hc0 hdr⟩
    rcases hget 1 r (Or.inl rfl) (by omega) (by omega) with ⟨u1, hu1, hW1, he1⟩
    rcases hget 3 r (Or.inr rfl) (by omega) (by omega) with ⟨u2, hu2, hW2, he2⟩
    rcases hget 1 (r + 1) (Or.inl rfl) (by omega) (by omega) with ⟨u3, hu3, _, he3⟩
    have hsub : ∀ (c : ℚ) u, QCong (A0 + p ^ r * (c * A1 + u * h10)) 0 p (2 * r) →
        QCong ((c - p) * A1 + (u - p * u3) * h10) 0 p r := fun c u he => qcCp (d := r) hp (by
      have hs := qcB hp he (qcM hp (by omega) he3)
      simp only [Nat.cast_one, one_mul, sub_zero] at hs
      exact qcT hp (qcE hp (show (p : ℚ) ^ r * ((c - p) * A1 + (u - p * u3) * h10) =
        A0 + p ^ r * (c * A1 + u * h10) - (A0 + p ^ (r + 1) * (A1 + u3 * h10)) by
          rw [pow_succ]; ring))
        (by rwa [← two_mul, mul_zero]))
    have hd1 := hsub 1 u1 (by simpa using he1); have hd2 := hsub 3 u2 (by simpa using he2)
    set det : ℚ := (3 - p) * (u1 - p * u3) - (1 - p) * (u2 - p * u3)
    have hdu : PUn p det := puQ hp hu1 (qcT hp (y := 3 * u1 - u2) (qcP.mpr ⟨-u1 + u2 - 2 * u3,
      pSb hp (pAd hp (pNg hu1.2.1) hu2.2.1) (pMl hp (pZ hp 2) hu3.2.1), by
        simp only [det, pow_one]; ring⟩)
      (qcT hp (qcB hp (qcR hp _) (sumUW_ratio_mod_p hp hp3 hp1 (by omega) hu1 hu2 (by simpa using
        hW1) hW2))
        (qcE hp (by ring))))
    have hh10' : QCong h10 0 p r := qcCu hp hdu (qcT hp (qcE hp (by dsimp [det]; ring))
      (qcT hp (qcB hp (qcL hp (pSb hp (pZ hp 3) (pN hp p)) hd1)
        (qcL hp (pSb hp (p1 hp) (pN hp p)) hd2)) (qcE hp (by ring))))
    have hA0' : QCong A0 0 p r := by
      have hdr : QCong ((p : ℚ) ^ r * ((1 : ℕ) * A1 + u1 * h10)) 0 p r := qcP.mpr
        ⟨_, pAd hp (pMl hp (pN hp 1) hA1) (pMl hp hu1.2.1 hh10), by ring⟩
      simpa using qcB hp (qcM hp (show r ≤ 2 * r by omega) he1) hdr
    exact ⟨qcM hp (by omega) hA0', qcM hp (by omega) hh10'⟩
  · set s := E + 1
    have hM : ∀ k, 2 * ((p ^ k - 1) / 2) + 1 = 1 * p ^ k := fun k => by
      have := Nat.odd_iff.mp (hpo.pow (n := k)); omega
    rcases (sumUW_val hp hp3 (Or.inl rfl) (by omega) (hM (2 * s))).2 hp2 rfl with ⟨⟨v1, hv1, hU1⟩,
      ⟨t1, ht1, hW1⟩⟩
    rcases (sumUW_val hp hp3 (Or.inl rfl) (by omega) (hM (2 * s + 1))).2 hp2 rfl with ⟨⟨v2, hv2,
      hU2⟩, ⟨t2, ht2, hW2⟩⟩
    rw [show (2 * s + 1) / 2 = s by omega] at hU1 hW2
    rw [show 2 * s / 2 = s by omega] at hW1; rw [show (2 * s + 1 + 1) / 2 = s + 1 by omega] at hU2
    have hl1 := hlin 1 (2 * s) _ (Or.inl rfl) (by omega) (by omega) (hM (2 * s))
    have hl2 := hlin 1 (2 * s + 1) _ (Or.inl rfl) (by omega) (by omega) (hM (2 * s + 1))
    dsimp only at hl1 hl2; rw [hU1, hW1] at hl1; rw [hU2, hW2] at hl2
    have he1 : QCong (v1 * A0 + t1 * h10) 0 p (2 * s) := by
      have hc : QCong (v1 * A0 + t1 * h10 + p ^ (2 * s) * (v1 * A1 + t1 * h11)) 0 p (3 * s) :=
        qcCp (d := s) hp (by
          rw [show s + 3 * s = 2 * (2 * s) by omega]
          exact qcT hp (qcE hp (show (p : ℚ) ^ s * (v1 * A0 + t1 * h10 + p ^ (2 * s) * (v1 * A1 + t1
            * h11)) =
            (A0 + A1 * ↑(1 * p ^ (2 * s))) * (p ^ s * v1) + (h10 + h11 * ↑(1 * p ^ (2 * s))) * (p ^
              s * t1) by
              push_cast; rw [show 2 * s = s + s by omega, pow_add]; ring))
            (by simpa only [mul_zero] using hl1))
      have hdr : QCong ((p : ℚ) ^ (2 * s) * (v1 * A1 + t1 * h11)) 0 p (2 * s) :=
        qcP.mpr ⟨_, pAd hp (pMl hp hv1.2.1 hA1) (pMl hp ht1.2.1 hh11), by ring⟩
      simpa using qcB hp (qcM hp (show 2 * s ≤ 3 * s by omega) hc) hdr
    have he2 : QCong (p * v2 * A0 + t2 * h10) 0 p (2 * s) := by
      have hc : QCong (p * v2 * A0 + t2 * h10 + p ^ (2 * s + 1) * (p * v2 * A1 + t2 * h11)) 0 p (3 *
        s + 2) :=
        qcCp (d := s) hp (by
          rw [show s + (3 * s + 2) = 2 * (2 * s + 1) by omega]
          exact qcT hp (qcE hp (show (p : ℚ) ^ s * (p * v2 * A0 + t2 * h10 + p ^ (2 * s + 1) * (p *
            v2 * A1 + t2 * h11)) =
            (A0 + A1 * ↑(1 * p ^ (2 * s + 1))) * (p ^ (s + 1) * v2) + (h10 + h11 * ↑(1 * p ^ (2 * s
              + 1))) * (p ^ s * t2) by
              push_cast; rw [pow_succ (p : ℚ) s]; ring))
            (by simpa only [mul_zero] using hl2))
      have hdr : QCong ((p : ℚ) ^ (2 * s + 1) * (p * v2 * A1 + t2 * h11)) 0 p (2 * s) :=
        qcP.mpr ⟨_, pMl hp (pN hp p) (pAd hp (pMl hp (pMl hp (pN hp p) hv2.2.1) hA1)
          (pMl hp ht2.2.1 hh11)), by rw [sub_zero, pow_succ]; ring⟩
      simpa using qcB hp (qcM hp (show 2 * s ≤ 3 * s + 2 by omega) hc) hdr
    have hdu : PUn p (v1 * t2 - p * v2 * t1) := puQ hp (puM hp hv1 ht2)
      (qcP.mpr ⟨-(v2 * t1), pNg (pMl hp hv2.2.1 ht1.2.1), by ring⟩)
    have hA0' : QCong A0 0 p (2 * s) := qcCu hp hdu (qcT hp (qcE hp (by ring))
      (qcT hp (qcB hp (qcL hp ht2.2.1 he1) (qcL hp ht1.2.1 he2)) (qcE hp (by ring))))
    exact ⟨qcM hp (show E ≤ 2 * s by omega) hA0', qcM hp (show E ≤ 2 * s by omega)
      (qcCu hp ht1 (by simpa using qcB hp he1 (qcL hp hv1.2.1 hA0')))⟩

/-! ### Section 6: Morita p-adic gamma overconvergent contraction and the general theorem -/
private def gm (n : ℕ) : ℕ := n - n / 5
private def slb (n : ℕ) : ℕ := n - n / 5 - n / 4
private def sl (n : ℕ) : ℕ := min (slb n) (slb (n + 1))
private lemma gmM {m n : ℕ} (h : m ≤ n) : gm m ≤ gm n := by
  rcases Nat.exists_eq_add_of_le h with ⟨d, rfl⟩
  have h1 := Nat.div_add_mod m 5; have h2 := Nat.div_add_mod (m + d) 5
  have r1 := Nat.mod_lt m (by norm_num : 0 < 5)
  have r2 := Nat.mod_lt (m + d) (by norm_num : 0 < 5)
  unfold gm; generalize (m + d) / 5 = b, (m + d) % 5 = v, m / 5 = a, m % 5 = u at *; omega
private lemma gmL (n : ℕ) : gm n ≤ n := Nat.sub_le _ _
private lemma daL (a b d : ℕ) (hd : 0 < d) : a / d + b / d ≤ (a + b) / d :=
  (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.add_mul]; exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d))
private lemma daLS (a b d : ℕ) (hd : 0 < d) : (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Nat.div_add_mod a d; have h2 := Nat.div_add_mod b d
  have r1 := Nat.mod_lt a hd; have r2 := Nat.mod_lt b hd
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr ?_)
  linarith
private lemma d54 (n : ℕ) : n / 5 + n / 4 ≤ n := by
  have := Nat.mul_div_le n 5; have := Nat.mul_div_le n 4
  generalize n / 5 = a, n / 4 = b at *; omega
private lemma sbS (n : ℕ) : slb n ≤ slb (n + 2) := by
  have a1 : (n + 2) / 5 ≤ n / 5 + 1 := by simpa using daLS n 2 5 (by norm_num)
  have a2 : (n + 2) / 4 ≤ n / 4 + 1 := by simpa using daLS n 2 4 (by norm_num)
  have b1 : n / 5 ≤ (n + 2) / 5 := Nat.div_le_div_right (by omega)
  have b2 : n / 4 ≤ (n + 2) / 4 := Nat.div_le_div_right (by omega)
  have a3 := d54 n; have a4 := d54 (n + 2)
  unfold slb; generalize (n + 2) / 5 = x, (n + 2) / 4 = y, n / 5 = u, n / 4 = v at *; omega
private lemma slS (n : ℕ) : sl n ≤ sl (n + 1) :=
  le_min (min_le_right _ _) (le_trans (min_le_left _ _) (sbS n))
private lemma slM {m n : ℕ} (h : m ≤ n) : sl m ≤ sl n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (slS k)
private lemma sbA (m n : ℕ) : slb (m + n) ≤ slb m + slb n := by
  have h5 := daL m n 5 (by norm_num); have h4 := daL m n 4 (by norm_num)
  have hm := d54 m; have hn := d54 n; unfold slb
  generalize (m + n) / 5 = x, (m + n) / 4 = y, m / 5 = a, m / 4 = b, n / 5 = c, n / 4 = d at *
  omega
private lemma sb20 (q r : ℕ) : slb (20 * q + r) = 11 * q + slb r := by
  have h5 : (20 * q + r) / 5 = 4 * q + r / 5 := by
    rw [show 20 * q + r = r + 5 * (4 * q) by ring, Nat.add_mul_div_left _ _ (by norm_num)]; ring
  have h4 : (20 * q + r) / 4 = 5 * q + r / 4 := by
    rw [show 20 * q + r = r + 4 * (5 * q) by ring, Nat.add_mul_div_left _ _ (by norm_num)]; ring
  have hr := d54 r; unfold slb; rw [h5, h4]; generalize r / 5 = a, r / 4 = b at *; omega
private lemma sbD {k : ℕ} (h : ¬ slb k ≤ slb (k + 1)) :
    k = 20 * (k / 20) + 19 ∧ slb (k + 1) = 11 * (k / 20) + 11 := by
  have q0 := (Nat.div_add_mod k 20).symm; have hr : k % 20 < 20 := Nat.mod_lt k (by norm_num)
  have h1 : slb k = 11 * (k / 20) + slb (k % 20) := by conv_lhs => rw [q0]; exact sb20 _ _
  have h2 : slb (k + 1) = 11 * (k / 20) + slb (k % 20 + 1) := by
    rw [show k + 1 = 20 * (k / 20) + (k % 20 + 1) by omega]; exact sb20 _ _
  have hlt : slb (k % 20 + 1) < slb (k % 20) := by omega
  have hr19 : k % 20 = 19 := by
    set r := k % 20; interval_cases r <;> simp [slb] at hlt; rfl
  refine ⟨by omega, ?_⟩
  rw [h2, hr19]; norm_num [slb]
private lemma slA (m n : ℕ) : sl (m + n) ≤ sl m + sl n := by
  by_cases hm : slb m ≤ slb (m + 1)
  · rw [show sl m = slb m from min_eq_left hm]; by_cases hn : slb n ≤ slb (n + 1)
    · rw [show sl n = slb n from min_eq_left hn]; exact le_trans (min_le_left _ _) (sbA m n)
    · rw [show sl n = slb (n + 1) from min_eq_right (le_of_not_ge hn)]
      exact le_trans (min_le_right _ _) (sbA m (n + 1))
  · rw [show sl m = slb (m + 1) from min_eq_right (le_of_not_ge hm)]
    by_cases hn : slb n ≤ slb (n + 1)
    · rw [show sl n = slb n from min_eq_left hn]
      exact le_trans (min_le_right _ _) (by rw [Nat.add_right_comm]; exact sbA (m + 1) n)
    · rw [show sl n = slb (n + 1) from min_eq_right (le_of_not_ge hn)]
      rcases sbD hm with ⟨hme, h1⟩; rcases sbD hn with ⟨hne, h2⟩
      refine le_trans (min_le_left _ _) ?_
      have h3 : slb (m + n) = 11 * (m / 20 + n / 20) + slb 38 := by
        rw [show m + n = 20 * (m / 20 + n / 20) + 38 by omega]; exact sb20 _ _
      rw [h1, h2, h3]; norm_num [slb]; omega
private lemma sbL (n : ℕ) : 11 * n ≤ 20 * slb n := by
  have h5 := Nat.mul_div_le n 5; have h4 := Nat.mul_div_le n 4; have hd := d54 n
  unfold slb; generalize n / 5 = a, n / 4 = b at *; omega
private lemma sl3 {n : ℕ} (h : 3 ≤ n) : 3 ≤ sl n := by
  have f : ∀ m, 3 ≤ m → 3 ≤ slb m := fun m hm => by
    by_cases h6 : 6 ≤ m
    · have := sbL m; omega
    · interval_cases m <;> norm_num [slb]
  exact le_min (f n h) (f (n + 1) (by omega))
private lemma slB (n : ℕ) : sl n ≤ slb n := min_le_left _ _
private lemma slSG (n : ℕ) : sl (n + 1) + 1 ≤ gm (n + 2) := by
  rcases n with _ | _ | m
  · norm_num [sl, slb, gm]
  · norm_num [sl, slb, gm]
  · refine le_trans (Nat.add_le_add_right (min_le_right _ _) 1) ?_
    have h4 : 1 ≤ (m + 4) / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have h5 : (m + 4) / 5 + (m + 4) / 4 ≤ m + 4 := d54 (m + 4)
    have h1 : 1 ≤ m + 4 - (m + 4) / 5 := by
      generalize (m + 4) / 5 = a, (m + 4) / 4 = b at *; omega
    exact le_trans (Nat.add_le_add_right (Nat.sub_le_sub_left h4 _) 1)
      (by rw [Nat.sub_add_cancel h1]; exact le_rfl)
private lemma slG (n : ℕ) : sl n ≤ gm n := le_trans (min_le_left _ _) (Nat.sub_le _ _)
private lemma slL (n : ℕ) : sl n ≤ n := le_trans (slG n) (gmL n)
private lemma sl2M (K : ℕ) : K ≤ sl (2 * K + 1) :=
  le_min (by have := sbL (2 * K + 1); generalize slb (2 * K + 1) = x at *; omega)
    (by have := sbL (2 * K + 2); generalize slb (2 * K + 2) = x at *; omega)
private lemma fact_vp_le {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∀ n : ℕ, ∃ e ≤ n / 4, ∃ m, ¬p ∣ m ∧ n.factorial = p ^ e * m := fun n => by
  have hpr : ∀ M, M.factorial = ∏ k ∈ Icc 1 M, k := fun M => by
    induction M with
    | zero => simp
    | succ m ih => rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by
        ext; simp only [mem_Icc, mem_insert]; omega, prod_insert (by simp), ← ih,
          Nat.factorial_succ]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, le_rfl, 1, hp.not_dvd_one, by simp⟩
    · have hf : n.factorial = p ^ (n / p) * (n / p).factorial * ∏ k ∈ (Icc 1 n).filter (¬p ∣ ·), k
        := by
        rw [hpr n, ← prod_filter_mul_prod_filter_not (Icc 1 n) (p ∣ ·)]; congr 1
        rw [show ∏ k ∈ (Icc 1 n).filter (p ∣ ·), k = ∏ q ∈ Icc 1 (n / p), p * q from
          (prod_bij (fun q _ => p * q) (fun q hq => by
              rw [mem_Icc] at hq; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith [hp.pos],
                (Nat.mul_le_mul_left p hq.2).trans (Nat.mul_div_le n p)⟩, dvd_mul_right _ _⟩)
            (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp.pos)
            (fun k hk => by rcases mem_filter.mp hk with ⟨hk1, q, rfl⟩; rw [mem_Icc] at hk1
                            exact ⟨q, mem_Icc.mpr ⟨by nlinarith, (Nat.le_div_iff_mul_le hp.pos).mpr
                              (by linarith)⟩, rfl⟩) (fun _ _ => rfl)).symm,
          prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← hpr]
      rcases ih (n / p) (Nat.div_lt_self hn hp.one_lt) with ⟨e', he', m', hm', hf'⟩
      have hp5 : 5 ≤ p := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
      have h1 : n / p ≤ n / 5 := Nat.div_le_div_left hp5 (by omega)
      have := Nat.div_le_div_right (c := 4) h1
      exact ⟨n / p + e', by omega, m' * ∏ k ∈ (Icc 1 n).filter (¬p ∣ ·), k, fun h => (hp.dvd_mul.mp
        h).elim hm' fun hd => by
        rcases Prime.exists_mem_finset_dvd hp.prime hd with ⟨k, hk, hpk⟩; exact absurd hpk
          (mem_filter.mp hk).2,
        by rw [hf, hf', pow_add]; ring⟩
private lemma qcDF {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {c : ℚ} (n : ℕ)
    (hc : QCong c 0 p (gm n)) : QCong (c / (n.factorial : ℚ)) 0 p (sl n) := by
  rcases fact_vp_le hp hp3 n with ⟨e, he, m, hm, hfn⟩
  rcases qcP.mp hc with ⟨w, hw, hcw⟩; rw [sub_zero] at hcw; rw [qcP]
  refine ⟨(p : ℚ) ^ (gm n - e - sl n) * w * (m : ℚ)⁻¹,
    pMl hp (pMl hp (pPw hp (pN hp p) _) hw) (pIn hm), ?_⟩
  rw [sub_zero, hcw, hfn]; push_cast; have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm0 : (m : ℚ) ≠ 0 := (puN hp hm).1
  have hpe : (p : ℚ) ^ gm n = (p : ℚ) ^ sl n * (p : ℚ) ^ (gm n - e - sl n) * (p : ℚ) ^ e := by
    rw [← pow_add, ← pow_add]; congr 1; have h1 := slB n; have h2 := d54 n; unfold slb gm at *
    generalize n / 5 = a, n / 4 = b at *; omega
  rw [hpe]; field_simp
private lemma naP {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (K : ℕ) :
    ∃ m : ℕ, QCong x (m : ℚ) p K := by
  rcases hx with ⟨a, b, hb, rfl⟩; have hcop : IsCoprime b ((p : ℤ) ^ K) :=
    ((iPr hp).coprime_iff_not_dvd.mpr hb).symm.pow_right
  rcases hcop with ⟨u, v, huv⟩; set z : ℤ := a * u
  set m : ℕ := (z + (z.natAbs + 1) * (p : ℤ) ^ K).toNat
  have hmz : (m : ℤ) = z + (z.natAbs + 1) * (p : ℤ) ^ K := Int.toNat_of_nonneg (by
    have h1 : (1 : ℤ) ≤ (p : ℤ) ^ K := one_le_pow₀ (by exact_mod_cast hp.pos)
    have h2 : -z ≤ (z.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact neg_le_abs z
    nlinarith)
  refine ⟨m, a * v - b * (z.natAbs + 1), b, hb, ?_⟩
  have hb0 := v_ne_zero hb; set Nz : ℕ := z.natAbs
  have hmzq : (m : ℚ) = (a : ℚ) * u + ((Nz : ℚ) + 1) * (p : ℚ) ^ K := by
    have h1 : (m : ℤ) = a * u + ((Nz : ℤ) + 1) * (p : ℤ) ^ K := hmz
    exact_mod_cast h1
  have huvq : (u : ℚ) * b + (v : ℚ) * (p : ℚ) ^ K = 1 := by exact_mod_cast huv
  rw [hmzq, show a * v - b * ((z.natAbs : ℤ) + 1) = a * v - b * ((Nz : ℤ) + 1) from rfl]
  push_cast; field_simp; linear_combination -(a : ℚ) * huvq
private lemma qcF (x : ℚ) (n : ℕ) :
    qchoose x n = (∏ j ∈ range n, (x - (j : ℚ))) / (n.factorial : ℚ) := by
  induction n with
  | zero => simp [qchoose]
  | succ n ih =>
    rw [qchoose_succ, ih, prod_range_succ, Nat.factorial_succ]
    have : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp
private lemma qcN (m n : ℕ) : qchoose (m : ℚ) n = (m.choose n : ℚ) := by
  induction n with
  | zero => simp [qchoose]
  | succ n ih =>
    rw [qchoose_succ, ih]; have : (n : ℚ) + 1 ≠ 0 := by positivity
    by_cases h : n < m
    · have hc := Nat.choose_succ_right_eq m n
      have hsub : ((m - n : ℕ) : ℚ) = (m : ℚ) - n := Nat.cast_sub (le_of_lt h)
      apply mul_right_cancel₀ this; field_simp
      calc (m.choose n : ℚ) * ((m : ℚ) - (n : ℚ))
          = ((m.choose n * (m - n) : ℕ) : ℚ) := by push_cast [hsub]; rfl
        _ = ((m.choose (n + 1) * (n + 1) : ℕ) : ℚ) := by exact_mod_cast hc.symm
        _ = ((n : ℚ) + 1) * (m.choose (n + 1) : ℚ) := by push_cast; ring
    · have h1 : m.choose (n + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rcases (show m = n ∨ m < n by omega) with rfl | hlt
      · simp
      · simp [h1, Nat.choose_eq_zero_of_lt hlt]
private lemma psQ {p K : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : PInt p x) (hy : PInt p y) (hxy : QCong x y p K) (n : ℕ) :
    QCong (∏ j ∈ range n, (x - (j : ℚ))) (∏ j ∈ range n, (y - (j : ℚ))) p K := by
  induction n with
  | zero => simp [qcR hp]
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    exact qcMl hp (pPr hp _ _ fun j _ => pSb hp hx (pN hp j))
      (pSb hp hy (pN hp n)) ih (qcB hp hxy (qcR hp _))
private lemma cqC {p K n : ℕ} (hp : p.Prime) (hp3 : 3 < p) {c x y : ℚ}
    (hc : QCong c 0 p (gm n)) (hx : PInt p x) (hy : PInt p y) (hxy : QCong x y p K) :
    QCong (c * qchoose x n) (c * qchoose y n) p K := by
  have hcf : PInt p (c / (n.factorial : ℚ)) := qcZ.mp (qcM hp (Nat.zero_le _) (qcDF hp hp3 n hc))
  simp only [qcF, ← mul_div_assoc, mul_div_right_comm]; exact qcL hp hcf (psQ hp hx hy hxy n)

/-! #### Morita p-adic gamma function and Mahler interpolation -/
private def gfc (p : ℕ) (z : ℤ) : ℚ := if (p : ℤ) ∣ z then -1 else -(z : ℚ)
private def gmP (p : ℕ) (z : ℤ) : ℚ :=
  if 1 ≤ z then -(∏ j ∈ range (z - 1).toNat, gfc p (1 + (j : ℤ)))
  else -(∏ j ∈ range (1 - z).toNat, gfc p (-(j : ℤ)))⁻¹
private lemma gfU {p : ℕ} (hp : p.Prime) (z : ℤ) : PUn p (gfc p z) := by
  unfold gfc; split_ifs with h
  · exact puNg (pu1 hp)
  · exact puNg (puZ hp h)
private lemma gP1 (p : ℕ) : gmP p 1 = -1 := by simp [gmP]
private lemma gP0 {p : ℕ} : gmP p 0 = 1 := by simp [gmP, gfc]
private lemma gPU {p : ℕ} (hp : p.Prime) (z : ℤ) : PUn p (gmP p z) := by
  unfold gmP; split_ifs
  · exact puNg (puPr hp _ _ fun j _ => gfU hp _)
  · exact puNg (puI (puPr hp _ _ fun j _ => gfU hp _))
private lemma gPS {p : ℕ} (hp : p.Prime) (z : ℤ) : gmP p (z + 1) = gfc p z * gmP p z := by
  by_cases hz : 1 ≤ z
  · unfold gmP; rw [if_pos (by omega), if_pos hz,
      show (z + 1 - 1).toNat = (z - 1).toNat + 1 by omega, prod_range_succ,
      show (1 : ℤ) + ((z - 1).toNat : ℤ) = z by omega]; ring
  · by_cases hz0 : z = 0
    · subst hz0; simp [gP1, gP0, gfc]
    · unfold gmP; rw [if_neg (by omega), if_neg hz,
        show (1 - z).toNat = (1 - (z + 1)).toNat + 1 by omega, prod_range_succ,
        show -(((1 - (z + 1)).toNat : ℤ)) = z by omega, mul_inv]
      have := (gfU hp z).1; field_simp
private def pres (p : ℕ) (x : ℚ) : ℕ := if (redQ p x).val = 0 then p else (redQ p x).val
private lemma qPr {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) : QCong x (pres p x) p 1 := by
  have : Fact p.Prime := ⟨hp⟩; simpa using qcA hp (qcRd hp (pSb hp hx (pN hp (pres p x))) (by
    rw [redQ_sub hp hx (pN hp (pres p x)), redQ_nat hp]
    by_cases h : (redQ p x).val = 0; · simp [pres, (ZMod.val_eq_zero _).mp h]
    · simp [pres, h])) (qcR hp (pres p x : ℚ))
private lemma prC {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : PInt p x) (hy : PInt p y)
    (h : QCong x y p 1) : pres p x = pres p y := by
  have h1 : redQ p x = redQ p y := by
    rcases h with ⟨u, v, hv, hxy⟩; rw [pow_one] at hxy; have hsub : redQ p (x - y) = 0 := by
      rw [redQ_eq_of_div hp hv (show x - y = ((p : ℤ) * u : ℤ) / (v : ℚ) by
        rw [hxy]; push_cast; rfl)]; simp
    rw [redQ_sub hp hx hy] at hsub; exact sub_eq_zero.mp hsub
  simp only [pres, h1]
private lemma gPR {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (z : ℤ) :
    gmP p z * gmP p (1 - z) = (-1 : ℚ) ^ pres p z := by
  have : Fact p.Prime := ⟨hp⟩; have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hsg : ∀ w : ℤ, (-1 : ℚ) ^ pres p ↑(w + 1) =
      (if (p : ℤ) ∣ w then 1 else -1) * (-1) ^ pres p w := fun w => by
    unfold pres; simp only [redQ_int hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.val_eq_zero]
    set v := (w : ZMod p).val; have hlt := ZMod.val_lt (w : ZMod p)
    have h1 : ((w + 1 : ℤ) : ZMod p).val = if v + 1 = p then 0 else v + 1 := by
      rw [Int.cast_add, Int.cast_one, ← ZMod.natCast_zmod_val (w : ZMod p),
        show (v : ZMod p) + 1 = ↑(v + 1) by push_cast; rfl]; split_ifs with h
      · simp [h]
      · exact ZMod.val_natCast_of_lt (by omega)
    change (-1 : ℚ) ^ (if ((w + 1 : ℤ) : ZMod p).val = 0 then p else _) =
      (if v = 0 then 1 else -1) * (-1) ^ (if v = 0 then p else v)
    rw [h1]; by_cases hv : v = 0
    · simp [hv, show 1 ≠ p by omega, ho.neg_one_pow]
    · rw [if_neg hv, if_neg hv]; by_cases he : v + 1 = p
      · rw [if_pos he, if_pos rfl, ho.neg_one_pow, show v = p - 1 by omega,
          Even.neg_one_pow (by rcases ho with ⟨k, rfl⟩; exact ⟨k, by omega⟩)]; ring
      · rw [if_neg he, if_neg (show v + 1 ≠ 0 by omega), pow_succ]; ring
  have hst : ∀ w : ℤ, gmP p (w + 1) * gmP p (1 - (w + 1)) =
      (if (p : ℤ) ∣ w then 1 else -1) * (gmP p w * gmP p (1 - w)) := fun w => by
    have h2 := gPS hp (-w); rw [show -w + 1 = 1 - w by ring] at h2
    rw [show 1 - (w + 1) = -w by ring, gPS hp w, h2,
      show gfc p w = (if (p : ℤ) ∣ w then 1 else -1) * gfc p (-w) by
        unfold gfc; simp only [dvd_neg]; split_ifs <;> push_cast <;> ring]
    have := (gfU hp (-w)).1; field_simp
  induction z using Int.induction_on with
  | zero => simp [gP0, gP1, pres, redQ_zero hp, ho.neg_one_pow]
  | succ k ih => rw [hst, ih, hsg]
  | pred k ih =>
    have hs := hst (-k - 1); have hg := hsg (-k - 1)
    rw [show -(k : ℤ) - 1 + 1 = -k by ring] at hs hg; rw [ih, hg] at hs
    exact mul_left_cancel₀ (by split_ifs <;> norm_num) hs.symm
private def fdf (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, k => f k
  | n + 1, k => fdf f n (k + 1) - fdf f n k
private lemma fdL (f g : ℕ → ℚ) : ∀ n k, fdf (fun i => f i * g i) n k =
    ∑ j ∈ range (n + 1), n.choose j * fdf f j k * fdf g (n - j) (k + j)
  | 0, _ => by simp [fdf]
  | n + 1, k => by
    simp only [fdf, fdL f g n]
    have hA : ∑ j ∈ range (n + 1), (n.choose j : ℚ) * fdf f j (k + 1) * fdf g (n - j) (k + 1 + j) =
        (∑ j ∈ range (n + 1), n.choose j * fdf f (j + 1) k * fdf g (n - j) (k + (j + 1))) +
        ∑ j ∈ range (n + 1), n.choose j * fdf f j k * fdf g (n - j) (k + (j + 1)) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by
        simp only [fdf, show k + 1 + j = k + (j + 1) by omega]; ring
    have hB : (∑ j ∈ range (n + 1), (n.choose j : ℚ) * fdf f j k * fdf g (n - j) (k + (j + 1))) -
        ∑ j ∈ range (n + 1), n.choose j * fdf f j k * fdf g (n - j) (k + j) =
        fdf f 0 k * fdf g (n + 1) k +
        ∑ j ∈ range (n + 1), n.choose (j + 1) * fdf f (j + 1) k * fdf g (n - j) (k + (j + 1)) := by
      rw [sum_range_succ', sum_range_succ', sum_range_succ _ n]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero, zero_add,
        Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_sub_add_comm, ← sum_sub_distrib]
      rw [add_comm, ← mul_sub]; congr 1; refine sum_congr rfl fun j hj => ?_
      rcases Nat.exists_eq_add_of_le (show 1 ≤ n - (j + 1) + 1 by omega) with ⟨_, _⟩
      rw [← mul_sub, show fdf g (n - (j + 1)) (k + (j + 1 + 1)) -
        fdf g (n - (j + 1)) (k + (j + 1)) = fdf g (n - j) (k + (j + 1)) by
          rw [← show n - (j + 1) + 1 = n - j by rw [mem_range] at hj; omega,
            show k + (j + 1 + 1) = k + (j + 1) + 1 by omega]; rfl]
    rw [hA, add_sub_assoc, hB, sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero,
      Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add, add_mul, sum_add_distrib]; ring
private lemma fdN (f : ℕ → ℚ) (k : ℕ) : f k = ∑ n ∈ range (k + 1), fdf f n 0 * k.choose n := by
  induction k generalizing f with
  | zero => simp [fdf]
  | succ k ih =>
    have hsh : ∀ n m, fdf (fun i => f (i + 1)) n m = fdf f n (m + 1) := fun n => by
      induction n with | zero => intro _; rfl | succ n hn => intro m; simp [fdf, hn]
    rw [ih (fun i => f (i + 1)), sum_range_succ' _ (k + 1)]
    simp only [hsh, show ∀ n, fdf f n 1 = fdf f (n + 1) 0 + fdf f n 0 from
      fun n => by simp [fdf], add_mul, sum_add_distrib, Nat.choose_succ_succ, Nat.cast_add,
      mul_add, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [sum_range_succ' (fun x => fdf f x 0 * k.choose x) k,
      sum_range_succ (fun n => fdf f (n + 1) 0 * k.choose (n + 1)) k]; simp; ring
private lemma gammaP_fdiff_qcong {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∀ n k : ℕ, QCong (fdf (fun i => gmP p ((a : ℤ) + (p : ℤ) * (i : ℤ))) n k) 0 p (gm n) := by
  have : Fact p.Prime := ⟨hp⟩; rcases hp.odd_of_ne_two (by omega) with ⟨mp, hmp⟩
  set g : ℕ → ℚ := fun i => gmP p ((a : ℤ) + (p : ℤ) * i)
  set c : ℕ → ℚ := fun i => ∏ j ∈ range p, gfc p ((a : ℤ) + j + (p : ℤ) * i)
  have hgstep : ∀ i, g (i + 1) = c i * g i := fun i => by
    have ht : ∀ t : ℕ, gmP p ((a : ℤ) + t + (p : ℤ) * i) =
        (∏ j ∈ range t, gfc p ((a : ℤ) + j + (p : ℤ) * i)) * g i := fun t => by
      induction t with
      | zero => simp [g]
      | succ t ih =>
        rw [show (a : ℤ) + ↑(t + 1) + (p : ℤ) * i = ((a : ℤ) + t + (p : ℤ) * i) + 1 by
          push_cast; ring, gPS hp, ih, prod_range_succ]; ring
    dsimp only [g, c]
    rw [show (a : ℤ) + (p : ℤ) * ↑(i + 1) = (a : ℤ) + p + (p : ℤ) * i by push_cast; ring]
    exact ht p
  have hflt : ∏ u ∈ (univ : Finset (ZMod p)).erase 0, (X + C u : (ZMod p)[X]) =
      X ^ (p - 1) - 1 := by
    set Q : (ZMod p)[X] := ∏ u ∈ (univ : Finset (ZMod p)).erase 0, (X + C u)
    have hcard : ((univ : Finset (ZMod p)).erase 0).card = p - 1 := by
      rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
    have hQm : Q.Monic := monic_prod_of_monic _ _ fun u _ => monic_X_add_C u
    have hQd : Q.natDegree = p - 1 := by
      rw [natDegree_prod_of_monic _ _ fun u _ => monic_X_add_C u]
      simp [hcard]
    refine sub_eq_zero.mp (by
      by_contra hne
      have h1 : (X ^ (p - 1) - 1 : (ZMod p)[X]).Monic := monic_X_pow_sub_C 1 (by omega)
      have h2 : (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree = p - 1 := natDegree_X_pow_sub_C
      have hdeg : (Q - (X ^ (p - 1) - 1)).natDegree < p - 1 :=
        (natDegree_lt_iff_degree_lt hne).mpr (by
          simpa [degree_eq_natDegree hQm.ne_zero, hQd] using degree_sub_lt_left
            (by rw [degree_eq_natDegree hQm.ne_zero, degree_eq_natDegree h1.ne_zero, hQd, h2])
            hQm.ne_zero (by rw [show Q.leadingCoeff = 1 from hQm, show (X ^ (p - 1) - 1 : (ZMod
              p)[X]).leadingCoeff = 1 from h1]))
      have hsub : (univ : Finset (ZMod p)).erase 0 ⊆ (Q - (X ^ (p - 1) - 1)).roots.toFinset := by
        intro u hu; rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_sub,
          eval_pow, eval_X, eval_one, ZMod.pow_card_sub_one_eq_one (mem_erase.mp hu).1, sub_self,
          sub_zero, eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hu).1, mem_univ _⟩)
          (by simp)
      have := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
      omega)
  have hfA : ∀ (u v : ℕ → ℚ) r s, fdf (fun i => u i + v i) r s = fdf u r s + fdf v r s :=
    fun u v r => by
      induction r with | zero => intro _; rfl | succ r ih => intro s; simp only [fdf, ih]; ring
  have hfS : ∀ (I : Finset ℕ) (u : ℕ → ℕ → ℚ) r s,
      fdf (fun i => ∑ d ∈ I, u d i) r s = ∑ d ∈ I, fdf (u d) r s := fun I u r s => by
    induction I using Finset.induction_on with
    | empty =>
      induction r generalizing s with | zero => simp [fdf] | succ r ih => rw [fdf, ih, ih]; simp
    | @insert d I hd ih => simp only [sum_insert hd]; rw [hfA, ih]
  have hfM : ∀ (α : ℚ) (u : ℕ → ℚ) r s, fdf (fun i => α * u i) r s = α * fdf u r s :=
    fun α u r => by
      induction r with | zero => intro _; rfl | succ r ih => intro s; simp only [fdf, ih]; ring
  have hfSh : ∀ (u : ℕ → ℚ) r k s, fdf u r (k + s) = fdf (fun i => u (k + i)) r s :=
    fun u r k => by
      induction r with | zero => intro _; rfl | succ r ih => intro s; simp [fdf, ← ih, add_assoc]
  have hfLt : ∀ r d s, d < r → fdf (fun i => (i : ℚ) ^ d) r s = 0 := fun r => by
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro d s hd; have h1 : fdf (fun i => (i : ℚ) ^ d) (r + 1) s =
          fdf (fun i => ∑ m ∈ range d, (d.choose m : ℚ) * (i : ℚ) ^ m) r s := by
        rw [fdf, show s + 1 = 1 + s by omega, hfSh (fun i => (i : ℚ) ^ d) r 1 s]
        have := hfA (fun i => ((1 + i : ℕ) : ℚ) ^ d) (fun i => (-1 : ℚ) * (i : ℚ) ^ d) r s
        rw [hfM] at this; rw [show fdf (fun i => ((1 + i : ℕ) : ℚ) ^ d) r s -
          fdf (fun i => (i : ℚ) ^ d) r s = _ from (by linarith : _ = _).trans this.symm]
        congr 1; ext i; have hb := add_pow (i : ℚ) 1 d; rw [sum_range_succ] at hb
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hb
        push_cast; linarith [show ((1 : ℚ) + i) ^ d = (i + 1) ^ d by ring,
          show ∑ x ∈ range d, (i : ℚ) ^ x * (d.choose x : ℚ) = ∑ x ∈ range d, (d.choose x : ℚ) * i ^
            x from
            sum_congr rfl fun _ _ => mul_comm _ _]
      rw [h1, hfS]; exact sum_eq_zero fun m hm => by
        rw [hfM, ih m s (by rw [mem_range] at hm; omega), mul_zero]
  have hfI : ∀ d r s, PInt p (fdf (fun t => (t : ℚ) ^ d) r s) := fun d r => by
    induction r with
    | zero => intro s; exact pPw hp (pN hp s) d
    | succ r ih => intro s; exact pSb hp (ih (s + 1)) (ih s)
  set wc : ℕ → ℕ := fun j => if j = 0 then 1 else if j = p - 1 then p - 1 else j + 1
  have hcm1 : ∀ j k, QCong (fdf (fun i => c i - 1) j k) 0 p (wc j) := fun j k => by
    set S := (range p).filter fun j : ℕ => ¬(p : ℤ) ∣ ((a : ℤ) + (j : ℤ) + (p : ℤ) * k)
    set P : ℤ[X] := -∏ j ∈ S, (X + C ((a : ℤ) + j + (p : ℤ) * k)) - 1
    have hbij : ∏ j ∈ S, (X + C (((a : ℤ) + j + (p : ℤ) * k : ℤ) : ZMod p) : (ZMod p)[X]) =
        ∏ u ∈ (univ : Finset (ZMod p)).erase 0, (X + C u) :=
      prod_bij (fun j _ => ((a : ℤ) + j + (p : ℤ) * k : ZMod p))
        (fun j hj => mem_erase.mpr ⟨fun h => (mem_filter.mp hj).2
          ((ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) + j + p * k) p).mp (by
            push_cast; simpa using h)), mem_univ _⟩)
        (fun j1 h1 j2 h2 h => by
          have := mem_range.mp (mem_filter.mp h1).1; have := mem_range.mp (mem_filter.mp h2).1
          rcases (ZMod.intCast_zmod_eq_zero_iff_dvd ((j1 : ℤ) - j2) p).mp
            (by push_cast at h ⊢; linear_combination h) with ⟨q, hq⟩
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq; omega)
        (fun u hu => ⟨(u - (a : ZMod p)).val, mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
          fun hd => (mem_erase.mp hu).1 (by
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
            push_cast at hz; simpa using hz)⟩, by push_cast; simp⟩)
        fun _ _ => by push_cast; rfl
    have hSc : S.card = p - 1 := by
      have h2 := congr_arg natDegree (hbij.trans hflt)
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _,
        show (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree = p - 1 from
          natDegree_X_pow_sub_C (n := p - 1) (r := (1 : ZMod p))] at h2
      rw [sum_congr rfl fun _ _ => natDegree_X_add_C _, sum_const, smul_eq_mul, mul_one] at h2
      exact h2
    have hPmap : P.map (Int.castRingHom (ZMod p)) = -X ^ (p - 1) := by
      rw [show Polynomial.map (Int.castRingHom (ZMod p)) P =
        -∏ j ∈ S, (X + C (((a : ℤ) + j + p * k : ℤ) : ZMod p)) - 1 by
          simp only [P, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_prod,
            Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
          congr 2; exact prod_congr rfl fun _ _ => by rw [Polynomial.map_C, eq_intCast],
        hbij, hflt]; ring
    have hPd : ∀ d ≥ p, P.coeff d = 0 := fun d hd => by
      rw [show P.coeff d = -(∏ j ∈ S, (X + C ((a : ℤ) + j + p * k))).coeff d by
        simp [P, coeff_one, show d ≠ 0 by omega], neg_eq_zero]
      exact coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
        rw [sum_congr rfl fun _ _ => natDegree_X_add_C _, sum_const, smul_eq_mul, mul_one]
        omega)
    have hce : ∀ s : ℕ, c (k + s) - 1 = ∑ d ∈ range p, ((P.coeff d : ℚ) * p ^ d) * (s : ℚ) ^ d :=
      fun s => by
        have h1 : c (k + s) = -∏ j ∈ S, ((a : ℚ) + j + p * k + p * s) := by
          dsimp only [c]; rw [← prod_filter_mul_prod_filter_not (range p)
            (fun j : ℕ => ¬(p : ℤ) ∣ ((a : ℤ) + (j : ℤ) + (p : ℤ) * k))]
          have hno : ∏ j ∈ (range p).filter (fun j : ℕ => ¬¬(p : ℤ) ∣ ((a : ℤ) + (j : ℤ) + (p : ℤ) *
            k)), gfc p ((a : ℤ) + j + (p : ℤ) * ↑(k + s)) = -1 := by
            simp only [not_not]; refine (prod_congr rfl fun j hj => gfc.eq_def _ _ ▸ if_pos (by
              push_cast; rw [mul_add, ← add_assoc]
              exact dvd_add (mem_filter.mp hj).2 (dvd_mul_right _ _))).trans ?_
            have hc1 := card_filter_add_card_filter_not (s := range p)
              fun j : ℕ => (p : ℤ) ∣ ((a : ℤ) + (j : ℤ) + (p : ℤ) * k)
            rw [prod_const, show ((range p).filter _).card = 1 by
              change _ + S.card = _ at hc1; rw [card_range, hSc] at hc1; omega, pow_one]
          have hyes : ∏ j ∈ S, gfc p ((a : ℤ) + j + (p : ℤ) * ↑(k + s)) =
              ∏ j ∈ S, ((a : ℚ) + j + p * k + p * s) := by
            refine (prod_congr rfl fun j hj => ?_).trans
              (by rw [prod_neg, hSc, Even.neg_one_pow ⟨mp, by omega⟩, one_mul])
            rw [gfc, if_neg fun hd => (mem_filter.mp hj).2 (by
              have h0 := dvd_sub hd (dvd_mul_right (p : ℤ) (s : ℤ))
              rwa [show ((a : ℤ) + j + p * ↑(k + s)) - p * s = a + j + p * k by
                push_cast; ring] at h0)]
            push_cast; ring
          rw [hyes, hno, mul_neg_one]
        have h2 : (P.map (Int.castRingHom ℚ)).eval ((p : ℚ) * s) = c (k + s) - 1 := by
          rw [h1]; simp only [P, Polynomial.map_sub, Polynomial.map_neg, Polynomial.map_prod,
            Polynomial.map_add, Polynomial.map_X, Polynomial.map_one,
            eval_sub, eval_neg, eval_prod, eval_add, eval_X, eval_one]; congr 2
          exact prod_congr rfl fun _ _ => by
            rw [Polynomial.map_C, eval_C, eq_intCast]; push_cast; ring
        have hdegP : (P.map (Int.castRingHom ℚ)).natDegree < p := by
          by_cases h0 : P.map (Int.castRingHom ℚ) = 0; · simp [h0, hp.pos]
          exact (natDegree_lt_iff_degree_lt h0).mpr ((degree_lt_iff_coeff_zero _ _).mpr
            fun n hn => by simp [coeff_map, hPd n hn])
        rw [← h2, eval_eq_sum_range' hdegP]
        exact sum_congr rfl fun d _ => by simp [coeff_map, mul_pow]; ring
    rw [show k = k + 0 by omega, hfSh _ j k 0, funext hce, hfS]
    simpa using qcSm hp (range p) _ (fun _ => 0) fun d hd => by
      rw [mem_range] at hd; rw [hfM]
      by_cases hlt : d < j; · rw [hfLt j d 0 hlt, mul_zero]; exact qcR hp 0
      by_cases hdp : d < p - 1
      · have hdv : (p : ℤ) ∣ P.coeff d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
          simpa [coeff_map, show d ≠ p - 1 by omega] using congr_arg (fun F => F.coeff d) hPmap)
        rcases hdv with ⟨q, hq⟩
        exact qcM hp (show wc j ≤ d + 1 by dsimp only [wc]; split_ifs <;> omega)
          (qcP.mpr ⟨q * fdf (fun t => (t : ℚ) ^ d) j 0, pMl hp (pZ hp q) (hfI d j 0),
            by rw [hq, pow_succ]; push_cast; ring⟩)
      · exact qcM hp (show wc j ≤ d by dsimp only [wc]; split_ifs <;> omega)
          (qcP.mpr ⟨P.coeff d * fdf (fun t => (t : ℚ) ^ d) j 0, pMl hp (pZ hp _) (hfI d j 0),
            by ring⟩)
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · intro _; exact qcZ.mpr (gPU hp _).2.1
    · intro k
      have hsh : ∀ r s, fdf g (r + 1) s = fdf (fun i => (c i - 1) * g i) r s := fun r => by
        induction r with
        | zero => intro s; simp only [fdf, hgstep]; ring
        | succ r ihr => intro s; rw [fdf, ihr, ihr]; rfl
      rw [hsh, fdL]; simpa using qcSm hp (range (n + 1)) _ (fun _ => 0) fun j hj => by
        rw [mem_range_succ_iff] at hj; rcases qcP.mp (hcm1 j k) with ⟨w1, hw1, he1⟩
        rcases qcP.mp (ih (n - j) (by omega) (k + j)) with ⟨w2, hw2, he2⟩
        have hge : gm (n + 1) ≤ wc j + gm (n - j) := by
          dsimp only [wc, gm]; split_ifs with h0 hp1
          · have := Nat.div_le_div_right (c := 5) (show n ≤ n + 1 by omega); omega
          · have h1 := Nat.div_le_div_right (c := 5) (show n - j + 5 ≤ n + 1 by omega)
            rw [Nat.add_div_right _ (by omega : 0 < 5)] at h1; omega
          · have := Nat.div_le_div_right (c := 5) (show n - j ≤ n + 1 by omega); omega
        refine qcP.mpr ⟨(n.choose j : ℚ) * p ^ (wc j + gm (n - j) - gm (n + 1)) * w1 * w2,
          pMl hp (pMl hp (pMl hp (pN hp _) (pPw hp (pN hp p) _)) hw1) hw2, ?_⟩
        rw [sub_zero] at he1 he2 ⊢; rw [he1, he2]; have hpw : (p : ℚ) ^ wc j * p ^ gm (n - j) =
            p ^ gm (n + 1) * p ^ (wc j + gm (n - j) - gm (n + 1)) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hge]
        linear_combination (n.choose j : ℚ) * w1 * w2 * hpw
private def gCf (p a n : ℕ) : ℚ := fdf (fun i => gmP p ((a : ℤ) + (p : ℤ) * (i : ℤ))) n 0
private def gEv (p N : ℕ) (x : ℚ) : ℚ :=
  let a := pres p x
  ∑ n ∈ range (N + 1), gCf p a n * qchoose ((x - (a : ℚ)) / (p : ℚ)) n
private lemma gEval_nat_shift {p N a k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ha : 1 ≤ a ∧ a ≤ p) :
    QCong (gEv p N ((a : ℚ) + (p : ℚ) * (k : ℚ)))
      (gmP p ((a : ℤ) + (p : ℤ) * (k : ℤ))) p (gm (N + 1)) := by
  have hpa : pres p ((a : ℚ) + (p : ℚ) * (k : ℚ)) = a := by
    have : Fact p.Prime := ⟨hp⟩; have hc : QCong ((a : ℚ) + (p : ℚ) * (k : ℚ)) (a : ℚ) p 1 := by
      rw [qcP]; exact ⟨k, pN hp k, by ring⟩
    rw [prC hp (pAd hp (pN hp a) (pMl hp (pN hp p) (pN hp k))) (pN hp a) hc]
    unfold pres; rw [redQ_nat hp a]; rcases eq_or_lt_of_le ha.2 with rfl | hlt
    · simp
    · rw [ZMod.val_natCast_of_lt hlt, if_neg (by omega)]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  unfold gEv; dsimp only; rw [hpa, show ((a : ℚ) + (p : ℚ) * (k : ℚ) - (a : ℚ)) / (p : ℚ) =
    (k : ℚ) by field_simp; ring]
  have hnewt := fdN (fun i => gmP p ((a : ℤ) + (p : ℤ) * (i : ℤ))) k
  simp only [qcN]; rw [hnewt]; by_cases hk : k ≤ N
  · refine qcE hp (sum_subset (range_mono (by omega)) fun n _ hn => ?_).symm
    simp only [mem_range] at hn; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · have hsub : ∑ n ∈ range (k + 1), gCf p a n * (k.choose n : ℚ) =
        (∑ n ∈ range (N + 1), gCf p a n * (k.choose n : ℚ)) +
        ∑ n ∈ Ico (N + 1) (k + 1), gCf p a n * (k.choose n : ℚ) :=
      (sum_range_add_sum_Ico _ (by omega)).symm
    change QCong _ (∑ n ∈ range (k + 1), gCf p a n * (k.choose n : ℚ)) p (gm (N + 1))
    rw [hsub]; refine qcS (by
      simpa using qcA hp (qcR hp _) (qcSm hp (Ico (N + 1) (k + 1)) _ (fun _ => 0) fun n hn => by
          rw [mem_Ico] at hn; simpa [gCf] using qcRt hp (pN hp _)
            (qcM hp (gmM hn.1) (gammaP_fdiff_qcong (a := a) hp hp3 n 0))))
private lemma gEC {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x y : ℚ}
    (hx : PInt p x) (hy : PInt p y) (hxy : QCong x y p (K + 1)) :
    QCong (gEv p N x) (gEv p N y) p K := by
  have ha : pres p y = pres p x := (prC hp hx hy (qcM hp (by omega) hxy)).symm
  set a := pres p x; have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hux : PInt p ((x - (a : ℚ)) / (p : ℚ)) := by
    rcases qcP.mp (qPr hp hx) with ⟨w, hw, he⟩
    rwa [show (x - (a : ℚ)) / (p : ℚ) = w by rw [he, pow_one]; field_simp]
  have huy : PInt p ((y - (a : ℚ)) / (p : ℚ)) := by
    rcases qcP.mp (ha ▸ qPr hp hy) with ⟨w, hw, he⟩
    rwa [show (y - (a : ℚ)) / (p : ℚ) = w by rw [he, pow_one]; field_simp]
  have huxy : QCong ((x - (a : ℚ)) / (p : ℚ)) ((y - (a : ℚ)) / (p : ℚ)) p K := by
    refine qcCp (d := 1) hp ?_
    simpa [pow_one, show (p : ℚ) * ((x - (a : ℚ)) / (p : ℚ)) = x - (a : ℚ) by field_simp,
      show (p : ℚ) * ((y - (a : ℚ)) / (p : ℚ)) = y - (a : ℚ) by field_simp, add_comm 1 K]
      using qcB hp hxy (qcR hp (a : ℚ))
  unfold gEv; dsimp only; rw [ha]; exact qcSm hp _ _ _ fun n _ =>
    cqC hp hp3 (gammaP_fdiff_qcong hp hp3 n 0) hux huy huxy
private lemma gEN {p N K m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    (hm : 1 ≤ m) : QCong (gEv p N (m : ℚ)) (gmP p (m : ℤ)) p K := by
  set a := if m % p = 0 then p else m % p; set k := (m - a) / p; have ha : 1 ≤ a ∧ a ≤ p := by
    dsimp only [a]; split_ifs with h
    · exact ⟨hp.pos, le_rfl⟩
    · exact ⟨by omega, le_of_lt (Nat.mod_lt m hp.pos)⟩
  have hm_eq : m = a + p * k := by
    have hd : p ∣ m - a := by
      dsimp only [a]; split_ifs with h
      · exact Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h) (dvd_refl p)
      · exact ⟨m / p, by have := Nat.div_add_mod m p; omega⟩
    have hle : a ≤ m := by
      dsimp only [a]; split_ifs with h
      · exact Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero h)
      · exact Nat.mod_le m p
    have : p * k = m - a := Nat.mul_div_cancel' hd; omega
  simpa [hm_eq] using qcM hp hK (gEval_nat_shift (N := N) hp hp3 ha (k := k))
private lemma pos_nat_approx_pint {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x) (K : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ QCong x (m : ℚ) p K := by
  rcases naP hp hx K with ⟨m, hm⟩
  refine ⟨m + p ^ K, by linarith [Nat.pow_pos (n := K) hp.pos], qcT hp hm ?_⟩
  rw [qcP]; exact ⟨-1, pNg (p1 hp), by push_cast; ring⟩
private lemma gE1 {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1)) :
    QCong (gEv p N 1) (-1) p K := by
  simpa [gP1] using gEN (N := N) hp hp3 hK (m := 1) le_rfl
private lemma gEU {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x : ℚ} (hx : PInt p x) :
    PUn p (gEv p N x) := by
  rcases pos_nat_approx_pint hp hx 2 with ⟨m, hm1, hxm⟩; exact puQ hp (gPU hp m)
    (qcT hp (gEC hp hp3 hx (pN hp m) hxm)
      (gEN hp hp3 (show 1 ≤ gm (N + 1) from le_trans (by rfl : 1 ≤ gm 1) (gmM (by omega))) hm1))
private lemma gES {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {x : ℚ} (hx : PInt p x) [Decidable (QCong x 0 p 1)] :
    QCong (gEv p N (x + 1)) ((if QCong x 0 p 1 then -1 else -x) * gEv p N x) p K := by
  classical
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · have hfp : PInt p (if QCong x 0 p 1 then -1 else -x) := by
      split_ifs; · exact pNg (p1 hp)
      · exact pNg hx
    exact qcP.mpr ⟨_, pSb hp (gEU (N := N) hp hp3 (pAd hp hx (p1 hp))).2.1
      (pMl hp hfp (gEU (N := N) hp hp3 hx).2.1), by simp⟩
  · rcases pos_nat_approx_pint hp hx (K + 1) with ⟨m, hm1, hxm⟩
    have h1 := qcT hp (gEC hp hp3 (pAd hp hx (p1 hp))
      (pN hp (m + 1)) (by push_cast; exact qcA hp hxm (qcR hp 1)))
      (gEN hp hp3 hK (m := m + 1) (by omega))
    push_cast at h1; rw [gPS hp (m : ℤ)] at h1; have h2 := qcT hp (gEC hp hp3 hx (pN hp m) hxm)
      (gEN hp hp3 hK hm1)
    have hdvd_iff : QCong x 0 p 1 ↔ (p : ℤ) ∣ (m : ℤ) := by
      have hxm1 := qcM hp (show 1 ≤ K + 1 by omega) hxm
      constructor
      · intro h
        have hm0 : QCong (m : ℚ) 0 p 1 := qcT hp (qcS hxm1) h
        rcases hm0 with ⟨u, v, hv, he⟩; rw [sub_zero, pow_one] at he
        have hq : (m : ℚ) * v = (p : ℚ) * u := by have := v_ne_zero hv; field_simp at he; linarith
        have hd : (p : ℤ) ∣ (m : ℤ) * v := ⟨u, by exact_mod_cast hq⟩
        exact ((iPr hp).dvd_or_dvd hd).resolve_right hv
      · rintro ⟨q, hq⟩
        refine qcT hp hxm1 ⟨q, 1, ndS (m := 1) (by omega) (by omega), ?_⟩
        rw [sub_zero, pow_one]; have : (m : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hq
        rw [this]; ring
    have hgf : QCong (gfc p (m : ℤ)) (if QCong x 0 p 1 then -1 else -x) p K := by
      unfold gfc; by_cases h : QCong x 0 p 1
      · rw [if_pos h, if_pos (hdvd_iff.mp h)]; exact qcR hp (-1)
      · rw [if_neg h, if_neg (mt hdvd_iff.mpr h)]
        exact qcNg (qcS (qcM hp (by omega) hxm))
    exact qcT hp h1 (qcMl hp (gfU hp m).2.1 (gEU (N := N) hp hp3 hx).2.1 hgf (qcS h2))
private lemma gER {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {x : ℚ} (hx : PInt p x) :
    QCong (gEv p N x * gEv p N (1 - x)) ((-1 : ℚ) ^ pres p x) p K := by
  rcases pos_nat_approx_pint hp hx (K + 1) with ⟨m, hm1, hxm⟩; set M : ℕ := m + p ^ (K + 1)
  set m' : ℕ := p ^ (K + 1) + 1 - m; set R : ℕ := (m + 1) * p ^ (K + 1) + 1 - m
  have hR1 : 1 ≤ R := by
    have : 1 ≤ p ^ (K + 1) := Nat.pow_pos hp.pos
    have : m ≤ (m + 1) * p ^ (K + 1) := le_trans (by omega : m ≤ m + 1) (Nat.le_mul_of_pos_right _
      this)
    omega
  have h1x : QCong (1 - x) (R : ℚ) p (K + 1) := by
    have hR : (R : ℚ) = (1 - (m : ℚ)) + ((m : ℚ) + 1) * (p : ℚ) ^ (K + 1) := by
      have hle : m ≤ (m + 1) * p ^ (K + 1) + 1 := by
        have := Nat.le_mul_of_pos_right (m + 1) (Nat.pow_pos (n := K + 1) hp.pos); omega
      rw [Nat.cast_sub hle]; push_cast; ring
    refine qcT hp (qcB hp (qcR hp 1) hxm) ?_
    rw [hR, qcP]; exact ⟨-((m : ℚ) + 1), pNg (pAd hp (pN hp m) (p1 hp)), by ring⟩
  have h1 := qcT hp (gEC hp hp3 hx (pN hp m) hxm) (gEN hp hp3 hK hm1)
  have h2 := gEC (N := N) hp hp3 (pSb hp (p1 hp) hx) (pN hp R) h1x
  have h3 : QCong (gEv p N (1 - (m : ℚ))) (gmP p (1 - (m : ℤ))) p K := by
    clear hxm h1 h2 h1x hR1 R m' M
    classical
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have hs := gES (N := N) hp hp3 hK (x := 0) (p0 hp)
        rw [zero_add, if_pos (qcR hp 0)] at hs; have h1' := qcT hp (qcS hs) (gE1 hp hp3 hK)
        simpa [gP0] using qcNg h1'
      · have ihk := ih hk
        have hx' : PInt p (1 - ((k + 1 : ℕ) : ℚ)) := pSb hp (p1 hp) (pN hp _)
        have hs := gES (N := N) hp hp3 hK hx'
        rw [show 1 - ((k + 1 : ℕ) : ℚ) + 1 = 1 - (k : ℚ) by push_cast; ring] at hs
        have hgs := gPS hp (-(k : ℤ))
        rw [show -(k : ℤ) + 1 = 1 - (k : ℤ) by ring] at hgs; classical
        have hgf_eq : (if QCong (1 - ((k + 1 : ℕ) : ℚ)) 0 p 1 then (-1 : ℚ)
            else -(1 - ((k + 1 : ℕ) : ℚ))) = gfc p (-(k : ℤ)) := by
          rw [show 1 - ((k + 1 : ℕ) : ℚ) = -((k : ℚ)) by push_cast; ring]
          unfold gfc; simp only [dvd_neg]
          have hiff : QCong (-(k : ℚ)) 0 p 1 ↔ (p : ℤ) ∣ (k : ℤ) := by
            constructor
            · rintro ⟨u, v, hv, he⟩; rw [sub_zero, pow_one] at he
              have hq : (k : ℚ) * v = (p : ℚ) * (-u) := by
                have := v_ne_zero hv; field_simp at he; linarith
              exact ((iPr hp).dvd_or_dvd ⟨-u, by exact_mod_cast hq⟩).resolve_right hv
            · rintro ⟨q, hq⟩; refine ⟨-q, 1, ndS (m := 1) (by omega) (by omega), ?_⟩
              have : (k : ℚ) = (p : ℚ) * (q : ℚ) := by exact_mod_cast hq
              rw [sub_zero, pow_one, this]; push_cast; ring
          by_cases hd : (p : ℤ) ∣ (k : ℤ)
          · rw [if_pos (hiff.mpr hd), if_pos hd]
          · rw [if_neg (mt hiff.mp hd), if_neg hd]; push_cast; ring
        rw [hgf_eq] at hs; rw [hgs] at ihk
        simpa [show 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by push_cast; ring] using
          qcCu hp (gfU hp (-(k : ℤ))) (qcT hp (qcS hs) ihk)
  have h2' := qcT hp (gEC hp hp3 (pSb hp (p1 hp) hx)
    (pSb hp (p1 hp) (pN hp m)) (qcB hp (qcR hp 1) hxm)) h3
  have hpr : pres p x = pres p (m : ℚ) := prC hp hx (pN hp m) (qcM hp (by omega) hxm)
  rw [hpr, ← Int.cast_natCast m, ← gPR hp (by omega) (m : ℤ)]
  exact qcMl hp (gEU (N := N) hp hp3 hx).2.1 (gPU hp _).2.1 h1 h2'
private lemma gEI {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {x : ℚ} (hx : PInt p x) :
    QCong (gEv p N x)⁻¹ ((-1 : ℚ) ^ pres p x * gEv p N (1 - x)) p K := by
  have hu := gEU (N := N) hp hp3 hx; refine qcCu hp hu ?_
  rw [mul_inv_cancel₀ hu.1, show gEv p N x * ((-1 : ℚ) ^ pres p x * gEv p N (1 - x)) =
    (-1 : ℚ) ^ pres p x * (gEv p N x * gEv p N (1 - x)) by ring]
  have hr := qcL hp (pPw hp (pNg (p1 hp)) (pres p x)) (gER (N := N) hp hp3 hK hx)
  have hsq1 : (-1 : ℚ) ^ pres p x * (-1 : ℚ) ^ pres p x = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨pres p x, rfl⟩
  exact qcS (qcT hp hr (qcE hp hsq1))
private lemma gEP {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {x : ℚ} (hx : PInt p x) (n : ℕ) [DecidablePred (fun j : ℕ => ¬ QCong (x + (j : ℚ)) 0 p 1)] :
    QCong (∏ j ∈ (range n).filter (fun j : ℕ => ¬ QCong (x + (j : ℚ)) 0 p 1), (x + (j : ℚ)))
      ((-1 : ℚ) ^ n * gEv p N (x + (n : ℚ)) * (gEv p N x)⁻¹) p K := by
  classical
  induction n with
  | zero =>
    simpa [mul_inv_cancel₀ (gEU (N := N) hp hp3 hx).1] using qcR hp (1 : ℚ)
  | succ n ih =>
    have hxn : PInt p (x + (n : ℚ)) := pAd hp hx (pN hp n); have hs := gES (N := N) hp hp3 hK hxn
    rw [show x + (n : ℚ) + 1 = x + ((n + 1 : ℕ) : ℚ) by push_cast; ring] at hs
    have hux := gEU (N := N) hp hp3 hx; have huxn := gEU (N := N) hp hp3 hxn
    rw [range_add_one, filter_insert]; by_cases hc : QCong (x + (n : ℚ)) 0 p 1
    · rw [if_neg (not_not.mpr hc)]; rw [if_pos hc] at hs
      refine qcT hp ih ?_
      have h1 := qcRt hp hux.2.2 (qcL hp (pPw hp (pNg (p1 hp)) (n + 1)) (qcS hs))
      exact qcT hp (qcE hp (by rw [pow_succ]; ring)) h1
    · rw [if_pos hc, prod_insert (by simp)]; rw [if_neg hc] at hs
      have h1 := qcL hp hxn ih; refine qcT hp h1 ?_; have h2 := qcRt hp hux.2.2
        (qcL hp (pPw hp (pNg (p1 hp)) (n + 1)) (qcS hs))
      exact qcT hp (qcE hp (by rw [pow_succ]; ring)) h2

/-! #### Teichmueller-type exponential `tEval` and signless Morita duplication -/
private def tEv (N : ℕ) (b x : ℚ) : ℚ := ∑ n ∈ range (N + 1), (b - 1) ^ n * qchoose x n
private lemma bsQ {p : ℕ} (hp : p.Prime) {b : ℚ} (hb : QCong (b - 1) 0 p 1)
    (n : ℕ) : QCong ((b - 1) ^ n) 0 p n := by
  rcases qcP.mp hb with ⟨w, hw, he⟩; rw [sub_zero, pow_one] at he
  rw [qcP]; exact ⟨w ^ n, pPw hp hw n, by rw [sub_zero, he, mul_pow]⟩
private lemma tEN {p N : ℕ} (hp : p.Prime) {b : ℚ} (hb : QCong (b - 1) 0 p 1) (k : ℕ) :
    QCong (tEv N b (k : ℚ)) (b ^ k) p (N + 1) := by
  have hbin : b ^ k = ∑ n ∈ range (k + 1), (b - 1) ^ n * (k.choose n : ℚ) := by
    have := add_pow (b - 1) 1 k; rw [sub_add_cancel] at this; rw [this]
    exact sum_congr rfl fun n _ => by ring
  unfold tEv; simp only [qcN]; rw [hbin]; by_cases hk : k ≤ N
  · refine qcE hp (sum_subset (range_mono (by omega)) fun n _ hn => ?_).symm
    simp only [mem_range] at hn; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  · rw [← sum_range_add_sum_Ico _ (show N + 1 ≤ k + 1 by omega)]
    have htail : QCong (∑ n ∈ Ico (N + 1) (k + 1), (b - 1) ^ n * (k.choose n : ℚ))
        0 p (N + 1) := by
      simpa using qcSm hp (Ico (N + 1) (k + 1)) _ (fun _ => 0) fun n hn => by
        rw [mem_Ico] at hn; simpa using qcRt hp (pN hp _) (qcM hp hn.1 (bsQ hp hb n))
    exact qcS (by simpa using qcA hp (qcR hp _) htail)
private lemma tEC {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) {b x y : ℚ}
    (hb : QCong (b - 1) 0 p 1) (hx : PInt p x) (hy : PInt p y) (hxy : QCong x y p K) :
    QCong (tEv N b x) (tEv N b y) p K :=
  qcSm hp _ _ _ fun n _ => cqC hp hp3 (qcM hp (gmL n) (bsQ hp hb n)) hx hy hxy
private lemma tEU {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {b x : ℚ}
    (hb : QCong (b - 1) 0 p 1) (hx : PInt p x) : PUn p (tEv N b x) := by
  have hbu : PUn p b := puQ hp (pu1 hp) (by simpa using qcA hp hb (qcR hp 1))
  rcases naP hp hx 1 with ⟨k, hxk⟩; exact puQ hp (puP hp hbu k)
    (qcT hp (tEC hp hp3 hb hx (pN hp k) hxk) (qcM hp (by omega) (tEN hp hb k)))
private lemma tEA {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {b x y : ℚ} (hb : QCong (b - 1) 0 p 1) (hx : PInt p x) (hy : PInt p y) :
    QCong (tEv N b (x + y)) (tEv N b x * tEv N b y) p K := by
  rcases naP hp hx K with ⟨k1, h1⟩; rcases naP hp hy K with ⟨k2, h2⟩
  have hbu : PInt p b := pQc hp (p1 hp) (by simpa using qcA hp hb (qcR hp 1))
  have hl := qcT hp (tEC hp hp3 hb (pAd hp hx hy) (pN hp (k1 + k2))
    (by push_cast; exact qcA hp h1 h2))
    (qcM hp (le_trans hK (gmL _)) (tEN hp hb (k1 + k2)))
  have hr1 := qcT hp (tEC hp hp3 hb hx (pN hp k1) h1) (qcM hp (le_trans hK (gmL _)) (tEN hp hb k1))
  have hr2 := qcT hp (tEC hp hp3 hb hy (pN hp k2) h2) (qcM hp (le_trans hK (gmL _)) (tEN hp hb k2))
  rw [pow_add] at hl; have hbp : PInt p b := pQc hp (p1 hp) (by simpa using qcA hp hb (qcR hp 1))
  exact qcT hp hl (qcS (qcMl hp (tEU (N := N) hp hp3 hb hx).2.1 (pPw hp hbp k2) hr1 hr2))
private lemma tENg {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {b x : ℚ} (hb : QCong (b - 1) 0 p 1) (hx : PInt p x) :
    QCong (tEv N b (-x)) (tEv N b x)⁻¹ p K := by
  have hu := tEU (N := N) hp hp3 hb hx; refine qcCu hp hu ?_; rw [mul_inv_cancel₀ hu.1]
  have ha := tEA (N := N) hp hp3 hK hb hx (pNg hx); have h0 : tEv N b 0 = 1 := by
    unfold tEv; rw [sum_eq_single 0]
    · simp [qchoose]
    · intro n _ hn; rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩
      rw [qcF, prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ m)) (by simp), zero_div, mul_zero]
    · simp
  rw [add_neg_cancel, h0] at ha; exact qcS ha
private lemma tEM {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {b1 b2 x : ℚ} (hb1 : QCong (b1 - 1) 0 p 1) (hb2 : QCong (b2 - 1) 0 p 1) (hx : PInt p x) :
    QCong (tEv N b1 x * tEv N b2 x) (tEv N (b1 * b2) x) p K := by
  have hp1 : PInt p b1 := pQc hp (p1 hp) (by simpa using qcA hp hb1 (qcR hp 1))
  have hp2 : PInt p b2 := pQc hp (p1 hp) (by simpa using qcA hp hb2 (qcR hp 1))
  have hb12 : QCong (b1 * b2 - 1) 0 p 1 := by
    have := qcMl hp hp1 (p1 hp) (by simpa using qcA hp hb1 (qcR hp 1))
      (by simpa using qcA hp hb2 (qcR hp 1))
    simpa using qcB hp this (qcR hp 1)
  rcases naP hp hx K with ⟨k, hxk⟩; have h1 := qcT hp (tEC hp hp3 hb1 hx (pN hp k) hxk)
    (qcM hp (le_trans hK (gmL _)) (tEN hp hb1 k))
  have h2 := qcT hp (tEC hp hp3 hb2 hx (pN hp k) hxk) (qcM hp (le_trans hK (gmL _)) (tEN hp hb2 k))
  have h12 := qcT hp (tEC hp hp3 hb12 hx (pN hp k) hxk)
    (qcM hp (le_trans hK (gmL _)) (tEN hp hb12 k))
  exact qcT hp (qcMl hp (tEU (N := N) hp hp3 hb1 hx).2.1
    (pPw hp hp2 k) h1 h2) (by rw [← mul_pow]; exact qcS h12)
private lemma tEH {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {b x : ℚ} (hb : QCong (b - 1) 0 p 1) (hx : PInt p x) :
    QCong (tEv N (b ^ 2) (x / 2)) (tEv N b x) p K := by
  have hb2 : QCong (b ^ 2 - 1) 0 p 1 := by
    rw [show b ^ 2 - 1 = (b + 1) * (b - 1) by ring]
    have hbp : PInt p b := pQc hp (p1 hp) (by simpa using qcA hp hb (qcR hp 1))
    simpa using qcL hp (pAd hp hbp (p1 hp)) hb
  have hx2 : PInt p (x / 2) := pDv hp hx (ndS (m := 2) (by omega) (by omega))
  rcases naP hp hx2 K with ⟨k, hxk⟩; have hxk2 : QCong x ((2 * k : ℕ) : ℚ) p K := by
    simpa [show (2 : ℚ) * (x / 2) = x by ring, Nat.cast_mul] using qcL hp (pZ hp 2) hxk
  have h1 := qcT hp (tEC hp hp3 hb2 hx2 (pN hp k) hxk)
    (qcM hp (le_trans hK (gmL _)) (tEN hp hb2 k))
  have h2 := qcT hp (tEC hp hp3 hb hx (pN hp (2 * k)) hxk2)
    (qcM hp (le_trans hK (gmL _)) (tEN hp hb (2 * k)))
  rw [← pow_mul] at h1; exact qcT hp h1 (qcS h2)
private lemma gED {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    (n : ℕ) : QCong (gEv p N (n + 1) * gEv p N (n + 1 / 2))
      (gEv p N (2 * n + 1) * gEv p N (1 / 2) * 2⁻¹ ^ (2 * n - 2 * n / p)) p K := by
  classical
  have h2u : PUn p 2 := puZ hp (ndS (m := 2) (by omega) (by omega))
  have h12 : PInt p (1 / 2) := by simpa using h2u.2.2
  induction n with
  | zero => simp [qcR hp]
  | succ n ih =>
    have hn1 := pAd hp (pN hp n) (p1 hp); have hnh := pAd hp (pN hp n) h12
    have h21 := pAd hp (pMl hp (pZ hp 2) (pN hp n)) (p1 hp)
    have h22 : PInt p (2 * n + 2) := by simpa [add_assoc, one_add_one_eq_two] using pAd hp h21 (p1
      hp)
    have s1 := gES (N := N) hp hp3 hK hn1; have sh := gES (N := N) hp hp3 hK hnh
    have sa := gES (N := N) hp hp3 hK h21; have sb := gES (N := N) hp hp3 hK h22
    rw [show (n : ℚ) + 1 + 1 = ↑(n + 1) + 1 by push_cast; ring] at s1
    rw [show (n : ℚ) + 1 / 2 + 1 = ↑(n + 1) + 1 / 2 by push_cast; ring] at sh
    rw [show (2 : ℤ) * (n : ℚ) + 1 + 1 = 2 * n + 2 by push_cast; ring] at sa
    rw [show 2 * (n : ℚ) + 2 + 1 = 2 * ↑(n + 1) + 1 by push_cast; ring] at sb
    have i1 : QCong (2 * (n : ℚ) + 1) 0 p 1 ↔ p ∣ 2 * n + 1 := by simpa using qcNt hp (k := 2 * n +
      1)
    have ih' : QCong ((n : ℚ) + 1 / 2) 0 p 1 ↔ p ∣ 2 * n + 1 := by
      rw [← i1, show 2 * (n : ℚ) + 1 = 2 * (n + 1 / 2) by ring]
      exact ⟨fun h => by simpa using qcL hp h2u.2.1 h, fun h => qcCu hp h2u (by simpa using h)⟩
    have i2b : QCong (2 * (n : ℚ) + 2) 0 p 1 ↔ p ∣ 2 * n + 2 := by simpa using qcNt hp (k := 2 * n +
      2)
    have i2 : QCong ((n : ℚ) + 1) 0 p 1 ↔ p ∣ 2 * n + 2 := by
      rw [show (n : ℚ) + 1 = ↑(n + 1) by push_cast; ring, qcNt hp, show 2 * n + 2 = 2 * (n + 1) by
        omega]
      exact ⟨fun h => dvd_mul_of_dvd_right h 2, fun h => (hp.dvd_mul.mp h).resolve_left
        fun h2 => absurd (Nat.le_of_dvd (by omega) h2) (by omega)⟩
    have hds : ∀ m, (m + 1) / p = m / p + if p ∣ m + 1 then 1 else 0 := fun m => by
      have := Nat.div_add_mod m p; have := Nat.mod_lt m hp.pos; split_ifs with hd
      · rcases hd with ⟨q, hq⟩; rw [hq, Nat.mul_div_cancel_left q hp.pos]
        rcases q with _ | q; · simp at hq
        rw [show m = (p - 1) + p * q by simp [mul_add] at hq; omega,
          Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega)]; omega
      · have : m % p + 1 < p := by
          by_contra; exact hd ⟨m / p + 1, by rw [mul_add, mul_one]; omega⟩
        rw [show m + 1 = (m % p + 1) + p * (m / p) by omega, Nat.add_mul_div_left _ _ hp.pos,
          Nat.div_eq_of_lt this, zero_add, add_zero]
    set e := (if p ∣ 2 * n + 1 then 0 else 1) + if p ∣ 2 * n + 2 then 0 else 1
    have hex : 2 * (n + 1) - 2 * (n + 1) / p = 2 * n - 2 * n / p + e := by
      have := Nat.div_le_self (2 * n) p
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, hds (2 * n + 1), hds (2 * n)]; dsimp [e]
      split_ifs <;> omega
    have hf : ∀ x, PInt p x → ∀ P : Prop, [Decidable P] → PInt p (if P then -1 else -x) :=
      fun _ hx _ _ => by split_ifs; exacts [pNg (p1 hp), pNg hx]
    have hrat : (if QCong ((n : ℚ) + 1) 0 p 1 then -1 else -((n : ℚ) + 1)) *
        (if QCong ((n : ℚ) + 1 / 2) 0 p 1 then -1 else -((n : ℚ) + 1 / 2)) =
        (if QCong (2 * (n : ℚ) + 2) 0 p 1 then -1 else -(2 * (n : ℚ) + 2)) *
        (if QCong (2 * (n : ℚ) + 1) 0 p 1 then -1 else -(2 * (n : ℚ) + 1)) * 2⁻¹ ^ e := by
      simp only [i1, ih', i2, i2b, e]; by_cases p ∣ 2 * n + 1 <;> by_cases p ∣ 2 * n + 2 <;>
        simp [*] <;> ring
    refine qcT hp (qcMl hp (gEU hp hp3 (by exact_mod_cast pN hp (n + 2))).2.1
        (pMl hp (hf _ hnh _) (gEU hp hp3 hnh).2.1) s1 sh)
      (qcT hp (qcT hp (qcE hp (by ring)) (qcL hp (pMl hp (hf _ hn1 _) (hf _ hnh _)) ih)) ?_)
    have hc := pMl hp (gEU (N := N) hp hp3 h12).2.1 (pPw hp h2u.2.2 (2 * n - 2 * n / p + e))
    rw [hrat, hex]; rw [pow_add] at hc ⊢
    exact qcT hp (qcE hp (by push_cast; ring)) (qcT hp (qcRt hp hc
      (qcS (qcT hp sb (qcL hp (hf _ h22 _) sa)))) (qcE hp (by ring)))
private lemma gEval_dup {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {u : ℚ} (hu : PInt p u) :
    let b2 : ℚ := 2 ^ (p - 1); let c0 : ℚ := tEv N b2 (1 / 2) * 2⁻¹ ^ ((p - 1) / 2)
    QCong (gEv p N ((1 - p * u) / 4) * gEv p N ((3 - p * u) / 4))
      (c0 * gEv p N ((1 - p * u) / 2) * gEv p N (1 / 2) * tEv N b2 (u / 2)) p K := by
  classical
  intro b2 c0; set m := (p - 1) / 2
  have h2m : p = 2 * m + 1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega); have h4 := ndM hp h2 h2
  have h2u : PUn p 2 := puZ hp h2; have h12 : PInt p (1 / 2) := by simpa using h2u.2.2
  have hb2 : QCong (b2 - 1) 0 p 1 := qcP.mpr ⟨fq p 2, fqP hp h2, by
    have := pow_pred_eq_fq hp 2; dsimp [b2]; push_cast at this; linarith⟩
  set ep := if m % 2 = 0 then 1 else 2
  rcases naP hp (pDv hp (pSb hp (pDv hp (pNg (pAd hp hu (p1 hp))) h2)
    (pN hp ep)) h2) (K + 1) with ⟨t, ht⟩
  set q := 2 * t + ep; have hqu : QCong (-(u + 1) / 2) q p (K + 1) := qcT hp (qcE hp (by ring))
    (qcT hp (qcA hp (qcL hp h2u.2.1 ht) (qcR hp (ep : ℚ))) (qcE hp (by dsimp [q]; push_cast; ring)))
  have huq : QCong u (-(2 * (q : ℚ) + 1)) p (K + 1) := qcT hp (qcE hp (by ring))
    (qcNg (qcA hp (qcL hp h2u.2.1 hqu) (qcR hp 1)))
  set n := (q * p + m + 1) / 2; have h2n : 2 * n = q * p + m + 1 := by
    have : (q * p + m + 1) % 2 = 0 := by
      rw [Nat.add_assoc, Nat.add_mod, Nat.mul_mod, show p % 2 = 1 by omega]; dsimp [q,
        ep]; split_ifs <;> omega
    omega
  have hn1 : 1 ≤ n := by have : 1 ≤ q := by dsimp [q, ep]; split_ifs <;> omega
                         nlinarith
  have hc1 : QCong ((1 - p * u) / 4) n p (K + 1) := by
    have h4n : 4 * (n : ℚ) = 1 + p * (2 * q + 1) := by exact_mod_cast (show 4 * n = 1 + p * (2 * q +
      1) by linarith)
    have hpu : QCong (1 - p * u) (4 * n) p (K + 2) := by
      rw [h4n]; exact qcT hp (qcE hp (by ring)) (qcT hp (qcA hp (qcR hp 1) (qcNg (qcMp huq))) (qcE
        hp (by ring)))
    exact qcT hp (qcE hp (by ring)) (qcT hp (qcRt hp (pIv h4) (qcM hp (by omega) hpu)) (qcE hp (by
      ring)))
  have hc2 : QCong ((3 - p * u) / 4) (n + 1 / 2) p (K + 1) :=
    qcT hp (qcE hp (by ring)) (qcA hp hc1 (qcR hp (1 / 2)))
  have hc3 : QCong ((1 - p * u) / 2) (2 * n) p (K + 1) := by
    simpa [show 2 * ((1 - p * u) / 4) = (1 - p * u) / 2 by ring] using qcL hp h2u.2.1 hc1
  have hd := gED (N := N) hp hp3 hK (n - 1)
  have hsh := gES (N := N) hp hp3 hK (pAd hp (pN hp (n - 1)) h12)
  have hs2 := gES (N := N) hp hp3 hK (pAd hp (pMl hp h2u.2.1 (pN hp (n - 1))) (p1 hp))
  have h2n1e : 2 * ((n - 1 : ℕ) : ℚ) + 1 = ↑(2 * n - 1) := by
    rw [Nat.cast_sub hn1, Nat.cast_sub (by omega)]; push_cast; ring
  have hnd : ¬p ∣ 2 * n - 1 := fun h => by
    rw [show 2 * n - 1 = p * q + m by rw [mul_comm p q]; omega] at h
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_right p q)).mp h); omega
  have hnd2 : ¬QCong (2 * ↑(n - 1) + 1) 0 p 1 := by rw [h2n1e, qcNt hp]; exact hnd
  have hndh : ¬QCong (↑(n - 1) + (1 / 2 : ℚ)) 0 p 1 := fun h => hnd2 (by
    exact qcT hp (qcE hp (show 2 * ((n - 1 : ℕ) : ℚ) + 1 = 2 * (↑(n - 1) + 1 / 2) by ring)) (by
      simpa only [mul_zero] using qcL hp h2u.2.1 h))
  have hex : 2 * (n - 1) - 2 * (n - 1) / p = q * (p - 1) + m - 1 := by
    rw [show 2 * (n - 1) / p = q by
      rw [show 2 * (n - 1) = (m - 1) + p * q by rw [mul_comm p q]; omega,
        Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]]
    have : q * p = q * (p - 1) + q := by
      conv_lhs => rw [show p = p - 1 + 1 by omega, mul_add, mul_one]
    omega
  rw [show (↑(n - 1) : ℚ) + 1 = n by rw [Nat.cast_sub hn1]; ring, hex] at hd
  rw [if_neg hndh,
    show (↑(n - 1) : ℚ) + 1 / 2 + 1 = n + 1 / 2 by rw [Nat.cast_sub hn1]; ring] at hsh
  rw [if_neg hnd2, show 2 * (↑(n - 1) : ℚ) + 1 + 1 = 2 * n by rw [Nat.cast_sub hn1]; ring] at hs2
  have hpw : (2 : ℚ)⁻¹ * 2⁻¹ ^ (q * (p - 1) + m - 1) = 2⁻¹ ^ m * (b2 ^ q)⁻¹ := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), pow_add, mul_comm]; congr 1; simp [b2, ←
      pow_mul, mul_comm]
  have hd' : QCong (gEv p N n * gEv p N (n + 1 / 2))
      (gEv p N (2 * n) * gEv p N (1 / 2) * (2⁻¹ ^ m * (b2 ^ q)⁻¹)) p K :=
    qcT hp (qcL hp (gEU hp hp3 (pN hp n)).2.1 hsh)
      (qcT hp (qcE hp (by ring)) (qcT hp (qcL hp (pMl hp h2u.2.2 (h2n1e ▸ (puNg (puN hp hnd)).2.1))
        hd)
        (qcT hp (qcE hp (by ring)) (qcT hp (qcRt hp (pMl hp (pMl hp h2u.2.2
          (gEU hp hp3 h12).2.1) (pPw hp h2u.2.2 _)) (qcS hs2))
          (qcE hp (by rw [← hpw]; ring))))))
  have hvP : PInt p (-(u + 1) / 2) := pDv hp (pNg (pAd hp hu (p1 hp))) h2
  have hb2q : PUn p (b2 ^ q) := puP hp (puQ hp (pu1 hp) (by simpa using qcA hp hb2 (qcR hp 1))) q
  have htq : QCong (tEv N b2 (1 / 2) * tEv N b2 (u / 2)) (b2 ^ q)⁻¹ p K :=
    qcT hp (by have ha := qcS (tEA (N := N) hp hp3 hK hb2 h12 (pDv hp hu h2))
               rwa [show (1 / 2 : ℚ) + u / (2 : ℤ) = -(-(u + 1) / 2) by push_cast; ring] at ha)
      (qcT hp (tENg hp hp3 hK hb2 hvP) (qcI hp (tEU hp hp3 hb2 hvP) hb2q
        (qcT hp (tEC hp hp3 hb2 hvP (pN hp q) (qcM hp (by omega) hqu))
          (qcM hp (hK.trans (gmL _)) (tEN hp hb2 q)))))
  have p1' := pDv hp (pSb hp (p1 hp) (pMl hp (pN hp p) hu)) h4
  have p2' := pDv hp (pSb hp (pZ hp 3) (pMl hp (pN hp p) hu)) h4
  have p3' := pDv hp (pSb hp (p1 hp) (pMl hp (pN hp p) hu)) h2
  have hg : ∀ x, PInt p x → PInt p (gEv p N x) := fun _ h => (gEU hp hp3 h).2.1
  exact qcT hp (qcMl hp (hg _ p1') (hg _ (pAd hp (pN hp n) h12))
      (gEC hp hp3 p1' (pN hp n) hc1) (gEC hp hp3 p2' (pAd hp (pN hp n) h12) hc2))
    (qcT hp hd' (qcT hp (qcE hp (by ring)) (qcT hp (qcMl hp
      (pMl hp (hg _ (pMl hp h2u.2.1 (pN hp n))) (pMl hp (hg _ h12) (pPw hp h2u.2.2 m)))
      (pMl hp (tEU hp hp3 hb2 h12).2.1 (tEU hp hp3 hb2 (pDv hp hu h2)).2.1)
      (qcRt hp (pMl hp (hg _ h12) (pPw hp h2u.2.2 m))
        (qcS (gEC hp hp3 p3' (pMl hp h2u.2.1 (pN hp n)) hc3))) (qcS htq))
      (qcE hp (by dsimp [c0]; ring)))))

/-! #### Truncated jet polynomials in `(X, y)` mod `(p^K, y^3)` and contraction -/
private abbrev Jet := ℚ × ℚ × ℚ
private abbrev JPl := ℕ → Jet
private def jZ : Jet := (0, 0, 0)
private def jOn : Jet := (1, 0, 0)
private def jA (a b : Jet) : Jet := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
private def jB (a b : Jet) : Jet := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
private def jSc (c : ℚ) (a : Jet) : Jet := (c * a.1, c * a.2.1, c * a.2.2)
private def jM (a b : Jet) : Jet :=
  (a.1 * b.1, a.1 * b.2.1 + a.2.1 * b.1, a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1)
private def jEv (a : Jet) (y : ℚ) : ℚ := a.1 + a.2.1 * y + a.2.2 * y ^ 2
private def JCg (p e : ℕ) (a : Jet) : Prop :=
  QCong a.1 0 p e ∧ QCong a.2.1 0 p e ∧ QCong a.2.2 0 p e
private lemma jC0 {p : ℕ} (hp : p.Prime) (e : ℕ) : JCg p e jZ := ⟨qcR hp 0, qcR hp 0, qcR hp 0⟩
private lemma jCM {p e1 e2 : ℕ} (hp : p.Prime) (h : e1 ≤ e2) {a : Jet}
    (ha : JCg p e2 a) : JCg p e1 a :=
  ⟨qcM hp h ha.1, qcM hp h ha.2.1, qcM hp h ha.2.2⟩
private lemma jCA {p e : ℕ} (hp : p.Prime) {a b : Jet}
    (ha : JCg p e a) (hb : JCg p e b) : JCg p e (jA a b) :=
  ⟨by simpa [jA] using qcA hp ha.1 hb.1, by simpa [jA] using qcA hp ha.2.1 hb.2.1,
   by simpa [jA] using qcA hp ha.2.2 hb.2.2⟩
private lemma jCB {p e : ℕ} (hp : p.Prime) {a b : Jet}
    (ha : JCg p e a) (hb : JCg p e b) : JCg p e (jB a b) :=
  ⟨by simpa [jB] using qcB hp ha.1 hb.1, by simpa [jB] using qcB hp ha.2.1 hb.2.1,
   by simpa [jB] using qcB hp ha.2.2 hb.2.2⟩
private lemma jCS {p e1 e2 : ℕ} (hp : p.Prime) {c : ℚ} {a : Jet}
    (hc : QCong c 0 p e1) (ha : JCg p e2 a) : JCg p (e1 + e2) (jSc c a) := by
  have hm : ∀ {x : ℚ}, QCong x 0 p e2 → QCong (c * x) 0 p (e1 + e2) := fun hx => by
    rcases qcP.mp hc with ⟨u, hu, he1⟩; rcases qcP.mp hx with ⟨v, hv, he2⟩
    rw [sub_zero] at he1 he2; rw [qcP]
    exact ⟨u * v, pMl hp hu hv, by rw [sub_zero, he1, he2, pow_add]; ring⟩
  exact ⟨hm ha.1, hm ha.2.1, hm ha.2.2⟩
private lemma jCMl {p e1 e2 : ℕ} (hp : p.Prime) {a b : Jet}
    (ha : JCg p e1 a) (hb : JCg p e2 b) : JCg p (e1 + e2) (jM a b) := by
  have hm : ∀ {x y : ℚ}, QCong x 0 p e1 → QCong y 0 p e2 → QCong (x * y) 0 p (e1 + e2) :=
    fun {x y} hx hy => (jCS (a := (y, y, y)) hp hx ⟨hy, hy, hy⟩).1
  refine ⟨hm ha.1 hb.1, by simpa [jM] using qcA hp (hm ha.1 hb.2.1) (hm ha.2.1 hb.1), ?_⟩
  simpa [jM] using qcA hp (qcA hp (hm ha.1 hb.2.2) (hm ha.2.1 hb.2.1)) (hm ha.2.2 hb.1)
private lemma jE0 (y : ℚ) : jEv jZ y = 0 := by simp [jEv, jZ]
private lemma jE1 (y : ℚ) : jEv jOn y = 1 := by simp [jEv, jOn]
private lemma jEA (a b : Jet) (y : ℚ) : jEv (jA a b) y = jEv a y + jEv b y := by
  simp only [jEv, jA]; ring
private lemma jEB (a b : Jet) (y : ℚ) : jEv (jB a b) y = jEv a y - jEv b y := by
  simp only [jEv, jB]; ring
private lemma jES (c : ℚ) (a : Jet) (y : ℚ) : jEv (jSc c a) y = c * jEv a y := by
  simp only [jEv, jSc]; ring
private lemma jEQ {p e : ℕ} (hp : p.Prime) {a : Jet} {y : ℚ}
    (ha : JCg p e a) (hy : PInt p y) : QCong (jEv a y) 0 p e := by
  unfold jEv; simpa using qcA hp (qcA hp ha.1 (qcRt hp hy ha.2.1)) (qcRt hp (pPw hp hy 2) ha.2.2)
private lemma jEP {p : ℕ} (hp : p.Prime) {a : Jet} {y : ℚ}
    (ha : JCg p 0 a) (hy : PInt p y) : PInt p (jEv a y) :=
  qcZ.mp (jEQ hp ha hy)
private lemma jEM {p K r : ℕ} (hp : p.Prime) (hK : K ≤ 3 * r) {a b : Jet} {y : ℚ}
    (ha : JCg p 0 a) (hb : JCg p 0 b) (hy : QCong y 0 p r) :
    QCong (jEv (jM a b) y) (jEv a y * jEv b y) p K := by
  rcases qcP.mp hy with ⟨w, hw, hye⟩; rw [sub_zero] at hye
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  have hdiff : jEv (jM a b) y - jEv a y * jEv b y =
      -y ^ 3 * (a.2.1 * b.2.2 + a.2.2 * b.2.1 + a.2.2 * b.2.2 * y) := by
    simp only [jEv, jM]; ring
  refine qcM hp hK (qcP.mpr ?_)
  refine ⟨-w ^ 3 * (a.2.1 * b.2.2 + a.2.2 * b.2.1 + a.2.2 * b.2.2 * y), pMl hp (pNg (pPw hp hw 3))
      (pAd hp (pAd hp (pMl hp (qcZ.mp ha.2.1) (qcZ.mp hb.2.2))
        (pMl hp (qcZ.mp ha.2.2) (qcZ.mp hb.2.1)))
        (pMl hp (pMl hp (qcZ.mp ha.2.2) (qcZ.mp hb.2.2)) hyp)), ?_⟩
  rw [hdiff, hye]; ring
private def jSm {ι : Type*} (s : Finset ι) (f : ι → Jet) : Jet :=
  (∑ i ∈ s, (f i).1, ∑ i ∈ s, (f i).2.1, ∑ i ∈ s, (f i).2.2)
private lemma jCSm {p e : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → Jet)
    (hf : ∀ i ∈ s, JCg p e (f i)) : JCg p e (jSm s f) :=
  ⟨by simpa [jSm] using qcSm hp s _ (fun _ => 0) fun i hi => (hf i hi).1,
   by simpa [jSm] using qcSm hp s _ (fun _ => 0) fun i hi => (hf i hi).2.1,
   by simpa [jSm] using qcSm hp s _ (fun _ => 0) fun i hi => (hf i hi).2.2⟩
private lemma jESm {ι : Type*} (s : Finset ι) (f : ι → Jet) (y : ℚ) :
    jEv (jSm s f) y = ∑ i ∈ s, jEv (f i) y := by
  simp only [jEv, jSm, sum_mul, ← sum_add_distrib]
private def jpZ : JPl := fun _ => jZ
private def jpCn (a : Jet) : JPl := fun i => if i = 0 then a else jZ
private def jpL (c0 cy cX : ℚ) : JPl :=
  fun i => if i = 0 then (c0, cy, 0) else if i = 1 then (cX, 0, 0) else jZ
private def jpSub (P Q : JPl) : JPl := fun i => jB (P i) (Q i)
private def jpSc (c : ℚ) (P : JPl) : JPl := fun i => jSc c (P i)
private def jpSm {ι : Type*} (s : Finset ι) (F : ι → JPl) : JPl := fun i => jSm s fun k => F k i
private def jpM (N : ℕ) (P Q : JPl) : JPl :=
  fun i => if i ≤ N then jSm (range (i + 1)) (fun j => jM (P j) (Q (i - j))) else jZ
private def jpE (N : ℕ) (P : JPl) (y x : ℚ) : ℚ := ∑ i ∈ range (N + 1), jEv (P i) y * x ^ i
private def JSl (p : ℕ) (P : JPl) : Prop := ∀ i, JCg p (sl i) (P i)
private lemma jSC {p : ℕ} (hp : p.Prime) {a : Jet} (ha : JCg p 0 a) : JSl p (jpCn a) := fun i => by
  unfold jpCn; split_ifs with h; · subst h; exact ha
  · exact jC0 hp _
private lemma jSL {p : ℕ} (hp : p.Prime) {c0 cy cX : ℚ}
    (h0 : PInt p c0) (hy : PInt p cy) (hX : QCong cX 0 p 1) :
    JSl p (jpL c0 cy cX) := fun i => by
  unfold jpL; split_ifs with h1 h2
  · subst h1; exact ⟨qcZ.mpr h0, qcZ.mpr hy, qcR hp 0⟩
  · subst h2; exact ⟨hX, qcR hp 0, qcR hp 0⟩
  · exact jC0 hp _
private lemma jSS {p : ℕ} (hp : p.Prime) {c : ℚ} {P : JPl}
    (hc : PInt p c) (hP : JSl p P) : JSl p (jpSc c P) := fun i => by
  simpa [jpSc] using jCS hp (qcZ.mpr hc) (hP i)
private lemma jSSm {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) (F : ι → JPl)
    (hF : ∀ k ∈ s, JSl p (F k)) : JSl p (jpSm s F) :=
  fun i => jCSm hp s _ fun k hk => hF k hk i
private lemma jSM {p : ℕ} (hp : p.Prime) (N : ℕ) {P Q : JPl}
    (hP : JSl p P) (hQ : JSl p Q) : JSl p (jpM N P Q) := fun i => by
  unfold jpM; split_ifs with hi
  · refine jCSm hp _ _ fun j hj => ?_
    rw [mem_range_succ_iff] at hj
    exact jCM hp (by have := slA j (i - j); rwa [Nat.add_sub_of_le hj] at this)
      (jCMl hp (hP j) (hQ (i - j)))
  · exact jC0 hp _
private lemma jpEP {p N : ℕ} (hp : p.Prime) {P : JPl} {y x : ℚ}
    (hP : ∀ i ≤ N, JCg p 0 (P i)) (hy : PInt p y) (hx : PInt p x) :
    PInt p (jpE N P y x) :=
  pSm hp _ _ fun i hi => pMl hp (jEP hp (hP i (mem_range_succ_iff.mp hi)) hy) (pPw hp hx i)
private lemma jpEB (N : ℕ) (P Q : JPl) (y x : ℚ) :
    jpE N (jpSub P Q) y x = jpE N P y x - jpE N Q y x := by
  simp only [jpE, jpSub, jEB, sub_mul, sum_sub_distrib]
private lemma jpES (N : ℕ) (c : ℚ) (P : JPl) (y x : ℚ) :
    jpE N (jpSc c P) y x = c * jpE N P y x := by
  simp only [jpE, jpSc, jES, mul_assoc, mul_sum]
private lemma jpESm {ι : Type*} (s : Finset ι) (N : ℕ) (F : ι → JPl) (y x : ℚ) :
    jpE N (jpSm s F) y x = ∑ k ∈ s, jpE N (F k) y x := by
  simp only [jpE, jpSm, jESm, sum_mul]; exact sum_comm
private lemma jpEC (N : ℕ) (a : Jet) (y x : ℚ) : jpE N (jpCn a) y x = jEv a y := by
  unfold jpE jpCn; rw [sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi, jE0]
  · simp
private lemma jpEL {N : ℕ} (hN : 1 ≤ N) (c0 cy cX y x : ℚ) :
    jpE N (jpL c0 cy cX) y x = c0 + cy * y + cX * x := by
  have hsub : jpE N (jpL c0 cy cX) y x = ∑ i ∈ range 2, jEv (jpL c0 cy cX i) y * x ^ i :=
    (sum_subset (range_mono (by omega)) fun i _ hi => by
      simp only [mem_range] at hi
      rw [jpL, if_neg (by omega), if_neg (by omega), jE0, zero_mul]).symm
  rw [hsub, sum_range_succ, sum_range_succ, sum_range_zero]; simp [jpL, jEv]
private lemma jpEMx {p N K r : ℕ} (hp : p.Prime) (hK : K ≤ 3 * r) {P Q : JPl} {y x : ℚ}
    (hP : ∀ i ≤ N, JCg p 0 (P i)) (hQ : ∀ i ≤ N, JCg p 0 (Q i))
    (hsupp : ∀ i ≤ N, ∀ j ≤ N, N < i + j → QCong (jEv (P i) y * jEv (Q j) y) 0 p K)
    (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpM N P Q) y x) (jpE N P y x * jpE N Q y x) p K := by
  have h1 : QCong (jpE N (jpM N P Q) y x) (∑ i ∈ range (N + 1),
        (∑ j ∈ range (i + 1), jEv (P j) y * jEv (Q (i - j)) y) * x ^ i) p K := by
    refine qcSm hp _ _ _ fun i hi => ?_
    rw [mem_range_succ_iff] at hi; rw [jpM, if_pos hi, jESm]
    exact qcRt hp (pPw hp hx i) (qcSm hp _ _ _ fun j hj => by
      rw [mem_range_succ_iff] at hj; exact jEM hp hK (hP j (by omega)) (hQ (i - j) (by omega)) hy)
  set B := range (N + 1) ×ˢ range (N + 1); have hprod : jpE N P y x * jpE N Q y x =
      ∑ uv ∈ B.filter (fun uv => uv.1 + uv.2 ≤ N),
        jEv (P uv.1) y * jEv (Q uv.2) y * x ^ (uv.1 + uv.2) +
      ∑ uv ∈ B.filter (fun uv => ¬ uv.1 + uv.2 ≤ N),
        jEv (P uv.1) y * jEv (Q uv.2) y * x ^ (uv.1 + uv.2) := by
    rw [sum_filter_add_sum_filter_not, jpE, jpE, sum_mul_sum, ← sum_product']
    exact sum_congr rfl fun uv _ => by rw [pow_add]; ring
  have hlo : (∑ i ∈ range (N + 1),
        (∑ j ∈ range (i + 1), jEv (P j) y * jEv (Q (i - j)) y) * x ^ i) =
      ∑ uv ∈ B.filter (fun uv => uv.1 + uv.2 ≤ N),
        jEv (P uv.1) y * jEv (Q uv.2) y * x ^ (uv.1 + uv.2) := by
    simp only [sum_mul]; rw [sum_sigma']; refine sum_bij (fun s _ => (s.2, s.1 - s.2)) ?_ ?_ ?_ ?_
    · intro s hs; simp only [B, mem_sigma, mem_range_succ_iff,
        mem_filter, mem_product] at hs ⊢; omega
    · intro a ha b hb h; simp only [mem_sigma, mem_range_succ_iff, Prod.mk.injEq] at ha hb h
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      dsimp only at ha hb h; have : a2 = b2 := h.1; subst this; have : a1 = b1 := by omega
      subst this; rfl
    · intro uv huv; simp only [B, mem_filter, mem_product, mem_range_succ_iff] at huv
      exact ⟨⟨uv.1 + uv.2, uv.1⟩, mem_sigma.mpr
        ⟨mem_range_succ_iff.mpr huv.2, mem_range_succ_iff.mpr (Nat.le_add_right _ _)⟩,
        by simp⟩
    · intro s hs; simp only [mem_sigma, mem_range_succ_iff] at hs
      rw [Nat.add_sub_of_le hs.2]
  have hhi : QCong (∑ uv ∈ B.filter (fun uv => ¬ uv.1 + uv.2 ≤ N),
      jEv (P uv.1) y * jEv (Q uv.2) y * x ^ (uv.1 + uv.2)) 0 p K := by
    simpa using qcSm hp _ _ (fun _ => 0) fun uv huv => by
      simp only [B, mem_filter, mem_product, mem_range_succ_iff] at huv
      simpa using qcRt hp (pPw hp hx _) (hsupp uv.1 huv.1.1 uv.2 huv.1.2 (by omega))
  rw [hprod, ← hlo]; exact qcT hp h1 (qcS (by simpa using qcA hp (qcR hp _) hhi))
private lemma jpEM {p N K r : ℕ} (hp : p.Prime) (hKr : K ≤ 3 * r)
    (hKN : K ≤ sl (N + 1)) {P Q : JPl} {y x : ℚ}
    (hP : JSl p P) (hQ : JSl p Q) (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpM N P Q) y x) (jpE N P y x * jpE N Q y x) p K := by
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  refine jpEMx hp hKr (fun i _ => jCM hp (Nat.zero_le _) (hP i))
    (fun i _ => jCM hp (Nat.zero_le _) (hQ i)) (fun i _ j _ hij => ?_) hy hx
  have h1 := jEQ hp (hP i) hyp; have h2 := jEQ hp (hQ j) hyp
  have h12 := (jCS (a := (jEv (Q j) y, 0, 0)) hp h1 ⟨h2, qcR hp 0, qcR hp 0⟩).1
  exact qcM hp (le_trans hKN (le_trans (slM (by omega : N + 1 ≤ i + j)) (slA i j))) h12
private def jpFl (N : ℕ) (u0 cy cX st : ℚ) : ℕ → JPl
  | 0 => jpCn jOn
  | n + 1 => jpM N (jpFl N u0 cy cX st n) (jpL (u0 - st * n) cy cX)
private lemma jpFP {p N : ℕ} (hp : p.Prime) {u0 cy cX st : ℚ}
    (hu0 : PInt p u0) (hcy : PInt p cy) (hcX : PInt p cX) (hst : PInt p st) :
    ∀ n ≤ N, (∀ i, JCg p 0 (jpFl N u0 cy cX st n i)) ∧ (∀ i, n < i → jpFl N u0 cy cX st n i = jZ) ∧
      ∀ K r (y x : ℚ), K ≤ 3 * r → QCong y 0 p r → PInt p x →
        QCong (jpE N (jpFl N u0 cy cX st n) y x)
          (∏ j ∈ range n, (u0 + cy * y + cX * x - st * j)) p K := fun n => by
  induction n with
  | zero =>
    exact fun _ => ⟨fun _ => by unfold jpFl jpCn; split_ifs
                                exacts [⟨qcZ.mpr (p1 hp), qcR hp 0, qcR hp 0⟩, jC0 hp 0],
      fun i hi => by simp [jpFl, jpCn, hi.ne'],
      fun _ _ _ _ _ _ _ => by simp [jpFl, jpEC, jE1, qcR hp]⟩
  | succ n ih =>
    intro hn; rcases ih (by omega) with ⟨hpi, hsp, hev⟩
    have hLp : ∀ i, JCg p 0 (jpL (u0 - st * n) cy cX i) := fun _ => by
      unfold jpL; split_ifs
      exacts [⟨qcZ.mpr (pSb hp hu0 (pMl hp hst (pN hp n))), qcZ.mpr hcy, qcR hp 0⟩,
        ⟨qcZ.mpr hcX, qcR hp 0, qcR hp 0⟩, jC0 hp 0]
    have hLs : ∀ i, 1 < i → jpL (u0 - st * n) cy cX i = jZ := fun i hi => by
      simp [jpL, show i ≠ 0 by omega, show i ≠ 1 by omega]
    refine ⟨fun i => by simp only [jpFl, jpM]; split_ifs
                        exacts [jCSm hp _ _ fun j _ => by simpa using jCMl hp (hpi j) (hLp _),
                          jC0 hp 0],
      fun i hi => by
        simp only [jpFl, jpM]; split_ifs; swap; · rfl
        have h0 : ∀ j ∈ range (i + 1), jM (jpFl N u0 cy cX st n j)
            (jpL (u0 - st * n) cy cX (i - j)) = jZ := fun j hj => by
          rw [mem_range_succ_iff] at hj
          by_cases h : n < j <;> [rw [hsp j h]; rw [hLs _ (by omega)]] <;> simp [jM, jZ]
        exact Prod.ext (sum_eq_zero fun j hj => congr_arg Prod.fst (h0 j hj))
          (Prod.ext (sum_eq_zero fun j hj => congr_arg (·.2.1) (h0 j hj))
            (sum_eq_zero fun j hj => congr_arg (·.2.2) (h0 j hj))),
      fun K r y x hKr hy hx => by
        have hyp := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
        rw [prod_range_succ]; exact qcT hp (jpEMx hp hKr (fun i _ => hpi i)
          (fun i _ => hLp i) (fun i _ j _ _ => by
            by_cases h : n < i <;> [rw [hsp i h]; rw [hLs j (by omega)]] <;>
              simp [jE0, qcR hp]) hy hx)
          (by rw [show jpE N (jpL (u0 - st * n) cy cX) y x =
                u0 + cy * y + cX * x - st * n by rw [jpEL (by omega)]; ring]
              exact qcRt hp (pSb hp (pAd hp (pAd hp hu0 (pMl hp hcy hyp)) (pMl hp hcX hx))
                (pMl hp hst (pN hp n))) (hev K r y x hKr hy hx))⟩
private def jpSr (N : ℕ) (c : ℕ → ℚ) (u0 cy cX : ℚ) : JPl :=
  jpSm (range (N + 1)) fun n => jpSc (c n / (n.factorial : ℚ)) (jpFl N u0 cy cX 1 n)
private lemma jSSr {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {c : ℕ → ℚ}
    (hc : ∀ n, QCong (c n) 0 p (gm n)) {u0 cy cX : ℚ}
    (hu0 : PInt p u0) (hcy : PInt p cy) (hcX : PInt p cX) :
    JSl p (jpSr N c u0 cy cX) := fun i => by
  refine jCSm hp _ _ fun n hn => ?_
  rw [mem_range_succ_iff] at hn
  rcases jpFP (N := N) hp hu0 hcy hcX (p1 hp) n hn with ⟨hpi, hsp, _⟩; by_cases hni : n < i
  · simp only [jpSc, hsp i hni, jSc, jZ, mul_zero]; exact jC0 hp _
  · exact jCM hp (by simpa using slM (show i ≤ n by omega)) (jCS hp (qcDF hp hp3 n (hc n)) (hpi i))
private lemma jpESr {p N K r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hKr : K ≤ 3 * r)
    {c : ℕ → ℚ} (hc : ∀ n, QCong (c n) 0 p (gm n)) {u0 cy cX y x : ℚ}
    (hu0 : PInt p u0) (hcy : PInt p cy) (hcX : PInt p cX)
    (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpSr N c u0 cy cX) y x)
      (∑ n ∈ range (N + 1), c n * qchoose (u0 + cy * y + cX * x) n) p K := by
  rw [jpSr, jpESm]; refine qcSm hp _ _ _ fun n hn => ?_
  rw [mem_range_succ_iff] at hn; rw [jpES, qcF, ← mul_div_assoc, mul_div_right_comm]
  have hcf : PInt p (c n / (n.factorial : ℚ)) :=
    qcZ.mp (qcM hp (Nat.zero_le _) (qcDF hp hp3 n (hc n)))
  exact qcL hp hcf (by simpa using (jpFP hp hu0 hcy hcX (p1 hp) n hn).2.2 K r y x hKr hy hx)
private def jpGm (p N : ℕ) (x0 cy cX : ℚ) : JPl :=
  let a := pres p x0
  jpSr N (gCf p a) ((x0 - (a : ℚ)) / (p : ℚ)) cy cX
private def jpGI (p N : ℕ) (x0 cy cX : ℚ) : JPl :=
  jpSc ((-1 : ℚ) ^ pres p x0) (jpGm p N (1 - x0) (-cy) (-cX))
private def jpTc (N : ℕ) (b cy cX : ℚ) : JPl := jpSr N (fun n => (b - 1) ^ n) 0 cy cX
private lemma u0P {p : ℕ} (hp : p.Prime) {x0 : ℚ} (hx0 : PInt p x0) :
    PInt p ((x0 - (pres p x0 : ℚ)) / (p : ℚ)) := by
  rcases qcP.mp (qPr hp hx0) with ⟨w, hw, he⟩
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rwa [show (x0 - (pres p x0 : ℚ)) / (p : ℚ) = w by rw [he, pow_one]; field_simp]
private lemma jSG {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x0 cy cX : ℚ}
    (hx0 : PInt p x0) (hcy : PInt p cy) (hcX : PInt p cX) :
    JSl p (jpGm p N x0 cy cX) :=
  jSSr hp hp3 (fun n => gammaP_fdiff_qcong hp hp3 n 0) (u0P hp hx0) hcy hcX
private lemma jSGI {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {x0 cy cX : ℚ}
    (hx0 : PInt p x0) (hcy : PInt p cy) (hcX : PInt p cX) :
    JSl p (jpGI p N x0 cy cX) :=
  jSS hp (pPw hp (pNg (p1 hp)) _) (jSG hp hp3 (pSb hp (p1 hp) hx0) (pNg hcy) (pNg hcX))
private lemma jST {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) {b cy cX : ℚ}
    (hb : QCong (b - 1) 0 p 1) (hcy : PInt p cy) (hcX : PInt p cX) :
    JSl p (jpTc N b cy cX) :=
  jSSr hp hp3 (fun n => qcM hp (gmL n) (bsQ hp hb n)) (p0 hp) hcy hcX
private lemma jpEG {p N K r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hKr : K ≤ 3 * r)
    {x0 cy cX y x : ℚ} (hx0 : PInt p x0) (hcy : PInt p cy) (hcX : PInt p cX)
    (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpGm p N x0 cy cX) y x) (gEv p N (x0 + (p : ℚ) * (cy * y + cX * x))) p K := by
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  have hlin : PInt p (cy * y + cX * x) := pAd hp (pMl hp hcy hyp) (pMl hp hcX hx)
  have hpa : pres p (x0 + (p : ℚ) * (cy * y + cX * x)) = pres p x0 :=
    prC hp (pAd hp hx0 (pMl hp (pN hp p) hlin)) hx0 (qcP.mpr ⟨_, hlin, by ring⟩)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have harg : (x0 - (pres p x0 : ℚ)) / (p : ℚ) + cy * y + cX * x =
      (x0 + (p : ℚ) * (cy * y + cX * x) - (pres p x0 : ℚ)) / (p : ℚ) := by field_simp; ring
  have hs := jpESr (N := N) (K := K) (c := gCf p (pres p x0)) hp hp3 hKr
    (fun n => gammaP_fdiff_qcong (a := pres p x0) hp hp3 n 0)
    (u0P hp hx0) hcy hcX hy hx
  unfold gEv; dsimp only; rwa [hpa, ← harg]
private lemma jpEGI {p N K r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hKr : K ≤ 3 * r) (hKN : K ≤ gm (N + 1))
    {x0 cy cX y x : ℚ} (hx0 : PInt p x0) (hcy : PInt p cy) (hcX : PInt p cX)
    (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpGI p N x0 cy cX) y x) (gEv p N (x0 + (p : ℚ) * (cy * y + cX * x)))⁻¹ p K := by
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  have hlin : PInt p (cy * y + cX * x) := pAd hp (pMl hp hcy hyp) (pMl hp hcX hx)
  have hxp : PInt p (x0 + (p : ℚ) * (cy * y + cX * x)) := pAd hp hx0 (pMl hp (pN hp p) hlin)
  have hpa : pres p (x0 + (p : ℚ) * (cy * y + cX * x)) = pres p x0 :=
    prC hp hxp hx0 (qcP.mpr ⟨_, hlin, by ring⟩)
  unfold jpGI; rw [jpES]; have hg := jpEG (N := N) (K := K) hp hp3 hKr (pSb hp (p1 hp) hx0)
    (pNg hcy) (pNg hcX) hy hx
  rw [show 1 - x0 + (p : ℚ) * (-cy * y + -cX * x) =
      1 - (x0 + (p : ℚ) * (cy * y + cX * x)) by ring] at hg
  have hi := gEI (N := N) hp hp3 hKN hxp; rw [hpa] at hi
  exact qcT hp (qcL hp (pPw hp (pNg (p1 hp)) _) hg) (qcS hi)
private lemma jpET {p N K r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hKr : K ≤ 3 * r)
    {b cy cX y x : ℚ} (hb : QCong (b - 1) 0 p 1) (hcy : PInt p cy) (hcX : PInt p cX)
    (hy : QCong y 0 p r) (hx : PInt p x) :
    QCong (jpE N (jpTc N b cy cX) y x) (tEv N b (cy * y + cX * x)) p K := by
  simpa [jpTc, tEv, zero_add] using jpESr (N := N) (K := K) hp hp3 hKr
    (fun n => qcM hp (gmL n) (bsQ hp hb n)) (p0 hp) hcy hcX hy hx
private def jpGo (p N : ℕ) (a0 : ℚ) : JPl :=
  jpSm (range (N + 1)) fun k => jpSc (a0⁻¹ * (-p * a0⁻¹) ^ k) (jpFl N 0 1 2 0 k)
private lemma jpGP {p N : ℕ} (hp : p.Prime) {a0 : ℚ} (ha0 : PUn p a0) :
    JSl p (jpGo p N a0) ∧ ∀ K r (y x : ℚ), K ≤ 3 * r → K ≤ N + 1 →
      QCong y 0 p r → PInt p x → QCong (jpE N (jpGo p N a0) y x) (a0 + p * (y + 2 * x))⁻¹ p K := by
  have hZ := jpFP (N := N) (u0 := 0) (cy := 1) (cX := 2) (st := 0) hp
    (p0 hp) (p1 hp) (pZ hp 2) (p0 hp)
  have hck : ∀ k, QCong (a0⁻¹ * (-p * a0⁻¹) ^ k) 0 p k := fun k =>
    qcP.mpr ⟨a0⁻¹ * (-a0⁻¹) ^ k, pMl hp ha0.2.2 (pPw hp (pNg ha0.2.2) k),
      by rw [sub_zero, show -(p : ℚ) * a0⁻¹ = p * -a0⁻¹ by ring, mul_pow]; ring⟩
  refine ⟨fun i => jCSm hp _ _ fun k hk => ?_, fun K r y x hKr hKN hy hx => ?_⟩
  · rcases hZ k (mem_range_succ_iff.mp hk) with ⟨hpi, hsp, _⟩
    by_cases h : k < i
    · simp only [jpSc, hsp i h, jSc, jZ, mul_zero]; exact jC0 hp _
    · exact jCM hp ((slM (by omega)).trans (slL k)) (by simpa [jpSc] using jCS hp (hck k) (hpi i))
  · have hzp := pAd hp (pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)) (pMl hp (pZ hp 2) hx)
    have hdu : PUn p (a0 + p * (y + 2 * x)) := puQ hp ha0 (qcP.mpr ⟨_, hzp, by ring⟩)
    refine qcCu hp hdu (by
      rw [mul_inv_cancel₀ hdu.1]
      refine qcT hp (qcL hp hdu.2.1 (show QCong (jpE N (jpGo p N a0) y x)
          (∑ k ∈ range (N + 1), a0⁻¹ * (-p * a0⁻¹ * (y + 2 * x)) ^ k) p K by
            rw [jpGo, jpESm]; exact qcSm hp _ _ _ fun k hk => by
              rw [jpES, show (-(p : ℚ) * a0⁻¹ * (y + 2 * x)) ^ k = (-p * a0⁻¹) ^ k * (y + 2 * x) ^ k
                by rw [mul_pow], ← mul_assoc]
              exact qcL hp (qcZ.mp (qcM hp (Nat.zero_le k) (hck k)))
                (by simpa using (hZ k (mem_range_succ_iff.mp hk)).2.2 K r y x hKr hy hx))) ?_
      have := ha0.1
      rw [show (a0 + p * (y + 2 * x)) * ∑ k ∈ range (N + 1), a0⁻¹ * (-p * a0⁻¹ * (y + 2 * x)) ^ k =
          1 - (-p * a0⁻¹ * (y + 2 * x)) ^ (N + 1) by
        rw [← mul_sum, ← mul_assoc, show (a0 + p * (y + 2 * x)) * a0⁻¹ =
          1 - (-p * a0⁻¹ * (y + 2 * x)) by field_simp; ring]
        linarith [geom_sum_mul_neg (-(p : ℚ) * a0⁻¹ * (y + 2 * x)) (N + 1)]]
      exact qcM hp hKN (qcP.mpr ⟨-((-a0⁻¹ * (y + 2 * x)) ^ (N + 1)),
        pNg (pPw hp (pMl hp (pNg ha0.2.2) hzp) _),
        by rw [show -(p : ℚ) * a0⁻¹ * (y + 2 * x) = p * (-a0⁻¹ * (y + 2 * x)) by ring, mul_pow];
           ring⟩))

/-! #### Zero-pole Frobenius splitting of `uTerm` and `fTerm` with exact Morita cancellation -/
private def jpGs (p N s : ℕ) : JPl :=
  let cBase := jpM N (jpM N (jpGI p N (1 / 4) (-1 / 4) 0) (jpGI p N (3 / 4) (-1 / 4) 0))
    (jpM N (jpGm p N 1 (-1) 0) (jpGm p N 1 0 0))
  let gNum := jpM N (jpGm p N (1 / 4 + (s : ℚ)) (-1 / 4) 1) (jpGm p N (3 / 4 + (s : ℚ)) (-1 / 4) 1)
  let gDen := jpM N (jpGI p N (1 + (s : ℚ)) (-1) 1) (jpGI p N (1 + (s : ℚ)) 0 1)
  jpSc ((4 / 3 : ℚ) ^ s) (jpM N (jpM N gNum gDen)
    (jpM N cBase (jpTc N ((4 / 3 : ℚ) ^ (p - 1)) 0 1)))
private def jpFac (p N : ℕ) : JPl :=
  let m := (p - 1) / 2
  let chi : ℚ := (legendreSym 3 (p : ℤ) : ℚ)
  let gh := jpGm p N (1 / 2) (1 / 2) 0
  jpSc (chi * (-1 : ℚ) ^ m) (jpM N (jpM N (jpTc N (chi * (-3 : ℚ) ^ m) 1 0) (jpM N gh gh))
      (jpGI p N 1 1 0))
private def gsV (p N s : ℕ) (y x : ℚ) : ℚ :=
  let py := (p : ℚ) * y
  (4 / 3 : ℚ) ^ s * (gEv p N ((1 - py) / 4 + (s : ℚ) + (p : ℚ) * x) *
     gEv p N ((3 - py) / 4 + (s : ℚ) + (p : ℚ) * x) *
     (gEv p N (1 - py + (s : ℚ) + (p : ℚ) * x))⁻¹ *
     (gEv p N (1 + (s : ℚ) + (p : ℚ) * x))⁻¹ *
     ((gEv p N ((1 - py) / 4))⁻¹ * (gEv p N ((3 - py) / 4))⁻¹ *
      gEv p N (1 - py) * gEv p N 1 * tEv N ((4 / 3 : ℚ) ^ (p - 1)) x))
private def fcV (p N : ℕ) (y : ℚ) : ℚ :=
  let m := (p - 1) / 2
  let chi : ℚ := (legendreSym 3 (p : ℤ) : ℚ)
  chi * (-1 : ℚ) ^ m * tEv N (chi * (-3 : ℚ) ^ m) y *
    gEv p N ((1 + (p : ℚ) * y) / 2) ^ 2 * (gEv p N (1 + (p : ℚ) * y))⁻¹
private lemma b43Q {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((4 / 3 : ℚ) ^ (p - 1) - 1) 0 p 1 := by
  have h2 : ¬ (p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  have h3 : ¬ (p : ℤ) ∣ 3 := ndS (by omega) (by omega)
  have h4 : ¬ (p : ℤ) ∣ 4 := ndM hp h2 h2; have hf4 : QCong ((4 : ℚ) ^ (p - 1)) 1 p 1 :=
    qcP.mpr ⟨fq p 4, fqP hp h4, by
      have := pow_pred_eq_fq hp 4; rw [pow_one]; push_cast at this; linarith⟩
  have hf3 : QCong ((3 : ℚ) ^ (p - 1)) 1 p 1 := qcP.mpr ⟨fq p 3, fqP hp h3, by
      have := pow_pred_eq_fq hp 3; rw [pow_one]; push_cast at this; linarith⟩
  have hu3 : PUn p ((3 : ℚ) ^ (p - 1)) := puP hp (puZ hp h3) (p - 1)
  rw [div_pow]; refine qcCu hp hu3 ?_; rw [mul_sub, mul_div_cancel₀ _ hu3.1, mul_one, mul_zero]
  simpa using qcB hp hf4 hf3
private lemma bC3Q {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    QCong ((legendreSym 3 (p : ℤ) : ℚ) * (-3 : ℚ) ^ ((p - 1) / 2) - 1) 0 p 1 := by
  rcases neg_three_pow_half_mod_p hp hp3 with ⟨q, hq⟩
  have h1 : QCong ((-3 : ℚ) ^ ((p - 1) / 2)) (legendreSym 3 (p : ℤ) : ℚ) p 1 :=
    ⟨q, 1, ndS (m := 1) (by omega) (by omega), by
      have : (-3 : ℚ) ^ ((p - 1) / 2) - (legendreSym 3 (p : ℤ) : ℚ) = (p : ℚ) * q := by
        exact_mod_cast hq
      rw [pow_one, this]; ring⟩
  have h := qcL hp (legendreSym_three_pint hp) h1; rw [← sq, ls3S hp hp3] at h
  simpa using qcB hp h (qcR hp 1)
private lemma jMulC {p N K r : ℕ} (hp : p.Prime) (hKr : K ≤ 3 * r) (hKN : K ≤ sl (N + 1))
    {y x : ℚ} (hy : QCong y 0 p r) (hx : PInt p x) {A B : JPl} {a b : ℚ}
    (hA : JSl p A) (hB : JSl p B) (ha : QCong (jpE N A y x) a p K)
    (hb : QCong (jpE N B y x) b p K) : QCong (jpE N (jpM N A B) y x) (a * b) p K := by
  have hyp := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  exact qcT hp (jpEM hp hKr hKN hA hB hy hx)
    (qcMl hp (jpEP hp (fun i _ => jCM hp (Nat.zero_le _) (hA i)) hyp hx)
      (pQc hp (jpEP hp (fun i _ => jCM hp (Nat.zero_le _) (hB i)) hyp hx) (qcS hb)) ha hb)
private lemma jpGsP {p N s : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    JSl p (jpGs p N s) ∧ ∀ K r (y x : ℚ), K ≤ 3 * r → K ≤ sl (N + 1) →
      QCong y 0 p r → PInt p x → QCong (jpE N (jpGs p N s) y x) (gsV p N s y x) p K := by
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega); have h4 := ndM hp h2 h2
  have h14 := pDv hp (p1 hp) h4; have hm14 : PInt p (-1 / 4) := by simpa [neg_div] using pNg h14
  have h34 := pDv hp (pZ hp 3) h4
  have h43s : PInt p ((4 / 3) ^ s) := pPw hp (pDv hp (pZ hp 4) (ndS (m := 3) (by omega) (by omega)))
    s
  have h0 := p0 hp; have h1 := p1 hp; have hm1 := pNg h1; have h1s := pAd hp h1 (pN hp s)
  have h14s := pAd hp h14 (pN hp s); have h34s := pAd hp h34 (pN hp s)
  have hb := b43Q hp hp3; have sm := fun {P Q} => jSM (P := P) (Q := Q) hp N
  have c1 := jSGI (N := N) hp hp3 h14 hm14 h0; have c2 := jSGI (N := N) hp hp3 h34 hm14 h0
  have c3 := jSG (N := N) hp hp3 h1 hm1 h0; have c4 := jSG (N := N) hp hp3 h1 h0 h0
  have g1 := jSG (N := N) hp hp3 h14s hm14 h1; have g2 := jSG (N := N) hp hp3 h34s hm14 h1
  have g3 := jSGI (N := N) hp hp3 h1s hm1 h1; have g4 := jSGI (N := N) hp hp3 h1s h0 h1
  have tX := jST (N := N) hp hp3 hb h0 h1
  refine ⟨jSS hp h43s (sm (sm (sm g1 g2) (sm g3 g4)) (sm (sm (sm c1 c2) (sm c3 c4)) tX)),
    fun K r y x hKr hKN hy hx => ?_⟩
  have hK := hKN.trans (slG _); have mc := fun {A B a b} => jMulC (A := A) (B := B) (a := a) (b :=
    b) hp hKr hKN hy hx
  unfold jpGs; rw [jpES]
  refine qcT hp (qcL hp h43s (mc (sm (sm g1 g2) (sm g3 g4)) (sm (sm (sm c1 c2) (sm c3 c4)) tX)
    (mc (sm g1 g2) (sm g3 g4) (mc g1 g2 (jpEG hp hp3 hKr h14s hm14 h1 hy hx)
        (jpEG hp hp3 hKr h34s hm14 h1 hy hx))
      (mc g3 g4 (jpEGI hp hp3 hKr hK h1s hm1 h1 hy hx) (jpEGI hp hp3 hKr hK h1s h0 h1 hy hx)))
    (mc (sm (sm c1 c2) (sm c3 c4)) tX (mc (sm c1 c2) (sm c3 c4)
        (mc c1 c2 (jpEGI hp hp3 hKr hK h14 hm14 h0 hy hx) (jpEGI hp hp3 hKr hK h34 hm14 h0 hy hx))
        (mc c3 c4 (jpEG hp hp3 hKr h1 hm1 h0 hy hx) (jpEG hp hp3 hKr h1 h0 h0 hy hx)))
      (jpET hp hp3 hKr hb h0 h1 hy hx)))) (qcE hp ?_)
  unfold gsV; simp only [zero_mul, one_mul, add_zero, zero_add, mul_zero,
    show ∀ s0 : ℚ, (1 / 4 : ℚ) + s0 + p * (-1 / 4 * y + x) = (1 - p * y) / 4 + s0 + p * x from fun _
      => by ring,
    show ∀ s0 : ℚ, (3 / 4 : ℚ) + s0 + p * (-1 / 4 * y + x) = (3 - p * y) / 4 + s0 + p * x from fun _
      => by ring,
    show ∀ s0 : ℚ, (1 : ℚ) + s0 + p * (-1 * y + x) = 1 - p * y + s0 + p * x from fun _ => by ring,
    show (1 / 4 : ℚ) + p * (-1 / 4 * y) = (1 - p * y) / 4 by ring,
    show (3 / 4 : ℚ) + p * (-1 / 4 * y) = (3 - p * y) / 4 by ring,
    show (1 : ℚ) + p * (-1 * y) = 1 - p * y by ring]; ring
private lemma jpFcP {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    JSl p (jpFac p N) ∧ ∀ K r (y x : ℚ), K ≤ 3 * r → K ≤ sl (N + 1) →
      QCong y 0 p r → PInt p x → QCong (jpE N (jpFac p N) y x) (fcV p N y) p K := by
  have h12 : PInt p (1 / 2) := pDv hp (p1 hp) (ndS (m := 2) (by omega) (by omega))
  have h0 := p0 hp; have h1 := p1 hp; have hbc := bC3Q hp hp3; have sm := fun {P Q} => jSM (P := P)
    (Q := Q) hp N
  have st := jST (N := N) hp hp3 hbc h1 h0; have sh := jSG (N := N) hp hp3 h12 h12 h0
  have si := jSGI (N := N) hp hp3 h1 h1 h0
  have hsc := pMl hp (legendreSym_three_pint hp) (pPw hp (pNg h1) ((p - 1) / 2))
  refine ⟨jSS hp hsc (sm (sm st (sm sh sh)) si), fun K r y x hKr hKN hy hx => ?_⟩
  have mc := fun {A B a b} => jMulC (A := A) (B := B) (a := a) (b := b) hp hKr hKN hy hx
  have eh := jpEG (N := N) (K := K) hp hp3 hKr h12 h12 h0 hy hx; unfold jpFac; rw [jpES]
  refine qcT hp (qcL hp hsc (mc (sm st (sm sh sh)) si
    (mc st (sm sh sh) (jpET hp hp3 hKr hbc h1 h0 hy hx) (mc sh sh eh eh))
    (jpEGI hp hp3 hKr (hKN.trans (slG _)) h1 h1 h0 hy hx))) (qcE hp ?_)
  unfold fcV; dsimp only; rw [show (1 / 2 : ℚ) + p * (1 / 2 * y + 0 * x) = (1 + p * y) / 2 by ring]
  simp only [zero_mul, one_mul, add_zero]; ring
private lemma fvZ {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1)) :
    QCong (fcV p N 0) (legendreSym 3 (p : ℤ) : ℚ) p K := by
  set m := (p - 1) / 2
  have h2m : p = 2 * m + 1 := by rcases hp.odd_of_ne_two (by omega) with ⟨k, hk⟩; omega
  have h12 : PInt p (1 / 2 : ℚ) := pDv hp (p1 hp) (ndS (m := 2) (by omega) (by omega))
  have ht0 : tEv N ((legendreSym 3 (p : ℤ) : ℚ) * (-3 : ℚ) ^ m) 0 = 1 := by
    unfold tEv; rw [sum_eq_single 0]; · simp [qchoose]
    · intro n _ hn; rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩
      rw [qcF, prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ k)) (by simp), zero_div, mul_zero]
    · simp
  have href := gER (N := N) hp hp3 hK h12
  rw [show (1 : ℚ) - 1 / 2 = 1 / 2 by norm_num, ← sq] at href
  have hpres12 : pres p (1 / 2 : ℚ) = m + 1 := by
    have : Fact p.Prime := ⟨hp⟩; have hc : QCong (1 / 2 : ℚ) ((m + 1 : ℕ) : ℚ) p 1 :=
      qcP.mpr ⟨-(1 / 2 : ℚ), pNg h12, by
        have : (p : ℚ) = 2 * (m : ℚ) + 1 := by exact_mod_cast h2m
        rw [this, pow_one]; push_cast; ring⟩
    rw [prC hp h12 (pN hp _) hc]; unfold pres
    rw [redQ_nat hp, ZMod.val_natCast_of_lt (by omega), if_neg (by omega)]
  have href' : QCong (gEv p N (1 / 2) ^ 2) ((-1 : ℚ) ^ m * -1) p K := by
    rw [hpres12, pow_succ (-1 : ℚ) m] at href; exact href
  have hg1 : QCong (gEv p N 1)⁻¹ (-1) p K := by
    have hu := gEU (N := N) hp hp3 (p1 hp); refine qcCu hp hu ?_
    rw [mul_inv_cancel₀ hu.1]; simpa using qcS (qcNg (gE1 hp hp3 hK))
  unfold fcV; dsimp only; rw [mul_zero, add_zero, ht0, mul_one]
  have h1 := qcMl hp (pPw hp (gEU (N := N) hp hp3 h12).2.1 2) (pNg (p1 hp)) href' hg1
  have h2 := qcL hp (pMl hp (legendreSym_three_pint hp) (pPw hp (pNg (p1 hp)) m)) h1
  refine qcT hp (qcE hp (by ring)) (qcT hp h2 (qcE hp ?_))
  have : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨m, by omega⟩
  linear_combination (legendreSym 3 (p : ℤ) : ℚ) * this
private lemma pcSp {p k s a d j0 a' : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hs : s < p)
    (hd : d = 1 ∨ d = 4) (hj0 : j0 < p) (haj : a + d * j0 = p * a') {y : ℚ} (hy : PInt p y)
    [DecidablePred fun j : ℕ => ¬QCong (((a : ℚ) - p * y) / d + j) 0 p 1] :
    pch ((a - p * y) / d) (p * k + s) = p ^ k * pch ((a' - y) / d) k *
      (if j0 < s then p * ((a' - y) / d + k) else 1) *
      ∏ j ∈ (range (p * k + s)).filter (fun j : ℕ => ¬QCong ((a - p * y) / d + j) 0 p 1),
        ((a - p * y) / d + j) := by
  classical
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega); have h4 := ndM hp h2 h2
  have hdu : PUn p d := by
    rcases hd with rfl | rfl; exacts [by simpa using pu1 hp, by exact_mod_cast puZ hp h4]
  have hiff : ∀ j : ℕ, QCong (((a : ℚ) - p * y) / d + j) 0 p 1 ↔ j % p = j0 := fun j => by
    have hpy : QCong ((p : ℚ) * y) 0 p 1 := qcP.mpr ⟨y, hy, by ring⟩
    have := hdu.1; rw [show ((a : ℚ) - p * y) / d + j = (d : ℚ)⁻¹ * (↑(a + d * j) - p * y) by
      push_cast; field_simp; ring]
    refine ⟨fun h => ?_, fun hjm => ?_⟩
    · have h0 := qcA hp (qcCu hp (puI hdu) (x := ↑(a + d * j) - (p : ℚ) * y) (y := 0) (by simpa
        using h)) hpy
      rw [sub_add_cancel, zero_add, qcNt hp] at h0
      have h1 : p ∣ d * (j + p - j0) := (Nat.dvd_add_right (dvd_mul_right p a')).mp
        (by rw [← haj, show a + d * j0 + d * (j + p - j0) = a + d * j + d * p by
          zify [show j0 ≤ j + p by omega]; ring]; exact dvd_add h0 (dvd_mul_left p d))
      have hdn : ¬p ∣ d := by rcases hd with rfl | rfl; exacts [hp.not_dvd_one, by exact_mod_cast
        h4]
      have h2' := Nat.mod_eq_zero_of_dvd ((hp.dvd_mul.mp h1).resolve_left hdn)
      have := Nat.div_add_mod j p; have := Nat.mod_lt j hp.pos
      rw [show j + p - j0 = j % p + p - j0 + p * (j / p) by omega, Nat.add_mul_mod_self_left] at h2'
      by_cases j0 ≤ j % p
      · rw [show j % p + p - j0 = j % p - j0 + p * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)] at h2'; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h2'; omega
    · have : p ∣ a + d * j := ⟨a' + d * (j / p), by
        calc a + d * j = a + d * (p * (j / p) + j0) := by rw [show p * (j / p) + j0 = j by
          have := Nat.div_add_mod j p; omega]
          _ = a + d * j0 + p * (d * (j / p)) := by ring
          _ = p * (a' + d * (j / p)) := by rw [haj]; ring⟩
      simpa using qcL hp hdu.2.2 (qcB hp ((qcNt hp).mpr this) hpy)
  unfold pch; rw [← prod_filter_mul_prod_filter_not _
    (fun j : ℕ => ¬QCong (((a : ℚ) - p * y) / d + j) 0 p 1), mul_comm]
  simp only [not_not]; congr 1; set mc : ℕ := if j0 < s then k + 1 else k
  rw [show ∏ j ∈ (range (p * k + s)).filter _, (((a : ℚ) - p * y) / d + j) =
      ∏ i ∈ range mc, (p : ℚ) * ((a' - y) / d + i) from
    (prod_bij (fun i _ => p * i + j0)
      (fun i hi => by simp only [mc, mem_range, mem_filter, hiff] at hi ⊢
                      refine ⟨?_, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]⟩
                      split_ifs at hi <;> nlinarith)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos (by omega))
      (fun j hj => by simp only [mem_filter, mem_range, hiff] at hj
                      have := Nat.div_add_mod j p
                      exact ⟨j / p, mem_range.mpr (by dsimp [mc]; split_ifs <;> nlinarith), by
                        omega⟩)
      (fun i _ => by have hq : (a : ℚ) + d * j0 = p * a' := by exact_mod_cast haj
                     have := hdu.1; push_cast; field_simp; linear_combination -hq)).symm]
  dsimp [mc]; split_ifs
  · rw [prod_range_succ, prod_mul_distrib, prod_const, card_range]
  · rw [prod_mul_distrib, prod_const, card_range, mul_one]
private lemma cpU {p n : ℕ} (hp : p.Prime) {x : ℚ} (hx : PInt p x)
    [DecidablePred fun j : ℕ => ¬QCong (x + j) 0 p 1] :
    PUn p (∏ j ∈ (range n).filter (fun j : ℕ => ¬QCong (x + j) 0 p 1), (x + j)) :=
  puPr hp _ _ fun j hj => by
    rcases pAd hp hx (pN hp j) with ⟨a, b, hb, he⟩; rw [he]
    have hnc : ¬QCong (x + j) 0 p 1 := (mem_filter.mp hj).2
    exact puDv hp (puZ hp fun ⟨q, hq⟩ => hnc
      ⟨q, b, hb, by rw [sub_zero, he, hq, pow_one]; push_cast; ring⟩) (puZ hp hb)
private lemma fvO {p N K M Mp : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    (hMp : 2 * Mp + 1 = p * (2 * M + 1)) (hchu : PUn p ((2 * M).choose M)) :
    PUn p ((2 * Mp).choose Mp) ∧ QCong (sumF Mp) (fcV p N (2 * M + 1) * sumF M) p K := by
  classical
  set yN := 2 * M + 1; set m := (p - 1) / 2; set chi : ℚ := (legendreSym 3 (p : ℤ) : ℚ)
  have h2m : p = 2 * m + 1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set P := fun n => ∏ j ∈ (range n).filter (fun j : ℕ => ¬QCong (1 + (j : ℚ)) 0 p 1), (1 + (j : ℚ))
  have hfsp : ∀ t r : ℕ, r ≤ p - 1 → ((p * t + r).factorial : ℚ) = (p : ℚ) ^ t * (t.factorial : ℚ) *
    P (p * t + r) := by
    intro t r hr; have h0 := @pcSp p t r 1 1 (p - 1) 1 hp hp3 (by omega) (Or.inl rfl) (by omega)
      (by have := hp.pos; omega) 0 (p0 hp) _
    simpa [P, pc1, show ¬p - 1 < r by omega] using h0
  have u1 := cpU (n := Mp) hp (p1 hp); have u2 := cpU (n := 2 * Mp) hp (p1 hp)
  have hch : ((2 * Mp).choose Mp : ℚ) = (2 * M).choose M * (P (2 * Mp) * (P Mp ^ 2)⁻¹) := by
    have c1 := fact_choose_q (2 * Mp) Mp (by omega); have c2 := fact_choose_q (2 * M) M (by omega)
    rw [Nat.two_mul, Nat.add_sub_cancel, ← Nat.two_mul] at c1 c2
    have e2 : 2 * Mp = p * (2 * M) + (p - 1) := by
      have : 2 * Mp + 1 = p * (2 * M) + p := by dsimp [yN] at hMp; linarith
      have := hp.pos; omega
    have e1 : Mp = p * M + m := by dsimp [yN] at hMp; nlinarith
    rw [show (Mp.factorial : ℚ) = p ^ M * M.factorial * P Mp by simpa only [← e1] using hfsp M m (by
      omega),
      show ((2 * Mp).factorial : ℚ) = p ^ (2 * M) * (2 * M).factorial * P (2 * Mp) by
        simpa only [← e2] using hfsp (2 * M) (p - 1) le_rfl, ← c2] at c1
    have : (p : ℚ) ^ M ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr hp.ne_zero)
    have : (M.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero; have := u1.1
    rw [show (p : ℚ) ^ (2 * M) = (p ^ M) ^ 2 by rw [pow_mul']] at c1
    have hP1 := u1.1; have hfM : (M.factorial : ℚ) ≠ 0 := ‹_›; have hpM : (p : ℚ) ^ M ≠ 0 := ‹_›
    apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hpM hfM) hP1))
    have : (P Mp ^ 2)⁻¹ * P Mp ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hP1)
    calc ((2 * Mp).choose Mp : ℚ) * (p ^ M * M.factorial * P Mp) ^ 2
        = (p ^ M) ^ 2 * ((2 * M).choose M * M.factorial * M.factorial) * P (2 * Mp) := by
          dsimp only [P]; linear_combination c1
      _ = (2 * M).choose M * (P (2 * Mp) * (P Mp ^ 2)⁻¹) * (p ^ M * M.factorial * P Mp) ^ 2 := by
          linear_combination -((2 * M).choose M : ℚ) * P (2 * Mp) * (p ^ M) ^ 2 *
            M.factorial ^ 2 * this
  have hc2 : chi ^ 2 = 1 := ls3S hp hp3
  have h3p : (3 : ℚ) ^ Mp = 3 ^ M * (chi * (-1) ^ m * (chi * (-3) ^ m) ^ yN) := by
    rw [mul_pow, show (-3 : ℚ) = -1 * 3 by norm_num, mul_pow (-1) 3 m, mul_pow,
      show chi ^ yN = chi by dsimp [yN]; rw [pow_add, pow_one, pow_mul, hc2, one_pow, one_mul],
      ← pow_mul (-1 : ℚ), show m * yN = 2 * (m * M) + m by dsimp [yN]; ring, pow_add (-1 : ℚ),
      show (-1 : ℚ) ^ (2 * (m * M)) = 1 from Even.neg_one_pow ⟨m * M, by ring⟩, one_mul,
      show chi * (-1) ^ m * (chi * ((-1) ^ m * (3 ^ m) ^ yN)) =
        chi ^ 2 * (-1) ^ (m + m) * (3 ^ m) ^ yN by rw [pow_add]; ring,
      hc2, Even.neg_one_pow ⟨m, rfl⟩, one_mul, one_mul, ← pow_mul, ← pow_add,
      show M + m * yN = Mp by dsimp [yN] at hMp ⊢; nlinarith]
  refine ⟨hch ▸ puM hp hchu (puM hp u2 (puI (puP hp u1 2))), ?_⟩
  rw [show sumF Mp = chi * (-1) ^ m * (chi * (-3) ^ m) ^ yN * P Mp ^ 2 * (P (2 * Mp))⁻¹ * sumF M by
        rw [sumF_eq, sumF_eq, h3p, hch]; have := u1.1; have := u2.1; have := hchu.1; field_simp,
    show 2 * (M : ℚ) + 1 = yN by dsimp [yN]; push_cast; ring]
  refine qcRt hp (by rw [sumF_eq, div_eq_mul_inv]; exact pMl hp (pPw hp (pZ hp 3) M) hchu.2.2) ?_
  have hi1 : QCong (gEv p N 1)⁻¹ (-1) p K := by
    simpa using qcI hp (gEU hp hp3 (p1 hp)) (puNg (pu1 hp)) (gE1 hp hp3 hK)
  have hpy := pMl hp (pN hp p) (pN hp yN)
  have hP2 : QCong (P (2 * Mp)) (gEv p N (1 + p * yN)) p K := by
    have hg := gEP (N := N) hp hp3 hK (p1 hp) (2 * Mp)
    rw [Even.neg_one_pow ⟨Mp, by omega⟩, one_mul,
      show (1 : ℚ) + ↑(2 * Mp) = p * yN by exact_mod_cast (by linarith : 1 + 2 * Mp = p * yN)] at hg
    have hs := gES (N := N) hp hp3 hK hpy
    rw [if_pos (qcP.mpr ⟨yN, pN hp yN, by ring⟩), add_comm _ 1] at hs
    exact qcT hp hg (qcT hp (qcL hp (gEU hp hp3 hpy).2.1 hi1) (by simpa using qcS hs))
  have hpa : PInt p ((1 + p * yN) / 2) := pDv hp (pAd hp (p1 hp) hpy) (ndS (m := 2) (by omega) (by
    omega))
  have hP1 : QCong (P Mp ^ 2) (gEv p N ((1 + p * yN) / 2) ^ 2) p K := by
    have hg := gEP (N := N) hp hp3 hK (p1 hp) Mp; rw [show (1 : ℚ) + Mp = (1 + p * yN) / 2 by
      linarith [show 2 * (Mp : ℚ) + 1 = p * yN by exact_mod_cast hMp]] at hg
    have gu := (gEU (N := N) hp hp3 hpa).2.1
    have hsq := qcMl hp u1.2.1 (pMl hp (pMl hp (pPw hp (pNg (p1 hp)) Mp) gu)
      (gEU hp hp3 (p1 hp)).2.2) hg hg
    refine qcT hp (by simpa only [sq] using hsq)
      (qcT hp (qcE hp (show _ = gEv p N ((1 + p * yN) / 2) ^ 2 * (gEv p N 1)⁻¹ ^ 2 by
          rw [show ∀ a b c : ℚ, a * b * c * (a * b * c) = a ^ 2 * b ^ 2 * c ^ 2 from fun _ _ _ => by
            ring,
            ← pow_mul (-1 : ℚ), Even.neg_one_pow ⟨Mp, by omega⟩, one_mul]))
        (by have hi2 := qcMl hp (gEU hp hp3 (p1 hp)).2.2 (pNg (p1 hp)) hi1 hi1
            simpa [sq] using qcL hp (pPw hp gu 2) hi2))
  have ht := qcS (qcM hp (hK.trans (gmL _)) (tEN (N := N) hp (bC3Q hp hp3) yN))
  have hbp := pPw hp (pMl hp (legendreSym_three_pint hp) (pPw hp (pZ hp (-3)) m)) yN
  have hug := gEU (N := N) hp hp3 (pAd hp (p1 hp) hpy); simpa [fcV, chi, m, mul_assoc] using qcL hp
    (pMl hp (legendreSym_three_pint hp) (pPw hp (pNg (p1 hp)) m))
    (qcMl hp (pMl hp hbp (pPw hp u1.2.1 2)) hug.2.2
      (qcMl hp hbp (pPw hp (gEU hp hp3 hpa).2.1 2) ht hP1) (qcI hp u2 hug hP2))
private lemma sumF_cpr_mod {p N K c r M Mp : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    (hc : c = 1 ∨ c = 3) (hM : 2 * M + 1 = c * p ^ r) (hMp : 2 * Mp + 1 = p * (2 * M + 1)) :
    QCong (sumF Mp) (fcV p N (2 * M + 1) * sumF M) p K := by
  have hpo : Odd p := hp.odd_of_ne_two (by omega)
  have hM' : ∀ d, 2 * ((c * p ^ d - 1) / 2) + 1 = c * p ^ d := fun d => by
    have := Nat.odd_iff.mp (hpo.pow (n := d)); rcases hc with rfl | rfl <;> omega
  have hu : ∀ d, PUn p ((2 * ((c * p ^ d - 1) / 2)).choose ((c * p ^ d - 1) / 2)) := fun d => by
    induction d with
    | zero => rcases hc with rfl | rfl
              exacts [by simpa using pu1 hp, by simpa using puZ hp (ndS (m := 2) (by omega) (by
                omega))]
    | succ d ih => exact (fvO (N := 0) (K := 0) hp hp3 (Nat.zero_le _)
        (by rw [hM' (d + 1), hM' d, pow_succ]; ring) ih).1
  exact (fvO hp hp3 hK hMp (show M = (c * p ^ r - 1) / 2 by omega ▸ hu r)).2
private lemma uTerm_p_split {p N K s k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    (hs : s < p) {y : ℚ} (hy : QCong y 0 p 1) (hup : PInt p (uTm y k))
    (hnz : ∀ j < k, (1 - y) / 4 + j ≠ 0 ∧ (3 - y) / 4 + j ≠ 0 ∧ 1 - y + j ≠ 0) :
    QCong (uTm (p * y) (p * k + s)) (uTm y k * gsV p N s y k *
      (if (p - 1) / 4 < s then p * ((1 - y) / 4 + k) else 1) *
      (if (3 * p - 1) / 4 < s then p * ((3 - y) / 4 + k) else 1)) p K := by
  classical
  have hyp := pQc hp (p0 hp) (qcM hp (Nat.zero_le 1) hy)
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  have h3 : ¬(p : ℤ) ∣ 3 := ndS (by omega) (by omega); have h4 : ¬(p : ℤ) ∣ 4 := ndM hp h2 h2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega)); omega
  set j1 := if p % 4 = 1 then (p - 1) / 4 else (3 * p - 1) / 4
  set a1 := if p % 4 = 1 then 1 else 3; set j3 := if p % 4 = 1 then (3 * p - 1) / 4 else (p - 1) / 4
  set a3 := if p % 4 = 1 then 3 else 1
  have hs1 := pcSp (k := k) hp hp3 hs (Or.inr rfl) (j0 := j1) (a := 1) (a' := a1)
    (by dsimp [j1]; split_ifs <;> omega) (by
      dsimp [j1, a1]; rcases hp4 with h | h <;> simp [h] <;> omega) hyp
  have hs3 := pcSp (k := k) hp hp3 hs (Or.inr rfl) (j0 := j3) (a := 3) (a' := a3)
    (by dsimp [j3]; split_ifs <;> omega) (by
      dsimp [j3, a3]; rcases hp4 with h | h <;> simp [h] <;> omega) hyp
  have hd1 := pcSp (k := k) hp hp3 hs (Or.inl rfl) (j0 := p - 1) (a := 1) (a' := 1)
    (by omega) (by omega) hyp
  have hd0 := pcSp (k := k) (y := 0) hp hp3 hs (Or.inl rfl) (j0 := p - 1) (a := 1) (a' := 1)
    (by omega) (by omega) (p0 hp)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hs1 hs3
  simp only [Nat.cast_one, mul_zero, sub_zero, div_one,
    show ¬p - 1 < s by omega, ↓reduceIte, mul_one] at hd1 hd0
  set m := p * k + s
  set C := fun x : ℚ => ∏ j ∈ (range m).filter (fun j : ℕ => ¬QCong (x + j) 0 p 1), (x + j)
  have x1 : PInt p ((1 - p * y) / 4) := pDv hp (pSb hp (p1 hp) (pMl hp (pN hp p) hyp)) h4
  have x2 : PInt p ((3 - p * y) / 4) := pDv hp (pSb hp (pZ hp 3) (pMl hp (pN hp p) hyp)) h4
  have x3 := pSb hp (p1 hp) (pMl hp (pN hp p) hyp)
  have u1 := cpU (n := m) hp x1; have u2 := cpU (n := m) hp x2
  have u3 := cpU (n := m) hp x3; have u4 := cpU (n := m) hp (p1 hp)
  set F1 : ℚ := if (p - 1) / 4 < s then p * ((1 - y) / 4 + k) else 1
  set F3 : ℚ := if (3 * p - 1) / 4 < s then p * ((3 - y) / 4 + k) else 1
  rw [show uTm (p * y) m = uTm y k * ((4 / 3) ^ s *
        (C ((1 - p * y) / 4) * C ((3 - p * y) / 4) * (C (1 - p * y))⁻¹ * (C 1)⁻¹ *
          ((4 / 3) ^ (p - 1)) ^ k)) * F1 * F3 by
    unfold uTm; dsimp only [m] at hs1 hs3 hd1 hd0 ⊢; rw [hs1, hs3, hd1, hd0,
      show (4 / 3 : ℚ) ^ (p * k + s) = (4 / 3) ^ k * (4 / 3) ^ s * ((4 / 3) ^ (p - 1)) ^ k by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; zify [hp.pos]; ring]
    have hpr : pch ((a1 - y) / 4) k * (if j1 < s then (p : ℚ) * ((a1 - y) / 4 + k) else 1) *
        (pch ((a3 - y) / 4) k * if j3 < s then p * ((a3 - y) / 4 + k) else 1) =
        pch ((1 - y) / 4) k * pch ((3 - y) / 4) k * F1 * F3 := by
      dsimp only [a1, a3, j1, j3, F1, F3]; rcases hp4 with h | h <;> simp only [h, ↓reduceIte, show
        ¬(3 = 1) by omega, Nat.cast_one, Nat.cast_ofNat] <;> ring
    have : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
    have : pch (1 - y) k ≠ 0 := prod_ne_zero_iff.mpr fun j hj => (hnz j (mem_range.mp hj)).2.2
    have : pch 1 k ≠ 0 := pc1 k ▸ Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have := u3.1; have := u4.1
    calc _ = (pch ((↑a1 - y) / 4) k * if j1 < s then (p : ℚ) * ((↑a1 - y) / 4 + k) else 1) *
        (pch ((↑a3 - y) / 4) k * if j3 < s then p * ((↑a3 - y) / 4 + k) else 1) *
        ((p : ℚ) ^ k * p ^ k * C ((1 - p * y) / 4) * C ((3 - p * y) / 4) *
          ((4 / 3) ^ k * (4 / 3) ^ s * ((4 / 3) ^ (p - 1)) ^ k)) /
        (p ^ k * pch (1 - y) k * C (1 - p * y) * (p ^ k * pch 1 k * C 1)) := by
          dsimp only [C]; ring
      _ = _ := by
          rw [hpr]; generalize C ((1 - p * y) / 4) = c1, C ((3 - p * y) / 4) = c2,
            C (1 - p * y) = c3, C 1 = c4 at u3 u4 ⊢; field_simp]
  have gq : ∀ x, PInt p x → PUn p ((-1 : ℚ) ^ m * gEv p N (x + m) * (gEv p N x)⁻¹) :=
    fun x hx => puM hp (puM hp (puP hp (puNg (pu1 hp)) m)
      (gEU hp hp3 (pAd hp hx (pN hp m)))) (puI (gEU hp hp3 hx))
  have g1 := gEP (N := N) hp hp3 hK x1 m; have g2 := gEP (N := N) hp hp3 hK x2 m
  have g3 := qcI hp u3 (gq _ x3) (gEP hp hp3 hK x3 m)
  have g4 := qcI hp u4 (gq _ (p1 hp)) (gEP hp hp3 hK (p1 hp) m); have hb := b43Q hp hp3
  have hall := qcL hp (show PInt p ((4 / 3) ^ s) from pPw hp (pDv hp (pZ hp 4) h3) s) (qcMl hp
    (pMl hp (pMl hp u1.2.1 u2.2.1) (pMl hp u3.2.2 u4.2.2)) (tEU hp hp3 hb (pN hp k)).2.1
    (qcMl hp (pMl hp u1.2.1 u2.2.1) (pMl hp (gq _ x3).2.2 (gq _ (p1 hp)).2.2)
      (qcMl hp u1.2.1 (gq _ x2).2.1 g1 g2) (qcMl hp u3.2.2 (gq _ (p1 hp)).2.2 g3 g4))
    (qcS (qcM hp (hK.trans (gmL _)) (tEN hp hb k))))
  have hsgn : (-1 : ℚ) ^ m * (-1) ^ m = 1 := by rw [← pow_add]; exact Even.neg_one_pow ⟨m, rfl⟩
  have hgs : QCong ((4 / 3) ^ s * (C ((1 - p * y) / 4) * C ((3 - p * y) / 4) *
      (C (1 - p * y))⁻¹ * (C 1)⁻¹ * ((4 / 3) ^ (p - 1)) ^ k)) (gsV p N s y k) p K := by
    refine qcT hp (qcE hp (by ring)) (qcT hp hall (qcE hp ?_))
    unfold gsV; simp only [mul_inv, inv_inv, m, Nat.cast_add, Nat.cast_mul,
      show ∀ a : ℚ, a + (p * k + s) = a + s + p * k from fun _ => by ring]
    dsimp only [m] at hsgn
    have hsgn' : ((-1 : ℚ) ^ (p * k + s))⁻¹ * ((-1) ^ (p * k + s))⁻¹ = 1 := by
      rw [← mul_inv, hsgn, inv_one]
    linear_combination (4 / 3 : ℚ) ^ s *
      (gEv p N ((1 - p * y) / 4 + s + p * k) * gEv p N ((3 - p * y) / 4 + s + p * k) *
        (gEv p N (1 - p * y + s + p * k))⁻¹ * (gEv p N (1 + s + p * k))⁻¹ *
        ((gEv p N ((1 - p * y) / 4))⁻¹ * (gEv p N ((3 - p * y) / 4))⁻¹ *
          gEv p N (1 - p * y) * gEv p N 1 * tEv N ((4 / 3) ^ (p - 1)) k)) *
      (((-1 : ℚ) ^ (p * k + s))⁻¹ * ((-1) ^ (p * k + s))⁻¹ * hsgn + hsgn')
  have hep : ∀ a : ℤ, ∀ P : Prop, [Decidable P] → PInt p (if P then (p : ℚ) * ((a - y) / 4 + k) else
    1) :=
    fun a _ _ => by
      split_ifs
      exacts [pMl hp (pN hp p) (pAd hp (pDv hp (pSb hp (pZ hp a) hyp) h4) (pN hp k)), p1 hp]
  exact qcRt hp (hep 3 _) (qcRt hp (by simpa using hep 1 _) (qcL hp hup hgs))
private lemma morita_residue_zero {p N K : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hK : K ≤ gm (N + 1))
    {y : ℚ} (hy : QCong y 0 p 1) :
    let m := (p - 1) / 2; let x0 : ℚ := -(1 + y) / 2
    QCong (2 * (p * y - p * x0 - m) * ((1 - y) / 4 + x0) * gsV p N m y x0 -
      fcV p N y * (2 * (y - x0))) 0 p K := by
  classical
  intro m x0; have hpm : p - 1 = 2 * m := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega));
                                             omega
  have h2m : (p : ℚ) = 2 * m + 1 := by exact_mod_cast (show p = 2 * m + 1 by omega)
  have hyp := pQc hp (p0 hp) (qcM hp (Nat.zero_le 1) hy)
  have h2 : ¬(p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  have h3 : ¬(p : ℤ) ∣ 3 := ndS (by omega) (by omega); have h4 : ¬(p : ℤ) ∣ 4 := ndM hp h2 h2
  set py : ℚ := p * y; have hpy := pMl hp (pN hp p) hyp
  have gu : ∀ x, PInt p x → PUn p (gEv p N x) := fun _ => gEU hp hp3
  suffices hm : QCong (-(1 + 3 * py) / 4 * gsV p N m y x0) (fcV p N y) p K by
    have h0 := qcL hp (pAd hp (p1 hp) (pMl hp (pZ hp 3) hyp)) (qcB hp hm (qcR hp (fcV p N y)))
    rw [sub_self, mul_zero] at h0; push_cast at h0
    exact qcT hp (qcE hp (by dsimp [x0, py]; rw [h2m]; ring)) h0
  have hst := gES (N := N) hp hp3 hK (show PInt p (-(1 + 3 * py) / 4) by
    simpa using pDv hp (pNg (pAd hp (p1 hp) (pMl hp (pZ hp 3) hpy))) h4)
  have hnd : ¬QCong (-(1 + 3 * py) / 4) 0 p 1 := fun h => by
    have h3p : QCong (3 * py) 0 p 1 := qcP.mpr ⟨3 * y, pMl hp (pZ hp 3) hyp, by
      dsimp [py]; ring⟩
    have h1 : QCong (1 : ℚ) 0 p 1 := qcT hp (qcE hp (show (1 : ℚ) = -(4 * (-(1 + 3 * py) / 4)) - 3 *
      py by ring))
      (by have h4' := qcNg (qcL hp (pZ hp 4) h); push_cast at h4'; simpa using qcB hp h4' h3p)
    exact hp.not_dvd_one ((qcNt hp (k := 1)).mp (by simpa using h1))
  rw [if_neg hnd, show -(-(1 + 3 * py) / 4) = (1 + 3 * py) / 4 by ring, show -(1 + 3 * py) / 4 + 1 =
    (3 - 3 * py) / 4 by ring] at hst
  set b2 : ℚ := 2 ^ (p - 1); have hb2 : QCong (b2 - 1) 0 p 1 := qcP.mpr ⟨fq p 2, fqP hp h2, by
    have := pow_pred_eq_fq hp 2; dsimp [b2]; push_cast at this; linarith⟩
  have hd1 := gEval_dup (N := N) hp hp3 hK hyp
  have hd3 := gEval_dup (N := N) hp hp3 hK (pMl hp (pZ hp 3) hyp)
  dsimp only at hd1 hd3; rw [show (p : ℚ) * ((3 : ℤ) * y) = 3 * py by dsimp [py]; ring]
    at hd3
  have p1m := pSb hp (p1 hp) hpy; have p1p := pAd hp (p1 hp) hpy
  have u1c := gu ((1 - py) / 2) (pDv hp p1m h2); have u1cp := gu ((1 + py) / 2) (pDv hp p1p h2)
  have hrh : QCong ((gEv p N ((1 - py) / 2))⁻¹ ^ 2) (gEv p N ((1 + py) / 2) ^ 2) p K := by
    have hi := gEI (N := N) hp hp3 hK (show PInt p ((1 - py) / 2) from pDv hp p1m h2)
    rw [show 1 - (1 - py) / 2 = (1 + py) / 2 by ring] at hi
    have hsq := qcMl hp u1c.2.2 (pMl hp (pPw hp (pNg (p1 hp)) _) u1cp.2.1) hi hi
    exact qcT hp (by simpa only [sq] using hsq)
      (qcE hp (by rw [show ∀ a b : ℚ, a * b * (a * b) = a ^ 2 * b ^ 2 from fun _ _ => by ring,
        ← pow_mul, Even.neg_one_pow ⟨pres p ((1 - py) / 2), by ring⟩, one_mul]))
  have hr1 : QCong (gEv p N (1 - py)) (gEv p N (1 + py))⁻¹ p K := by
    have : Fact p.Prime := ⟨hp⟩; have hr := gER (N := N) hp hp3 hK p1m
    have hpr : pres p (1 - py) = 1 := by
      rw [prC hp p1m (p1 hp) (qcP.mpr ⟨-y, pNg hyp, by ring⟩)]
      simp [pres, redQ_one hp, ZMod.val_one p]
    have hs := gES (N := N) hp hp3 hK hpy
    rw [if_pos (qcP.mpr ⟨y, hyp, by ring⟩), add_comm _ 1] at hs
    exact qcCu hp (gu _ p1p) (by
      rw [mul_inv_cancel₀ (gu _ p1p).1]; refine qcT hp (qcRt hp (gu _ p1m).2.1 hs) ?_
      rw [show 1 - (1 - py) = py by ring, hpr, pow_one] at hr
      exact qcT hp (qcE hp (show -1 * gEv p N py * gEv p N (1 - py) =
        -(gEv p N (1 - py) * gEv p N py) by ring)) (by simpa using qcNg hr))
  set chi : ℚ := (legendreSym 3 (p : ℤ) : ℚ); set b43 : ℚ := (4 / 3) ^ (p - 1); set bc : ℚ := chi *
    (-3) ^ m
  have hb43 := b43Q hp hp3; have hbc := bC3Q hp hp3
  have tu : ∀ {b} (hb : QCong (b - 1) 0 p 1) x, PInt p x → PUn p (tEv N b x) :=
    fun hb _ => tEU hp hp3 hb
  have ut3 := tu hb2 (3 * y / 2) (by simpa using pDv hp (pMl hp (pZ hp 3) hyp) h2)
  have ut1 := tu hb2 (y / 2) (pDv hp hyp h2)
  have hexp : QCong (tEv N b2 (3 * y / 2) * (tEv N b2 (y / 2))⁻¹ * ((4 / 3) ^ m * tEv N b43 x0))
      (chi * (-1) ^ m * tEv N bc y) p K := by
    have ht2 : QCong (tEv N b2 (3 * y / 2) * (tEv N b2 (y / 2))⁻¹) (tEv N b2 y) p K :=
      qcCu hp ut1 (by rw [mul_left_comm, mul_inv_cancel₀ ut1.1, mul_one,
        show 3 * y / 2 = y / 2 + y by ring]; exact tEA hp hp3 hK hb2 (pDv hp hyp h2) hyp)
    have nh := pDv hp (pNg (p1 hp)) h2; have ny := pDv hp (pNg hyp) h2
    have hsp : QCong (tEv N b43 x0) (tEv N b43 (-1 / 2) * tEv N b43 (-y / 2)) p K := by
      simpa [show x0 = -1 / 2 + -y / 2 by dsimp [x0]; ring, neg_div] using tEA (N := N) hp hp3 hK
        hb43 nh ny
    have hbcu : PUn p bc := puQ hp (pu1 hp) (by simpa using qcA hp hbc (qcR hp 1))
    set b0 := b2 * bc⁻¹; have hc2 : chi ^ 2 = 1 := ls3S hp hp3
    have hb0 : QCong (b0 - 1) 0 p 1 := qcCu hp hbcu (by
      rw [mul_sub, mul_left_comm, mul_inv_cancel₀ hbcu.1, mul_one, mul_one, mul_zero]
      simpa using qcB hp hb2 hbc)
    have hb0u : PUn p b0 := puQ hp (pu1 hp) (by simpa using qcA hp hb0 (qcR hp 1))
    have hb0s : b0 ^ 2 = b43 := by
      dsimp [b0, b2, bc, b43]; rw [mul_pow, inv_pow, mul_pow, hc2, one_mul, ← pow_mul, ← pow_mul,
        mul_comm m 2, ← hpm, div_pow, show (-3 : ℚ) ^ (p - 1) = 3 ^ (p - 1) by
          rw [hpm, pow_mul, pow_mul]; norm_num,
        show (4 : ℚ) ^ (p - 1) = 2 ^ ((p - 1) * 2) by
          rw [mul_comm, pow_mul]; norm_num, div_eq_mul_inv]
    have h43m : (4 / 3 : ℚ) ^ m = chi * (-1) ^ m * b0 := by
      have : chi ≠ 0 := fun h => by simp [h] at hc2
      have : (-1 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      dsimp [b0, b2, bc]; rw [hpm, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num,
        show (-3 : ℚ) ^ m = (-1) ^ m * 3 ^ m by rw [← mul_pow]; norm_num, div_pow]
      have : (3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
    have htb0 : QCong (b0 * tEv N b43 (-1 / 2)) 1 p K := by
      have h1 := tEH (N := N) hp hp3 hK hb0 (pNg (p1 hp))
      rw [hb0s, show (-1 : ℚ) / 2 = -1 / 2 by ring] at h1
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simpa [tEv, qchoose] using qcT hp (qcL hp hb0u.2.1 h1)
          (by simpa [tEv, qchoose] using qcM hp hK (qcA hp hb0 (qcR hp 1)))
      · have h3 : tEv N b0 1 = b0 := by
          rw [show tEv N b0 1 = ∑ n ∈ range 2, (b0 - 1) ^ n * qchoose 1 n from
            (sum_subset (range_mono (by omega)) fun n _ hn => by
              rw [show (1 : ℚ) = (1 : ℕ) from rfl, qcN,
                Nat.choose_eq_zero_of_lt (by rw [mem_range] at hn; omega), Nat.cast_zero,
                  mul_zero]).symm]
          simp [sum_range_succ, qchoose]
        exact qcT hp (qcL hp hb0u.2.1 (qcT hp h1 (h3 ▸ tENg hp hp3 hK hb0 (p1 hp))))
          (by rw [mul_inv_cancel₀ hb0u.1]; exact qcR hp 1)
    have hty : QCong (tEv N b2 y * tEv N b43 (-y / 2)) (tEv N bc y) p K := by
      have hmb := tEM (N := N) hp hp3 hK hb0 hbc hyp
      rw [show b0 * bc = b2 from inv_mul_cancel_right₀ hbcu.1 b2] at hmb
      have h1 : QCong (tEv N b43 (-y / 2)) (tEv N b0 y)⁻¹ p K := by
        rw [← hb0s, show -y / 2 = (-y) / 2 by ring]
        exact qcT hp (tEH (N := N) hp hp3 hK hb0 (pNg hyp)) (tENg (N := N) hp hp3 hK hb0 hyp)
      have htu := tEU (N := N) hp hp3 hb0 hyp
      refine qcT hp (qcL hp (tEU (N := N) hp hp3 hb2 hyp).2.1 h1) (qcCu hp htu ?_)
      rw [mul_left_comm, mul_inv_cancel₀ htu.1, mul_one]; exact qcS hmb
    have h4p : PInt p ((4 / 3) ^ m) := pPw hp (pDv hp (pZ hp 4) h3) m
    have unh := (tu hb43 (-1 / 2) (by simpa [neg_div] using nh)).2.1
    have uny := (tu hb43 (-y / 2) (by simpa [neg_div] using ny)).2.1
    refine qcT hp (qcMl hp (pMl hp ut3.2.1 ut1.2.2) (pMl hp h4p (pMl hp unh uny))
      ht2 (qcL hp h4p hsp)) ?_
    rw [h43m]; exact qcT hp (qcE hp (by ring)) (qcT hp (qcL hp
      (pMl hp (legendreSym_three_pint hp) (pPw hp (pNg (p1 hp)) m))
      (qcMl hp (pMl hp hb0u.2.1 unh) (tu hbc y hyp).2.1 htb0 hty)) (qcE hp (by ring)))
  have h3py : PInt p (3 * py) := by simpa using pMl hp (pZ hp 3) hpy
  have u3a := gu ((1 - 3 * py) / 4) (pDv hp (pSb hp (p1 hp) h3py) h4)
  have u3b := gu ((3 - 3 * py) / 4) (pDv hp (pSb hp (pZ hp 3) h3py) h4)
  have u3c := gu ((1 - 3 * py) / 2) (pDv hp (pSb hp (p1 hp) h3py) h2)
  have u1a := gu ((1 - py) / 4) (pDv hp p1m h4)
  have u1b := gu ((3 - py) / 4) (pDv hp (pSb hp (pZ hp 3) hpy) h4)
  have hdr : QCong (gEv p N ((1 - 3 * py) / 4) * gEv p N ((3 - 3 * py) / 4) *
      (gEv p N ((1 - 3 * py) / 2))⁻¹ * (gEv p N ((1 - py) / 4))⁻¹ * (gEv p N ((3 - py) / 4))⁻¹)
      ((gEv p N ((1 - py) / 2))⁻¹ * (tEv N b2 (3 * y / 2) * (tEv N b2 (y / 2))⁻¹)) p K :=
    qcCu hp (puM hp (puM hp u1a u1b) u3c) (by
      have eL : gEv p N ((1 - py) / 4) * gEv p N ((3 - py) / 4) * gEv p N ((1 - 3 * py) / 2) *
          (gEv p N ((1 - 3 * py) / 4) * gEv p N ((3 - 3 * py) / 4) *
            (gEv p N ((1 - 3 * py) / 2))⁻¹ *
            (gEv p N ((1 - py) / 4))⁻¹ * (gEv p N ((3 - py) / 4))⁻¹) =
          gEv p N ((1 - 3 * py) / 4) * gEv p N ((3 - 3 * py) / 4) := by
        rw [show ∀ a b c x y : ℚ, a * b * c * (x * y * c⁻¹ * a⁻¹ * b⁻¹) =
          (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) * (x * y) from fun _ _ _ _ _ => by ring,
          mul_inv_cancel₀ u1a.1, mul_inv_cancel₀ u1b.1, mul_inv_cancel₀ u3c.1]; ring
      rw [show ((3 : ℤ) : ℚ) * y / 2 = 3 * y / 2 by push_cast; ring] at hd3
      rw [eL]; refine qcT hp hd3
        (qcS (qcT hp (qcE hp (by ring))
        (qcT hp (qcRt hp (pMl hp u3c.2.1 (pMl hp u1c.2.2 (pMl hp ut3.2.1 ut1.2.2))) hd1)
          (qcE hp (by
            rw [show ∀ k0 c c3 t1 t3 : ℚ,
                k0 * c * gEv p N (1 / 2) * t1 * (c3 * (c⁻¹ * (t3 * t1⁻¹))) =
              (c * c⁻¹) * (t1 * t1⁻¹) * (k0 * c3 * gEv p N (1 / 2) * t3) from
                fun _ _ _ _ _ => by ring,
              mul_inv_cancel₀ u1c.1, mul_inv_cancel₀ ut1.1]; ring))))))
  have htx : PInt p ((4 / 3) ^ m * tEv N b43 x0) := pMl hp (pPw hp (pDv hp (pZ hp 4) h3) m) (tu hb43
    x0 (pDv hp (pNg (pAd hp (p1 hp) hyp)) h2)).2.1
  have hrm : QCong (gEv p N (1 - py) * -gEv p N 1) (gEv p N (1 + py))⁻¹ p K := by
    simpa only [mul_one] using qcMl hp (gu (1 - py) p1m).2.1 (p1 hp) hr1
      (by simpa using qcNg (gE1 (N := N) hp hp3 hK))
  have hs0 : -(1 + 3 * py) / 4 * gsV p N m y x0 = -(1 + 3 * py) / 4 * gEv p N (-(1 + 3 * py) / 4) *
      (gEv p N ((1 - 3 * py) / 4) * (gEv p N ((1 - 3 * py) / 2))⁻¹ *
        (gEv p N ((1 - py) / 4))⁻¹ * (gEv p N ((3 - py) / 4))⁻¹ *
        (gEv p N ((1 - py) / 2))⁻¹ * gEv p N (1 - py) * gEv p N 1 *
        ((4 / 3) ^ m * tEv N b43 x0)) := by
    unfold gsV; dsimp only [py, x0, b43]
    rw [show (1 - p * y) / 4 + m + p * (-(1 + y) / 2) = -(1 + 3 * (p * y)) / 4 by linarith,
      show (3 - p * y) / 4 + m + p * (-(1 + y) / 2) = (1 - 3 * (p * y)) / 4 by linarith,
      show 1 - p * y + m + p * (-(1 + y) / 2) = (1 - 3 * (p * y)) / 2 by linarith,
      show 1 + (m : ℚ) + p * (-(1 + y) / 2) = (1 - p * y) / 2 by linarith]; ring
  rw [hs0]
  have up1m := gu (1 - py) p1m; have up1p := gu (1 + py) p1p; have up1 := gu 1 (p1 hp)
  have s1 := qcRt hp (pMl hp (pMl hp (pMl hp (pMl hp (pMl hp (pMl hp (pMl hp u3a.2.1 u3c.2.2)
    u1a.2.2) u1b.2.2) u1c.2.2) up1m.2.1) up1.2.1) htx) (qcNg (qcS hst))
  have s2 := qcMl hp (pMl hp (pMl hp (pMl hp (pMl hp u3a.2.1 u3b.2.1) u3c.2.2) u1a.2.2) u1b.2.2)
    (pMl hp (pMl hp u1c.2.2 up1p.2.2) htx) hdr (qcRt hp htx (qcL hp u1c.2.2 hrm))
  have s3 := qcMl hp (pMl hp (pPw hp u1c.2.2 2) up1p.2.2)
    (pMl hp (pMl hp (legendreSym_three_pint hp) (pPw hp (pNg (p1 hp)) m)) (tu hbc y hyp).2.1)
    (qcRt hp up1p.2.2 hrh) hexp
  exact qcT hp (qcE hp (by ring))
    (qcT hp s1 (qcT hp (qcE hp (by ring)) (qcT hp s2 (qcT hp (qcE hp (by ring))
    (qcT hp s3 (qcE hp (by unfold fcV; dsimp [chi, bc, py]; ring)))))))
private def jpH (p N : ℕ) : JPl :=
  let m := (p - 1) / 2
  jpSub (jpM (N + 1) (jpM (N + 1) (jpL (-2 * (m : ℚ)) (2 * (p : ℚ)) (-2 * (p : ℚ)))
      (jpGs p (N + 1) m)) (jpL (1 / 4) (-1 / 4) 1))
    (jpM (N + 1) (jpFac p (N + 1)) (jpL 0 2 (-2)))
private def jpDivAux (N : ℕ) (H : JPl) : ℕ → Jet
  | 0 => jZ
  | t + 1 => jSc (1 / 2) (jB (H (N - t + 1)) (jM (1, 1, 0) (jpDivAux N H t)))
private def jpDv (N : ℕ) (H : JPl) : JPl := fun i => if i ≤ N then jpDivAux N H (N + 1 - i) else jZ
private lemma jpDS (N : ℕ) (H : JPl) {i : ℕ} (hi : i ≤ N) :
    jpDv N H i = jSc (1 / 2) (jB (H (i + 1)) (jM (1, 1, 0) (jpDv N H (i + 1)))) := by
  unfold jpDv; rw [if_pos hi, show N + 1 - i = (N - i) + 1 by omega, jpDivAux,
    show N - (N - i) = i by omega]
  by_cases hiN : i = N
  · subst hiN; simp [jpDivAux]
  · rw [if_pos (by omega : i + 1 ≤ N), show N + 1 - (i + 1) = N - i by omega]
private lemma jpH_div_props {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) : JSl p (jpDv N (jpH p N)) ∧
    ∀ K r (y x : ℚ), 1 ≤ r → K ≤ 3 * r → K ≤ sl (N + 1) → QCong y 0 p r → PInt p x →
      let m := (p - 1) / 2
      QCong ((1 + y + 2 * x) * jpE N (jpDv N (jpH p N)) y x)
        (2 * ((p : ℚ) * y - (p : ℚ) * x - (m : ℚ)) * ((1 - y) / 4 + x) *
          gsV p (N + 1) m y x - fcV p (N + 1) y * (2 * (y - x))) p K := by
  have h2 : ¬ (p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  have h4 : ¬ (p : ℤ) ∣ 4 := ndM hp h2 h2; set m := (p - 1) / 2
  set L1 := jpL (-2 * (m : ℚ)) (2 * (p : ℚ)) (-2 * (p : ℚ))
  set L2 := jpL (1 / 4) (-1 / 4) 1; set L3 := jpL 0 2 (-2)
  have hL1s : JSl p L1 := jSL hp (pMl hp (pZ hp (-2)) (pN hp m)) (pMl hp (pZ hp 2) (pN hp p))
    (qcP.mpr ⟨-2, pZ hp (-2), by ring⟩)
  have hGs := (jpGsP (N := N + 1) (s := m) hp hp3).1; have hFs := (jpFcP (N := N + 1) hp hp3).1
  have hAs : JSl p (jpM (N + 1) L1 (jpGs p (N + 1) m)) := jSM hp (N + 1) hL1s hGs
  have hL2p : ∀ j, JCg p 0 (L2 j) := fun j => by
    dsimp [L2, jpL]; split_ifs
    · exact ⟨qcZ.mpr (pDv hp (p1 hp) h4), qcZ.mpr (pDv hp (pZ hp (-1)) h4), qcR hp 0⟩
    · exact ⟨qcZ.mpr (p1 hp), qcR hp 0, qcR hp 0⟩
    · exact jC0 hp 0
  have hL3p : ∀ j, JCg p 0 (L3 j) := fun j => by
    dsimp [L3, jpL]; split_ifs
    · exact ⟨qcR hp 0, qcZ.mpr (pZ hp 2), qcR hp 0⟩
    · exact ⟨qcZ.mpr (pZ hp (-2)), qcR hp 0, qcR hp 0⟩
    · exact jC0 hp 0
  have hH_shift : ∀ i, JCg p (sl i) (jpH p N (i + 1)) := fun i => by
    have hsh : ∀ {P L : JPl}, JSl p P → (∀ j, JCg p 0 (L j)) → (∀ j, 1 < j → L j = jZ) →
        JCg p (sl i) (jpM (N + 1) P L (i + 1)) := fun hP hLp hLs => by
      unfold jpM; split_ifs
      · refine jCSm hp _ _ fun j hj => ?_
        rw [mem_range_succ_iff] at hj; by_cases hji : j < i
        · rw [hLs (i + 1 - j) (by omega)]
          simpa [jM, jZ] using jC0 hp (sl i)
        · exact jCM hp (by simpa using slM (show i ≤ j by omega))
            (jCMl hp (hP j) (hLp (i + 1 - j)))
      · exact jC0 hp _
    exact jCB hp (hsh hAs hL2p fun j hj => by simp [jpL, show j ≠ 0 by omega, show j ≠ 1 by omega])
      (hsh hFs hL3p fun j hj => by simp [jpL, show j ≠ 0 by omega, show j ≠ 1 by omega])
  have h11 : JCg p 0 (1, 1, 0) := ⟨qcZ.mpr (p1 hp), qcZ.mpr (p1 hp), qcR hp 0⟩
  have h12 : QCong (1 / 2 : ℚ) 0 p 0 := qcZ.mpr (pDv hp (p1 hp) h2); set Q := jpDv N (jpH p N)
  have hQs : JSl p Q := by
    have haux : ∀ t ≤ N + 1, JCg p (sl (N + 1 - t)) (Q (N + 1 - t)) := fun t => by
      induction t with
      | zero => intro _; simp [Q, jpDv, jC0 hp]
      | succ t ih =>
        intro ht; rw [show N + 1 - (t + 1) = N - t by omega]; dsimp only [Q]
        rw [jpDS N (jpH p N) (by omega), show N - t + 1 = N + 1 - t by omega]
        have hmt : JCg p (sl (N - t)) (jM (1, 1, 0) (Q (N + 1 - t))) := by
          simpa using jCMl hp h11 (jCM hp (slM (by omega)) (ih (by omega)))
        have hhs : JCg p (sl (N - t)) (jpH p N (N + 1 - t)) := by
          simpa [show N - t + 1 = N + 1 - t by omega] using hH_shift (N - t)
        simpa [Q, one_div] using jCS hp h12 (jCB hp hhs hmt)
    intro i; by_cases hi : i ≤ N
    · simpa [show N + 1 - (N + 1 - i) = i by omega] using haux (N + 1 - i) (by omega)
    · simp [Q, jpDv, hi, jC0 hp]
  refine ⟨hQs, fun K r y x hr hKr hKN hy hx => ?_⟩
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  have hHev : ∀ z : ℚ, PInt p z → QCong (jpE (N + 1) (jpH p N) y z)
      (2 * ((p : ℚ) * y - (p : ℚ) * z - (m : ℚ)) * ((1 - y) / 4 + z) *
        gsV p (N + 1) m y z - fcV p (N + 1) y * (2 * (y - z))) p K := fun z hz => by
    have hKN2 : K ≤ sl (N + 2) := le_trans hKN (slM (by omega))
    have hAev : QCong (jpE (N + 1) (jpM (N + 1) L1 (jpGs p (N + 1) m)) y z)
        (2 * ((p : ℚ) * y - (p : ℚ) * z - (m : ℚ)) * gsV p (N + 1) m y z) p K := by
      have hm1 := jpEM (N := N + 1) (K := K) hp hKr hKN2 hL1s hGs hy hz
      rw [show jpE (N + 1) L1 y z = 2 * ((p : ℚ) * y - (p : ℚ) * z - (m : ℚ)) by
        dsimp [L1]; rw [jpEL (by omega)]; ring] at hm1
      exact qcT hp hm1 (qcL hp (pMl hp (pZ hp 2) (pSb hp (pSb hp (pMl hp (pN hp p) hyp)
          (pMl hp (pN hp p) hz)) (pN hp m)))
        ((jpGsP hp hp3).2 K r y z hKr hKN2 hy hz))
    have hmL : ∀ {P L : JPl}, JSl p P → (∀ j, JCg p 0 (L j)) → (∀ j, 1 < j → L j = jZ) →
        QCong (jpE (N + 1) (jpM (N + 1) P L) y z) (jpE (N + 1) P y z * jpE (N + 1) L y z) p K :=
      fun hP hLp hLs => jpEMx hp hKr (fun i _ => jCM hp (Nat.zero_le _) (hP i))
        (fun i _ => hLp i) (fun i hi j _ hij => by
          by_cases h : 1 < j
          · simp [hLs j h, jE0, qcR hp]
          · obtain rfl : i = N + 1 := by omega
            simpa using qcRt hp (jEP hp (hLp j) hyp) (qcM hp hKN (jEQ hp (hP _) hyp))) hy hz
    have hmL2 := hmL hAs hL2p fun j hj => by simp [L2, jpL, show j ≠ 0 by omega, show j ≠ 1 by
      omega]
    have hmL3 := hmL hFs hL3p fun j hj => by simp [L3, jpL, show j ≠ 0 by omega, show j ≠ 1 by
      omega]
    rw [show jpE (N + 1) L2 y z = (1 - y) / 4 + z by dsimp [L2]; rw [jpEL (by omega)]; ring] at hmL2
    rw [show jpE (N + 1) L3 y z = 2 * (y - z) by dsimp [L3]; rw [jpEL (by omega)]; ring] at hmL3
    unfold jpH; rw [jpEB]; exact qcT hp (qcB hp (qcT hp hmL2 (qcRt hp
        (pAd hp (pDv hp (pSb hp (p1 hp) hyp) h4) hz) hAev))
      (qcT hp hmL3 (qcRt hp (pMl hp (pZ hp 2) (pSb hp hyp hz))
        ((jpFcP hp hp3).2 K r y z hKr hKN2 hy hz)))) (qcE hp (by ring))
  set rem0 : Jet := jB (jpH p N 0) (jM (1, 1, 0) (Q 0))
  have hdiv_id : ∀ z : ℚ, PInt p z → QCong (jpE (N + 1) (jpH p N) y z)
      (jEv rem0 y + (1 + y + 2 * z) * jpE N Q y z) p K := fun z hz => by
    have hcoef : ∀ i ≤ N, QCong (jEv (jpH p N (i + 1)) y)
        (2 * jEv (Q i) y + (1 + y) * jEv (Q (i + 1)) y) p K := fun i hi => by
      have hs := congr_arg (fun a => jEv a y) (jpDS N (jpH p N) hi)
      simp only [jES, jEB] at hs; rw [show jEv (jpH p N (i + 1)) y =
        2 * jEv (Q i) y + jEv (jM (1, 1, 0) (Q (i + 1))) y by dsimp [Q]; linarith]
      have hm := jEM (K := K) hp hKr h11 (jCM hp (Nat.zero_le _) (hQs (i + 1))) hy
      rw [show jEv (1, 1, 0) y = 1 + y by simp [jEv]] at hm
      exact qcA hp (qcR hp _) hm
    have h0c : QCong (jEv (jpH p N 0) y) (jEv rem0 y + (1 + y) * jEv (Q 0) y) p K := by
      rw [show jEv (jpH p N 0) y = jEv rem0 y + jEv (jM (1, 1, 0) (Q 0)) y by
        simp [rem0, jEB]]
      have hm := jEM (K := K) hp hKr h11 (hQs 0) hy
      rw [show jEv (1, 1, 0) y = 1 + y by simp [jEv]] at hm
      exact qcA hp (qcR hp _) hm
    have hQN1 : Q (N + 1) = jZ := by simp [Q, jpDv]
    have hsum : QCong (jpE (N + 1) (jpH p N) y z)
        (jEv rem0 y + (1 + y) * jEv (Q 0) y + ∑ i ∈ range (N + 1),
          (2 * jEv (Q i) y + (1 + y) * jEv (Q (i + 1)) y) * z ^ (i + 1)) p K := by
      unfold jpE; rw [sum_range_succ', pow_zero, mul_one, add_comm]
      exact qcA hp h0c (qcSm hp _ _ _ fun i hi =>
        qcRt hp (pPw hp hz (i + 1)) (hcoef i (mem_range_succ_iff.mp hi)))
    refine qcT hp hsum (qcE hp ?_)
    have hsp : ∑ i ∈ range (N + 1), (2 * jEv (Q i) y + (1 + y) * jEv (Q (i + 1)) y) * z ^ (i + 1) =
        2 * z * jpE N Q y z +
        (1 + y) * ∑ i ∈ range (N + 1), jEv (Q (i + 1)) y * z ^ (i + 1) := by
      unfold jpE; rw [show ∑ i ∈ range (N + 1),
            (2 * jEv (Q i) y + (1 + y) * jEv (Q (i + 1)) y) * z ^ (i + 1) =
          (∑ i ∈ range (N + 1), 2 * z * (jEv (Q i) y * z ^ i)) +
          (∑ i ∈ range (N + 1), (1 + y) * (jEv (Q (i + 1)) y * z ^ (i + 1))) by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [pow_succ]; ring,
        ← mul_sum, ← mul_sum]
    have hsh : jEv (Q 0) y + ∑ i ∈ range (N + 1), jEv (Q (i + 1)) y * z ^ (i + 1) =
        jpE N Q y z := by
      have := sum_range_succ' (fun i => jEv (Q i) y * z ^ i) (N + 1)
      rw [sum_range_succ _ (N + 1), hQN1, jE0, zero_mul, add_zero,
          pow_zero, mul_one] at this; unfold jpE; linarith
    linear_combination hsp + (1 + y) * hsh
  set x0 : ℚ := -(1 + y) / 2; have hx0 : PInt p x0 := pDv hp (pNg (pAd hp (p1 hp) hyp)) h2
  have hrem0 : QCong (jEv rem0 y) 0 p K := by
    have h1 := hdiv_id x0 hx0
    rw [show 1 + y + 2 * x0 = 0 by dsimp [x0]; ring, zero_mul, add_zero] at h1
    exact qcT hp (qcS h1) (qcT hp (hHev x0 hx0)
      (morita_residue_zero hp hp3 (le_trans (le_trans hKN (slG (N + 1))) (gmM (by omega)))
        (qcM hp hr hy)))
  have hadd0 : QCong (jEv rem0 y + (1 + y + 2 * x) * jpE N Q y x)
      ((1 + y + 2 * x) * jpE N Q y x) p K := by
    simpa using qcA hp hrem0 (qcR hp ((1 + y + 2 * x) * jpE N Q y x))
  exact qcT hp (qcS hadd0) (qcT hp (qcS (hdiv_id x hx)) (hHev x hx))
private def jpDs (p N s : ℕ) : JPl := if s = (p - 1) / 2 then jpDv N (jpH p N) else
    let e1 := if (p - 1) / 4 < s then jpL ((p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ) else jpCn jOn
    let e2 := if (3 * p - 1) / 4 < s then jpL (3 * (p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ)
              else jpCn jOn
    jpM N (jpM N (jpL (-2 * (s : ℚ)) (2 * (p : ℚ)) (-2 * (p : ℚ))) (jpGo p N (2 * (s : ℚ) + 1)))
      (jpM N (jpGs p N s) (jpM N e1 e2))
private def jpD (p N : ℕ) : JPl := jpSm (range p) (jpDs p N)
private lemma jpDP {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hN : 1 ≤ N) : JSl p (jpD p N) ∧
    ∀ K d r (y : ℚ) (k : ℕ), 1 ≤ r → K + d ≤ 3 * r → K + d ≤ sl (N + 1) →
      QCong y 0 p r → PInt p (uTm y k) →
      (∃ e ≤ d, ∃ u : ℚ, PUn p u ∧ y + 2 * (k : ℚ) + 1 = (p : ℚ) ^ e * u) →
      (∀ j < k, (1 - y) / 4 + (j : ℚ) ≠ 0 ∧ (3 - y) / 4 + (j : ℚ) ≠ 0 ∧ 1 - y + (j : ℚ) ≠ 0) →
      QCong ((∑ s ∈ range p, fTm ((p : ℚ) * y) (p * k + s)) - fcV p (N + 1) y * fTm y k)
        (uTm y k * jpE N (jpD p N) y (k : ℚ)) p K := by
  have h2 : ¬ (p : ℤ) ∣ 2 := ndS (by omega) (by omega)
  have h4 : ¬ (p : ℤ) ∣ 4 := ndM hp h2 h2
  have hpq : QCong (p : ℚ) 0 p 1 := qcP.mpr ⟨1, p1 hp, by ring⟩
  have h2su : ∀ s < p, s ≠ (p - 1) / 2 → PUn p (2 * (s : ℚ) + 1) := fun s hs hne => by
    have hnd : ¬ p ∣ 2 * s + 1 := by
      rintro ⟨q, hq⟩
      have : p = 2 * ((p - 1) / 2) + 1 := by
        rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega
      have hq1 : q = 1 := by
        rcases Nat.eq_zero_or_pos q with rfl | _; · omega
        · by_contra h2'; have := Nat.mul_le_mul_left p (show 2 ≤ q by omega); omega
      subst hq1; omega
    simpa [Nat.cast_add, Nat.cast_mul] using puN hp hnd
  have he1s : ∀ s, JSl p (if (p - 1) / 4 < s then jpL ((p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ)
      else jpCn jOn) := fun s => by
    split_ifs
    · exact jSL hp (pDv hp (pN hp p) h4) (pDv hp (pNg (pN hp p)) h4) hpq
    · exact jSC hp ⟨qcZ.mpr (p1 hp), qcR hp 0, qcR hp 0⟩
  have he2s : ∀ s, JSl p (if (3 * p - 1) / 4 < s then
      jpL (3 * (p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ) else jpCn jOn) := fun s => by
    split_ifs
    · exact jSL hp (pDv hp (pMl hp (pZ hp 3) (pN hp p)) h4) (pDv hp (pNg (pN hp p)) h4) hpq
    · exact jSC hp ⟨qcZ.mpr (p1 hp), qcR hp 0, qcR hp 0⟩
  refine ⟨jSSm hp _ _ fun s hs => by
    rw [mem_range] at hs; unfold jpDs; by_cases hsm : s = (p - 1) / 2
    · rw [if_pos hsm]; exact (jpH_div_props hp hp3).1
    · rw [if_neg hsm]
      exact jSM hp N (jSM hp N (jSL hp (pMl hp (pZ hp (-2)) (pN hp s)) (pMl hp (pZ hp 2) (pN hp p))
          (qcP.mpr ⟨-2, pZ hp (-2), by ring⟩))
        (jpGP hp (h2su s hs hsm)).1)
        (jSM hp N (jpGsP (s := s) hp hp3).1 (jSM hp N (he1s s) (he2s s))),
    fun K d r y k hr hKr hKN hy hup hden hnz => ?_⟩
  have hyp : PInt p y := pQc hp (p0 hp) (qcM hp (Nat.zero_le r) hy)
  have hkp : PInt p (k : ℚ) := pN hp k; set m := (p - 1) / 2; rw [jpD, jpESm, mul_sum,
      show (∑ s ∈ range p, fTm ((p : ℚ) * y) (p * k + s)) - fcV p (N + 1) y * fTm y k =
        ∑ s ∈ range p, (fTm ((p : ℚ) * y) (p * k + s) -
          if s = m then fcV p (N + 1) y * fTm y k else 0) by
        simp [sum_sub_distrib, mem_range.mpr (show m < p by omega)]]
  refine qcSm hp _ _ _ fun s hs => ?_
  rw [mem_range] at hs; by_cases hsm : s = m
  · subst hsm; rw [if_pos rfl, jpDs, if_pos rfl]
    rcases hden with ⟨e, hed, ud, hud, hdeq⟩; have h2m : (p : ℚ) = 2 * (m : ℚ) + 1 := by
      exact_mod_cast (show p = 2 * m + 1 by rcases hp.odd_of_ne_two (by omega) with ⟨t, ht⟩; omega)
    have hpy_den : (p : ℚ) * y + 2 * ((p * k + m : ℕ) : ℚ) + 1 =
        (p : ℚ) * (y + 2 * (k : ℚ) + 1) := by push_cast; rw [h2m]; ring
    have hd_nz : y + 2 * (k : ℚ) + 1 ≠ 0 :=
      hdeq ▸ mul_ne_zero (pow_ne_zero e (Nat.cast_ne_zero.mpr hp.ne_zero)) hud.1
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hKeN : K + e + 1 ≤ gm (N + 2) := by
      exact le_trans (by omega : K + e + 1 ≤ K + d + 1)
        (le_trans (Nat.add_le_add_right hKN 1) (slSG N))
    have husp := uTerm_p_split (N := N + 1) (K := K + e + 1) (s := m) (k := k) hp hp3 hKeN hs
      (qcM hp hr hy) hup hnz
    rw [if_pos (show (p - 1) / 4 < m by omega),
        if_neg (show ¬ (3 * p - 1) / 4 < m by omega), mul_one] at husp
    have husp' : QCong ((p : ℚ)⁻¹ * uTm ((p : ℚ) * y) (p * k + m))
        (uTm y k * gsV p (N + 1) m y (k : ℚ) * ((1 - y) / 4 + (k : ℚ))) p (K + e) :=
      qcCp (d := 1) hp (by
        simpa [pow_one, mul_inv_cancel_left₀ hp0, add_comm 1 (K + e)] using
          qcT hp husp (qcE hp (by ring)))
    have h1 := qcB hp (qcL hp (pMl hp (pZ hp 2) (pSb hp
        (pSb hp (pMl hp (pN hp p) hyp) (pMl hp (pN hp p) hkp))
        (pN hp m))) husp')
      (qcR hp (fcV p (N + 1) y * (2 * (y - (k : ℚ))) * uTm y k))
    have h2 := qcL hp hup ((jpH_div_props hp hp3).2 (K + e) r y (k : ℚ) hr
      (by omega) (le_trans (by omega) hKN) hy hkp)
    have hcomb : QCong ((y + 2 * (k : ℚ) + 1) *
        (fTm ((p : ℚ) * y) (p * k + m) - fcV p (N + 1) y * fTm y k))
        ((y + 2 * (k : ℚ) + 1) * (uTm y k * jpE N (jpDv N (jpH p N)) y (k : ℚ)))
        p (K + e) := by
      rw [show (y + 2 * (k : ℚ) + 1) *
            (fTm ((p : ℚ) * y) (p * k + m) - fcV p (N + 1) y * fTm y k) =
          2 * ((p : ℚ) * y - (p : ℚ) * (k : ℚ) - (m : ℚ)) *
            ((p : ℚ)⁻¹ * uTm ((p : ℚ) * y) (p * k + m)) -
          fcV p (N + 1) y * (2 * (y - (k : ℚ))) * uTm y k by
        unfold fTm; rw [hpy_den]; push_cast; field_simp; ring]
      exact qcT hp h1 (qcT hp (qcE hp (by ring)) (qcT hp (qcS h2) (qcE hp (by ring))))
    rw [hdeq, mul_assoc, mul_assoc, add_comm K e] at hcomb
    exact qcCu hp hud (qcCp (d := e) hp hcomb)
  · rw [if_neg hsm, sub_zero, jpDs, if_neg hsm]
    have hKr' : K ≤ 3 * r := by omega
    have hKN' : K ≤ sl (N + 1) := le_trans (by omega) hKN
    have hKN1 : K ≤ gm (N + 1) := le_trans hKN' (slG (N + 1))
    have husp := uTerm_p_split (N := N) (K := K) (s := s) (k := k) hp hp3 hKN1 hs
      (qcM hp hr hy) hup hnz
    have mulC := fun {A B a b} => jMulC (A := A) (B := B) (a := a) (b := b) hp hKr' hKN' hy hkp
    have hE1 : jpE N (if (p - 1) / 4 < s then jpL ((p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ)
        else jpCn jOn) y (k : ℚ) =
        if (p - 1) / 4 < s then (p : ℚ) * ((1 - y) / 4 + (k : ℚ)) else 1 := by
      split_ifs; · rw [jpEL hN]; ring
      · simp [jpEC, jE1]
    have hE2 : jpE N (if (3 * p - 1) / 4 < s then
        jpL (3 * (p : ℚ) / 4) (-(p : ℚ) / 4) (p : ℚ) else jpCn jOn) y (k : ℚ) =
        if (3 * p - 1) / 4 < s then (p : ℚ) * ((3 - y) / 4 + (k : ℚ)) else 1 := by
      split_ifs; · rw [jpEL hN]; ring
      · simp [jpEC, jE1]
    set Num := jpL (-2 * (s : ℚ)) (2 * (p : ℚ)) (-2 * (p : ℚ))
    have hNums : JSl p Num := jSL hp (pMl hp (pZ hp (-2)) (pN hp s)) (pMl hp (pZ hp 2) (pN hp p))
      (qcP.mpr ⟨-2, pZ hp (-2), by ring⟩)
    have hgm := jpGP (N := N) hp (h2su s hs hsm)
    have hde : (2 * (s : ℚ) + 1) + (p : ℚ) * (y + 2 * (k : ℚ)) =
        (p : ℚ) * y + 2 * ((p * k + s : ℕ) : ℚ) + 1 := by push_cast; ring
    have hdev := mulC (jSM hp N hNums hgm.1)
      (jSM hp N (jpGsP (s := s) hp hp3).1 (jSM hp N (he1s s) (he2s s)))
      (mulC hNums hgm.1 (qcE hp (jpEL hN _ _ _ _ _))
        (hde ▸ hgm.2 K r y (k : ℚ) hKr' (le_trans hKN1 (gmL _)) hy hkp))
      (mulC (jpGsP hp hp3).1 (jSM hp N (he1s s) (he2s s))
        ((jpGsP hp hp3).2 K r y (k : ℚ) hKr' hKN' hy hkp)
        (mulC (he1s s) (he2s s) (qcE hp hE1) (qcE hp hE2)))
    unfold fTm; rw [div_eq_mul_inv]; have hnp : PInt p (2 * ((p : ℚ) * y - ((p * k + s : ℕ) : ℚ)) *
        ((p : ℚ) * y + 2 * ((p * k + s : ℕ) : ℚ) + 1)⁻¹) :=
      pMl hp (pMl hp (pZ hp 2) (pSb hp (pMl hp (pN hp p) hyp) (pN hp _)))
        (hde ▸ (puQ hp (h2su s hs hsm) (qcP.mpr ⟨y + 2 * k, pAd hp hyp (pMl hp (pZ hp 2) hkp),
            by ring⟩)).2.2)
    exact qcT hp (qcL hp hnp husp)
      (qcT hp (qcE hp (by push_cast; split_ifs <;> ring)) (qcS (qcL hp hup hdev)))
private def opJet (j i : ℕ) : Jet :=
  let b : ℕ → ℚ := fun k => if k ≤ j then (j.choose k : ℚ) else 0
  jA (jA (jA (jSc (b i) (3, -4, 1)) (if 1 ≤ i then jSc (b (i - 1)) (16, -8, 0) else jZ))
    (if 2 ≤ i then jSc (b (i - 2)) (16, 0, 0) else jZ))
    (jA (if i = j + 1 then (0, 12, 0) else jZ) (if i = j + 2 then (-12, 0, 0) else jZ))
private lemma opJet_top (j : ℕ) : opJet j (j + 2) = (4, 0, 0) := by
  unfold opJet; dsimp only
  simp [show ¬ j + 2 ≤ j by omega, show ¬ j + 1 ≤ j by omega, show 1 ≤ j + 2 by omega,
    show 2 ≤ j + 2 by omega, show j + 2 - 2 = j by omega, jA, jSc, jZ]
  norm_num
private lemma opGt (j i : ℕ) (hi : j + 2 < i) : opJet j i = jZ := by
  unfold opJet; dsimp only
  rw [if_neg (show ¬ i ≤ j by omega), if_pos (by omega), if_neg (show ¬ i - 1 ≤ j by omega),
      if_pos (by omega), if_neg (show ¬ i - 2 ≤ j by omega), if_neg (by omega), if_neg (by omega)]
  simp [jA, jSc, jZ]
private lemma opJet_pint {p : ℕ} (hp : p.Prime) (j i : ℕ) : JCg p 0 (opJet j i) := by
  have hmk : ∀ a b c : ℤ, JCg p 0 ((a : ℚ), (b : ℚ), (c : ℚ)) := fun a b c =>
    ⟨qcZ.mpr (pZ hp a), qcZ.mpr (pZ hp b), qcZ.mpr (pZ hp c)⟩
  have hbp : ∀ k, QCong (if k ≤ j then (j.choose k : ℚ) else 0) 0 p 0 := fun k => by
    split_ifs; · exact qcZ.mpr (pN hp _)
    · exact qcR hp 0
  unfold opJet; dsimp only; have hsc : ∀ c : ℚ, QCong c 0 p 0 → ∀ x y z : ℤ,
      JCg p 0 (jSc c ((x : ℚ), (y : ℚ), (z : ℚ))) :=
    fun c hc x y z => by simpa using jCS hp hc (hmk x y z)
  have h1 : JCg p 0 (if 1 ≤ i then jSc (if i - 1 ≤ j then (j.choose (i - 1) : ℚ) else 0)
      (16, -8, 0) else jZ) := by
    by_cases h : 1 ≤ i
    · rw [if_pos h]; simpa using hsc _ (hbp (i - 1)) 16 (-8) 0
    · rw [if_neg h]; exact jC0 hp 0
  have h2 : JCg p 0 (if 2 ≤ i then jSc (if i - 2 ≤ j then (j.choose (i - 2) : ℚ) else 0)
      (16, 0, 0) else jZ) := by
    by_cases h : 2 ≤ i
    · rw [if_pos h]; simpa using hsc _ (hbp (i - 2)) 16 0 0
    · rw [if_neg h]; exact jC0 hp 0
  refine jCA hp (jCA hp (jCA hp (by simpa using hsc _ (hbp i) 3 (-4) 1) h1) h2)
    (jCA hp (by split_ifs; exacts [by simpa using hmk 0 12 0, jC0 hp 0])
      (by split_ifs; exacts [by simpa using hmk (-12) 0 0, jC0 hp 0]))
private lemma opEv (j : ℕ) (y x : ℚ) : ∑ i ∈ range (j + 3), jEv (opJet j i) y * x ^ i =
      (4 * x + 1 - y) * (4 * x + 3 - y) * (x + 1) ^ j - 12 * x * (x - y) * x ^ j := by
  have hbin : (x + 1) ^ j = ∑ k ∈ range (j + 1), (j.choose k : ℚ) * x ^ k := by
    rw [add_pow]; exact sum_congr rfl fun _ _ => by ring
  set b : ℕ → ℚ := fun k => if k ≤ j then (j.choose k : ℚ) else 0
  have hs0 : ∑ i ∈ range (j + 3), b i * x ^ i = (x + 1) ^ j := by
    rw [hbin]; symm; refine (sum_congr rfl fun i hi => by
      simp only [b, if_pos (mem_range_succ_iff.mp hi)]).trans
      (sum_subset (range_mono (by omega)) fun i _ hi => by
        simp only [mem_range] at hi; dsimp only [b]; rw [if_neg (by omega), zero_mul])
  have hs1 : ∑ i ∈ range (j + 3), (if 1 ≤ i then b (i - 1) else 0) * x ^ i = x * (x + 1) ^ j := by
    rw [sum_range_succ', if_neg (by omega), zero_mul, add_zero, hbin, mul_sum]
    refine (sum_subset (range_mono (by omega)) fun i _ hi => ?_).symm.trans
      (sum_congr rfl fun i hi => by
        rw [if_pos (by omega), Nat.add_sub_cancel, pow_succ]
        simp [b, mem_range_succ_iff.mp hi]; ring)
    simp only [mem_range] at hi; simp [b, show ¬ i ≤ j by omega]
  have hs2 : ∑ i ∈ range (j + 3), (if 2 ≤ i then b (i - 2) else 0) * x ^ i =
      x ^ 2 * (x + 1) ^ j := by
    rw [sum_range_succ', if_neg (by omega), zero_mul, add_zero,
        sum_range_succ', if_neg (by omega), zero_mul, add_zero, hbin, mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [if_pos (by omega), show i + 1 + 1 - 2 = i by omega, pow_succ, pow_succ]
      simp only [b, if_pos (mem_range_succ_iff.mp hi)]; ring
  have h1 : ∀ i, jEv (opJet j i) y * x ^ i = (3 - 4 * y + y ^ 2) * (b i * x ^ i) +
      (16 - 8 * y) * ((if 1 ≤ i then b (i - 1) else 0) * x ^ i) +
      16 * ((if 2 ≤ i then b (i - 2) else 0) * x ^ i) +
      (if i = j + 1 then 12 * y * x ^ i else 0) +
      (if i = j + 2 then -12 * x ^ i else 0) := fun i => by
    unfold opJet; change jEv (jA (jA (jA (jSc (b i) (3, -4, 1))
      (if 1 ≤ i then jSc (b (i - 1)) (16, -8, 0) else jZ))
      (if 2 ≤ i then jSc (b (i - 2)) (16, 0, 0) else jZ))
      (jA (if i = j + 1 then (0, 12, 0) else jZ)
        (if i = j + 2 then (-12, 0, 0) else jZ))) y * x ^ i = _
    simp only [jEA, jES]; by_cases h1i : 1 ≤ i
    · rw [if_pos h1i, if_pos h1i]; by_cases h2i : 2 ≤ i
      · rw [if_pos h2i, if_pos h2i]
        split_ifs <;> simp only [jEv, jSc, jZ] <;> ring
      · rw [if_neg h2i, if_neg h2i]
        split_ifs <;> simp only [jEv, jSc, jZ] <;> ring
    · rw [if_neg h1i, if_neg h1i]
      have h2i : ¬ 2 ≤ i := by omega
      rw [if_neg h2i, if_neg h2i]; split_ifs <;> simp only [jEv, jZ] <;> ring
  simp only [h1, sum_add_distrib, ← mul_sum, hs0, hs1, hs2,
    sum_ite_eq', mem_range, show j + 1 < j + 3 by omega,
    show j + 2 < j + 3 by omega, ↓reduceIte, pow_succ]
  ring
private def bkS (N : ℕ) (D : JPl) : ℕ → JPl × JPl
  | 0 => (D, jpZ)
  | t + 1 =>
    let cur := bkS N D t; let j := N - 2 - t
    let aj := jSc (1 / 4) (cur.1 (j + 2))
    (fun i => jB (cur.1 i) (jM aj (opJet j i)), fun k => if k = j then aj else cur.2 k)
private lemma bkP {p N : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hN : 2 ≤ N)
    {D : JPl} (hD : JSl p D) :
    let res := bkS N D (N - 1)
    JCg p 0 (res.1 0) ∧ JCg p 0 (res.1 1) ∧ (∀ j, JCg p (sl (j + 2)) (res.2 j)) ∧
    ∀ K r (y x : ℚ), K ≤ 3 * r → QCong y 0 p r → PInt p x → QCong (jpE N D y x)
        ((4 * x + 1 - y) * (4 * x + 3 - y) * jpE N res.2 y (x + 1) -
          12 * x * (x - y) * jpE N res.2 y x +
          jEv (res.1 0) y + jEv (res.1 1) y * x) p K := by
  have h2nd : ¬ (p : ℤ) ∣ 2 := ndS (m := 2) (by omega) (by omega)
  have h4i : QCong (1 / 4 : ℚ) 0 p 0 := qcZ.mpr (pDv hp (p1 hp) (ndM hp h2nd h2nd))
  have hAlo : ∀ s ≤ N - 1, ∀ k, k + s + 2 ≤ N → (bkS N D s).2 k = jZ := fun s => by
    induction s with
    | zero => intro _ _ _; rfl
    | succ s ihs =>
      intro hs k hk; simp only [bkS]
      rw [if_neg (by omega : k ≠ N - 2 - s)]; exact ihs (by omega) k (by omega)
  have hinv : ∀ t ≤ N - 1,
      let R := (bkS N D t).1; let A := (bkS N D t).2
      JSl p R ∧ (∀ i, N - t < i → i ≤ N → R i = jZ) ∧
      (∀ j, JCg p (sl (j + 2)) (A j)) ∧
      ∀ K r (y x : ℚ), K ≤ 3 * r → QCong y 0 p r → PInt p x → QCong (jpE N D y x)
          (jpE N R y x + (4 * x + 1 - y) * (4 * x + 3 - y) * jpE N A y (x + 1) -
            12 * x * (x - y) * jpE N A y x) p K := fun t => by
    induction t with
    | zero =>
      intro _; refine ⟨hD, fun _ h1 h2 => by omega, fun _ => jC0 hp _, fun _ _ y x _ _ _ => ?_⟩
      have h0 : ∀ z, jpE N jpZ y z = 0 := fun _ => by simp [jpE, jpZ, jE0]
      simp [bkS, h0, qcR hp]
    | succ t ih =>
      intro ht; rcases ih (by omega) with ⟨hRs, hRz, hAs, hev⟩
      set R := (bkS N D t).1; set A := (bkS N D t).2; set j := N - 2 - t
      set aj := jSc (1 / 4) (R (j + 2)); have haj : JCg p (sl (j + 2)) aj := by
        simpa [aj, one_div] using jCS hp h4i (hRs (j + 2))
      refine ⟨fun i => ?_, fun i h1 h2 => ?_, fun k => ?_, fun K r y x hKr hy hx => ?_⟩
      · change JCg p (sl i) (jB (R i) (jM aj (opJet j i)))
        by_cases hij : j + 2 < i
        · rw [opGt j i hij]; simp [jM, jB, jZ, hRs i]
        · exact jCB hp (hRs i) (jCM hp (by simpa using slM (Nat.le_of_not_lt hij))
            (jCMl hp haj (opJet_pint hp j i)))
      · change jB (R i) (jM aj (opJet j i)) = jZ
        by_cases hi : i = j + 2
        · subst hi; rw [opJet_top j]; unfold aj jSc jM jB jZ
          exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        · rw [hRz i (by omega) h2, opGt j i (by omega)]; simp [jM, jB, jZ]
      · change JCg p (sl (k + 2)) (if k = j then aj else A k)
        split_ifs with h; · subst h; exact haj
        · exact hAs k
      · set R' : JPl := fun i => jB (R i) (jM aj (opJet j i))
        set A' : JPl := fun k => if k = j then aj else A k
        have hA'e : ∀ z, jpE N A' y z = jpE N A y z + jEv aj y * z ^ j := fun z => by
          unfold jpE; have hjr : j ∈ range (N + 1) := mem_range.mpr (by omega)
          rw [← add_sum_erase _ _ hjr, ← add_sum_erase _ (fun i => jEv (A i) y * z ^ i) hjr,
              show A' j = aj from if_pos rfl,
              show A j = jZ from hAlo t (by omega) j (by omega),
              sum_congr rfl (fun i hi => show jEv (A' i) y * z ^ i =
                jEv (A i) y * z ^ i by simp [A', ne_of_mem_erase hi]),
              jE0, zero_mul, zero_add]; ring
        have hR'e : QCong (jpE N R y x) (jpE N R' y x + jEv aj y *
              ((4 * x + 1 - y) * (4 * x + 3 - y) * (x + 1) ^ j - 12 * x * (x - y) * x ^ j))
            p K := by
          rw [show jpE N R y x = jpE N R' y x +
              ∑ i ∈ range (N + 1), jEv (jM aj (opJet j i)) y * x ^ i by
            simp only [jpE, R', jEB, sub_mul, sum_sub_distrib]; ring]
          refine qcA hp (qcR hp _) ?_
          have h2 : QCong (∑ i ∈ range (N + 1), jEv (jM aj (opJet j i)) y * x ^ i)
              (∑ i ∈ range (N + 1), jEv aj y * (jEv (opJet j i) y * x ^ i)) p K :=
            qcSm hp _ _ _ fun i _ => by
              simpa [mul_assoc] using qcRt hp (pPw hp hx i)
                (jEM hp hKr (jCM hp (Nat.zero_le _) haj) (opJet_pint hp j i) hy)
          have hsub : ∑ i ∈ range (N + 1), jEv (opJet j i) y * x ^ i =
              ∑ i ∈ range (j + 3), jEv (opJet j i) y * x ^ i :=
            (sum_subset (range_mono (by omega)) fun i _ hi => by
              simp only [mem_range] at hi; rw [opGt j i (by omega), jE0, zero_mul]).symm
          rwa [← mul_sum, hsub, opEv] at h2
        exact qcT hp (hev K r y x hKr hy hx) (qcT hp (qcB hp (qcA hp hR'e (qcR hp _)) (qcR hp _))
            (qcE hp (by
              change _ = jpE N R' y x + (4 * x + 1 - y) * (4 * x + 3 - y) * jpE N A' y (x + 1) -
                12 * x * (x - y) * jpE N A' y x
              rw [hA'e, hA'e]; ring)))
  rcases hinv (N - 1) le_rfl with ⟨hRs, hRz, hAs, hev⟩
  refine ⟨hRs 0, jCM hp (Nat.zero_le _) (hRs 1), hAs, fun K r y x hKr hy hx => ?_⟩
  have hRe : jpE N (bkS N D (N - 1)).1 y x =
      jEv ((bkS N D (N - 1)).1 0) y + jEv ((bkS N D (N - 1)).1 1) y * x := by
    have hs : jpE N (bkS N D (N - 1)).1 y x =
        ∑ i ∈ range 2, jEv ((bkS N D (N - 1)).1 i) y * x ^ i :=
      (sum_subset (range_mono (by omega)) fun i h1 h2 => by
        simp only [mem_range] at h1 h2; rw [hRz i (by omega) (by omega), jE0, zero_mul]).symm
    rw [hs, sum_range_succ, sum_range_succ, sum_range_zero]; ring
  exact qcT hp (hev K r y x hKr hy hx) (qcE hp (by rw [hRe]; ring))
private lemma op_telescope (y : ℚ) (g : ℚ → ℚ) (L : ℕ) (hy : ∀ k < L, 1 - y + (k : ℚ) ≠ 0) :
    ∑ k ∈ range L, uTm y k * ((4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * g ((k : ℚ) + 1) -
          12 * (k : ℚ) * ((k : ℚ) - y) * g (k : ℚ)) =
      12 * (L : ℚ) * ((L : ℚ) - y) * uTm y L * g (L : ℚ) := by
  set F : ℕ → ℚ := fun k => 12 * (k : ℚ) * ((k : ℚ) - y) * uTm y k * g (k : ℚ)
  rw [sum_congr rfl (fun k hk => show _ = F (k + 1) - F k by
        have hr := uRc (hy k (mem_range.mp hk))
        dsimp only [F]; push_cast; linear_combination g ((k : ℚ) + 1) * hr.symm),
      sum_range_sub F L]
  simp [F]
private lemma flB {p : ℕ} (hp : p.Prime) (m : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range m, ∑ s ∈ range p, f (p * k + s) = ∑ i ∈ range (p * m), f i := by
  rw [sum_sigma']; refine sum_bij (fun a _ => p * a.1 + a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha; simp only [mem_sigma, mem_range] at ha ⊢
    have := Nat.mul_le_mul_left p (show a.1 + 1 ≤ m by omega)
    rw [mul_add, mul_one] at this; omega
  · intro a ha b hb h; simp only [mem_sigma, mem_range] at ha hb
    have h1 : a.2 = b.2 := by
      have := congr_arg (· % p) h
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha.2, Nat.mod_eq_of_lt hb.2] at this
    have h0 : a.1 = b.1 := Nat.eq_of_mul_eq_mul_left hp.pos (by omega)
    cases a; cases b; dsimp only at h0 h1; subst h0 h1; rfl
  · intro i hi; rw [mem_range] at hi
    exact ⟨⟨i / p, i % p⟩, mem_sigma.mpr
      ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)),
       mem_range.mpr (Nat.mod_lt i hp.pos)⟩, Nat.div_add_mod i p⟩
private lemma h01V {p N E : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hN : 2 ≤ N)
    (hEN : 6 * E + 9 ≤ sl (N + 1)) :
    let res := bkS N (jpD p N) (N - 1)
    QCong (res.1 0).1 0 p E ∧ QCong (res.1 1).1 0 p E := by
  rcases jpDP (p := p) (N := N) hp hp3 (by omega) with ⟨hDs, hDev⟩
  rcases bkP hp hp3 hN hDs with ⟨hh0, hh1, _, hBev⟩; set h0 := (bkS N (jpD p N) (N - 1)).1 0
  set h1 := (bkS N (jpD p N) (N - 1)).1 1; set A := (bkS N (jpD p N) (N - 1)).2
  refine sumUW_vanish hp hp3 (qcZ.mp hh0.1) (qcZ.mp hh0.2.1) (qcZ.mp hh1.1) (qcZ.mp hh1.2.1) ?_
  intro c r M hc hr hre hM y; have hy_eq : 2 * (M : ℚ) + 1 = y := by dsimp [y]; exact_mod_cast hM
  have hy_c : QCong y 0 p r := qcP.mpr ⟨c, pN hp c, by dsimp [y]; push_cast; ring⟩
  set Mp : ℕ := (p * (2 * M + 1) - 1) / 2; have hMp : 2 * Mp + 1 = p * (2 * M + 1) := by
    rcases (hp.odd_of_ne_two (by omega)).mul (⟨M, rfl⟩ : Odd (2 * M + 1)) with ⟨t, ht⟩; omega
  have hpy_eq : (p : ℚ) * y = 2 * (Mp : ℚ) + 1 := by rw [← hy_eq]; exact_mod_cast hMp.symm
  have hlhs : sumF Mp - fcV p (N + 1) y * sumF M = ∑ k ∈ range (M / 2 + 1),
        ((∑ s ∈ range p, fTm ((p : ℚ) * y) (p * k + s)) - fcV p (N + 1) y * fTm y k) := by
    rw [sum_sub_distrib, ← mul_sum, flB hp, hpy_eq]; congr 1
    · unfold sumF
      have hle : Mp / 2 + 1 ≤ p * (M / 2 + 1) := by
        have h1 := Nat.mul_le_mul_left p (show 2 * M + 1 ≤ 4 * (M / 2) + 3 by omega)
        have h2 : p * (4 * (M / 2) + 3) + p = 4 * (p * (M / 2 + 1)) := by ring
        have := hp.pos; omega
      exact sum_subset (range_mono hle) fun m _ hm => by
        simp [fTm, uOV Mp m (by simp only [mem_range] at hm; omega)]
    · simp [sumF, hy_eq]
  have htel : ∑ k ∈ range (M / 2 + 1), uTm y k *
      ((4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * jpE N A y ((k : ℚ) + 1) -
        12 * (k : ℚ) * ((k : ℚ) - y) * jpE N A y (k : ℚ)) = 0 := by
    rw [op_telescope y (jpE N A y) (M / 2 + 1) fun k hk => by
      have hc1 : 1 ≤ c := by rcases hc with rfl | ⟨rfl, _⟩ <;> omega
      have hp5' : 5 ≤ p := by rcases hp.odd_of_ne_two (by omega) with ⟨_, _⟩; omega
      have h5 : 5 ≤ c * p ^ r := le_trans (le_trans hp5'
        (Nat.le_self_pow (show r ≠ 0 by omega) p)) (Nat.le_mul_of_pos_left _ hc1)
      have hkM : k ≤ M / 2 := mem_range_succ_iff.mp (mem_range.mpr hk)
      have : (k : ℚ) + 1 < y := by
        rw [← hy_eq]; exact_mod_cast (show k + 1 < 2 * M + 1 by omega)
      linarith]
    rw [← hy_eq, uOV M (M / 2 + 1) (by omega)]; ring
  have hblk : QCong (sumF Mp - fcV p (N + 1) y * sumF M)
      ((jEv h0 y - ((M : ℚ) + 1) * jEv h1 y) * sumU M + jEv h1 y * sumW M) p (2 * r) := by
    have ht : QCong (sumF Mp - fcV p (N + 1) y * sumF M) (∑ k ∈ range (M / 2 + 1), uTm y k *
          ((4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * jpE N A y ((k : ℚ) + 1) -
            12 * (k : ℚ) * ((k : ℚ) - y) * jpE N A y (k : ℚ) +
            jEv h0 y + jEv h1 y * (k : ℚ))) p (2 * r) := by
      rw [hlhs]; refine qcSm hp _ _ _ fun k hk => ?_
      rw [mem_range_succ_iff] at hk
      have hup : PInt p (uTm y k) := hy_eq ▸ uTerm_odd_pint hp hp3 hc hr hM hk
      have hden : ∃ e ≤ r, ∃ u : ℚ, PUn p u ∧ y + 2 * (k : ℚ) + 1 = (p : ℚ) ^ e * u := by
        set D := c * p ^ r + 2 * k + 1; have hDlt : D < p ^ (r + 1) := by
          have hpr1 : 0 < p ^ r := Nat.pow_pos (n := r) hp.pos
          have hpo := hp.odd_of_ne_two (by omega)
          rw [pow_succ']; rcases hc with rfl | ⟨rfl, hp1⟩
          · have h5 : 5 * p ^ r ≤ p * p ^ r :=
              Nat.mul_le_mul_right _ (by rcases hpo with ⟨_, _⟩; omega)
            omega
          · have h7 : 7 * p ^ r ≤ p * p ^ r :=
              Nat.mul_le_mul_right _ (by rcases hpo with ⟨_, _⟩; omega)
            omega
        rcases nfP hp D (by omega) with ⟨e, md, hmd, hDeq⟩
        have hmd0 : 0 < md := Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hDeq; omega
        have her : e ≤ r := by
          by_contra hgt; have h1 := Nat.pow_le_pow_right hp.pos (show r + 1 ≤ e by omega)
          have h2 : p ^ e ≤ D := hDeq ▸ Nat.le_mul_of_pos_right _ hmd0; omega
        exact ⟨e, her, md, puN hp hmd, by
          rw [show y + 2 * (k : ℚ) + 1 = (D : ℚ) by dsimp [y, D]; push_cast; ring, hDeq]
          push_cast; rfl⟩
      have hnz : ∀ j < k, (1 - y) / 4 + (j : ℚ) ≠ 0 ∧ (3 - y) / 4 + (j : ℚ) ≠ 0 ∧
          1 - y + (j : ℚ) ≠ 0 := fun j hj => by
        have : 4 * (j : ℚ) + 3 < y := by
          rw [← hy_eq]; exact_mod_cast (show 4 * j + 3 < 2 * M + 1 by omega)
        have : (0 : ℚ) ≤ j := Nat.cast_nonneg j; exact ⟨by linarith, by linarith, by linarith⟩
      exact qcT hp (hDev (2 * r) r r y k hr (by omega) (le_trans (by omega) hEN) hy_c hup hden hnz)
        (qcL hp hup (hBev (2 * r) r y (k : ℚ) (by omega) hy_c (pN hp k)))
    refine qcT hp ht (qcE hp ?_)
    have hsp : ∀ k : ℕ, uTm y k *
        ((4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * jpE N A y ((k : ℚ) + 1) -
          12 * (k : ℚ) * ((k : ℚ) - y) * jpE N A y (k : ℚ) +
          jEv h0 y + jEv h1 y * (k : ℚ)) =
        uTm y k * ((4 * (k : ℚ) + 1 - y) * (4 * (k : ℚ) + 3 - y) * jpE N A y ((k : ℚ) + 1) -
            12 * (k : ℚ) * ((k : ℚ) - y) * jpE N A y (k : ℚ)) +
        uTm y k * (jEv h0 y + jEv h1 y * (k : ℚ)) := fun _ => by ring
    simp only [hsp]; rw [sum_add_distrib, htel, zero_add]
    simp only [sumU, sumW, hy_eq, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hc' : c = 1 ∨ c = 3 := by rcases hc with rfl | ⟨rfl, _⟩; · exact Or.inl rfl
                                 · exact Or.inr rfl
  have hlhs0 : QCong (sumF Mp - fcV p (N + 1) y * sumF M) 0 p (2 * r) := by
    have hsf := sumF_cpr_mod (N := N + 1) (K := 2 * r) hp hp3
      (le_trans (by omega : 2 * r ≤ 6 * E + 9)
        (le_trans hEN (le_trans (slG (N + 1)) (gmM (Nat.le_succ _))))) hc' hM hMp
    rw [← hy_eq]; simpa using qcB hp hsf (qcR hp (fcV p (N + 1) (2 * (M : ℚ) + 1) * sumF M))
  have hsUp : PInt p (sumU M) := pSm hp _ _ fun k hk =>
    uTerm_odd_pint hp hp3 hc hr hM (mem_range_succ_iff.mp hk)
  have hsWp : PInt p (sumW M) := pSm hp _ _ fun k hk =>
    pMl hp (pAd hp (pAd hp (pN hp M) (p1 hp)) (pN hp k))
      (uTerm_odd_pint hp hp3 hc hr hM (mem_range_succ_iff.mp hk))
  have hy2 : QCong (y ^ 2) 0 p (2 * r) := qcP.mpr
    ⟨(c : ℚ) ^ 2, pPw hp (pN hp c) 2, by dsimp [y]; push_cast; rw [pow_mul']; ring⟩
  have hdrop : QCong (((h0.2.2 - ((M : ℚ) + 1) * h1.2.2) * sumU M + h1.2.2 * sumW M) * y ^ 2)
      0 p (2 * r) := by
    simpa using qcL hp (pAd hp (pMl hp (pSb hp (qcZ.mp hh0.2.2) (pMl hp (pAd hp (pN hp M) (p1 hp))
        (qcZ.mp hh1.2.2))) hsUp) (pMl hp (qcZ.mp hh1.2.2) hsWp)) hy2
  have hfin0 : QCong (((jEv h0 y - ((M : ℚ) + 1) * jEv h1 y) * sumU M + jEv h1 y * sumW M) -
        (((h0.2.2 - ((M : ℚ) + 1) * h1.2.2) * sumU M + h1.2.2 * sumW M) * y ^ 2))
      0 p (2 * r) := by
    simpa using qcB hp (qcT hp (qcS hblk) hlhs0) hdrop
  refine qcT hp (qcE hp ?_) hfin0
  change ((h0.1 + h0.2.1 * y - ((M : ℚ) + 1) * (h1.1 + h1.2.1 * y)) * sumU M +
      (h1.1 + h1.2.1 * y) * sumW M) = _
  simp only [jEv]; ring

/-! ### Section 7: Proof of Zhi-Wei Sun's full supercongruence conjecture (OEIS A277860) -/

/-- First conjunct of Sun's conjecture: for every prime `p > 3` and positive integer `n`,
`(S(pn) - (p/3) S(n)) * 48^n / ((pn)^2 C(4n, 2n) C(2n, n)) == (5/3) B_{p-2}(1/3) (mod p)`. -/
theorem oeis_a277860_series (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) (hn : 0 < n) :
    QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n /
        (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ)))
      (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1 := by
  set chi : ℚ := (legendreSym 3 (p : ℤ) : ℚ)
  set B : ℚ := (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ); have hun_nz : uTm 0 n ≠ 0 := by
    rw [uTerm_zero_val]
    exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')) (by positivity)
  rcases pfU hp (pN hp n) (Nat.cast_ne_zero.mpr hn.ne') with ⟨en, vn, hvn, hneq⟩
  rcases pfU hp (uZ0 hp hp3 n) hun_nz with ⟨eu, vu, hvu, hueq⟩; set E : ℕ := 3 + 2 * en + eu
  set K : ℕ := max (6 * E + 9) (E + 2 * n); set N : ℕ := 2 * K; have hKN : K ≤ sl (N + 1) := sl2M K
  rcases jpDP (p := p) (N := N) hp hp3 (by omega) with ⟨hDs, hDev⟩
  rcases bkP hp hp3 (show 2 ≤ N by omega) hDs with ⟨_, _, hAs, hBev⟩
  rcases h01V (p := p) (N := N) (E := E) hp hp3 (by omega)
    (le_trans (le_max_left _ _) hKN) with ⟨hh0_E, hh1_E⟩
  set A := (bkS N (jpD p N) (N - 1)).2; have htel0 : ∀ m ≤ n, QCong (S (p * m) - chi * S m)
      ((m : ℚ) ^ 2 * uTm 0 m * (-12 * jpE N A 0 (m : ℚ))) p E := fun m hmn => by
    set h0 := (bkS N (jpD p N) (N - 1)).1 0; set h1 := (bkS N (jpD p N) (N - 1)).1 1
    have hflat : -(S (p * m) - fcV p (N + 1) 0 * S m) = ∑ k ∈ range m,
        ((∑ s ∈ range p, fTm ((p : ℚ) * 0) (p * k + s)) - fcV p (N + 1) 0 * fTm 0 k) := by
      simp only [mul_zero, sum_sub_distrib, ← mul_sum, flB hp, sfZ]; ring
    have h1' : QCong (-(S (p * m) - fcV p (N + 1) 0 * S m)) (∑ k ∈ range m, uTm 0 k *
          ((4 * (k : ℚ) + 1 - 0) * (4 * (k : ℚ) + 3 - 0) * jpE N A 0 ((k : ℚ) + 1) -
            12 * (k : ℚ) * ((k : ℚ) - 0) * jpE N A 0 (k : ℚ) +
            jEv h0 0 + jEv h1 0 * (k : ℚ))) p E := by
      rw [hflat]; refine qcSm hp _ _ _ fun k hk => ?_
      rw [mem_range] at hk; have hup := uZ0 hp hp3 k; have hden : ∃ e ≤ 2 * n, ∃ u : ℚ, PUn p u ∧
          (0 : ℚ) + 2 * (k : ℚ) + 1 = (p : ℚ) ^ e * u := by
        rcases nfP hp (2 * k + 1) (by omega) with ⟨e, md, hmd, hde⟩
        have hmd0 : 0 < md := Nat.pos_of_ne_zero fun h => by simp [h] at hde
        have he : e ≤ 2 * n := by
          have := Nat.lt_pow_self (n := e) hp.one_lt
          have : p ^ e ≤ 2 * k + 1 := hde ▸ Nat.le_mul_of_pos_right _ hmd0; omega
        exact ⟨e, he, md, puN hp hmd, by
          rw [zero_add, show 2 * (k : ℚ) + 1 = ((2 * k + 1 : ℕ) : ℚ) by push_cast; ring, hde]
          push_cast; rfl⟩
      exact qcT hp (hDev E (2 * n) K 0 k (by omega) (by omega)
        (le_trans (le_max_right _ _) hKN) (qcR hp 0) hup hden
        (fun _ _ => ⟨by positivity, by positivity, by positivity⟩))
        (qcL hp hup (hBev E K 0 (k : ℚ) (by omega) (qcR hp 0) (pN hp k)))
    have hsum : QCong (-(S (p * m) - fcV p (N + 1) 0 * S m))
        (12 * (m : ℚ) ^ 2 * uTm 0 m * jpE N A 0 (m : ℚ) +
          ∑ k ∈ range m, uTm 0 k * (h0.1 + h1.1 * (k : ℚ))) p E := by
      have ht := op_telescope 0 (jpE N A 0) m (fun _ _ => by positivity)
      refine qcT hp h1' (qcE hp ?_)
      have hsp : ∀ k : ℕ, uTm 0 k *
          ((4 * (k : ℚ) + 1 - 0) * (4 * (k : ℚ) + 3 - 0) * jpE N A 0 ((k : ℚ) + 1) -
            12 * (k : ℚ) * ((k : ℚ) - 0) * jpE N A 0 (k : ℚ) +
            jEv h0 0 + jEv h1 0 * (k : ℚ)) =
          uTm 0 k * ((4 * (k : ℚ) + 1 - 0) * (4 * (k : ℚ) + 3 - 0) * jpE N A 0 ((k : ℚ) + 1) -
              12 * (k : ℚ) * ((k : ℚ) - 0) * jpE N A 0 (k : ℚ)) +
          uTm 0 k * (h0.1 + h1.1 * (k : ℚ)) := fun _ => by simp only [jEv]; ring
      simp only [hsp, sum_add_distrib, ht]; ring
    have hrem : QCong (∑ k ∈ range m, uTm 0 k * (h0.1 + h1.1 * (k : ℚ))) 0 p E := by
      simpa using qcSm hp _ _ (fun _ => 0) fun k _ => by
        have hk1 : QCong (h0.1 + h1.1 * (k : ℚ)) 0 p E := by
          simpa using qcA hp hh0_E (by simpa using qcRt hp (pN hp k) hh1_E)
        simpa using qcL hp (uZ0 hp hp3 k) hk1
    have hSmp : PInt p (S m) := pSm hp _ _ fun k _ => by
      rw [div_eq_mul_inv, ← inv_pow]; exact pMl hp (pN hp _) (pPw hp (pIv (nd48 hp hp3)) k)
    have hfac0 := qcRt hp hSmp (fvZ (N := N + 1) (K := E) hp hp3 (le_trans (by omega : E ≤ K)
        (le_trans hKN (le_trans (slG _) (gmM (by omega))))))
    have hsr : QCong (-(S (p * m) - fcV p (N + 1) 0 * S m))
        ((m : ℚ) ^ 2 * uTm 0 m * (12 * jpE N A 0 (m : ℚ))) p E :=
      qcT hp hsum (qcT hp (qcA hp (qcR hp (12 * (m : ℚ) ^ 2 * uTm 0 m * jpE N A 0 (m : ℚ))) hrem)
        (qcE hp (by ring)))
    exact qcT hp (qcB hp (qcR hp _) (qcS hfac0)) (qcT hp (qcE hp (by ring))
        (qcT hp (qcNg hsr) (qcE hp (by ring))))
  have hA3 : ∀ m : ℕ, QCong (jpE N A 0 (m : ℚ)) (A 0).1 p 3 := fun m => by
    unfold jpE; rw [sum_range_succ', pow_zero, mul_one,
      show jEv (A 0) 0 = (A 0).1 by simp [jEv], add_comm]
    simpa using qcA hp (qcR hp _) (qcSm hp _ _ (fun _ => 0) fun j _ => by
      simpa [jEv] using qcRt hp (pPw hp (pN hp m) (j + 1))
        (qcM hp (sl3 (by omega)) (hAs (j + 1)).1))
  have hm1 := qcM hp (show 3 ≤ E by omega) (htel0 1 hn)
  rw [mul_one, show S 1 = 0 by simp [S, t], mul_zero, sub_zero, Nat.cast_one, one_pow, one_mul,
      show uTm 0 1 = 1 / 4 by
        rw [uTerm_zero_val, show Nat.choose 4 2 = 6 from rfl, show Nat.choose 2 1 = 2 from rfl]
        norm_num] at hm1
  have hA0 : QCong (-12 * (A 0).1) ((5 / 3 : ℚ) * (p : ℚ) ^ 2 * B) p 3 := by
    have h1 := qcL hp (pZ hp 4) (qcT hp (qcS hm1) (sumS_prime_mod_p3 hp hp3))
    have h2 : QCong (-12 * jpE N A 0 (1 : ℚ)) ((5 / 3 : ℚ) * (p : ℚ) ^ 2 * B) p 3 :=
      qcT hp (qcE hp (by ring)) (qcT hp h1 (qcE hp (by ring)))
    exact qcT hp (qcS (qcL hp (pZ hp (-12)) (hA3 1))) h2
  have hAn : QCong (-12 * jpE N A 0 (n : ℚ)) ((5 / 3 : ℚ) * (p : ℚ) ^ 2 * B) p 3 :=
    qcT hp (qcL hp (pZ hp (-12)) (hA3 n)) hA0
  have hscale : (n : ℚ) ^ 2 * uTm 0 n = (p : ℚ) ^ (2 * en + eu) * (vn ^ 2 * vu) := by
    rw [hneq, hueq, mul_pow, ← pow_mul, mul_comm en 2, pow_add]; ring
  have hvu_all : PUn p (vn ^ 2 * vu) := puM hp (puP hp hvn 2) hvu
  have hscaled : QCong ((n : ℚ) ^ 2 * uTm 0 n * (-12 * jpE N A 0 (n : ℚ)))
      ((p : ℚ) ^ (2 + 2 * en + eu) * ((vn ^ 2 * vu) * (5 / 3 * B))) p (1 + (2 + 2 * en + eu)) := by
    have hs1 : QCong ((n : ℚ) ^ 2 * uTm 0 n * (-12 * jpE N A 0 (n : ℚ)))
        ((p : ℚ) ^ (2 * en + eu) * ((vn ^ 2 * vu) * ((5 / 3 : ℚ) * (p : ℚ) ^ 2 * B)))
        p ((2 * en + eu) + 3) := by
      rw [hscale, mul_assoc]; exact qcPp (d := 2 * en + eu) (qcL hp hvu_all.2.1 hAn)
    rw [show (2 * en + eu) + 3 = 1 + (2 + 2 * en + eu) by omega] at hs1
    refine qcT hp hs1 (qcE hp ?_)
    rw [show 2 + 2 * en + eu = 2 + (2 * en + eu) by omega, pow_add]; ring
  have hfin := qcT hp (show QCong _ _ p (1 + (2 + 2 * en + eu)) by
    simpa [show 1 + (2 + 2 * en + eu) = E by dsimp [E]; omega] using htel0 n le_rfl) hscaled
  have hrat : (S (p * n) - chi * S n) * (48 : ℚ) ^ n /
      (((p * n : ℕ) : ℚ) ^ 2 * ((4 * n).choose (2 * n) : ℚ) * ((2 * n).choose n : ℚ)) =
      (S (p * n) - chi * S n) / ((p : ℚ) ^ (2 + 2 * en + eu) * (vn ^ 2 * vu)) := by
    rw [show (p : ℚ) ^ (2 + 2 * en + eu) * (vn ^ 2 * vu) =
          (p : ℚ) ^ 2 * ((n : ℚ) ^ 2 * uTm 0 n) by rw [hscale, pow_add]; ring, uTerm_zero_val]
    have : (48 : ℚ) ^ n ≠ 0 := by positivity
    push_cast; field_simp
  rw [hrat]; refine qcCu hp hvu_all (qcCp (d := 2 + 2 * en + eu) hp ?_)
  have : (p : ℚ) ^ (2 + 2 * en + eu) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have : vn ≠ 0 := hvn.1; have : vu ≠ 0 := hvu.1
  rw [show (p : ℚ) ^ (2 + 2 * en + eu) * (vn ^ 2 * vu *
        ((S (p * n) - chi * S n) / ((p : ℚ) ^ (2 + 2 * en + eu) * (vn ^ 2 * vu)))) =
        S (p * n) - chi * S n by field_simp,
      show 2 + 2 * en + eu + 1 = 1 + (2 + 2 * en + eu) by omega]
  exact hfin

/-- Second conjunct of Sun's conjecture: for every prime `p > 3`,
`a(p) == (5/12) p^2 B_{p-2}(1/3) (mod p^3)`. -/
theorem oeis_a277860_prime (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : QCong (a p : ℚ)
      (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3 :=
  termA_prime_mod_p3 hp hp3

/-- Zhi-Wei Sun's full supercongruence conjecture for OEIS A277860. -/
theorem oeis_a277860 : (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 0 < n →
      QCong ((S (p * n) - (legendreSym 3 (p : ℤ) : ℚ) * S n) * 48 ^ n /
          (((p * n : ℕ) : ℚ) ^ 2 * (Nat.choose (4 * n) (2 * n) : ℚ) * (Nat.choose (2 * n) n : ℚ)))
        (5 / 3 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → QCong (a p : ℚ)
        (5 / 12 * (p : ℚ) ^ 2 * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)) p 3) :=
  ⟨oeis_a277860_series, oeis_a277860_prime⟩

end OeisA277860

end
