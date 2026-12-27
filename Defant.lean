/-
Elementary record comparisons for Schemmel's totients.
The declarations are independent of the prime interval proof in DefantPrime.lean.
-/
module
public import Mathlib

@[expose] public section
open Finset

namespace Defant

/-- The positive integers with no prime divisor at most r, including 1. -/
def B (r n : ℕ) : Prop :=
  0 < n ∧ ∀ q : ℕ, q.Prime → q ∣ n → r < q

/-- Schemmel's totient, viewed in the rationals. Natural subtraction ensures
zero on prime powers whose base is at most r. -/
def S (r n : ℕ) : ℚ :=
  n * ∏ p ∈ n.primeFactors, ((p - r : ℕ) : ℚ) / p

/-- The strict upper records of the inverse problem, in Defant's notation. -/
def F (r n : ℕ) : Prop :=
  B r n ∧ ∀ m : ℕ, n < m → B r m → S r n < S r m

/-- The prime interval input to the comparison theorem. -/
def ShortPrime : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ t : ℕ, t.Prime ∧ a < t ∧ 5*t ≤ 8*a

variable {r p n q t : ℕ}

theorem B.mul {m : ℕ} (hn : B r n) (hm : B r m) : B r (n*m) := by
  refine ⟨Nat.mul_pos hn.1 hm.1, fun d hd hdvd => ?_⟩
  exact (hd.dvd_mul.mp hdvd).elim (hn.2 d hd) (hm.2 d hd)

theorem B.prime (hp : p.Prime) (hrp : r < p) : B r p := by
  refine ⟨hp.pos, fun d hd hdvd => ?_⟩
  rwa [(Nat.prime_dvd_prime_iff_eq hd hp).mp hdvd]

theorem S_prime_pow (r : ℕ) (hp : p.Prime) (a : ℕ) :
    S r (p^(a+1)) = (p : ℚ)^a * (p - r : ℕ) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [S, Nat.primeFactors_prime_pow (by omega) hp, prod_singleton, Nat.cast_pow, pow_succ]
  field_simp

theorem S_prime_mul (r : ℕ) (hq : q.Prime) (ht : t.Prime) (hne : q ≠ t) :
    S r (q*t) = ((q-r : ℕ) : ℚ) * (t-r : ℕ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne_zero
  rw [S, Nat.primeFactors_mul hq.ne_zero ht.ne_zero, hq.primeFactors,
    ht.primeFactors, singleton_union, prod_insert (by simpa), prod_singleton, Nat.cast_mul]
  field_simp

/-- A sufficient comparison between a square and a semiprime. -/
theorem pair_excludes_square (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hrq : r < q) (hqt : q < t) (h1 : p^2 < q*t)
    (h2 : (q-r)*(t-r) ≤ p*(p-r)) : ¬ F r (p^2) := by
  intro hf
  have h := hf.2 (q*t) h1 ((B.prime hq hrq).mul (B.prime ht (hrq.trans hqt)))
  rw [S_prime_pow r hp 1, pow_one, S_prime_mul r hq ht hqt.ne] at h
  exact (not_lt_of_ge (by exact_mod_cast h2 : ((q-r : ℕ) : ℚ) * (t-r : ℕ) ≤
    (p : ℚ) * (p-r : ℕ))) h

theorem pair_cost (hp : 5 ≤ p) (hrq : r < q) (hqp : q < p) (hpt : p < t)
    (hr : 5*r < 3*p) (hqt : 5*q*t ≤ 8*p^2)
    (hq : 5*q ≤ 8*r ∨ (r = 1 ∧ q = 2) ∨ (r = 3 ∧ q = 5)) :
    (q-r)*(t-r) ≤ p*(p-r) := by
  have hrp := hrq.trans hqp
  have hrt := hrp.trans hpt
  rcases hq with hq | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : q*r ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul hqp.le hrp.le
    have h2 : 3*r ≤ 2*p := by omega
    have h3 : 0 < q := by omega
    zify [hrq.le, hrp.le, hrt.le] at *
    apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 5*q by omega)
    linarith only [mul_nonneg (sub_nonneg.mpr hrq.le) (sub_nonneg.mpr hqt),
      mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h1),
      mul_nonneg h3.le (mul_nonneg (sub_nonneg.mpr hrp.le) (sub_nonneg.mpr h2))]
  · zify [hrt.le, hrp.le] at *
    nlinarith
  · zify [hrt.le, hrp.le] at *
    nlinarith

/-- The comparison conditional solely on the elementary prime interval lemma. -/
theorem square_of_shortPrime (hs : ShortPrime) (hr : 0 < r) (hp : p.Prime) :
    ¬ F r (p^2) := by
  intro hf
  have hrp := hf.1.2 p hp (dvd_pow_self p (by decide : 2 ≠ 0))
  by_cases h5 : 5 ≤ p
  · by_cases hbig : 3*p ≤ 5*r
    · obtain ⟨t, ht, hpt, hu⟩ := hs p (by omega)
      refine pair_excludes_square hp hp ht hrp hpt ?_ ?_ hf
      · rw [sq]
        exact Nat.mul_lt_mul_of_pos_left hpt hp.pos
      · rw [Nat.mul_comm p]
        exact Nat.mul_le_mul_left _ (by omega)
    have hq : ∃ q : ℕ, q.Prime ∧ r < q ∧ q < p ∧
        (5*q ≤ 8*r ∨ (r = 1 ∧ q = 2) ∨ (r = 3 ∧ q = 5)) := by
      by_cases h4 : 4 ≤ r
      · obtain ⟨q,hq,hrq,hu⟩ := hs r h4
        exact ⟨q,hq,hrq,by omega,Or.inl hu⟩
      interval_cases r
      · exact ⟨2, by decide, by omega, by omega, by omega⟩
      · exact ⟨3, by decide, by omega, by omega, by omega⟩
      · exact ⟨5, by decide, by omega, by omega, by omega⟩
    obtain ⟨q, hq, hrq, hqp, hu⟩ := hq
    have hd : p ≤ p^2/q := by
      rw [Nat.le_div_iff_mul_le hq.pos, sq]
      exact Nat.mul_le_mul_left _ hqp.le
    obtain ⟨t, ht, ht1, ht2⟩ := hs (p^2/q) (by omega)
    have hpt := hd.trans_lt ht1
    have h1 : p^2 < q*t := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul hq.pos).mp ht1
    have h2 : 5*q*t ≤ 8*p^2 := by
      nlinarith [Nat.mul_div_le (p^2) q, Nat.mul_le_mul_left q ht2]
    exact pair_excludes_square hp hq ht hrq (hqp.trans hpt) h1
      (pair_cost h5 hrq hqp hpt (by omega) h2 hu) hf
  have hp2 := hp.two_le
  interval_cases p
  · have : r = 1 := by omega
    subst r
    exact pair_excludes_square hp (q := 2) (t := 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hf
  · interval_cases r
    · exact pair_excludes_square hp (q := 2) (t := 5) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hf
    · exact pair_excludes_square hp (q := 3) (t := 5) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hf
  · exact (by decide : ¬ Nat.Prime 4) hp

end Defant
