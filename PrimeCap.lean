module

public import SparseTotient
public import RecordCost

/-! # From two nearby totient comparisons to a cap on every prime factor

The construction of the competitors is in PrimeCap.md.  The finite theorem takes
only their (strict) size and (weak) totient inequalities as input.
-/

@[expose] public section
noncomputable section
open Nat Finset SparseTotient SmoothModulus
open scoped Classical

namespace PrimeCap

variable {y n p : ℕ}

lemma erase_bound (hp : p ∈ extra n y)
    (hc : n.primeFactors.card = y.primesLE.card + 1) (hn : 0 < n) :
    p * primorial y ≤ n := by
  have hmem := (mem_sdiff.mp hp).1
  have hr := compare_products y.primesLE (n.primeFactors.erase p) (fun q => (q : ℚ))
    ((y:ℚ)+1) (by positivity) (by intros; positivity)
    (fun q h => by exact_mod_cast (Nat.mem_primesLE.mp h).1.trans (Nat.le_succ y)) (by
      intro q h hq
      have hpr := Nat.prime_of_mem_primeFactors (mem_erase.mp h).2
      exact_mod_cast Nat.lt_of_not_ge (fun hx => hq (Nat.mem_primesLE.mpr ⟨hx,hpr⟩)))
  rw [card_erase_of_mem hmem, hc, Nat.add_sub_cancel] at hr
  have hle := (mul_le_mul_iff_left₀ (by positivity : (0:ℚ) < ((y:ℚ)+1)^y.primesLE.card)).mp hr
  have hP : primorial y ≤ ∏ q ∈ n.primeFactors.erase p, q := by
    rw [primorial_eq_prod_primesLE]
    rw [← Nat.cast_prod, ← Nat.cast_prod] at hle
    exact_mod_cast hle
  have hrad := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  rw [← mul_prod_erase _ _ hmem] at hrad
  exact (Nat.mul_le_mul_left p hP).trans hrad

lemma penalty_lower (hp : p ∈ extra n y) (hy : 1 ≤ y) : gain y p ≤ penalty n y := by
  have hm : 1 ≤ ∏ q ∈ missed n y, loss y q := one_le_prod₀ fun _ h => loss_one h
  have he : 1 ≤ ∏ q ∈ (extra n y).erase p, gain y q :=
    one_le_prod₀ fun _ h => gain_one hy (mem_erase.mp h).2
  unfold penalty
  rw [← mul_prod_erase _ _ hp]
  have h := one_le_mul_of_one_le_of_one_le hm he
  have hpos := gain_one hy hp
  nlinarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hpos)]

lemma price (hp : p ∈ extra n y) (hn : Local n) (hy : y = threshold n) :
    (n.primeFactors.card = y.primesLE.card →
       gain y p * ratio (primorial y) ≤ ratio n) ∧
    (n.primeFactors.card = y.primesLE.card + 1 →
       density p * ratio (primorial y) ≤ ratio n) := by
  have h1 : 1 ≤ y := by rw [hy]; exact (cutoff n hn.1).1
  have h := mul_le_mul_of_nonneg_right (penalty_lower hp h1) (ratio_nonneg (primorial y))
  have he := penalty_eq hn hy
  have ht : 0 < r y ^ y.primesLE.card := pow_pos (rpos h1) _
  constructor
  · intro hc
    rw [hc] at he
    exact h.trans ((mul_right_cancel₀ ht.ne' he).le)
  · intro hc
    rw [hc, pow_succ, ← mul_assoc, mul_right_comm (penalty n y * ratio (primorial y))] at he
    have hl := mul_le_mul_of_nonneg_right h (rpos h1).le
    have he' : gain y p * ratio (primorial y) * r y = density p * ratio (primorial y) := by
      unfold gain
      have := rpos h1
      field_simp
    rw [he'] at hl
    exact hl.trans ((mul_right_cancel₀ ht.ne' he).le)

lemma cost (hn : Record n) {c : ℚ}
    (h : ∃ m : ℕ, n < m ∧ (m.totient : ℚ) ≤ (n:ℚ)*ratio (primorial y)*c) :
    ratio n < c * ratio (primorial y) := by
  obtain ⟨m,hm,hc⟩ := h
  have hphi : (n.totient:ℚ) < m.totient := by exact_mod_cast hn.2 m hm
  have hlt := hphi.trans_le hc
  rw [ratio_mul, mul_assoc, mul_comm (ratio _ : ℚ) c] at hlt
  exact (mul_lt_mul_iff_right₀ (show (0:ℚ)<n by exact_mod_cast hn.1)).mp hlt

/-- A comparison with no extra prime and one with a well-placed extra prime.
The latter need only be supplied if the size test holds. -/
def Tests (n y : ℕ) (B : ℚ) : Prop :=
  (∃ m : ℕ, n < m ∧ (m.totient : ℚ) ≤ (n:ℚ)*ratio (primorial y)*(1+1/(3*(y+1:ℚ)))) ∧
  (2*B*primorial y ≤ (n:ℚ) →
   ∃ m : ℕ, n < m ∧ (m.totient : ℚ) ≤ (n:ℚ)*ratio (primorial y)*(1-1/(2*(y+1:ℚ))))

theorem all_primes (hn : Record n) (hy : y = threshold n) {B : ℚ}
    (hB : (y:ℚ)+1 ≤ B) (ht : Tests n y B) (hp : p ∈ n.primeFactors) :
    (p:ℚ) < 2*B := by
  by_contra! hf
  have hY : 2*((y:ℚ)+1) ≤ p := by linarith
  have hpy : y < p := by exact_mod_cast (show (y:ℚ)+1 ≤ p by linarith)
  have he : p ∈ extra n y := mem_sdiff.mpr ⟨hp,fun h => (not_le.mpr hpy) (Nat.mem_primesLE.mp h).1⟩
  have hd : 1-1/(2*((y:ℚ)+1)) ≤ density p := by
    unfold density
    rw [← one_div (p:ℚ)]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hY) _
  have h1 : 1 ≤ y := by rw [hy]; exact (cutoff n hn.1).1
  have hh := price he hn.localize hy
  have ⟨hlo,hhi⟩ := counts hn.localize hy
  rcases (show n.primeFactors.card = y.primesLE.card ∨
      n.primeFactors.card = y.primesLE.card+1 by omega) with h|h
  · have hgain : 1+1/(3*((y:ℚ)+1)) ≤ gain y p := by
      apply (le_div_iff₀ (rpos h1)).mpr
      apply le_trans _ hd
      unfold r
      field_simp
      nlinarith
    exact (not_le_of_gt (cost hn ht.1))
      ((mul_le_mul_of_nonneg_right hgain (ratio_nonneg _)).trans (hh.1 h))
  · have hsize : 2*B*primorial y ≤ (n:ℚ) :=
      (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)).trans
        (by exact_mod_cast erase_bound he h hn.1)
    exact (not_le_of_gt (cost hn (ht.2 hsize)))
      ((mul_le_mul_of_nonneg_right hd (ratio_nonneg _)).trans (hh.2 h))


open RecordCost

/-- The reciprocal cost on a missing prime has an additional square. -/
lemma square_gain {Y v : ℝ} (hv : 0 < v) (h : v ≤ Y) :
    (1-v/Y) + (1-v/Y)^2 ≤ Y/v-1 := by
  have h0 : 0 < Y := hv.trans_le h
  have ht : 0 ≤ (Y-v)^3 := pow_nonneg (sub_nonneg.mpr h) _
  field_simp
  nlinarith

/-- The exceptional displacement can always be taken on the added side.
If there is no such index, the whole sum is small. -/
theorem remove_added {ι : Type*} [DecidableEq ι] {s m : Finset ι} {a : ι → ℝ}
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/100)
    (h : (∑ i ∈ s, a i) + ∑ i ∈ m, (a i)^2 ≤ 1 - ∏ i ∈ s, (1-a i) +
      5 * ((∑ i ∈ s, a i) + ∑ i ∈ m, (a i)^2) * ε + 14 * ε^2) :
    (∑ i ∈ s, a i) ≤ 144*ε ∨
    ∃ x ∈ s \ m, ∑ i ∈ s.erase x, a i ≤ 114*ε := by
  have h2 : 0 ≤ ∑ i ∈ m, (a i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hs1 := mul_le_mul_of_nonneg_left he' h2
  have ht : ∑ i ∈ s, a i ≤ 1 - ∏ i ∈ s, (1-a i) +
      5 * (∑ i ∈ s, a i) * ε + 14 * ε^2 := by nlinarith
  obtain ⟨x,hx,hx'⟩ := concentration hs ha he he' ht
  by_cases hm : x ∈ m
  · left
    have hb := add_sum_erase s a hx
    have hu := prod_gap ha
    have h0 : (a x)^2 ≤ ∑ i ∈ m, (a i)^2 :=
      single_le_sum (f := fun i => (a i)^2) (fun _ _ => sq_nonneg _) hm
    have heq : ∑ i ∈ s, a i ≤ a x + 114*ε := by linarith
    have hv := mul_le_mul_of_nonneg_right heq he.le
    have hz : a x ≤ 30*ε := by
      by_contra! hf
      have hp := mul_pos (sub_pos.mpr hf) he
      nlinarith [sq_nonneg (a x-30*ε)]
    linarith
  · exact Or.inr ⟨x,mem_sdiff.mpr ⟨hx,hm⟩,hx'⟩

end PrimeCap
