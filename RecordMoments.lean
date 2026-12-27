module

public import Mathlib

/-!
# Integer power sums preserve the order of two logarithmic products

Offsets are measured as Y-p.  The sign of the j-th moment therefore
differs from the convention p-Y by the common factor (-1)^j.
-/

@[expose] public section
noncomputable section
open Finset

namespace RecordMoments

def sign (Y p : ℕ) : ℤ := if Y < p then 1 else -1

def offset (Y p : ℕ) : ℤ := (Y:ℤ) - p

def cost (Y : ℕ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, |(offset Y p:ℝ)|

def moment (Y : ℕ) (s : Finset ℕ) (j : ℕ) : ℤ :=
  ∑ p ∈ s, sign Y p * offset Y p ^ j

def score (Y : ℕ) (s : Finset ℕ) (Z : ℝ) : ℝ :=
  ∑ p ∈ s, (sign Y p:ℝ) * Real.log (1 - (offset Y p:ℝ)/Z)

def coefficient (Y : ℕ) (s : Finset ℕ) (Z : ℝ) (i : ℕ) : ℝ :=
  (moment Y s (i+1):ℝ) / (((i:ℝ)+1) * Z^(i+1))

lemma log_remainder {x : ℝ} (hx : |x| ≤ 1/2) (n : ℕ) :
    |(∑ i ∈ range n, x^(i+1) / ((i:ℝ)+1)) + Real.log (1-x)| ≤
      2 * (|x|^(n+1) / ((n:ℝ)+1)) := by
  have hl : |x| < 1 := by linarith
  have ht := (hasSum_nat_add_iff' n).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hl)
  have hg := (hasSum_geometric_of_lt_one (abs_nonneg x) hl).mul_left
    (|x|^(n+1) / ((n:ℝ)+1))
  have he := ht.norm_le_of_bounded hg (by
    intro i
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : 0 < ((i+n:ℕ):ℝ)+1)]
    rw [show i+n+1 = n+1+i by omega, pow_add, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) i])
  rw [Real.norm_eq_abs, show
      -Real.log (1-x) - (∑ i ∈ range n, x^(i+1) / ((i:ℝ)+1)) =
      -((∑ i ∈ range n, x^(i+1) / ((i:ℝ)+1)) + Real.log (1-x)) by ring, abs_neg] at he
  have hi : (1-|x|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  exact he.trans (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hi (by positivity))

lemma finite_remainder {Y : ℕ} {s : Finset ℕ} {B Z : ℝ}
    (hs : cost Y s ≤ B) (hb : 1 ≤ B) (hz : 2*B ≤ Z) (n : ℕ) :
    |(∑ i ∈ range n, coefficient Y s Z i) + score Y s Z| ≤
      2 * B^(n+1) / (((n:ℝ)+1) * Z^(n+1)) := by
  have hbp : 0 < B := by linarith
  have hzp : 0 < Z := by linarith
  have hi (i : ℕ) : coefficient Y s Z i =
      ∑ p ∈ s, (sign Y p:ℝ) * (((offset Y p:ℝ)/Z)^(i+1)/((i:ℝ)+1)) := by
    unfold coefficient moment
    rw [Int.cast_sum, sum_div]
    apply sum_congr rfl
    intro p _
    rw [Int.cast_mul, Int.cast_pow, div_pow]
    field_simp
  have hi' : (∑ i ∈ range n, coefficient Y s Z i) + score Y s Z =
      ∑ p ∈ s, (sign Y p:ℝ) *
        ((∑ i ∈ range n, ((offset Y p:ℝ)/Z)^(i+1)/((i:ℝ)+1)) +
         Real.log (1-(offset Y p:ℝ)/Z)) := by
    simp_rw [hi]
    rw [sum_comm, score, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    rw [mul_add, mul_sum]
  rw [hi']
  let c := 2 * B^n / (((n:ℝ)+1) * Z^(n+1))
  have hc : 0 ≤ c := by unfold c; positivity
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ s, c * |(offset Y p:ℝ)| := by
      refine sum_le_sum fun p hp => ?_
      have ho : |(offset Y p:ℝ)| ≤ B :=
        (single_le_sum (f:=fun q => |(offset Y q:ℝ)|)
          (fun q _ => abs_nonneg _) hp).trans hs
      have hz' : |(offset Y p:ℝ)/Z| ≤ 1/2 := by
        rw [abs_div, abs_of_pos hzp, div_le_iff₀ hzp]
        linarith
      have hs' : |(sign Y p:ℝ)| = 1 := by unfold sign; split <;> norm_num
      rw [abs_mul, hs', one_mul]
      apply (log_remainder hz' n).trans
      rw [abs_div, abs_of_pos hzp, div_pow]
      unfold c
      have hh : |(offset Y p:ℝ)|^(n+1) ≤ B^n * |(offset Y p:ℝ)| := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ho n) (abs_nonneg _)
      field_simp
      linarith
    _ ≤ c*B := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hs hc
    _ = _ := by unfold c; rw [pow_succ B]; ring


variable {Y k : ℕ} {s t : Finset ℕ} {B Z : ℝ}

lemma one_sided (hs : cost Y s ≤ B) (ht : cost Y t ≤ B)
    (hb : 1 ≤ B) (hz : 4*B^(k+1) < Z)
    (ho : score Y s Z ≤ score Y t Z) (n : ℕ) (hn : n < k)
    (hm : ∀ i < n, moment Y s (i+1) = moment Y t (i+1)) :
    moment Y t (n+1) ≤ moment Y s (n+1) := by
  have hbp : 0 < B := by linarith
  have hl : B ≤ B^(k+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ k+1 by omega)
  have hz' : 2*B ≤ Z := by linarith
  have hzp : 0 < Z := by linarith
  have e := finite_remainder hs hb hz' (n+1)
  have f := finite_remainder ht hb hz' (n+1)
  have eq : (∑ i ∈ range n, coefficient Y s Z i) =
      ∑ i ∈ range n, coefficient Y t Z i := by
    refine sum_congr rfl fun i hi => ?_
    rw [coefficient, coefficient, hm i (mem_range.mp hi)]
  rw [sum_range_succ, eq] at e
  rw [sum_range_succ] at f
  push_cast at e f
  have ha : coefficient Y t Z n - coefficient Y s Z n ≤
      4*B^(n+1+1) / ((((n:ℝ)+1)+1) * Z^(n+1+1)) := by
    rw [show 4*B^(n+1+1) = 2*(2*B^(n+1+1)) by ring, mul_div_assoc]
    linarith only [ho, (abs_le.mp e).1, (abs_le.mp f).2]
  by_contra! hbad
  have hdiff : (1:ℝ) ≤ (moment Y t (n+1):ℝ) - (moment Y s (n+1):ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ moment Y t (n+1) - moment Y s (n+1) by omega)
  unfold coefficient at ha
  rw [← sub_div] at ha
  have hr := div_le_div_of_nonneg_right hdiff
    (show 0 ≤ ((n:ℝ)+1)*Z^(n+1) by positivity)
  have hi := hr.trans ha
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ Z (n+1)] at hi
  have hpow : 4*B^(n+1+1) < Z := by
    have h := pow_le_pow_right₀ hb (show n+1+1 ≤ k+1 by omega)
    linarith
  have hv := mul_lt_mul_of_pos_right hpow
    (show 0 < ((n:ℝ)+1)*Z^(n+1) by positivity)
  linarith [show 0 < Z^(n+1) * Z by positivity]

/-- An increase in the first product with no increase in its translated
counterpart forces all the first k integer moments to agree. -/
theorem same_moments (hs : cost Y s ≤ B) (ht : cost Y t ≤ B)
    (hb : 1 ≤ B) (hz : 4*B^(k+1) < (Y:ℝ)-1)
    (ho : score Y s Y ≤ score Y t Y)
    (ho' : score Y t ((Y:ℝ)-1) ≤ score Y s ((Y:ℝ)-1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → moment Y s j = moment Y t j := by
  have h : ∀ n : ℕ, n < k → moment Y s (n+1) = moment Y t (n+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hm (i : ℕ) (hi : i < n) := ih i hi (lt_trans hi hn)
      exact le_antisymm (one_sided ht hs hb hz ho' n hn (fun i hi => (hm i hi).symm))
        (one_sided hs ht hb (by linarith) ho n hn hm)
  rintro (_|n) hj hk
  · omega
  · exact h n hk

end RecordMoments
