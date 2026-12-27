module

public import RecordLift

/-!
# From a small total displacement to a genuine totient record

No inequality concerning the starting totient or density is an assumption
of the main theorem.  Only the support size, squarefreeness, and the
displacement bound for the starting number are required.
-/

@[expose] public section
noncomputable section
open Finset

namespace RecordMoments

variable {Y n : ℕ} {s : Finset ℕ} {B Z : ℝ}

lemma first_moment (Y : ℕ) (s : Finset ℕ) :
    (moment Y s 1:ℝ) = -cost Y s := by
  rw [moment, Int.cast_sum, cost, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [Int.cast_mul, pow_one]
  unfold sign offset
  by_cases h : Y < p
  · rw [ite_eq_left h]
    push_cast
    rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast h))]
    ring
  · rw [ite_eq_right h]
    push_cast
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (not_lt.mp h)))]
    ring

lemma linear_estimate (hs : cost Y s ≤ B/4) (hb : 4 ≤ B)
    (hy : 4*B^2 < (Y:ℝ)-1) (hz : (Y:ℝ)-1 ≤ Z) :
    |score Y s Z - cost Y s / Z| ≤ 1/(4*(Y:ℝ)) := by
  have hy₀ : 0 < (Y:ℝ) := by nlinarith
  have hz₀ : 0 < Z := by nlinarith
  have hZ : (Y:ℝ) ≤ 2*Z := by nlinarith
  have hbb : B^2 ≤ (Y:ℝ) := by nlinarith
  have he := finite_remainder hs (by linarith : 1 ≤ B/4) (show 2*(B/4) ≤ Z by nlinarith) 1
  rw [sum_range_one, coefficient, first_moment] at he
  norm_num at he
  rw [sub_eq_neg_add, ← neg_div]
  apply he.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hbb hy₀.le,
    pow_le_pow_left₀ hy₀.le hZ 2]

lemma two_scores (hs : cost Y s ≤ B/4) (hb : 4 ≤ B)
    (hy : 4*B^2 < (Y:ℝ)-1) :
    score Y s ((Y:ℝ)-1) ≤ Real.log (1+B/Y) ∧
    score Y s ((Y:ℝ)-1) - score Y s Y < 1/Y := by
  have hbp : 0 < B := by linarith
  have hy₀ : (0:ℝ) < Y := by nlinarith
  have hy₁ : 0 < (Y:ℝ)-1 := by nlinarith
  have hbY : B+2 ≤ (Y:ℝ) := by nlinarith
  constructor
  · have he := finite_remainder hs (by linarith : 1 ≤ B/4)
      (show 2*(B/4) ≤ (Y:ℝ)-1 by nlinarith) 0
    simp only [sum_range_zero, zero_add, Nat.cast_zero, pow_one] at he
    have hp : 0 < 1+B/(Y:ℝ) := by positivity
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hi
    calc
      _ ≤ 2*(B/4)/(1*((Y:ℝ)-1)) := (abs_le.mp he).2
      _ ≤ B/((Y:ℝ)+B) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      _ = 1 - (1+B/(Y:ℝ))⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith
  · have he := linear_estimate hs hb hy (show (Y:ℝ)-1 ≤ (Y:ℝ)-1 from le_rfl)
    have hf := linear_estimate hs hb hy (show (Y:ℝ)-1 ≤ (Y:ℝ) by linarith)
    have hc : cost Y s / ((Y:ℝ)-1) - cost Y s / Y ≤ 1/(4*(Y:ℝ)) := by
      field_simp
      linarith
    have hp : 0 < 1/(4*(Y:ℝ)) := by positivity
    have heq : 1/(Y:ℝ) = 4*(1/(4*(Y:ℝ))) := by ring
    linarith [(abs_le.mp he).2, (abs_le.mp hf).1]

lemma score_primorial (Y : ℕ) (Z : ℝ) :
    score Y (changes Y (primorial Y)) Z = 0 := by
  simp [score, changes, primeFactors_primorial]

lemma prime_scores (hY : 1 < Y) (hn : Squarefree n)
    (hcard : n.primeFactors.card = Y.primesLE.card) :
    score Y (changes Y n) Y = Real.log n - Real.log (primorial Y) ∧
    score Y (changes Y n) ((Y:ℝ)-1) =
      Real.log n.totient - Real.log (primorial Y).totient := by
  have h₁ := score_number hY (squarefree_primorial Y)
  have h₂ := score_totient hY (squarefree_primorial Y)
  rw [score_primorial, primeFactors_primorial] at h₁ h₂
  rw [score_number hY hn, score_totient hY hn, hcard]
  constructor <;> linarith


lemma input_bounds (hY : 3 ≤ Y) (hn : Squarefree n)
    (hcard : n.primeFactors.card = Y.primesLE.card)
    (hs : cost Y (changes Y n) ≤ B/4) (hb : 4 ≤ B)
    (hy : 4*B^2 < (Y:ℝ)-1) :
    (n.totient:ℝ) ≤ (1+B/Y) * (primorial Y).totient ∧
      density n * localFactor Y < density (primorial Y) := by
  have hY' : 1 < Y := by omega
  have hyp : (0:ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hbp : 0 < B := by linarith
  have hn₀ : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hn₁ : (0:ℝ) < n := Nat.cast_pos.mpr hn₀
  have hn₂ : (0:ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn₀)
  have hp₁ : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have hp₂ : (0:ℝ) < (primorial Y).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _))
  obtain ⟨h₁,h₂⟩ := prime_scores hY' hn hcard
  obtain ⟨hφ,hρ⟩ := two_scores hs hb hy
  rw [h₂] at hφ hρ
  rw [h₁] at hρ
  constructor
  · apply (Real.log_le_log_iff hn₂ (by positivity)).mp
    rw [Real.log_mul (by positivity) hp₂.ne']
    linarith
  · have hf := positive_factor hY'
    have he := Real.log_le_sub_one_of_pos hf
    rw [show localFactor Y - 1 = -(1/(Y:ℝ)) by unfold localFactor; field_simp; ring] at he
    have hd := density_pos hn₀
    apply (Real.log_lt_log_iff (mul_pos hd hf) (density_pos (primorial_pos _))).mp
    rw [Real.log_mul hd.ne' hf.ne', density, density, Real.log_div hn₂.ne' hn₁.ne',
      Real.log_div hp₂.ne' hp₁.ne']
    linarith

/-- The record carries the starting vector of k moments. There is no hypothesis
about the totient of any competitor or about the sign of a logarithmic sum. -/
theorem near_record {k : ℕ} (hk : 1 ≤ k) (hn : Squarefree n)
    (hcard : n.primeFactors.card = Y.primesLE.card)
    (hs : cost Y (changes Y n) ≤ B/4)
    (hb : 4 ≤ B) (hz : 4*B^(k+1) < (Y:ℝ)-1) :
    ∃ u : ℕ, n ≤ u ∧ u < 2 * primorial Y ∧ isRecord u ∧
      Squarefree u ∧ u.primeFactors.card = Y.primesLE.card ∧
      cost Y (changes Y u) ≤ B ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → moment Y (changes Y n) j = moment Y (changes Y u) j := by
  have hb₁ : 1 ≤ B := by linarith
  have hy : 4*B^2 < (Y:ℝ)-1 := by
    linarith [pow_le_pow_right₀ hb₁ (show 2 ≤ k+1 by omega)]
  have hY : 3 ≤ Y := by exact_mod_cast (show (3:ℝ) ≤ Y by nlinarith)
  obtain ⟨hφ,hρ⟩ := input_bounds hY hn hcard hs hb hy
  exact lift hY hn hcard (hs.trans (by linarith)) hb₁ hz hφ hρ

end RecordMoments
