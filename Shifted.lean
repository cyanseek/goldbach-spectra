module

public import Mathlib

/-!
# A two-translate estimate on the circle

The functions need not have finite Fourier support. The input bounds
are a pointwise approximation and two square integrals. The conclusion
controls every finite set of convolution coefficients for every translation.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped Classical

namespace Shifted

theorem product_error {a b c d : ℂ} {E : ℝ}
    (h : ‖a-c‖ ≤ E) (h' : ‖b-d‖ ≤ E) :
    ‖a*b-c*d‖^2 ≤ 2*E^2*(‖b‖^2+‖c‖^2) := by
  have hle : ‖a*b-c*d‖ ≤ E*‖b‖+‖c‖*E := by
    rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h' (norm_nonneg _))
  apply (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
  nlinarith [sq_nonneg (E*‖b‖-‖c‖*E)]

section Circle

variable {T : ℝ} [Fact (0 < T)]
local notation "M" => (AddCircle.haarAddCircle : Measure (AddCircle T))

theorem bessel (s : Finset ℤ) {g : AddCircle T → ℂ} (h : MemLp g 2 M) :
    (∑ j ∈ s, ‖fourierCoeff g j‖^2) ≤ ∫ x, ‖g x‖^2 ∂M := by
  have hu := hasSum_sq_fourierCoeff (h.toLp g)
  have hv := h.coeFn_toLp
  have hw : (∫ x, ‖(h.toLp g) x‖^2 ∂M) = ∫ x, ‖g x‖^2 ∂M := by
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  rw [fourierCoeff_congr_ae hv,hw] at hu
  exact (hu.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans_eq hu.tsum_eq

def discrepancy (F V : AddCircle T → ℂ) (t x : AddCircle T) : ℂ :=
  F x * F (x+t) - V x * V (x+t)

theorem translated (s : Finset ℤ) (t : AddCircle T) {F V : AddCircle T → ℂ}
    (hF : Measurable F) (hV : Measurable V)
    (hf : Integrable (fun x => ‖F x‖^2) M) (hv : Integrable (fun x => ‖V x‖^2) M)
    {E : ℝ} (he : ∀ x, ‖F x - V x‖ ≤ E) :
    (∑ j ∈ s, ‖fourierCoeff (discrepancy F V t) j‖^2) ≤
    2*E^2*((∫ x, ‖F x‖^2 ∂M)+(∫ x, ‖V x‖^2 ∂M)) := by
  have hme : Measurable (discrepancy F V t) := by
    unfold discrepancy
    fun_prop
  have hle (x : AddCircle T) :
      ‖discrepancy F V t x‖^2 ≤ 2*E^2*(‖F (x+t)‖^2+‖V x‖^2) :=
    product_error (he x) (he (x+t))
  have hi := ((hf.comp_add_right t).add hv).const_mul (2*E^2)
  have hdi : Integrable (fun x => ‖discrepancy F V t x‖^2) M := by
    apply hi.mono' ((hme.norm.pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hle x
  apply (bessel s ((memLp_two_iff_integrable_sq_norm hme.aestronglyMeasurable).mpr hdi)).trans
  refine (integral_mono hdi hi hle).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hf.comp_add_right t) hv,
    integral_add_right_eq_self (fun x => ‖F x‖^2) t]

end Circle

section Aggregation

variable {ι κ : Type*}

lemma weighted {s : Finset κ} {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (a : κ → ℝ) :
    (∑ k ∈ s, w k*a k)^2 ≤ (∑ k ∈ s, w k)*(∑ k ∈ s, w k*(a k)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun k => Real.sqrt (w k))
    (fun k => Real.sqrt (w k)*a k)
  simp only [← mul_assoc, ← sq, mul_pow] at h
  have hsq : ∀ k ∈ s, (Real.sqrt (w k))^2 = w k := fun k hk => Real.sq_sqrt (hw k hk)
  simpa only [sum_congr rfl hsq,
    sum_congr (s₁ := s) rfl (fun k hk => congrArg (· * a k) (hsq k hk)),
    sum_congr (s₁ := s) rfl (fun k hk => congrArg (· * (a k)^2) (hsq k hk))] using h


theorem weighted_energy {N : Finset ι} {s : Finset κ} {B : ℝ}
    {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) {a : ι → κ → ℝ}
    (ha : ∀ k ∈ s, ∑ i ∈ N, (a i k)^2 ≤ B) :
    (∑ i ∈ N, (∑ k ∈ s, w k*a i k)^2) ≤ (∑ k ∈ s, w k)^2 * B := by
  refine (sum_le_sum (fun i _ => weighted hw (a i))).trans ?_
  rw [← mul_sum, sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg hw)
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ha k hk) (hw k hk)

/-- A uniform exceptional set for all residues and all intervals.
After Fourier inversion, the error at modulus d multiplied by d
is at most the sum of the d absolute frequency errors. -/
theorem exceptional {N : Finset ι} (D : Finset ℕ)
    {B η : ℝ} (hη : 0 ≤ η) (a : ι → ℕ → ℕ → ℝ)
    (ha : ∀ d ∈ D, ∀ k ∈ range d, (∑ i ∈ N, a i d k ^ 2) ≤ B) :
    ((N.filter fun i => ∃ d ∈ D, η < ∑ k ∈ range d, a i d k).card:ℝ) * η^2 ≤
      (∑ d ∈ D, (d:ℝ)^2) * B := by
  let s := N.filter fun i => ∃ d ∈ D, η < ∑ k ∈ range d, a i d k
  let F (i : ι) (d : ℕ) := (∑ k ∈ range d, a i d k)^2
  have hs (i : ι) (hi : i ∈ s) : η^2 ≤ ∑ d ∈ D, F i d := by
    obtain ⟨_,d,hd,h⟩ := mem_filter.mp hi
    exact (pow_le_pow_left₀ hη h.le 2).trans
      (single_le_sum (f := F i) (fun _ _ => sq_nonneg _) hd)
  calc
    _ = ∑ _ ∈ s, η^2 := by simp [s]
    _ ≤ ∑ i ∈ s, ∑ d ∈ D, F i d := sum_le_sum hs
    _ ≤ ∑ i ∈ N, ∑ d ∈ D, F i d :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [sum_comm,sum_mul]
      refine sum_le_sum fun d hd => ?_
      have h := weighted_energy (a := fun i k => a i d k) (w := fun _ => 1)
        (fun _ _ => zero_le_one) (ha d hd)
      simpa [F] using h

end Aggregation

end Shifted
