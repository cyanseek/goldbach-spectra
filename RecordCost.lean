module

public import Mathlib

/-!
# Concentration of prime displacements under a second comparison

The main theorem bounds the sum away from the largest exceptional term.
Its input is the nearby-candidate comparison. The Fourier construction
of that candidate is in the accompanying paper.
-/

public section

open Finset

namespace RecordCost

variable {ι : Type*} {s : Finset ι} {a : ι → ℝ}

lemma mul_product_le_one (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    (1 + ∑ i ∈ s, a i) * ∏ i ∈ s, (1 - a i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := (ha x (mem_insert_self _ _)).1
    have hs (i : ι) (hi : i ∈ s) := ha i (mem_insert_of_mem hi)
    have hW : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => (hs i hi).1
    have hU : 0 ≤ ∏ i ∈ s, (1-a i) :=
      prod_nonneg fun i hi => sub_nonneg.mpr (hs i hi).2
    rw [sum_insert hx, prod_insert hx, ← mul_assoc]
    apply le_trans _ (ih hs)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hU

lemma prod_gap (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := (ha x (mem_insert_self _ _)).1
    have hs (i : ι) (hi : i ∈ s) := ha i (mem_insert_of_mem hi)
    have hU : ∏ i ∈ s, (1-a i) ≤ 1 := prod_le_one₀
      (fun i hi => sub_nonneg.mpr (hs i hi).2) fun i hi => sub_le_self _ (hs i hi).1
    rw [sum_insert hx, prod_insert hx]
    nlinarith [ih hs]

lemma pair_bound (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) (hW : ∑ i ∈ s, a i ≤ 2) :
    (∑ i ∈ s, a i)^2 - ∑ i ∈ s, (a i)^2 ≤
      6 * ((∑ i ∈ s, a i) - (1 - ∏ i ∈ s, (1 - a i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := (ha x (mem_insert_self _ _)).1
    have hs (i : ι) (hi : i ∈ s) := ha i (mem_insert_of_mem hi)
    rw [sum_insert hx] at hW
    have hW' : ∑ i ∈ s, a i ≤ 2 := by linarith
    have hU : ∏ i ∈ s, (1-a i) ≤ 1 := prod_le_one₀
      (fun i hi => sub_nonneg.mpr (hs i hi).2) fun i hi => sub_le_self _ (hs i hi).1
    have hgap : ∑ i ∈ s, a i ≤ 3 * (1 - ∏ i ∈ s, (1-a i)) := by
      nlinarith [mul_product_le_one hs, mul_nonneg (sub_nonneg.mpr hW') (sub_nonneg.mpr hU)]
    rw [sum_insert hx, sum_insert hx, prod_insert hx]
    nlinarith [ih hs hW', mul_le_mul_of_nonneg_left hgap hx₀]

theorem concentration [DecidableEq ι] (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/100)
    (h : ∑ i ∈ s, a i ≤ 1 - ∏ i ∈ s, (1-a i) +
      5 * (∑ i ∈ s, a i) * ε + 14 * ε^2) :
    ∃ x ∈ s, ∑ i ∈ s.erase x, a i ≤ 114 * ε := by
  classical
  let W := ∑ i ∈ s, a i
  have hw : 0 ≤ W := sum_nonneg fun i hi => (ha i hi).1
  have hu : 0 ≤ ∏ i ∈ s, (1-a i) := prod_nonneg fun i hi => sub_nonneg.mpr (ha i hi).2
  have hW : W ≤ 2 := by
    have h1 := mul_le_mul_of_nonneg_left he' hw
    have h2 := pow_le_pow_left₀ he.le he' 2
    unfold W at *
    nlinarith
  obtain ⟨x,hx,hm⟩ := exists_max_image s a hs
  refine ⟨x,hx,?_⟩
  have hx₀ := (ha x hx).1
  have heq : ∑ i ∈ s.erase x, a i = W - a x := by
    unfold W
    linarith [add_sum_erase s a hx]
  rw [heq]
  by_cases hw' : W ≤ ε
  · linarith
  have hp : 0 < W := by linarith
  have hm' : ∑ i ∈ s, (a i)^2 ≤ W * a x := by
    unfold W
    rw [sum_mul]
    exact sum_le_sum fun i hi => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hm i hi) (ha i hi).1
  have hpara := pair_bound ha hW
  have hq : ε^2 ≤ W * ε := by nlinarith
  apply le_of_mul_le_mul_left _ hp
  unfold W at *
  nlinarith


lemma pos_f {x : ℝ} (hx : 1 < x) : 0 < 1 - 1/x := by
  rw [sub_pos, div_lt_one (by linarith)]
  exact hx

lemma compensate {q z : ℝ} (hq : 1 < q) (hqz : q ≤ z) :
    Real.log ((1-1/q)/(1-1/z)) ≤ -(Real.log (z/q))/z := by
  have hqp : 0 < q := by linarith
  have hzp : 0 < z := by linarith
  have hz₁ : 0 < z - 1 := by linarith
  have hzm : 1 < z := by linarith
  have hfq := pos_f hq
  have hfz := pos_f hzm
  calc
    _ ≤ (1-1/q)/(1-1/z) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hfq hfz)
    _ = (q-z)/(q*(z-1)) := by field_simp; ring
    _ ≤ (q-z)/(q*z) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ = -(z/q-1)/z := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_sub_one_of_pos (by positivity))) hzp.le

lemma baseline {Y z : ℝ} (hY : 1 < Y) (hz : Y ≤ z) :
    Y * Real.log ((1-1/z)/(1-1/Y)) ≤ Y/(Y-1) * (1-Y/z) := by
  have hy₀ : 0 < Y := by linarith
  have hy₁ : 0 < Y-1 := by linarith
  have hz₀ : 0 < z := by linarith
  have hfz := pos_f (show 1 < z by linarith)
  have hfy := pos_f hY
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hfz hfy)) hy₀.le).trans
  exact le_of_eq (by field_simp; ring)

lemma density_cost {W U Y ε H z q S ξ : ℝ}
    (hY : 1 < Y) (he : 0 < ε) (he' : ε ≤ 1/100) (hYe : 1 ≤ ε * Y)
    (hH : H ≤ ε * Y) (hz : Y ≤ z) (hu : Y / z = U)
    (hw : 1 - U ≤ W) (hq : 1 < q) (hqz : q ≤ z)
    (hs : 0 ≤ S) (hs' : S ≤ 3 * ε) (hξ : ξ ≤ ε^2)
    (hshift : Real.log (z/q) = S - ξ)
    (hcost : W ≤ ε^2 + Y * (Real.log ((1-1/q)/(1-1/Y)) + S/(Y-H-1))) :
    W ≤ 1 - U + 5 * W * ε + 14 * ε^2 := by
  have hy₀ : 0 < Y := by linarith
  have hy₁ : 0 < Y-1 := by linarith
  have hz₀ : 0 < z := by linarith
  have hU : 0 ≤ U := hu ▸ (div_pos hy₀ hz₀).le
  have hU' : U ≤ 1 := hu ▸ (div_le_one hz₀).mpr hz
  have hW : 0 ≤ W := by linarith
  have ht : 0 < Y-H-1 := by nlinarith
  have hb₁ : Y/(Y-1) ≤ 1 + 2 * ε := by
    rw [div_le_iff₀ hy₁]
    nlinarith
  have hb₂ : Y/(Y-H-1) ≤ 1 + 4 * ε := by
    rw [div_le_iff₀ ht]
    have hh : H + 1 ≤ 2*ε*Y := by linarith
    have hh' : 2*ε*Y ≤ Y/2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hh.trans hh') he.le]
  have b₁ := baseline hY hz
  rw [hu] at b₁
  have b₁' := b₁.trans (mul_le_mul_of_nonneg_right hb₁ (sub_nonneg.mpr hU'))
  have b₂ := mul_le_mul_of_nonneg_left (compensate hq hqz) hy₀.le
  rw [hshift, show Y * (-(S-ξ)/z) = -(Y/z)*(S-ξ) by ring, hu] at b₂
  have hcomp : (Y/(Y-H-1)-U) * S ≤ (W+4*ε)*(3*ε) :=
    mul_le_mul (by linarith) hs' hs (by positivity)
  have huξ : U*ξ ≤ ε^2 :=
    (mul_le_mul_of_nonneg_left hξ hU).trans
      (by simpa using mul_le_mul_of_nonneg_right hU' (sq_nonneg ε))
  have hlog :
      Real.log ((1-1/q)/(1-1/Y)) =
      Real.log ((1-1/q)/(1-1/z)) + Real.log ((1-1/z)/(1-1/Y)) := by
    have hfz := (pos_f (show 1 < z by linarith)).ne'
    have hfq := (pos_f hq).ne'
    have hfy := (pos_f hY).ne'
    rw [Real.log_div hfq hfy, Real.log_div hfq hfz, Real.log_div hfz hfy]
    ring
  rw [hlog, mul_add, show Y * (S/(Y-H-1)) = Y/(Y-H-1)*S by ring] at hcost
  nlinarith [mul_le_mul_of_nonneg_right hw he.le]

theorem one_exception [DecidableEq ι] (hs0 : s.Nonempty)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) {Y ε H z q S ξ : ℝ}
    (hY : 1 < Y) (he : 0 < ε) (he' : ε ≤ 1/100) (hYe : 1 ≤ ε * Y)
    (hH : H ≤ ε * Y) (hz : Y ≤ z)
    (hu : Y / z = ∏ i ∈ s, (1 - a i)) (hq : 1 < q) (hqz : q ≤ z)
    (hs : 0 ≤ S) (hs' : S ≤ 3 * ε) (hξ : ξ ≤ ε^2)
    (hshift : Real.log (z/q) = S - ξ)
    (hcost : ∑ i ∈ s, a i ≤
      ε^2 + Y * (Real.log ((1-1/q)/(1-1/Y)) + S/(Y-H-1))) :
    ∃ x ∈ s, ∑ i ∈ s.erase x, a i ≤ 114 * ε :=
  concentration hs0 ha he he'
    (density_cost hY he he' hYe hH hz hu (prod_gap ha) hq hqz hs hs' hξ hshift hcost)

end RecordCost
