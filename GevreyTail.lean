module

/-
A finite unit-interval count and a Gevrey Mellin estimate imply the
absolute tail required by FixedWindow.noncentral_of_low. Neither input
requires the zeros to exhaust the strip.
-/
public import FixedWindow

@[expose] public section

noncomputable section
open Finset
namespace FixedWindow

lemma factorial_cut {j : ℕ} (hj : 0 < j) :
    (40 / (40 * (j : ℝ)^2))^j * (j.factorial : ℝ)^2 ≤
      8 * (j:ℝ) * Real.exp (-(2 * (j:ℝ))) := by
  have hp : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hs : Stirling.stirlingSeq j ≤ Stirling.stirlingSeq 1 := by
    cases j with
    | zero => omega
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq,
    div_le_div_iff₀ (by positivity) (by positivity)] at hs
  have ht := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)] at ht
  have he : Real.exp 1 ^ 2 ≤ 8 := by
    have hu : Real.exp 1 ≤ 2.8 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos 1]
  have hf : (j.factorial:ℝ)^2 ≤ 8 * (j:ℝ) * (((j:ℝ)/Real.exp 1)^j)^2 := by
    have he' := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (2*(j:ℝ)) * (((j:ℝ)/Real.exp 1)^j)^2 by positivity)
    linarith
  apply (mul_le_mul_of_nonneg_left hf
    (by positivity : 0 ≤ (40 / (40 * (j : ℝ)^2))^j)).trans
  rw [mul_left_comm, pow_right_comm ((j:ℝ) / Real.exp 1) j 2, ← mul_pow,
    show 40 / (40 * (j : ℝ)^2) * ((j:ℝ)/Real.exp 1)^2 = (Real.exp 1 ^ 2)⁻¹ by field_simp,
    inv_pow, pow_right_comm (Real.exp 1) 2 j, ← Real.exp_nat_mul, mul_one, Real.exp_neg,
    two_mul, Real.exp_add, pow_two]

lemma power_step {h x : ℝ} (hh : 0 < h) (hx : 0 < x) {k : ℕ} (hk : 0 < k) :
    (h / (x+1))^(k+1) ≤ h / k * ((h / x)^k - (h / (x+1))^k) := by
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hb : 1 + k / (x+1) ≤ ((x+1) / x)^k := by
    have hxp : 0 < (x+1)/x := by positivity
    apply le_trans _ (one_add_mul_sub_le_pow (by linarith : -1 ≤ (x+1)/x) k)
    field_simp
    linarith
  have ht := mul_le_mul_of_nonneg_right hb (show 0 ≤ (h/(x+1))^k by positivity)
  rw [← mul_pow, show (x+1)/x * (h/(x+1)) = h/x by field_simp] at ht
  calc
    _ = h / k * ((1 + k / (x+1)) * (h / (x+1))^k - (h / (x+1))^k) := by
      rw [pow_succ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub ht le_rfl) (by positivity)

lemma power_sum {h k m : ℕ} (hh : 0 < h) (hk : 0 < k) (hm : h ≤ m) :
    ∑ v ∈ Icc h m, ((h:ℝ)/v)^(k+1) ≤ 1 + (h:ℝ) / k := by
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have ha : ∑ v ∈ Icc h m, ((h:ℝ)/v)^(k+1) ≤
      1 + (h:ℝ) / k * (1 - ((h:ℝ)/m)^k) := by
    induction m, hm using Nat.le_induction with
    | base => simp [div_self hp.ne']
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      have hb := power_step hp (Nat.cast_pos.mpr (show 0 < n by omega)) hk
      linarith
  exact ha.trans (by nlinarith [show 0 ≤ (h:ℝ) / k * ((h:ℝ)/m)^k by positivity])

lemma log_rescale {L h v : ℝ} (hL : 27 ≤ L) (hh : 0 < h) (hv : h ≤ v) :
    L + Real.log (v+2) + 9 ≤ (L + Real.log (h+2) + 9) * (v/h) := by
  have hvp : 0 < v := by linarith
  have hr := Real.log_le_sub_one_of_pos (by positivity : 0 < (v+2)/(h+2))
  rw [Real.log_div (by positivity) (by positivity)] at hr
  have hrat : (v+2)/(h+2) ≤ v/h := by
    rw [div_le_div_iff₀ (by positivity) hh]
    linarith
  have ha : 1 ≤ L + Real.log (h+2) + 9 :=
    by linarith [Real.log_nonneg (show 1 ≤ h+2 by linarith)]
  nlinarith [one_le_div hh |>.mpr hv]

/-- The analytic counting input includes multiplicities. -/
def unitCount {ι : Type*} (L : ℝ) (t m : ι → ℝ) : Prop :=
  ∀ v : ℕ, 2 ≤ v → ∀ s : Finset ι, (∀ z ∈ s, (v:ℝ) ≤ t z ∧ t z < (v:ℝ)+1) →
    ∑ z ∈ s, m z ≤ 4 * (L + Real.log (v+2) + 9)

/-- A single order suffices at a given cutoff. -/
def mellinBound {ι : Type*} (j : ℕ) (t m f : ι → ℝ) : Prop :=
  ∀ z, 0 < t z → f z ≤ m z * (6 * (40/t z)^j * (j.factorial:ℝ)^2)

lemma strip_sum {ι : Type*} {L : ℝ} (hl : 27 ≤ L) {j h v : ℕ} (hj : 16 ≤ j)
    (hh : h = 40*j^2) (hv : h ≤ v) {t m f : ι → ℝ} (hm : ∀ z, 0 ≤ m z)
    (count : unitCount L t m) (decay : mellinBound j t m f)
    (s : Finset ι) (hs : ∀ z ∈ s, (v:ℝ) ≤ t z ∧ t z < (v:ℝ)+1) :
    ∑ z ∈ s, f z ≤ 24 * (L + Real.log (h+2) + 9) *
      ((40/(h:ℝ))^j * (j.factorial:ℝ)^2) * ((h:ℝ)/v)^(j-1) := by
  have h2 : 2 ≤ h := by rw [hh]; nlinarith
  have hp : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have vp : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hz := count v (by omega) s hs
  have hr := log_rescale hl hp (show (h:ℝ) ≤ v by exact_mod_cast hv)
  let c := 6 * (40/(v:ℝ))^j * (j.factorial:ℝ)^2
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ z ∈ s, m z * c := by
      apply sum_le_sum
      intro z hzs
      have hvz := (hs z hzs).1
      have htp : 0 < t z := vp.trans_le hvz
      apply (decay z (vp.trans_le hvz)).trans
      apply mul_le_mul_of_nonneg_left _ (hm z)
      unfold c
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) vp hvz) j) (by norm_num)) (sq_nonneg _)
    _ ≤ 4 * ((L + Real.log (h+2) + 9) * ((v:ℝ)/h)) * c := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ hc
      linarith
    _ = _ := by
      unfold c
      rw [show 40/(v:ℝ) = 40/(h:ℝ) * ((h:ℝ)/v) by field_simp,
        mul_pow, show ((h:ℝ)/v)^j = ((h:ℝ)/v)^(j-1) * ((h:ℝ)/v) by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp
      ring

lemma sum_scalar {j h : ℕ} (hj : 16 ≤ j) (hh : h = 40*j^2)
    {A : ℝ} (ha : 0 ≤ A) :
    24 * A * ((40/(h:ℝ))^j * (j.factorial:ℝ)^2) * (1 + (h:ℝ)/(↑(j-2:ℕ))) ≤
      10000 * A * (j:ℝ)^2 * Real.exp (-(2*(j:ℝ))) := by
  have hp : (16:ℝ) ≤ j := by exact_mod_cast hj
  have hv : (h:ℝ) = 40*(j:ℝ)^2 := by exact_mod_cast hh
  have hr : 1 + (h:ℝ)/(↑(j-2:ℕ)) ≤ 47 * (j:ℝ) := by
    rw [hv, Nat.cast_sub (by omega)]
    norm_num
    have hx : 0 < (j:ℝ) - 2 := by linarith
    rw [← le_sub_iff_add_le', div_le_iff₀ hx]
    nlinarith
  have hf := factorial_cut (show 0 < j by omega)
  rw [← hv] at hf
  calc
    _ ≤ 24 * A * (8 * (j:ℝ) * Real.exp (-(2*(j:ℝ)))) * (47*(j:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hr
        (by positivity) (by positivity)
    _ ≤ _ := by
      nlinarith [show 0 ≤ A * (j:ℝ)^2 * Real.exp (-(2*(j:ℝ))) by positivity]

theorem finite_gevrey {ι : Type*} {L : ℝ} (hl : 27 ≤ L) {j h : ℕ} (hj : 16 ≤ j)
    (hh : h = 40*j^2) {t m f : ι → ℝ} (hm : ∀ z, 0 ≤ m z)
    (count : unitCount L t m) (decay : mellinBound j t m f)
    (s : Finset ι) (hs : ∀ z ∈ s, (h:ℝ) < t z) :
    ∑ z ∈ s, f z ≤ 10000 * (L + Real.log (h+2) + 9) * (j:ℝ)^2 *
      Real.exp (-(2*(j:ℝ))) := by
  classical
  let b (z : ι) : ℕ := ⌊t z⌋₊
  let r := max h (s.sup b)
  have hr : h ≤ r := le_max_left _ _
  have hmap (z : ι) (hz : z ∈ s) : b z ∈ Icc h r :=
    mem_Icc.mpr ⟨Nat.le_floor (hs z hz).le, le_trans (le_sup (f:=b) hz) (le_max_right _ _)⟩
  have hp : 0 < h := by rw [hh]; positivity
  have ha : 0 ≤ L + Real.log (h+2) + 9 := by
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) h] : 1 ≤ (h:ℝ)+2)]
  let u := 24 * (L + Real.log (h+2) + 9) * ((40/(h:ℝ))^j * (j.factorial:ℝ)^2)
  have hu : 0 ≤ u := by unfold u; positivity
  rw [← sum_fiberwise_of_maps_to hmap f]
  calc
    _ ≤ ∑ v ∈ Icc h r, u * ((h:ℝ)/v)^(j-1) := by
      apply sum_le_sum
      intro v hv
      apply strip_sum hl hj hh (mem_Icc.mp hv).1 hm count decay
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
      rw [← h₂]
      have ht : 0 ≤ t z := (Nat.cast_nonneg h).trans (hs z h₁).le
      exact ⟨Nat.floor_le ht, Nat.lt_floor_add_one _⟩
    _ ≤ u * (1 + (h:ℝ)/(↑(j-2:ℕ))) := by
      rw [← mul_sum, show j-1 = j-2+1 by omega]
      exact mul_le_mul_of_nonneg_left (power_sum hp (by omega) hr) hu
    _ ≤ _ := sum_scalar hj hh ha

variable {N : ℕ} [NeZero N]

def ordinates (χ : DirichletCharacter ℂ N) (z : zeros χ) : ℝ := |z.val.im|

def multiplicity (χ : DirichletCharacter ℂ N) (z : zeros χ) : ℝ :=
  analyticOrderNatAt χ.LFunction z.val

def mellin (t : ℝ) : ℂ :=
  ∫ u in Set.Icc (3/8 : ℝ) (5/8),
    (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (t : ℂ))

def mellinInput : Prop :=
  ∀ j : ℕ, 16 ≤ j → ∀ t : ℝ, 0 < |t| →
    ‖mellin t‖ ≤ 6 * (40/|t|)^j * (j.factorial:ℝ)^2

def countInput (N : ℕ) [NeZero N] : Prop :=
  ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
    unitCount (Real.log N) (ordinates χ) (multiplicity χ)

lemma pointwise_of_mellin {j : ℕ} (hj : 16 ≤ j) (h : mellinInput)
    (χ : DirichletCharacter ℂ N) :
    mellinBound j (ordinates χ) (multiplicity χ) (fun z => ‖term χ z‖) := by
  intro z hz
  have phase : ‖(N:ℂ)^(Complex.I * (z.val.im:ℂ))‖ = 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (NeZero.pos _)]
    simp [Complex.mul_re]
  dsimp only [term]
  rw [norm_mul, norm_mul, phase, mul_one, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h j hj z.val.im hz) (Nat.cast_nonneg _)

theorem tail_of_mellin_count (hn : 625001627654 ≤ N) (hc : countInput N)
    (hm : mellinInput) : tailInput N := by
  classical
  intro χ ho
  have hl := log_floor hn
  have hj := (order_range hl).1
  let j := order (Real.log N)
  let H : ℕ := 40*j^2
  have hh : (H:ℝ) = height (Real.log N) := by unfold H j height; push_cast; rfl
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro s
  let p (z : zeros χ) := height (Real.log N) < |z.val.im|
  have he : ∑ z ∈ s, ‖high χ z‖ = ∑ z ∈ s with p z, ‖term χ z‖ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases hz : height (Real.log N) < |z.val.im| <;> simp [high, p, hz]
  rw [he]
  have hs : ∀ z ∈ s.filter p, (H:ℝ) < ordinates χ z := by
    intro z hz
    rw [hh]
    exact (mem_filter.mp hz).2
  have hi := finite_gevrey hl hj (show H = 40 * j^2 from rfl)
    (show ∀ z, 0 ≤ multiplicity χ z from fun z => Nat.cast_nonneg _) (hc χ ho)
    (pointwise_of_mellin hj hm χ) _ hs
  rw [hh] at hi
  exact hi

theorem noncentral_of_mellin_count (hn : 625001627654 ≤ N)
    (hc : countInput N) (hm : mellinInput)
    (hs : ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
      Summable fun z : zeros χ => ‖term χ z‖)
    (hgap : moment (N:=N) low ≤ diagonal N - 17/128) :
    moment (N:=N) off ≤ diagonal N - 1/8 :=
  noncentral_of_low hn (tail_of_mellin_count hn hc hm) hs hgap

end FixedWindow
