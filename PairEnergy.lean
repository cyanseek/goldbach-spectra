module

public import Mathlib

/-!
# The logarithmic energy of the parabola on a reflected sample

The off-diagonal omits collisions of the images. For a reflected sample the
collision correction is one explicit sum, with the midpoint counted once.
-/
@[expose] public section
noncomputable section
open Finset
open Real (log)
open scoped Classical

namespace PairEnergy

def F (x : ℝ) : ℝ := x*(1-x)

def entry (x y : ℝ) : ℝ :=
  log |x-y| - if y=1-x then log |2*x-1| else 0

theorem entry_sum (x y : ℝ) :
    log |F x - F y| = entry x y + entry x (1-y) := by
  have hx : x - (1-x) = 2*x-1 := by ring
  by_cases h₁ : x = y
  · subst y
    by_cases h₂ : x = 1-x
    · have he : 2*x-1 = 0 := by linarith
      simp [entry, h₂.symm, he]
    · simp [entry, h₂, hx]
  by_cases h₂ : y = 1-x
  · subst y
    rw [show F x = F (1-x) by unfold F; ring]
    simp [entry, hx, h₁]
  have hn : 1-y ≠ 1-x := by intro h; apply h₁; linarith
  have ha : x - (1-y) ≠ 0 := by intro h; apply h₂; linarith
  rw [show F x - F y = -((x-y)*(x-(1-y))) by unfold F; ring,
    abs_neg, abs_mul, Real.log_mul (abs_ne_zero.mpr (sub_ne_zero.mpr h₁))
      (abs_ne_zero.mpr ha)]
  simp [entry, h₂, hn]

def energy {α : Type*} (S : Finset α) (X : α → ℝ) : ℝ :=
  ∑ v ∈ (S ×ˢ S).filter (fun v => X v.1 ≠ X v.2), log |X v.1 - X v.2|

theorem energy_eq {α : Type*} (S : Finset α) (X : α → ℝ) :
    energy S X = ∑ x ∈ S, ∑ y ∈ S, log |X x - X y| := by
  rw [energy, sum_filter, sum_product]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : X x = X y <;> simp [h]

theorem reflect {α : Type*} (S : Finset α) (X : α → ℝ) (J : α → α)
    (hinj : Set.InjOn X (S : Set α))
    (hJ : ∀ x ∈ S, J x ∈ S)
    (hX : ∀ x ∈ S, X (J x) = 1-X x) :
    energy S (F ∘ X) =
      2 * energy S X - 2 * ∑ x ∈ S, log |2*X x-1| := by
  have hjj (x : α) (hx : x ∈ S) : J (J x) = x := by
    apply hinj (hJ _ (hJ _ hx)) hx
    rw [hX _ (hJ _ hx), hX _ hx]
    ring
  have hu (x : α) :
      ∑ y ∈ S, entry (X x) (1-X y) = ∑ y ∈ S, entry (X x) (X y) := by
    refine sum_bij' (fun y _ => J y) (fun y _ => J y) hJ hJ hjj hjj ?_
    intro y hy
    rw [hX _ hy]
  rw [energy_eq, energy_eq, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  simp only [Function.comp_apply, entry_sum, sum_add_distrib, hu]
  have he (y : α) (hy : y ∈ S) : X y = 1-X x ↔ y = J x := by
    rw [← hX _ hx]
    exact ⟨fun h => hinj hy (hJ x hx) h, fun h => by rw [h]⟩
  have hi : ∑ y ∈ S, (if X y = 1-X x then log |2*X x-1| else 0) =
      log |2*X x-1| := by
    rw [sum_eq_single_of_mem (J x) (hJ _ hx)]
    · simp [hX _ hx]
    · intro y hy hne
      exact ite_eq_right ((he y hy).not.mpr hne)
  simp only [entry, sum_sub_distrib, hi]
  ring

def pairs (N : ℕ) :=
  (Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)

def X (N x : ℕ) : ℝ := (x : ℝ)/N

def ordinary (N : ℕ) : ℝ :=
  ∑ v ∈ ((pairs N) ×ˢ (pairs N)).filter (fun v => v.1 ≠ v.2),
    log |X N v.1 - X N v.2|

def correction (N : ℕ) : ℝ := ∑ x ∈ pairs N, log |2 * X N x-1|

lemma bounds {N x : ℕ} (hx : x ∈ pairs N) : 1 ≤ x ∧ x+1 ≤ N := by
  have h := mem_Icc.mp (mem_filter.mp hx).1
  omega

theorem goldbach (N : ℕ) (hN : 2 ≤ N) :
    energy (pairs N) (F ∘ X N) = 2 * ordinary N - 2 * correction N := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : Function.Injective (X N) := by
    intro x y h
    have he := (div_left_inj₀ hn.ne').mp h
    exact_mod_cast he
  have hj (x : ℕ) (hx : x ∈ pairs N) : N-x ∈ pairs N := by
    obtain ⟨a,b⟩ := bounds hx
    obtain ⟨_, hp, hq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hq,
      by rw [show N-(N-x)=x by omega]; exact hp⟩
  have hX (x : ℕ) (hx : x ∈ pairs N) : X N (N-x) = 1 - X N x := by
    have h := bounds hx
    rw [X, X, Nat.cast_sub (by omega), sub_div, div_self hn.ne']
  have he : energy (pairs N) (X N) = ordinary N := by
    simp only [energy, ordinary, ne_eq, hi.eq_iff]
  rw [reflect _ _ (fun x => N-x) hi.injOn hj hX, he]
  rfl

lemma correction_entry {N x : ℕ} (hx : x ∈ pairs N) :
    |log (|2 * X N x - 1|)| ≤ log N := by
  obtain ⟨ha,hb⟩ := bounds hx
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0 ≤ log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  by_cases he : 2*x=N
  · have he' : 2 * (x : ℝ) = N := by exact_mod_cast he
    rw [X, ← mul_div_assoc, he', div_self hn.ne', sub_self, abs_zero, Real.log_zero, abs_zero]
    exact hl
  have h1 : 1 ≤ |2*(x:ℝ)-N| := by
    rcases lt_or_gt_of_ne he with h|h
    · have hh : 2*(x:ℝ)+1 ≤ N := by exact_mod_cast (show 2*x+1 ≤ N by omega)
      exact le_trans (by linarith : (1 : ℝ) ≤ -(2*(x:ℝ)-N)) (neg_le_abs _)
    · have hh : (N:ℝ)+1 ≤ 2*x := by exact_mod_cast (show N+1 ≤ 2*x by omega)
      exact le_trans (by linarith : (1 : ℝ) ≤ 2*(x:ℝ)-N) (le_abs_self _)
  have h2 : |2*(x:ℝ)-N| ≤ N := by
    have hu : (x:ℝ) ≤ N := by exact_mod_cast (show x ≤ N by omega)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) x], by linarith⟩
  have hpos : 0 < |2*(x:ℝ)-N| := zero_lt_one.trans_le h1
  have ht : 2 * X N x - 1 = (2*(x:ℝ)-N)/N := by
    rw [sub_div, div_self hn.ne', X, mul_div_assoc]
  rw [ht, abs_div, abs_of_pos hn, Real.log_div hpos.ne' hn.ne']
  exact abs_le.mpr ⟨by linarith [Real.log_nonneg h1],
    by linarith [Real.log_le_log hpos h2]⟩

theorem correction_bound (N : ℕ) : |correction N| ≤ (pairs N).card * log N := by
  unfold correction
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (s:=pairs N) (fun x hx => correction_entry hx))

/-- The scale of the required parabolic estimate, with a separate mass condition. -/
theorem parabolic (N : ℕ) (hN : 2 ≤ N)
    (hm : log N ^ 2 ≤ ((pairs N).card : ℝ))
    (ho : |ordinary N + 3 * ((pairs N).card : ℝ)^2 / 2| ≤
      4 * ((pairs N).card : ℝ)^2 / log N) :
    |energy (pairs N) (F ∘ X N) + 3 * ((pairs N).card : ℝ)^2| ≤
      10 * ((pairs N).card : ℝ)^2 / log N := by
  let M := ((pairs N).card : ℝ)
  have hl : 0 < log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hc : |correction N| ≤ M^2 / log N := by
    apply (correction_bound N).trans
    rw [le_div_iff₀ hl]
    change M * log N * log N ≤ M^2
    rw [mul_assoc, ← sq, sq M]
    exact mul_le_mul_of_nonneg_left hm (by unfold M; positivity)
  rw [goldbach _ hN]
  rw [mul_div_assoc (4:ℝ)] at ho
  rw [mul_div_assoc (10:ℝ)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  obtain ⟨h₃,h₄⟩ := abs_le.mp ho
  unfold M at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂,h₃], by linarith only [h₁,h₄]⟩

end PairEnergy
