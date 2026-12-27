module

public import QuarterZeros
public import OneSample

/-!
# Recovering all ordered prime pairs after reflection

The sector projection and the elementary two by two system are finite.
The analytic input is an approximation to the transform of the two
main terms, up to a common constant and an allowed tail in each row.
-/

@[expose] public section
noncomputable section

open Finset Quarter OneSample
open scoped Classical

namespace Reflected

variable {x y u v A B R T ε : ℝ}

def solve (u v A B : ℝ) := (A-u*B)/(1-u*v)

theorem eliminate (hv : u*v < 1) :
    solve u v A B - x = ((A-(x+u*y))-u*(B-(y+v*x)))/(1-u*v) := by
  have hp : 0 < 1-u*v := by linarith
  unfold solve
  field_simp
  ring

theorem condition (h : u*v < 1) (hA : |A-(x+u*y)| ≤ ε) (hB : |B-(y+v*x)| ≤ ε) :
    |solve u v A B - x| ≤ ((1+|u|)/(1-u*v))*ε := by
  rw [eliminate (y := y) h,abs_div,abs_of_pos (by linarith : 0 < 1-u*v),
    div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by linarith)
  rw [abs_mul,add_mul,one_mul]
  exact add_le_add hA (mul_le_mul_of_nonneg_left hB (abs_nonneg u))

theorem condition_height_eight (hu : |u| ≤ 1/3) (hv : |v| ≤ 1/3) :
    u*v < 1 ∧ (1+|u|)/(1-u*v) ≤ 3/2 := by
  have h : u*v ≤ 1/3* (1/3:ℝ) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  refine ⟨by linarith,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1-u*v)]
  linarith

theorem stable (h : u*v < 1) (hA : |A-(x+u*y)| ≤ ε) (hB : |B-(y+v*x)| ≤ ε)
    (hε : 0 ≤ ε) (hamp : (1+|u|)/(1-u*v) ≤ R) (hR : R*ε < T/4) :
    |solve u v A B - x| < T/4 :=
  ((condition h hA hB).trans (mul_le_mul_of_nonneg_right hamp hε)).trans_lt hR

theorem height_eight_budget (hB : 0 < B) :
    (3:ℝ)/2*(119/880*B+(B/256+B/64)) < 15/64*B ∧ (15:ℝ)/64*B < B/4 :=
  ⟨by linarith,by linarith⟩

theorem positive_translate_budget (hB : 0 < B) :
    (3:ℝ)*(B/32+(B/64+B/64)) < B/4 := by linarith

theorem classify {n : ℕ} (hg : 0 < T) (he : |x-T*mass n| < T/4) :
    3*T/4 < x ↔ n.Prime := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor
  · intro hx
    by_contra hc
    linarith [mul_le_mul_of_nonneg_left (mass_nonprime hc) hg.le]
  · intro hp
    rw [mass_prime hp] at hl
    linarith

variable {m X : ℕ} [NeZero (4*m)] {S : Char m → ℂ}
  {g urow vrow : ℕ → ℝ} {invRow : ℕ → ℕ}

/-- Analytic hypotheses, with no condition imposed at the row of 1. -/
def Input (X : ℕ) (S : Char m → ℂ) (g urow vrow : ℕ → ℝ) (invRow : ℕ → ℕ)
    (B R T ε : ℝ) : Prop :=
  0 < B ∧ 0 ≤ T+ε ∧ R*(T+ε) < B/4 ∧
  ∃ (f : ℕ → ℝ) (c : ℂ),
    4*(∑ χ ∈ sector m, ‖S χ-c-transform f χ‖) ≤ ε*((4*m).totient:ℝ) ∧
    ∀ a ∈ support m, 3 ≤ a → a ≤ X →
    let b := invRow a
    let x := g a * mass a
    let y := g b * mass b
    B ≤ g a ∧ b ∈ support m ∧ 1 < b ∧ urow a*vrow a < 1 ∧
    (1+|urow a|)/(1-urow a*vrow a) ≤ R ∧
    |f a-(x+urow a*y)| ≤ T ∧ |f b-(y+vrow a*x)| ≤ T

def estimate (S : Char m → ℂ) (urow vrow : ℕ → ℝ) (invRow : ℕ → ℕ) (a : ℕ) :=
  solve (urow a) (vrow a) (readout S a).re (readout S (invRow a)).re

def accept (S : Char m → ℂ) (g urow vrow : ℕ → ℝ) (invRow : ℕ → ℕ) (a : ℕ) : Prop :=
  a = 2 ∨ (3 ≤ a ∧ a ∈ support m ∧ 3*g a/4 < estimate S urow vrow invRow a)

lemma combine (h₁ : |x-y| ≤ ε) (h₂ : |y-A| ≤ T) : |x-A| ≤ T+ε := by
  rw [add_comm T]
  exact (abs_sub_le x y A).trans (add_le_add h₁ h₂)

theorem row (h : Input X S g urow vrow invRow B R T ε)
    {a : ℕ} (ha : a ∈ support m) (ha₀ : 3 ≤ a) (haX : a ≤ X) :
    3*g a/4 < estimate S urow vrow invRow a ↔ a.Prime := by
  obtain ⟨hB,hε,hR,f,c,hs,hu⟩ := h
  obtain ⟨hg,hb,hb₀,hv,hamp,ha',hb'⟩ := hu a ha ha₀ haX
  have ea := stable_entry ha f (fun χ => S χ-c) ε hs
  have eb := stable_entry hb f (fun χ => S χ-c) ε hs
  rw [QuarterZeros.offset ha (by omega)] at ea
  rw [QuarterZeros.offset hb hb₀] at eb
  exact classify (hB.trans_le hg)
    (stable hv (combine ea ha') (combine eb hb') hε hamp (by linarith : R*(T+ε)<g a/4))

theorem decision (hp : ∃ e : ℕ, 4*m = 2^e) (hx : X < m)
    (h : Input X S g urow vrow invRow B R T ε) {a : ℕ} (ha : a ≤ X) :
    accept S g urow vrow invRow a ↔ a.Prime := by
  constructor
  · rintro (rfl | ⟨ha₀,hu,ht⟩)
    · exact Nat.prime_two
    exact (row h hu ha₀ ha).mp ht
  intro ha'
  by_cases he : a = 2
  · exact Or.inl he
  have ha₀ := ha'.two_le
  have hu : a ∈ support m := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨ha'.pos,by omega⟩,?_⟩
    obtain ⟨e,hq⟩ := hp
    rw [hq]
    exact (ha'.coprime_iff_not_dvd.mpr fun hd =>
      he ((Nat.prime_two.dvd_iff_eq ha'.ne_one).mp hd).symm).pow_right e
  exact Or.inr ⟨by omega,hu,(row h hu (by omega) ha).mpr ha'⟩

theorem recover_all (hp : ∃ e : ℕ, 4*m = 2^e) (hx : X < m)
    (h : Input X S g urow vrow invRow B R T ε) (N : ℕ) (hN : N ≤ X) :
    ((range (N+1)).filter fun a => accept S g urow vrow invRow a ∧
      accept S g urow vrow invRow (N-a)) =
    ((range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime) := by
  ext a
  simp only [mem_filter,mem_range]
  by_cases ha : a < N+1
  · rw [decision hp hx h (by omega : a ≤ X),decision hp hx h (by omega : N-a ≤ X)]
  simp [ha]

end Reflected
