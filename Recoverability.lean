module

public import Mathlib

/-!
# What does a family of observations determine?

Exact factorization through observations, the polarization criterion,
and a sharp finite dual certificate for bounded observation noise.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Recoverability

def Reads {X Y Z : Type*} (a : X → Y) (c : X → Z) : Prop :=
  ∃ decode : Y → Z, ∀ x, decode (a x) = c x

theorem fibres {X Y Z : Type*} [Nonempty Z] (a : X → Y) (c : X → Z) :
    Reads a c ↔ ∀ x x', a x = a x' → c x = c x' := by
  constructor
  · rintro ⟨d,h⟩ x y he
    rw [← h x,← h y,he]
  · intro h
    refine ⟨fun y => if hy : ∃ x, a x = y then c hy.choose else Classical.arbitrary Z,?_⟩
    intro x
    have hx : ∃ z, a z = a x := ⟨x,rfl⟩
    simp only [dite_eq_left hx]
    exact h _ _ hx.choose_spec

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

theorem linear (a : V →ₗ[ℝ] W) (c : V →ₗ[ℝ] ℝ) :
    Reads a c ↔ LinearMap.ker a ≤ LinearMap.ker c := by
  rw [fibres]
  constructor
  · intro h v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simpa using h v 0 (by simpa using hv)
  · intro h v w he
    exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp (h (show v-w ∈ LinearMap.ker a by simp [he])))

theorem quadratic (a : V →ₗ[ℝ] W) (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, b x y = b y x) :
    Reads a (fun x => b x x) ↔ LinearMap.ker a ≤ LinearMap.ker b := by
  rw [fibres]
  constructor
  · intro h v hv
    have hz : a v = 0 := hv
    have h₀ : b v v = 0 := by simpa using h v 0 (by simp [hz])
    rw [LinearMap.mem_ker]
    ext w
    have he := h (v+w) w (by simp [hz])
    simp only [map_add, LinearMap.add_apply, h₀, hs w v] at he
    simp only [LinearMap.zero_apply]
    linarith
  · intro h v w he
    have hb : b v = b w := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp (h (show v-w ∈ LinearMap.ker a by simp [he])))
    calc
      b v v = b w v := by rw [hb]
      _ = b v w := hs _ _
      _ = b w w := by rw [hb]

theorem dimension (a : V →ₗ[ℝ] W) (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ x y, b x y = b y x) (hb : Function.Injective b)
    [Module.Finite ℝ W] (hr : Reads a (fun x => b x x)) :
    Module.finrank ℝ V ≤ Module.finrank ℝ W := by
  have h := (quadratic a b hs).mp hr
  apply LinearMap.finrank_le_finrank_of_injective (f:=a)
  intro x y he
  apply hb
  exact sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp (h (show x-y ∈ LinearMap.ker a by simp [he])))

theorem two_point {a b y e : ℝ} (h : 2*e ≤ |a-b|) :
    e ≤ |y-a| ∨ e ≤ |y-b| := by
  by_contra! h'
  have ht := abs_sub_le a y b
  rw [abs_sub_comm a y] at ht
  linarith

variable {ι : Type*} [Fintype ι]

theorem linear_upper {w x y : ι → ℝ} {δ : ℝ} (h : ∀ i, |x i - y i| ≤ δ) :
    |(∑ i, w i*x i) - ∑ i, w i*y i| ≤ δ * ∑ i, |w i| := by
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,mul_comm δ]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

omit [Fintype ι] in
theorem symmetric_lower {X : Type*} (a : X → ι → ℝ) (c : X → ℝ)
    (d : (ι → ℝ) → ℝ) {x y : X} {e δ : ℝ}
    (ha : ∀ i, |a x i - a y i| ≤ 2*δ) (hc : 2*e ≤ |c x - c y|) :
    ∃ z : X, ∃ obs : ι → ℝ, (∀ i, |obs i - a z i| ≤ δ) ∧ e ≤ |d obs - c z| := by
  let m (i : ι) := (a x i + a y i) / 2
  rcases two_point (y:=d m) hc with hx|hy
  · refine ⟨x,m,fun i => ?_,hx⟩
    unfold m
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ha i)]
  · refine ⟨y,m,fun i => ?_,hy⟩
    unfold m
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ha i)]

end Recoverability
