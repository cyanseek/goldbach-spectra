module

public import SpanSums

/-!
# A whole-matrix Gram criterion for the robust span bound

A uniform diagonal lower bound and a single quadratic energy inequality
suffice. The eigenvalue argument also applies to singular Gram matrices.
-/

@[expose] public section
noncomputable section
open Finset Matrix Unitary
open scoped Classical

namespace SpanSums

variable {ι J : Type*}

lemma trace_bound [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.IsHermitian) :
    G.trace ^ 2 ≤ (G.rank:ℝ) * (G*G).trace := by
  have he : (G * G).trace = ∑ i, hG.eigenvalues i ^ 2 := by
    conv_lhs =>
      rw [hG.spectral_theorem, ← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply,
        trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
    simp [pow_two]
  have ht : G.trace = ∑ i, hG.eigenvalues i := by
    simpa using hG.trace_eq_sum_eigenvalues
  let U := univ.filter fun i => hG.eigenvalues i ≠ 0
  have h := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) hG.eigenvalues
  have hu : ∑ i ∈ U, hG.eigenvalues i = ∑ i, hG.eigenvalues i :=
    sum_filter_ne_zero _
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one,hu] at h
  rw [ht, he, hG.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg _))
    (by positivity))

variable [Fintype J]

def mass (v : ι → J → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, v i ⬝ᵥ v i

def energy (v : ι → J → ℝ) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, (v i ⬝ᵥ v j)^2

lemma flat_card (v : ι → J → ℝ) (T : Finset ι) :
    Module.finrank ℝ (flat v T) ≤ T.card := by
  unfold flat
  rw [← coe_image]
  exact (finrank_span_finset_le_card (R:=ℝ) (T.image v)).trans card_image_le

lemma gram_estimate (v : ι → J → ℝ) {S T : Finset ι}
    (h : ∀ i ∈ S, v i ∈ flat v T) :
    mass v S ^ 2 ≤ (T.card:ℝ) * energy v S := by
  let A : Matrix J S ℝ := .of fun j i => v i.1 j
  let G : Matrix S S ℝ := Aᵀ * A
  have hg (i j : S) : G i j = v i.1 ⬝ᵥ v j.1 := rfl
  have hs : G.IsHermitian := by
    ext i j
    simp [hg, dotProduct_comm]
  have hm : G.trace = mass v S := by
    rw [Matrix.trace, mass]
    simp only [diag_apply, hg]
    exact sum_attach S (fun i => v i ⬝ᵥ v i)
  have he : (G*G).trace = energy v S := by
    rw [Matrix.trace, energy]
    simp only [diag_apply, Matrix.mul_apply, hg]
    rw [← sum_attach S (fun i => ∑ j ∈ S, (v i ⬝ᵥ v j)^2)]
    apply sum_congr rfl
    intro i _
    rw [← sum_attach S (fun j => (v i.1 ⬝ᵥ v j)^2)]
    apply sum_congr rfl
    intro j _
    rw [pow_two, dotProduct_comm (v j.1)]
  have hr : G.rank ≤ T.card := by
    rw [show G = Aᵀ * A from rfl, rank_transpose_mul_self, rank_eq_finrank_span_cols]
    have hi : Submodule.span ℝ (Set.range A.col) ≤ flat v T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i.1 i.2
    exact (Submodule.finrank_mono hi).trans (flat_card v T)
  have hm' := trace_bound hs
  rw [hm, he] at hm'
  exact hm'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr)
    (by unfold energy; positivity))

lemma energy_mono (v : ι → J → ℝ) {S T : Finset ι} (h : T ⊆ S) :
    energy v T ≤ energy v S := by
  unfold energy
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

/-- A single Gram energy test certifies the span premise for all T. -/
theorem robust_span (v : ι → J → ℝ) {S : Finset ι} {b c : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hdiag : ∀ i ∈ S, d ≤ v i ⬝ᵥ v i)
    (he : (b:ℝ) * energy v S < (((c:ℝ)+1) * d)^2) :
    ∀ T : Finset ι, T.card < b → (S.filter fun i => v i ∈ flat v T).card ≤ c := by
  intro T hT
  let U := S.filter fun i => v i ∈ flat v T
  change U.card ≤ c
  by_contra! h
  have hi : U ⊆ S := filter_subset _ _
  have hm : ((c:ℝ)+1)*d ≤ mass v U := by
    calc
      _ ≤ (U.card:ℝ)*d := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd
      _ = ∑ _i ∈ U, d := by simp
      _ ≤ _ := sum_le_sum fun i h' => hdiag i (hi h')
  have h₁ := gram_estimate (T:=T) (S:=U) v (fun _ hu => (mem_filter.mp hu).2)
  have h₂ : (T.card:ℝ) * energy v U ≤ (b:ℝ) * energy v S :=
    mul_le_mul (by exact_mod_cast hT.le) (energy_mono v hi)
      (by unfold energy; positivity) (by positivity)
  exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity) hm 2).trans (h₁.trans h₂))) he

end SpanSums
