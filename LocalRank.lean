module

/-
Exact zero order of a Gram determinant after restriction to consecutive characters.
Released under the Apache License, Version 2.0.
-/
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace LocalRank

variable {a m h : ℕ}

/-- A rectangular Vandermonde array, one row per frequency. -/
noncomputable def waves (h : ℕ) (z : Fin a → ℂ) : Matrix (Fin h) (Fin a) ℂ :=
  Matrix.of (fun i j => z j ^ i.val)

theorem waves_rank (h : ℕ) (z : Fin a → ℂ) (hz : Function.Injective z) :
    (waves h z).rank = min h a := by
  have ht : min h a ≤ h := min_le_left _ _
  have ha : min h a ≤ a := min_le_right _ _
  have he : (waves h z).submatrix (Fin.castLE ht) (Fin.castLE ha) =
      (vandermonde (z ∘ Fin.castLE ha))ᵀ := by
    ext i j
    rfl
  have hn : ((waves h z).submatrix (Fin.castLE ht) (Fin.castLE ha)).det ≠ 0 := by
    rw [he, det_transpose, det_vandermonde_ne_zero_iff]
    exact hz.comp (Fin.castLE_injective ha)
  have hlo := rank_submatrix_le (waves h z) (Fin.castLE ht) (Fin.castLE ha)
  rw [rank_of_det_ne_zero hn, Fintype.card_fin] at hlo
  exact le_antisymm (le_min (rank_le_height _) (rank_le_width _)) hlo

/-- Repeated nodes may differ by arbitrary nonzero column multipliers. -/
noncomputable def block (h : ℕ) (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ) :
    Matrix (Fin h) (Fin m) ℂ :=
  ((waves h z).submatrix id π) * diagonal w

theorem block_entry (h : ℕ) (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ)
    (i : Fin h) (j : Fin m) : block h z π w i j = z (π j) ^ i.val * w j := by
  simp [block, waves]

theorem block_rank (h : ℕ) (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ)
    (hz : Function.Injective z) (hp : Function.Surjective π) (hw : ∀ i, w i ≠ 0) :
    (block h z π w).rank = min h a := by
  have hdet : (diagonal w).det ≠ 0 := by
    rw [det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => hw i
  rw [block, rank_mul_eq_left_of_det_ne_zero _ _ hdet, ← waves_rank h z hz]
  obtain ⟨g, hg⟩ := hp.hasRightInverse
  have he : ((waves h z).submatrix id π).submatrix id g = waves h z := by
    ext i j
    simp [hg j]
  have hlo := rank_submatrix_le ((waves h z).submatrix id π) id g
  rw [he] at hlo
  exact le_antisymm (rank_submatrix_le _ _ _) hlo

/-- The characteristic polynomial of -A*A is det(t I + A*A). -/
noncomputable def volume (A : Matrix (Fin h) (Fin m) ℂ) : ℂ[X] :=
  (-(Aᴴ * A)).charpoly

theorem hermitian_order {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hb : B.IsHermitian) :
    B.charpoly.rootMultiplicity 0 = Fintype.card n - B.rank := by
  classical
  rw [← Polynomial.count_roots, hb.roots_charpoly_eq_eigenvalues, Multiset.count_map,
    hb.rank_eq_card_non_zero_eigs]
  have hcard := Fintype.card_subtype_compl (fun i => hb.eigenvalues i ≠ 0)
  rw [← hcard, Fintype.card_subtype]
  have he (r : ℝ) : (0 : ℂ) = RCLike.ofReal r ↔ r = 0 := by rw [eq_comm, RCLike.ofReal_eq_zero]
  simp only [not_not, Function.comp_apply, he]
  rfl

theorem gram_order {rows cols : Type*} [Fintype rows] [Fintype cols] [DecidableEq cols]
    (A : Matrix rows cols ℂ) :
    (-(Aᴴ * A)).charpoly.rootMultiplicity 0 = Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
  have hn : (-(Aᴴ * A)).rank = (Aᴴ * A).rank := by
    simpa only [neg_one_smul] using
      (rank_smul_of_mem_nonZeroDivisors (c := (-1:ℂ)) (Aᴴ * A)
        (mem_nonZeroDivisors_of_ne_zero (by norm_num)))
  rw [hermitian_order _ (isHermitian_conjTranspose_mul_self A).neg,
    hn, rank_conjTranspose_mul_self, Matrix.rank]
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hdim
  omega

theorem volume_order (A : Matrix (Fin h) (Fin m) ℂ) :
    (volume A).rootMultiplicity 0 = m - A.rank := by
  rw [volume, gram_order, Matrix.rank]
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  omega

theorem block_order (h : ℕ) (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ)
    (hz : Function.Injective z) (hp : Function.Surjective π) (hw : ∀ i, w i ≠ 0) :
    (volume (block h z π w)).rootMultiplicity 0 = m - a + (a - h) := by
  rw [volume_order, block_rank _ _ _ _ hz hp hw]
  have hc := Fintype.card_le_of_surjective π hp
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem protected_iff (h : ℕ) (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ)
    (hz : Function.Injective z) (hp : Function.Surjective π) (hw : ∀ i, w i ≠ 0) :
    (volume (block h z π w)).rootMultiplicity 0 = m - a ↔ a ≤ h := by
  rw [block_order _ _ _ _ hz hp hw]
  omega

/-- No h arbitrary functions of the reduced node can have smaller nullity. -/
theorem optimal (z : Fin a → ℂ) (π : Fin m → Fin a) (w : Fin m → ℂ)
    (hz : Function.Injective z) (hp : Function.Surjective π) (hw : ∀ i, w i ≠ 0)
    (A : Matrix (Fin h) (Fin a) ℂ) (v : Fin m → ℂ) :
    (volume (block h z π w)).rootMultiplicity 0 ≤
      (volume ((A.submatrix id π) * diagonal v)).rootMultiplicity 0 := by
  rw [volume_order, volume_order, block_rank _ _ _ _ hz hp hw]
  exact Nat.sub_le_sub_left ((rank_mul_le_left _ _).trans
    ((rank_submatrix_le _ _ _).trans (le_min A.rank_le_height A.rank_le_width))) _

theorem order_product {ι : Type*} (s : Finset ι) (P : ι → ℂ[X]) (hp : ∀ i, P i ≠ 0) :
    (∏ i ∈ s, P i).rootMultiplicity 0 = ∑ i ∈ s, (P i).rootMultiplicity 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hn : (∏ j ∈ s, P j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hp j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
        rootMultiplicity_mul (mul_ne_zero (hp i) hn), ih]

section
variable {ι : Type*} [Fintype ι] {sizes counts : ι → ℕ}
    (z : ∀ i, Fin (sizes i) → ℂ) (π : ∀ i, Fin (counts i) → Fin (sizes i))
    (w : ∀ i, Fin (counts i) → ℂ)
    (hz : ∀ i, Function.Injective (z i)) (hp : ∀ i, Function.Surjective (π i))
    (hw : ∀ i j, w i j ≠ 0)

include hz hp hw in
theorem total_order (h : ℕ) :
    (∏ i, volume (block h (z i) (π i) (w i))).rootMultiplicity 0 =
      (∑ i, (counts i - sizes i)) + ∑ i, (sizes i - h) := by
  have hn (i : ι) : volume (block h (z i) (π i) (w i)) ≠ 0 := by
    unfold volume
    exact (charpoly_monic _).ne_zero
  rw [order_product _ _ hn, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => block_order h _ _ _ (hz i) (hp i) (hw i))

include hz hp hw in
theorem total_protected_iff (h : ℕ) :
    (∏ i, volume (block h (z i) (π i) (w i))).rootMultiplicity 0 =
      (∑ i, (counts i - sizes i)) ↔ ∀ i, sizes i ≤ h := by
  rw [total_order z π w hz hp hw h, Nat.add_eq_left]
  simp [Nat.sub_eq_zero_iff_le]

end

section Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {sizes counts : ι → ℕ}
    (U : Matrix ι ι ℂ) (C : ∀ i, Matrix (Fin h) (Fin (counts i)) ℂ)

/-- Each frequency is mixed across all cosets by the same matrix U.
This includes Fourier evaluation on the quotient. -/
noncomputable def mixed :
    Matrix (Fin h × ι) (Σ i, Fin (counts i)) ℂ :=
  Matrix.of fun k j => U k.2 j.1 * C j.1 k.1 j.2

omit [DecidableEq ι] in
theorem mixed_apply (v : (Σ i, Fin (counts i)) → ℂ) (k : Fin h) (r : ι) :
    (mixed U C *ᵥ v) (k,r) =
    (U *ᵥ (fun i => (C i *ᵥ (fun j => v ⟨i,j⟩)) k)) r := by
  simp only [mulVec_apply, dotProduct, Fintype.sum_sigma, mixed, row, of_apply,
    Finset.mul_sum, mul_assoc]

theorem ker_iff (hu : U.det ≠ 0) (v : (Σ i, Fin (counts i)) → ℂ) :
    v ∈ LinearMap.ker (mixed U C).mulVecLin ↔
      ∀ i, (fun j => v ⟨i,j⟩) ∈ LinearMap.ker (C i).mulVecLin := by
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hv i
    ext k
    have hm : U *ᵥ (fun t => (C t *ᵥ (fun j => v ⟨t,j⟩)) k) = U *ᵥ 0 := by
      funext r
      rw [← mixed_apply, hv, mulVec_zero]
      rfl
    exact congrFun (mulVec_injective_of_det_ne_zero hu hm) i
  · intro hw
    funext ⟨k,r⟩
    rw [mixed_apply]
    simp [hw, show (fun _ : ι => (0:ℂ)) = 0 from rfl]

noncomputable def ker_equiv (hu : U.det ≠ 0) :
    (LinearMap.ker (mixed U C).mulVecLin) ≃ₗ[ℂ] (∀ i, LinearMap.ker (C i).mulVecLin) where
  toFun v i := ⟨(fun j => v.val ⟨i,j⟩), (ker_iff U C hu _).mp v.property i⟩
  invFun w := ⟨(fun j => (w j.1).val j.2), (ker_iff U C hu _).mpr (fun i => (w i).property)⟩
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

theorem mixed_order (hu : U.det ≠ 0) :
    (-( (mixed U C)ᴴ * mixed U C)).charpoly.rootMultiplicity 0 =
      ∑ i, (volume (C i)).rootMultiplicity 0 := by
  rw [gram_order, (ker_equiv U C hu).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [volume, gram_order]

/-- Exact order in the original array, before the invertible change of rows. -/
theorem detector (h : ℕ) (hu : U.det ≠ 0)
    (z : ∀ i, Fin (sizes i) → ℂ) (π : ∀ i, Fin (counts i) → Fin (sizes i))
    (w : ∀ i, Fin (counts i) → ℂ)
    (hz : ∀ i, Function.Injective (z i)) (hp : ∀ i, Function.Surjective (π i))
    (hw : ∀ i j, w i j ≠ 0) :
    let A := mixed U (fun i => block h (z i) (π i) (w i))
    (-(Aᴴ * A)).charpoly.rootMultiplicity 0 =
      (∑ i, (counts i - sizes i)) + ∑ i, (sizes i - h) := by
  dsimp only
  rw [mixed_order _ _ hu, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => block_order h _ _ _ (hz i) (hp i) (hw i))

end Mix

end LocalRank
