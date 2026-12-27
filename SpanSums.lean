module

public import Mathlib

/-!
# Distinct subset sums under a robust span bound

Delete a column outside the current span and project along it.
In every occupied projection fibre a translate adds a new sum.
The resulting recurrence gives a binomial lower bound without
a Fourier estimate or a randomness assumption.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace SpanSums

variable {V W ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma fibre_growth {F G : Finset V} (h : F ⊆ G)
    {x : V} (hx : x ≠ 0) (hadd : ∀ z ∈ F, z+x ∈ G)
    (f : V →ₗ[ℝ] W) (hf : f x = 0) :
    F.card + (F.image f).card ≤ G.card := by
  have hi : F.image f ⊆ (G \ F).image f := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    let s : ℕ → V := fun n => z + n • x
    have hinj : Function.Injective s := by
      intro i j he
      change z + i • x = z + j • x at he
      have he' := add_left_cancel he
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at he'
      exact_mod_cast (smul_left_injective ℝ hx he')
    have hn : ∃ n : ℕ, s n ∉ F := by
      by_contra! hh
      have hi' : (range (F.card + 1)).image s ⊆ F := by
        intro t ht
        obtain ⟨n,_,rfl⟩ := mem_image.mp ht
        exact hh n
      have hb := card_le_card hi'
      rw [card_image_of_injective _ hinj,card_range] at hb
      omega
    have hs : ∃ n : ℕ, s n ∈ F ∧ s (n+1) ∉ F := by
      obtain ⟨m,hm⟩ := hn
      induction m with
      | zero => exact False.elim (hm (by simpa [s] using hz))
      | succ n ih =>
        by_cases h' : s n ∈ F
        · exact ⟨n,h',hm⟩
        · exact ih h'
    obtain ⟨m,hin,hout⟩ := hs
    have hmem : s (m+1) ∈ G := by
      simpa [s, succ_nsmul, add_assoc] using hadd (s m) hin
    exact mem_image.mpr ⟨s (m+1), mem_sdiff.mpr ⟨hmem,hout⟩, by simp [s,hf]⟩
  have hb := (card_le_card hi).trans card_image_le
  rw [card_sdiff_of_subset h] at hb
  have := card_le_card h
  omega

def sums (v : ι → V) (S : Finset ι) : Finset V :=
  S.powerset.image (fun T => ∑ i ∈ T, v i)

def flat (v : ι → V) (A : Finset ι) : Submodule ℝ V :=
  Submodule.span ℝ (v '' (A : Set ι))

def projected (v : ι → V) (S A : Finset ι) : Finset (V ⧸ flat v A) :=
  (sums v S).image (flat v A).mkQ

lemma mem_projected {v : ι → V} {S A : Finset ι} {z : V ⧸ flat v A} :
    z ∈ projected v S A ↔ ∃ T ⊆ S, (flat v A).mkQ (∑ i ∈ T, v i) = z := by
  simp only [projected, sums, image_image, Function.comp_apply, mem_image, mem_powerset]

lemma delete_project (v : ι → V) {S A : Finset ι} {a : ι}
    (ha : a ∈ S) (hva : v a ∉ flat v A) :
    (projected v (S.erase a) A).card + (projected v (S.erase a) (insert a A)).card ≤
      (projected v S A).card := by
  have hi : flat v A ≤ flat v (insert a A) := by
    apply Submodule.span_mono
    apply Set.image_mono
    exact coe_subset.mpr (subset_insert _ _)
  let f := Submodule.mapQ (flat v A) (flat v (insert a A)) LinearMap.id hi
  have hf : (projected v (S.erase a) A).image f = projected v (S.erase a) (insert a A) := by
    rw [projected, projected, image_image]
    rfl
  rw [← hf]
  apply fibre_growth (x := (flat v A).mkQ (v a))
  · intro z hz
    obtain ⟨T,hT,rfl⟩ := mem_projected.mp hz
    exact mem_projected.mpr ⟨T, hT.trans (erase_subset _ _),rfl⟩
  · simpa only [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero] using hva
  · intro z hz
    obtain ⟨T,hT,rfl⟩ := mem_projected.mp hz
    have ht : a ∉ T := fun ht => notMem_erase _ _ (hT ht)
    refine mem_projected.mpr ⟨insert a T, insert_subset ha (hT.trans (erase_subset _ _)), ?_⟩
    rw [sum_insert ht, map_add, add_comm]
  · change (flat v (insert a A)).mkQ (v a) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨a, mem_insert_self _ _, rfl⟩

lemma projected_pos (v : ι → V) (S A : Finset ι) :
    1 ≤ (projected v S A).card := by
  apply card_pos.mpr
  exact ⟨0, mem_projected.mpr ⟨∅, empty_subset _, by simp⟩⟩

theorem choose_aux (v : ι → V) {S A : Finset ι} {b c m n : ℕ}
    (h : ∀ T : Finset ι, T.card < b → (S.filter fun i => v i ∈ flat v T).card ≤ c)
    (hm : m + A.card ≤ b) (hn : n ≤ S.card - c) :
    n.choose m ≤ (projected v S A).card := by
  induction n generalizing S A m with
  | zero =>
    cases m with
    | zero => exact projected_pos v S A
    | succ m => rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  | succ n ih =>
    cases m with
    | zero => exact projected_pos v S A
    | succ m =>
      have he : ∃ a ∈ S, v a ∉ flat v A := by
        by_contra! hh
        have hc := h A (by omega)
        rw [filter_eq_self.mpr hh] at hc
        omega
      obtain ⟨a,ha,hva⟩ := he
      have h' (T : Finset ι) (ht : T.card < b) :
          ((S.erase a).filter fun i => v i ∈ flat v T).card ≤ c :=
        (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (h T ht)
      have hn' : n ≤ (S.erase a).card - c := by
        have := card_erase_add_one ha
        omega
      have hm' : m + (insert a A).card ≤ b := by
        have := card_insert_le a A
        omega
      rw [Nat.choose_succ_succ, add_comm]
      exact (Nat.add_le_add (ih h' hm hn') (ih h' hm' hn')).trans (delete_project v ha hva)

/-- If no span generated by fewer than b columns contains more than c
columns of S, there are at least binom(|S| - c, b) distinct subset sums. -/
theorem choose_bound (v : ι → V) {S : Finset ι} {b c : ℕ}
    (h : ∀ T : Finset ι, T.card < b → (S.filter fun i => v i ∈ flat v T).card ≤ c) :
    (S.card - c).choose b ≤ (sums v S).card := by
  have hb : b + (∅ : Finset ι).card ≤ b := by simp
  exact (choose_aux v h hb (le_refl _)).trans card_image_le

end SpanSums
