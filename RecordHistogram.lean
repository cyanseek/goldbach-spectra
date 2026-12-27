module

public import NearRecord
public import RecordResidues

/-!
# Histogram separation for genuine totient records

A low-displacement squarefree integer with the right prime count can be
lifted to a genuine record without changing the prime-divisor histogram
for *any* of the admissible small moduli. Common prime divisors cancel,
so only the size of the moving part is restricted by the prime power.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace RecordMoments

variable {Y k B n u : ℕ}

lemma support_moment (Y n j : ℕ) :
    moment Y (changes Y n) j =
      (∑ p ∈ n.primeFactors, offset Y p ^ j) - ∑ p ∈ Y.primesLE, offset Y p ^ j := by
  apply Int.cast_injective (α := ℝ)
  simp only [moment, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow]
  exact signed_sum Y n (fun p => (offset Y p:ℝ)^j)

lemma raw_power_sums (hc : n.primeFactors.card = u.primeFactors.card)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      moment Y (changes Y n) j = moment Y (changes Y u) j)
    (j : ℕ) (_hj : 1 ≤ j) (hjk : j ≤ k) :
    ∑ t ∈ n.primeFactors, (t:ℤ)^j = ∑ t ∈ u.primeFactors, (t:ℤ)^j := by
  let f : ℤ[X] := (C (Y:ℤ) - X)^j
  have hf : f.natDegree ≤ k := by
    unfold f
    rw [natDegree_pow, ← neg_sub X, natDegree_neg, natDegree_X_sub_C, mul_one]
    exact hjk
  have he (t : ℕ) : eval (offset Y t) f = (t:ℤ)^j := by
    simp [f,offset]
  simp_rw [← he, eval_eq_sum_range]
  rw [sum_comm, sum_comm (s:=u.primeFactors)]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum, ← mul_sum]
  by_cases hz : i = 0
  · simp [hz, hc]
  · have hi' := mem_range.mp hi
    have h := hm i (by omega) (by omega)
    rw [support_moment, support_moment] at h
    rw [sub_left_inj.mp h]

lemma changed_span (hcost : cost Y (changes Y n) ≤ (B:ℝ)) (t : ℕ)
    (ht : t ∈ changes Y n) : t ∈ Icc (Y-B) (Y+B) := by
  have h : |(offset Y t:ℝ)| ≤ (B:ℝ) :=
    (single_le_sum (f:=fun p => |(offset Y p:ℝ)|) (fun _ _ => abs_nonneg _) ht).trans hcost
  have hi : |(Y:ℤ)-t| ≤ (B:ℤ) := by
    unfold offset at h
    exact_mod_cast h
  rw [abs_le] at hi
  exact mem_Icc.mpr (by omega)

lemma changed_card (hn : cost Y (changes Y n) ≤ (B:ℝ))
    (hu : cost Y (changes Y u) ≤ (B:ℝ)) :
    (n.primeFactors \ u.primeFactors).card ≤ 2*B+1 := by
  have hs : n.primeFactors \ u.primeFactors ⊆ Icc (Y-B) (Y+B) := by
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ht
    by_cases h : t ∈ Y.primesLE
    · exact changed_span hu t (mem_union_right _ (mem_sdiff.mpr ⟨h,hb⟩))
    · exact changed_span hn t (mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩))
  exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)

lemma restore_common {A D : Finset ℕ} (r : ℕ → Prop) [DecidablePred r]
    (h : ((A \ D).filter r).card = ((D \ A).filter r).card) :
    (A.filter r).card = (D.filter r).card := by
  have he := sum_sdiff_sub_sum_sdiff
    (s₂ := A) (s₁ := D) (f := fun t => if r t then (1:ℤ) else 0)
  simp_rw [sum_boole] at he
  rw [h, sub_self] at he
  exact_mod_cast (sub_eq_zero.mp he.symm)

/-- For each admissible p and e record the multiplicity of every residue b.
The index e makes the size and degree constraints explicit. -/
def histogram (k B n p e b : ℕ) : ℕ :=
  if p.Prime ∧ e ≤ p-1 ∧ e*(p-1) ≤ k ∧ 2*B+1 < p^e then
    (n.primeFactors.filter fun t => t ≡ b [MOD p]).card
  else 0

theorem same_histogram (hc : n.primeFactors.card = u.primeFactors.card)
    (hn : cost Y (changes Y n) ≤ (B:ℝ)) (hu : cost Y (changes Y u) ≤ (B:ℝ))
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      moment Y (changes Y n) j = moment Y (changes Y u) j) :
    histogram k B n = histogram k B u := by
  funext p e b
  unfold histogram
  split
  · next h =>
      obtain ⟨hp,he,hd,hs⟩ := h
      apply restore_common
      apply RecordResidues.residue_counts hp he hd (card_sdiff_comm hc)
        ((changed_card hn hu).trans_lt hs)
      intro j hj hjk
      apply sub_eq_zero.mp
      rw [sum_sdiff_sub_sum_sdiff, raw_power_sums hc hm j hj hjk, sub_self]
  · rfl

theorem lift_histogram (hk : 1 ≤ k) (hn : Squarefree n)
    (hcard : n.primeFactors.card = Y.primesLE.card)
    (hs : cost Y (changes Y n) ≤ (B:ℝ)/4)
    (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1) :
    ∃ u : ℕ, n ≤ u ∧ u < 2 * primorial Y ∧ isRecord u ∧
      Squarefree u ∧ u.primeFactors.card = Y.primesLE.card ∧
      cost Y (changes Y u) ≤ (B:ℝ) ∧ histogram k B u = histogram k B n := by
  obtain ⟨u,hu,hy,hr,hf,hc,hw,hm⟩ :=
    near_record hk hn hcard hs (by exact_mod_cast hb) hz
  refine ⟨u,hu,hy,hr,hf,hc,hw,?_⟩
  exact (same_histogram (hcard.trans hc.symm) (hs.trans (by
    linarith [Nat.cast_nonneg (α:=ℝ) B])) hw hm).symm

/-- Distinct admissible prime-factor histograms below the input cost
threshold count genuine records below twice the reference primorial. -/
theorem histogram_lower_bound {S : Finset ℕ}
    (hk : 1 ≤ k) (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1)
    (hs : ∀ n ∈ S, Squarefree n ∧ n.primeFactors.card = Y.primesLE.card ∧
      cost Y (changes Y n) ≤ (B:ℝ)/4) :
    (S.image (histogram k B)).card ≤
      ((range (2 * primorial Y)).filter isRecord).card := by
  apply le_trans _ (card_image_le (f:=histogram k B))
  apply card_le_card
  intro v hv
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  obtain ⟨hf,hc,hw⟩ := hs n hn
  obtain ⟨u,_,hu,hr,_,_,_,he⟩ := lift_histogram hk hf hc hw hb hz
  exact mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hu,hr⟩, he⟩

end RecordMoments
