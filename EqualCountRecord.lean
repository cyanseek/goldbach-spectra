module

public import RecordWindow

/-!
# An interval where every integer with the primorial prime count is a record

A candidate of cost at most h² lifts to a record of cost at most 4 h².
At most 7 h + 1 primes occur in the union of the two sets of changes.
A polynomial of degree at most 7 h detects any differing prime.
-/

@[expose] public section
noncomputable section
open Finset Polynomial RecordMoments
open scoped Classical

namespace RecordWindow

variable {Y n u h k : ℕ}

lemma changes_budget (hn : cost Y (changes Y n) ≤ (h:ℝ)^2)
    (hu : cost Y (changes Y u) ≤ 4*(h:ℝ)^2) :
    cost Y (changes Y n ∪ changes Y u) ≤ 5*(h:ℝ)^2 := by
  have ha : 0 ≤ cost Y (changes Y n ∩ changes Y u) := by unfold cost; positivity
  have hb : cost Y (changes Y n ∪ changes Y u) + cost Y (changes Y n ∩ changes Y u) =
      cost Y (changes Y n) + cost Y (changes Y u) := sum_union_inter
  linarith

lemma few_changes {S : Finset ℕ} (hh : 0 < h)
    (hs : cost Y S ≤ 5*(h:ℝ)^2) : S.card ≤ 7*h+1 := by
  let A := S.filter fun p => |(offset Y p:ℝ)| ≤ (h:ℝ)
  have hi : A ⊆ Icc (Y-h) (Y+h) := by
    intro p hp
    have hpp : |(offset Y p:ℝ)| ≤ (h:ℝ) := (mem_filter.mp hp).2
    unfold offset at hpp
    have hp' : |(Y:ℤ)-p| ≤ (h:ℤ) := by exact_mod_cast hpp
    rw [abs_le] at hp'
    exact mem_Icc.mpr (by omega)
  have ha : A.card ≤ 2*h+1 := (card_le_card hi).trans (by rw [Nat.card_Icc]; omega)
  have hb : (((S \ A).card:ℝ) * h) ≤ 5*(h:ℝ)^2 := by
    calc
      _ = ∑ _p ∈ S \ A, (h:ℝ) := by simp
      _ ≤ cost Y (S \ A) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
        exact (not_le.mp (fun h' => h₂ (mem_filter.mpr ⟨h₁,h'⟩))).le
      _ ≤ cost Y S := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := hs
  have hp₀ : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hc : (S \ A).card ≤ 5*h := by
    exact_mod_cast (le_of_mul_le_mul_right
      (show ((S \ A).card:ℝ) * h ≤ 5*(h:ℝ) * h by nlinarith) hp₀)
  have := card_sdiff_add_card_eq_card (show A ⊆ S from filter_subset _ _)
  omega

lemma supported {a : ℕ} (Y : ℕ) (ha : a ∈ n.primeFactors \ u.primeFactors) :
    a ∈ changes Y n ∪ changes Y u := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
  simp only [changes, mem_union, mem_sdiff]
  tauto

lemma rigid (hc : n.primeFactors.card = u.primeFactors.card)
    (hs : (changes Y n ∪ changes Y u).card ≤ k+1)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      moment Y (changes Y n) j = moment Y (changes Y u) j) :
    n.primeFactors = u.primeFactors := by
  apply eq_of_subset_of_card_le _ hc.ge
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  have hmem := supported (n:=n) (u:=u) Y (mem_sdiff.mpr ⟨ha,ha'⟩)
  let D := (changes Y n ∪ changes Y u).erase a
  have hd : D.card ≤ k := by
    unfold D
    have := card_erase_add_one hmem
    omega
  let f : ℤ[X] := ∏ p ∈ D, (X - C (p:ℤ))
  have hf : f.natDegree ≤ k := by
    unfold f
    apply le_trans (natDegree_prod_le ..)
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    exact hd
  have he := RecordResidues.sum_eval hc (raw_power_sums hc hm) hf
  have he' :
      (∑ p ∈ n.primeFactors \ u.primeFactors, eval (p:ℤ) f) =
      ∑ p ∈ u.primeFactors \ n.primeFactors, eval (p:ℤ) f := by
    apply sub_eq_zero.mp
    rw [sum_sdiff_sub_sum_sdiff, he, sub_self]
  have hz (p : ℕ) (hp : p ∈ D) : eval (p:ℤ) f = 0 := by
    unfold f
    rw [eval_prod]
    exact prod_eq_zero hp (by simp)
  have hnz : eval (a:ℤ) f ≠ 0 := by
    unfold f
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro p hp
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (by exact_mod_cast (mem_erase.mp hp).1.symm)
  apply hnz
  rw [sum_eq_single_of_mem a (mem_sdiff.mpr ⟨ha,ha'⟩)] at he'
  · rw [he']
    apply sum_eq_zero
    intro p hp
    have hpa : p ≠ a := fun h => (mem_sdiff.mp hp).2 (h.symm ▸ ha)
    exact hz p (mem_erase.mpr ⟨hpa, by
      rw [union_comm]
      exact supported Y hp⟩)
  · intro p hp hpa
    exact hz p (mem_erase.mpr ⟨hpa,supported Y hp⟩)

/-- A squarefree integer with the primorial prime count and displacement
at most h² is already a genuine record under an explicit size inequality. -/
theorem small_cost_record (hh : 0 < h)
    (hz : 4*(4*h^2)^(7*h+1)+1 < Y)
    (hf : Squarefree n) (hc : n.primeFactors.card = Y.primesLE.card)
    (hw : cost Y (changes Y n) ≤ (h:ℝ)^2) :
    isRecord n := by
  have hb : (4:ℝ) ≤ 4*(h:ℝ)^2 := by
    have : (1:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith
  have hy : 4*(4*(h:ℝ)^2)^(7*h+1) < (Y:ℝ)-1 := by
    rw [lt_sub_iff_add_lt]
    exact_mod_cast hz
  obtain ⟨u,_,_,hr,hf',hc',hw',hm⟩ := near_record (show 1 ≤ 7*h by omega) hf hc
    (show cost Y (changes Y n) ≤ 4*(h:ℝ)^2/4 by linarith) hb hy
  have hcard := few_changes hh (changes_budget hw hw')
  have he := rigid (hc.trans hc'.symm) hcard hm
  have heq : n = u := by
    rw [← Nat.prod_primeFactors_of_squarefree hf,
      ← Nat.prod_primeFactors_of_squarefree hf', he]
  exact heq.symm ▸ hr

/-- No squarefree, analytic, density or competitor hypotheses. -/
theorem equal_count_record (hh : 0 < h)
    (hz : 4*(4*h^2)^(7*h+1)+1 < Y)
    (hn : primorial Y ≤ n)
    (hc : n.primeFactors.card = Y.primesLE.card)
    (hw : Y*n ≤ (Y + h^2) * primorial Y) :
    isRecord n := by
  have hy : 0 < Y := by omega
  have hs : h^2 < Y := by
    have hh' : 1 ≤ 4*h^2 := Nat.succ_le_of_lt (by positivity)
    have hle := pow_le_pow_right₀ hh' (show 1 ≤ 7*h+1 by omega)
    rw [pow_one] at hle
    omega
  have hu : n < 2 * primorial Y := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Y)
    rw [← mul_assoc]
    exact hw.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (primorial_pos Y))
  have hp : n ∈ candidates Y (h^2) :=
    mem_filter.mpr ⟨mem_range.mpr hu,hn,hc,hw⟩
  obtain ⟨hf,hcost⟩ := budget hy hp
  rw [Nat.cast_pow] at hcost
  exact small_cost_record hh hz hf hc hcost

end RecordWindow
