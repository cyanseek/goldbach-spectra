module

public import RecordPairs

/-! # A primorial with several prescribed omissions

A polynomial of degree 2|H|+1 separates the full support from all other
primes, regardless of how many prime factors a competing integer changes.
-/

@[expose] public section
noncomputable section
open Finset Polynomial RecordMoments RecordPairs
open scoped Classical

namespace Holes

def separator (v : ℕ) (H : Finset ℕ) : ℤ[X] :=
  (C ((v:ℤ)+1) - X) * (∏ p ∈ H, (X - C (p:ℤ)))^2

lemma degree_le (v : ℕ) (H : Finset ℕ) :
    (separator v H).natDegree ≤ 2*H.card + 1 := by
  have hb : (∏ p ∈ H, (X - C (p:ℤ))).natDegree ≤ H.card := by
    apply le_trans (natDegree_prod_le ..)
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, le_refl]
  unfold separator
  apply le_trans (natDegree_mul_le ..)
  rw [← neg_sub X, natDegree_neg, natDegree_X_sub_C, natDegree_pow]
  omega

variable {v n u p Y : ℕ} {H : Finset ℕ}

lemma inside (h : p ∈ v.primesLE \ H) :
    0 < eval (p:ℤ) (separator v H) := by
  obtain ⟨hl,hh⟩ := mem_sdiff.mp h
  have hle := Nat.le_of_mem_primesLE hl
  unfold separator
  rw [eval_mul,eval_sub,eval_C,eval_X,eval_pow,eval_prod]
  refine mul_pos (by omega) (sq_pos_of_ne_zero (prod_ne_zero_iff.mpr ?_))
  intro q hq
  have hpq : p ≠ q := by rintro rfl; exact hh hq
  simp only [eval_sub,eval_X,eval_C]
  omega

lemma outside (hp : p.Prime) (h : p ∉ v.primesLE \ H) :
    eval (p:ℤ) (separator v H) ≤ 0 := by
  unfold separator
  rw [eval_mul,eval_sub,eval_C,eval_X,eval_pow,eval_prod]
  by_cases hh : p ∈ H
  · rw [prod_eq_zero hh (by simp)]
    simp
  · have hv : v < p := Nat.lt_of_not_ge
      (fun hl => h (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hl,hp⟩,hh⟩))
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)

lemma determine (hs : n.primeFactors = v.primesLE \ H)
    (hc : n.primeFactors.card = u.primeFactors.card)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ 2*H.card+1 →
      moment Y (changes Y n) j = moment Y (changes Y u) j) :
    n.primeFactors = u.primeFactors := by
  have he := RecordResidues.sum_eval hc (raw_power_sums hc hm) (degree_le v H)
  have he' :
      (∑ p ∈ n.primeFactors \ u.primeFactors, eval (p:ℤ) (separator v H)) =
      ∑ p ∈ u.primeFactors \ n.primeFactors, eval (p:ℤ) (separator v H) := by
    apply sub_eq_zero.mp
    rw [sum_sdiff_sub_sum_sdiff, he, sub_self]
  apply eq_of_subset_of_card_le _ hc.ge
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn
  have hpos : 0 < ∑ p ∈ n.primeFactors \ u.primeFactors, eval (p:ℤ) (separator v H) := by
    refine sum_pos (fun p hp => inside ?_) ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
    rw [← hs]
    exact (mem_sdiff.mp hp).1
  rw [he'] at hpos
  apply (not_le_of_gt hpos)
  apply sum_nonpos
  intro p hp
  exact outside (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
    (by rw [← hs]; exact (mem_sdiff.mp hp).2)

theorem many_holes {B : ℝ} (hs : n.primeFactors = v.primesLE \ H)
    (hf : Squarefree n) (hc : n.primeFactors.card = Y.primesLE.card)
    (hw : cost Y (changes Y n) ≤ B/4) (hb : 4 ≤ B)
    (hz : 4*B^(2*H.card+2) < (Y:ℝ)-1) : isRecord n := by
  obtain ⟨w,_,_,hr,hf',hc',_,hm⟩ :=
    near_record (show 1 ≤ 2*H.card+1 by omega) hf hc hw hb hz
  have he := determine hs (hc.trans hc'.symm) hm
  have heq : n = w := by
    rw [← Nat.prod_primeFactors_of_squarefree hf,
      ← Nat.prod_primeFactors_of_squarefree hf', he]
  exact heq.symm ▸ hr


lemma exchanged (hp : p.Prime) (hv : v.Prime) (hlt : p < v) :
    candidate (v-1) (fun _ : Unit => p) (fun _ => v) {()} = primorial v / p ∧
    support (v-1) (fun _ : Unit => p) (fun _ => v) {()} = v.primesLE \ {p} := by
  have hs : support (v-1) (fun _ : Unit => p) (fun _ => v) {()} =
      v.primesLE \ {p} := by
    ext q
    simp only [RecordPairs.support, image_singleton, mem_union, mem_sdiff, Nat.mem_primesLE, mem_singleton]
    by_cases he : q = v
    · subst q
      simp [hv, ne_of_gt hlt]
    · constructor
      · rintro (⟨⟨ha,hb⟩,hc⟩ | hx)
        · exact ⟨⟨by omega,hb⟩,hc⟩
        · exact (he hx).elim
      · rintro ⟨⟨ha,hb⟩,hc⟩
        exact Or.inl ⟨⟨by omega,hb⟩,hc⟩
  refine ⟨?_,hs⟩
  rw [candidate,hs,sdiff_singleton_eq_erase,primorial_eq_prod_primesLE,
    ← mul_prod_erase _ _ (Nat.mem_primesLE.mpr ⟨hlt.le,hp⟩),Nat.mul_div_cancel_left _ hp.pos]

/-- Every omission at distance D from the top prime is allowed as soon
as 1024 D^4 + 2 is smaller than that prime. -/
theorem one_hole (hp : p.Prime) (hv : v.Prime) (hlt : p < v)
    (hz : 1024 * (v-p)^4 + 2 < v) :
    isRecord (primorial v / p) := by
  let l : Unit → ℕ := fun _ => p
  let r : Unit → ℕ := fun _ => v
  have h : Pairs (v-1) l r {()} := by
    refine ⟨fun _ _ => Nat.mem_primesLE.mpr ⟨?_,hp⟩,
      fun _ _ => ⟨?_,hv⟩, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    · unfold l; omega
    · unfold r; omega
  have he := exchanged hp hv hlt
  rw [← he.1]
  refine many_holes (H := {p}) (v := v) (B := 4*((v:ℝ)-p))
    (h.support_eq.trans he.2) h.squarefree h.card_eq ?_ ?_ ?_
  · rw [h.cost_eq,sum_singleton]
    unfold r l
    linarith
  · have : (p:ℝ)+1 ≤ v := by exact_mod_cast hlt
    linarith
  · rw [card_singleton]
    have hh : (1024:ℝ) * ((v:ℝ)-p)^4 + 2 < v := by
      rw [← Nat.cast_sub hlt.le]
      exact_mod_cast hz
    rw [Nat.cast_sub (by omega : 1 ≤ v),Nat.cast_one]
    norm_num
    linarith

end Holes
