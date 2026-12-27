module

public import Holes
public import RecordCost

/-! # When a single omitted prime maximizes a record at fixed displacement -/

@[expose] public section
noncomputable section
open Finset RecordMoments
open scoped Classical

namespace SquareWindow

variable {Y u v p n : ℕ}

lemma inverse_cost (hf : Squarefree u)
    (hc : u.primeFactors.card = Y.primesLE.card) :
    1 - (primorial Y:ℝ)/u ≤ cost Y (changes Y u)/((Y:ℝ)+1) := by
  let V := (Y:ℝ)+1
  let g (p : ℕ) := if Y < p then V/p else (p:ℝ)/V
  let f (p : ℕ) := V/(p:ℝ)
  let T := Y.primesLE
  let S := u.primeFactors
  let I := S ∩ T
  have hV : 0 < V := by unfold V; positivity
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have he : ∏ p ∈ S \ T, g p = ∏ p ∈ S \ T, f p :=
    prod_congr rfl fun _ hp => ite_eq_left (extra_data hp).1
  have hm : (∏ p ∈ T \ S, g p) * (∏ p ∈ T \ S, f p) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have ht := (mem_sdiff.mp hp).1
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE ht).pos
    unfold g f
    rw [ite_eq_right (not_lt.mpr (Nat.le_of_mem_primesLE ht))]
    field_simp
  have hh : (∏ p ∈ changes Y u, g p) * (∏ p ∈ T, f p) = ∏ p ∈ S, f p := by
    rw [changes, prod_union hd,
      ← prod_sdiff (show I ⊆ T from inter_subset_right),
      ← prod_sdiff (show I ⊆ S from inter_subset_left)]
    change (∏ p ∈ S \ T, g p) * (∏ p ∈ T \ S, g p) *
      ((∏ p ∈ T \ (S ∩ T), f p) * ∏ p ∈ I, f p) =
      (∏ p ∈ S \ (S ∩ T), f p) * ∏ p ∈ I, f p
    rw [sdiff_inter_self_right, sdiff_inter_self_left, he, ← mul_assoc,
      mul_assoc (∏ p ∈ S \ T, f p), hm, mul_one]
  have hu : (0:ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf.ne_zero)
  have hp : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have heq : ∏ p ∈ changes Y u, g p = (primorial Y:ℝ)/u := by
    unfold f T S at hh
    rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, hc,
      ← Nat.cast_prod, ← Nat.cast_prod, ← primorial_eq_prod_primesLE,
      Nat.prod_primeFactors_of_squarefree hf] at hh
    have hr : (0:ℝ) < V^Y.primesLE.card := by positivity
    apply (eq_div_iff hu.ne').mpr
    apply mul_right_cancel₀ hr.ne'
    field_simp at hh
    nlinarith
  let a (p : ℕ) := 1 - g p
  have ha (p : ℕ) (hh' : p ∈ changes Y u) :
      (0 ≤ a p ∧ a p ≤ 1) ∧ a p ≤ (|(offset Y p:ℝ)| - sign Y p)/V := by
    unfold a g offset sign
    push_cast
    rcases mem_union.mp hh' with h₁|h₂
    · have hlt := (extra_data h₁).1
      have hr : V ≤ p := by unfold V; exact_mod_cast hlt
      have hp₀ := hV.trans_le hr
      have hv : (Y:ℝ) < p := by exact_mod_cast hlt
      rw [ite_eq_left hlt, ite_eq_left hlt, abs_of_neg (sub_neg.mpr hv)]
      refine ⟨⟨sub_nonneg.mpr ((div_le_one hp₀).mpr hr), by linarith [div_pos hV hp₀]⟩,?_⟩
      rw [show -((Y:ℝ)-p)-1 = (p:ℝ)-V by unfold V; ring]
      field_simp
      nlinarith [sq_nonneg ((p:ℝ)-V)]
    · have h₁ := Nat.le_of_mem_primesLE (mem_sdiff.mp h₂).1
      have hr : (p:ℝ) ≤ Y := by exact_mod_cast h₁
      have hl := not_lt.mpr h₁
      rw [ite_eq_right hl,ite_eq_right hl,abs_of_nonneg (sub_nonneg.mpr hr)]
      refine ⟨⟨sub_nonneg.mpr ((div_le_one hV).mpr (by unfold V; linarith)),
        by linarith [div_nonneg (Nat.cast_nonneg p) hV.le]⟩,?_⟩
      field_simp
      unfold V
      linarith
  have hgap := RecordCost.prod_gap (a := a) (s := changes Y u) fun i hi => (ha i hi).1
  have hsum := sum_le_sum (s:=changes Y u) fun i hi => (ha i hi).2
  have hsign := signed_sum Y u (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, hc, sub_self] at hsign
  conv_rhs at hsum => rw [← sum_div,sum_sub_distrib,hsign,sub_zero]
  simp only [a, sub_sub_cancel, heq] at hgap
  exact hgap.trans hsum



lemma exchange_product (hp : p.Prime) (hv : v.Prime) (hlt : p < v)
    (hs : n.primeFactors = v.primesLE \ {p}) (f : ℕ → ℕ) :
    f p * (∏ q ∈ n.primeFactors, f q) =
      f v * (∏ q ∈ (v-1).primesLE, f q) := by
  have h : (v-1).primesLE = v.primesLE.erase v := by
    ext q
    simp only [mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨h,hp'⟩; exact ⟨by omega,by omega,hp'⟩
    · rintro ⟨h,k,hp'⟩; exact ⟨by omega,hp'⟩
  rw [hs, sdiff_singleton_eq_erase, h,
    mul_prod_erase _ _ (Nat.mem_primesLE.mpr ⟨hlt.le,hp⟩),
    mul_prod_erase _ _ (Nat.mem_primesLE.mpr ⟨le_rfl,hv⟩)]

lemma exchange_data (hp : p.Prime) (hv : v.Prime) (hlt : p < v)
    (hn : Squarefree n) (hs : n.primeFactors = v.primesLE \ {p}) :
    (p:ℝ) * n = (v:ℝ) * primorial (v-1) ∧
    ((p:ℝ)-1) * n.totient = ((v:ℝ)-1) * (primorial (v-1)).totient := by
  have h := exchange_product hp hv hlt hs fun q => q
  have g := exchange_product hp hv hlt hs fun q => q-1
  rw [Nat.prod_primeFactors_of_squarefree hn, ← primorial_eq_prod_primesLE] at h
  rw [squarefree_totient hn, ← primeFactors_primorial, ← reduced, reduced_primorial] at g
  constructor
  · exact_mod_cast h
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le, ← Nat.cast_sub hv.one_lt.le]
    exact_mod_cast g


lemma cost_even (hc : u.primeFactors.card = Y.primesLE.card)
    (h : cost Y (changes Y u) < (Y:ℝ)-2) :
    ∃ k : ℤ, cost Y (changes Y u) = 2*k := by
  have he (p : ℕ) (hp : p ∈ changes Y u) : p = 2 * (p/2) + 1 := by
    have hpr : p.Prime := by
      rcases mem_union.mp hp with h₁|h₂
      · exact (extra_data h₁).2
      · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp h₂).1
    rcases hpr.eq_two_or_odd with he|he
    · subst p
      have hle : |(offset Y 2:ℝ)| ≤ cost Y (changes Y u) :=
        single_le_sum (f := fun p => |(offset Y p:ℝ)|) (fun _ _ => abs_nonneg _) hp
      have hl := (le_abs_self _).trans hle
      unfold offset at hl
      push_cast at hl
      linarith
    · omega
  have hsign := signed_sum Y u (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, hc, sub_self] at hsign
  refine ⟨∑ p ∈ changes Y u, sign Y p * ((p/2:ℕ):ℤ),?_⟩
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  nth_rw 1 [← add_zero (2 * _), ← zero_mul (1-(Y:ℝ)), ← hsign]
  rw [mul_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hh : (p:ℝ) = 2*(↑(p/2:ℕ):ℝ)+1 := by exact_mod_cast he p hp
  unfold offset sign
  push_cast
  by_cases hlt : Y < p
  · have hr : (Y:ℝ) < p := by exact_mod_cast hlt
    rw [ite_eq_left hlt,abs_of_neg (sub_neg.mpr hr)]
    linarith
  · have hr : (p:ℝ) ≤ Y := by exact_mod_cast le_of_not_gt hlt
    rw [ite_eq_right hlt,abs_of_nonneg (sub_nonneg.mpr hr)]
    linarith

lemma single (hp : p.Prime) (hv : v.Prime) (hlt : p < v) (hp₀ : 5 ≤ p)
    (hn : Squarefree n) (hs : n.primeFactors = v.primesLE \ {p})
    (hd : (v-p)^2 < 2*(p-1)) : isRecord n := by
  have hnp : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hy : 3 ≤ v-1 := by omega
  have hy' : ((v-1:ℕ):ℝ) = (v:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp₀
  have hv' : (p:ℝ) < v := by exact_mod_cast hlt
  have hp₁ : 0 < (p:ℝ)-1 := by linarith
  have hv₁ : 0 < (v:ℝ)-1 := by linarith
  have hp₂ : (0:ℝ) < p := by linarith
  have hv₂ : (0:ℝ) < v := by linarith
  have ho : ((v:ℝ)-p)^2 < 2*((p:ℝ)-1) := by
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast hd
  have hsml : (v:ℝ) < 2*p := by nlinarith [sq_nonneg ((v:ℝ)-p-1)]
  let B := ((v:ℝ)-1)*((v:ℝ)-p)/((p:ℝ)-1)
  have hB : B < (v:ℝ)-p+2 := by
    unfold B
    rw [div_lt_iff₀ hp₁]
    nlinarith
  obtain ⟨he,hφ⟩ := exchange_data hp hv hlt hn hs
  have hφ' : (n.totient:ℝ) = ((v:ℝ)-1)*(primorial (v-1)).totient / ((p:ℝ)-1) :=
    (eq_div_iff hp₁.ne').mpr (by rw [mul_comm,hφ])
  have hn' : (n:ℝ) = (v:ℝ)*primorial (v-1)/p :=
    (eq_div_iff hp₂.ne').mpr (by rw [mul_comm,he])
  have hφle : (n.totient:ℝ) ≤ (1 + B/((v-1:ℕ):ℝ)) * (primorial (v-1)).totient := by
    rw [hy',hφ']
    unfold B
    apply le_of_eq
    field_simp
    ring
  have hP : (0:ℝ) < primorial (v-1) := Nat.cast_pos.mpr (primorial_pos _)
  have hQ : (0:ℝ) < (primorial (v-1)).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _))
  have hρ : density n * localFactor (v-1) < density (primorial (v-1)) := by
    unfold density localFactor
    rw [hy',hφ',hn']
    field_simp
    nlinarith
  refine ⟨hnp, fun u hu => lt_of_not_ge fun huf => ?_⟩
  obtain ⟨_,hc,hf,huB⟩ := competitor hy (show B < ((v-1:ℕ):ℝ) by rw [hy']; linarith)
    hnp hφle hρ hu.le huf
  obtain ⟨k,hk⟩ := cost_even hc (by rw [hy']; linarith)
  have hd' : v-p = 2*((v/2)-(p/2)) := by
    have := hv.eq_two_or_odd
    have := hp.eq_two_or_odd
    omega
  have hd'' : (v:ℝ)-p = 2*(((v/2)-(p/2):ℕ):ℝ) := by
    rw [← Nat.cast_sub hlt.le]; exact_mod_cast hd'
  have hk' : k < (↑((v/2)-(p/2):ℕ):ℤ)+1 := by
    have : (k:ℝ) < (↑((v/2)-(p/2):ℕ):ℝ)+1 := by linarith
    exact_mod_cast this
  have hk'' : (k:ℝ) ≤ (↑((v/2)-(p/2):ℕ):ℝ) := by
    exact_mod_cast (show k ≤ (↑((v/2)-(p/2):ℕ):ℤ) by omega)
  have hec : cost (v-1) (changes (v-1) u) ≤ (v:ℝ)-p := by linarith
  have hi := inverse_cost hf hc
  rw [hy',sub_add_cancel] at hi
  have hu₀ : (0:ℝ) < u := Nat.cast_pos.mpr (hnp.trans hu)
  have hle := hi.trans (div_le_div_of_nonneg_right hec hv₂.le)
  field_simp at hle
  have htt : (n:ℝ) < u := by exact_mod_cast hu
  nlinarith [mul_lt_mul_of_pos_left htt hp₂]

/-- Every prime omission in the indicated square window works.
The distance is measured between the omitted and largest prime. -/
theorem one_hole (hp : p.Prime) (hv : v.Prime) (hlt : p < v) (hp₀ : 5 ≤ p)
    (hd : (v-p)^2 < 2*(p-1)) : isRecord (primorial v / p) := by
  let l : Unit → ℕ := fun _ => p
  let r : Unit → ℕ := fun _ => v
  have h : RecordPairs.Pairs (v-1) l r {()} := by
    refine ⟨fun _ _ => Nat.mem_primesLE.mpr ⟨?_,hp⟩,
      fun _ _ => ⟨?_,hv⟩, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    · unfold l; omega
    · unfold r; omega
  have he := Holes.exchanged hp hv hlt
  rw [← he.1]
  exact single hp hv hlt hp₀ h.squarefree (h.support_eq.trans he.2) hd

end SquareWindow
