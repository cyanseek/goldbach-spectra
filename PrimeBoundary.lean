module

public import SquareWindow

/-!
# The two-gap boundary for deleting one prime from a primorial

In the equality case every missing prime must equal the same extremal prime.
-/

@[expose] public section
noncomputable section
open Finset RecordMoments SquareWindow
open scoped Classical

namespace PrimeBoundary

variable {Y l p v n u : ℕ}

lemma shifted_cost (hf : Squarefree u) (hc : u.primeFactors.card = Y.primesLE.card)
    (hl : 1 < l) (hly : l ≤ Y) (hmax : ∀ q ∈ Y.primesLE, q ≤ l) :
    1 + cost Y (changes Y u) / ((l:ℝ)-1) ≤ (u.totient:ℝ) / (primorial Y).totient ∧
    (1 + cost Y (changes Y u) / ((l:ℝ)-1) = (u.totient:ℝ) / (primorial Y).totient →
      ∀ q ∈ Y.primesLE \ u.primeFactors, q = l) := by
  let V := (l:ℝ)-1
  let g (p : ℕ) := if Y < p then ((p-1:ℕ):ℝ)/V else V/((p-1:ℕ):ℝ)
  let f (p : ℕ) := ((p-1:ℕ):ℝ)/V
  let T := Y.primesLE
  let S := u.primeFactors
  let I := S ∩ T
  have hV : 0 < V := sub_pos.mpr (by exact_mod_cast hl)
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have he : ∏ p ∈ S \ T, g p = ∏ p ∈ S \ T, f p :=
    prod_congr rfl fun _ hp => ite_eq_left (extra_data hp).1
  have hm : (∏ p ∈ T \ S, g p) * (∏ p ∈ T \ S, f p) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have ht := (mem_sdiff.mp hp).1
    have hp₀ : (0:ℝ) < (p-1:ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.prime_of_mem_primesLE ht).one_lt)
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
  have hp : (0:ℝ) < (primorial Y).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _))
  have heq : ∏ p ∈ changes Y u, g p = (u.totient:ℝ)/(primorial Y).totient := by
    unfold f S T at hh
    rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, hc,
      ← Nat.cast_prod, ← Nat.cast_prod, squarefree_totient hf,
      ← primeFactors_primorial, ← reduced, reduced_primorial] at hh
    have hr : (0:ℝ) < V^Y.primesLE.card := by positivity
    rw [primeFactors_primorial, ← mul_div_assoc, div_left_inj₀ hr.ne'] at hh
    exact (eq_div_iff hp.ne').mpr hh
  let a (p : ℕ) := (|(offset Y p:ℝ)| + (sign Y p:ℝ) * ((Y:ℝ)-l)) / V
  have hsign := signed_sum Y u (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, hc, sub_self] at hsign
  have hsum : ∑ p ∈ changes Y u, a p = cost Y (changes Y u) / V := by
    unfold a
    rw [← sum_div, sum_add_distrib, ← sum_mul, hsign, zero_mul, add_zero]
    rfl
  have ha (p : ℕ) (h : p ∈ changes Y u) :
      0 ≤ a p ∧ a p ≤ g p - 1 ∧ (p ≤ Y → a p = g p - 1 → p = l) := by
    unfold a g offset sign
    have hpr : p.Prime := by
      rcases mem_union.mp h with he' | hm'
      · exact (extra_data he').2
      · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp hm').1
    rw [Nat.cast_sub hpr.one_le]
    push_cast
    rcases mem_union.mp h with hex | hmi
    · have hpt := (extra_data hex).1
      have hr : (Y:ℝ) < p := by exact_mod_cast hpt
      have hpl : (l:ℝ) ≤ p := by exact_mod_cast hly.trans hpt.le
      rw [ite_eq_left hpt, abs_of_neg (sub_neg.mpr hr)]
      simp only [ite_eq_left hpt, one_mul]
      refine ⟨div_nonneg (by linarith) hV.le,?_,fun ht => (not_le.mpr hpt ht).elim⟩
      field_simp
      unfold V
      linarith
    · have ht := (mem_sdiff.mp hmi).1
      have hpy := Nat.le_of_mem_primesLE ht
      have hr : (p:ℝ) ≤ Y := by exact_mod_cast hpy
      have hpl : (p:ℝ) ≤ l := by exact_mod_cast hmax p ht
      have hp₀ : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hpr.one_lt)
      rw [ite_eq_right (not_lt.mpr hpy),abs_of_nonneg (sub_nonneg.mpr hr)]
      norm_num [not_lt.mpr hpy]
      refine ⟨div_nonneg (by linarith) hV.le,?_,?_⟩
      · field_simp
        unfold V
        nlinarith [sq_nonneg ((l:ℝ)-p)]
      · intro _ he'
        field_simp at he'
        unfold V at he'
        by_contra hn
        have hlt : (p:ℝ) < l := by exact_mod_cast lt_of_le_of_ne (hmax p ht) hn
        nlinarith [sq_pos_of_pos (sub_pos.mpr hlt)]
  have hg := fun p h => (ha p h).2.1
  have hu := lower_product (s:=changes Y u) (g:=fun p => g p - 1)
    fun p h => (ha p h).1.trans (hg p h)
  simp only [show ∀ x : ℝ, 1 + (x-1) = x from fun x => by ring, heq] at hu
  change 1 + cost Y (changes Y u)/V ≤ _ ∧ (1 + cost Y (changes Y u)/V = _ → _)
  rw [← hsum]
  refine ⟨(add_le_add_right (sum_le_sum hg) 1).trans hu,?_⟩
  intro he' q hq
  have hs : ∑ p ∈ changes Y u, a p = ∑ p ∈ changes Y u, (g p - 1) :=
    le_antisymm (sum_le_sum hg) (by linarith)
  have hm' : q ∈ changes Y u := mem_union_right _ hq
  exact (ha q hm').2.2 (Nat.le_of_mem_primesLE (mem_sdiff.mp hq).1)
    ((sum_eq_sum_iff_of_le hg).mp hs q hm')

lemma one_exchange (h : l ∈ Y.primesLE) {t : ℕ} (ht : t.Prime) (hyt : Y < t) :
    ∃ m : ℕ, l * m = t * primorial Y ∧ (l - 1) * m.totient = (t - 1) * (primorial Y).totient := by
  let a : Unit → ℕ := fun _ => l
  let b : Unit → ℕ := fun _ => t
  have hh : RecordPairs.Pairs Y a b {()} :=
    ⟨fun _ _ => h, fun _ _ => ⟨hyt,ht⟩, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  let m := RecordPairs.candidate Y a b {()}
  have hm : m.primeFactors = (Y.primesLE.erase l) ∪ {t} := by
    rw [hh.support_eq,RecordPairs.support,image_singleton,image_singleton,
      sdiff_singleton_eq_erase]
  have hdis : Disjoint (Y.primesLE.erase l) {t} :=
    disjoint_singleton_right.mpr fun h' => (not_le.mpr hyt) (Nat.le_of_mem_primesLE (mem_of_mem_erase h'))
  have hprod (f : ℕ → ℕ) :
      f l * (∏ q ∈ m.primeFactors, f q) = f t * ∏ q ∈ Y.primesLE, f q := by
    rw [hm,prod_union hdis,prod_singleton, ← mul_prod_erase _ _ h]
    ring
  have h₁ := hprod id
  have h₂ := hprod fun p => p-1
  simp only [id_eq] at h₁
  rw [Nat.prod_primeFactors_of_squarefree hh.squarefree, ← primorial_eq_prod_primesLE] at h₁
  rw [squarefree_totient hh.squarefree, ← primeFactors_primorial, ← reduced,
    reduced_primorial] at h₂
  exact ⟨m,h₁,h₂⟩

lemma forced_prime (hc : u.primeFactors.card = Y.primesLE.card)
    (hl : l ≤ Y) {d : ℕ}
    (hcost : cost Y (changes Y u) = (d:ℝ)+2)
    (hmiss : ∀ q ∈ Y.primesLE \ u.primeFactors, q = l) :
    (l+d+2).Prime := by
  have hle : Y.primesLE \ u.primeFactors ⊆ {l} :=
    fun q hq => mem_singleton.mpr (hmiss q hq)
  have hme : Y.primesLE \ u.primeFactors = {l} := by
    by_contra hne
    have he := card_lt_card (show Y.primesLE \ u.primeFactors ⊂ {l} from
      ⟨hle,fun h => hne (Subset.antisymm hle h)⟩)
    rw [card_singleton] at he
    have hmi := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he))
    have hex := card_eq_zero.mp ((card_sdiff_comm hc).trans (card_eq_zero.mpr hmi))
    rw [changes, hmi, hex, union_empty, cost, sum_empty] at hcost
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  obtain ⟨t,ht⟩ := card_eq_one.mp ((card_sdiff_comm hc).trans (by rw [hme, card_singleton]))
  have hxt := extra_data (show t ∈ u.primeFactors \ Y.primesLE from ht.symm ▸ mem_singleton_self t)
  have hne : t ≠ l := by omega
  have hlt : (Y:ℝ) < t := by exact_mod_cast hxt.1
  have hle' : (l:ℝ) ≤ Y := by exact_mod_cast hl
  rw [changes,ht,hme,cost,sum_union (disjoint_singleton.mpr hne),sum_singleton,
    sum_singleton] at hcost
  unfold offset at hcost
  push_cast at hcost
  rw [abs_of_neg (sub_neg.mpr hlt), abs_of_nonneg (sub_nonneg.mpr hle')] at hcost
  have het : (l:ℝ)+d+2 = t := by linarith
  rw [show l+d+2 = t by exact_mod_cast het]
  exact hxt.2

lemma omission_data (hp : p.Prime) (hv : v.Prime) (hlt : p < v) :
    Squarefree (primorial v / p) ∧ (primorial v / p).primeFactors = v.primesLE \ {p} := by
  let a : Unit → ℕ := fun _ => p
  let b : Unit → ℕ := fun _ => v
  have h : RecordPairs.Pairs (v-1) a b {()} := by
    refine ⟨fun _ _ => Nat.mem_primesLE.mpr ⟨?_,hp⟩,
      fun _ _ => ⟨?_,hv⟩, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _⟩
    · unfold a; omega
    · unfold b; omega
  have he := Holes.exchanged hp hv hlt
  rw [← he.1]
  exact ⟨h.squarefree, h.support_eq.trans he.2⟩

lemma equal_competitor (hp : p.Prime) (hv : v.Prime) (hpl : p ≤ l) (hl : l.Prime)
    (hlv : l < v) (hd : (v-p)*(l-p) = 2*(p-1)) (ht : (l+(v-p)+2).Prime) :
    ∃ m : ℕ, primorial v / p < m ∧ (primorial v / p).totient = m.totient := by
  have hlt := hpl.trans_lt hlv
  let t := l+(v-p)+2
  obtain ⟨m,hm,hφm⟩ := one_exchange
    (Nat.mem_primesLE.mpr ⟨show l ≤ v-1 by omega, hl⟩) ht (by omega)
  obtain ⟨hn,hs⟩ := omission_data hp hv hlt
  have hn₁ := exchange_product hp hv hlt hs fun q => q
  have hn₂ := exchange_product hp hv hlt hs fun q => q-1
  rw [Nat.prod_primeFactors_of_squarefree hn, ← primorial_eq_prod_primesLE] at hn₁
  rw [squarefree_totient hn, ← primeFactors_primorial, ← reduced, reduced_primorial] at hn₂
  have hp₁ := hp.one_lt
  have hd' : (v-p)*l = (v-p)*p + 2*(p-1) := by
    rw [← hd, ← Nat.mul_add, Nat.add_sub_of_le hpl]
  have hpv : p*t = v*l+2 := by
    unfold t
    have ha := congrArg (fun z => z*l) (Nat.sub_add_cancel hlt.le)
    rw [Nat.add_mul] at ha
    nlinarith [Nat.sub_add_cancel hp₁.le]
  have he : (p-1)*(t-1) = (v-1)*(l-1) := by
    have ht₁ : 1 < t := ht.one_lt
    have hv₁ := hv.one_lt
    have hl₁ := hl.one_lt
    have h₁ : ((p-1:ℕ):ℤ)*((t-1:ℕ):ℤ) = ((v-1:ℕ):ℤ)*((l-1:ℕ):ℤ) := by
      rw [Nat.cast_sub hp₁.le,Nat.cast_sub ht₁.le,Nat.cast_sub hv₁.le,Nat.cast_sub hl₁.le]
      have hx : (p:ℤ)*t = (v:ℤ)*l + 2 := by exact_mod_cast hpv
      have hy : (p:ℤ)+t = (v:ℤ)+l+2 := by unfold t; omega
      norm_num
      linarith
    exact_mod_cast h₁
  refine ⟨m, Nat.lt_of_mul_lt_mul_left (a:=p*l) ?_, Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.sub_pos_of_lt hp₁) (Nat.sub_pos_of_lt hl.one_lt)) ?_⟩
  · rw [mul_comm p l, mul_assoc, hn₁, mul_comm l p, mul_assoc p, hm,
      ← mul_assoc, ← mul_assoc,hpv]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (primorial_pos _)
  · rw [mul_comm (p-1) (l-1),mul_assoc, hn₂, mul_comm (l-1) (p-1),
      mul_assoc (p-1), hφm, ← mul_assoc, ← mul_assoc, he]
    ring

lemma rigid (hp : p.Prime) (hv : v.Prime) (hpl : p ≤ l) (hlv : l < v)
    (hmax : ∀ q ∈ (v-1).primesLE, q ≤ l)
    (hp₀ : 5 ≤ p) (hn : Squarefree n) (hs : n.primeFactors = v.primesLE \ {p})
    (hsmall : v-p < p-1) (hd : (v-p)*(l-p) ≤ 2*(p-1))
    (hu : n < u) (huf : u.totient ≤ n.totient) :
    (v-p)*(l-p) = 2*(p-1) ∧ (l+(v-p)+2).Prime := by
  have hlt := hpl.trans_lt hlv
  have heven := hp.eq_two_or_odd
  have veven := hv.eq_two_or_odd
  by_cases hs₅ : p = 5
  · have he : v = 7 := by omega
    exact (not_lt_of_ge huf ((single hp hv hlt hp₀ hn hs (by rw [he, hs₅]; decide)).2 u hu)).elim
  have hp₆ : (6:ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hnp : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
  have hy : 3 ≤ v-1 := by omega
  have hy' : ((v-1:ℕ):ℝ) = (v:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp₀
  have hv' : (p:ℝ) < v := by exact_mod_cast hlt
  have hp₁ : 0 < (p:ℝ)-1 := by linarith
  have hv₁ : 0 < (v:ℝ)-1 := by linarith
  have hp₂ : (0:ℝ) < p := by linarith
  have hv₂ : (0:ℝ) < v := by linarith
  have ho : ((v:ℝ)-p)*((l:ℝ)-p) ≤ 2*((p:ℝ)-1) := by
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_sub hpl, ← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast hd
  have hsml : (v:ℝ)-p < (p:ℝ)-1 := by
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_one (R:=ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast hsmall
  let B := ((v:ℝ)-1)*((v:ℝ)-p)/((p:ℝ)-1)
  have hB : B < (v:ℝ)-1 := by
    unfold B
    rw [div_lt_iff₀ hp₁]
    exact mul_lt_mul_of_pos_left hsml hv₁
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
  obtain ⟨_,hc,hf,_⟩ := competitor hy (show B < ((v-1:ℕ):ℝ) by rw [hy']; exact hB)
    hnp hφle hρ hu.le huf
  have hl' : 0 < (l:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < l by omega))
  obtain ⟨hlo, heq⟩ := shifted_cost hf hc (by omega : 1 < l) (by omega) hmax
  have hup : (u.totient:ℝ)/(primorial (v-1)).totient ≤ ((v:ℝ)-1)/((p:ℝ)-1) := by
    apply (div_le_iff₀ hQ).mpr
    refine (Nat.cast_le.mpr huf).trans ?_
    rw [hφ',div_mul_eq_mul_div]
  have hbnd : ((v:ℝ)-1)/((p:ℝ)-1) ≤ 1 + ((v:ℝ)-p+2)/((l:ℝ)-1) := by
    field_simp
    linarith
  have huC : cost (v-1) (changes (v-1) u) ≤ (v:ℝ)-p+2 := by
    apply (div_le_div_iff_of_pos_right hl').mp
    linarith
  obtain ⟨k,hk⟩ := cost_even hc (by rw [hy']; linarith)
  have hd' : v-p = 2*((v/2)-(p/2)) := by
    have := hv.eq_two_or_odd
    have := hp.eq_two_or_odd
    omega
  have hd'' : (v:ℝ)-p = 2*(((v/2)-(p/2):ℕ):ℝ) := by
    rw [← Nat.cast_sub hlt.le]; exact_mod_cast hd'
  have hcst : cost (v-1) (changes (v-1) u) = (v:ℝ)-p+2 := by
    apply le_antisymm huC
    by_contra! hless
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
  rw [hcst] at hlo heq
  have hh : ((v:ℝ)-1)/((p:ℝ)-1) = 1 + ((v:ℝ)-p+2)/((l:ℝ)-1) :=
    le_antisymm hbnd (hlo.trans hup)
  refine ⟨?_,forced_prime hc (show l ≤ v-1 by omega) (d:=v-p) ?_ (heq (by linarith))⟩
  · field_simp at hh
    have hd₁ : ((v:ℝ)-p)*((l:ℝ)-p) = 2*((p:ℝ)-1) := by linarith
    rw [← Nat.cast_sub hlt.le, ← Nat.cast_sub hpl, ← Nat.cast_one (R:=ℝ),
      ← Nat.cast_sub hp.one_lt.le] at hd₁
    exact_mod_cast hd₁
  · rw [Nat.cast_sub hlt.le,hcst]

/-- At or below the two-gap threshold, the only obstruction is equality
and primality of the explicitly determined replacement. -/
theorem boundary (hp : p.Prime) (hv : v.Prime) (hpl : p ≤ l) (hl : l.Prime) (hlv : l < v)
    (hmax : ∀ q ∈ (v-1).primesLE, q ≤ l) (hp₀ : 5 ≤ p)
    (hsmall : v-p < p-1) (hd : (v-p)*(l-p) ≤ 2*(p-1)) :
    ¬ isRecord (primorial v / p) ↔ (v-p)*(l-p) = 2*(p-1) ∧ (l+(v-p)+2).Prime := by
  constructor
  · intro h
    obtain ⟨hn,hs⟩ := omission_data hp hv (hpl.trans_lt hlv)
    by_contra hbad
    refine h ⟨Nat.pos_of_ne_zero hn.ne_zero, fun u hu => lt_of_not_ge fun huf => ?_⟩
    exact hbad (rigid hp hv hpl hlv hmax hp₀ hn hs hsmall hd hu huf)
  · rintro ⟨he,ht⟩ hr
    obtain ⟨m,hm,hφ⟩ := equal_competitor hp hv hpl hl hlv he ht
    exact (ne_of_lt (hr.2 m hm)) hφ

theorem strict (hp : p.Prime) (hv : v.Prime) (hpl : p ≤ l) (hl : l.Prime) (hlv : l < v)
    (hmax : ∀ q ∈ (v-1).primesLE, q ≤ l) (hp₀ : 5 ≤ p)
    (hsmall : v-p < p-1) (hd : (v-p)*(l-p) < 2*(p-1)) :
    isRecord (primorial v / p) :=
  of_not_not fun h =>
    hd.ne ((boundary hp hv hpl hl hlv hmax hp₀ hsmall hd.le).mp h).1

/-- An equality case with a larger integer of exactly the same totient. -/
theorem equality_fails :
    ∃ m : ℕ, primorial 113 / 97 < m ∧ (primorial 113 / 97).totient = m.totient :=
  equal_competitor (l:=109) (by norm_num) (by norm_num) (by decide) (by norm_num)
    (by decide) (by decide) (by norm_num)

/-- An equality case without a prime replacement. -/
theorem equality_works : isRecord (primorial 19 / 13) := by
  have ht : ∀ q ∈ (19-1:ℕ).primesLE, q ≤ 17 := by
    intro q hq
    have h := Nat.le_of_mem_primesLE hq
    by_contra! h'
    have he : q = 18 := by omega
    exact (by decide : ¬ Nat.Prime 18) (he ▸ Nat.prime_of_mem_primesLE hq)
  apply of_not_not
  rw [boundary (by norm_num) (by norm_num) (by decide) (by norm_num) (by decide)
    ht (by decide) (by decide) (by decide)]
  decide

end PrimeBoundary
