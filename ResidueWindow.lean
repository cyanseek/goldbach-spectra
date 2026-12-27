module

public import Mathlib

/-!
# Interpolation and the central fibre of a reflected residue map

A polynomial rank question is exactly a question about the cardinality
of the actual image. Two separate finite estimates control this rank.
-/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace ResidueWindow

def pairs (N : ℕ) := (Icc 1 (N-1)).filter (fun x => x.Prime ∧ (N-x).Prime)

def U (N q x : ℕ) := x*(N-x)%q

def A (N q : ℕ) := (range q).filter fun a => a ≠ 0 ∧ a ≠ N%q

def B (N q : ℕ) := (A N q).image (U N q)

def V (N q : ℕ) := (pairs N).image (U N q)

def rankAt (N q d : ℕ) : Prop :=
  ∀ P : Polynomial (ZMod q), P.natDegree < d →
  (∀ x ∈ pairs N, P.eval (U N q x : ZMod q) = 0) → P = 0

theorem rank_iff (N q d : ℕ) (hq : q.Prime) :
    rankAt N q d ↔ d ≤ (V N q).card := by
  let : Fact q.Prime := ⟨hq⟩
  constructor
  · intro h
    by_contra! hd
    let P : Polynomial (ZMod q) := ∏ b ∈ V N q, (X-C (b:ZMod q))
    have hm : P.Monic := monic_prod_X_sub_C _ _
    have hdeg : P.natDegree < d := by
      rw [show P.natDegree = (V N q).card from natDegree_finsetProd_X_sub_C_eq_card _ _]
      exact hd
    apply hm.ne_zero
    refine h P hdeg (fun x hx => ?_)
    rw [show P = _ from rfl, eval_prod]
    exact prod_eq_zero (mem_image_of_mem (U N q) hx) (by rw [eval_sub,eval_X,eval_C,sub_self])
  · intro hd P hp hz
    have hlt (b : ↥(V N q)) : b.val < q := by
      obtain ⟨x,_,he⟩ := mem_image.mp b.prop
      rw [← he]
      exact Nat.mod_lt _ hq.pos
    apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f:=fun b : ↥(V N q) => (b.val:ZMod q))
    · intro a b h
      apply Subtype.ext
      have he := (ZMod.natCast_eq_natCast_iff' a.val b.val q).mp h
      rwa [Nat.mod_eq_of_lt (hlt a),Nat.mod_eq_of_lt (hlt b)] at he
    · intro b
      obtain ⟨x,hx,he⟩ := mem_image.mp b.prop
      rw [← he]
      exact hz x hx
    · rw [Fintype.card_coe]
      exact hp.trans_le hd

lemma pair_le {N x : ℕ} (hx : x ∈ pairs N) : x ≤ N := by
  have h := mem_Icc.mp (mem_filter.mp hx).1
  omega

lemma U_cast {N q x : ℕ} (hx : x ≤ N) :
    (U N q x : ZMod q) = (x:ZMod q)*(N-x) := by
  rw [U, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub hx]

lemma U_eq {N q x y : ℕ} (hx : x ≤ N) (hy : y ≤ N)
    (h : x%q=y%q) : U N q x = U N q y := by
  have hc := (ZMod.natCast_eq_natCast_iff' x y q).mpr h
  apply (ZMod.natCast_eq_natCast_iff' _ _ q).mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx, Nat.cast_sub hy, hc]

def missing (N q : ℕ) := A N q \ (pairs N).image (fun x => x%q)

lemma lost (N q : ℕ) (hq : q ≤ N) :
    (B N q).card ≤ (V N q).card + (missing N q).card := by
  have hs : B N q ⊆ V N q ∪ (missing N q).image (U N q) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    rw [mem_union]
    by_cases h : a ∈ (pairs N).image (fun x => x%q)
    · obtain ⟨x,hx,he⟩ := mem_image.mp h
      have ha' := mem_range.mp (mem_filter.mp ha).1
      left
      apply mem_image.mpr
      exact ⟨x,hx,U_eq (pair_le hx) (ha'.le.trans hq)
        (he.trans (Nat.mod_eq_of_lt ha').symm)⟩
    · right
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨ha,h⟩)
  exact ((card_le_card hs).trans (card_union_le ..)).trans
    (Nat.add_le_add_left card_image_le _)

def raw (N q a : ℕ) : ℝ := ((pairs N).filter fun x => x%q=a).card

def scatter (N q : ℕ) :=
  ∑ a ∈ range q, ((q:ℝ) * raw N q a - (pairs N).card)^2

theorem missing_bound (N q : ℕ) :
    (missing N q).card * ((pairs N).card:ℝ)^2 ≤ scatter N q := by
  have hs : missing N q ⊆ range q := by
    intro a ha
    exact (mem_filter.mp (mem_sdiff.mp ha).1).1
  have hzero (a : ℕ) (ha : a ∈ missing N q) : raw N q a = 0 := by
    have hh : ((pairs N).filter fun x => x%q=a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      exact (mem_sdiff.mp ha).2 (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    simp [raw,hh]
  unfold scatter
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => by simp [hzero a ha]

theorem rank_from_scatter (N q d : ℕ) (hq : q.Prime) (hu : q ≤ N)
    (h : scatter N q < ((B N q).card-d : ℝ) * ((pairs N).card:ℝ)^2) :
    rankAt N q d := by
  apply (rank_iff N q d hq).mpr
  by_contra! hd
  have hcard : (B N q).card ≤ d+(missing N q).card := by
    have h' := lost N q hu
    omega
  have hcast : ((B N q).card:ℝ) ≤ d+((missing N q).card:ℝ) := by exact_mod_cast hcard
  exact h.not_ge ((mul_le_mul_of_nonneg_right (by linarith only [hcast] :
      ((B N q).card:ℝ) - d ≤ (missing N q).card) (sq_nonneg _)).trans (missing_bound N q))

def pop (N q b : ℕ) : ℝ := ((pairs N).filter fun x => U N q x=b).card

def mult (N q b : ℕ) : ℝ := ((A N q).filter fun x => U N q x=b).card

def cubic (N q : ℕ) :=
  ∑ b ∈ B N q, |pop N q b - (pairs N).card * mult N q b / (A N q).card|^3

lemma cubic_one {N q b : ℕ} (hb : b ∈ B N q) :
    |pop N q b - (pairs N).card * mult N q b / (A N q).card|^3 ≤ cubic N q := by
  unfold cubic
  apply single_le_sum _ hb
  intro x _
  positivity

theorem cubic_support (N q : ℕ)
    (h : cubic N q < (((pairs N).card:ℝ) / (A N q).card)^3) :
    B N q ⊆ V N q := by
  intro b hb
  by_contra hn
  have hm : 1 ≤ mult N q b := by
    obtain ⟨a,ha,he⟩ := mem_image.mp hb
    have hh : 1 ≤ ((A N q).filter fun x => U N q x=b).card :=
      card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
    unfold mult
    exact_mod_cast hh
  have hp : pop N q b = 0 := by
    have he : ((pairs N).filter fun x => U N q x=b) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => hn ?_
      exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    simp [pop,he]
  have he := cubic_one hb
  rw [hp, zero_sub, abs_neg, abs_of_nonneg (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hm)) (Nat.cast_nonneg _))] at he
  apply h.not_ge
  apply le_trans _ he
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hm) (Nat.cast_nonneg _)

theorem rank_from_cubic (N q : ℕ) (hq : q.Prime)
    (h : cubic N q < (((pairs N).card:ℝ) / (A N q).card)^3) :
    rankAt N q (B N q).card :=
  (rank_iff N q _ hq).mpr (card_le_card (cubic_support N q h))

def centre (N q : ℕ) := (N/2)%q

lemma centre_eq (N q : ℕ) (hN : Even N) :
    (N : ZMod q) = 2*(centre N q : ZMod q) := by
  rw [centre, ZMod.natCast_mod, ← Nat.cast_ofNat (R:=ZMod q) (n:=2), ← Nat.cast_mul,
     Nat.mul_div_cancel' (even_iff_two_dvd.mp hN)]

lemma centre_mem {N q : ℕ} (hN : Even N) (hq : q.Prime) (hn : ¬q ∣ N) :
    centre N q ∈ A N q := by
  have hn' : (N:ZMod q) ≠ 0 := by
    intro he
    have h := (ZMod.natCast_eq_natCast_iff' N 0 q).mp (by simpa using he)
    exact hn (Nat.dvd_of_mod_eq_zero (by simpa using h))
  have hr := centre_eq N q hN
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq.pos),?_,?_⟩
  · intro h
    rw [h, Nat.cast_zero, mul_zero] at hr
    exact hn' hr
  · intro h
    rw [h,ZMod.natCast_mod,two_mul] at hr
    apply hn'
    linear_combination -hr

lemma critical_fibre {N q x : ℕ} (hN : Even N) (hq : q.Prime) (h2 : 2 < q)
    (hu : q ≤ N) (hx : x ≤ N) :
    U N q x = U N q (centre N q) ↔ (2*x)%q=N%q := by
  let : Fact q.Prime := ⟨hq⟩
  have ht : (2:ZMod q) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_natCast_iff' 2 0 q).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt h2, Nat.zero_mod] at h'
    exact (by decide : (2:ℕ) ≠ 0) h'
  have hc : centre N q ≤ N := (Nat.mod_lt _ hq.pos).le.trans hu
  rw [← ZMod.natCast_eq_natCast_iff' (2*x) N q, Nat.cast_mul, Nat.cast_ofNat, centre_eq N q hN,
      mul_right_inj' ht]
  have he : U N q x = U N q (centre N q) ↔
      (U N q x:ZMod q) = (U N q (centre N q):ZMod q) := by
    rw [ZMod.natCast_eq_natCast_iff', U, U, Nat.mod_mod, Nat.mod_mod]
  rw [he, U_cast hx, U_cast hc, centre_eq N q hN]
  constructor
  · intro h
    have hs : ((x:ZMod q)-centre N q)^2=0 := by linear_combination -h
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
  · intro h
    rw [h]

lemma card_A {N q : ℕ} (hq : q.Prime) (hn : ¬ q ∣ N) :
    (A N q).card=q-2 := by
  have hu : N%q ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have he : A N q = ((range q).erase 0).erase (N%q) := by
    ext x
    simp only [A, mem_filter, mem_erase]
    tauto
  have hz : N%q ∈ (range q).erase 0 :=
    mem_erase.mpr ⟨hu,mem_range.mpr (Nat.mod_lt _ hq.pos)⟩
  rw [he,card_erase_of_mem hz,card_erase_of_mem (mem_range.mpr hq.pos),card_range]
  omega

lemma critical_mult {N q : ℕ} (hN : Even N) (hq : q.Prime) (h2 : 2 < q)
    (hu : q ≤ N) (hn : ¬q ∣ N) : mult N q (U N q (centre N q))=1 := by
  let : Fact q.Prime := ⟨hq⟩
  have ht : (2:ZMod q) ≠ 0 := by
    intro h
    have h' := (ZMod.natCast_eq_natCast_iff' 2 0 q).mp (by simpa using h)
    rw [Nat.mod_eq_of_lt h2, Nat.zero_mod] at h'
    exact (by decide : (2:ℕ) ≠ 0) h'
  have he : ((A N q).filter fun x => U N q x=U N q (centre N q)) = {centre N q} := by
    ext x
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hx,h⟩
      have hlt := mem_range.mp (mem_filter.mp hx).1
      rw [critical_fibre hN hq h2 hu (hlt.le.trans hu),
        ← ZMod.natCast_eq_natCast_iff' (2*x) N q, Nat.cast_mul, Nat.cast_ofNat, centre_eq N q hN,
        mul_right_inj' ht,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt (show centre N q < q from Nat.mod_lt _ hq.pos)] at h
      exact h
    · rintro rfl
      exact ⟨centre_mem hN hq hn,rfl⟩
  simp only [mult,he,card_singleton,Nat.cast_one]

def packet (N q : ℕ) : ℝ := ((pairs N).filter fun x => (2*x)%q=N%q).card

theorem critical_bound {N q : ℕ} (hN : Even N) (hq : q.Prime) (h2 : 2 < q)
    (hu : q ≤ N) (hn : ¬q ∣ N) :
    |((q:ℝ)-2)*packet N q-(pairs N).card|^3 ≤ ((q:ℝ)-2)^3*cubic N q := by
  have hp : pop N q (U N q (centre N q)) = packet N q := by
    unfold pop packet
    congr 2
    exact filter_congr fun _ hx => critical_fibre hN hq h2 hu (pair_le hx)
  have hc : 2 < (q:ℝ) := by exact_mod_cast h2
  have hpos := sub_pos.mpr hc
  have h := cubic_one (N:=N) (q:=q) (mem_image_of_mem (U N q) (centre_mem hN hq hn))
  rw [hp, critical_mult hN hq h2 hu hn, mul_one,card_A hq hn, Nat.cast_sub h2.le,
    Nat.cast_ofNat] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (pow_nonneg hpos.le 3))
  rw [← mul_pow, ← abs_of_pos hpos, ← abs_mul]
  have he : |(q:ℝ)-2| = (q:ℝ)-2 := abs_of_pos hpos
  rw [he, mul_sub, mul_div_cancel₀ _ hpos.ne']

theorem cubic_transfer {N q : ℕ} (hN : Even N) (hq : q.Prime) (h2 : 2 < q)
    (hu : q ≤ N) (hn : ¬q ∣ N) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    (hm : 0 < ((pairs N).card:ℝ))
    (h : ((q:ℝ)-2)^3*cubic N q ≤ (ε*(pairs N).card)^3) :
    rankAt N q (B N q).card ∧
    |((q:ℝ)-2)*packet N q-(pairs N).card| ≤ ε*(pairs N).card := by
  constructor
  · apply rank_from_cubic N q hq
    have hc : 2 < (q:ℝ) := by exact_mod_cast h2
    have hp := sub_pos.mpr hc
    rw [card_A hq hn, Nat.cast_sub h2.le, Nat.cast_ofNat, div_pow,
      lt_div_iff₀ (pow_pos hp 3),mul_comm]
    exact h.trans_lt <| pow_lt_pow_left₀ (mul_lt_of_lt_one_left hm he')
      (mul_nonneg he hm.le) (by decide)
  · by_contra! hl
    exact ((critical_bound hN hq h2 hu hn).trans h).not_gt
      (pow_lt_pow_left₀ hl (mul_nonneg he hm.le) (by decide))

def regular (N q k : ℕ) := (range (q^k)).filter
  fun a => a%q ∈ A N q ∧ (2*a)%q ≠ N%q

theorem lift_entry {N q k a x : ℕ} (hq : q.Prime) (ha : a ≤ N) (hx : x ≤ N)
    (hr : (2*a)%q ≠ N%q) (h : U N (q^k) a = U N (q^k) x) :
    x%(q^k) = a%(q^k) ∨ (N-x)%(q^k) = a%(q^k) := by
  have hm : a*(N-a) ≡ x*(N-x) [MOD q^k] := h
  have hd := hm.dvd
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_sub ha,
    show (x:ℤ)*(N-x) - a*(N-a) = (x-a)*(N-x-a) by ring] at hd
  have hpr := Nat.prime_iff_prime_int.mp hq
  by_cases h1 : (q:ℤ) ∣ (x:ℤ)-a
  · have h2 : ¬ (q:ℤ) ∣ (N:ℤ)-x-a := by
      intro hh
      apply hr
      change 2*a ≡ N [MOD q]
      rw [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_ofNat,
        show (N:ℤ)-2*a = ((x:ℤ)-a)+(N-x-a) by ring]
      exact dvd_add h1 hh
    left
    symm
    change a ≡ x [MOD q^k]
    rw [Nat.modEq_iff_dvd, Nat.cast_pow]
    exact hpr.pow_dvd_of_dvd_mul_right k h2 hd
  · right
    symm
    change a ≡ N-x [MOD q^k]
    rw [Nat.modEq_iff_dvd,Nat.cast_pow,Nat.cast_sub hx]
    exact hpr.pow_dvd_of_dvd_mul_left k h1 hd

lemma reflect {N x : ℕ} (hx : x ∈ pairs N) : N-x ∈ pairs N := by
  obtain ⟨hb, hp, hq⟩ := mem_filter.mp hx
  have b := mem_Icc.mp hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hq,
    by rw [show N-(N-x) = x by omega]; exact hp⟩

theorem lift_iff {N q k : ℕ} (hq : q.Prime) (hu : q^k ≤ N) :
    (regular N q k).image (U N (q^k)) ⊆ V N (q^k) ↔
    regular N q k ⊆ (pairs N).image (fun x => x%(q^k)) := by
  constructor
  · intro h a ha
    obtain ⟨x,hx,he⟩ := mem_image.mp (h (mem_image_of_mem (U N (q^k)) ha))
    have hlt := mem_range.mp (mem_filter.mp ha).1
    have hm := lift_entry hq (hlt.le.trans hu) (pair_le hx) (mem_filter.mp ha).2.2 he.symm
    rw [Nat.mod_eq_of_lt hlt] at hm
    rcases hm with h₁ | h₂
    · exact mem_image.mpr ⟨x,hx,h₁⟩
    · exact mem_image.mpr ⟨N-x,reflect hx,h₂⟩
  · intro h b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,he⟩ := mem_image.mp (h ha)
    have hlt := mem_range.mp (mem_filter.mp ha).1
    exact mem_image.mpr ⟨x,hx,U_eq (pair_le hx) (hlt.le.trans hu)
      (he.trans (Nat.mod_eq_of_lt hlt).symm)⟩

def preimage (N q : ℕ) (I : Finset ℕ) := (range q).filter fun a => U N q a ∈ I

def hits (N q : ℕ) (I : Finset ℕ) := (pairs N).filter fun x => U N q x ∈ I

theorem hits_eq (N q : ℕ) (I : Finset ℕ) (hq : 0 < q) :
    ((hits N q I).card:ℝ) = ∑ a ∈ preimage N q I, raw N q a := by
  have hm (x : ℕ) (hx : x ∈ pairs N) : U N q (x%q) = U N q x :=
    U_eq ((Nat.mod_le x q).trans (pair_le hx)) (pair_le hx) (Nat.mod_mod x q)
  have ht : Set.MapsTo (fun x => x%q) ↑(hits N q I) ↑(preimage N q I) := by
    intro x hx
    obtain ⟨hx',hi⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),by rwa [hm x hx']⟩
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum]
  apply sum_congr rfl
  intro a ha
  unfold raw
  congr 2
  ext x
  simp only [hits,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hx,he⟩
    refine ⟨⟨hx,?_⟩,he⟩
    rw [← hm x hx,he]
    exact (mem_filter.mp ha).2

theorem window (N q : ℕ) (I : Finset ℕ) (hq : 0 < q) :
    ((q:ℝ)*(hits N q I).card - (preimage N q I).card * ((pairs N).card:ℝ))^2 ≤
      (preimage N q I).card * scatter N q := by
  have hs : preimage N q I ⊆ range q := filter_subset _ _
  have he := sum_mul_sq_le_sq_mul_sq (preimage N q I) (fun _ => (1:ℝ))
    (fun a => (q:ℝ)*raw N q a - (pairs N).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← hits_eq N q I hq] at he
  exact he.trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)

end ResidueWindow
