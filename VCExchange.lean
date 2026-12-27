module

public import SparseTotient
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# An order reversal prevents shattering by sparsely totient integers

This formalizes the arithmetic exchange and the finite cardinality bound.
An analytic hypothesis on large sets of labels is separated in the final
theorem. The analytic proof and its exponent checks are in VCExchange.md.
-/

@[expose] public section
noncomputable section
open Finset SparseTotient
open scoped Classical

namespace VCExchange

def volume (A : Finset ℕ) : ℕ := ∏ p ∈ A, p
def shifted (A : Finset ℕ) : ℕ := ∏ p ∈ A, (p-1)

lemma totient_volume (A : Finset ℕ) (hp : ∀ p ∈ A, Nat.Prime p) :
    (volume A).totient = shifted A := by
  induction A using Finset.induction_on with
  | empty => simp [volume, shifted]
  | @insert p s h ih =>
    have hpr := hp p (mem_insert_self ..)
    have hs : ∀ t ∈ s, Nat.Prime t := fun t ht => hp t (mem_insert_of_mem ht)
    have hc : Nat.Coprime p (volume s) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro t ht
      exact (Nat.coprime_primes hpr (hs t ht)).mpr (fun e => h (e.symm ▸ ht))
    have hv : volume (insert p s) = p * volume s := prod_insert h
    have hd : shifted (insert p s) = (p-1) * shifted s := prod_insert h
    rw [hv, hd, Nat.totient_mul hc, Nat.totient_prime hpr, ih hs]

/-- A strict reversal in the ordinary and shifted products precludes a record.
The removed factors may have arbitrary exponents in n. -/
theorem obstruct {n : ℕ} (hn : Record n) (A B : Finset ℕ)
    (ha : A ⊆ n.primeFactors) (hb : ∀ p ∈ B, Nat.Prime p ∧ p ∉ n.primeFactors)
    (hv : volume A < volume B) (hd : shifted B < shifted A) : False := by
  have ha' : ∀ p ∈ A, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (ha hp)
  have hb' : ∀ p ∈ B, Nat.Prime p := fun p hp => (hb p hp).1
  have hdiv : volume A ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) ha).trans (Nat.prod_primeFactors_dvd n)
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra! h
    have hn0 := hn.1
    rw [hk, show k = 0 by omega, mul_zero] at hn0
    omega
  have hc : Nat.Coprime (volume B) k := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    refine (hb' p hp).coprime_iff_not_dvd.mpr fun hdv => (hb p hp).2 ?_
    exact Nat.mem_primeFactors.mpr ⟨hb' p hp, hdv.trans ⟨volume A, by rw [hk, mul_comm]⟩,hn.1.ne'⟩
  have hh := hn.2 (volume B*k) (by rw [hk]; exact Nat.mul_lt_mul_of_pos_right hv hk0)
  rw [hk, Nat.totient_mul hc, totient_volume B hb'] at hh
  have hle := Nat.totient_super_multiplicative (volume A) k
  rw [totient_volume A ha'] at hle
  exact (not_le_of_gt hh) ((Nat.mul_le_mul_right _ hd.le).trans hle)

def traces (U L : Finset ℕ) : Finset (Finset ℕ) :=
  L.image fun n => U ∩ n.primeFactors

def reversal (s : Finset ℕ) : Prop :=
  ∃ A B : Finset ℕ, A ⊆ s ∧ B ⊆ s ∧ Disjoint A B ∧
    volume A < volume B ∧ shifted B < shifted A

variable {U L s : Finset ℕ}

lemma shattered_subset (hs : (traces U L).Shatters s) : s ⊆ U := by
  obtain ⟨T,hT,hsub⟩ := hs.exists_superset
  obtain ⟨n,_,rfl⟩ := mem_image.mp hT
  exact hsub.trans inter_subset_left

theorem no_reversal (hl : ∀ n ∈ L, Record n)
    (hp : ∀ p ∈ U, Nat.Prime p) (hs : (traces U L).Shatters s) : ¬reversal s := by
  rintro ⟨A,B,ha,hb,hdis,hv,hd⟩
  have hsu := shattered_subset hs
  obtain ⟨T,hT,he⟩ := hs ha
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hT
  refine obstruct (hl n hn) A B ?_ ?_ hv hd
  · rw [← he]
    exact inter_subset_right.trans inter_subset_right
  · intro p hpb
    have hpu := hsu (hb hpb)
    refine ⟨hp p hpu, fun hpf => disjoint_left.mp hdis ?_ hpb⟩
    rw [← he]
    exact mem_inter.mpr ⟨hb hpb, mem_inter.mpr ⟨hpu,hpf⟩⟩

/-- The input for the analytic argument is precisely a reversal in every large
subset of the finite ground set U. No restriction on the record thresholds
or exponents is needed for this implication. -/
theorem trace_count (d : ℕ) (hl : ∀ n ∈ L, Record n) (hp : ∀ p ∈ U, Nat.Prime p)
    (hrev : ∀ s : Finset ℕ, s ⊆ U → d < s.card → reversal s) :
    (traces U L).card ≤ ∑ j ∈ Iic d, U.card.choose j := by
  apply (card_le_card_shatterer _).trans
  simp_rw [← card_powersetCard]
  refine (card_le_card fun s hs => mem_biUnion.mpr ⟨s.card, ?_⟩).trans card_biUnion_le
  have sh := mem_shatterer.mp hs
  have sub := shattered_subset sh
  exact ⟨mem_Iic.mpr (Nat.le_of_not_gt fun hg => no_reversal hl hp sh (hrev s sub hg)),
    mem_powersetCard.mpr ⟨sub,rfl⟩⟩

theorem example_reversal : reversal {151,157,173,179,211,227} := by
  refine ⟨{157,179,211},{151,173,227},?_,?_,?_,?_,?_⟩ <;> decide

end VCExchange
