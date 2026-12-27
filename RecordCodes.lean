module

public import SparseTotient

/-! # A finite encoding of totient candidates

Only the primes up to 2Y enter the subset code. The remaining factor, including
every repeat and all remote primes, is encoded as a single integer below Y^7.
-/

@[expose] public section
noncomputable section
open Finset SmoothModulus SparseTotient
open scoped Classical

namespace RecordCodes

variable {n y X : ℕ}

def kept (n y : ℕ) := n.primeFactors.filter (fun p => p ≤ 2*(y+1))
def far (n y : ℕ) := n.primeFactors \ kept n y
def changes (n y : ℕ) := missed n y ∪ (kept n y \ y.primesLE)
def smallRad (n y : ℕ) := ∏ p ∈ kept n y, p
def index (n y : ℕ) := n / smallRad n y

def masks (Y : ℕ) : Finset (Finset ℕ) :=
  ((Nat.primesLE (2*Y)).powerset).filter (fun s => (∑ p ∈ s, Nat.dist p Y) ≤ 6*Y)

theorem far_count (hn : Local n) (hy : y = threshold n) :
    (far n y).card ≤ 5 := by
  have he (p : ℕ) (h : p ∈ far n y) : p ∈ extra n y ∧ 2*(y+1)<p := by
    obtain ⟨hs,hk⟩ := mem_sdiff.mp h
    have hgt : 2*(y+1)<p := lt_of_not_ge fun hu => hk (mem_filter.mpr ⟨hs,hu⟩)
    exact ⟨mem_sdiff.mpr ⟨hs,fun ht => by have := (Nat.mem_primesLE.mp ht).1; omega⟩,hgt⟩
  have h1 : (far n y).card * (y+1) ≤ distance n y := by
    calc
      _ = ∑ _ ∈ far n y, (y+1) := by rw [sum_const, smul_eq_mul]
      _ = ∑ p ∈ far n y, min (p-(y+1)) (y+1) := by
        refine sum_congr rfl fun p h => ?_
        have := (he p h).2
        omega
      _ ≤ ∑ p ∈ extra n y, min (p-(y+1)) (y+1) :=
        sum_le_sum_of_subset_of_nonneg (fun p h => (he p h).1) (by intros; omega)
      _ ≤ distance n y := Nat.le_add_left _ _
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (by omega : 0 < y+1)).mp
    (h1.trans_lt (distance_bound hn hy)))

theorem lost_at_most_five (hn : Local n) (hy : y = threshold n) :
    y.primesLE.card ≤ (kept n y).card + 5 := by
  have hs : kept n y ⊆ n.primeFactors := filter_subset _ _
  have hh := far_count hn hy
  rw [far, card_sdiff_of_subset hs] at hh
  have := (counts hn hy).1
  omega

theorem small_radical (hn : Local n) (hy : y = threshold n) :
    primorial y ≤ smallRad n y * (y+1)^5 := by
  have h1 := compare_products y.primesLE (kept n y) (fun p => (p:ℚ)) ((y:ℚ)+1)
    (by positivity) (by intros; positivity) (by
      intro p hp
      exact_mod_cast (Nat.mem_primesLE.mp hp).1.trans (Nat.le_succ y)) (by
      intro p hp hpy
      have h := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      exact_mod_cast Nat.lt_of_not_ge (fun ha => hpy (Nat.mem_primesLE.mpr ⟨ha,h⟩)))
  rw [← Nat.cast_prod, ← Nat.cast_prod, ← primorial_eq_prod_primesLE] at h1
  have he : primorial y * (y+1)^(kept n y).card ≤ smallRad n y * (y+1)^y.primesLE.card :=
    by unfold smallRad; exact_mod_cast h1
  have ht := Nat.pow_le_pow_right (show 0 < y+1 by omega) (lost_at_most_five hn hy)
  have hh := he.trans (Nat.mul_le_mul_left _ ht)
  rw [pow_add, mul_comm ((y+1)^(kept n y).card), ← mul_assoc] at hh
  exact Nat.le_of_mul_le_mul_right hh (by positivity)

theorem reconstruct (n y : ℕ) : index n y * smallRad n y = n := by
  have hs : kept n y ⊆ n.primeFactors := filter_subset _ _
  exact Nat.div_mul_cancel ((prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans
    (Nat.prod_primeFactors_dvd n))

theorem index_lt (hn : Local n) (hy : y = threshold n) : index n y < (y+1)^7 := by
  have hc := (cutoff n hn.1).2.2
  rw [← hy] at hc
  have hd := hc.trans_le (Nat.mul_le_mul_left _ (small_radical hn hy))
  have hs : 0 < smallRad n y := prod_pos fun _ h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos
  apply (Nat.div_lt_iff_lt_mul hs).mpr
  convert hd using 1
  ring

theorem changes_mem (hn : Local n) (hy : y = threshold n) :
    changes n y ∈ masks (y+1) := by
  have hx (p : ℕ) (hp : p ∈ kept n y \ y.primesLE) :
      p ∈ extra n y ∧ p ≤ 2*(y+1) := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    exact ⟨mem_sdiff.mpr ⟨(mem_filter.mp h1).1,h2⟩,(mem_filter.mp h1).2⟩
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · have ht := ml h
      exact Nat.mem_primesLE.mpr ⟨by omega,ht.1⟩
    · exact Nat.mem_primesLE.mpr ⟨(hx p h).2,(el (hx p h).1).1⟩
  · have hdis : Disjoint (missed n y) (kept n y \ y.primesLE) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_sdiff.mp h).1
    rw [changes, sum_union hdis]
    apply le_trans _ (distance_bound hn hy).le
    unfold distance
    apply add_le_add
    · refine sum_le_sum fun p h => ?_
      rw [Nat.dist_eq_sub_of_le ((ml h).2.trans (Nat.le_succ _))]
    · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (fun p h => (hx p h).1) (by intros; omega))
      refine sum_le_sum fun p h => ?_
      obtain ⟨h0,h1⟩ := hx p h
      rw [Nat.dist_eq_sub_of_le_right (el h0).2]
      omega

theorem kept_of_changes (n y : ℕ) :
    kept n y = (y.primesLE \ changes n y) ∪ (changes n y \ y.primesLE) := by
  ext p
  by_cases h : p ∈ y.primesLE
  · have hp := (Nat.mem_primesLE.mp h).1
    simp [kept,changes,missed,h,show p ≤ 2*(y+1) by omega]
  · simp [kept,changes,missed,h]

theorem injective_code (y : ℕ) : Function.Injective (fun n => (index n y,changes n y)) := by
  intro n m h
  obtain ⟨hi,hc⟩ := Prod.mk.inj h
  have hr : smallRad n y = smallRad m y := by
    unfold smallRad
    rw [kept_of_changes n,kept_of_changes m,hc]
  exact (reconstruct n y).symm.trans (by rw [hr,hi,reconstruct])

def candidates (X : ℕ) := (Icc 1 X).filter Local
def records (X : ℕ) := (Icc 1 X).filter Record

theorem records_le (X : ℕ) : (records X).card ≤ (candidates X).card :=
  card_le_card fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.localize⟩

def part (X y : ℕ) := (candidates X).filter fun n => threshold n = y

theorem fiber_le (X y : ℕ) :
    (part X y).card ≤ (y+1)^7 * (masks (y+1)).card := by
  rw [← card_range ((y+1)^7), ← card_product]
  refine card_le_card_of_injOn _ ?_ (injective_code y).injOn
  intro n hn
  obtain ⟨hn,ht⟩ := mem_filter.mp hn
  have h := (mem_filter.mp hn).2
  exact mem_product.mpr ⟨mem_range.mpr (index_lt h ht.symm),changes_mem h ht.symm⟩



theorem masks_pos (Y : ℕ) : 0 < (masks Y).card :=
  card_pos.mpr ⟨∅,by simp [masks]⟩

theorem threshold_le (hn : 1 ≤ n) (hX : n ≤ X) : threshold n ≤ threshold X :=
  threshold_grows _ _ ((cutoff n hn).2.1.trans hX)

theorem candidate_bound (hX : 1 ≤ X) :
    ∃ y ∈ Icc 1 (threshold X),
    (candidates X).card ≤ (threshold X + 1)^8 * (masks (y+1)).card := by
  let B := threshold X
  let I := Icc 1 B
  have hh : 1 ≤ B := (cutoff X hX).1
  obtain ⟨t,ht,hm⟩ := exists_max_image I (fun y => (masks (y+1)).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,hh⟩⟩
  have hmap : Set.MapsTo threshold (↑(candidates X)) (↑I) := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨(cutoff n h1).1,threshold_le h1 h2⟩
  have hcard : I.card ≤ B + 1 := by simp [I, Nat.card_Icc]
  refine ⟨t,ht,?_⟩
  calc
    _ = ∑ y ∈ I, (part X y).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _ ∈ I, (B+1)^7 * (masks (t+1)).card := by
      refine sum_le_sum fun y hy => (fiber_le X y).trans ?_
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (mem_Icc.mp hy).2) 7)
        (hm y hy)
    _ = I.card * ((B+1)^7 * (masks (t+1)).card) := by rw [sum_const, smul_eq_mul]
    _ ≤ (B+1) * ((B+1)^7 * (masks (t+1)).card) := Nat.mul_le_mul_right _ hcard
    _ = _ := by change _ = (B+1)^8 * _; ring

theorem primorial_le (hX : 1 ≤ X) : primorial (threshold X) ≤ X :=
  (Nat.le_mul_of_pos_left _ (cutoff X hX).1).trans (cutoff X hX).2.1

theorem two_local : Local 2 := by
  constructor
  · decide
  · decide

theorem candidates_pos (hX : 2 ≤ X) : 0 < (candidates X).card :=
  card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hX⟩,two_local⟩⟩

end RecordCodes
