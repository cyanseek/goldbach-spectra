module

public import RecordHistogram
public import SpanSums

/-!
# Pairwise prime exchanges construct genuine sparsely totient numbers

The main finite lower bound has no hypotheses concerning competitors,
the totient function, moment equality, or surjectivity onto records.
Only prime data, size inequalities and a robust linear span bound enter.
-/

@[expose] public section
noncomputable section
open Finset RecordMoments SpanSums
open scoped Classical

namespace RecordPairs

variable {ι J : Type*} {Y B k : ℕ} {l r : ι → ℕ} {S T : Finset ι}

structure Pairs (Y : ℕ) (l r : ι → ℕ) (S : Finset ι) : Prop where
  low : ∀ i ∈ S, l i ∈ Y.primesLE
  high : ∀ i ∈ S, Y < r i ∧ (r i).Prime
  left : Set.InjOn l ↑S
  right : Set.InjOn r ↑S

lemma Pairs.mono (h : Pairs Y l r S) (hT : T ⊆ S) : Pairs Y l r T :=
  ⟨fun i hi => h.low i (hT hi), fun i hi => h.high i (hT hi),
    h.left.mono (coe_subset.mpr hT), h.right.mono (coe_subset.mpr hT)⟩

def support (Y : ℕ) (l r : ι → ℕ) (T : Finset ι) : Finset ℕ :=
  (Y.primesLE \ T.image l) ∪ T.image r

def candidate (Y : ℕ) (l r : ι → ℕ) (T : Finset ι) : ℕ :=
  ∏ p ∈ support Y l r T, p

lemma Pairs.low_subset (h : Pairs Y l r T) : T.image l ⊆ Y.primesLE := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact h.low i hi

lemma Pairs.outside (h : Pairs Y l r T) : Disjoint Y.primesLE (T.image r) := by
  apply disjoint_left.mpr
  intro p hp hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact (h.high i hi).1.not_ge (Nat.le_of_mem_primesLE hp)

lemma Pairs.support_eq (h : Pairs Y l r T) :
    (candidate Y l r T).primeFactors = support Y l r T := by
  apply Nat.primeFactors_prod
  intro p hp
  rcases mem_union.mp hp with hl | hr
  · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp hl).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (h.high i hi).2

lemma Pairs.squarefree (h : Pairs Y l r T) : Squarefree (candidate Y l r T) := by
  have hf := Nat.squarefree_prod_primeFactors (candidate Y l r T)
  rw [h.support_eq] at hf
  exact hf

lemma Pairs.card_eq (h : Pairs Y l r T) :
    (candidate Y l r T).primeFactors.card = Y.primesLE.card := by
  rw [h.support_eq, support, card_union_of_disjoint (h.outside.mono_left sdiff_subset),
    card_sdiff_of_subset h.low_subset, card_image_of_injOn h.left, card_image_of_injOn h.right]
  have hi := card_le_card h.low_subset
  rw [card_image_of_injOn h.left] at hi
  omega

lemma Pairs.changes_eq (h : Pairs Y l r T) :
    changes Y (candidate Y l r T) = T.image l ∪ T.image r := by
  rw [changes, h.support_eq, support]
  ext p
  have hl : p ∈ T.image l → p ∈ Y.primesLE := fun hp => h.low_subset hp
  have hr : p ∈ Y.primesLE → p ∉ T.image r := fun hp => disjoint_left.mp h.outside hp
  simp only [mem_union, mem_sdiff]
  tauto

lemma Pairs.cost_eq (h : Pairs Y l r T) :
    cost Y (changes Y (candidate Y l r T)) = ∑ i ∈ T, ((r i:ℝ) - l i) := by
  rw [cost, h.changes_eq, sum_union (h.outside.mono_left h.low_subset),
    sum_image h.left, sum_image h.right, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hl : (l i:ℝ) ≤ Y := by exact_mod_cast Nat.le_of_mem_primesLE (h.low i hi)
  have hr : (Y:ℝ) < r i := by exact_mod_cast (h.high i hi).1
  unfold offset
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr hl), abs_of_neg (sub_neg.mpr hr)]
  ring

def vector (l r : ι → ℕ) (p a : J → ℕ) (i : ι) (j : J) : ℝ :=
  (if r i ≡ a j [MOD p j] then 1 else 0) -
  (if l i ≡ a j [MOD p j] then 1 else 0)

def displacement (Y : ℕ) (p a : J → ℕ) (u : ℕ) (j : J) : ℝ :=
  ((u.primeFactors.filter fun t => t ≡ a j [MOD p j]).card : ℝ) -
  ((Y.primesLE.filter fun t => t ≡ a j [MOD p j]).card : ℝ)

lemma Pairs.displacement_eq (h : Pairs Y l r T) (p a : J → ℕ) :
    displacement Y p a (candidate Y l r T) = ∑ i ∈ T, vector l r p a i := by
  funext j
  rw [displacement, h.support_eq, support, ← sum_boole, ← sum_boole,
    Finset.sum_apply (M:=fun _ : J => ℝ) j T (vector l r p a),
    sum_union (h.outside.mono_left sdiff_subset), sum_sdiff_eq_sub h.low_subset,
    sum_image h.left, sum_image h.right]
  unfold vector
  rw [sum_sub_distrib]
  ring

/-- A local subset of genuine records. The last inequality places the
records in a relative interval of length at most 4 B / Y above P(Y). -/
def localRecords (Y B : ℕ) : Finset ℕ :=
  (range (2 * primorial Y)).filter fun u => isRecord u ∧ Squarefree u ∧
    u.primeFactors.card = Y.primesLE.card ∧ cost Y (changes Y u) ≤ (B:ℝ) ∧
    primorial Y ≤ u ∧ Y * u ≤ (Y + 4*B) * primorial Y

lemma localRecords_subset (Y B : ℕ) :
    localRecords Y B ⊆ (range (2 * primorial Y)).filter isRecord := by
  intro u hu
  exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩

lemma local_size {u : ℕ} (hu : u < 2 * primorial Y) (hf : Squarefree u)
    (hc : u.primeFactors.card = Y.primesLE.card) (hw : cost Y (changes Y u) ≤ (B:ℝ))
    (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1) :
    primorial Y ≤ u ∧ Y * u ≤ (Y + 4*B) * primorial Y := by
  have hb₀ : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hy : 2*(B:ℝ) ≤ Y := by
    linarith [pow_le_pow_right₀ hb₀ (show 1 ≤ k+1 by omega), pow_one (B:ℝ)]
  have hy₀ : (0:ℝ) < Y := by linarith
  have hY : 1 < Y := by exact_mod_cast (show (1:ℝ) < Y by linarith)
  have hp : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have hu₀ : (0:ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hf.ne_zero)
  constructor
  · have hr := rad_cost (show 0 < Y by omega) hc
    rw [rad, Nat.prod_primeFactors_of_squarefree hf] at hr
    have hnn : 0 ≤ cost Y (changes Y u) / Y := by unfold cost; positivity
    exact_mod_cast (one_le_div hp).mp (show 1 ≤ (u:ℝ) / primorial Y by linarith)
  · have hl := finite_remainder hw hb₀ hy 0
    rw [sum_range_zero, zero_add, (prime_scores hY hf hc).1] at hl
    norm_num at hl
    have ha := Real.log_le_sub_one_of_pos (div_pos hp hu₀)
    rw [Real.log_div hp.ne' hu₀.ne'] at ha
    have hi : 1 - (primorial Y:ℝ) / u ≤ 2 * (B:ℝ) / Y := by
      linarith [(abs_le.mp hl).2]
    have hu' : (u:ℝ) ≤ 2 * primorial Y := by exact_mod_cast hu.le
    field_simp at hi
    have ht : (Y:ℝ) * u ≤ ((Y:ℝ) + 4*B) * primorial Y := by
      nlinarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) B)]
    exact_mod_cast ht

theorem exchange_sums {p e a : J → ℕ}
    (h : Pairs Y l r S)
    (hk : 1 ≤ k) (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1)
    (hw : (∑ i ∈ S, ((r i:ℝ) - l i)) ≤ (B:ℝ)/4)
    (hp : ∀ j, (p j).Prime ∧ e j ≤ p j-1 ∧ e j*(p j-1) ≤ k ∧ 2*B+1 < p j^(e j)) :
    (sums (vector l r p a) S).card ≤ (localRecords Y B).card := by
  apply le_trans _ (card_image_le (f:=displacement Y p a))
  apply card_le_card
  intro z hz'
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hz'
  have hTS := mem_powerset.mp hT
  have h' := h.mono hTS
  have hc : cost Y (changes Y (candidate Y l r T)) ≤ (B:ℝ)/4 := by
    rw [h'.cost_eq]
    apply le_trans _ hw
    apply sum_le_sum_of_subset_of_nonneg hTS
    intro i hi _
    apply sub_nonneg.mpr
    exact_mod_cast le_trans (Nat.le_of_mem_primesLE (h.low i hi)) (h.high i hi).1.le
  obtain ⟨u,_,hu,hr,hf,hcard,hw',he⟩ := lift_histogram hk h'.squarefree h'.card_eq hc hb hz
  refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_range.mpr hu, hr, hf, hcard, hw',
    local_size hu hf hcard hw' hb hz⟩, ?_⟩
  rw [← h'.displacement_eq]
  funext j
  have he' := congrFun (congrFun (congrFun he (p j)) (e j)) (a j)
  simp only [histogram, ite_eq_left (hp j)] at he'
  rw [displacement, displacement, he']

theorem span_lower_bound {p e a : J → ℕ} {b c : ℕ}
    (h : Pairs Y l r S)
    (hk : 1 ≤ k) (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1)
    (hw : (∑ i ∈ S, ((r i:ℝ) - l i)) ≤ (B:ℝ)/4)
    (hp : ∀ j, (p j).Prime ∧ e j ≤ p j-1 ∧ e j*(p j-1) ≤ k ∧ 2*B+1 < p j^(e j))
    (hrank : ∀ T : Finset ι, T.card < b →
      (S.filter fun i => vector l r p a i ∈ flat (vector l r p a) T).card ≤ c) :
    (S.card - c).choose b ≤ ((range (2 * primorial Y)).filter isRecord).card :=
  ((choose_bound _ hrank).trans (exchange_sums h hk hb hz hw hp)).trans
    (card_le_card (localRecords_subset Y B))

end RecordPairs
