module

public import Mathlib

/-!
# Finite estimates for simultaneous quadratic windows

The energy argument uses a count of differences of integer squares.
The two matrix estimates allow arbitrary real test weights.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace ResidueBudget

lemma square_difference {K : Type*} [CommRing K] (x h : K) :
    ((x+h)^2-x^2)^2=2*h^2*((x+h)^2+x^2)-h^4 := by
  ring

lemma difference_injective {K : Type*} [Field K] {h : K}
    (h₂ : (2:K) ≠ 0) (hh : h ≠ 0) :
    Function.Injective (fun x : K => (x+h)^2-x^2) := by
  intro x y he
  apply (mul_right_inj' (mul_ne_zero h₂ hh)).mp
  dsimp only at he
  linear_combination he

lemma count_square {ι : Type*} {s : Finset ι} {n : ι → ℤ}
    (hi : Set.InjOn n ↑s) (x : ι) :
    (s.filter (fun y => (n x)^2-(n y)^2=0)).card ≤ 2 := by
  let t := s.filter (fun y => (n x)^2-(n y)^2=0)
  have ht : t.image n ⊆ {n x,-n x} := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    have h := (sub_eq_zero.mp (mem_filter.mp hy).2).symm
    simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp h
  have hn : Set.InjOn n ↑t := hi.mono (show ↑t ⊆ (↑s:Set ι) from fun _ hy =>
    (mem_filter.mp hy).1)
  change t.card ≤ 2
  rw [← card_image_of_injOn hn]
  exact (card_le_card ht).trans card_le_two

theorem count_differences {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (hi : Set.InjOn n ↑s) (D : Finset ℤ) (B : ℕ)
    (hD : ∀ x ∈ s, ∀ y ∈ s, (n x)^2-(n y)^2 ≠ 0 → (n x)^2-(n y)^2 ∈ D)
    (hb : ∀ d ∈ D, ((s ×ˢ s).filter (fun xy => (n xy.1)^2-(n xy.2)^2=d)).card ≤ B) :
    s.card^2 ≤ 2*s.card+D.card*B := by
  let d := fun xy : ι × ι => (n xy.1)^2-(n xy.2)^2
  let z := (s ×ˢ s).filter (fun xy => d xy=0)
  let w := (s ×ˢ s).filter (fun xy => d xy≠0)
  have hz : z.card ≤ 2*s.card := by
    have hm : Set.MapsTo (fun p : ι × ι => p.1) ↑z ↑s := by
      intro xy h
      change xy ∈ z at h
      exact (mem_product.mp (mem_filter.mp h).1).1
    rw [card_eq_sum_card_fiberwise hm, mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    have hs : z.filter (fun xy => xy.1=i) ⊆
        (s.filter (fun y => (n i)^2-(n y)^2=0)).image (fun y => (i,y)) := by
      rintro ⟨x,y⟩ h
      obtain ⟨hh,he⟩ := mem_filter.mp h
      change x=i at he
      subst x
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hh).1).2,
        (mem_filter.mp hh).2⟩,rfl⟩
    exact ((card_le_card hs).trans card_image_le).trans (count_square hi i)
  have hw : w.card ≤ D.card*B := by
    have hm : Set.MapsTo d ↑w ↑D := by
      rintro ⟨x,y⟩ h
      obtain ⟨hh,he⟩ := mem_filter.mp h
      have ht := mem_product.mp hh
      exact hD x ht.1 y ht.2 he
    rw [card_eq_sum_card_fiberwise hm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    exact fun i h => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hb i h)
  have hsum : z.card+w.card=s.card^2 := by
    rw [sq,← card_product]
    exact card_filter_add_card_filter_not (fun xy => d xy=0)
  omega

def count {K : Type*} [AddCommGroup K] (A : Finset K) (h : K) :=
  ((A ×ˢ A).filter fun xy => xy.2 - xy.1 = h).card

lemma count_sum {K : Type*} [AddCommGroup K] [Fintype K] (A : Finset K) :
    ∑ h, (count A h:ℝ) = (A.card:ℝ)^2 := by
  have hm : Set.MapsTo (fun xy : K × K => xy.2 - xy.1) ↑(A ×ˢ A) ↑(univ : Finset K) :=
    fun _ _ => mem_univ _
  have he := card_eq_sum_card_fiberwise hm
  rw [card_product, ← sq] at he
  unfold count
  exact_mod_cast he.symm

lemma count_eq {K : Type*} [AddCommGroup K] (A : Finset K) (h : K) :
    count A h = (A.filter fun x => x+h ∈ A).card := by
  let t := A.filter fun x => x+h ∈ A
  have he : ((A ×ˢ A).filter fun xy => xy.2 - xy.1 = h) = t.image (fun x => (x,x+h)) := by
    ext ⟨x,y⟩
    simp only [t,mem_filter,mem_product,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,he⟩
      have h' : x+h=y := by rw [← he]; abel
      exact ⟨x,⟨hx,by rwa [h']⟩,rfl,h'⟩
    · rintro ⟨a,⟨ha,hb⟩,rfl,rfl⟩
      exact ⟨⟨ha,hb⟩,by abel⟩
  unfold count
  rw [he]
  apply card_image_of_injOn
  exact fun _ _ _ _ hh => (Prod.mk.inj hh).1

theorem energy {K : Type*} [AddCommGroup K] [Fintype K] (A : Finset K) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ t : K, t ≠ 0 →
      (count A t:ℝ)^2 ≤ 2*count A t+B) :
    ∑ t, (count A t:ℝ)^2 ≤ (A.card:ℝ)^2*(3+Real.sqrt B) := by
  have he (t : K) : (count A t:ℝ)^2 ≤
      (count A t:ℝ)*(2+Real.sqrt B)+(if t=0 then (A.card:ℝ)^2 else 0) := by
    by_cases ht : t=0
    · subst t
      simp only [count_eq,add_zero,filter_mem_eq_inter,inter_self,ite_true]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right ht,add_zero]
    have he' : (count A t:ℝ) ≤ 2+Real.sqrt B := by
      by_contra! hh
      have h₁ : 0 < (count A t:ℝ)-2-Real.sqrt B := by linarith
      have h₂ : 0 < (count A t:ℝ)+Real.sqrt B := by linarith [Real.sqrt_nonneg B]
      nlinarith only [h t ht,Real.sq_sqrt hB, Real.sqrt_nonneg B,mul_pos h₁ h₂]
    rw [sq]
    exact mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)
  apply (sum_le_sum (fun t _ => he t)).trans
  rw [sum_add_distrib,← sum_mul,count_sum]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact le_of_eq (by ring)

lemma sum_square {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ s.card * ∑ i ∈ s, (a i)^2 := by
  have he := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using he

lemma row {ι : Type*} (s : Finset ι) (a : ι → ℝ) {B : ℝ}
    (h : ∑ i ∈ s, (a i)^4 ≤ B) :
    ∑ i ∈ s, (a i)^2 ≤ Real.sqrt (s.card*B) := by
  apply Real.le_sqrt_of_sq_le
  have he := sum_square s (fun i => (a i)^2)
  simpa only [← pow_mul] using he.trans (mul_le_mul_of_nonneg_left
    (by simpa only [← pow_mul] using h) (Nat.cast_nonneg _))

theorem cross {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ι → ι → ℝ)
    {B : ℝ} (h : ∀ i ∈ s, ∑ j ∈ s, (b i j)^4 ≤ B) :
    (∑ i ∈ s, ∑ j ∈ s, |a i * b i j| * |a j * b j i|) ≤
    Real.sqrt (s.card*B) * ∑ i ∈ s, (a i)^2 := by
  have h₁ : (∑ i ∈ s, ∑ j ∈ s, (a i * b i j)^2) ≤
      Real.sqrt (s.card*B) * ∑ i ∈ s, (a i)^2 := by
    rw [mul_comm,sum_mul]
    apply sum_le_sum
    intro i hi
    simp only [mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left (row s (b i) (h i hi)) (sq_nonneg _)
  have h₂ : (∑ i ∈ s, ∑ j ∈ s, (a j * b j i)^2) ≤
      Real.sqrt (s.card*B) * ∑ i ∈ s, (a i)^2 := by
    rw [sum_comm]
    exact h₁
  have he (i j : ι) : 2*(|a i * b i j| * |a j * b j i|) ≤
      (a i * b i j)^2+(a j * b j i)^2 := by
    have ht := sq_nonneg (|a i * b i j|-|a j * b j i|)
    rw [sub_sq,sq_abs,sq_abs] at ht
    linarith
  have h₃ := sum_le_sum (s:=s) fun i _ => sum_le_sum (s:=s) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum] at h₃
  linarith

theorem dual {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (h : ∀ a : ι → ℝ, (∑ x ∈ t, (∑ i ∈ s, a i*f i x)^2)
      ≤ W * ∑ i ∈ s, (a i)^2) :
    (∑ i ∈ s, (∑ x ∈ t, f i x)^2) ≤ t.card * W := by
  let a := fun i => ∑ x ∈ t, f i x
  have hm := (sum_square t (fun x => ∑ i ∈ s, a i*f i x)).trans
    (mul_le_mul_of_nonneg_left (h a) (Nat.cast_nonneg _))
  have he : (∑ x ∈ t, ∑ i ∈ s, a i*f i x) = ∑ i ∈ s, (a i)^2 := by
    rw [sum_comm]
    simp only [← mul_sum,a,sq]
  rw [he, sq, ← mul_assoc] at hm
  by_cases hw : 0 < ∑ i ∈ s, (a i)^2
  · exact le_of_mul_le_mul_right hm hw
  · exact (le_of_not_gt hw).trans (mul_nonneg (Nat.cast_nonneg _) hW)

theorem many {ι : Type*} (s : Finset ι) (a : ι → ℝ) {T B D : ℝ}
    (ht : 0 ≤ T) (hd : s.card*T ≤ D)
    (h : D ≤ ∑ i ∈ s, a i)
    (hu : ∑ i ∈ s, (a i)^2 ≤ B) :
    (D - s.card*T)^2 ≤ ((s.filter fun i => T < a i).card:ℝ)*B := by
  let z := s.filter fun i => T < a i
  have h₀ : D ≤ s.card*T+∑ i ∈ z, a i := by
    apply h.trans
    unfold z
    rw [sum_filter,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_left ht
    · simp only [add_zero]
      exact le_of_not_gt ‹¬T < a i›
  have hs : (D - s.card*T)^2 ≤ (∑ i ∈ z,a i)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hd) (by linarith only [h₀]) 2
  refine (hs.trans (sum_square z a)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (show z ⊆ s from filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)).trans hu) (Nat.cast_nonneg _)

def clip (t : ℝ) := max (-1) (min 1 t)

theorem clip_gain (t : ℝ) : t^2-t^4 ≤ t*clip t := by
  unfold clip
  by_cases h : 1 ≤ t
  · rw [min_eq_left h,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    have hs : 1 ≤ t^2 := one_le_pow₀ h
    have he : t^2 ≤ t^4 := by nlinarith [sq_nonneg (t^2-1)]
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : -1 ≤ t
    · rw [max_eq_right h']
      nlinarith [sq_nonneg (t^2)]
    · rw [max_eq_left (le_of_not_ge h')]
      have hs : 1 ≤ t^2 := by nlinarith [sq_nonneg (t+1)]
      have he : t^2 ≤ t^4 := by nlinarith [sq_nonneg (t^2-1)]
      linarith

theorem mean_gain {ι : Type*} (s : Finset ι) (a : ι → ℝ) {δ p : ℝ}
    (hδ : 0 ≤ δ) (h₁ : ∑ i ∈ s, a i = 0)
    (h₂ : (s.card:ℝ)/128 ≤ ∑ i ∈ s, (a i)^2)
    (h₄ : ∑ i ∈ s, (a i)^4 ≤ (s.card:ℝ)/256) :
    (∑ i ∈ s, (p-δ*clip (a i))*a i) ≤ -δ*(s.card:ℝ)/256 := by
  have h₅ := sum_le_sum (s:=s) fun i _ => clip_gain (a i)
  rw [sum_sub_distrib] at h₅
  have h₆ : (s.card:ℝ)/256 ≤ ∑ i ∈ s,a i * clip (a i) := by linarith only [h₂,h₄,h₅]
  have he (i : ι) : (p-δ*clip (a i))*a i = p*a i-δ*(a i*clip (a i)) := by ring
  simp only [he,sum_sub_distrib,← mul_sum,h₁,mul_zero]
  linarith only [mul_le_mul_of_nonneg_left h₆ hδ]

end ResidueBudget
