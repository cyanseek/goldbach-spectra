module

public import RecordOverlap

/-! # Small missing primes of a sparsely totient number -/
@[expose] public section
noncomputable section
open Finset Nat SmoothModulus SparseTotient RecordExchange RecordOverlap
open scoped Classical

namespace RecordCases

variable {n z p q a : ℕ}

lemma support {s : Finset ℕ} (hs : s ⊆ n.primeFactors) (ha : 0 < a)
    (hall : ∀ q ∈ s, q ∣ a) : (∏ q ∈ s, q) ∣ a := by
  have hsub : s ⊆ a.primeFactors := fun q h =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (hs h),hall q h,ha.ne'⟩
  exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)

lemma rad_le (ha : 0 < a) (hall : ∀ q ∈ n.primeFactors, q ∣ a) : rad n ≤ a :=
  Nat.le_of_dvd ha (support (Subset.refl _) ha hall)

lemma check_prime (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hq : q ∈ n.primeFactors) :
    q.Prime ∧ q < p^2 ∧ q-1 < (p-1)*(q/p+1) :=
  ⟨Nat.prime_of_mem_primeFactors hq, small_prime hn hp hm hq,
    by simpa only [one_mul] using single hn hp hm (one_dvd _) hq⟩

lemma even_record (hn : Record n) : 2 ∣ n := by
  by_contra h
  have hv := factor hn (by decide : Nat.Prime 2) h (one_dvd _)
  norm_num at hv

lemma three (hn : Record n) (hle : 2 < n) : 3 ∣ n := by
  by_contra h
  have hq (q : ℕ) (hq : q ∈ n.primeFactors) : q ∣ 2 := by
    obtain ⟨hp,hq',hc⟩ := check_prime hn (by decide : Nat.Prime 3) h hq
    have hne : q ≠ 3 := by rintro rfl; exact h (Nat.mem_primeFactors.mp hq).2.1
    have hh : ∀ i : Fin 9, i.val.Prime → i.val ≠ 3 → i.val-1 < 2*(i.val/3+1) → i.val ∣ 2 := by decide
    exact hh ⟨q,hq'⟩ hp hne hc
  have hr := rad_le (by decide : 0 < 2) hq
  have hu := factor hn (by decide : Nat.Prime 3) h (dvd_refl _)
  have hv : ¬ 2 ∣ rep n := fun hd => h (force_of hn (by decide) hd (by decide))
  have hw : ¬ 3 ∣ rep n := fun hd => h (hd.trans (rep_dvd _))
  have hj : rep n ≤ 1 := by omega
  have ht := Nat.mul_le_mul hj hr
  rw [split_n] at ht
  omega

lemma options_five (hn : Record n) (hm : ¬ 5 ∣ n) (hq : q ∈ n.primeFactors) :
    q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 := by
  obtain ⟨hp,hq',hc⟩ := check_prime hn (by decide : Nat.Prime 5) hm hq
  have hne : q ≠ 5 := by rintro rfl; exact hm (Nat.mem_primeFactors.mp hq).2.1
  have hh : ∀ i : Fin 25, (i.val).Prime → i.val ≠ 5 →
      i.val-1 < 4*(i.val/5+1) → i.val = 2 ∨ i.val = 3 ∨ i.val = 7 ∨ i.val = 11 := by decide
  exact hh ⟨q,hq'⟩ hp hne hc

lemma five_bound (hn : Record n) (hm : ¬5 ∣ n) :
    n ≤ 798 ∧ (¬ 7 ∣ n → n ≤ 66) := by
  have hr : rep n ≤ 11 := by
    have hh := factor hn (by decide : Nat.Prime 5) hm (dvd_refl _)
    have hn' : ¬ 5 ∣ rep n := fun hd => hm (hd.trans (rep_dvd _))
    omega
  by_cases h : 11 ∣ n
  · have hh := single hn (by decide : Nat.Prime 5) hm (dvd_refl _)
      (prime_mem hn (by decide : Nat.Prime 11) h)
    have hl : rep n ≤ 1 := by omega
    have h₁ : rad n ≤ 462 := by
      apply rad_le (by decide)
      intro q hq
      rcases options_five hn hm hq with rfl|rfl|rfl|rfl <;> decide
    have h₂ := Nat.mul_le_mul hl h₁
    rw [split_n] at h₂
    refine ⟨by omega, fun h7 => ?_⟩
    have h₃ : rad n ≤ 66 := by
      apply rad_le (by decide)
      intro q hq
      have hd := (Nat.mem_primeFactors.mp hq).2.1
      rcases options_five hn hm hq with rfl|rfl|rfl|rfl <;> first | decide | contradiction
    exact (split_n n).symm.trans_le (Nat.mul_le_mul hl h₃)
  · have h₁ : rad n ≤ 42 := by
      apply rad_le (by decide)
      intro q hq
      have hd := (Nat.mem_primeFactors.mp hq).2.1
      rcases options_five hn hm hq with rfl|rfl|rfl|rfl <;> first | decide | contradiction
    have h₂ := Nat.mul_le_mul hr h₁
    rw [split_n] at h₂
    refine ⟨by omega, fun h7 => ?_⟩
    have h₃ : rad n ≤ 6 := by
      apply rad_le (by decide)
      intro q hq
      have hd := (Nat.mem_primeFactors.mp hq).2.1
      rcases options_five hn hm hq with rfl|rfl|rfl|rfl <;> first | decide | contradiction
    exact (split_n n).symm.trans_le (Nat.mul_le_mul hr h₃)

lemma options_seven (hn : Record n) (hm : ¬7 ∣ n) (hq : q ∈ n.primeFactors) :
    q ∣ 30 ∨ q = 11 ∨ 17 ≤ q := by
  obtain ⟨hp,hq',hc⟩ := check_prime hn (by decide : Nat.Prime 7) hm hq
  have hne : q ≠ 7 := by rintro rfl; exact hm (Nat.mem_primeFactors.mp hq).2.1
  by_cases hv : 17 ≤ q
  · exact .inr (.inr hv)
  have hh : ∀ i : Fin 17, (i.val).Prime → i.val ≠ 7 →
      i.val-1 < 6*(i.val/7+1) → i.val ∣ 30 ∨ i.val = 11 := by decide
  exact (hh ⟨q,by omega⟩ hp hne hc).imp_right Or.inl

lemma one_seventeen {u v : ℕ} (hn : Record n) (hm : ¬7 ∣ n)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors)
    (h₁ : 17 ≤ u) (h₂ : 17 ≤ v) : u = v := by
  by_contra hne
  have h := linear (by decide : Nat.Prime 7) (pair hn (by decide) hm hu hv hne)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ u)
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ v)
  rw [hb,hc,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  norm_num at h
  nlinarith [Nat.mul_le_mul h₁ h₂, Nat.mul_le_mul_left u h₂, Nat.mul_le_mul_right v h₁]

lemma seven_general (hn : Record n) (hm : ¬7 ∣ n) (ha : 0 < a)
    (hs : ∀ q ∈ n.primeFactors, q < 17 → q ∣ a) : n ≤ 69*a := by
  by_cases h : ∀ q ∈ n.primeFactors, q < 17
  · have hr := rad_le ha (fun q hq => hs q hq (h q hq))
    have hh := repeat_lt hn (by decide : Nat.Prime 7) hm
    exact (split_n n).symm.trans_le (Nat.mul_le_mul (by omega : rep n ≤ 69) hr)
  push Not at h
  obtain ⟨q,hq,hq'⟩ := h
  have hu : ∏ p ∈ n.primeFactors.erase q, p ≤ a := by
    apply Nat.le_of_dvd ha
    refine support (erase_subset _ _) ha ?_
    intro p h
    obtain ⟨hne,hp⟩ := mem_erase.mp h
    apply hs _ hp
    exact lt_of_not_ge fun h' => hne (one_seventeen hn hm hp hq h' hq')
  have hb : rep n*q ≤ 69 := by
    have hc := single_lt hn (by decide : Nat.Prime 7) hm hq
    have := Nat.mul_le_mul_left (rep n) hq'
    omega
  have hh := Nat.mul_le_mul hb hu
  rw [mul_assoc, mul_prod_erase _ (fun i : ℕ => i) hq] at hh
  exact (split_n n).symm.trans_le hh

lemma seven_bound (hn : Record n) (hm : ¬7 ∣ n) :
    n ≤ 22770 ∧ (¬11 ∣ n → n ≤ 2070) := by
  constructor
  · apply seven_general hn hm (by decide : 0 < 330)
    intro q hq hlt
    rcases options_seven hn hm hq with h|rfl|h
    · exact h.trans (by decide)
    · decide
    · omega
  · intro h11
    apply seven_general hn hm (by decide : 0 < 30)
    intro q hq hlt
    rcases options_seven hn hm hq with h|rfl|h
    · exact h
    · exact (h11 (Nat.mem_primeFactors.mp hq).2.1).elim
    · omega

set_option maxRecDepth 4096 in
lemma three_misses (hn : Record n) (h22 : 22 * primorial 22 ≤ n)
    (h11 : ¬11 ∣ n) (h13 : ¬13 ∣ n) (h17 : ¬17 ∣ n) : False := by
  let y := threshold n
  have hy : 22 ≤ y := threshold_grows _ _ h22
  have ht : 1 ≤ y := by omega
  have missing (p : ℕ) (hl : p ≤ 22) (hp : p.Prime) (h : ¬p ∣ n) :
      p ∈ missed n y := mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hl.trans hy,hp⟩, fun hm => h (Nat.mem_primeFactors.mp hm).2.1⟩
  have hsub : ({11,13,17} : Finset ℕ) ⊆ missed n y :=
    insert_subset (missing 11 (by decide) (by decide) h11)
      (insert_subset (missing 13 (by decide) (by decide) h13)
        (singleton_subset_iff.mpr (missing 17 (by decide) (by decide) h17)))
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun p => loss y p-1)
    hsub (fun _ hm _ => sub_nonneg.mpr (loss_one hm))
  have hg : 0 ≤ ∑ p ∈ extra n y, (gain y p-1) :=
    sum_nonneg fun _ h => sub_nonneg.mpr (gain_one ht h)
  have hh : (∑ p ∈ ({11,13,17} : Finset ℕ), (loss y p-1)) < (1+1/(y:ℚ))^2-1 :=
    (hl.trans (le_add_of_nonneg_right hg)).trans_lt (total_cost hn.localize rfl)
  have hy' : (22:ℚ) ≤ y := by exact_mod_cast hy
  have hr : 22/23 ≤ r y := by
    unfold r
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hu : (1+1/(y:ℚ))^2 ≤ (1+1/22:ℚ)^2 := by gcongr
  have bad := hh.trans_le (sub_le_sub hu (le_refl 1))
  norm_num [loss,density,div_eq_mul_inv] at bad
  linarith only [hr,bad]

end RecordCases
