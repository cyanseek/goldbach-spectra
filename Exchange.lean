module

public import SparseTotient

/-! # Exchanges in a strict future minimum of Euler's totient -/
@[expose] public section
noncomputable section

open Finset Nat SmoothModulus SparseTotient
open scoped Classical

namespace RecordExchange

variable {n p d q u v x y : ℕ} {s : Finset ℕ}

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
def rep (n : ℕ) := n / rad n

lemma rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma split_n (n : ℕ) : rep n * rad n = n :=
  Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)

lemma rep_pos (h : 0 < n) : 0 < rep n :=
  Nat.pos_of_ne_zero fun he => by have hh := split_n n; rw [he,zero_mul] at hh; exact h.ne hh

lemma rep_dvd (n : ℕ) : rep n ∣ n := ⟨rad n, (split_n n).symm⟩

lemma phi_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a * b).totient ≤ a * b.totient := by
  have h := ratio_anti (dvd_mul_left b a) (Nat.mul_pos ha hb).ne'
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ (a*b : ℕ))
  rw [← ratio_mul, Nat.cast_mul, mul_assoc, ← ratio_mul] at h'
  exact_mod_cast h'

lemma phi_set (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p-1) := by
  have h := reduced_product (∏ p ∈ s, p)
  rw [Nat.primeFactors_prod hs, ← Nat.cast_prod, ← ratio_mul] at h
  have hh : ((∏ p ∈ s, (p-1) : ℕ) : ℚ) = ((∏ p ∈ s, p).totient : ℚ) := by
    rw [← h,Nat.cast_prod]
    exact prod_congr rfl fun p hp => Nat.cast_sub (hs p hp).one_le |>.trans (by simp)
  exact_mod_cast hh.symm

lemma phi_eq (n : ℕ) : n.totient = rep n * ∏ p ∈ n.primeFactors, (p-1) := by
  have hr : ratio (rad n) = ratio n := by
    simp only [ratio, rad, Nat.primeFactors_prod_primeFactors]
  have he : (n.totient : ℚ) = (rep n : ℚ) * (rad n).totient := by
    rw [ratio_mul, ratio_mul, hr, ← mul_assoc, ← Nat.cast_mul, split_n]
  have he' : n.totient = rep n * (rad n).totient := by exact_mod_cast he
  rw [he',rad,phi_set (fun _ h => Nat.prime_of_mem_primeFactors h)]

/-- Delete the primes in s and a divisor d of the repeat factor. Replace them
by the next multiple of a missing prime p. -/
theorem exchange (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hd : d ∣ rep n) (hs : s ⊆ n.primeFactors) :
    d * (∏ q ∈ s, (q-1)) < (p-1) * (d * (∏ q ∈ s, q) / p + 1) := by
  let t := n.primeFactors \ s
  have ht : ∀ q ∈ t, Nat.Prime q :=
    fun _ h => Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  let a := rep n / d
  let b := d * (∏ q ∈ s, q) / p + 1
  have he : a*d = rep n := Nat.div_mul_cancel hd
  have ha : 0 < a := Nat.pos_of_ne_zero fun h =>
    (rep_pos hn.1).ne' (by rw [← he,h,zero_mul])
  have hb : 0 < b := Nat.succ_pos _
  have hT : 0 < ∏ q ∈ t, q := prod_pos fun _ h => (ht _ h).pos
  have hpm : p ∉ t := fun h => hm (Nat.mem_primeFactors.mp (mem_sdiff.mp h).1).2.1
  have hsplit : n = a * (∏ q ∈ t, q) * (d * (∏ q ∈ s, q)) := by
    calc
      n = a*d * ((∏ q ∈ t, q) * ∏ q ∈ s, q) := by
        rw [he, show (∏ q ∈ t, q) * ∏ q ∈ s, q = rad n from prod_sdiff hs, split_n]
      _ = _ := by ring
  have hf : n.totient = a * (∏ q ∈ t, (q-1)) * (d * (∏ q ∈ s, (q-1))) := by
    rw [phi_eq, ← he, ← prod_sdiff hs]
    unfold t
    ring
  have hlt : n < a*b * (∏ q ∈ insert p t, q) := by
    rw [hsplit, prod_insert hpm]
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ
      (d * ∏ q ∈ s, q) hp.pos) (Nat.mul_pos ha hT))
    unfold b
    ring
  have hj : ∀ q ∈ insert p t, Nat.Prime q := by
    intro q h
    rcases mem_insert.mp h with rfl|h
    · exact hp
    · exact ht _ h
  have hi := (hn.2 _ hlt).trans_le (phi_bound _ _ (Nat.mul_pos ha hb)
    (prod_pos fun q h => (hj q h).pos))
  rw [hf, phi_set hj, prod_insert hpm] at hi
  apply lt_of_mul_lt_mul_left' (a := a * ∏ q ∈ t, (q-1))
  exact hi.trans_eq (by dsimp [b]; ring)

theorem factor (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hd : d ∣ rep n) : d < (p-1) * (d/p + 1) := by
  simpa using exchange hn hp hm hd (empty_subset n.primeFactors)

theorem single (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hd : d ∣ rep n) (hq : q ∈ n.primeFactors) :
    d * (q-1) < (p-1) * (d*q/p + 1) := by
  simpa using exchange hn hp hm hd (singleton_subset_iff.mpr hq)

theorem pair (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors) (huv : u ≠ v) :
    (u-1)*(v-1) < (p-1) * (u*v/p + 1) := by
  have h : ({u,v} : Finset ℕ) ⊆ n.primeFactors := insert_subset hu (singleton_subset_iff.mpr hv)
  simpa [huv] using exchange hn hp hm (one_dvd _) h

theorem linear {A B : ℕ} (hp : p.Prime) (h : A < (p-1)*(B/p+1)) :
    p*A < (p-1)*(B+p) := by
  calc
    _ < p * ((p-1)*(B/p+1)) := Nat.mul_lt_mul_of_pos_left h hp.pos
    _ = (p-1)*(p*(B/p)+p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_div_le B p) p)

theorem repeat_lt (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n) :
    rep n < p*(p-1) := by
  have h := linear hp (factor hn hp hm (dvd_refl _))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp.one_le
  rw [ht, Nat.add_sub_cancel_left] at h ⊢
  nlinarith

theorem single_lt (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hq : q ∈ n.primeFactors) : rep n*q < rep n*p + p*(p-1) := by
  have h := linear hp (single hn hp hm (dvd_refl _) hq)
  have hq' := (Nat.prime_of_mem_primeFactors hq).one_le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp.one_le
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hq'
  simp only [ht,hr, Nat.add_sub_cancel_left] at h ⊢
  nlinarith

theorem small_prime (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hq : q ∈ n.primeFactors) : q < p^2 := by
  have h := linear hp (single hn hp hm (one_dvd _) hq)
  simp only [one_mul] at h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hp.one_le
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (Nat.prime_of_mem_primeFactors hq).one_le
  rw [ht,hr,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  rw [ht,hr]
  nlinarith

theorem unique_large (hn : Record n) (hp : p.Prime) (hm : ¬ p ∣ n)
    (hu : u ∈ n.primeFactors) (hv : v ∈ n.primeFactors)
    (hu' : 3*p ≤ u) (hv' : 3*p ≤ v) : u = v := by
  by_contra hne
  have h := linear hp (pair hn hp hm hu hv hne)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp.one_le
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.prime_of_mem_primeFactors hu).one_le
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (Nat.prime_of_mem_primeFactors hv).one_le
  rw [ha,hb,hc,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  have hh : u*v < p*u+p*v+p^2 := by rw [ha,hb,hc]; nlinarith
  nlinarith [Nat.mul_le_mul hu' hv',Nat.mul_le_mul_right v hu',Nat.mul_le_mul_left u hv']

end RecordExchange
