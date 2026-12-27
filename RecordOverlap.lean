module

public import Exchange

/-! # Records with squared common prime divisors -/
@[expose] public section
noncomputable section

open Finset Nat SparseTotient RecordExchange
open scoped Classical

namespace RecordOverlap

/-- The arithmetic constraints forced by n = x+y and z = xy. -/
structure Compatible (n z : ℕ) : Prop where
  left : Record n
  right : Record z
  size : 4*z ≤ n^2
  common : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ z → p ∣ rep z

variable {x y n z p q d : ℕ}

lemma compatible_of_sum_product (hs : Record (x+y)) (hm : Record (x*y)) :
    Compatible (x+y) (x*y) := by
  refine ⟨hs,hm,by nlinarith [sq_nonneg ((x:ℤ)-y)],?_⟩
  intro p hp h1 h2
  have hxy : p ∣ x ∧ p ∣ y := by
    rcases hp.dvd_mul.mp h2 with hx|hy
    · exact ⟨hx,(Nat.dvd_add_right hx).mp h1⟩
    · exact ⟨(Nat.dvd_add_left hy).mp h1,hy⟩
  have h : p^2 ∣ rep (x*y)*rad (x*y) := by
    rw [split_n,pow_two]
    exact Nat.mul_dvd_mul hxy.1 hxy.2
  by_contra hc
  have hh := ((hp.coprime_iff_not_dvd.mpr hc).pow_left 2).dvd_of_dvd_mul_left h
  rw [pow_two] at hh
  exact hp.ne_one (Nat.isUnit_iff.mp (Nat.squarefree_prod_primeFactors (x*y) p hh))

lemma prime_mem (hn : Record n) (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,hd,hn.1.ne'⟩

lemma rad_dvd (hn : Record n) (hp : p.Prime) (hd : p ∣ n) : p ∣ rad n :=
  dvd_prod_of_mem (fun i => i) (prime_mem hn hp hd)

lemma force (hz : Record z) (hp : p.Prime) (h : p*(p-1) ≤ rep z) : p ∣ z := by
  by_contra he
  exact (repeat_lt hz hp he).not_ge h

lemma force_of (hz : Record z) (hp : p.Prime) (hd : d ∣ rep z)
    (h : (p-1) * (d/p+1) ≤ d) : p ∣ z := by
  by_contra he
  exact (factor hz hp he hd).not_ge h

lemma primorial_forced (hz : Record z) (hq : q*q ≤ rep z) :
    primorial q ≤ rad z := by
  have hsub : q.primesLE ⊆ z.primeFactors := by
    intro p h
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp h
    exact prime_mem hz hp (force hz hp ((Nat.mul_le_mul hle
      ((Nat.sub_le p 1).trans hle)).trans hq))
  rw [primorial_eq_prod_primesLE]
  exact Nat.le_of_dvd (rad_pos z) (prod_dvd_prod_of_subset _ _ _ hsub)

lemma primorial_step (q : ℕ) (hq : 2 ≤ q) :
    (q/2+1) * primorial (q/2) ≤ primorial q := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (q/2) (by omega)
  have hsub : insert p (q/2).primesLE ⊆ q.primesLE := by
    apply insert_subset (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
    intro i hi
    obtain ⟨hi',hh⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨by omega,hh⟩
  have hn : p ∉ (q/2).primesLE := fun h => hl.not_ge (Nat.mem_primesLE.mp h).1
  refine (Nat.mul_le_mul_right (primorial (q/2)) hl).trans ?_
  refine Nat.le_of_dvd (primorial_pos _) ?_
  rw [primorial_eq_prod_primesLE, primorial_eq_prod_primesLE, ← prod_insert (f := fun x : ℕ => x) hn]
  exact prod_dvd_prod_of_subset _ _ _ hsub

set_option maxRecDepth 4096 in
lemma primorial_lower {m k c a : ℕ} (hm : 0 < m) (ha : m ≤ a)
    (hk : 2^k ≤ a) (hbase : c*(2*a)^k ≤ primorial m) (q : ℕ) (hq : m ≤ q) :
    c*(q+1)^k ≤ primorial q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hl : q < 2*a
    · exact (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hl k)).trans
        (hbase.trans (primorial_mono hq))
    have hh := ih (q/2) (by omega) (by omega)
    calc
      _ ≤ c*(2*(q/2+1))^k := by gcongr; omega
      _ = 2^k*(c*(q/2+1)^k) := by rw [mul_pow]; ring
      _ ≤ (q/2+1)*primorial (q/2) := Nat.mul_le_mul (by omega) hh
      _ ≤ _ := primorial_step q (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma primorial_square (q : ℕ) (hq : 16 ≤ q) : 9*(q+1)^2 ≤ primorial q :=
  primorial_lower (a:=16) (by decide : 0 < 16) (by decide) (by decide) (by decide) q hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma primorial_sixth (q : ℕ) (hq : 48 ≤ q) : (q+1)^6 ≤ primorial q := by
  simpa only [one_mul] using
    primorial_lower (m:=48) (k:=6) (c:=1) (a:=64) (by decide) (by decide)
      (by decide) (by decide) q hq

lemma small_missing (h : Compatible n z) (hd : 2310 ≤ rep z) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ n ∧ 3*p ≤ (rep z).sqrt := by
  let t := (rep z).sqrt
  have ht : 48 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hq := primorial_square (t/3) (by omega)
  by_contra! he
  have hsub : (t/3).primesLE ⊆ (rep z).primeFactors := by
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
    have hn : p ∣ n := by
      by_contra hh
      have := he p hp' hh
      dsimp [t] at *
      omega
    have hm : p ∣ z := force h.right hp' (le_trans
      (Nat.mul_le_mul (by omega : p ≤ t) (by omega : p - 1 ≤ t)) (Nat.sqrt_le _))
    exact Nat.mem_primeFactors.mpr ⟨hp', h.common _ hp' hn hm, (rep_pos h.right.1).ne'⟩
  have hu : primorial (t/3) ≤ rep z := by
    rw [primorial_eq_prod_primesLE]
    exact Nat.le_of_dvd (rep_pos h.right.1)
      ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))
  have hv : rep z < (t+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have ha : (t+1)^2 ≤ 9*(t/3+1)^2 := by
    rw [show 9 = 3^2 by rfl, ← mul_pow]
    gcongr
    omega
  exact hv.not_ge (ha.trans (hq.trans hu))

lemma common_bound (h : Compatible n z) (s : Finset ℕ) (hs : s ⊆ n.primeFactors)
    (hall : ∀ p ∈ s, p ∣ z) : ∏ p ∈ s, p ≤ rep z := by
  have hsub : s ⊆ (rep z).primeFactors := by
    intro p hp
    obtain ⟨ht,hd,_⟩ := Nat.mem_primeFactors.mp (hs hp)
    exact Nat.mem_primeFactors.mpr
      ⟨ht,h.common _ ht hd (hall _ hp),(rep_pos h.right.1).ne'⟩
  exact Nat.le_of_dvd (rep_pos h.right.1)
    ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _))

lemma sum_bound (h : Compatible n z) (hp : p.Prime) (hm : ¬p ∣ n)
    (hsmall : 3*p ≤ (rep z).sqrt) : n ≤ 2 * rep z ^ 2 := by
  have hq (q : ℕ) (hq : q ∈ n.primeFactors) (he : ¬ q ∣ z) :
      3*p ≤ q := by
    by_contra! hh
    have ht := (hh.le.trans hsmall)
    exact he (force h.right (Nat.prime_of_mem_primeFactors hq)
      ((Nat.mul_le_mul ht ((Nat.sub_le _ _).trans ht)).trans (Nat.sqrt_le _)))
  have hpp : p*(p-1) ≤ rep z :=
    (Nat.mul_le_mul (by omega : p ≤ (rep z).sqrt) (by omega)).trans (Nat.sqrt_le _)
  by_cases hall : ∀ q ∈ n.primeFactors, q ∣ z
  · have hrad : rad n ≤ rep z := common_bound h _ (Subset.refl _) hall
    calc
      _ = rep n * rad n := (split_n n).symm
      _ ≤ rep z * rep z := Nat.mul_le_mul ((repeat_lt h.left hp hm).le.trans hpp) hrad
      _ ≤ _ := by rw [pow_two]; omega
  push Not at hall
  obtain ⟨q,hmq,hqz⟩ := hall
  have hg := hq q hmq hqz
  have he : ∏ u ∈ n.primeFactors.erase q, u ≤ rep z := by
    apply common_bound h _ (erase_subset _ _)
    intro u hu
    obtain ⟨hne,hum⟩ := mem_erase.mp hu
    by_contra hh
    exact hne (unique_large h.left hp hm hum hmq (hq _ hum hh) hg)
  have hr : rep n*q ≤ 2*rep z := by
    have hf := single_lt h.left hp hm hmq
    have ht := Nat.mul_le_mul_left (rep n) hg
    nlinarith
  calc
    _ = (rep n * q) * ∏ u ∈ n.primeFactors.erase q, u := by
      rw [mul_assoc, mul_prod_erase _ (fun x : ℕ => x) hmq]
      exact (split_n n).symm
    _ ≤ 2*rep z * rep z := Nat.mul_le_mul hr he
    _ = _ := by ring

theorem bounded_repeat (h : Compatible n z) : rep z < 2310 := by
  by_contra! hd
  obtain ⟨p,hp,hm,hs⟩ := small_missing h hd
  have hsize := Nat.pow_le_pow_left (sum_bound h hp hm hs) 2
  have ht : 48 ≤ (rep z).sqrt := Nat.le_sqrt.mpr (by omega)
  have he : rep z < ((rep z).sqrt+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt _
  have ha : rep z ^ 3 < rad z := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left he (by decide : 3 ≠ 0))
    rw [← pow_mul]
    exact (primorial_sixth _ ht).trans (primorial_forced h.right (Nat.sqrt_le _))
  have hh : rep z ^ 4 < z := by
    rw [pow_succ,mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left ha (rep_pos h.right.1)).trans_eq (split_n z)
  nlinarith [h.size]

end RecordOverlap
