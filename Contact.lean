module

public import Mathlib

/-!
# Local arithmetic for Goldbach contact conditions

All statements are finite and have no distributional assumptions.
In particular the small-modulus valuation laws are for actual prime pairs.
-/

@[expose] public section
open Finset

namespace Contact

def pairs (N : ℕ) : Finset ℕ :=
  (Icc 1 (N-1)).filter (fun x => x.Prime ∧ (N-x).Prime)

def first (N q : ℕ) := (pairs N).filter fun x => q ∣ x-1

def both (N q : ℕ) := (pairs N).filter fun x => q ∣ x-1 ∧ q ∣ N-x+1

lemma bounds {N x : ℕ} (hx : x ∈ pairs N) : 1 ≤ x ∧ x+1 ≤ N := by
  have h := mem_Icc.mp (mem_filter.mp hx).1
  omega

lemma reflect {N x : ℕ} (hx : x ∈ pairs N) : N-x ∈ pairs N := by
  have b := bounds hx
  obtain ⟨_, hp, hq⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hq,
    by rw [show N-(N-x) = x by omega]; exact hp⟩

theorem valuation {N q : ℕ} (h : q ∣ N) : both N q = first N q := by
  ext x
  simp only [both, first, mem_filter]
  refine ⟨fun hh => ⟨hh.1,hh.2.1⟩, ?_⟩
  rintro ⟨hx, hq⟩
  have b := bounds hx
  exact ⟨hx,hq, by rw [show N-x+1 = N-(x-1) by omega]; exact Nat.dvd_sub h hq⟩

lemma product_identity {N x : ℕ} (hx : 1 ≤ x) (hy : x+1 ≤ N) :
    x*(N-2) = (x*(N-x)-1) + (x-1)^2 := by
  have hm : 1 ≤ x*(N-x) := Nat.mul_pos hx (by omega)
  have hn : 2 ≤ N := by omega
  have hu : x ≤ N := by omega
  zify [hm, hn, hu, hx]
  ring

theorem branch_entry {N p x : ℕ} (hN : N % (p^2) = 2) (hx : 1 ≤ x) (hy : x+1 ≤ N) :
    p^2 ∣ x*(N-x)-1 ↔ p ∣ x-1 := by
  have hd : p^2 ∣ N-2 := by
    have hd0 := Nat.dvd_sub_mod (n:=p^2) N
    change p^2 ∣ N - N % (p^2) at hd0
    rw [hN] at hd0
    exact hd0
  have hu := dvd_mul_of_dvd_right hd x
  rw [product_identity hx hy] at hu
  rw [← Nat.pow_dvd_pow_iff (a:=p) (b:=x-1) (n:=2) (by decide)]
  exact ⟨fun h => (Nat.dvd_add_iff_right h).mpr hu,
    fun h => (Nat.dvd_add_iff_left h).mpr hu⟩

theorem branch {N p : ℕ} (hN : N % (p^2) = 2) :
    (pairs N).filter (fun x => p^2 ∣ x*(N-x)-1) = first N p := by
  ext x
  simp only [first, mem_filter]
  exact and_congr_right fun hx => branch_entry hN (bounds hx).1 (bounds hx).2

lemma away {N p x : ℕ} (hx : x ∈ pairs N) (hp : p.Prime) (hd : p ∣ N)
    (hl : 2*p < N) : ¬p ∣ x := by
  intro h
  obtain ⟨_, hu, hv⟩ := mem_filter.mp hx
  have h₁ := (Nat.prime_dvd_prime_iff_eq hp hu).mp h
  have h₂ := (Nat.prime_dvd_prime_iff_eq hp hv).mp (Nat.dvd_sub hd h)
  omega

theorem count_two (N : ℕ) (hN : 8 ≤ N) (h : 2 ∣ N) :
    (both N 2).card = (pairs N).card := by
  rw [valuation h]
  have he : first N 2 = pairs N := by
    refine filter_true_of_mem (fun x hx => ?_)
    have b := bounds hx
    have hp := away hx Nat.prime_two h (by omega)
    omega
  rw [he]

theorem count_three_four {N q : ℕ} (hN : 8 ≤ N) (hq : q = 3 ∨ q = 4) (h : q ∣ N) :
    2 * (both N q).card = (pairs N).card := by
  have swap (x : ℕ) (hx : x ∈ pairs N) :
      q ∣ N-x-1 ↔ ¬q ∣ x-1 := by
    have b := bounds hx
    rcases hq with rfl | rfl
    · have hp := away hx Nat.prime_three h (by omega)
      omega
    · have hp := away hx Nat.prime_two (by omega) (by omega)
      omega
  rw [valuation h, first]
  have he : ((pairs N).filter fun x => q ∣ x-1).card =
      ((pairs N).filter fun x => ¬q ∣ x-1).card := by
    refine card_bij (fun x _ => N-x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,hu⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨reflect hx, fun hbad => (swap x hx).mp hbad hu⟩
    · intro x hx y hy hxy
      have h₁ := bounds (mem_filter.mp hx).1
      have h₂ := bounds (mem_filter.mp hy).1
      omega
    · intro y hy
      obtain ⟨hy,hu⟩ := mem_filter.mp hy
      have b := bounds hy
      exact ⟨N-y, mem_filter.mpr ⟨reflect hy,(swap y hy).mpr hu⟩, by omega⟩
  rw [two_mul, ← card_filter_add_card_filter_not (s:=pairs N) (fun x => q ∣ x-1)]
  exact congrArg (((pairs N).filter fun x => q ∣ x-1).card + ·) he

lemma small_dvd {g : ℕ} (h2 : ¬4 ∣ g) (h3 : ¬9 ∣ g) (h5 : ¬25 ∣ g)
    (hlarge : ∀ p : ℕ, p.Prime → 7 ≤ p → ¬p ∣ g) : g ∣ 30 := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hd
  by_cases hk : k = 0
  · simp [hk]
  have hpg : p ∣ g := (dvd_pow_self p hk).trans hd
  have ht : p < 7 := lt_of_not_ge fun h => hlarge p hp h hpg
  have hsmall : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p <;> norm_num at *
  by_cases he : k = 1
  · rw [he, pow_one]
    rcases hsmall with rfl | rfl | rfl <;> decide
  have hsq : p^2 ∣ g := (pow_dvd_pow p (show 2 ≤ k by omega)).trans hd
  rcases hsmall with rfl | rfl | rfl
  · exact (h2 hsq).elim
  · exact (h3 hsq).elim
  · exact (h5 hsq).elim

theorem neighbour {N x : ℕ} (hn : 12 ≤ N) (hl : N ≤ 3*x) (hu : 3*x ≤ 2*N)
    (hx : x%4 = 3) (h3 : ¬9 ∣ x-1) (h5 : ¬25 ∣ x-1)
    (hlarge : ∀ p : ℕ, p.Prime → 7 ≤ p → p ∣ N → ¬p ∣ x-1) :
    N^2 ≤ 360 * Nat.lcm (x-1) (N-x+1) := by
  let g := Nat.gcd (x-1) (N-x+1)
  have hleft : g ∣ x-1 := Nat.gcd_dvd_left ..
  have hn' : g ∣ N := by
    have h := Nat.dvd_add hleft (Nat.gcd_dvd_right (x-1) (N-x+1))
    rwa [show x-1+(N-x+1) = N by omega] at h
  have hd : g ∣ 30 := by
    refine small_dvd (fun h => ?_) (fun h => h3 (h.trans hleft))
      (fun h => h5 (h.trans hleft)) ?_
    · have := h.trans hleft
      omega
    · intro p hp h7 h
      exact hlarge p hp h7 (h.trans hn') (h.trans hleft)
  have hg := Nat.le_of_dvd (show 0 < (30:ℕ) by decide) hd
  calc
    N^2 = N*N := sq N
    _ ≤ (4*(x-1)) * (3*(N-x+1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 12 * ((x-1)*(N-x+1)) := by ring
    _ = (12*g) * Nat.lcm (x-1) (N-x+1) := by
      rw [mul_assoc 12 g, show g * _ = _ from Nat.gcd_mul_lcm (x-1) (N-x+1)]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A positive-definite quadratic representation is determined by its
primitive root residue. No squarefreeness is needed for this injectivity. -/
theorem same_root {n m x y u v : ℤ} (hn : 0 < n) (hm : 0 < m)
    (hx : 0 ≤ x) (hy : 0 < y) (hu : 0 ≤ u) (hv : 0 < v)
    (h₁ : x^2+m*y^2=n) (h₂ : u^2+m*v^2=n) (hd : n ∣ x*v-u*y) :
    x=u ∧ y=v := by
  have hid : (x*u+m*y*v)^2 + m*(x*v-u*y)^2 = n^2 := by
    linear_combination (u^2+m*v^2) * h₁ + n * h₂
  have hpos : 0 < x*u+m*y*v :=
    add_pos_of_nonneg_of_pos (mul_nonneg hx hu) (mul_pos (mul_pos hm hy) hv)
  have hsq : (x*v-u*y)^2 < n^2 := by
    nlinarith only [hid, sq_pos_of_pos hpos,
      mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (sq_nonneg (x*v-u*y))]
  have hl : (x*v-u*y).natAbs < n.natAbs := by
    apply Int.ofNat_lt.mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs]
    by_contra! h
    have h' := pow_le_pow_left₀ (abs_nonneg n) h 2
    rw [sq_abs, sq_abs] at h'
    exact hsq.not_ge h'
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hl
  have hxx : x^2*n=u^2*n := by
    linear_combination u^2*h₁ - x^2*h₂ + m*(x*v+u*y)*hz
  have he := (sq_eq_sq₀ hx hu).mp (mul_right_cancel₀ hn.ne' hxx)
  subst u
  have hey : m*y^2=m*v^2 := by linarith only [h₁,h₂]
  exact ⟨rfl,(sq_eq_sq₀ hy.le hv.le).mp (mul_left_cancel₀ hm.ne' hey)⟩

/-- The exact form of the valuation-law question for all three cases with
at most two invertible residue classes. In fact the error is zero. -/
theorem small_valuation (p k : ℕ)
    (hcase : (p=2 ∧ k=1) ∨ (p=2 ∧ k=2) ∨ (p=3 ∧ k=1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
      let M : ℝ := S.card
      p^k ∣ N →
        let C := (S.filter fun x => p^k ∣ x-1 ∧ p^k ∣ N-x+1).card
        |((p:ℝ)-1)*(p:ℝ)^(k-1)*C-M| ≤ ε*M := by
  refine ⟨8, fun N hN _ => ?_⟩
  change p^k ∣ N → |((p:ℝ)-1)*(p:ℝ)^(k-1)*(both N (p^k)).card-(pairs N).card|
      ≤ ε * (pairs N).card
  intro hd
  suffices he : ((p:ℝ)-1)*(p:ℝ)^(k-1)*(both N (p^k)).card = (pairs N).card by
    rw [he, sub_self, abs_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg _)
  rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · norm_num
    exact count_two N hN hd
  · norm_num
    exact_mod_cast (count_three_four (q:=4) hN (Or.inr rfl) hd)
  · norm_num
    exact_mod_cast (count_three_four (q:=3) hN (Or.inl rfl) hd)

lemma quadratic_form {N x p m : ℕ} (hx : 1 ≤ x) (hy : x+1 ≤ N)
    (h : x*(N-x)-1 = m*p^2) :
    (2*(x:ℤ)-N)^2+(m:ℤ)*(2*p)^2=(N:ℤ)^2-4 := by
  have hm : 1 ≤ x*(N-x) := Nat.mul_pos hx (by omega)
  have hu : x ≤ N := by omega
  zify [hm, hu] at h
  linear_combination -4*h

end Contact
