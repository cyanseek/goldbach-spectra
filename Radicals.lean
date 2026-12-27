module

public import Mathlib

/-! # Arithmetic reductions for the radical estimates -/
@[expose] public section
open Finset

namespace RadicalSplits

def R (n : ℕ) := ∏ p ∈ n.primeFactors, p
def U (a b : ℕ) := 256*(a^2+a*b+b^2)^3
def V (a b : ℕ) := (a*b*(a+b))^2

theorem factors_le (m n : ℕ) (h : m.primeFactors ⊆ insert 2 n.primeFactors) :
    R m ≤ 2 * R n := by
  unfold R
  have hn : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hi : 0 < ∏ p ∈ insert 2 n.primeFactors, p := by
    apply Finset.prod_pos
    intro p hp
    rcases mem_insert.mp hp with rfl|he
    · exact Nat.zero_lt_succ _
    · exact (Nat.mem_primeFactors.mp he).1.pos
  have hd := Nat.le_of_dvd hi (prod_dvd_prod_of_subset _ _ (fun p => p) h)
  refine hd.trans ?_
  by_cases ht : 2 ∈ n.primeFactors
  · rw [insert_eq_of_mem ht]
    omega
  · rw [prod_insert ht]

theorem coprime_side {a b p : ℕ} (hc : a.Coprime b) (hp : p.Prime)
    (hs : p ∣ a+b) : ¬ p ∣ a*b := by
  intro hv
  rcases hp.dvd_mul.mp hv with ha|hb
  · have hb := (Nat.dvd_add_right ha).mp hs
    exact hp.not_dvd_one (hc ▸ (Nat.dvd_gcd ha hb) : p ∣ 1)
  · have ha := (Nat.dvd_add_left hb).mp hs
    exact hp.not_dvd_one (hc ▸ (Nat.dvd_gcd ha hb) : p ∣ 1)

theorem common {a b p : ℕ} (hc : a.Coprime b) (hp : p.Prime)
    (hs : p ∣ a+b) (hu : p ∣ U a b) : p=2 := by
  unfold U at hu
  rcases hp.dvd_mul.mp hu with h|h
  · have hd := hp.dvd_of_dvd_pow (show p ∣ 2^8 from h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
  · have hd := hp.dvd_of_dvd_pow h
    have hsq : p ∣ (a^2+a*b+b^2)+a*b := by
      rw [show (a^2+a*b+b^2)+a*b=(a+b)^2 by ring]
      exact dvd_pow hs (by decide)
    exact False.elim (coprime_side hc hp hs ((Nat.dvd_add_right hd).mp hsq))

theorem reduced_bound {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) :
    R (a+b) ≤ 2*R (V a b / (U a b).gcd (V a b)) := by
  let g := (U a b).gcd (V a b)
  have hg : g ∣ V a b := Nat.gcd_dvd_right _ _
  have hv : V a b ≠ 0 := by unfold V; positivity
  have he : V a b / g * g = V a b := Nat.div_mul_cancel hg
  apply factors_le
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  have hd : p ∣ V a b := dvd_pow (dvd_mul_of_dvd_right h₂ _) (by decide)
  rw [← he] at hd
  rcases h₁.dvd_mul.mp hd with hq|hd
  · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr
      ⟨h₁,hq,fun hz => hv (by rw [← he,hz,zero_mul])⟩)
  · exact mem_insert.mpr (Or.inl (common hc h₁ h₂ (hd.trans (Nat.gcd_dvd_left _ _))))

theorem difference {a b p : ℕ} (hc : a.Coprime b) (hab : a < b) (hp : p.Prime)
    (hs : p ∣ a+b) (hd : p ∣ b-a) : p=2 := by
  have hv : p ∣ 2*a := by
    rw [show 2*a=(a+b)-(b-a) by omega]
    exact Nat.dvd_sub hs hd
  rcases hp.dvd_mul.mp hv with h₂|h₁
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
  · exact False.elim (coprime_side hc hp hs (dvd_mul_of_dvd_left h₁ b))

end RadicalSplits
