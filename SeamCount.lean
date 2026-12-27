module

public import OneSample
public import Quarter

/-! # Positive lengths and signed combinations of prime-power masses

This module verifies the arithmetic after the local intersection formula.
No arithmetic cohomology object or Artin zero theorem is assumed to exist here.
-/
@[expose] public section
noncomputable section
open Finset ArithmeticFunction OneSample
open scoped Classical

namespace SeamCount

/-- Deciding whether an integer is a proper power needs no primality test. -/
def proper (n : ℕ) : Prop := ∃ a k : ℕ, 2 ≤ k ∧ a^k = n

def adjusted (n : ℕ) : ℝ := by
  classical
  exact if 2 ≤ n ∧ ¬proper n then mass n else 0

lemma not_proper {n : ℕ} (hn : n.Prime) : ¬proper n := by
  rintro ⟨a,k,hk,he⟩
  have hs : a*a ∣ n := by
    rw [← he,← pow_two]
    exact pow_dvd_pow _ hk
  have ha : a = 1 := Nat.isUnit_iff.mp (hn.squarefree a hs)
  exact hn.ne_one (by rw [← he,ha,one_pow])

theorem atom (n : ℕ) : adjusted n = if n.Prime then 1 else 0 := by
  classical
  by_cases h : n.Prime
  · simp [adjusted,h,h.two_le,not_proper h,mass_prime h]
  rw [ite_eq_right h]
  unfold adjusted
  split
  · rename_i ha
    have hnp : ¬ IsPrimePow n := by
      intro he
      obtain ⟨p,k,hp,hk,hpk⟩ := (isPrimePow_nat_iff n).mp he
      have hk' : k ≠ 1 := by
        rintro rfl
        rw [pow_one] at hpk
        exact h (hpk ▸ hp)
      exact ha.2 ⟨p,k,by omega,hpk⟩
    rw [mass,vonMangoldt_eq_zero_iff.mpr hnp,zero_div]
  · rfl

def representations (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime

/-- Tensor products multiply lengths and direct sums add them.
These hypotheses are stated numerically to make the interface explicit. -/
theorem length_of_sum (N : ℕ) (L : ℕ → ℝ)
    (hL : ∀ a ≤ N, L a = adjusted a) :
    (∑ a ∈ range (N+1), L a * L (N-a)) = ((representations N).card : ℝ) := by
  classical
  unfold representations
  rw [← sum_boole]
  refine sum_congr rfl fun a ha => ?_
  have h := mem_range.mp ha
  rw [hL _ (by omega),hL _ (by omega),atom,atom]
  split_ifs <;> simp_all

theorem nonzero_iff (N : ℕ) (L : ℕ → ℝ) (hL : ∀ a ≤ N, L a = adjusted a) :
    (0 < ∑ a ∈ range (N+1), L a * L (N-a)) ↔
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b = N := by
  rw [length_of_sum N L hL,Nat.cast_pos,card_pos]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨h,h1,h2⟩ := mem_filter.mp ha
    exact ⟨a,N-a,h1,h2,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp h))⟩
  · rintro ⟨a,b,h1,h2,rfl⟩
    exact ⟨a,mem_filter.mpr ⟨mem_range.mpr (by omega),h1,by simpa using h2⟩⟩

variable {ι : Type*} {s : Finset ι} {a : ι → ℕ}

theorem threshold {z : ℝ} (he : |z - ∑ i ∈ s, mass (a i)| < 1/4) :
    (s.card : ℝ) - 1/4 < z ↔ ∀ i ∈ s, (a i).Prime := by
  classical
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor
  · intro hz i hi
    by_contra hnp
    have h : ∑ j ∈ s.erase i, mass (a j) ≤ ∑ _j ∈ s.erase i, (1:ℝ) :=
      sum_le_sum fun j _ => mass_bound (a j)
    rw [← add_sum_erase s _ hi] at hu
    have hh := add_sum_erase s (fun _ => (1:ℝ)) hi
    simp only [sum_const, nsmul_eq_mul, mul_one] at h hh
    linarith only [hz,hu,h,hh,mass_nonprime hnp]
  · intro hp
    have h : ∑ i ∈ s, mass (a i) = (s.card : ℝ) := by
      rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i hi => mass_prime (hp i hi))]
      simp
    linarith

/-- Equal nuisance contributions (including the ramified prime) cancel. -/
theorem two_lengths {u v c : ℝ}
    (hplus : u = c + ∑ i ∈ s, mass (a i)) (hminus : v = c) :
    u - v = ∑ i ∈ s, mass (a i) := by linarith

/-- Polarization with the half-normalization of the zero energy. -/
lemma squares {κ : Type*} (t : Finset κ) (p q : κ → ℂ) :
    ((∑ i ∈ t, Complex.normSq (p i-q i))/2 -
      (∑ i ∈ t, Complex.normSq (p i+q i))/2)/2 =
    -∑ i ∈ t, (star (p i)*q i).re := by
  rw [← sub_div, ← sum_sub_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.normSq_apply,Complex.mul_re]
  ring

def energy {κ : Type*} (t : Finset κ) (p : κ → ℂ) :=
  (∑ i ∈ t, Complex.normSq (p i))/2

/-- The two positive lengths have equal mass terms. Their difference
is the signed polarization of a single contrast. -/
theorem polarized {κ : Type*} (t : Finset κ) (p b d : κ → ℂ) {L R C : ℝ}
    (hL : L = C - energy t (p+b) + energy t p + energy t b)
    (hR : R = C - energy t (p+d) + energy t p + energy t d) :
    L-R = (energy t (p-(b-d)) - energy t (p+(b-d)))/2 := by
  rw [hL,hR]
  unfold energy
  have h : (∑ i ∈ t, Complex.normSq ((p-(b-d)) i)) - (∑ i ∈ t, Complex.normSq ((p+(b-d)) i)) =
      2*((∑ i ∈ t, Complex.normSq ((p+d) i))-(∑ i ∈ t, Complex.normSq ((p+b) i))+
        (∑ i ∈ t, Complex.normSq (b i))-(∑ i ∈ t, Complex.normSq (d i))) := by
    simp only [← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_apply]
    ring
  linarith

end SeamCount
