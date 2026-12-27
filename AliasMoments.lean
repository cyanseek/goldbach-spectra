module

public import Mathlib

/-!
# Separating repeated residue classes by polynomial moments

All moment statements concern real coordinates. Complex measurements are
projected to their real parts before this stage.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace AliasMoments

variable {ι : Type*} {s : Finset ι} {i j : ι}
  {x w : ι → ℝ} {δ E : ℝ}

def moment (s : Finset ι) (x w : ι → ℝ) (r : ℕ) :=
  ∑ a ∈ s, w a * x a ^ r

def cancel (x w : ι → ℝ) (j : ι) (a : ι) := (x a - x j)*w a

lemma cut (h : j ∈ s) (x w : ι → ℝ) (r : ℕ) :
    moment (s.erase j) x (cancel x w j) r =
      moment s x w (r+1) - x j*moment s x w r := by
  unfold moment
  rw [mul_sum,← sum_sub_distrib]
  have h₀ : ∀ a, cancel x w j a*x a^r = w a*x a^(r+1)-x j*(w a*x a^r) := by
    intro a
    rw [pow_succ,cancel]
    ring
  conv_rhs => arg 2; ext a; rw [← h₀]
  rw [← add_sum_erase s _ h]
  simp [cancel]

theorem separated (hi : i ∈ s) (hδ : 0 < δ)
    (hx : ∀ a ∈ s, |x a| ≤ 1)
    (hsep : ∀ j ∈ s, j ≠ i → δ ≤ |x i-x j|)
    (h : ∀ r < s.card, |moment s x w r| ≤ E) :
    |w i| ≤ (2/δ)^(s.card-1)*E := by
  induction s using Finset.strongInductionOn generalizing w E with
  | _ s ih =>
    by_cases hh : s = {i}
    · subst s
      simpa [moment] using h 0 (by simp)
    have hne : (s.erase i).Nonempty := by
      by_contra! he
      apply hh
      rw [← insert_erase hi,he]
      simp
    obtain ⟨j,hj⟩ := hne
    obtain ⟨hji,hjs⟩ := mem_erase.mp hj
    have hcard : 1 < s.card := Finset.one_lt_card.mpr ⟨j,hjs,i,hi,hji⟩
    have hsub := erase_subset j s
    have hdec (r : ℕ) (hr : r < (s.erase j).card) :
        |moment (s.erase j) x (cancel x w j) r| ≤ 2*E := by
      rw [card_erase_of_mem hjs] at hr
      rw [cut hjs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,two_mul]
      refine add_le_add (h _ (by omega)) ?_
      exact (mul_le_mul_of_nonneg_right (hx j hjs) (abs_nonneg _)).trans
        (by rw [one_mul]; exact h r (by omega))
    have ht := ih _ (erase_ssubset hjs) (mem_erase.mpr ⟨hji.symm,hi⟩)
      (fun a ha => hx a (hsub ha)) (fun a ha => hsep a (hsub ha)) hdec
    rw [cancel,abs_mul,card_erase_of_mem hjs] at ht
    have hu := (mul_le_mul_of_nonneg_right (hsep j hjs hji) (abs_nonneg (w i))).trans ht
    rw [show s.card-1 = s.card-1-1+1 by omega,pow_succ]
    apply le_of_mul_le_mul_left _ hδ
    convert hu using 1
    field_simp

/-- The two row estimates include independent direct and inverse tails.
Smallness is needed only on the round trip. -/
theorem two_rows {a b H K u v : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hb : 0 ≤ a) (he : 0 ≤ E)
    (h₁ : a ≤ H*(E+K*u*b)) (h₂ : b ≤ H*(E+K*v*a))
    (ht : (H*K)^2*(u*v) ≤ 1/2) :
    a ≤ 2*H*(1+H*K)*E := by
  have hd := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ H*K*u by positivity)
  have hx := mul_le_mul_of_nonneg_right ht hb
  have hy := mul_le_mul_of_nonneg_right hu' (show 0 ≤ H^2*K*E by positivity)
  linarith

/-- A bound that also handles the case with identical inverse labels. -/
theorem unique {a b H K u v : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h₁ : |a| ≤ H*(K*u*|b|)) (h₂ : |b| ≤ H*(K*v*|a|))
    (ht : (H*K)^2*(u*v) ≤ 1/2) : a = 0 ∧ b = 0 := by
  have h := two_rows hH hK hu hu' (abs_nonneg a) le_rfl
    (by simpa using h₁ : |a| ≤ H*(0+K*u*|b|))
    (by simpa using h₂ : |b| ≤ H*(0+K*v*|a|)) ht
  have ha : a = 0 := by simpa using h
  exact ⟨ha, by simpa [ha] using h₂⟩

/-- Combined odd and even measurements separate the two signs. -/
theorem parity {u v A B : ℝ} (hp : |A-(u+v)| ≤ E) (hm : |B-(u-v)| ≤ E) :
    |(A+B)/2-u| ≤ E ∧ |(A-B)/2-v| ≤ E := by
  obtain ⟨_,_⟩ := abs_le.mp hp
  obtain ⟨_,_⟩ := abs_le.mp hm
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Exact finite cost of doubling the moment count for the remaining rows. -/
def charge (m r : ℕ) := ∑ i ∈ range m, if 2^i < 2*r then 2^i else (0:ℕ)

lemma geom (m : ℕ) : ∑ i ∈ range m, (2:ℕ)^i = 2^m-1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih,pow_succ]
    have := show 0 < (2:ℕ)^m by positivity
    omega

theorem charge_le (m r : ℕ) : charge m r ≤ 4*r := by
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    unfold charge at *
    rw [sum_range_succ]
    split_ifs with h
    · have hu : (∑ i ∈ range m, if 2^i < 2*r then 2^i else (0:ℕ)) ≤ 2^m-1 := by
        rw [← geom]
        exact sum_le_sum fun i _ => by split <;> omega
      omega
    omega

theorem total_charge (s : Finset ι) (r : ι → ℕ) (m : ℕ) :
    ∑ i ∈ range m, 2^i * (s.filter fun a => 2^i < 2*r a).card ≤
      4 * ∑ a ∈ s, r a := by
  have he (i : ℕ) : 2^i * (s.filter fun a => 2^i < 2*r a).card =
      ∑ a ∈ s, if 2^i < 2*r a then 2^i else (0:ℕ) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun a _ => charge_le m (r a)

end AliasMoments
