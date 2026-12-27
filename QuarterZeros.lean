module

public import Quarter
public import GevreyTail

/-! # One family of low odd primitive zero packets for an entire interval

We assume an estimate by tails in unit strips, after adding one common
complex number. Only uncorrected packets enter the reconstruction.
-/
@[expose] public section
noncomputable section
open Finset Quarter
open scoped Classical

namespace QuarterZeros

variable {m a X s : ℕ} [NeZero (4*m)]

theorem offset (ha : a ∈ support m) (hn : 1 < a)
    (S : Char m → ℂ) (c : ℂ) :
    readout (fun χ => S χ - c) a = readout S a := by
  obtain ⟨hh,hu⟩ := mem_filter.mp ha
  obtain ⟨hp,hl⟩ := mem_Ico.mp hh
  have he := kernel hp hl hu (by decide : Odd 1) (lt_trans hn hl)
  simp only [Nat.cast_one,map_one,mul_one,ite_eq_right hn.ne'] at he
  unfold readout
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← mul_assoc, he, zero_mul, sub_zero]

theorem same_pairs (S : Char m → ℂ) (c : ℂ) (N : ℕ) :
    pairs (fun χ => S χ - c) N = pairs S N := by
  have h (a : ℕ) : recognized (fun χ => S χ - c) a ↔ recognized S a := by
    unfold recognized
    by_cases ha : 1 < a ∧ a ∈ support m
    · rw [offset ha.2 ha.1]
    · tauto
  ext i
  simp only [pairs, mem_filter,h]

def order (s : ℕ) := (s+1)/2 + 5
def height (s : ℕ) := 8 * order s

theorem height_le (s : ℕ) : height s ≤ 4*s+44 := by
  unfold height order
  omega

omit [NeZero (4*m)] in
lemma amplification (hp : 4*m = 2^s) : 44*(m:ℝ)/4^(order s) ≤ 11/1024 := by
  have he : 1024*(4*m) ≤ 4^(order s) := by
    rw [hp,show (1024:ℕ) = 2^10 by decide,← pow_add,
      show (4:ℕ) = 2^2 by decide,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold order
    omega
  have hu : 1024*(4*(m:ℝ)) ≤ 4^(order s) := by exact_mod_cast he
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- A consequence of the unit-height count and the window transform.
The first strip may include the endpoint even when the tail excludes it. -/
def StripTail (s m : ℕ) (z : ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ u : ℕ, height s ≤ u ∧
    ‖z‖ ≤ δ + ∑ v ∈ Icc (height s) u,
      (4*(m:ℝ)/4^(order s)) * (((height s):ℝ)/v)^(order s)

omit [NeZero (4*m)] in
lemma bounded {z : ℂ} (hs : 6 ≤ s) (hp : 4*m = 2^s) (h : StripTail s m z) :
    ‖z‖ ≤ 11/1024 := by
  by_contra! he
  let δ := (‖z‖-11/1024)/2
  obtain ⟨u,hu,h'⟩ := h δ (by unfold δ; linarith)
  have hr : 8 ≤ order s := by unfold order; omega
  have ht : 0 < height s := by unfold height; omega
  have hb := FixedWindow.power_sum ht (by omega : 0 < order s - 1) hu
  rw [show order s-1+1 = order s by omega] at hb
  have hrat : 1 + (height s : ℝ) / ↑(order s-1 : ℕ) ≤ 11 := by
    have hr' : (8:ℝ) ≤ order s := by exact_mod_cast hr
    unfold height
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    norm_num
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  have he' := mul_le_mul_of_nonneg_left (hb.trans hrat)
    (by positivity : (0:ℝ) ≤ 4*(m:ℝ)/4^(order s))
  rw [← mul_sum] at h'
  rw [show 4*(m:ℝ)/4^(order s)*11 = 44*m/4^(order s) by ring] at he'
  have ha := amplification hp
  unfold δ at h'
  linarith

variable {w : ℕ → ℝ} {S : Char m → ℂ}

/-- No common additive term needs to be evaluated to use these data. -/
theorem raw_recovery (hp : ∃ e : ℕ, 4*m = 2^e) (hX : X < m)
    (hw : ∀ a, 3 ≤ a → a ≤ X → w a = 1)
    (hc : ∃ c : ℂ, 4 * (∑ χ ∈ sector m, ‖S χ - c - transform (signal w) χ‖) ≤
      (11/1024:ℝ) * ((4*m).totient : ℝ))
    (N : ℕ) (hN : N ≤ X) :
    pairs S N = (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime := by
  obtain ⟨c,hc⟩ := hc
  rw [← same_pairs S c]
  exact Quarter.recover_all hp hX hw (by linarith [Real.log_three_gt_d9]) hc N hN

theorem all_from_strips (hs : 6 ≤ s) (hp : 4*m = 2^s)
    (hX : X < m) (hw : ∀ a, 3 ≤ a → a ≤ X → w a = 1)
    (hc : ∃ c : ℂ, ∀ χ ∈ sector m, StripTail s m (S χ - c - transform (signal w) χ))
    (N : ℕ) (hN : N ≤ X) :
    pairs S N = (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime := by
  obtain ⟨c,hc⟩ := hc
  apply raw_recovery ⟨s,hp⟩ hX hw _ N hN
  refine ⟨c,?_⟩
  have he : ∑ χ ∈ sector m, ‖S χ - c - transform (signal w) χ‖ ≤
      ∑ _χ ∈ sector m, (11/1024:ℝ) :=
    sum_le_sum fun χ h => bounded hs hp (hc χ h)
  have ht : (64:ℕ) ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hh := sector_size (m:=m) (by omega)
  have ha : 4*((sector m).card:ℝ) = (4*m).totient := by exact_mod_cast hh
  rw [sum_const, nsmul_eq_mul] at he
  linarith

end QuarterZeros
