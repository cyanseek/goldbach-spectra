module

public import Mathlib

/-!
# Stable localization from finitely many shifted moments

A certificate acts on arbitrary extensions of the data beyond the observed
orders. Successive applications implement multiplication of polynomials,
including the error bound, without guessing their expanded coefficients.
-/

@[expose] public section
noncomputable section
open Finset

namespace DyadicKernel

def moments {ι : Type} (s : Finset ι) (x w : ι → ℝ) (i : ℕ) : ℝ :=
  ∑ a ∈ s, w a * x a ^ i

def Reads (n : ℕ) (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ query : (ℕ → ℝ) → ℝ, ∀ {ι : Type} (s : Finset ι) (x w : ι → ℝ)
    (raw : ℕ → ℝ) (e : ℝ), 0 ≤ e →
    (∀ i ≤ n, |raw i - moments s x w i| ≤ e) →
    |query raw - ∑ a ∈ s, w a * f (x a)| ≤ c * e

variable {n m : ℕ} {c d : ℝ} {f g : ℝ → ℝ}

theorem Reads.weaken (hf : Reads n c f) (hn : n ≤ m) (hc : c ≤ d) :
    Reads m d f := by
  obtain ⟨q,h⟩ := hf
  exact ⟨q, fun s x w raw e he hraw =>
    (h s x w raw e he (fun i hi => hraw _ (hi.trans hn))).trans
      (mul_le_mul_of_nonneg_right hc he)⟩

theorem constant (n : ℕ) (a : ℝ) : Reads n |a| (fun _ => a) := by
  refine ⟨fun raw => a * raw 0, ?_⟩
  intro ι s x w raw e he h
  have ha : ∑ i ∈ s, w i * a = a * moments s x w 0 := by
    simp [moments, mul_sum, mul_comm]
  rw [ha, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le _)) (abs_nonneg _)

theorem linear : Reads 1 1 (fun t => t) := by
  refine ⟨fun raw => raw 1, ?_⟩
  intro ι s x w raw e he h
  simpa [moments] using h 1 le_rfl

theorem Reads.add (hf : Reads n c f) (hg : Reads n d g) :
    Reads n (c+d) (fun t => f t + g t) := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨r,hr⟩ := hg
  refine ⟨fun raw => q raw + r raw, ?_⟩
  intro ι s x w raw e he h
  simp only [mul_add, sum_add_distrib, add_mul]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hq s x w raw e he h) (hr s x w raw e he h))

theorem Reads.scale (hf : Reads n c f) (a : ℝ) :
    Reads n (|a| * c) (fun t => a*f t) := by
  obtain ⟨q,hq⟩ := hf
  refine ⟨fun raw => a*q raw, ?_⟩
  intro ι s x w raw e he h
  have hh : ∑ i ∈ s, w i * (a*f (x i)) = a * ∑ i ∈ s, w i * f (x i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)
  rw [hh, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq s x w raw e he h) (abs_nonneg _)

theorem Reads.mul (hf : Reads n c f) (hg : Reads m d g) (hc : 0 ≤ c) :
    Reads (n+m) (c*d) (fun t => f t * g t) := by
  obtain ⟨q,hq⟩ := hf
  obtain ⟨r,hr⟩ := hg
  refine ⟨fun raw => r (fun j => q (fun i => raw (i+j))), ?_⟩
  intro ι s x w raw e he h
  have hh (j : ℕ) (hj : j ≤ m) :
      |q (fun i => raw (i+j)) - moments s x (fun a => w a * f (x a)) j| ≤ c*e := by
    have hs : ∀ i ≤ n,
        |raw (i+j) - moments s x (fun a => w a * x a ^ j) i| ≤ e := by
      intro i hi
      have hp : moments s x (fun a => w a * x a ^ j) i = moments s x w (i+j) := by
        apply sum_congr rfl
        intro a ha
        rw [add_comm i, pow_add, mul_assoc]
      rw [hp]
      exact h _ (Nat.add_le_add hi hj)
    convert hq s x (fun a => w a * x a ^ j) (fun i => raw (i+j)) e he hs using 3
    apply sum_congr rfl
    intro a ha
    ring
  simpa only [mul_assoc, mul_left_comm d c] using
    hr s x (fun a => w a * f (x a)) (fun j => q (fun i => raw (i+j)))
      (c*e) (mul_nonneg hc he) hh

def affine (u H t : ℝ) := (1-2*u/H)+(2/H)*t

theorem affine_reads {u H : ℝ} (hu : 0 ≤ u) (hH : 1 ≤ H) (hh : u ≤ H) :
    Reads 1 3 (affine u H) := by
  have hp : 0 < H := by linarith
  have h₁ : |1-2*u/H| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := (div_le_iff₀ hp).2 (show 2*u ≤ 2*H by linarith)
      linarith
    · have : 0 ≤ 2*u/H := by positivity
      linarith
  have h₂ : |2/H| ≤ 2 := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2/H), div_le_iff₀ hp]
    linarith
  exact ((constant 1 (1-2*u/H)).add (linear.scale (2/H))).weaken le_rfl (by linarith)

def dyCheb : ℕ → ℝ → ℝ
  | 0, y => y
  | k+1, y => 2 * (dyCheb k y * dyCheb k y) + (-1)

def fejer : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, y => fejer k y * ((1/2) * (1+dyCheb k y))

def fee (k : ℕ) : ℝ := 3/7 * 7^(2^k : ℕ)

theorem fee_ge (k : ℕ) : 3 ≤ fee k := by
  unfold fee
  have h : 7^(1:ℕ) ≤ (7:ℝ)^(2^k : ℕ) :=
    pow_le_pow_right₀ (by norm_num) (by exact Nat.one_le_two_pow)
  norm_num at h
  linarith

theorem cheb_reads (hf : Reads 1 3 f) (k : ℕ) :
    Reads (2^k) (fee k) (fun t => dyCheb k (f t)) := by
  induction k with
  | zero => simpa [dyCheb, fee] using hf
  | succ k ih =>
    have hk := fee_ge k
    have h : 2^(k+1) = 2^k + 2^k := by rw [pow_succ, mul_two]
    rw [h]
    simp only [dyCheb]
    refine ((((ih.mul ih (by linarith)).scale 2).add (constant _ (-1))).weaken le_rfl ?_)
    have hfee : fee (k+1) = (7/3) * (fee k * fee k) := by
      simp only [fee, h, pow_add]
      ring
    rw [hfee]
    norm_num
    nlinarith

theorem fejer_reads (hf : Reads 1 3 f) (k : ℕ) :
    Reads (2^k-1) (7^(2^k-1 : ℕ)) (fun t => fejer k (f t)) := by
  induction k with
  | zero => simpa [fejer] using constant 0 1
  | succ k ih =>
    have hk := fee_ge k
    have h₁ : 1 ≤ (2:ℕ)^k := Nat.one_le_two_pow
    have h₂ : 2^(k+1)-1 = 2^k-1 + 2^k := by rw [pow_succ]; omega
    have hq := ((constant _ 1).add (cheb_reads hf k)).scale (1/2)
    have hq' := hq.weaken le_rfl (show |(1:ℝ)/2| * (|1| + fee k) ≤ 7^(2^k : ℕ) by
      norm_num
      unfold fee at *
      linarith)
    rw [h₂, pow_add]
    exact ih.mul hq' (by positivity)

theorem kernel_reads (hf : Reads 1 3 f) (k : ℕ) :
    Reads (2*2^k-1) (7^(2*2^k : ℕ)) (fun t => fejer k (f t) ^ 2) := by
  have h := fejer_reads hf k
  simp only [sq]
  refine (h.mul h (by positivity)).weaken (by omega) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cheb_unit {y : ℝ} (hy : |y| ≤ 1) (k : ℕ) : |dyCheb k y| ≤ 1 := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    have hh := sq_le_sq.mpr (show |dyCheb k y| ≤ |(1:ℝ)| by simpa)
    rw [dyCheb, abs_le]
    constructor <;> nlinarith [sq_nonneg (dyCheb k y)]

theorem unit (k : ℕ) : dyCheb k 1 = 1 ∧ fejer k 1 = 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => norm_num [fejer, dyCheb, ih.1, ih.2]

/-- The cancellation identity also holds at the endpoint, without division. -/
theorem telescope (k : ℕ) (y : ℝ) :
    ((2:ℝ)^k)^2 * (1-y) * fejer k y = 1-dyCheb k y := by
  induction k with
  | zero => simp [fejer, dyCheb]
  | succ k ih =>
    rw [fejer, dyCheb, pow_succ]
    linear_combination 2 * (1+dyCheb k y) * ih

theorem kernel_at {u H : ℝ} (k : ℕ) :
    fejer k (affine u H u) ^ 2 = 1 := by
  have h : affine u H u = 1 := by unfold affine; ring
  rw [h, (unit k).2, one_pow]

/-- A rank starting at one gives summably small leakage after squaring. -/
theorem leakage {y j : ℝ} (k : ℕ) (hy : |y| ≤ 1) (hj : 0 < j)
    (h : 450 * j ≤ ((2:ℝ)^k)^2 * (1-y)) :
    fejer k y ^ 2 ≤ (2/(450*j))^2 := by
  have hp := cheb_unit hy k
  have hd : 0 < ((2:ℝ)^k)^2 * (1-y) := by linarith
  have he := telescope k y
  rw [abs_le] at hp
  have hf : fejer k y ≥ 0 := by
    apply nonneg_of_mul_nonneg_right _ hd
    linarith
  have hu : fejer k y ≤ 2/(450*j) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h hf]
  exact pow_le_pow_left₀ hf hu _

theorem reciprocal (l : ℕ) :
    (∑ i ∈ range l, 1 / ((i:ℝ)+1)^2) ≤ 2 - 2/((l:ℝ)+1) := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    rw [sum_range_succ, Nat.cast_succ]
    apply (add_le_add_left ih _).trans
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) l]

theorem ordered_leakage {l k : ℕ} {Y w : ℕ → ℝ} {G : ℝ} (hG : 0 ≤ G)
    (hy : ∀ i < l, |Y i| ≤ 1)
    (hgap : ∀ i < l, 450 * ((i:ℝ)+1) ≤ ((2:ℝ)^k)^2 * (1-Y i))
    (hw : ∀ i < l, |w i| ≤ 128*G) :
    |∑ i ∈ range l, w i * fejer k (Y i) ^ 2| ≤ G/168 := by
  have hc : 0 ≤ 128*G*(2/450)^2 := by positivity
  calc
    _ ≤ ∑ i ∈ range l, |w i * fejer k (Y i) ^ 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range l, 128*G*(2/450)^2 * (1/((i:ℝ)+1)^2) := by
      apply sum_le_sum
      intro i hi
      replace hi := mem_range.mp hi
      rw [abs_mul, abs_of_nonneg (sq_nonneg (fejer k (Y i)))]
      have h := leakage k (hy i hi) (by positivity) (hgap i hi)
      convert mul_le_mul (hw i hi) h (sq_nonneg _) (by positivity) using 1
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      have hr := reciprocal l
      have hs : (∑ i ∈ range l, 1 / ((i:ℝ)+1)^2) ≤ 2 :=
        hr.trans (sub_le_self _ (by positivity))
      apply (mul_le_mul_of_nonneg_left hs hc).trans
      linarith

def digit (d : ℝ) : Prop := d ∈ ({0, 1, 1/2, 1/3, 1/4, 1/5, 1/6, 1/7} : Finset ℝ)

theorem separation {a b : ℝ} (ha : digit a) (hb : digit b) (hne : a ≠ b) :
    1/42 ≤ |a-b| := by
  simp [digit] at ha hb
  rcases ha with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num at *

/-- The leading digit is indexed by l. The others have indices 0 through l−1,
in order of increasing distance from the leading position. Errors may include
the entire inverse row. The sign of the leading weight is factored out first. -/
theorem decode {u H : ℝ} (hu : 0 ≤ u) (hH : 1 ≤ H) (hh : u ≤ H) (k : ℕ) :
    ∃ query : (ℕ → ℝ) → ℝ,
      ∀ (l : ℕ) (x w : ℕ → ℝ) (raw : ℕ → ℝ) (G a E : ℝ),
      0 < G → digit a → 0 ≤ E → x l = u → w l = G*a →
      (∀ i < l, |affine u H (x i)| ≤ 1) →
      (∀ i < l, 450*((i:ℝ)+1) ≤ ((2:ℝ)^k)^2 * (1-affine u H (x i))) →
      (∀ i < l, |w i| ≤ 128*G) →
      (∀ j < 2*2^k, |raw j - moments (range (l+1)) x w j| ≤ E) →
      7^(2*2^k : ℕ) * E ≤ G/500 →
      ∀ b, digit b → (|query raw - G*b| < G/84 ↔ b = a) := by
  obtain ⟨q,hq⟩ := kernel_reads (affine_reads hu hH hh) k
  refine ⟨q, ?_⟩
  intro l x w raw G a E hG ha hE hx hw hy hgap hw' hraw hbudget
  have hm : 0 < (2:ℕ)*2^k := by positivity
  have he := (hq (range (l+1)) x w raw E hE
    (fun j hj => hraw j (by omega))).trans hbudget
  simp only [sum_range_succ, hx, kernel_at, hw, mul_one] at he
  have ht := ordered_leakage (Y := fun i => affine u H (x i)) hG.le hy hgap hw'
  have hclose : |q raw - G*a| < G/84 := by
    rw [abs_le] at he ht
    rw [abs_lt]
    constructor <;> linarith
  intro b hb
  refine ⟨fun h => ?_, fun h => h.symm ▸ hclose⟩
  by_contra hne
  have h₁ := mul_le_mul_of_nonneg_left (separation hb ha hne) hG.le
  have h₂ := abs_sub_le (G*b) (q raw) (G*a)
  rw [abs_sub_comm (G*b) (q raw), ← mul_sub, abs_mul, abs_of_pos hG] at h₂
  linarith

end DyadicKernel
