module

public import Reflected

/-!
# An asymmetric budget for a height-three measurement

The inputs are upper bounds on the absolute zero tails and the
signed arithmetic aliases. No extra labels are used.
-/

@[expose] public section
noncomputable section
open Reflected OneSample

namespace HeightThree

variable {x y A B C P Q Z R s t a b : ℝ}

/-- The inverse representative of a point in the first eighth is at least 5.
The signed choice of representative is permitted. -/
theorem inverse_bound {M a b : ℕ} (hm : 128 ≤ M) (hl : a ≤ M)
    (hb : Odd b) (hk : 4*M-1 ≤ a*b) : 5 ≤ b ∧ 511 ≤ a*b := by
  have h : 5 ≤ b := by
    by_contra! h
    have h3 : b ≤ 3 := by obtain ⟨k,hk'⟩ := hb; omega
    have := Nat.mul_le_mul hl h3
    omega
  exact ⟨h,by omega⟩

theorem first_error (h : 0 < B) (hp : -(133/1000)*B ≤ P)
    (hp' : P ≤ 181/1000*B) (hq : |Q| ≤ 350/1000*B/256)
    (hz : |Z| ≤ 39/1000*B) (hr : |R| ≤ B/128) :
    |P-24/1000*B+Q+Z+R| ≤ 206/1000*B := by
  obtain ⟨_,_⟩ := abs_le.mp hq
  obtain ⟨_,_⟩ := abs_le.mp hz
  obtain ⟨_,_⟩ := abs_le.mp hr
  rw [abs_le]
  constructor <;> linarith

theorem second_error (h : 0 < B) (hb : 5 ≤ b)
    (hp : |P| ≤ 350/1000*B) (hs : b < 32 → |P| ≤ 136/1000*B)
    (hq : |Q| ≤ 181/1000*B/256) (hz : |Z| ≤ 39/1000*B) (hr : |R| ≤ B/128) :
    |P+Q+Z+R| ≤ b*(37/1000*B) := by
  obtain ⟨_,_⟩ := abs_le.mp hq
  obtain ⟨_,_⟩ := abs_le.mp hz
  obtain ⟨_,_⟩ := abs_le.mp hr
  by_cases hb' : b < 32
  · obtain ⟨_,_⟩ := abs_le.mp (hs hb')
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨_,_⟩ := abs_le.mp hp
  rw [abs_le]
  constructor <;> nlinarith

theorem perturbed (h : 0 < B)
    (hu : s*t ≤ 1/511)
    (ha : |A-(x+s*y)| ≤ 206/1000*B)
    (hb : |s*(C-(y+t*x))| ≤ 37/1000*B) :
    |solve s t A C - x| < 244/1000*B := by
  have hp : 0 < 1-s*t := by linarith
  rw [eliminate (y := y) (by linarith : s*t < 1),abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sub _ _).trans_lt ((add_le_add ha hb).trans_lt ?_)
  nlinarith [mul_le_mul_of_nonneg_right hu h.le]

theorem row {n : ℕ} (h : 0 < B) (hg : B ≤ a) (hu : s*t ≤ 1/511)
    (ha : |A-(a*mass n+s*y)| ≤ 206/1000*B)
    (hb : |s*(C-(y+t*(a*mass n)))| ≤ 37/1000*B) :
    3*a/4 < solve s t A C ↔ n.Prime :=
  classify (h.trans_le hg) ((perturbed h hu ha hb).trans (by linarith))

theorem scaled_error (h : 0 < B) (hb : 5 ≤ b)
    (hscale : |s| ≤ 1/b) (hp : |P| ≤ 350/1000*B)
    (hs : b < 32 → |P| ≤ 136/1000*B)
    (hq : |Q| ≤ 181/1000*B/256) (hz : |Z| ≤ 39/1000*B) (hr : |R| ≤ B/128) :
    |s*(P+Q+Z+R)| ≤ 37/1000*B := by
  have hb' : 0 < b := by linarith
  rw [abs_mul]
  refine (mul_le_mul hscale (second_error h hb hp hs hq hz hr)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_assoc,one_div,inv_mul_cancel₀ hb'.ne',one_mul]

open Finset
open scoped Classical

def test (g score : ℕ → ℝ) (a : ℕ) : Prop :=
  a = 2 ∨ (3 ≤ a ∧ Odd a ∧ 3*g a/4 < score a)

theorem pair_transfer {M N : ℕ} (hN : N ≤ M) (g score : ℕ → ℝ)
    (h : ∀ a : ℕ, 3 ≤ a → Odd a → a ≤ M → (3*g a/4 < score a ↔ a.Prime)) :
    ((range (N+1)).filter fun a => test g score a ∧ test g score (N-a)) =
    ((range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime) := by
  have hd (a : ℕ) (ha : a ≤ N) : test g score a ↔ a.Prime := by
    constructor
    · rintro (rfl | ⟨hl,ho,ht⟩)
      · exact Nat.prime_two
      exact (h a hl ho (by omega)).mp ht
    intro hp
    rcases hp.eq_two_or_odd with h2 | ho
    · exact Or.inl h2
    have hl := hp.two_le
    have he := Nat.odd_iff.mpr ho
    exact Or.inr ⟨by omega, he, (h a (by omega) he (by omega)).mpr hp⟩
  ext a
  simp only [mem_filter,mem_range]
  by_cases ha : a < N+1
  · rw [hd a (by omega),hd (N-a) (by omega)]
  simp [ha]

end HeightThree
