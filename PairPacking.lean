module

public import Recoverability

/-!
# A finite precision obstruction for detecting reflected pairs

A left label and a right label in the same orbit give a pair. Both
inputs have the same known population. The right-side partial sums
must separate every two k-subsets, even just to detect positivity.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace PairPacking

variable {α ι C : Type*} [Fintype α] [DecidableEq α] {k a : ℕ}

theorem distinguish (ha : 0 < a) (hr : a+k ≤ Fintype.card α)
    (U V : Finset α) (hU : U.card = k) (hV : V.card = k) (hne : U ≠ V) :
    ∃ L : Finset α, L.card = a ∧ Disjoint L U ∧ (L ∩ V).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := not_subset.mp
    (show ¬ V ⊆ U by rw [subset_iff_eq_of_card_le (hU.trans hV.symm).le]; exact Ne.symm hne)
  have hs : ({x} : Finset α) ⊆ Uᶜ := singleton_subset_iff.mpr (mem_compl.mpr hx')
  obtain ⟨L,hf,hl,hc⟩ := exists_subsuperset_card_eq hs
    (show ({x} : Finset α).card ≤ a by simpa) (by rw [card_compl,hU]; omega)
  refine ⟨L,hc,disjoint_left.mpr ?_,x,mem_inter.mpr ⟨hf (mem_singleton_self _),hx⟩⟩
  intro y hy
  exact mem_compl.mp (hl hy)

def response (b c : ι → α → ℂ) (L U : Finset α) (i : ι) :=
  ‖(∑ x ∈ L, b i x) + ∑ x ∈ U, c i x‖^2

lemma compare_power {x y z : ℂ} {m e : ℝ}
    (hx : ‖x+y‖ ≤ m) (hz : ‖x+z‖ ≤ m) (he : ‖y-z‖ ≤ e) :
    |‖x+y‖^2 - ‖x+z‖^2| ≤ 2*m*e := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖x+y‖+‖x+z‖ by positivity)]
  have h : |‖x+y‖ - ‖x+z‖| ≤ e := by
    apply (abs_norm_sub_norm_le _ _).trans
    simpa using he
  nlinarith [mul_le_mul (show ‖x+y‖ + ‖x+z‖ ≤ 2*m by linarith) h (abs_nonneg _)
    (show 0 ≤ 2*m by linarith [norm_nonneg (x+y)])]

omit [Fintype α] [DecidableEq α] in
lemma norm_le (b c : α → ℂ) (hb : ∀ x, ‖b x‖ ≤ 1)
    (hc : ∀ x, ‖c x‖ ≤ 1) (L U : Finset α) :
    ‖(∑ x ∈ L, b x) + ∑ x ∈ U, c x‖ ≤ (L.card:ℝ)+U.card := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))
  · exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hc i).trans (by simp))

/-- Equal codes guarantee close partial complex sums. A robust decision
procedure for the resulting powers therefore requires at least choose(r,k)
codes. The precision can be different in each row. -/
theorem lower [Fintype C] (ha : 0 < a) (hr : a+k ≤ Fintype.card α)
    (b c : ι → α → ℂ) (hb : ∀ i x, ‖b i x‖ ≤ 1) (hc : ∀ i x, ‖c i x‖ ≤ 1)
    (code : Finset α → C) (e : ι → ℝ)
    (hclose : ∀ U V : Finset α, U.card = k → V.card = k → code U = code V →
      ∀ i, ‖(∑ x ∈ U, c i x) - ∑ x ∈ V, c i x‖ ≤ e i)
    (readout : (ι → ℝ) → Prop)
    (hvalid : ∀ L U : Finset α, L.card = a → U.card = k →
      ∀ obs : ι → ℝ, (∀ i, |obs i - response b c L U i| ≤ (a+k:ℝ)*e i) →
      (readout obs ↔ (L ∩ U).Nonempty)) :
    Nat.choose (Fintype.card α) k ≤ Fintype.card C := by
  rw [← Fintype.card_finset_len (α:=α)]
  apply Fintype.card_le_of_injective (fun s : {s : Finset α // s.card = k} => code s.val)
  rintro ⟨U,hU⟩ ⟨V,hV⟩ hUV
  apply Subtype.ext
  change U = V
  by_contra hne
  obtain ⟨L,hL,hd,hne'⟩ := distinguish ha hr U V hU hV hne
  have hup (T : Finset α) (ht : T.card = k) (i : ι) :
      ‖(∑ x ∈ L, b i x) + ∑ x ∈ T, c i x‖ ≤ (a+k:ℝ) := by
    simpa only [hL,ht] using norm_le (b i) (c i) (hb i) (hc i) L T
  let obs (i : ι) := (response b c L U i + response b c L V i)/2
  have he (i : ι) :
      |response b c L U i - response b c L V i| ≤ 2*(a+k:ℝ)*e i :=
    compare_power (hup U hU i) (hup V hV i) (hclose U V hU hV hUV i)
  have hu : readout obs ↔ (L ∩ U).Nonempty :=
    hvalid L U hL hU obs fun i => by
      unfold obs
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (he i)]
  have hv : readout obs ↔ (L ∩ V).Nonempty :=
    hvalid L V hL hV obs fun i => by
      unfold obs
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (he i)]
  have hx := hu.mp (hv.mpr hne')
  exact hx.ne_empty (disjoint_iff_inter_eq_empty.mp hd)


def bucket (d : ℕ) (m x : ℝ) : Fin (2^(d+2)) :=
  let j := ⌊(2*x+m) * 2^d / m⌋₊
  if h : j < 2^(d+2) then ⟨j,h⟩ else ⟨0,by positivity⟩

lemma bucket_eq {d : ℕ} {x m : ℝ} (hm : 0 < m) (hx : 2*|x| ≤ m) :
    (bucket d m x).val = ⌊(2*x+m) * 2^d / m⌋₊ := by
  have hf : 0 ≤ (2*x+m) * 2^d / m :=
    div_nonneg (mul_nonneg (by linarith [neg_le_abs x]) (by positivity)) hm.le
  have h : ⌊(2*x+m) * 2^d / m⌋₊ < 2^(d+2) := by
    rw [Nat.floor_lt hf, Nat.cast_pow,Nat.cast_ofNat,pow_add,div_lt_iff₀ hm]
    have hx' : 2*x+m < 4*m := by linarith [le_abs_self x]
    nlinarith [mul_lt_mul_of_pos_right hx' (show (0:ℝ) < 2^d by positivity)]
  simp only [bucket,dite_eq_left h]

lemma same_bucket {d : ℕ} {x y m : ℝ} (hm : 0 < m) (hx : 2*|x| ≤ m)
    (hy : 2*|y| ≤ m) (h : bucket d m x = bucket d m y) :
    |x-y| ≤ (m / 2^d) / 2 := by
  have he := congrArg Fin.val h
  rw [bucket_eq hm hx,bucket_eq hm hy] at he
  have hx' := Nat.floor_le (show 0 ≤ (2*x+m) * 2^d / m from
    div_nonneg (mul_nonneg (by linarith [neg_le_abs x]) (by positivity)) hm.le)
  have hy' := Nat.floor_le (show 0 ≤ (2*y+m) * 2^d / m from
    div_nonneg (mul_nonneg (by linarith [neg_le_abs y]) (by positivity)) hm.le)
  have hu := Nat.lt_floor_add_one ((2*x+m) * 2^d / m)
  have hv := Nat.lt_floor_add_one ((2*y+m) * 2^d / m)
  rw [he] at hx' hu
  rw [le_div_iff₀ hm] at hx' hy'
  rw [div_lt_iff₀ hm] at hu hv
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def cell (d : ℕ) (m : ℝ) (x : ℂ) : Fin (2^(d+2)) × Fin (2^(d+2)) :=
  (bucket d m x.re,bucket d m x.im)

lemma same_cell {d : ℕ} {x y : ℂ} {m : ℝ} (hm : 0 < m) (hx : 2*‖x‖ ≤ m)
    (hy : 2*‖y‖ ≤ m) (h : cell d m x = cell d m y) :
    ‖x-y‖ ≤ m/2^d := by
  have hu := same_bucket hm (x:=x.re) (y:=y.re) (d:=d)
    (by linarith [x.abs_re_le_norm]) (by linarith [y.abs_re_le_norm]) (congrArg Prod.fst h)
  have hv := same_bucket hm (x:=x.im) (y:=y.im) (d:=d)
    (by linarith [x.abs_im_le_norm]) (by linarith [y.abs_im_le_norm]) (congrArg Prod.snd h)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  linarith


/-- With a known total M=a+k and k≤a, robustness at normalized precision
2^(-d i) for the squared sums forces the displayed total bit bound.
The conclusion applies to arbitrary fixed rows of modulus at most one. -/
theorem bit_bound [Fintype ι] (ha : 0 < a) (hk : k ≤ a) (hr : a+k ≤ Fintype.card α)
    (b c : ι → α → ℂ) (hb : ∀ i x, ‖b i x‖ ≤ 1) (hc : ∀ i x, ‖c i x‖ ≤ 1)
    (d : ι → ℕ) (readout : (ι → ℝ) → Prop)
    (hvalid : ∀ L U : Finset α, L.card = a → U.card = k →
      ∀ obs : ι → ℝ, (∀ i, |obs i - response b c L U i| ≤ (a+k:ℝ)^2/2^(d i)) →
      (readout obs ↔ (L ∩ U).Nonempty)) :
    Nat.choose (Fintype.card α) k ≤ 2^(2 * ∑ i, (d i+2)) := by
  let m := (a+k:ℝ)
  let C := (i : ι) → Fin (2^(d i+2)) × Fin (2^(d i+2))
  let code (U : Finset α) : C := fun i => cell (d i) m (∑ x ∈ U, c i x)
  have hcode : Fintype.card C = 2^(2 * ∑ i, (d i+2)) := by
    unfold C
    rw [Fintype.card_pi,mul_sum,← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    rw [Fintype.card_prod,Fintype.card_fin,two_mul,← pow_add]
  have hm : 0 < m := by unfold m; positivity
  have hbound (U : Finset α) (hU : U.card = k) (i : ι) :
      2 * ‖∑ x ∈ U, c i x‖ ≤ m := by
    have h₁ : ‖∑ x ∈ U, c i x‖ ≤ k :=
      (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hc i x).trans (by simp [hU]))
    unfold m
    linarith [show (k:ℝ) ≤ a by exact_mod_cast hk]
  rw [← hcode]
  refine lower ha hr b c hb hc code (fun i => m/2^(d i)) ?_ readout ?_
  · intro U V hU hV he i
    exact same_cell hm (hbound U hU i) (hbound V hV i) (congrFun he i)
  · intro L U hL hU obs h
    apply hvalid L U hL hU obs
    intro i
    rw [pow_two, mul_div_assoc]
    exact h i

end PairPacking
