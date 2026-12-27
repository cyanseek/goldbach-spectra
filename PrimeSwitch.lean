module

public import Mathlib

/-!
# Equal-sum switches and strict approximation by subset sums

The finite lemmas are independent of prime distribution. The inputs can be
arbitrary dense sets of distinct integers and lists of real switch lengths.
-/

@[expose] public section

namespace PrimeSwitch

open Finset

/-- A dense set in an interval of length L has two disjoint equal-sum pairs
with well separated lower endpoints. -/
theorem equal_sum_switch {S : Finset ℕ} {a L h : ℕ}
    (hs : S ⊆ Icc a (a+L)) (hh : 0 < h)
    (hc : (2*L+1)*(2*h+1) < S.card^2) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S,
      x+h ≤ y ∧ y < z ∧ z+h ≤ w ∧ x+w = y+z := by
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hf : ∀ p ∈ S ×ˢ S, f p ∈ Icc (2*a) (2*(a+L)) := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have hx' := mem_Icc.mp (hs hx)
    have hy' := mem_Icc.mp (hs hy)
    rw [mem_Icc]
    unfold f
    omega
  have hc' : (Icc (2*a) (2*(a+L))).card * (2*h+1) < (S ×ˢ S).card := by
    rw [card_product, Nat.card_Icc, show 2*(a+L)+1-2*a = 2*L+1 by omega, ← pow_two]
    exact hc
  obtain ⟨s, _, hs'⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hc'
  let F := (S ×ˢ S).filter (fun p => f p = s)
  have hp : ∀ p ∈ F, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 + p.2 = s := by
    intro p h
    obtain ⟨hi, he⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp hi).1, (mem_product.mp hi).2, he⟩
  have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    rintro ⟨x,w⟩ hx ⟨y,z⟩ hy he
    have hx' : x + w = s := (hp _ hx).2.2
    have hy' : y + z = s := (hp _ hy).2.2
    change x = y at he
    exact Prod.ext he (show w = z by omega)
  have hF : 2*h+1 < F.card := hs'
  obtain ⟨⟨x,w⟩,hx,hmin⟩ := F.exists_min_image Prod.fst (card_pos.mp (by omega))
  obtain ⟨hxS,hwS,hxw⟩ := hp _ hx
  change x + w = s at hxw
  let B := (Ico x (x+h) ∪ Ioc (w-h) w) ∪ {s/2}
  have hb : B.card ≤ 2*h+1 := by
    refine (card_union_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (card_union_le _ _) _) ?_
    rw [Nat.card_Ico, Nat.card_Ioc, card_singleton]
    omega
  have hbig : B.card < (F.image Prod.fst).card := by
    rw [card_image_of_injOn hinj]
    exact lt_of_le_of_lt hb hF
  obtain ⟨u,hu,hout⟩ := exists_mem_notMem_of_card_lt_card hbig
  obtain ⟨⟨y,z⟩,hy,hyu⟩ := mem_image.mp hu
  change y = u at hyu
  subst u
  obtain ⟨hyS,hzS,hyz⟩ := hp _ hy
  change y+z = s at hyz
  have hxy : x ≤ y := hmin _ hy
  have hxz : x ≤ z := hmin (z,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hzS,hyS⟩,
    show z+y = s by omega⟩)
  simp only [B, mem_union, mem_Ico, mem_Ioc, mem_singleton] at hout
  by_cases hlt : y < z
  · exact ⟨x,hxS,y,hyS,z,hzS,w,hwS, by omega, hlt, by omega, by omega⟩
  · exact ⟨x,hxS,z,hzS,y,hyS,w,hwS, by omega, by omega, by omega, by omega⟩

/-- A positive logarithm is bracketed by the two relative differences. -/
theorem log_ratio {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    (B-A)/B ≤ Real.log (B/A) ∧ Real.log (B/A) ≤ (B-A)/A := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at h₁
  rw [Real.log_div hb.ne' ha.ne'] at h₂ ⊢
  rw [sub_div, sub_div, div_self ha.ne', div_self hb.ne']
  constructor <;> linarith

/-- The ordinary switch has logarithmic displacement of first order. -/
theorem single_log_bound {Y h L x w : ℝ} (hY : 0 < Y) (hh : 0 < h)
    (hx : Y ≤ x) (hw : w ≤ 2*Y) (hlo : h ≤ w-x) (hhi : w-x ≤ L) :
    h/(2*Y) ≤ Real.log (w/x) ∧ Real.log (w/x) ≤ L/Y := by
  obtain ⟨h₁,h₂⟩ := log_ratio (show 0 < x by linarith) (show 0 < w by linarith)
  exact ⟨le_trans (div_le_div₀ (by linarith) hlo (by linarith) hw) h₁,
    h₂.trans (div_le_div₀ (by linarith) hhi hY hx)⟩

/-- The equal-sum exchange has logarithmic displacement of second order. -/
theorem quartet_log_bound {Y h L x y z w : ℝ} (hY : 0 < Y) (hh : 0 < h)
    (hx : Y ≤ x) (hw : w ≤ 2*Y) (hxy : x+h ≤ y) (hyz : y < z) (hzw : z+h ≤ w)
    (he : x+w = y+z) (hhi : w-x ≤ L) :
    h^2/(4*Y^2) ≤ Real.log (y*z/(x*w)) ∧ Real.log (y*z/(x*w)) ≤ L^2/Y^2 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have hz' : 0 < z := by linarith
  have hw' : 0 < w := by linarith
  have he' : y*z-x*w = (y-x)*(z-x) := by linear_combination -x * he
  have hlo : h^2 ≤ y*z-x*w := by
    rw [he', pow_two]
    exact mul_le_mul (by linarith) (by linarith) hh.le (by linarith)
  have hup : y*z-x*w ≤ L^2 := by
    rw [he', pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hb : y*z ≤ 4*Y^2 := by
    rw [show 4*Y^2 = 2*Y * (2*Y) by ring]
    exact mul_le_mul (by linarith) (by linarith) hz'.le (by positivity)
  have ha : Y^2 ≤ x*w := by
    rw [pow_two]
    exact mul_le_mul hx (by linarith) hY.le hx'.le
  obtain ⟨h₁,h₂⟩ := log_ratio (mul_pos hx' hw') (mul_pos hy' hz')
  exact ⟨le_trans (div_le_div₀ (by linarith [sq_nonneg h]) hlo (mul_pos hy' hz') hb) h₁,
    h₂.trans (div_le_div₀ (sq_nonneg L) hup (by positivity) ha)⟩

/-- Four distinct choices and both logarithmic bounds in one finite statement. -/
theorem prime_quartet {S : Finset ℕ} {a L h : ℕ} {Y : ℝ}
    (hs : S ⊆ Icc a (a+L)) (hh : 0 < h)
    (hc : (2*L+1)*(2*h+1) < S.card^2) (hY : 0 < Y)
    (hbox : ∀ x ∈ S, Y ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2*Y) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ w ∈ S,
      x < y ∧ y < z ∧ z < w ∧ x+w = y+z ∧
      (h : ℝ)^2/(4*Y^2) ≤ Real.log ((y : ℝ)*z/((x : ℝ)*w)) ∧
      Real.log ((y : ℝ)*z/((x : ℝ)*w)) ≤ (L : ℝ)^2/Y^2 := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,hxy,hyz,hzw,he⟩ := equal_sum_switch hs hh hc
  have hwl : w ≤ x+L := by
    have hx' := (mem_Icc.mp (hs hx)).1
    have hw' := (mem_Icc.mp (hs hw)).2
    omega
  refine ⟨x,hx,y,hy,z,hz,w,hw, by omega, hyz, by omega, he, ?_⟩
  apply quartet_log_bound hY (by exact_mod_cast hh) (hbox x hx).1 (hbox w hw).2
    (by exact_mod_cast hxy) (by exact_mod_cast hyz) (by exact_mod_cast hzw)
    (by exact_mod_cast he)
  rw [sub_le_iff_le_add']
  exact_mod_cast hwl

/-- A subset of the list positions has sum t. Equal values in two distinct
positions are allowed. -/
inductive Pick : List ℝ → ℝ → Prop
  | nil : Pick [] 0
  | skip {l : List ℝ} {t : ℝ} (v : ℝ) : Pick l t → Pick (v :: l) t
  | take {l : List ℝ} {t : ℝ} (v : ℝ) : Pick l t → Pick (v :: l) (v+t)

/-- The last block is stored at the head. Earlier displacements form the tail. -/
def Chain (δ : ℝ) : List ℝ → Prop
  | [] => True
  | v :: l => 0 < v ∧ v ≤ l.sum+δ ∧ Chain δ l

variable {δ t : ℝ} {l : List ℝ}

theorem pick_zero (l : List ℝ) : Pick l 0 := by
  induction l with
  | nil => exact .nil
  | cons v _ ih => exact .skip v ih

theorem Pick.complement (h : Pick l t) : Pick l (l.sum-t) := by
  induction h with
  | nil => simpa using Pick.nil
  | @skip l t v _ ih =>
    rw [List.sum_cons, add_sub_assoc]
    exact .take v ih
  | @take l t v _ ih =>
    rw [List.sum_cons, add_sub_add_left_eq_sub]
    exact .skip v ih

theorem pick_all (l : List ℝ) : Pick l l.sum := by
  simpa using (pick_zero l).complement

theorem Chain.extend {block : List ℝ} (hl : Chain δ l)
    (hb : ∀ v ∈ block, 0 < v ∧ v ≤ l.sum + δ) :
    Chain δ (block ++ l) := by
  induction block with
  | nil => exact hl
  | cons v b ih =>
    have hv := hb v (by simp)
    have hb' (u : ℝ) (hu : u ∈ b) := hb u (by simp [hu])
    have hs : 0 ≤ b.sum := List.sum_nonneg (fun u hu => (hb' u hu).1.le)
    rw [List.cons_append, Chain, List.sum_append]
    exact ⟨hv.1, by linarith [hv.2], ih hb'⟩

/-- Every target below the right endpoint admits a strict upper approximation. -/
theorem Chain.strict_above (hl : Chain δ l) (ht : 0 ≤ t) (ht' : t < l.sum) :
    ∃ s, Pick l s ∧ t < s ∧ s ≤ t+δ := by
  induction l generalizing t with
  | nil => simp at ht'; linarith
  | cons v b ih =>
    rw [Chain] at hl
    rw [List.sum_cons] at ht'
    by_cases hsmall : t < b.sum
    · obtain ⟨s,hs,hs₁,hs₂⟩ := ih hl.2.2 ht hsmall
      exact ⟨s,.skip v hs,hs₁,hs₂⟩
    by_cases hgap : t < v
    · exact ⟨v, by simpa using Pick.take v (pick_zero b), hgap, by linarith [hl.2.1]⟩
    obtain ⟨s,hs,hs₁,hs₂⟩ := ih hl.2.2 (show 0 ≤ t-v by linarith) (by linarith)
    exact ⟨v+s,.take v hs, by linarith, by linarith⟩

/-- The complementary choice covers the opposite direction, including the
right endpoint of the full interval. -/
theorem Chain.strict_below (hl : Chain δ l) (ht : 0 < t) (ht' : t ≤ l.sum) :
    ∃ s, Pick l s ∧ s < t ∧ t-δ ≤ s := by
  obtain ⟨s,hs,hs₁,hs₂⟩ := hl.strict_above (sub_nonneg.mpr ht') (by linarith)
  exact ⟨l.sum-s,hs.complement, by linarith, by linarith⟩

/-- A schedule records a lower bound for the capacity of the most recently
added block. Initially every displacement up to δ can be used. -/
inductive Schedule (δ : ℝ) : List ℝ → ℝ → Prop
  | base : Schedule δ [] δ
  | push {l b : List ℝ} {cap next : ℝ} (prev : Schedule δ l cap)
      (hv : ∀ v ∈ b, 0 < v ∧ v ≤ cap) (hnext : next ≤ b.sum) :
      Schedule δ (b ++ l) next

variable {cap u γ : ℝ} {block : List ℝ}

theorem Schedule.valid (hl : Schedule δ l cap) (hδ : 0 ≤ δ) :
    Chain δ l ∧ 0 ≤ l.sum ∧ cap ≤ l.sum + δ := by
  induction hl with
  | base => simp [Chain]
  | @push l b cap next _ hv hn ih =>
    have hpos := List.sum_nonneg (fun v hv' => (hv v hv').1.le)
    refine ⟨ih.1.extend (fun v hv' =>
      ⟨(hv v hv').1, (hv v hv').2.trans ih.2.2⟩), ?_⟩
    rw [List.sum_append]
    constructor <;> linarith [ih.2.1]

/-- Reserving enough displacements from a common scale lets the next scale
grow by a factor four. -/
theorem Schedule.grow (hl : Schedule δ l cap) (hcap : u ≤ cap)
    (hu : 0 < u) (hg : 0 < γ) (hn : 4 ≤ (block.length : ℝ) * γ)
    (hv : ∀ v ∈ block, γ*u ≤ v ∧ v ≤ u) :
    Schedule δ (block ++ l) (4*u) := by
  apply hl.push (fun v hv' => ⟨lt_of_lt_of_le (mul_pos hg hu) (hv v hv').1,
    (hv v hv').2.trans hcap⟩)
  have bound {b : List ℝ} (h : ∀ v ∈ b, γ*u ≤ v) : (b.length : ℝ) * (γ*u) ≤ b.sum := by
    induction b with
    | nil => simp
    | cons v b ih =>
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, List.sum_cons]
      linarith [h v (by simp), ih (fun x hx => h x (by simp [hx]))]
  exact (mul_le_mul_of_nonneg_right hn hu.le).trans (by
    rw [mul_assoc]
    exact bound (fun v h => (hv v h).1))

/-- The two families of displacements overlap under a purely finite condition. -/
theorem bridge {Y W L₀ L : ℝ} (hY : 0 < Y) (hW : 0 ≤ W) (hl : W ≤ 2*L)
    (h : 4*L₀*Y ≤ W^2) : L₀/Y ≤ (L/Y)^2 := by
  rw [div_pow, div_le_div_iff₀ hY (by positivity)]
  have hb : L₀ * Y ≤ L^2 := by
    nlinarith [pow_le_pow_left₀ hW hl 2]
  nlinarith [mul_le_mul_of_nonneg_right hb hY.le]

theorem Schedule.shifted_above (hl : Schedule δ l cap) (hδ : 0 ≤ δ)
    {b t : ℝ} (ht : b ≤ t) (ht' : t < b+l.sum) :
    ∃ s, Pick l s ∧ t < b+s ∧ b+s ≤ t+δ := by
  obtain ⟨s,hs,h₁,h₂⟩ := (hl.valid hδ).1.strict_above (sub_nonneg.mpr ht) (by linarith)
  exact ⟨s,hs, by linarith, by linarith⟩

theorem Schedule.shifted_below (hl : Schedule δ l cap) (hδ : 0 ≤ δ)
    {b t : ℝ} (ht : b < t) (ht' : t ≤ b+l.sum) :
    ∃ s, Pick l s ∧ b+s < t ∧ t-δ ≤ b+s := by
  obtain ⟨s,hs,h₁,h₂⟩ := (hl.valid hδ).1.strict_below (sub_pos.mpr ht) (by linarith)
  exact ⟨s,hs, by linarith, by linarith⟩

end PrimeSwitch
