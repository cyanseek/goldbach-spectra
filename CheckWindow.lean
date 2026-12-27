module

/-
Direct type check against the noncentral-gap prompt.
The short-height input alters exactly T and the requested numerical gap in the
height-cutoff-gap prompt. No declaration of either open proposition is assumed.
-/
public import GevreyTail
@[expose] public section

noncomputable section
namespace FixedWindow

def ShortPrompt : Prop := by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let T : ℝ := height (Real.log N)
        let lowSum : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ |z.val.im| ≤ T then zeroTerm N χ z.val else 0
        let Clow : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then ‖lowSum χ‖^2 else 0
        let D : ℝ := (1/(N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          if n.Coprime N then (ArithmeticFunction.vonMangoldt n)^2 * (window ((n : ℝ)/N))^2 else 0
        converges → Clow ≤ D - 17/128
def NoncentralPrompt : Prop := by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let offSum (χ : DirichletCharacter ℂ N) : ℂ :=
          ∑' z : zeroSet N χ, if z.val.im = 0 then 0 else zeroTerm N χ z.val
        let Cstar : ℝ := (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
          if χ (-1 : ZMod N) = -1 then ‖offSum χ‖^2 else 0
        let D : ℝ := (1/(N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
          if n.Coprime N then (ArithmeticFunction.vonMangoldt n)^2 * (window ((n : ℝ)/N))^2 else 0
        converges → Cstar ≤ D - 1/8

theorem noncentral_prompt
    (analytic : ∀ N : ℕ, 625001627654 ≤ N → ∀ _ : NeZero N, tailInput N)
    (short : ShortPrompt) : NoncentralPrompt := by
  classical
  intro N hn he hg inst
  dsimp only
  intro hs
  apply noncentral_of_low hn (analytic N hn inst) hs
  exact short N hn he hg inst hs

theorem noncentral_prompt_of_mellin_count
    (hm : mellinInput)
    (hc : ∀ N : ℕ, 625001627654 ≤ N → ∀ _ : NeZero N, countInput N)
    (short : ShortPrompt) : NoncentralPrompt :=
  noncentral_prompt (fun N hn inst => tail_of_mellin_count hn (hc N hn inst) hm) short

end FixedWindow
