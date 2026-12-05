module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Ayla Erdur Kara,
   "Singular Minimal Ruled Surfaces", arXiv:2308.05499 (v1), https://arxiv.org/abs/2308.05499.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05499.LorentzNonNull

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sharpness Counterexamples for Non-Null Lorentzian Ruled Surfaces

Explicit counterexamples proving that every repaired hypothesis in Theorem `\label{L-1}`
(`lorentz_L1_repaired` and `lorentz_L1_isAlphaSingularMaximal` in `LorentzNonNullTheorem.lean`)
is sharp, formalized under standard Lean axioms (`arXiv:2308.05499v1`, Section 4a):

1. `helicoid_alphaMaximal_zero`: at $\alpha = 0$, a spacelike helicoid
   $X(s, t) = (2\cos s, 2\sin s, s + 2) + t(\cos s, \sin s, 0)$ with
   $\langle w', w' \rangle_L = 1$, $\langle \gamma', \gamma' \rangle_L = 3 > 0$,
   $\langle \gamma', w \rangle_L = 0$, and $P = 1 \ne 0$ is $0$-singular maximal, non-cylindrical,
   and non-planar.
2. `circularCone_alphaMaximal_pos`: for every $0 < \alpha < 1/2$, a spacelike circular cone with
   $\gamma = w$, $\langle \gamma', \gamma' \rangle_L = 1 > 0$, $\langle w', w' \rangle_L = 1$,
   and $P \equiv 0$ is $\alpha$-singular maximal, non-cylindrical, and non-planar.
3. `nonNull_delta_neg_neg_quarter`: at $\alpha = -1/4$ ($\alpha_3 = -1/2$ in Eq. (3)), a
   $C^3$ spacelike ruled surface with timelike $w'$ ($\delta = -1$),
   $\langle \gamma', \gamma' \rangle_L > 0$, $\langle \gamma', w' \rangle_L = 0$, and $P \ne 0$
   is $(-1/4)$-singular maximal, non-cylindrical, and non-planar.

## Source correspondence

- `main.tex`, Section 4 (`\label{L-1}`, lines 325–363).

## Formalization Notes

See `README.md#formalization-notes`: `\label{L-1}` omits $\alpha \neq 0$,
$\alpha \neq -1/4$ (even for non-null $\delta = -1$), and the non-conical assumption $P \neq 0$.
-/

public section

open Filter Function Matrix MeasureTheory Set
open scoped ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2308_05499

local notation "𝕃³" => (Fin 3 → ℝ)

/-! ### 1. Calculus and Integral Smoothness Helpers -/

section Helpers

private lemma not_cylindrical_of_ne {w : ℝ → 𝕃³} {I : Set ℝ} {s : ℝ}
    (hs : s ∈ I) (hne : deriv w s ≠ 0) : ¬ IsLorentzCylindricalOn w I :=
  fun hcyl ↦ hne (hcyl s hs)

private lemma integral_contDiffOn_three {f : ℝ → ℝ} {I : Set ℝ} {s₀ : ℝ}
    (hI : IsOpen I) (hIp : IsPreconnected I) (hs₀ : s₀ ∈ I) (hf : ContDiffOn ℝ 2 f I) :
    let F : ℝ → ℝ := fun s ↦ ∫ r in s₀..s, f r
    ContDiffOn ℝ 3 F I ∧ ∀ s ∈ I, HasDerivAt F (f s) s := by
  intro F
  have hcont : ContinuousOn f I := hf.continuousOn
  have hd : ∀ s ∈ I, HasDerivAt F (f s) s := fun s hs ↦ by
    have hsub : Set.uIcc s₀ s ⊆ I :=
      (isPreconnected_iff_ordConnected.mp hIp).uIcc_subset hs₀ hs
    have hint : IntervalIntegrable f volume s₀ s := (hcont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter f (nhds s) volume :=
      ContinuousAt.stronglyMeasurableAtFilter hI
        (fun x hx ↦ (hcont x hx).continuousAt (hI.mem_nhds hx)) s hs
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hcont s hs).continuousAt (hI.mem_nhds hs))
  have hdiff : DifferentiableOn ℝ F I :=
    fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt
  have hcd_deriv : ContDiffOn ℝ 2 (deriv F) I := hf.congr fun s hs ↦ (hd s hs).deriv
  have h3 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
  rw [h3, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨⟨hdiff, fun h ↦ absurd h (by norm_num), hcd_deriv⟩, hd⟩

private lemma deriv_of_hasDerivAt_sqrt_sinh {s : ℝ} (hs : 0 < Real.sinh s) :
    HasDerivAt (fun r ↦ √(Real.sinh r)) (Real.cosh s / (2 * √(Real.sinh s))) s :=
  (Real.hasDerivAt_sinh s).sqrt hs.ne'

end Helpers

/-! ### 2. `α = 0` Spacelike Helicoid Counterexample -/

section HelicoidZero

/-- **Sharpness counterexample at $\alpha = 0$**:
the spacelike right helicoid $X(s, t) = (2 \cos s, 2 \sin s, s + 2) + t (\cos s, \sin s, 0)$
on $U = (0, 1) \times (0, 1)$ with timelike $\vec{v} = (0, 0, -1)$ satisfies
$\langle \gamma', \gamma' \rangle_L = 3 > 0$, $\langle \gamma', w \rangle_L = 0$,
$\langle w, w \rangle_L = 1$, $\langle w', w' \rangle_L = 1$, $P(s) = 1 \neq 0$,
`IsAlphaSingularMaximalOn 0 v X U`, and is neither cylindrical nor planar. -/
theorem helicoid_alphaMaximal_zero :
    let v : 𝕃³ := ![0, 0, -1]
    let w : ℝ → 𝕃³ := fun s ↦ ![Real.cos s, Real.sin s, 0]
    let γ : ℝ → 𝕃³ := fun s ↦ ![2 * Real.cos s, 2 * Real.sin s, s + 2]
    let X := lorentzRuledSurface γ w
    let I : Set ℝ := Ioo 0 1
    let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
    IsTimelikeVec3 v ∧
      (∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s)) ∧
      (∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
        lorentzInner (w s) (w s) = 1 ∧
        lorentzInner (deriv w s) (deriv w s) = 1 ∧
        deriv w s ≠ 0 ∧
        lorentzP γ w s ≠ 0) ∧
      IsAlphaSingularMaximalOn 0 v X U ∧
      ¬ IsLorentzCylindricalOn w I ∧
      ¬ IsLorentzPlanarOn X U := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w : ℝ → 𝕃³ := fun s ↦ ![Real.cos s, Real.sin s, 0]
  let γ : ℝ → 𝕃³ := fun s ↦ ![2 * Real.cos s, 2 * Real.sin s, s + 2]
  let X := lorentzRuledSurface γ w
  let I : Set ℝ := Ioo 0 1
  let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
  have hdγ : ∀ s, HasDerivAt γ ![-2 * Real.sin s, 2 * Real.cos s, 1] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp; exact ((Real.hasDerivAt_cos s).const_mul 2).congr_deriv (by ring)
    · dsimp; exact ((Real.hasDerivAt_sin s).const_mul 2).congr_deriv (by ring)
    · dsimp; exact (hasDerivAt_id' s).add_const 2
  have hdw : ∀ s, HasDerivAt w ![-Real.sin s, Real.cos s, 0] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · exact Real.hasDerivAt_cos s
    · exact Real.hasDerivAt_sin s
    · exact hasDerivAt_const s 0
  have hddγ : ∀ s, deriv (deriv γ) s = ![-2 * Real.cos s, -2 * Real.sin s, 0] := fun s ↦ by
    have hfn : deriv γ = fun r ↦ ![-2 * Real.sin r, 2 * Real.cos r, 1] :=
      funext fun r ↦ (hdγ r).deriv
    rw [hfn]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
    · dsimp; exact ((Real.hasDerivAt_sin s).const_mul (-2)).congr_deriv (by ring)
    · dsimp; exact ((Real.hasDerivAt_cos s).const_mul 2).congr_deriv (by ring)
    · exact hasDerivAt_const s 1
  have hddw : ∀ s, deriv (deriv w) s = ![-Real.cos s, -Real.sin s, 0] := fun s ↦ by
    have hfn : deriv w = fun r ↦ ![-Real.sin r, Real.cos r, 0] :=
      funext fun r ↦ (hdw r).deriv
    rw [hfn]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
    · exact (Real.hasDerivAt_sin s).neg
    · exact Real.hasDerivAt_cos s
    · exact hasDerivAt_const s 0
  have hγ_cd : ContDiff ℝ 2 γ := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.mul contDiff_id.cos
    · exact contDiff_const.mul contDiff_id.sin
    · exact contDiff_id.add contDiff_const
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_id.cos
    · exact contDiff_id.sin
    · exact contDiff_const
  have hγγ : ∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s) := fun s _ ↦ by
    rw [(hdγ s).deriv, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hcs : Real.cos s ^ 2 + Real.sin s ^ 2 = 1 := Real.cos_sq_add_sin_sq s
    nlinarith
  have hframe : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
      lorentzInner (w s) (w s) = 1 ∧
      lorentzInner (deriv w s) (deriv w s) = 1 ∧
      deriv w s ≠ 0 ∧
      lorentzP γ w s ≠ 0 := fun s _ ↦ by
    rw [(hdγ s).deriv, (hdw s).deriv]
    have h1 : lorentzInner ![-2 * Real.sin s, 2 * Real.cos s, 1] (w s) = 0 := by
      simp [w, lorentzInner_apply]; ring
    have h2 : lorentzInner (w s) (w s) = 1 := by
      simp only [w, lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
      linarith [Real.cos_sq_add_sin_sq s]
    have h3 : lorentzInner ![-Real.sin s, Real.cos s, 0] ![-Real.sin s, Real.cos s, 0] = 1 := by
      simp only [lorentzInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
      linarith [Real.cos_sq_add_sin_sq s]
    have h4 : (![-Real.sin s, Real.cos s, 0] : 𝕃³) ≠ 0 := fun h0 ↦ by
      rw [h0, lorentzInner_zero_left] at h3; norm_num at h3
    have h5 : lorentzP γ w s ≠ 0 := by
      rw [lorentzP_def, (hdγ s).deriv, (hdw s).deriv, det3_apply]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hval : (-2 * Real.sin s * Real.sin s * 0 - -2 * Real.sin s * 0 * Real.cos s -
          2 * Real.cos s * Real.cos s * 0 + 2 * Real.cos s * 0 * -Real.sin s +
          1 * Real.cos s * Real.cos s - 1 * Real.sin s * -Real.sin s) = 1 := by
        linear_combination Real.cos_sq_add_sin_sq s
      rw [hval]; norm_num
    exact ⟨h1, h2, h3, h4, h5⟩
  have hmax : IsAlphaSingularMaximalOn 0 v X U := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn 0 v X U).mpr
      ⟨fun p hp ↦ ?_, fun p _ ↦ ?_⟩
    · have hp0 : p 0 ∈ Ioo (0 : ℝ) 1 := hp.1
      have hp1 : p 1 ∈ Ioo (0 : ℝ) 1 := hp.2
      have hX0 : PseudoEuclidean.coordPartial 0 X p =
          ![-(2 + p 1) * Real.sin (p 0), (2 + p 1) * Real.cos (p 0), 1] := by
        rw [coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv]
        ext i; fin_cases i <;> simp <;> ring
      have hX1 : PseudoEuclidean.coordPartial 1 X p = w (p 0) := by
        rw [coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1]; rfl
      have hE : lorentzE X p = (2 + p 1) ^ 2 - 1 := by
        rw [lorentzE_def, hX0, lorentzInner_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (2 + p 1) ^ 2 * Real.cos_sq_add_sin_sq (p 0)
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, hX0, hX1, lorentzInner_apply]; simp [w]; ring
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, hX1, (hframe (p 0) hp0).2.1]
      have hE_pos : 0 < lorentzE X p := by rw [hE]; nlinarith [hp1.1]
      refine ⟨⟨by rw [lorentzMetricDisc_def, hE, hF, hG]; nlinarith [hE_pos], hE_pos⟩, ?_⟩
      have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
      rw [mem_lorentzHalfSpace_iff]
      dsimp only [X]
      rw [hp', lorentzRuledSurface_apply, lorentzInner_apply]
      simp only [γ, w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith [hp0.1]
    · have hX0 : PseudoEuclidean.coordPartial 0 X p =
          ![-(2 + p 1) * Real.sin (p 0), (2 + p 1) * Real.cos (p 0), 1] := by
        rw [coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdγ (p 0)).deriv, (hdw (p 0)).deriv]
        ext i; fin_cases i <;> simp <;> ring
      have hX1 : PseudoEuclidean.coordPartial 1 X p = w (p 0) := by
        rw [coordPartial_lorentzRuledSurface (hdγ (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1]; rfl
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, hX0, hX1, lorentzInner_apply]; simp [w]; ring
      have h00 : PseudoEuclidean.secondPartial 0 0 X p =
          ![-(2 + p 1) * Real.cos (p 0), -(2 + p 1) * Real.sin (p 0), 0] := by
        rw [secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 0 0,
          hddγ (p 0), hddw (p 0)]
        ext i; fin_cases i <;> simp <;> ring
      have h11 : PseudoEuclidean.secondPartial 1 1 X p = 0 :=
        secondPartial_lorentzRuledSurface hγ_cd.contDiffAt hw_cd.contDiffAt 1 1
      have hdet00 : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 0 X p) = 0 := by
        rw [hX0, hX1, h00, det3_apply]; simp [w]; ring
      rw [hF, h11, det3_zero_right, hdet00]
      ring
  have hncyl : ¬ IsLorentzCylindricalOn w I :=
    not_cylindrical_of_ne (show (1 / 2 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
      (hframe (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2.1
  have hnplan : ¬ IsLorentzPlanarOn X U :=
    not_isLorentzPlanarOn_of_det3_ne_zero isOpen_Ioo (s := (1 / 2 : ℝ)) (t₁ := 1 / 4) (t₂ := 1 / 2)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (hdγ _).differentiableAt (hdw _).differentiableAt
      (by
        have hP := (hframe (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2.2
        rwa [lorentzP_def] at hP)
  exact ⟨by rw [isTimelikeVec3_iff, lorentzInner_apply]; norm_num, hγγ, hframe, hmax, hncyl,
    hnplan⟩

end HelicoidZero

/-! ### 3. `P = 0` Spacelike Circular Cone Counterexamples (`0 < α < 1/2`) -/

section CircularConePos

/-- **Sharpness counterexample for every $0 < \alpha < 1/2$ ($P \equiv 0$)**:
for $c = (1 - 2\alpha)^{-1/2}$ and $s_0 = \sqrt{2\alpha}\,c$, the circular half-cone
$X(s, t) = (1 + t) w(s)$ with $\gamma(s) = w(s) = (c \cos(s/c), c \sin(s/c), s_0)$ on
$U = (0, 1) \times (0, 1)$ with $\vec{v} = (0, 0, -1)$ satisfies
$\langle \gamma', \gamma' \rangle_L = 1 > 0$, $\langle \gamma', w \rangle_L = 0$,
$\langle w, w \rangle_L = 1$, $\langle w', w' \rangle_L = 1$, $P \equiv 0$,
`IsAlphaSingularMaximalOn α v X U`, and is neither cylindrical nor planar. -/
theorem circularCone_alphaMaximal_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    let v : 𝕃³ := ![0, 0, -1]
    let c : ℝ := (√(1 - 2 * α))⁻¹
    let s₀ : ℝ := √(2 * α) * c
    let w : ℝ → 𝕃³ := fun s ↦ ![c * Real.cos (s / c), c * Real.sin (s / c), s₀]
    let γ : ℝ → 𝕃³ := w
    let X := lorentzRuledSurface γ w
    let I : Set ℝ := Ioo 0 1
    let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
    IsTimelikeVec3 v ∧
      (∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s)) ∧
      (∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
        lorentzInner (w s) (w s) = 1 ∧
        lorentzInner (deriv w s) (deriv w s) = 1 ∧
        deriv w s ≠ 0 ∧
        lorentzP γ w s = 0) ∧
      IsAlphaSingularMaximalOn α v X U ∧
      ¬ IsLorentzCylindricalOn w I ∧
      ¬ IsLorentzPlanarOn X U := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let c : ℝ := (√(1 - 2 * α))⁻¹
  let s₀ : ℝ := √(2 * α) * c
  let w : ℝ → 𝕃³ := fun s ↦ ![c * Real.cos (s / c), c * Real.sin (s / c), s₀]
  let γ : ℝ → 𝕃³ := w
  let X := lorentzRuledSurface γ w
  let I : Set ℝ := Ioo 0 1
  let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo 0 1}
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs₀_pos : 0 < s₀ := mul_pos (Real.sqrt_pos.mpr (by linarith)) hc_pos
  have hc_sq : c ^ 2 = (1 - 2 * α)⁻¹ := by
    rw [show c = (√(1 - 2 * α))⁻¹ from rfl, inv_pow, Real.sq_sqrt (by linarith)]
  have hs₀_sq : s₀ ^ 2 = 2 * α * c ^ 2 := by
    rw [show s₀ = √(2 * α) * c from rfl, mul_pow, Real.sq_sqrt (by linarith)]
  have hunit : c ^ 2 - s₀ ^ 2 = 1 := by
    rw [hs₀_sq, show c ^ 2 - 2 * α * c ^ 2 = (1 - 2 * α) * c ^ 2 by ring, hc_sq,
      mul_inv_cancel₀ (by linarith)]
  have hdw : ∀ s, HasDerivAt w ![-Real.sin (s / c), Real.cos (s / c), 0] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · have hc0 := ((Real.hasDerivAt_cos (s / c)).comp s
        ((hasDerivAt_id' s).div_const c)).const_mul c
      refine hc0.congr_deriv ?_
      dsimp; field_simp [hc_pos.ne']
    · have hs0 := ((Real.hasDerivAt_sin (s / c)).comp s
        ((hasDerivAt_id' s).div_const c)).const_mul c
      refine hs0.congr_deriv ?_
      dsimp; field_simp [hc_pos.ne']
    · exact hasDerivAt_const s s₀
  have hddw : ∀ s,
      deriv (deriv w) s = ![-(c⁻¹) * Real.cos (s / c), -(c⁻¹) * Real.sin (s / c), 0] := fun s ↦ by
    have hfn : deriv w = fun r ↦ ![-Real.sin (r / c), Real.cos (r / c), 0] :=
      funext fun r ↦ (hdw r).deriv
    have hdd_pi : HasDerivAt (fun r : ℝ ↦ (![-Real.sin (r / c), Real.cos (r / c), 0] : 𝕃³))
        ![-(c⁻¹) * Real.cos (s / c), -(c⁻¹) * Real.sin (s / c), 0] s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
      · refine (((Real.hasDerivAt_sin (s / c)).comp s
          ((hasDerivAt_id' s).div_const c)).neg).congr_deriv ?_
        dsimp; ring
      · refine ((Real.hasDerivAt_cos (s / c)).comp s
          ((hasDerivAt_id' s).div_const c)).congr_deriv ?_
        dsimp; ring
      · exact hasDerivAt_const s 0
    rw [hfn, hdd_pi.deriv]
  have hw_cd : ContDiff ℝ 2 w := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const.mul (contDiff_id.div_const c).cos
    · exact contDiff_const.mul (contDiff_id.div_const c).sin
    · exact contDiff_const
  have hγγ : ∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s) := fun s _ ↦ by
    change 0 < lorentzInner (deriv w s) (deriv w s)
    rw [(hdw s).deriv, lorentzInner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
    linarith [Real.sin_sq_add_cos_sq (s / c)]
  have hframe : ∀ s ∈ I, lorentzInner (deriv γ s) (w s) = 0 ∧
      lorentzInner (w s) (w s) = 1 ∧
      lorentzInner (deriv w s) (deriv w s) = 1 ∧
      deriv w s ≠ 0 ∧
      lorentzP γ w s = 0 := fun s _ ↦ by
    change lorentzInner (deriv w s) (w s) = 0 ∧
      lorentzInner (w s) (w s) = 1 ∧
      lorentzInner (deriv w s) (deriv w s) = 1 ∧
      deriv w s ≠ 0 ∧
      lorentzP w w s = 0
    have h1 : lorentzInner (deriv w s) (w s) = 0 := by
      rw [(hdw s).deriv, lorentzInner_apply]; simp [w]; ring
    have h2 : lorentzInner (w s) (w s) = 1 := by
      rw [lorentzInner_apply]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      linear_combination c ^ 2 * Real.cos_sq_add_sin_sq (s / c) + hunit
    have h3 : lorentzInner (deriv w s) (deriv w s) = 1 := by
      rw [(hdw s).deriv, lorentzInner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
      linarith [Real.sin_sq_add_cos_sq (s / c)]
    have h4 : deriv w s ≠ 0 := fun h0 ↦ by
      rw [h0, lorentzInner_zero_left] at h3; norm_num at h3
    have h5 : lorentzP w w s = 0 := by rw [lorentzP_def, det3_self_outer]
    exact ⟨h1, h2, h3, h4, h5⟩
  have hmax : IsAlphaSingularMaximalOn α v X U := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn α v X U).mpr
      ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hp1 : p 1 ∈ Ioo (0 : ℝ) 1 := hp.2
      have hX0 : PseudoEuclidean.coordPartial 0 X p =
          ![-(1 + p 1) * Real.sin (p 0 / c), (1 + p 1) * Real.cos (p 0 / c), 0] := by
        rw [coordPartial_lorentzRuledSurface (hdw (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdw (p 0)).deriv]
        ext i; fin_cases i <;> simp <;> ring
      have hX1 : PseudoEuclidean.coordPartial 1 X p = w (p 0) := by
        rw [coordPartial_lorentzRuledSurface (hdw (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1]; rfl
      have hE : lorentzE X p = (1 + p 1) ^ 2 := by
        rw [lorentzE_def, hX0, lorentzInner_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
        linear_combination (1 + p 1) ^ 2 * Real.sin_sq_add_cos_sq (p 0 / c)
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, hX0, hX1, lorentzInner_apply]; simp [w]; ring
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, hX1, (hframe (p 0) hp.1).2.1]
      have hE_pos : 0 < lorentzE X p := by
        rw [hE]; exact sq_pos_of_pos (by linarith [hp1.1])
      refine ⟨⟨by rw [lorentzMetricDisc_def, hE, hF, hG]; nlinarith [hE_pos], hE_pos⟩, ?_⟩
      have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
      rw [mem_lorentzHalfSpace_iff]
      dsimp only [X]
      rw [hp', lorentzRuledSurface_apply, lorentzInner_apply]
      simp only [γ, w, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hp1.1, hs₀_pos]
    · have hp1 : p 1 ∈ Ioo (0 : ℝ) 1 := hp.2
      have hX0 : PseudoEuclidean.coordPartial 0 X p =
          ![-(1 + p 1) * Real.sin (p 0 / c), (1 + p 1) * Real.cos (p 0 / c), 0] := by
        rw [coordPartial_lorentzRuledSurface (hdw (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 0, (hdw (p 0)).deriv]
        ext i; fin_cases i <;> simp <;> ring
      have hX1 : PseudoEuclidean.coordPartial 1 X p = w (p 0) := by
        rw [coordPartial_lorentzRuledSurface (hdw (p 0)).differentiableAt
          (hdw (p 0)).differentiableAt 1]; rfl
      have hE : lorentzE X p = (1 + p 1) ^ 2 := by
        rw [lorentzE_def, hX0, lorentzInner_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero, sub_zero]
        linear_combination (1 + p 1) ^ 2 * Real.sin_sq_add_cos_sq (p 0 / c)
      have hF : lorentzF X p = 0 := by
        rw [lorentzF_def, hX0, hX1, lorentzInner_apply]; simp [w]; ring
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, hX1, (hframe (p 0) hp.1).2.1]
      have hdisc : lorentzMetricDisc X p = (1 + p 1) ^ 2 := by
        rw [lorentzMetricDisc_def, hE, hF, hG]; ring
      have h00 : PseudoEuclidean.secondPartial 0 0 X p =
          ![-(1 + p 1) * c⁻¹ * Real.cos (p 0 / c),
            -(1 + p 1) * c⁻¹ * Real.sin (p 0 / c), 0] := by
        rw [secondPartial_lorentzRuledSurface hw_cd.contDiffAt hw_cd.contDiffAt 0 0, hddw (p 0)]
        ext i; fin_cases i <;> simp <;> ring
      have h11 : PseudoEuclidean.secondPartial 1 1 X p = 0 :=
        secondPartial_lorentzRuledSurface hw_cd.contDiffAt hw_cd.contDiffAt 1 1
      have hdet00 : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 0 X p) = -((1 + p 1) ^ 2 * c⁻¹ * s₀) := by
        rw [hX0, hX1, h00, det3_apply]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination -((1 + p 1) ^ 2 * c⁻¹ * s₀) * Real.sin_sq_add_cos_sq (p 0 / c)
      have hdetv : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          v = (1 + p 1) * c := by
        rw [hX0, hX1, det3_apply]
        simp only [w, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (1 + p 1) * c * Real.sin_sq_add_cos_sq (p 0 / c)
      have hXv : lorentzInner (X p) v = (1 + p 1) * s₀ := by
        have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
        dsimp only [X]
        rw [hp', lorentzRuledSurface_apply, lorentzInner_apply]
        simp [γ, w, v]; ring
      rw [hG, hF, hdisc, h11, det3_zero_right, hdet00, hdetv, hXv]
      have hp1_ne : (1 + p 1) ≠ 0 := by linarith [hp1.1]
      field_simp [hp1_ne, hs₀_pos.ne', hc_pos.ne']
      linear_combination -(1 + p 1) ^ 2 * hs₀_sq
  have hncyl : ¬ IsLorentzCylindricalOn w I :=
    not_cylindrical_of_ne (show (1 / 2 : ℝ) ∈ I from ⟨by norm_num, by norm_num⟩)
      (hframe (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.2.1
  have hnplan : ¬ IsLorentzPlanarOn X U := by
    rintro ⟨n, d, hn0, hpl⟩
    have hwn : ∀ s ∈ I, lorentzInner (w s) n = 0 := fun s hs ↦ by
      have h1 := hpl ![s, 1 / 4] ⟨hs, by norm_num, by norm_num⟩
      have h2 := hpl ![s, 1 / 2] ⟨hs, by norm_num, by norm_num⟩
      simp only [X, lorentzRuledSurface_apply, γ, lorentzInner_add_left,
        lorentzInner_smul_left] at h1 h2
      linarith
    have hdw_n : ∀ s ∈ I, lorentzInner (deriv w s) n = 0 := fun s hs ↦ by
      have hev : (fun r ↦ lorentzInner (w r) n) =ᶠ[nhds s] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hwn
      have hd := (hasDerivAt_lorentzInner (hdw s) (hasDerivAt_const s n)).deriv
      rw [hev.deriv_eq, deriv_const, lorentzInner_zero_right, add_zero, ← (hdw s).deriv] at hd
      exact hd.symm
    have hddw_n : lorentzInner (deriv (deriv w) (1 / 2 : ℝ)) n = 0 := by
      have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
      have hev : (fun r ↦ lorentzInner (deriv w r) n) =ᶠ[nhds (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hhalf) hdw_n
      have hdw_d : DifferentiableAt ℝ (deriv w) (1 / 2 : ℝ) :=
        ((hw_cd.contDiffOn.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
          (isOpen_Ioo.mem_nhds hhalf)).differentiableAt one_ne_zero
      have hd := (hasDerivAt_lorentzInner hdw_d.hasDerivAt (hasDerivAt_const _ n)).deriv
      rw [hev.deriv_eq, deriv_const, lorentzInner_zero_right, add_zero] at hd
      exact hd.symm
    have hdet_ne : det3 (w (1 / 2 : ℝ)) (deriv w (1 / 2 : ℝ))
        (deriv (deriv w) (1 / 2 : ℝ)) ≠ 0 := by
      rw [(hdw (1 / 2 : ℝ)).deriv, hddw (1 / 2 : ℝ), det3_apply]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hval : c * Real.cos (1 / 2 / c) * Real.cos (1 / 2 / c) * 0 -
          c * Real.cos (1 / 2 / c) * 0 * (-(c⁻¹) * Real.sin (1 / 2 / c)) -
          c * Real.sin (1 / 2 / c) * -Real.sin (1 / 2 / c) * 0 +
          c * Real.sin (1 / 2 / c) * 0 * (-(c⁻¹) * Real.cos (1 / 2 / c)) +
          s₀ * -Real.sin (1 / 2 / c) * (-(c⁻¹) * Real.sin (1 / 2 / c)) -
          s₀ * Real.cos (1 / 2 / c) * (-(c⁻¹) * Real.cos (1 / 2 / c)) = s₀ * c⁻¹ := by
        linear_combination (s₀ * c⁻¹) * Real.sin_sq_add_cos_sq (1 / 2 / c)
      rw [hval]
      exact mul_ne_zero hs₀_pos.ne' (inv_ne_zero hc_pos.ne')
    exact hn0 (eq_zero_of_lorentzInner_eq_zero_of_det3_ne_zero hdet_ne
      (hwn (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩)
      (hdw_n (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩) hddw_n)
  exact ⟨by rw [isTimelikeVec3_iff, lorentzInner_apply]; norm_num, hγγ, hframe, hmax, hncyl,
    hnplan⟩

end CircularConePos

/-! ### 4. `α = -1/4` (`α₃ = -1/2`) Non-Null `δ = -1` Counterexample -/

section NonNullNegQuarter

/-- **Sharpness counterexample at $\alpha = -1/4$ ($\alpha_3 = -1/2$ in Eq. (3), $\delta = -1$)**:
with $w(s) = (\cosh s, 0, \sinh s)$ ($\langle w, w \rangle_L = 1$,
$\langle w', w' \rangle_L = -1$), $\vec{v} = (0, 0, -1)$, and $C^3$ directrix
$\gamma(s) = \bigl(\int_{3/4}^s \frac{\cosh^2 r}{2 \sinh r \sqrt{\sinh r}}\,dr,\,
-\int_{3/4}^s (\sinh r)^{-1/2}\,dr,\, \sqrt{\sinh s}\bigr)$ on
$U = (1/2, 1) \times (-1/4, 1/4)$, the ruled surface $X(s, t) = \gamma(s) + t w(s)$ is
spacelike in $\mathbb{L}^3_+(\vec{v})$, satisfies $\langle \gamma', \gamma' \rangle_L > 0$,
$\langle \gamma', w' \rangle_L = 0$, $P(s) \neq 0$, and `IsAlphaSingularMaximalOn (-1/4) v X U`
(equivalently `SatisfiesLorentzAuxEqOn (-1) (-1/2) v X U`), yet is neither cylindrical nor
planar. Thus $\delta = -1$ alone does not exclude $\alpha = -1/4$. -/
theorem nonNull_delta_neg_neg_quarter :
    let v : 𝕃³ := ![0, 0, -1]
    let w : ℝ → 𝕃³ := fun s ↦ ![Real.cosh s, 0, Real.sinh s]
    let f₀ : ℝ → ℝ := fun r ↦ Real.cosh r ^ 2 / (2 * Real.sinh r * √(Real.sinh r))
    let f₁ : ℝ → ℝ := fun r ↦ -(√(Real.sinh r))⁻¹
    let γ : ℝ → 𝕃³ := fun s ↦
      ![∫ r in (3 / 4 : ℝ)..s, f₀ r, ∫ r in (3 / 4 : ℝ)..s, f₁ r, √(Real.sinh s)]
    let X := lorentzRuledSurface γ w
    let I : Set ℝ := Ioo (1 / 2 : ℝ) 1
    let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)}
    IsTimelikeVec3 v ∧
      ContDiffOn ℝ 3 γ I ∧
      ContDiffOn ℝ 3 w I ∧
      (∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s)) ∧
      (∀ s ∈ I, lorentzInner (w s) (w s) = 1 ∧
        lorentzInner (deriv w s) (deriv w s) = -1 ∧
        deriv w s ≠ 0 ∧
        lorentzInner (deriv γ s) (deriv w s) = 0 ∧
        lorentzP γ w s ≠ 0) ∧
      IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v X U ∧
      SatisfiesLorentzAuxEqOn (-1) (-(1 / 2 : ℝ)) v X U ∧
      ¬ IsLorentzCylindricalOn w I ∧
      ¬ IsLorentzPlanarOn X U := by
  dsimp only
  let v : 𝕃³ := ![0, 0, -1]
  let w : ℝ → 𝕃³ := fun s ↦ ![Real.cosh s, 0, Real.sinh s]
  let f₀ : ℝ → ℝ := fun r ↦ Real.cosh r ^ 2 / (2 * Real.sinh r * √(Real.sinh r))
  let f₁ : ℝ → ℝ := fun r ↦ -(√(Real.sinh r))⁻¹
  let γ : ℝ → 𝕃³ := fun s ↦
    ![∫ r in (3 / 4 : ℝ)..s, f₀ r, ∫ r in (3 / 4 : ℝ)..s, f₁ r, √(Real.sinh s)]
  let X := lorentzRuledSurface γ w
  let I : Set ℝ := Ioo (1 / 2 : ℝ) 1
  let U : Set (Fin 2 → ℝ) := {p | p 0 ∈ I ∧ p 1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)}
  have hsinh_pos : ∀ s ∈ I, 0 < Real.sinh s := fun s hs ↦
    Real.sinh_pos_iff.mpr (by linarith [hs.1])
  have hsinh_lt : ∀ s ∈ I, Real.sinh s < 2 := fun s hs ↦ by
    have h1 : Real.sinh s < Real.sinh 1 := Real.sinh_strictMono hs.2
    have h2 : Real.sinh 1 = (Real.exp 1 - (Real.exp 1)⁻¹) / 2 := by
      rw [Real.sinh_eq 1, Real.exp_neg 1]
    have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
    linarith
  have hsqrt_sinh_pos : ∀ s ∈ I, 0 < √(Real.sinh s) := fun s hs ↦
    Real.sqrt_pos.mpr (hsinh_pos s hs)
  have hsqrt_sinh_lt : ∀ s ∈ I, √(Real.sinh s) < 2 := fun s hs ↦
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [hsinh_lt s hs])
  have hf₀_cd : ContDiffOn ℝ 2 f₀ I := by
    have hsinh_cd : ContDiffOn ℝ 2 Real.sinh I := Real.contDiff_sinh.contDiffOn
    have hcosh_cd : ContDiffOn ℝ 2 Real.cosh I := Real.contDiff_cosh.contDiffOn
    have hsq_cd : ContDiffOn ℝ 2 (fun r ↦ √(Real.sinh r)) I :=
      hsinh_cd.sqrt fun r hr ↦ (hsinh_pos r hr).ne'
    have hden_ne : ∀ r ∈ I, 2 * Real.sinh r * √(Real.sinh r) ≠ 0 := fun r hr ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (hsinh_pos r hr).ne') (hsqrt_sinh_pos r hr).ne'
    exact (hcosh_cd.pow 2).div ((contDiffOn_const.mul hsinh_cd).mul hsq_cd) hden_ne
  have hf₁_cd : ContDiffOn ℝ 2 f₁ I := by
    have hsq_cd : ContDiffOn ℝ 2 (fun r ↦ √(Real.sinh r)) I :=
      Real.contDiff_sinh.contDiffOn.sqrt fun r hr ↦ (hsinh_pos r hr).ne'
    exact (hsq_cd.inv fun r hr ↦ (hsqrt_sinh_pos r hr).ne').neg
  have hsq3_cd : ContDiffOn ℝ 3 (fun r ↦ √(Real.sinh r)) I :=
    Real.contDiff_sinh.contDiffOn.sqrt fun r hr ↦ (hsinh_pos r hr).ne'
  have hs0 : (3 / 4 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  obtain ⟨hF₀_cd, hF₀_has⟩ := integral_contDiffOn_three isOpen_Ioo isPreconnected_Ioo hs0 hf₀_cd
  obtain ⟨hF₁_cd, hF₁_has⟩ := integral_contDiffOn_three isOpen_Ioo isPreconnected_Ioo hs0 hf₁_cd
  have hγ_cd : ContDiffOn ℝ 3 γ I := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact hF₀_cd
    · exact hF₁_cd
    · exact hsq3_cd
  have hw_cd : ContDiffOn ℝ 3 w I := by
    rw [contDiffOn_pi]; intro i; fin_cases i
    · exact Real.contDiff_cosh.contDiffOn
    · exact contDiffOn_const
    · exact Real.contDiff_sinh.contDiffOn
  have hdγ : ∀ s ∈ I, HasDerivAt γ ![f₀ s, f₁ s, Real.cosh s / (2 * √(Real.sinh s))] s :=
    fun s hs ↦ by
      refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
      · exact hF₀_has s hs
      · exact hF₁_has s hs
      · exact deriv_of_hasDerivAt_sqrt_sinh (hsinh_pos s hs)
  have hdw : ∀ s, HasDerivAt w ![Real.sinh s, 0, Real.cosh s] s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · dsimp; exact Real.hasDerivAt_cosh s
    · exact hasDerivAt_const s 0
    · dsimp; exact Real.hasDerivAt_sinh s
  have hddw : ∀ s, deriv (deriv w) s = w s := fun s ↦ by
    have hfn : deriv w = fun r ↦ ![Real.sinh r, 0, Real.cosh r] :=
      funext fun r ↦ (hdw r).deriv
    rw [hfn]; refine (hasDerivAt_pi.mpr fun i ↦ ?_).deriv; fin_cases i
    · dsimp; exact Real.hasDerivAt_sinh s
    · exact hasDerivAt_const s 0
    · dsimp; exact Real.hasDerivAt_cosh s
  have hddγ_f : ∀ s ∈ I, HasDerivAt (fun r ↦ √(Real.sinh r))
      (Real.cosh s / (2 * √(Real.sinh s))) s := fun s hs ↦
    deriv_of_hasDerivAt_sqrt_sinh (hsinh_pos s hs)
  have hdf₀_eq : ∀ s ∈ I, HasDerivAt f₀
      ((4 * Real.sinh s ^ 2 * Real.cosh s -
        3 * Real.cosh s ^ 3) / (4 * Real.sinh s ^ 2 * √(Real.sinh s))) s := fun s hs ↦ by
    have hS : 0 < Real.sinh s := hsinh_pos s hs
    have hsqS : 0 < √(Real.sinh s) := hsqrt_sinh_pos s hs
    have hden_ne : 2 * Real.sinh s * √(Real.sinh s) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hS.ne') hsqS.ne'
    have hnum := (Real.hasDerivAt_cosh s).pow 2
    have hden := ((Real.hasDerivAt_sinh s).const_mul 2).mul (hddγ_f s hs)
    have hdiv := hnum.div hden hden_ne
    refine hdiv.congr_deriv ?_
    dsimp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat]
    have hsq2 : √(Real.sinh s) ^ 2 = Real.sinh s := Real.sq_sqrt hS.le
    have hcs2 : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hcs3 : Real.cosh s ^ 3 = Real.cosh s * (Real.sinh s ^ 2 + 1) := by
      linear_combination Real.cosh s * hcs2
    field_simp [hS.ne', hsqS.ne']
    simp only [hsq2, hcs2, hcs3]
    ring
  have hdf₁_eq : ∀ s ∈ I, HasDerivAt f₁
      (Real.cosh s / (2 * Real.sinh s * √(Real.sinh s))) s := fun s hs ↦ by
    have hS : 0 < Real.sinh s := hsinh_pos s hs
    have hsqS : 0 < √(Real.sinh s) := hsqrt_sinh_pos s hs
    have hinv := ((hddγ_f s hs).inv hsqS.ne').neg
    refine hinv.congr_deriv ?_
    have hsq2 : √(Real.sinh s) ^ 2 = Real.sinh s := Real.sq_sqrt hS.le
    field_simp [hS.ne', hsqS.ne']
    rw [hsq2]
  have hdf₂_eq : ∀ s ∈ I, HasDerivAt (fun r ↦ Real.cosh r / (2 * √(Real.sinh r)))
      ((2 * Real.sinh s ^ 2 - Real.cosh s ^ 2) / (4 * Real.sinh s * √(Real.sinh s))) s :=
    fun s hs ↦ by
      have hS : 0 < Real.sinh s := hsinh_pos s hs
      have hsqS : 0 < √(Real.sinh s) := hsqrt_sinh_pos s hs
      have hden_ne : 2 * √(Real.sinh s) ≠ 0 := mul_ne_zero two_ne_zero hsqS.ne'
      have hdiv := (Real.hasDerivAt_cosh s).div ((hddγ_f s hs).const_mul 2) hden_ne
      refine hdiv.congr_deriv ?_
      have hsq2 : √(Real.sinh s) ^ 2 = Real.sinh s := Real.sq_sqrt hS.le
      field_simp [hS.ne', hsqS.ne']
      rw [hsq2]; ring
  have hddγ : ∀ s ∈ I, deriv (deriv γ) s =
      ![(4 * Real.sinh s ^ 2 * Real.cosh s -
          3 * Real.cosh s ^ 3) / (4 * Real.sinh s ^ 2 * √(Real.sinh s)),
        Real.cosh s / (2 * Real.sinh s * √(Real.sinh s)),
        (2 * Real.sinh s ^ 2 - Real.cosh s ^ 2) / (4 * Real.sinh s * √(Real.sinh s))] :=
    fun s hs ↦ by
      have hev : deriv γ =ᶠ[nhds s]
          fun r ↦ ![f₀ r, f₁ r, Real.cosh r / (2 * √(Real.sinh r))] := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hdγ r hr).deriv
      have hhas : HasDerivAt
          (fun r ↦ ![f₀ r, f₁ r, Real.cosh r / (2 * √(Real.sinh r))])
          ![(4 * Real.sinh s ^ 2 * Real.cosh s -
              3 * Real.cosh s ^ 3) / (4 * Real.sinh s ^ 2 * √(Real.sinh s)),
            Real.cosh s / (2 * Real.sinh s * √(Real.sinh s)),
            (2 * Real.sinh s ^ 2 - Real.cosh s ^ 2) / (4 * Real.sinh s * √(Real.sinh s))] s := by
        refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
        · exact hdf₀_eq s hs
        · exact hdf₁_eq s hs
        · exact hdf₂_eq s hs
      rw [hev.deriv_eq, hhas.deriv]
  have hγγ : ∀ s ∈ I, 0 < lorentzInner (deriv γ s) (deriv γ s) := fun s hs ↦ by
    rw [(hdγ s hs).deriv, lorentzInner_apply]
    simp only [f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hS : 0 < Real.sinh s := hsinh_pos s hs
    have hsqS : 0 < √(Real.sinh s) := hsqrt_sinh_pos s hs
    have hsq2 : √(Real.sinh s) ^ 2 = Real.sinh s := Real.sq_sqrt hS.le
    have hcs2 : Real.cosh s ^ 2 = Real.sinh s ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have hcs4 : Real.cosh s ^ 4 = (Real.sinh s ^ 2 + 1) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hcs2]
    have hid : (Real.cosh s ^ 2 / (2 * Real.sinh s * √(Real.sinh s))) *
          (Real.cosh s ^ 2 / (2 * Real.sinh s * √(Real.sinh s))) +
          (-(√(Real.sinh s))⁻¹ * -(√(Real.sinh s))⁻¹) -
          (Real.cosh s / (2 * √(Real.sinh s))) * (Real.cosh s / (2 * √(Real.sinh s))) =
        (Real.cosh s ^ 2 + 4 * Real.sinh s ^ 2) / (4 * Real.sinh s ^ 3) := by
      field_simp [hS.ne', hsqS.ne']
      simp only [hsq2, hcs4, hcs2]
      ring
    rw [hid]
    exact div_pos (by positivity) (by positivity)
  have hframe : ∀ s ∈ I, lorentzInner (w s) (w s) = 1 ∧
      lorentzInner (deriv w s) (deriv w s) = -1 ∧
      deriv w s ≠ 0 ∧
      lorentzInner (deriv γ s) (deriv w s) = 0 ∧
      lorentzP γ w s ≠ 0 := fun s hs ↦ by
    have hS : 0 < Real.sinh s := hsinh_pos s hs
    have hsqS : 0 < √(Real.sinh s) := hsqrt_sinh_pos s hs
    have h1 : lorentzInner (w s) (w s) = 1 := by
      rw [lorentzInner_apply]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      linear_combination Real.cosh_sq_sub_sinh_sq s
    have h2 : lorentzInner (deriv w s) (deriv w s) = -1 := by
      rw [(hdw s).deriv, lorentzInner_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero]
      linarith [Real.cosh_sq_sub_sinh_sq s]
    have h3 : deriv w s ≠ 0 := fun h0 ↦ by
      rw [h0, lorentzInner_zero_left] at h2; norm_num at h2
    have h4 : lorentzInner (deriv γ s) (deriv w s) = 0 := by
      rw [(hdγ s hs).deriv, (hdw s).deriv, lorentzInner_apply]
      simp only [f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp [hS.ne', hsqS.ne']; ring
    have h5 : lorentzP γ w s ≠ 0 := by
      rw [lorentzP_def, (hdγ s hs).deriv, (hdw s).deriv, det3_apply]
      simp only [w, f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hid : (Real.cosh s ^ 2 / (2 * Real.sinh s * √(Real.sinh s)) * 0 * Real.cosh s -
            Real.cosh s ^ 2 / (2 * Real.sinh s * √(Real.sinh s)) * Real.sinh s * 0 -
            -(√(Real.sinh s))⁻¹ * Real.cosh s * Real.cosh s +
            -(√(Real.sinh s))⁻¹ * Real.sinh s * Real.sinh s +
            Real.cosh s / (2 * √(Real.sinh s)) * Real.cosh s * 0 -
            Real.cosh s / (2 * √(Real.sinh s)) * 0 * Real.sinh s) = (√(Real.sinh s))⁻¹ := by
        linear_combination (√(Real.sinh s))⁻¹ * Real.cosh_sq_sub_sinh_sq s
      rw [hid]
      exact inv_ne_zero hsqS.ne'
    exact ⟨h1, h2, h3, h4, h5⟩
  have hγ_cd2 : ContDiffOn ℝ 2 γ I := hγ_cd.of_le (by norm_num)
  have hw_cd2 : ContDiffOn ℝ 2 w I := hw_cd.of_le (by norm_num)
  have hpoint : ∀ p ∈ U, IsSpacelikeSurfaceAt X p ∧ X p ∈ lorentzHalfSpace v ∧
      (lorentzG X p * det3 (PseudoEuclidean.coordPartial 0 X p)
          (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 0 X p) -
        2 * lorentzF X p * det3 (PseudoEuclidean.coordPartial 0 X p)
          (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 0 1 X p) +
        lorentzE X p * det3 (PseudoEuclidean.coordPartial 0 X p)
          (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.secondPartial 1 1 X p) =
        -1 * (-(1 / 2 : ℝ)) * (lorentzMetricDisc X p / lorentzInner (X p) v) *
          det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) v) :=
    fun p hp ↦ by
      have hs : p 0 ∈ I := hp.1
      have ht : p 1 ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4) := hp.2
      have hS : 0 < Real.sinh (p 0) := hsinh_pos (p 0) hs
      have hsqS : 0 < √(Real.sinh (p 0)) := hsqrt_sinh_pos (p 0) hs
      have hsq2 : √(Real.sinh (p 0)) ^ 2 = Real.sinh (p 0) := Real.sq_sqrt hS.le
      have hsq3 : √(Real.sinh (p 0)) ^ 3 = Real.sinh (p 0) * √(Real.sinh (p 0)) := by
        rw [pow_succ, hsq2]
      have hsq4 : √(Real.sinh (p 0)) ^ 4 = Real.sinh (p 0) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]
      have hcs : Real.cosh (p 0) ^ 2 - Real.sinh (p 0) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (p 0)
      have hcs2 : Real.cosh (p 0) ^ 2 = Real.sinh (p 0) ^ 2 + 1 := by linarith [hcs]
      have hcs3 : Real.cosh (p 0) ^ 3 = Real.cosh (p 0) * (Real.sinh (p 0) ^ 2 + 1) := by
        linear_combination Real.cosh (p 0) * hcs2
      have hcs4 : Real.cosh (p 0) ^ 4 = (Real.sinh (p 0) ^ 2 + 1) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hcs2]
      have hγ_cd_at : ContDiffAt ℝ 2 γ (p 0) := hγ_cd2.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hw_cd_at : ContDiffAt ℝ 2 w (p 0) := hw_cd2.contDiffAt (isOpen_Ioo.mem_nhds hs)
      have hγ_d : DifferentiableAt ℝ γ (p 0) := hγ_cd_at.differentiableAt (by norm_num)
      have hw_d : DifferentiableAt ℝ w (p 0) := hw_cd_at.differentiableAt (by norm_num)
      have hX0 : PseudoEuclidean.coordPartial 0 X p =
          ![f₀ (p 0) + p 1 * Real.sinh (p 0), f₁ (p 0),
            Real.cosh (p 0) / (2 * √(Real.sinh (p 0))) + p 1 * Real.cosh (p 0)] := by
        rw [coordPartial_lorentzRuledSurface hγ_d hw_d 0, (hdγ (p 0) hs).deriv, (hdw (p 0)).deriv]
        ext i; fin_cases i <;> simp
      have hX1 : PseudoEuclidean.coordPartial 1 X p = w (p 0) := by
        rw [coordPartial_lorentzRuledSurface hγ_d hw_d 1]; rfl
      have h00 : PseudoEuclidean.secondPartial 0 0 X p =
          ![(4 * Real.sinh (p 0) ^ 2 * Real.cosh (p 0) -
              3 * Real.cosh (p 0) ^ 3) / (4 * Real.sinh (p 0) ^ 2 * √(Real.sinh (p 0))) +
              p 1 * Real.cosh (p 0),
            Real.cosh (p 0) / (2 * Real.sinh (p 0) * √(Real.sinh (p 0))),
            (2 * Real.sinh (p 0) ^ 2 - Real.cosh (p 0) ^ 2) /
              (4 * Real.sinh (p 0) * √(Real.sinh (p 0))) + p 1 * Real.sinh (p 0)] := by
        rw [secondPartial_lorentzRuledSurface hγ_cd_at hw_cd_at 0 0,
          hddγ (p 0) hs, hddw (p 0)]
        ext i; fin_cases i <;> simp [w]
      have h01 : PseudoEuclidean.secondPartial 0 1 X p = deriv w (p 0) :=
        secondPartial_lorentzRuledSurface hγ_cd_at hw_cd_at 0 1
      have h11 : PseudoEuclidean.secondPartial 1 1 X p = 0 :=
        secondPartial_lorentzRuledSurface hγ_cd_at hw_cd_at 1 1
      have hp₀ : lorentzInner (deriv γ (p 0)) (w (p 0)) =
          Real.cosh (p 0) / (2 * Real.sinh (p 0) * √(Real.sinh (p 0))) := by
        rw [(hdγ (p 0) hs).deriv, lorentzInner_apply]
        simp only [w, f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hS.ne', hsqS.ne']
        simp only [hcs3]
        ring
      have hF : lorentzF X p = Real.cosh (p 0) / (2 * Real.sinh (p 0) * √(Real.sinh (p 0))) := by
        rw [lorentzF_def, coordPartial_lorentzRuledSurface hγ_d hw_d 0, hX1]
        simp only [ite_true, lorentzInner_add_left, lorentzInner_smul_left]
        have hww' : lorentzInner (deriv w (p 0)) (w (p 0)) = 0 := by
          rw [(hdw (p 0)).deriv, lorentzInner_apply]; simp [w]; ring
        rw [hp₀, hww', mul_zero, add_zero]
      have hG : lorentzG X p = 1 := by
        rw [lorentzG_def, hX1, (hframe (p 0) hs).1]
      have hE : lorentzE X p =
          (Real.cosh (p 0) / (2 * Real.sinh (p 0) * √(Real.sinh (p 0)))) ^ 2 +
            (Real.sinh (p 0))⁻¹ - p 1 ^ 2 := by
        rw [lorentzE_def, coordPartial_lorentzRuledSurface hγ_d hw_d 0]
        simp only [ite_true, lorentzInner_add_left, lorentzInner_add_right,
          lorentzInner_smul_left, lorentzInner_smul_right,
          lorentzInner_comm (deriv w (p 0)) (deriv γ (p 0)),
          (hframe (p 0) hs).2.2.2.1, (hframe (p 0) hs).2.1, mul_zero, add_zero, zero_add]
        rw [(hdγ (p 0) hs).deriv, lorentzInner_apply]
        simp only [f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hS.ne', hsqS.ne']
        simp only [hsq2, hcs4, hcs2]
        ring
      have hdisc : lorentzMetricDisc X p = (Real.sinh (p 0))⁻¹ - p 1 ^ 2 := by
        rw [lorentzMetricDisc_def, hE, hF, hG]; ring
      have hinv_gt : (1 / 2 : ℝ) < (Real.sinh (p 0))⁻¹ := by
        have hmul : Real.sinh (p 0) * (Real.sinh (p 0))⁻¹ = 1 := mul_inv_cancel₀ hS.ne'
        have hinv_pos : 0 < (Real.sinh (p 0))⁻¹ := inv_pos.mpr hS
        nlinarith [hsinh_lt (p 0) hs]
      have hdisc_pos : 0 < lorentzMetricDisc X p := by
        rw [hdisc]; nlinarith [ht.1, ht.2]
      have hE_pos : 0 < lorentzE X p := by
        have hEG : lorentzE X p * lorentzG X p = lorentzMetricDisc X p + lorentzF X p ^ 2 := by
          rw [lorentzMetricDisc_def]; ring
        rw [hG, mul_one] at hEG
        nlinarith [hdisc_pos, sq_nonneg (lorentzF X p)]
      have hdet01 : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 1 X p) = (√(Real.sinh (p 0)))⁻¹ := by
        rw [h01, coordPartial_lorentzRuledSurface hγ_d hw_d 0, hX1]
        simp only [ite_true, det3_add_left, det3_smul_left]
        rw [(hdγ (p 0) hs).deriv, (hdw (p 0)).deriv, det3_self_outer, mul_zero, add_zero,
          det3_apply]
        simp only [w, f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        linear_combination (√(Real.sinh (p 0)))⁻¹ * hcs
      have hdet00 : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          (PseudoEuclidean.secondPartial 0 0 X p) =
          Real.cosh (p 0) / (2 * Real.sinh (p 0) ^ 2) +
            p 1 * Real.cosh (p 0) / (2 * Real.sinh (p 0) * √(Real.sinh (p 0))) := by
        rw [hX0, hX1, h00, det3_apply]
        simp only [w, f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hS.ne', hsqS.ne']
        ring_nf
        simp only [hsq2, hcs3]
        ring
      have hdetv : det3 (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p)
          v = -(Real.cosh (p 0) / √(Real.sinh (p 0))) := by
        rw [hX0, hX1, det3_apply]
        simp only [w, v, f₀, f₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        field_simp [hsqS.ne']
        simp only [hcs2]
        ring
      have hXv : lorentzInner (X p) v = √(Real.sinh (p 0)) + p 1 * Real.sinh (p 0) := by
        have hp' : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
        dsimp only [X]
        rw [hp', lorentzRuledSurface_apply, lorentzInner_apply]
        simp [γ, w, v]
      have hXv_pos : 0 < √(Real.sinh (p 0)) + p 1 * Real.sinh (p 0) := by
        have hfac : √(Real.sinh (p 0)) + p 1 * Real.sinh (p 0) =
            √(Real.sinh (p 0)) * (1 + p 1 * √(Real.sinh (p 0))) := by
          linear_combination -p 1 * hsq2
        have h1_pos : 0 < 1 + p 1 * √(Real.sinh (p 0)) := by
          nlinarith [ht.1, ht.2, hsqrt_sinh_pos (p 0) hs, hsqrt_sinh_lt (p 0) hs]
        rw [hfac]
        exact mul_pos hsqS h1_pos
      have hhalf : X p ∈ lorentzHalfSpace v := by
        rw [mem_lorentzHalfSpace_iff, hXv]; exact hXv_pos
      refine ⟨⟨hdisc_pos, hE_pos⟩, hhalf, ?_⟩
      rw [hG, hF, hdisc, h11, det3_zero_right, hdet00, hdet01, hdetv, hXv]
      have hXv_pos' : √(Real.sinh (p 0)) + Real.sinh (p 0) * p 1 ≠ 0 := by linarith [hXv_pos]
      field_simp [hS.ne', hsqS.ne', hXv_pos', hXv_pos.ne']
      ring_nf
      simp only [hsq3, hsq2]
      ring
  have haux : SatisfiesLorentzAuxEqOn (-1) (-(1 / 2 : ℝ)) v X U :=
    fun p hp ↦ (hpoint p hp).2.2
  have hmax : IsAlphaSingularMaximalOn (-(1 / 4 : ℝ)) v X U := by
    refine (isAlphaSingularMaximalOn_iff_satisfiesLorentzAuxEqOn (-(1 / 4 : ℝ)) v X U).mpr
      ⟨fun p hp ↦ ⟨(hpoint p hp).1, (hpoint p hp).2.1⟩, ?_⟩
    rw [show (2 * (-(1 / 4 : ℝ))) = -(1 / 2 : ℝ) by norm_num]
    exact haux
  have hncyl : ¬ IsLorentzCylindricalOn w I :=
    not_cylindrical_of_ne hs0 (hframe (3 / 4 : ℝ) hs0).2.2.1
  have hnplan : ¬ IsLorentzPlanarOn X U :=
    not_isLorentzPlanarOn_of_det3_ne_zero isOpen_Ioo (s := (3 / 4 : ℝ))
      (t₁ := -(1 / 8 : ℝ)) (t₂ := 1 / 8)
      hs0 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      (hdγ (3 / 4) hs0).differentiableAt (hdw (3 / 4)).differentiableAt
      (by
        have hP := (hframe (3 / 4 : ℝ) hs0).2.2.2.2
        rwa [lorentzP_def] at hP)
  exact ⟨by rw [isTimelikeVec3_iff, lorentzInner_apply]; norm_num, hγ_cd, hw_cd, hγγ, hframe,
    hmax, haux, hncyl, hnplan⟩

end NonNullNegQuarter

end Papers.arxiv_2308_05499

end
