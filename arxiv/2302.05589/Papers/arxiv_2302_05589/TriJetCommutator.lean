module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05589.DelayOperators

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Three-Point Variational Operators and Middle-Slot Commutator Identity

Three-point first- and second-order prolonged generator actions `prolongTriJet1` and
`prolongTriJet2`, the middle-slot Euler-Lagrange variational operator `triMidEulerLagrange`, the
two-step Lagrangian sum `triLagSum`, the identification `triMidEulerLagrange (triLagSum L) =
elsgoltsJet L`, and the general three-point variational commutator identity for state-independent
time-component generators.

## Main declarations

- **Three-point prolongations and variational operators**: `PlanarVectorField.prolongTriJet1`,
  `PlanarVectorField.prolongTriJet2`, `triMidEulerLagrange`, `triLagSum`.
- **Commutator and congruence API**: `triTotalDerivBar_congr_of_eventuallyEq`,
  `triMidEulerLagrange_congr_of_eventuallyEq`, `triMidEulerLagrange_triLagSum`,
  `triMidEulerLagrange_prolongTriJet1_eq`.

## Source correspondence

All results are proved under standard Lean axioms (`main.tex`,
`arXiv:2302.05589v1`, Section 5):
- `\label{lemma2-1}`: `PlanarVectorField.prolongTriJet1`, `PlanarVectorField.prolongTriJet2`,
  `triMidEulerLagrange`, `triLagSum`, `triMidEulerLagrange_triLagSum`,
  `triMidEulerLagrange_prolongTriJet1_eq`.

## Formalization notes

None.
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

/-! ### 1. Three-point prolonged generators and middle-slot variational operator -/

private abbrev TriJet9 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev TriJet12 := TriJet9 × ℝ × ℝ × ℝ

namespace PlanarVectorField

/-- First-order prolonged generator action on symmetric three-point 1-jet functions. -/
noncomputable def prolongTriJet1 (X : PlanarVectorField)
    (Λ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  fderiv ℝ Λ q3 (X.xi tp u_p, X.xi t u, X.xi tm um, X.eta tp u_p, X.eta t u, X.eta tm um,
    X.prolong1 tp u_p vp, X.prolong1 t u v, X.prolong1 tm um vm)

/-- Second-order prolonged generator action on three-point second-order expressions. -/
noncomputable def prolongTriJet2 (X : PlanarVectorField)
    (E : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ → ℝ)
    (z : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) : ℝ :=
  let ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am) := z
  fderiv ℝ E z ((X.xi tp u_p, X.xi t u, X.xi tm um, X.eta tp u_p, X.eta t u, X.eta tm um,
    X.prolong1 tp u_p vp, X.prolong1 t u v, X.prolong1 tm um vm),
    X.prolong2 tp u_p vp ap, X.prolong2 t u v a, X.prolong2 tm um vm am)

lemma prolongTriJet1_def (X : PlanarVectorField)
    (Λ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (tp t tm u_p u um vp v vm : ℝ) :
    X.prolongTriJet1 Λ (tp, t, tm, u_p, u, um, vp, v, vm) = fderiv ℝ Λ
      (tp, t, tm, u_p, u, um, vp, v, vm) (X.xi tp u_p, X.xi t u, X.xi tm um, X.eta tp u_p,
        X.eta t u, X.eta tm um, X.prolong1 tp u_p vp, X.prolong1 t u v, X.prolong1 tm um vm) := by
  rfl

lemma prolongTriJet2_def (X : PlanarVectorField)
    (E : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm ap a am : ℝ) :
    X.prolongTriJet2 E ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am) =
      fderiv ℝ E ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am)
        ((X.xi tp u_p, X.xi t u, X.xi tm um, X.eta tp u_p, X.eta t u, X.eta tm um,
          X.prolong1 tp u_p vp, X.prolong1 t u v, X.prolong1 tm um vm),
         X.prolong2 tp u_p vp ap, X.prolong2 t u v a, X.prolong2 tm um vm am) := by
  rfl

end PlanarVectorField

/-- Middle-slot Euler-Lagrange variational operator `(∂_u - D̄ ∂_{u̇}) Λ` on three-point 1-jets. -/
noncomputable def triMidEulerLagrange (Λ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ap a am : ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  deriv (fun s ↦ Λ (tp, t, tm, u_p, s, um, vp, v, vm)) u -
    triTotalDerivBar (fun r ↦ deriv (fun s ↦
      Λ (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, s,
         r.2.2.2.2.2.2.2.2)) r.2.2.2.2.2.2.2.1) q3 ap a am

lemma triMidEulerLagrange_def (Λ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm ap a am : ℝ) :
    triMidEulerLagrange Λ (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      deriv (fun s ↦ Λ (tp, t, tm, u_p, s, um, vp, v, vm)) u -
        triTotalDerivBar (fun r ↦ deriv (fun s ↦
          Λ (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2.1, s,
             r.2.2.2.2.2.2.2.2)) r.2.2.2.2.2.2.2.1)
          (tp, t, tm, u_p, u, um, vp, v, vm) ap a am := by
  rfl

/-- Two-step Lagrangian sum `L + L⁺` lifted to the three-point 1-jet space. -/
def triLagSum (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  L (t, tm, u, um, v, vm) + L (tp, t, u_p, u, vp, v)

@[simp] lemma triLagSum_def (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (tp t tm u_p u um vp v vm : ℝ) :
    triLagSum L (tp, t, tm, u_p, u, um, vp, v, vm) =
      L (t, tm, u, um, v, vm) + L (tp, t, u_p, u, vp, v) := by
  rfl

section PrivateTriHelpers

private abbrev Jet6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private def triS1 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ _
private def triS2 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp triS1
private def triS3 : TriJet9 →L[ℝ] Jet6 := (ContinuousLinearMap.snd ℝ ℝ _).comp triS2
private def triS4 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS3
private def triS5 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS4
private def triS6 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS5
private def triS7 : TriJet9 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS6
private def triC1 : TriJet9 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
private def triC2 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS1
private def triC3 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS2
private def triC4 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS3
private def triC5 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS4
private def triC6 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS5
private def triC7 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS6
private def triC8 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS7
private def triC9 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS7
private def triProjCurr : TriJet9 →L[ℝ] Jet6 :=
  triC2.prod (triC3.prod (triC5.prod (triC6.prod (triC8.prod triC9))))
private def triProjPlus : TriJet9 →L[ℝ] Jet6 :=
  triC1.prod (triC2.prod (triC4.prod (triC5.prod (triC7.prod triC8))))
private def triZ1 : TriJet12 →L[ℝ] TriJet9 := ContinuousLinearMap.fst ℝ TriJet9 (ℝ × ℝ × ℝ)
private def triZ2 : TriJet12 →L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearMap.snd ℝ TriJet9 (ℝ × ℝ × ℝ)
private def triJet2Dir : TriJet12 →L[ℝ] TriJet9 :=
  let z : TriJet12 →L[ℝ] ℝ := 0
  let a1 : TriJet12 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp triZ2
  let a23 : TriJet12 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp triZ2
  z.prod (z.prod (z.prod ((triC7.comp triZ1).prod ((triC8.comp triZ1).prod
    ((triC9.comp triZ1).prod (a1.prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp a23).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp a23))))))))

private lemma hasDerivAt_tri9 {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ℝ → ℝ}
    {d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ s : ℝ} (h₁ : HasDerivAt f₁ d₁ s) (h₂ : HasDerivAt f₂ d₂ s)
    (h₃ : HasDerivAt f₃ d₃ s) (h₄ : HasDerivAt f₄ d₄ s) (h₅ : HasDerivAt f₅ d₅ s)
    (h₆ : HasDerivAt f₆ d₆ s) (h₇ : HasDerivAt f₇ d₇ s) (h₈ : HasDerivAt f₈ d₈ s)
    (h₉ : HasDerivAt f₉ d₉ s) :
    HasDerivAt (fun x ↦ (f₁ x, f₂ x, f₃ x, f₄ x, f₅ x, f₆ x, f₇ x, f₈ x, f₉ x))
      (d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉) s :=
  h₁.prodMk (h₂.prodMk (h₃.prodMk (h₄.prodMk (h₅.prodMk (h₆.prodMk (h₇.prodMk (h₈.prodMk h₉)))))))

private lemma deriv_slice_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E} {q e : E} {s : ℝ} (hF : DifferentiableAt ℝ F q)
    (hγ : HasDerivAt γ e s) (hq : γ s = q) : deriv (fun r ↦ F (γ r)) s = fderiv ℝ F q e :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq s hγ hq.symm).deriv

private noncomputable def triPartialU (Λ : TriJet9 → ℝ) (q3 : TriJet9) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  deriv (fun s ↦ Λ (tp, t, tm, u_p, s, um, vp, v, vm)) u

private noncomputable def triPartialV (Λ : TriJet9 → ℝ) (q3 : TriJet9) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := q3
  deriv (fun s ↦ Λ (tp, t, tm, u_p, u, um, vp, s, vm)) v

private lemma triPartialU_eq_fderiv {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : DifferentiableAt ℝ Λ q3) :
    triPartialU Λ q3 = fderiv ℝ Λ q3 (0, 0, 0, 0, 1, 0, 0, 0, 0) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ y) 0 u := hasDerivAt_const u
  exact deriv_slice_eq_fderiv hΛ (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p) (hasDerivAt_id u)
    (c um) (c vp) (c v) (c vm)) rfl

private lemma triPartialV_eq_fderiv {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : DifferentiableAt ℝ Λ q3) :
    triPartialV Λ q3 = fderiv ℝ Λ q3 (0, 0, 0, 0, 0, 0, 0, 1, 0) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c : ∀ y : ℝ, HasDerivAt (fun _ : ℝ ↦ y) 0 v := hasDerivAt_const v
  exact deriv_slice_eq_fderiv hΛ (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p) (c u) (c um) (c vp)
    (hasDerivAt_id v) (c vm)) rfl

private lemma contDiffAt_triPartialU {n : ℕ} {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : ContDiffAt ℝ (n + 1 : ℕ) Λ q3) : ContDiffAt ℝ n (triPartialU Λ) q3 :=
  (hΛ.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((hΛ.eventually (by simp)).mono fun _ hr ↦
      triPartialU_eq_fderiv (hr.differentiableAt (by norm_cast)))

private lemma contDiffAt_triPartialV {n : ℕ} {Λ : TriJet9 → ℝ} {q3 : TriJet9}
    (hΛ : ContDiffAt ℝ (n + 1 : ℕ) Λ q3) : ContDiffAt ℝ n (triPartialV Λ) q3 :=
  (hΛ.fderiv_right_succ.clm_apply contDiffAt_const).congr_of_eventuallyEq
    ((hΛ.eventually (by simp)).mono fun _ hr ↦
      triPartialV_eq_fderiv (hr.differentiableAt (by norm_cast)))

private lemma triTotalDerivBar_eq_fderiv {G : TriJet9 → ℝ} {q3 : TriJet9} (ap a am : ℝ)
    (hG : DifferentiableAt ℝ G q3) : triTotalDerivBar G q3 ap a am = fderiv ℝ G q3
      (1, 1, 1, q3.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2, ap, a, am) := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have c := fun (x y : ℝ) ↦ hasDerivAt_const x y
  have e1 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (hasDerivAt_id' tp) (c _ _) (c _ _)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e2 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (hasDerivAt_id' t) (c _ _)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e3 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (hasDerivAt_id' tm)
    (c _ _) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e4 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _)
    (hasDerivAt_id' u_p) (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)) rfl
  have e6 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (hasDerivAt_id' um) (c _ _) (c _ _) (c _ _)) rfl
  have e7 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (c _ _) (hasDerivAt_id' vp) (c _ _) (c _ _)) rfl
  have e9 := deriv_slice_eq_fderiv hG (hasDerivAt_tri9 (c _ _) (c _ _) (c _ _) (c _ _) (c _ _)
    (c _ _) (c _ _) (c _ _) (hasDerivAt_id' vm)) rfl
  conv_rhs => rw [show ((1 : ℝ), (1 : ℝ), (1 : ℝ), vp, v, vm, ap, a, am) =
    (1, 0, 0, 0, 0, 0, 0, 0, 0) + (0, 1, 0, 0, 0, 0, 0, 0, 0) + (0, 0, 1, 0, 0, 0, 0, 0, 0) +
    vp • ((0 : ℝ), 0, 0, 1, 0, 0, 0, 0, 0) + v • ((0 : ℝ), 0, 0, 0, 1, 0, 0, 0, 0) +
    vm • ((0 : ℝ), 0, 0, 0, 0, 1, 0, 0, 0) + ap • ((0 : ℝ), 0, 0, 0, 0, 0, 1, 0, 0) +
    a • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 1, 0) + am • ((0 : ℝ), 0, 0, 0, 0, 0, 0, 0, 1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul, triTotalDerivBar_def, triTotalDerivMinus_def,
    triTotalDerivCurr_def, triTotalDerivPlus_def, ← e1, ← e2, ← e3, ← e4,
    ← triPartialU_eq_fderiv hG, ← e6, ← e7, ← triPartialV_eq_fderiv hG, ← e9,
    triPartialU, triPartialV]; ring

private lemma triTotalDerivBar_comp_proj (G : Jet6 → ℝ) (tp t tm u_p u um vp v vm ap a am : ℝ) :
    triTotalDerivBar (fun r ↦ G (triProjCurr r)) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      delayTotalDeriv G (t, tm, u, um, v, vm) a am ∧
    triTotalDerivBar (fun r ↦ G (triProjPlus r)) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      delayTotalDeriv G (tp, t, u_p, u, vp, v) ap a := by
  constructor <;> {
    simp only [triTotalDerivBar_def, triTotalDerivMinus_def, triTotalDerivCurr_def,
      triTotalDerivPlus_def, triProjCurr, triProjPlus, triC1, triC2, triC3, triC4, triC5, triC6,
      triC7, triC8, triC9, triS1, triS2, triS3, triS4, triS5, triS6, triS7,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', deriv_const, delayTotalDeriv_def,
      delayTotalDerivCurr_def, delayTotalDerivMinus_def, lagPartialT_def, lagPartialTm_def,
      lagPartialU_def, lagPartialUm_def, lagPartialV_def, lagPartialVm_def]; ring }

private theorem fderiv_clm_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {V : E → E} {q : E} (hG : ContDiffAt ℝ 2 G q) (hV : DifferentiableAt ℝ V q)
    (w : E) : fderiv ℝ (fun r ↦ fderiv ℝ G r (V r)) q w =
      fderiv ℝ (fun r ↦ fderiv ℝ G r w) q (V q) + fderiv ℝ G q (fderiv ℝ V q w) := by
  have hG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm := second_derivative_symmetric_of_eventually_of_real
    ((hG.eventually (by simp)).mono fun _ hr ↦ (hr.differentiableAt (by norm_num)).hasFDerivAt)
    hG'.hasFDerivAt w (V q)
  have h1 := congrArg (· w) (hG'.hasFDerivAt.clm_apply hV.hasFDerivAt).fderiv
  have h2 := congrArg (· (V q)) (hG'.hasFDerivAt.clm_apply (hasFDerivAt_const w q)).fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at h1 h2
  rw [h1, hsymm, ← h2, add_comm]

private lemma hasFDerivAt_triTotalDerivBar {G : TriJet9 → ℝ} {q3 : TriJet9}
    (hG : ContDiffAt ℝ 2 G q3) (ap a am : ℝ) :
    HasFDerivAt (fun z : TriJet12 ↦ triTotalDerivBar G z.1 z.2.1 z.2.2.1 z.2.2.2)
      ((fderiv ℝ G q3).comp triJet2Dir + ((fderiv ℝ (fderiv ℝ G) q3).comp triZ1).flip
        (1, 1, 1, q3.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.1, q3.2.2.2.2.2.2.2.2, ap, a, am))
      (q3, ap, a, am) := by
  let c0 : TriJet9 := (1, 1, 1, 0, 0, 0, 0, 0, 0)
  have hw : ∀ z : TriJet12, ((1 : ℝ), (1 : ℝ), (1 : ℝ), z.1.2.2.2.2.2.2.1,
      z.1.2.2.2.2.2.2.2.1, z.1.2.2.2.2.2.2.2.2, z.2.1, z.2.2.1, z.2.2.2) =
      c0 + triJet2Dir z := fun z ↦ by
    ext <;> simp [c0, triJet2Dir, triZ1, triZ2, triC7, triC8, triC9, triS1, triS2, triS3,
      triS4, triS5, triS6, triS7]
  have hdir : HasFDerivAt (fun z : TriJet12 ↦ c0 + triJet2Dir z) triJet2Dir (q3, ap, a, am) := by
    have h0 := (hasFDerivAt_const c0 (q3, ap, a, am)).fun_add triJet2Dir.hasFDerivAt
    rw [zero_add] at h0
    exact h0
  have hca := ((((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt).comp (q3, ap, a, am) triZ1.hasFDerivAt).clm_apply hdir
  change HasFDerivAt (fun y ↦ fderiv ℝ G y.1 (c0 + triJet2Dir y))
    ((fderiv ℝ G q3).comp triJet2Dir + ((fderiv ℝ (fderiv ℝ G) q3).comp triZ1).flip
      (c0 + triJet2Dir (q3, ap, a, am))) (q3, ap, a, am) at hca
  rw [← hw (q3, ap, a, am)] at hca
  exact hca.congr_of_eventuallyEq ((triZ1.continuous.continuousAt.eventually
    (hG.eventually (by simp))).mono fun z hz ↦ by
      have hz' : ContDiffAt ℝ 2 G z.1 := hz
      change triTotalDerivBar G z.1 z.2.1 z.2.2.1 z.2.2.2 = fderiv ℝ G z.1 (c0 + triJet2Dir z)
      rw [triTotalDerivBar_eq_fderiv z.2.1 z.2.2.1 z.2.2.2 (hz'.differentiableAt (by norm_num)),
        hw])

private noncomputable def triVec1 (X : PlanarVectorField) (r : TriJet9) : TriJet9 :=
  (X.xi (triC1 r) (triC4 r), X.xi (triC2 r) (triC5 r), X.xi (triC3 r) (triC6 r),
   X.eta (triC1 r) (triC4 r), X.eta (triC2 r) (triC5 r), X.eta (triC3 r) (triC6 r),
   X.prolong1 (triC1 r) (triC4 r) (triC7 r), X.prolong1 (triC2 r) (triC5 r) (triC8 r),
   X.prolong1 (triC3 r) (triC6 r) (triC9 r))

private lemma contDiff_planarTotalDeriv1 {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ planarTotalDeriv1 F q.1 q.2.1 q.2.2) :=
  ((ContDiff.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast hF) (le_refl _)).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply
    (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))

private lemma contDiff_prolong1 {n : ℕ} {X : PlanarVectorField}
    (hxi : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    ContDiff ℝ n (fun q : ℝ × ℝ × ℝ ↦ X.prolong1 q.1 q.2.1 q.2.2) :=
  (contDiff_planarTotalDeriv1 heta).sub
    ((contDiff_snd.comp contDiff_snd).mul (contDiff_planarTotalDeriv1 hxi))

private lemma contDiff_triVec1 {n : ℕ} {X : PlanarVectorField}
    (hxi : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ (n + 1 : ℕ) (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    ContDiff ℝ n (triVec1 X) := by
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast Nat.le_succ n
  have hxi' := hxi.of_le hle; have heta' := heta.of_le hle; have hp := contDiff_prolong1 hxi heta
  exact (hxi'.comp (triC1.contDiff.prodMk triC4.contDiff)).prodMk
    ((hxi'.comp (triC2.contDiff.prodMk triC5.contDiff)).prodMk
    ((hxi'.comp (triC3.contDiff.prodMk triC6.contDiff)).prodMk
    ((heta'.comp (triC1.contDiff.prodMk triC4.contDiff)).prodMk
    ((heta'.comp (triC2.contDiff.prodMk triC5.contDiff)).prodMk
    ((heta'.comp (triC3.contDiff.prodMk triC6.contDiff)).prodMk
    ((hp.comp (triC1.contDiff.prodMk (triC4.contDiff.prodMk triC7.contDiff))).prodMk
    ((hp.comp (triC2.contDiff.prodMk (triC5.contDiff.prodMk triC8.contDiff))).prodMk
    (hp.comp (triC3.contDiff.prodMk (triC6.contDiff.prodMk triC9.contDiff))))))))))

private lemma contDiff_planarPartialU {n : ℕ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ planarPartialU F p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ planarPartialU F p.1 p.2) = fun p ↦ fderiv ℝ F p (0, 1) from
    funext fun p ↦ planarPartialU_eq_fderiv (hF.differentiable (by norm_cast) p)]
  exact (ContDiff.fderiv_right (m := (n : WithTop ℕ∞)) (by exact_mod_cast hF)
    (le_refl _)).clm_apply contDiff_const

private lemma planarPartialU_xi_eq_zero {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (s w : ℝ) :
    planarPartialU (fun p ↦ X.xi p.1 p.2) s w = 0 := by
  rw [planarPartialU_def, show (fun z ↦ X.xi s z) = fun _ ↦ X.xi s 0 from
    funext fun z ↦ hxi_u s z 0, deriv_const]

private lemma planarPartialT_xi_indep {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (s w₁ w₂ : ℝ) :
    planarPartialT (fun p ↦ X.xi p.1 p.2) s w₁ = planarPartialT (fun p ↦ X.xi p.1 p.2) s w₂ := by
  rw [planarPartialT_def, planarPartialT_def,
    show (fun r ↦ X.xi r w₁) = fun r ↦ X.xi r w₂ from funext fun r ↦ hxi_u r w₁ w₂]

private lemma planarTotalDeriv1_xi_eq_partialT {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2)) (s w vel : ℝ) :
    planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) s w vel =
      planarPartialT (fun p ↦ X.xi p.1 p.2) s w := by
  rw [planarTotalDeriv1_eq (hxi.differentiable one_ne_zero (s, w)),
    planarPartialU_xi_eq_zero hxi_u, mul_zero, add_zero]

private lemma fderiv_triVec1_dirBar {X : PlanarVectorField}
    (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (tp t tm u_p u um vp v vm ap a am : ℝ) :
    fderiv ℝ (triVec1 X) (tp, t, tm, u_p, u, um, vp, v, vm) (1, 1, 1, vp, v, vm, ap, a, am) =
      (planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) tp u_p vp,
       planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v,
       planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) tm um vm,
       planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) tp u_p vp,
       planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) t u v,
       planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) tm um vm,
       planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) tp u_p vp ap,
       planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) t u v a,
       planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) tm um vm am) := by
  have hV := (contDiff_triVec1 (n := 1) hxi heta).differentiable one_ne_zero
    (tp, t, tm, u_p, u, um, vp, v, vm)
  have hlin : ∀ x d : ℝ, HasDerivAt (fun s : ℝ ↦ x + s * d) d 0 := fun x d ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
  have h1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ x + s) 1 0 := fun x ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hbase : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ 2 F → ∀ x y z : ℝ,
      HasDerivAt (fun s ↦ F (x + s, y + s * z)) (planarTotalDeriv1 F x y z) 0 := fun F hF x y z ↦ by
    simpa [planarTotalDeriv1_def, Function.comp_def] using
      ((hF.of_le (by norm_num)).differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt_of_eq
        0 ((h1 x).prodMk (hlin y z)) (by simp)
  have hjet : ∀ x y z w : ℝ, HasDerivAt (fun s ↦ X.prolong1 (x + s) (y + s * z) (z + s * w))
      (planarTotalDeriv2 (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2) x y z w) 0 := fun x y z w ↦ by
    simpa [planarTotalDeriv2_def, Function.comp_def] using
      ((contDiff_prolong1 (n := 1) hxi heta).differentiable one_ne_zero
        (x, y, z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((h1 x).prodMk ((hlin y z).prodMk (hlin z w))) (by simp)
  exact (hV.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_tri9 (h1 tp) (h1 t) (h1 tm)
    (hlin u_p vp) (hlin u v) (hlin um vm) (hlin vp ap) (hlin v a) (hlin vm am)) (by simp)).unique
    (hasDerivAt_tri9 (hbase _ hxi tp u_p vp) (hbase _ hxi t u v) (hbase _ hxi tm um vm)
      (hbase _ heta tp u_p vp) (hbase _ heta t u v) (hbase _ heta tm um vm)
      (hjet tp u_p vp ap) (hjet t u v a) (hjet tm um vm am))

private lemma fderiv_triVec1_dirU {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (tp t tm u_p u um vp v vm : ℝ) :
    fderiv ℝ (triVec1 X) (tp, t, tm, u_p, u, um, vp, v, vm) (0, 0, 0, 0, 1, 0, 0, 0, 0) =
      (0, 0, 0, 0, planarPartialU (fun p ↦ X.eta p.1 p.2) t u, 0, 0,
       planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v, 0) := by
  have heta2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) := heta.of_le (by norm_num)
  have hV := (contDiff_triVec1 (n := 1) hxi heta2).differentiable one_ne_zero
    (tp, t, tm, u_p, u, um, vp, v, vm)
  have hxi_s : HasDerivAt (fun s ↦ X.xi t s) 0 u := by
    rw [show (fun s ↦ X.xi t s) = fun _ ↦ X.xi t 0 from funext fun s ↦ hxi_u t s 0]
    exact hasDerivAt_const u _
  have heta_d := (heta2.of_le (by norm_num)).differentiable one_ne_zero (t, u)
  have heta_s := (heta_d.hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u))).congr_deriv
    (planarPartialU_eq_fderiv heta_d).symm
  have hp_eq : ∀ s, X.prolong1 t s v = fderiv ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (t, s) (1, v) -
      v * planarPartialT (fun p ↦ X.xi p.1 p.2) t u := fun s ↦ by
    rw [PlanarVectorField.prolong1_def, planarTotalDeriv1_def,
      planarTotalDeriv1_xi_eq_partialT hxi_u (hxi.of_le (by norm_num)),
      planarPartialT_xi_indep hxi_u t s u]
  have hsch := fderiv_clm_apply_comm (E := ℝ × ℝ) (G := fun p ↦ X.eta p.1 p.2)
    (V := fun _ ↦ (1, v)) (q := (t, u)) heta2.contDiffAt (differentiableAt_const _) (0, 1)
  rw [show (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ X.eta q.1 q.2) p (0, 1)) =
      fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2 from funext fun p ↦
    (planarPartialU_eq_fderiv ((heta2.of_le (by norm_num)).differentiable one_ne_zero p)).symm,
    fderiv_const_apply, zero_apply, map_zero, add_zero] at hsch
  have hfd_d := (((heta2.contDiffAt.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ X.eta q.1 q.2) p (1, v)) (t, u))
  have hp_s : HasDerivAt (fun s ↦ X.prolong1 t s v)
      (planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v) u := by
    rw [funext hp_eq, planarTotalDeriv1_def]
    exact ((hfd_d.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk (hasDerivAt_id' u))).congr_deriv hsch).sub_const _
  have c := fun (y : ℝ) ↦ hasDerivAt_const u y
  exact (hV.hasFDerivAt.comp_hasDerivAt_of_eq u (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p)
    (hasDerivAt_id' u) (c um) (c vp) (c v) (c vm)) rfl).unique
    (hasDerivAt_tri9 (c (X.xi tp u_p)) hxi_s (c (X.xi tm um)) (c (X.eta tp u_p)) heta_s
      (c (X.eta tm um)) (c (X.prolong1 tp u_p vp)) hp_s (c (X.prolong1 tm um vm)))

private lemma fderiv_triVec1_dirV {X : PlanarVectorField}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂) (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (tp t tm u_p u um vp v vm : ℝ) :
    fderiv ℝ (triVec1 X) (tp, t, tm, u_p, u, um, vp, v, vm) (0, 0, 0, 0, 0, 0, 0, 1, 0) =
      (0, 0, 0, 0, 0, 0, 0, planarPartialU (fun p ↦ X.eta p.1 p.2) t u -
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v, 0) := by
  have hV := (contDiff_triVec1 (n := 1) hxi heta).differentiable one_ne_zero
    (tp, t, tm, u_p, u, um, vp, v, vm)
  have hxi1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have hp_eq : ∀ s, X.prolong1 t u s = planarPartialT (fun p ↦ X.eta p.1 p.2) t u +
      s * (planarPartialU (fun p ↦ X.eta p.1 p.2) t u -
        planarPartialT (fun p ↦ X.xi p.1 p.2) t u) := fun s ↦ by
    rw [X.prolong1_eq t u s (hxi1.differentiable one_ne_zero (t, u))
      ((heta.of_le (by norm_num)).differentiable one_ne_zero (t, u)),
      planarPartialU_xi_eq_zero hxi_u]; ring
  have hp_s : HasDerivAt (fun s ↦ X.prolong1 t u s) (planarPartialU (fun p ↦ X.eta p.1 p.2) t u -
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v) v := by
    rw [funext hp_eq, planarTotalDeriv1_xi_eq_partialT hxi_u hxi1]
    simpa using ((hasDerivAt_id' v).mul_const (planarPartialU (fun p ↦ X.eta p.1 p.2) t u -
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u)).const_add
      (planarPartialT (fun p ↦ X.eta p.1 p.2) t u)
  have c := fun (y : ℝ) ↦ hasDerivAt_const v y
  exact (hV.hasFDerivAt.comp_hasDerivAt_of_eq v (hasDerivAt_tri9 (c tp) (c t) (c tm) (c u_p)
    (c u) (c um) (c vp) (hasDerivAt_id' v) (c vm)) rfl).unique
    (hasDerivAt_tri9 (c (X.xi tp u_p)) (c (X.xi t u)) (c (X.xi tm um)) (c (X.eta tp u_p))
      (c (X.eta t u)) (c (X.eta tm um)) (c (X.prolong1 tp u_p vp)) hp_s
      (c (X.prolong1 tm um vm)))

private theorem commutator_triTotalDerivBar_prolong {X : PlanarVectorField} {G : TriJet9 → ℝ}
    {tp t tm u_p u um vp v vm : ℝ} (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂)
    (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hG : ContDiffAt ℝ 2 G (tp, t, tm, u_p, u, um, vp, v, vm))
    (hxi_tp : planarPartialT (fun p ↦ X.xi p.1 p.2) tp u_p =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u)
    (hxi_tm : planarPartialT (fun p ↦ X.xi p.1 p.2) tm um =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u) (ap a am : ℝ) :
    triTotalDerivBar (X.prolongTriJet1 G) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      X.prolongTriJet2 (fun p ↦ triTotalDerivBar G p.1 p.2.1 p.2.2.1 p.2.2.2)
        ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am) +
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v *
        triTotalDerivBar G (tp, t, tm, u_p, u, um, vp, v, vm) ap a am := by
  set q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  set wD : TriJet9 := (1, 1, 1, vp, v, vm, ap, a, am)
  set Z2 : TriJet12 :=
    (triVec1 X q3, X.prolong2 tp u_p vp ap, X.prolong2 t u v a, X.prolong2 tm um vm am)
  have hV := (contDiff_triVec1 (n := 1) hxi heta).differentiable one_ne_zero q3
  have hG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hXG : DifferentiableAt ℝ (X.prolongTriJet1 G) q3 :=
    hG'.hasFDerivAt.clm_apply hV.hasFDerivAt |>.differentiableAt
  have hlhs : triTotalDerivBar (X.prolongTriJet1 G) q3 ap a am =
      fderiv ℝ (fun r ↦ fderiv ℝ G r wD) q3 (triVec1 X q3) +
        fderiv ℝ G q3 (fderiv ℝ (triVec1 X) q3 wD) := by
    rw [triTotalDerivBar_eq_fderiv ap a am hXG]
    exact fderiv_clm_apply_comm hG hV wD
  have hrhs1 : X.prolongTriJet2 (fun p ↦ triTotalDerivBar G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (q3, ap, a, am) =
      fderiv ℝ (fun r ↦ fderiv ℝ G r wD) q3 (triVec1 X q3) + fderiv ℝ G q3 (triJet2Dir Z2) := by
    have hfw : fderiv ℝ (fun r ↦ fderiv ℝ G r wD) q3 (triVec1 X q3) =
        fderiv ℝ (fderiv ℝ G) q3 (triVec1 X q3) wD := by
      simpa using congrArg (· (triVec1 X q3))
        (hG'.hasFDerivAt.clm_apply (hasFDerivAt_const wD q3)).fderiv
    change fderiv ℝ (fun p : TriJet12 ↦ triTotalDerivBar G p.1 p.2.1 p.2.2.1 p.2.2.2)
      (q3, ap, a, am) Z2 = _
    rw [(hasFDerivAt_triTotalDerivBar hG ap a am).fderiv, hfw]
    change fderiv ℝ G q3 (triJet2Dir Z2) + fderiv ℝ (fderiv ℝ G) q3 (triVec1 X q3) wD = _; ring
  have hxi1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have hDxi_tp : planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) tp u_p vp =
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v := by
    rw [planarTotalDeriv1_xi_eq_partialT hxi_u hxi1,
      planarTotalDeriv1_xi_eq_partialT hxi_u hxi1, hxi_tp]
  have hDxi_tm : planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) tm um vm =
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v := by
    rw [planarTotalDeriv1_xi_eq_partialT hxi_u hxi1,
      planarTotalDeriv1_xi_eq_partialT hxi_u hxi1, hxi_tm]
  have hvec_diff : fderiv ℝ (triVec1 X) q3 wD - triJet2Dir Z2 =
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v • wD := by
    rw [fderiv_triVec1_dirBar hxi heta tp t tm u_p u um vp v vm ap a am]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      wD, Z2, triVec1, triJet2Dir, triZ1, triZ2, PlanarVectorField.prolong1_def,
      PlanarVectorField.prolong2_def, triC1, triC2, triC3, triC4, triC5, triC6, triC7, triC8,
      triC9, triS1, triS2, triS3, triS4, triS5, triS6, triS7, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      zero_apply, hDxi_tp, hDxi_tm, q3] <;> ring
  have hsub : fderiv ℝ G q3 (fderiv ℝ (triVec1 X) q3 wD) - fderiv ℝ G q3 (triJet2Dir Z2) =
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v * fderiv ℝ G q3 wD := by
    rw [← map_sub, hvec_diff, map_smul, smul_eq_mul]
  rw [hlhs, hrhs1, triTotalDerivBar_eq_fderiv ap a am (hG.differentiableAt (by norm_num))]
  change _ = _ + planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v * fderiv ℝ G q3 wD; linarith

private lemma triPartial_add_prolong_Dxi {X : PlanarVectorField} {Λ : TriJet9 → ℝ} {r : TriJet9}
    (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hr : ContDiffAt ℝ 3 Λ r)
    (e : TriJet9) (hDe : fderiv ℝ (fun x : TriJet9 ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
      x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.1) r e = 0) :
    fderiv ℝ (fun x ↦ X.prolongTriJet1 Λ x + Λ x * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
      x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.1) r e =
      fderiv ℝ (fun x ↦ fderiv ℝ Λ x e) r (triVec1 X r) +
        fderiv ℝ Λ r (fderiv ℝ (triVec1 X) r e) +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1 *
          fderiv ℝ Λ r e := by
  have hr2 : ContDiffAt ℝ 2 Λ r := hr.of_le (by norm_num)
  have hVr := (contDiff_triVec1 (n := 1) hxi heta).differentiable one_ne_zero r
  have hDxi : DifferentiableAt ℝ (fun x : TriJet9 ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
      x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.1) r :=
    ((contDiff_planarTotalDeriv1 (n := 1) hxi).comp
      (triC2.contDiff.prodMk (triC5.contDiff.prodMk triC8.contDiff))).differentiable one_ne_zero r
  have hXΛ : DifferentiableAt ℝ (X.prolongTriJet1 Λ) r :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply hVr.hasFDerivAt |>.differentiableAt
  have hfd := hXΛ.hasFDerivAt.fun_add ((hr.differentiableAt (by norm_num)).hasFDerivAt.fun_mul
    hDxi.hasFDerivAt)
  rw [hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, hDe, mul_zero, zero_add]
  change fderiv ℝ (fun x ↦ fderiv ℝ Λ x (triVec1 X x)) r e + _ * fderiv ℝ Λ r e = _
  rw [fderiv_clm_apply_comm hr2 hVr e]

end PrivateTriHelpers

/-- Congruence of `triTotalDerivBar` under filter equality at the evaluation point. -/
theorem triTotalDerivBar_congr_of_eventuallyEq
    {G₁ G₂ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (h : G₁ =ᶠ[𝓝 q3] G₂) (ap a am : ℝ) :
    triTotalDerivBar G₁ q3 ap a am = triTotalDerivBar G₂ q3 ap a am := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have dc : ∀ (γ : ℝ → TriJet9) (s : ℝ), γ s = (tp, t, tm, u_p, u, um, vp, v, vm) →
      ContinuousAt γ s → deriv (fun x ↦ G₁ (γ x)) s = deriv (fun x ↦ G₂ (γ x)) s :=
    fun γ s hγ hc ↦ (h.comp_tendsto (hγ ▸ hc)).deriv_eq
  rw [triTotalDerivBar_def, triTotalDerivBar_def, triTotalDerivMinus_def, triTotalDerivMinus_def,
    triTotalDerivCurr_def, triTotalDerivCurr_def, triTotalDerivPlus_def, triTotalDerivPlus_def,
    dc (fun s ↦ (s, t, tm, u_p, u, um, vp, v, vm)) tp rfl (by fun_prop),
    dc (fun s ↦ (tp, s, tm, u_p, u, um, vp, v, vm)) t rfl (by fun_prop),
    dc (fun s ↦ (tp, t, s, u_p, u, um, vp, v, vm)) tm rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, s, u, um, vp, v, vm)) u_p rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, u_p, s, um, vp, v, vm)) u rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, u_p, u, s, vp, v, vm)) um rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, u_p, u, um, s, v, vm)) vp rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, u_p, u, um, vp, s, vm)) v rfl (by fun_prop),
    dc (fun s ↦ (tp, t, tm, u_p, u, um, vp, v, s)) vm rfl (by fun_prop)]

/-- Congruence of `triMidEulerLagrange` under filter equality at the evaluation point. -/
theorem triMidEulerLagrange_congr_of_eventuallyEq
    {Λ₁ Λ₂ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {q3 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}
    (h : Λ₁ =ᶠ[𝓝 q3] Λ₂) (ap a am : ℝ) :
    triMidEulerLagrange Λ₁ q3 ap a am = triMidEulerLagrange Λ₂ q3 ap a am := by
  rcases q3 with ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩
  have cv : triPartialV Λ₁ =ᶠ[𝓝 (tp, t, tm, u_p, u, um, vp, v, vm)] triPartialV Λ₂ :=
    h.eventually_nhds.mono fun r hr ↦ by
      rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
      have hr' : Λ₁ =ᶠ[𝓝 (rp, rt, rtm, rup, ru, rum, rvp, rv, rvm)] Λ₂ := hr
      have hc : ContinuousAt (fun s : ℝ ↦ (rp, rt, rtm, rup, ru, rum, rvp, s, rvm)) rv := by
        fun_prop
      exact (hr'.comp_tendsto hc).deriv_eq
  rw [triMidEulerLagrange_def, triMidEulerLagrange_def]
  have hcu : ContinuousAt (fun s : ℝ ↦ (tp, t, tm, u_p, s, um, vp, v, vm)) u := by fun_prop
  have hd : deriv (fun s ↦ Λ₁ (tp, t, tm, u_p, s, um, vp, v, vm)) u =
      deriv (fun s ↦ Λ₂ (tp, t, tm, u_p, s, um, vp, v, vm)) u :=
    (h.comp_tendsto hcu).deriv_eq
  rw [hd]
  exact congrArg (_ - ·) (triTotalDerivBar_congr_of_eventuallyEq cv ap a am)

/-- Equivalence between the middle-slot variational operator on `triLagSum L` and `elsgoltsJet L`.
-/
theorem triMidEulerLagrange_triLagSum {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {tp t tm u_p u um vp v vm : ℝ} (hL : ContDiffAt ℝ 2 L (t, tm, u, um, v, vm))
    (hLp : ContDiffAt ℝ 2 L (tp, t, u_p, u, vp, v)) (ap a am : ℝ) :
    triMidEulerLagrange (triLagSum L) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      elsgoltsJet L (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am := by
  set q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  have h1d : HasFDerivAt (fun r ↦ L (triProjCurr r))
      ((fderiv ℝ L (t, tm, u, um, v, vm)).comp triProjCurr) q3 :=
    (hL.differentiableAt (by norm_num)).hasFDerivAt.comp q3 triProjCurr.hasFDerivAt
  have h2d : HasFDerivAt (fun r ↦ L (triProjPlus r))
      ((fderiv ℝ L (tp, t, u_p, u, vp, v)).comp triProjPlus) q3 :=
    (hLp.differentiableAt (by norm_num)).hasFDerivAt.comp q3 triProjPlus.hasFDerivAt
  have hu : triPartialU (triLagSum L) q3 =
      lagPartialU L (t, tm, u, um, v, vm) + lagPartialUm L (tp, t, u_p, u, vp, v) := by
    change triPartialU (fun r ↦ L (triProjCurr r) + L (triProjPlus r)) q3 = _
    rw [triPartialU_eq_fderiv (h1d.fun_add h2d).differentiableAt, (h1d.fun_add h2d).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    change fderiv ℝ L (t, tm, u, um, v, vm) (0, 0, 1, 0, 0, 0) +
      fderiv ℝ L (tp, t, u_p, u, vp, v) (0, 0, 0, 1, 0, 0) = _
    rw [fderiv_delayLag_eq (hL.differentiableAt (by norm_num)),
      fderiv_delayLag_eq (hLp.differentiableAt (by norm_num))]; ring
  have hv_ev : triPartialV (triLagSum L) =ᶠ[𝓝 q3]
      fun r ↦ lagPartialV L (triProjCurr r) + lagPartialVm L (triProjPlus r) :=
    ((triProjCurr.continuous.continuousAt.eventually (hL.eventually (by simp))).and
      (triProjPlus.continuous.continuousAt.eventually (hLp.eventually (by simp)))).mono
      fun r ⟨hr1, hr2⟩ ↦ by
        have hd1 : HasFDerivAt (fun x ↦ L (triProjCurr x))
            ((fderiv ℝ L (triProjCurr r)).comp triProjCurr) r :=
          (hr1.differentiableAt (by norm_num)).hasFDerivAt.comp r triProjCurr.hasFDerivAt
        have hd2 : HasFDerivAt (fun x ↦ L (triProjPlus x))
            ((fderiv ℝ L (triProjPlus r)).comp triProjPlus) r :=
          (hr2.differentiableAt (by norm_num)).hasFDerivAt.comp r triProjPlus.hasFDerivAt
        change triPartialV (fun x ↦ L (triProjCurr x) + L (triProjPlus x)) r = _
        rw [triPartialV_eq_fderiv (hd1.fun_add hd2).differentiableAt, (hd1.fun_add hd2).fderiv]
        simp only [add_apply, ContinuousLinearMap.comp_apply]
        change fderiv ℝ L (triProjCurr r) (0, 0, 0, 0, 1, 0) +
          fderiv ℝ L (triProjPlus r) (0, 0, 0, 0, 0, 1) = _
        rw [fderiv_delayLag_eq (hr1.differentiableAt (by norm_num)),
          fderiv_delayLag_eq (hr2.differentiableAt (by norm_num))]; ring
  have hc1 : DifferentiableAt ℝ (fun r ↦ lagPartialV L (triProjCurr r)) q3 := by
    simpa [Function.comp_def] using (((contDiffAt_lagPartialV (n := 1) hL).differentiableAt
      (by norm_num)).hasFDerivAt.comp q3 triProjCurr.hasFDerivAt).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun r ↦ lagPartialVm L (triProjPlus r)) q3 := by
    simpa [Function.comp_def] using (((contDiffAt_lagPartialVm (n := 1) hLp).differentiableAt
      (by norm_num)).hasFDerivAt.comp q3 triProjPlus.hasFDerivAt).differentiableAt
  change triPartialU (triLagSum L) q3 - triTotalDerivBar (triPartialV (triLagSum L)) q3 ap a am = _
  rw [hu, triTotalDerivBar_congr_of_eventuallyEq hv_ev ap a am,
    triTotalDerivBar_eq_fderiv ap a am (hc1.fun_add hc2), fderiv_fun_add hc1 hc2, add_apply,
    ← triTotalDerivBar_eq_fderiv ap a am hc1, ← triTotalDerivBar_eq_fderiv ap a am hc2,
    (triTotalDerivBar_comp_proj _ _ _ _ _ _ _ _ _ _ _ _ _).1,
    (triTotalDerivBar_comp_proj _ _ _ _ _ _ _ _ _ _ _ _ _).2, elsgoltsJet_def]; ring

/-- General three-point variational commutator identity for state-independent time-component
generators with equal time-scaling rates at `(tp, t, tm)`. -/
theorem triMidEulerLagrange_prolongTriJet1_eq {X : PlanarVectorField}
    {Λ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {tp t tm u_p u um vp v vm : ℝ}
    (hxi_u : ∀ s u₁ u₂, X.xi s u₁ = X.xi s u₂)
    (hxi : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hΛ : ContDiffAt ℝ 3 Λ (tp, t, tm, u_p, u, um, vp, v, vm))
    (hxi_tp : planarPartialT (fun p ↦ X.xi p.1 p.2) tp u_p =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u)
    (hxi_tm : planarPartialT (fun p ↦ X.xi p.1 p.2) tm um =
      planarPartialT (fun p ↦ X.xi p.1 p.2) t u) (ap a am : ℝ) :
    triMidEulerLagrange (fun r ↦ X.prolongTriJet1 Λ r +
        Λ r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1)
      (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      X.prolongTriJet2 (fun p ↦ triMidEulerLagrange Λ p.1 p.2.1 p.2.2.1 p.2.2.2)
        ((tp, t, tm, u_p, u, um, vp, v, vm), ap, a, am) +
      (planarPartialU (fun p ↦ X.eta p.1 p.2) t u +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v -
        v * planarPartialU (fun p ↦ X.xi p.1 p.2) t u) *
        triMidEulerLagrange Λ (tp, t, tm, u_p, u, um, vp, v, vm) ap a am := by
  set q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  have heta2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) := heta.of_le (by norm_num)
  have hxi1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := hxi.of_le (by norm_num)
  have hV := (contDiff_triVec1 (n := 1) hxi heta2).differentiable one_ne_zero q3
  let eu : TriJet9 := (0, 0, 0, 0, 1, 0, 0, 0, 0)
  let ev : TriJet9 := (0, 0, 0, 0, 0, 0, 0, 1, 0)
  have hevΛ3 : ∀ᶠ r in 𝓝 q3, ContDiffAt ℝ 3 Λ r := hΛ.eventually (by simp)
  have hpu_ev : triPartialU Λ =ᶠ[𝓝 q3] fun r ↦ fderiv ℝ Λ r eu :=
    hevΛ3.mono fun _ hr ↦ triPartialU_eq_fderiv (hr.differentiableAt (by norm_num))
  have hpv_ev : triPartialV Λ =ᶠ[𝓝 q3] fun r ↦ fderiv ℝ Λ r ev :=
    hevΛ3.mono fun _ hr ↦ triPartialV_eq_fderiv (hr.differentiableAt (by norm_num))
  have hpu_cd2 := contDiffAt_triPartialU (n := 2) hΛ
  have hpv_cd2 := contDiffAt_triPartialV (n := 2) hΛ
  have hDxi_cd : ContDiff ℝ 1 (fun r : TriJet9 ↦
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) :=
    (contDiff_planarTotalDeriv1 (n := 1) hxi).comp
      (triC2.contDiff.prodMk (triC5.contDiff.prodMk triC8.contDiff))
  have hDxi_eu : fderiv ℝ (fun r : TriJet9 ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
      r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) q3 eu = 0 := by
    rw [← triPartialU_eq_fderiv (hDxi_cd.differentiable one_ne_zero q3)]
    change deriv (fun s ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t s v) u = 0
    simp [show ∀ s, planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t s v =
      planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v from fun s ↦ by
        rw [planarTotalDeriv1_xi_eq_partialT hxi_u hxi1,
          planarTotalDeriv1_xi_eq_partialT hxi_u hxi1, planarPartialT_xi_indep hxi_u t s u]]
  have hLHS_diff : ∀ {r : TriJet9}, ContDiffAt ℝ 3 Λ r → DifferentiableAt ℝ (fun x ↦
      X.prolongTriJet1 Λ x + Λ x * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
        x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.1) r := fun {r} hr ↦
    ((((hr.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      ((contDiff_triVec1 (n := 1) hxi heta2).differentiable one_ne_zero
        r).hasFDerivAt).differentiableAt.fun_add
      ((hr.differentiableAt (by norm_num)).fun_mul (hDxi_cd.differentiable one_ne_zero r))
  have hu_lhs : triPartialU (fun r ↦ X.prolongTriJet1 Λ r +
      Λ r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) q3 =
      X.prolongTriJet1 (triPartialU Λ) q3 + (planarPartialU (fun p ↦ X.eta p.1 p.2) t u +
        planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v) * triPartialU Λ q3 +
      planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v *
        triPartialV Λ q3 := by
    rw [triPartialU_eq_fderiv (hLHS_diff hΛ),
      triPartial_add_prolong_Dxi hxi heta2 hΛ eu hDxi_eu,
      fderiv_triVec1_dirU hxi_u hxi heta, ← Filter.EventuallyEq.fderiv_eq hpu_ev,
      show ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), planarPartialU (fun p ↦ X.eta p.1 p.2) t u,
        (0 : ℝ), (0 : ℝ),
        planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v,
        (0 : ℝ)) = planarPartialU (fun p ↦ X.eta p.1 p.2) t u • eu +
          planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v • ev
        by ext <;> simp [eu, ev],
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← triPartialU_eq_fderiv (hΛ.differentiableAt (by norm_num)),
      ← triPartialV_eq_fderiv (hΛ.differentiableAt (by norm_num))]
    change X.prolongTriJet1 (triPartialU Λ) q3 + _ + _ = _; ring
  have hv_lhs_ev : triPartialV (fun r ↦ X.prolongTriJet1 Λ r +
      Λ r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) =ᶠ[𝓝 q3]
      fun r ↦ X.prolongTriJet1 (triPartialV Λ) r +
        planarPartialU (fun p ↦ X.eta p.1 p.2) r.2.1 r.2.2.2.2.1 * triPartialV Λ r :=
    (hevΛ3.and hpv_ev.eventually_nhds).mono fun r ⟨hr3, hr_pv⟩ ↦ by
      rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
      set rr : TriJet9 := (rp, rt, rtm, rup, ru, rum, rvp, rv, rvm)
      have hDxi_ev : fderiv ℝ (fun x : TriJet9 ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2)
          x.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.1) rr ev = 0 := by
        rw [← triPartialV_eq_fderiv (hDxi_cd.differentiable one_ne_zero rr)]
        change deriv (fun s ↦ planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) rt ru s) rv = 0
        simp [show ∀ s, planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) rt ru s =
          planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) rt ru rv from fun s ↦ by
            rw [planarTotalDeriv1_xi_eq_partialT hxi_u hxi1,
              planarTotalDeriv1_xi_eq_partialT hxi_u hxi1]]
      rw [triPartialV_eq_fderiv (hLHS_diff hr3),
        triPartial_add_prolong_Dxi hxi heta2 hr3 ev hDxi_ev,
        fderiv_triVec1_dirV hxi_u hxi heta2, ← Filter.EventuallyEq.fderiv_eq hr_pv,
        show ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ),
          planarPartialU (fun p ↦ X.eta p.1 p.2) rt ru -
            planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) rt ru rv, (0 : ℝ)) =
          (planarPartialU (fun p ↦ X.eta p.1 p.2) rt ru -
            planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) rt ru rv) • ev by ext <;> simp [ev],
        map_smul, smul_eq_mul, ← triPartialV_eq_fderiv (hr3.differentiableAt (by norm_num))]
      change X.prolongTriJet1 (triPartialV Λ) rr + _ + _ = _; ring
  have hXpv_d : DifferentiableAt ℝ (X.prolongTriJet1 (triPartialV Λ)) q3 :=
    (((hpv_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply hV.hasFDerivAt).differentiableAt
  have hetaU_tri : HasFDerivAt (fun r : TriJet9 ↦ planarPartialU (fun p ↦ X.eta p.1 p.2)
      r.2.1 r.2.2.2.2.1) ((fderiv ℝ (fun p : ℝ × ℝ ↦
      planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) (t, u)).comp (triC2.prod triC5)) q3 := by
    simpa [Function.comp_def, triC2, triC5, triS1, triS2, triS3, triS4] using
      (((contDiff_planarPartialU (n := 2) heta).of_le (by norm_num)).differentiable
        one_ne_zero (t, u)).hasFDerivAt.comp q3 (triC2.prod triC5).hasFDerivAt
  have hpv_d := hpv_cd2.differentiableAt (by norm_num)
  have hmul_fd := hetaU_tri.fun_mul hpv_d.hasFDerivAt
  have hbar_prod : triTotalDerivBar (fun r ↦ planarPartialU (fun p ↦ X.eta p.1 p.2)
      r.2.1 r.2.2.2.2.1 * triPartialV Λ r) q3 ap a am =
      planarTotalDeriv1 (fun p ↦ planarPartialU (fun q ↦ X.eta q.1 q.2) p.1 p.2) t u v *
        triPartialV Λ q3 +
      planarPartialU (fun p ↦ X.eta p.1 p.2) t u * triTotalDerivBar (triPartialV Λ) q3 ap a am := by
    rw [triTotalDerivBar_eq_fderiv ap a am hmul_fd.differentiableAt, hmul_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, smul_eq_mul, ← triTotalDerivBar_eq_fderiv ap a am hpv_d]
    change planarPartialU (fun p ↦ X.eta p.1 p.2) t u * _ +
      triPartialV Λ q3 * fderiv ℝ _ (t, u) (1, v) = _
    rw [← planarTotalDeriv1_def]; ring
  have hprolong2_sub : X.prolongTriJet2
      (fun p ↦ triMidEulerLagrange Λ p.1 p.2.1 p.2.2.1 p.2.2.2) (q3, ap, a, am) =
      X.prolongTriJet1 (triPartialU Λ) q3 -
        X.prolongTriJet2 (fun p ↦ triTotalDerivBar (triPartialV Λ) p.1 p.2.1 p.2.2.1 p.2.2.2)
          (q3, ap, a, am) := by
    have hpu_z : HasFDerivAt (fun z : TriJet12 ↦ triPartialU Λ z.1)
        ((fderiv ℝ (triPartialU Λ) q3).comp triZ1) (q3, ap, a, am) := by
      simpa [Function.comp_def, triZ1] using
        (hpu_cd2.differentiableAt (by norm_num)).hasFDerivAt.comp (q3, ap, a, am) triZ1.hasFDerivAt
    change fderiv ℝ (fun p : TriJet12 ↦ triPartialU Λ p.1 -
      triTotalDerivBar (triPartialV Λ) p.1 p.2.1 p.2.2.1 p.2.2.2) (q3, ap, a, am) _ = _
    rw [fderiv_fun_sub hpu_z.differentiableAt
      (hasFDerivAt_triTotalDerivBar hpv_cd2 ap a am).differentiableAt, sub_apply, hpu_z.fderiv]
    rfl
  rw [triMidEulerLagrange_def]
  change triPartialU (fun r ↦ X.prolongTriJet1 Λ r +
    Λ r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1) q3 -
    triTotalDerivBar (triPartialV (fun r ↦ X.prolongTriJet1 Λ r +
      Λ r * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) r.2.1 r.2.2.2.2.1 r.2.2.2.2.2.2.2.1))
      q3 ap a am = _
  rw [hu_lhs, triTotalDerivBar_congr_of_eventuallyEq hv_lhs_ev ap a am,
    triTotalDerivBar_eq_fderiv ap a am (hXpv_d.fun_add hmul_fd.differentiableAt),
    fderiv_fun_add hXpv_d hmul_fd.differentiableAt, add_apply,
    ← triTotalDerivBar_eq_fderiv ap a am hXpv_d,
    ← triTotalDerivBar_eq_fderiv ap a am hmul_fd.differentiableAt,
    commutator_triTotalDerivBar_prolong hxi_u hxi heta2 hpv_cd2 hxi_tp hxi_tm ap a am,
    hbar_prod, hprolong2_sub, planarPartialU_xi_eq_zero hxi_u, triMidEulerLagrange_def]
  change _ = _ + _ * (triPartialU Λ q3 - triTotalDerivBar (triPartialV Λ) q3 ap a am); ring

end Papers.arxiv_2302_05589
