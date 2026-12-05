module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import PaperLib.Analysis.Complex.GraphBoundaryUniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem 2 Core: PDE Predicates, `(N)`/`(D)` Updates, and Appendix B (`arXiv:2309.13617v1`)

Defines the classical forward, linearised, Newton-step, and hold-all Cauchy PDE predicates for
Section 2 of Kaltenbacher and Rundell (`arXiv:2309.13617v1`), together with subgraph Cauchy
uniqueness (`z = zbar` on `D(ℓ)`), the `(N)` integration update formula and Rolle zero theorem,
the `(D)` Newton update formula, and the exact Appendix B impedance `(I)` shape-derivative
identities and integrating-factor solution (`fracCauchy.tex:467–706`, `appendixCauchy2.tex:1–75`).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff Real Topology

/-! ### 1. Classical PDE Predicates and Subgraph Cauchy Uniqueness -/

/-- Lateral boundary condition `B u = 0` on `Γ_2(ℓ)` (`fracCauchy.tex`, lines 473, 493, 511):
homogeneous Dirichlet (`u = 0`), homogeneous Neumann (`∂_x u = 0`), or homogeneous impedance /
Robin (`∂_x u - γ_0 u = 0` at `x = 0`, `∂_x u + γ_L u = 0` at `x = L`). -/
inductive LateralBC
  | dirichlet
  | neumann
  | impedance (γ₀ γ_L : ℝ → ℝ)

/-- Evaluation of the lateral boundary condition `B u = 0` on `Γ_2(ℓ)`. -/
def lateralBCZero (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ) : Prop :=
  match B with
  | .dirichlet =>
      (∀ y ∈ Ioo 0 (ℓ 0), u (0, y) = 0) ∧ (∀ y ∈ Ioo 0 (ℓ L), u (L, y) = 0)
  | .neumann =>
      (∀ y ∈ Ioo 0 (ℓ 0), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Ici 0) 0) ∧
      (∀ y ∈ Ioo 0 (ℓ L), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Iic L) L)
  | .impedance γ₀ γ_L =>
      (∀ y ∈ Ioo 0 (ℓ 0), HasDerivWithinAt (fun x ↦ u (x, y)) (γ₀ y * u (0, y)) (Ici 0) 0) ∧
      (∀ y ∈ Ioo 0 (ℓ L), HasDerivWithinAt (fun x ↦ u (x, y)) (-γ_L y * u (L, y)) (Iic L) L)

theorem lateralBCZero_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ) :
    lateralBCZero L ℓ B u = match B with
      | .dirichlet =>
          (∀ y ∈ Ioo 0 (ℓ 0), u (0, y) = 0) ∧ (∀ y ∈ Ioo 0 (ℓ L), u (L, y) = 0)
      | .neumann =>
          (∀ y ∈ Ioo 0 (ℓ 0), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Ici 0) 0) ∧
          (∀ y ∈ Ioo 0 (ℓ L), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Iic L) L)
      | .impedance γ₀ γ_L =>
          (∀ y ∈ Ioo 0 (ℓ 0),
            HasDerivWithinAt (fun x ↦ u (x, y)) (γ₀ y * u (0, y)) (Ici 0) 0) ∧
          (∀ y ∈ Ioo 0 (ℓ L),
            HasDerivWithinAt (fun x ↦ u (x, y)) (-γ_L y * u (L, y)) (Iic L) L) := by rfl

@[simp]
theorem lateralBCZero_dirichlet (L : ℝ) (ℓ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    lateralBCZero L ℓ .dirichlet u ↔
      (∀ y ∈ Ioo 0 (ℓ 0), u (0, y) = 0) ∧ (∀ y ∈ Ioo 0 (ℓ L), u (L, y) = 0) := by rfl

@[simp]
theorem lateralBCZero_neumann (L : ℝ) (ℓ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    lateralBCZero L ℓ .neumann u ↔
      (∀ y ∈ Ioo 0 (ℓ 0), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Ici 0) 0) ∧
      (∀ y ∈ Ioo 0 (ℓ L), HasDerivWithinAt (fun x ↦ u (x, y)) 0 (Iic L) L) := by rfl

@[simp]
theorem lateralBCZero_impedance (L : ℝ) (ℓ γ₀ γ_L : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    lateralBCZero L ℓ (.impedance γ₀ γ_L) u ↔
      (∀ y ∈ Ioo 0 (ℓ 0), HasDerivWithinAt (fun x ↦ u (x, y)) (γ₀ y * u (0, y)) (Ici 0) 0) ∧
      (∀ y ∈ Ioo 0 (ℓ L),
        HasDerivWithinAt (fun x ↦ u (x, y)) (-γ_L y * u (L, y)) (Iic L) L) := by rfl

private theorem lateralBCZero_sub {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC} {u v : ℝ × ℝ → ℝ}
    (hu : lateralBCZero L ℓ B u) (hv : lateralBCZero L ℓ B v) :
    lateralBCZero L ℓ B (u - v) := by
  cases B with
  | dirichlet =>
      exact ⟨fun y hy ↦ by simp [hu.1 y hy, hv.1 y hy],
        fun y hy ↦ by simp [hu.2 y hy, hv.2 y hy]⟩
  | neumann =>
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · simpa [sub_zero] using (hu.1 y hy).fun_sub (hv.1 y hy)
      · simpa [sub_zero] using (hu.2 y hy).fun_sub (hv.2 y hy)
  | impedance γ₀ γ_L =>
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · exact ((hu.1 y hy).fun_sub (hv.1 y hy)).congr_deriv
          (by change _ = γ₀ y * (u (0, y) - v (0, y)); ring)
      · exact ((hu.2 y hy).fun_sub (hv.2 y hy)).congr_deriv
          (by change _ = -γ_L y * (u (L, y) - v (L, y)); ring)

private theorem lateralBCZero_iff_sub {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC} {u z : ℝ × ℝ → ℝ}
    (hu : lateralBCZero L ℓ B u) :
    lateralBCZero L ℓ B z ↔ lateralBCZero L ℓ B (z - u) := by
  refine ⟨fun hz ↦ lateralBCZero_sub hz hu, fun hzu ↦ ?_⟩
  have hsum : z = (z - u) + u := by ext p; simp
  rw [hsum]
  cases B with
  | dirichlet =>
      exact ⟨fun y hy ↦ by simp [hzu.1 y hy, hu.1 y hy],
        fun y hy ↦ by simp [hzu.2 y hy, hu.2 y hy]⟩
  | neumann =>
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · simpa [add_zero] using (hzu.1 y hy).fun_add (hu.1 y hy)
      · simpa [add_zero] using (hzu.2 y hy).fun_add (hu.2 y hy)
  | impedance γ₀ γ_L =>
      refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
      · have hpt : (z - u) (0, y) + u (0, y) = z (0, y) := sub_add_cancel _ _
        exact ((hzu.1 y hy).fun_add (hu.1 y hy)).congr_deriv
          (by change γ₀ y * (z - u) (0, y) + γ₀ y * u (0, y) =
            γ₀ y * ((z - u) (0, y) + u (0, y)); ring)
      · exact ((hzu.2 y hy).fun_add (hu.2 y hy)).congr_deriv
          (by change -γ_L y * (z - u) (L, y) + -γ_L y * u (L, y) =
            -γ_L y * ((z - u) (L, y) + u (L, y)); ring)

/-- Classical `C²` planar harmonicity on a domain `D ⊆ ℝ × ℝ`. -/
def IsPlanarHarmonicOn (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 u D ∧ ∀ p ∈ D, planarLaplacian u p = 0

theorem isPlanarHarmonicOn_def (u : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsPlanarHarmonicOn u D = (ContDiffOn ℝ 2 u D ∧ ∀ p ∈ D, planarLaplacian u p = 0) := by rfl

/-- Representation of `partialX u p` via the Fréchet derivative `fderiv ℝ u p (1, 0)`. -/
theorem partialX_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    partialX u p = fderiv ℝ u p (1, 0) := by
  rw [partialX_def]
  exact (hu.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

/-- Representation of `partialY u p` via the Fréchet derivative `fderiv ℝ u p (0, 1)`. -/
theorem partialY_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u p) :
    partialY u p = fderiv ℝ u p (0, 1) := by
  rw [partialY_def]
  exact (hu.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private theorem hasFDerivAt_partialX {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    HasFDerivAt (partialX u)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hev : (fun q ↦ fderiv ℝ u q (1, 0)) =ᶠ[𝓝 p] partialX u := by
    filter_upwards [(hu.of_le one_le_two).eventually (by simp)] with q huq
    exact (partialX_eq_fderiv (huq.differentiableAt one_ne_zero)).symm
  have hf : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ fderiv ℝ u q (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p hf
  exact hcomp.congr_of_eventuallyEq hev.symm

private theorem hasFDerivAt_partialY {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    HasFDerivAt (partialY u)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) p)) p := by
  have hev : (fun q ↦ fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p] partialY u := by
    filter_upwards [(hu.of_le one_le_two).eventually (by simp)] with q huq
    exact (partialY_eq_fderiv (huq.differentiableAt one_ne_zero)).symm
  have hf : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) p) p :=
    ((hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ fderiv ℝ u q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p hf
  exact hcomp.congr_of_eventuallyEq hev.symm

private theorem partialXX_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    partialXX u p = fderiv ℝ (fderiv ℝ u) p (1, 0) (1, 0) := by
  rw [partialXX_def]
  have hd := (hasFDerivAt_partialX hu).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hd.deriv

private theorem partialXY_eq_fderiv {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    partialXY u p = fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) := by
  rw [partialXY_def]
  have hd := (hasFDerivAt_partialY hu).comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  exact hd.deriv

private theorem partialYX_eq_partialXY {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    fderiv ℝ (fderiv ℝ u) p (0, 1) (1, 0) = partialXY u p := by
  rw [partialXY_eq_fderiv hu]
  exact (hu.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq (0, 1) (1, 0)

/-- Second derivative `HasDerivAt (deriv ℓ) (deriv (deriv ℓ) x) x` from `ContDiffAt ℝ 2 ℓ x`. -/
theorem hasDerivAt_deriv_of_contDiffAt {ℓ : ℝ → ℝ} {x : ℝ} (hℓ : ContDiffAt ℝ 2 ℓ x) :
    HasDerivAt (deriv ℓ) (deriv (deriv ℓ) x) x := by
  have hev : (fun s ↦ fderiv ℝ ℓ s 1) =ᶠ[𝓝 x] deriv ℓ := by
    filter_upwards [(hℓ.of_le one_le_two).eventually (by simp)] with s hs
    exact (hs.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
  have hfd : DifferentiableAt ℝ (fun s ↦ fderiv ℝ ℓ s 1) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp x
      ((hℓ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).differentiableAt
  exact (hfd.congr_of_eventuallyEq hev).hasDerivAt

/-- Chain rule for `x ↦ u (x, ℓ x)` along the graph `Γ_0(ℓ)`. -/
theorem hasDerivAt_u_comp_graph {u : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x ℓ' : ℝ}
    (hu : DifferentiableAt ℝ u (x, ℓ x)) (hℓ : HasDerivAt ℓ ℓ' x) :
    HasDerivAt (fun s ↦ u (s, ℓ s)) (partialX u (x, ℓ x) + ℓ' * partialY u (x, ℓ x)) x := by
  have h1 : HasDerivAt (fun s ↦ u (s, ℓ s)) (fderiv ℝ u (x, ℓ x) (1, ℓ')) x :=
    hu.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk hℓ)
  have hlin : fderiv ℝ u (x, ℓ x) (1, ℓ') =
      partialX u (x, ℓ x) + ℓ' * partialY u (x, ℓ x) := by
    rw [show ((1 : ℝ), ℓ') = (1, 0) + ℓ' • (0, 1) by ext <;> simp, map_add, map_smul,
      smul_eq_mul, partialX_eq_fderiv hu, partialY_eq_fderiv hu]
  exact hlin ▸ h1

/-- Chain rule for `x ↦ partialX u (x, ℓ x)` along the graph `Γ_0(ℓ)`. -/
theorem hasDerivAt_partialX_comp_graph {u : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x ℓ' : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, ℓ x)) (hℓ : HasDerivAt ℓ ℓ' x) :
    HasDerivAt (fun s ↦ partialX u (s, ℓ s))
      (partialXX u (x, ℓ x) + ℓ' * partialXY u (x, ℓ x)) x := by
  have h1 := (hasFDerivAt_partialX hu).comp_hasDerivAt x ((hasDerivAt_id x).prodMk hℓ)
  have hlin : ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
      (fderiv ℝ (fderiv ℝ u) (x, ℓ x))) (1, ℓ') =
      partialXX u (x, ℓ x) + ℓ' * partialXY u (x, ℓ x) := by
    change fderiv ℝ (fderiv ℝ u) (x, ℓ x) (1, ℓ') (1, 0) = _
    rw [show ((1 : ℝ), ℓ') = (1, 0) + ℓ' • (0, 1) by ext <;> simp, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, partialXX_eq_fderiv hu, partialYX_eq_partialXY hu]
  exact hlin ▸ h1

/-- Continuity of `partialX u` at a `C¹` point `p`. -/
theorem partialX_continuousAt {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u p) :
    ContinuousAt (partialX u) p := by
  have hev : (fun q ↦ fderiv ℝ u q (1, 0)) =ᶠ[𝓝 p] partialX u := by
    filter_upwards [hu.eventually (by simp)] with q hq
    exact (partialX_eq_fderiv (hq.differentiableAt one_ne_zero)).symm
  exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.continuousAt).comp
    (hu.fderiv_right (m := 0) le_rfl).continuousAt).congr hev

/-- Continuity of `partialY u` at a `C¹` point `p`. -/
theorem partialY_continuousAt {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 1 u p) :
    ContinuousAt (partialY u) p := by
  have hev : (fun q ↦ fderiv ℝ u q (0, 1)) =ᶠ[𝓝 p] partialY u := by
    filter_upwards [hu.eventually (by simp)] with q hq
    exact (partialY_eq_fderiv (hq.differentiableAt one_ne_zero)).symm
  exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.continuousAt).comp
    (hu.fderiv_right (m := 0) le_rfl).continuousAt).congr hev

private theorem planarLaplacian_sub_at {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    planarLaplacian (u - v) p = planarLaplacian u p - planarLaplacian v p := by
  have hpx : (fun t ↦ partialX (u - v) (t, p.2)) =ᶠ[𝓝 p.1]
      fun t ↦ partialX u (t, p.2) - partialX v (t, p.2) := by
    have hev : ∀ᶠ q in 𝓝 p, partialX (u - v) q = partialX u q - partialX v q := by
      filter_upwards [(hu.of_le one_le_two).eventually (by simp) |>.and
        ((hv.of_le one_le_two).eventually (by simp))] with q ⟨huq, hvq⟩
      have hdu := huq.differentiableAt one_ne_zero
      have hdv := hvq.differentiableAt one_ne_zero
      rw [partialX_eq_fderiv (hdu.sub hdv), partialX_eq_fderiv hdu, partialX_eq_fderiv hdv,
        fderiv_sub hdu hdv, sub_apply]
    exact (continuous_id.prodMk continuous_const).continuousAt.eventually hev
  have hpy : (fun t ↦ partialY (u - v) (p.1, t)) =ᶠ[𝓝 p.2]
      fun t ↦ partialY u (p.1, t) - partialY v (p.1, t) := by
    have hev : ∀ᶠ q in 𝓝 p, partialY (u - v) q = partialY u q - partialY v q := by
      filter_upwards [(hu.of_le one_le_two).eventually (by simp) |>.and
        ((hv.of_le one_le_two).eventually (by simp))] with q ⟨huq, hvq⟩
      have hdu := huq.differentiableAt one_ne_zero
      have hdv := hvq.differentiableAt one_ne_zero
      rw [partialY_eq_fderiv (hdu.sub hdv), partialY_eq_fderiv hdu, partialY_eq_fderiv hdv,
        fderiv_sub hdu hdv, sub_apply]
    exact (continuous_const.prodMk continuous_id).continuousAt.eventually hev
  have hfx : DifferentiableAt ℝ (fun t ↦ partialX u (t, p.2)) p.1 :=
    (hasFDerivAt_partialX hu).differentiableAt.comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hfv : DifferentiableAt ℝ (fun t ↦ partialX v (t, p.2)) p.1 :=
    (hasFDerivAt_partialX hv).differentiableAt.comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hgy : DifferentiableAt ℝ (fun t ↦ partialY u (p.1, t)) p.2 :=
    (hasFDerivAt_partialY hu).differentiableAt.comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hgv : DifferentiableAt ℝ (fun t ↦ partialY v (p.1, t)) p.2 :=
    (hasFDerivAt_partialY hv).differentiableAt.comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  rw [planarLaplacian_def, planarLaplacian_def, planarLaplacian_def,
    partialXX_def, partialXX_def, partialXX_def, partialYY_def, partialYY_def, partialYY_def,
    hpx.deriv_eq, deriv_fun_sub hfx hfv, hpy.deriv_eq, deriv_fun_sub hgy hgv]
  ring

/-- Difference of two `C²` planar harmonic functions on an open set `D` is harmonic on `D`. -/
theorem isPlanarHarmonicOn_sub {u v : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hu : IsPlanarHarmonicOn u D) (hv : IsPlanarHarmonicOn v D) :
    IsPlanarHarmonicOn (u - v) D := by
  refine ⟨hu.1.sub hv.1, fun p hp ↦ ?_⟩
  rw [planarLaplacian_sub_at (hu.1.contDiffAt (hD.mem_nhds hp))
    (hv.1.contDiffAt (hD.mem_nhds hp)), hu.2 p hp, hv.2 p hp, sub_zero]

private theorem isPlanarHarmonicOn_iff_sub {u z : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hu : IsPlanarHarmonicOn u D) :
    IsPlanarHarmonicOn z D ↔ IsPlanarHarmonicOn (z - u) D := by
  refine ⟨fun hz ↦ isPlanarHarmonicOn_sub hD hz hu, fun hzu ↦ ?_⟩
  have hsum : z = (z - u) + u := by ext p; simp
  have hneg : IsPlanarHarmonicOn (-u) D := by
    refine ⟨hu.1.neg, fun p hp ↦ ?_⟩
    have hcu := hu.1.contDiffAt (hD.mem_nhds hp)
    have hlap0 : planarLaplacian (0 : ℝ × ℝ → ℝ) p = 0 := by
      simp [planarLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def]
    rw [show (-u : ℝ × ℝ → ℝ) = 0 - u by ext q; simp,
      planarLaplacian_sub_at (u := (0 : ℝ × ℝ → ℝ)) (v := u) contDiffAt_const hcu,
      hlap0, hu.2 p hp, sub_zero]
  rw [hsum, show (z - u) + u = (z - u) - (-u) by ext q; simp]
  exact isPlanarHarmonicOn_sub hD hzu hneg

/-- Openness of the variable subgraph domain `D(ℓ)` when `ℓ` is continuous on `(0, L)`. -/
theorem isOpen_subgraphDom {L : ℝ} {ℓ : ℝ → ℝ} (hℓ : ContinuousOn ℓ (Ioo 0 L)) :
    IsOpen (subgraphDom L ℓ) := by
  rw [subgraphDom_def, show {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1} =
    {p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2} | p.2 < ℓ p.1} by ext p; simp [and_assoc]]
  rw [isOpen_iff_mem_nhds]; intro p hp
  have hU : IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo 0 L ∧ 0 < q.2} :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ ℓ q.1 - q.2) p :=
    ((hℓ.continuousAt (isOpen_Ioo.mem_nhds hp.1.1)).comp continuous_fst.continuousAt).sub
      continuous_snd.continuousAt
  exact Filter.mem_of_superset (Filter.inter_mem (hU.mem_nhds hp.1)
    (hcont.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.mpr hp.2)))) fun q hq ↦
      ⟨hq.1, sub_pos.mp hq.2⟩

/-- Preconnectedness of the subgraph domain `D(ℓ)` when `ℓ` is continuous and positive. -/
theorem isPreconnected_subgraphDom {L : ℝ} {ℓ : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x) :
    IsPreconnected (subgraphDom L ℓ) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, q.2 * ℓ q.1)
  have himg : φ '' (Ioo 0 L ×ˢ Ioo 0 1) = subgraphDom L ℓ := by
    ext p; constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hℓx := hpos x hx
      exact mem_subgraphDom_iff.mpr
        ⟨hx, mul_pos ht.1 hℓx, by simpa using mul_lt_mul_of_pos_right ht.2 hℓx⟩
    · intro hp; rw [mem_subgraphDom_iff] at hp
      have hℓp := hpos p.1 hp.1
      exact ⟨(p.1, p.2 / ℓ p.1), ⟨hp.1, div_pos hp.2.1 hℓp, (div_lt_one hℓp).mpr hp.2.2⟩,
        by simp [φ, div_mul_cancel₀ _ hℓp.ne']⟩
  exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image φ (continuousOn_fst.prodMk
    (continuousOn_snd.mul (hℓ.comp continuousOn_fst fun _ hq ↦ hq.1)))

/-- Forward problem `(forward)` in the Neumann `(N)` case (`fracCauchy.tex`, eq. `eqn:forward`). -/
def IsForwardNeumann (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
  lateralBCZero L ℓ B u ∧
  (∀ x ∈ Ioo 0 L, graphNormalDeriv u ℓ x = 0)

/-- Forward problem `(forward)` in the Dirichlet `(D)` case (`fracCauchy.tex`,
eq. `eqn:forward`). -/
def IsForwardDirichlet (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
  lateralBCZero L ℓ B u ∧
  (∀ x ∈ Ioo 0 L, u (x, ℓ x) = 0)

/-- Forward problem `(forward)` in the impedance `(I)` case (`fracCauchy.tex`,
eq. `eqn:forward`). -/
def IsForwardImpedance (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
  lateralBCZero L ℓ B u ∧
  (∀ x ∈ Ioo 0 L, impedanceTraceSec2 u ℓ γ x = 0)

/-- Linearised problem `(FprimeCauchy2)` in the Neumann `(N)` case (`fracCauchy.tex:536–553`). -/
def IsLinearisedNeumann (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn v (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
  lateralBCZero L ℓ B v ∧
  (∀ x ∈ Ioo 0 L, graphNormalDeriv v ℓ x = deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x)

/-- Linearised problem `(FprimeCauchy2)` in the Dirichlet `(D)` case (`fracCauchy.tex:536–553`). -/
def IsLinearisedDirichlet (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn v (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
  lateralBCZero L ℓ B v ∧
  (∀ x ∈ Ioo 0 L, v (x, ℓ x) = -partialY u (x, ℓ x) * dl x)

/-- Linearised problem `(FprimeCauchy2)` in the impedance `(I)` case (`fracCauchy.tex:536–553`). -/
def IsLinearisedImpedance (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn v (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
  lateralBCZero L ℓ B v ∧
  (∀ x ∈ Ioo 0 L, impedanceTraceSec2 v ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x)

/-- Newton step system `(eqn:Newtonstep)` in the Neumann `(N)` case (`fracCauchy.tex:581–597`). -/
def IsNewtonStepNeumann (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn z (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
  lateralBCZero L ℓ B z ∧
  (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
  (∀ x ∈ Ioo 0 L, graphNormalDeriv z ℓ x = deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x)

/-- Newton step system `(eqn:Newtonstep)` in the Dirichlet `(D)` case (`fracCauchy.tex:581–597`). -/
def IsNewtonStepDirichlet (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn z (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
  lateralBCZero L ℓ B z ∧
  (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
  (∀ x ∈ Ioo 0 L, z (x, ℓ x) = -partialY u (x, ℓ x) * dl x)

/-- Newton step system `(eqn:Newtonstep)` in the impedance `(I)` case (`fracCauchy.tex:581–597`,
using the mathematically exact right-hand side `shapeImpedanceSec2G u ℓ γ dl`). -/
def IsNewtonStepImpedance (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn z (closure (subgraphDom L ℓ)) ∧
  IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
  (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
  lateralBCZero L ℓ B z ∧
  (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
  (∀ x ∈ Ioo 0 L, impedanceTraceSec2 z ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x)

/-- Hold-all rectangular Cauchy problem `(eqn:zbar)` on `D(lbar) = (0, L) × (0, lbar)`
(`fracCauchy.tex:609–616`). -/
def IsHoldAllCauchySol (L lbar : ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (zbar : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn zbar (closure (holdAllDom L lbar)) ∧
  IsPlanarHarmonicOn zbar (holdAllDom L lbar) ∧
  (∀ x ∈ Ioo 0 L, zbar (x, 0) = f x) ∧
  lateralBCZero L (fun _ ↦ lbar) B zbar ∧
  (∀ x ∈ Ioo 0 L, partialY zbar (x, 0) = g x)

theorem isForwardNeumann_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsForwardNeumann L ℓ B f u =
      (ContinuousOn u (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
        lateralBCZero L ℓ B u ∧
        (∀ x ∈ Ioo 0 L, graphNormalDeriv u ℓ x = 0)) := by rfl

theorem isForwardDirichlet_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsForwardDirichlet L ℓ B f u =
      (ContinuousOn u (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
        lateralBCZero L ℓ B u ∧
        (∀ x ∈ Ioo 0 L, u (x, ℓ x) = 0)) := by rfl

theorem isForwardImpedance_def (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (f : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsForwardImpedance L ℓ γ B f u =
      (ContinuousOn u (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn u (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, u (x, 0) = f x) ∧
        lateralBCZero L ℓ B u ∧
        (∀ x ∈ Ioo 0 L, impedanceTraceSec2 u ℓ γ x = 0)) := by rfl

theorem isLinearisedNeumann_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) :
    IsLinearisedNeumann L ℓ B u dl v =
      (ContinuousOn v (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
        lateralBCZero L ℓ B v ∧
        (∀ x ∈ Ioo 0 L,
          graphNormalDeriv v ℓ x = deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x)) := by rfl

theorem isLinearisedDirichlet_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) :
    IsLinearisedDirichlet L ℓ B u dl v =
      (ContinuousOn v (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
        lateralBCZero L ℓ B v ∧
        (∀ x ∈ Ioo 0 L, v (x, ℓ x) = -partialY u (x, ℓ x) * dl x)) := by rfl

theorem isLinearisedImpedance_def (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (u : ℝ × ℝ → ℝ)
    (dl : ℝ → ℝ) (v : ℝ × ℝ → ℝ) :
    IsLinearisedImpedance L ℓ γ B u dl v =
      (ContinuousOn v (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn v (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, v (x, 0) = 0) ∧
        lateralBCZero L ℓ B v ∧
        (∀ x ∈ Ioo 0 L, impedanceTraceSec2 v ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x)) := by rfl

theorem isNewtonStepNeumann_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) :
    IsNewtonStepNeumann L ℓ B f g u dl z =
      (ContinuousOn z (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
        lateralBCZero L ℓ B z ∧
        (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
        (∀ x ∈ Ioo 0 L,
          graphNormalDeriv z ℓ x = deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x)) := by rfl

theorem isNewtonStepDirichlet_def (L : ℝ) (ℓ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) :
    IsNewtonStepDirichlet L ℓ B f g u dl z =
      (ContinuousOn z (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
        lateralBCZero L ℓ B z ∧
        (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
        (∀ x ∈ Ioo 0 L, z (x, ℓ x) = -partialY u (x, ℓ x) * dl x)) := by rfl

theorem isNewtonStepImpedance_def (L : ℝ) (ℓ γ : ℝ → ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) (dl : ℝ → ℝ) (z : ℝ × ℝ → ℝ) :
    IsNewtonStepImpedance L ℓ γ B f g u dl z =
      (ContinuousOn z (closure (subgraphDom L ℓ)) ∧
        IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
        (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧
        lateralBCZero L ℓ B z ∧
        (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ∧
        (∀ x ∈ Ioo 0 L, impedanceTraceSec2 z ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x)) := by rfl

theorem isHoldAllCauchySol_def (L lbar : ℝ) (B : LateralBC) (f g : ℝ → ℝ)
    (zbar : ℝ × ℝ → ℝ) :
    IsHoldAllCauchySol L lbar B f g zbar =
      (ContinuousOn zbar (closure (holdAllDom L lbar)) ∧
        IsPlanarHarmonicOn zbar (holdAllDom L lbar) ∧
        (∀ x ∈ Ioo 0 L, zbar (x, 0) = f x) ∧
        lateralBCZero L (fun _ ↦ lbar) B zbar ∧
        (∀ x ∈ Ioo 0 L, partialY zbar (x, 0) = g x)) := by rfl

private theorem partialY_sub_at {u z : ℝ × ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ (fun y ↦ u (x, y)) 0)
    (hz : DifferentiableAt ℝ (fun y ↦ z (x, y)) 0) :
    partialY (z - u) (x, 0) = partialY z (x, 0) - partialY u (x, 0) := by
  rw [partialY_def, partialY_def, partialY_def]
  exact deriv_fun_sub hz hu

private theorem graphNormalDeriv_sub_at {u z : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u (x, ℓ x)) (hz : DifferentiableAt ℝ z (x, ℓ x)) :
    graphNormalDeriv (z - u) ℓ x = graphNormalDeriv z ℓ x - graphNormalDeriv u ℓ x := by
  rw [graphNormalDeriv_def, graphNormalDeriv_def, graphNormalDeriv_def,
    partialX_eq_fderiv (hz.sub hu), partialX_eq_fderiv hz, partialX_eq_fderiv hu,
    partialY_eq_fderiv (hz.sub hu), partialY_eq_fderiv hz, partialY_eq_fderiv hu,
    fderiv_sub hz hu, sub_apply, sub_apply]
  ring

private theorem impedanceTraceSec2_sub_at {u z : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u (x, ℓ x)) (hz : DifferentiableAt ℝ z (x, ℓ x)) :
    impedanceTraceSec2 (z - u) ℓ γ x =
      impedanceTraceSec2 z ℓ γ x - impedanceTraceSec2 u ℓ γ x := by
  rw [impedanceTraceSec2_def, impedanceTraceSec2_def, impedanceTraceSec2_def,
    graphNormalDeriv_sub_at hu hz]
  simp only [Pi.sub_apply]
  ring

private theorem common_sub_iff {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC} {f g : ℝ → ℝ}
    {u z : ℝ × ℝ → ℝ} (hℓ : ContinuousOn ℓ (Ioo 0 L))
    (hu_cont : ContinuousOn u (closure (subgraphDom L ℓ)))
    (hu_harm : IsPlanarHarmonicOn u (subgraphDom L ℓ))
    (hu_f : ∀ x ∈ Ioo 0 L, u (x, 0) = f x)
    (hu_lat : lateralBCZero L ℓ B u)
    (huy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u (x, y)) 0)
    (hzy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ z (x, y)) 0) :
    (ContinuousOn z (closure (subgraphDom L ℓ)) ∧ IsPlanarHarmonicOn z (subgraphDom L ℓ) ∧
      (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ∧ lateralBCZero L ℓ B z ∧
      (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x)) ↔
    (ContinuousOn (z - u) (closure (subgraphDom L ℓ)) ∧
      IsPlanarHarmonicOn (z - u) (subgraphDom L ℓ) ∧
      (∀ x ∈ Ioo 0 L, (z - u) (x, 0) = 0) ∧ lateralBCZero L ℓ B (z - u) ∧
      (∀ x ∈ Ioo 0 L, partialY (z - u) (x, 0) = g x - partialY u (x, 0))) := by
  have hopen := isOpen_subgraphDom hℓ
  have hcont_iff : ContinuousOn z (closure (subgraphDom L ℓ)) ↔
      ContinuousOn (z - u) (closure (subgraphDom L ℓ)) :=
    ⟨fun hz ↦ hz.sub hu_cont, fun hzu ↦ by
      have hsum : z = (z - u) + u := by ext p; simp
      exact hsum ▸ hzu.add hu_cont⟩
  have hf_iff : (∀ x ∈ Ioo 0 L, z (x, 0) = f x) ↔ ∀ x ∈ Ioo 0 L, (z - u) (x, 0) = 0 :=
    ⟨fun hz x hx ↦ by simp [hz x hx, hu_f x hx], fun hzu x hx ↦ by
      have h0 := hzu x hx; simp only [Pi.sub_apply, sub_eq_zero] at h0
      exact h0.trans (hu_f x hx)⟩
  have hgy_iff : (∀ x ∈ Ioo 0 L, partialY z (x, 0) = g x) ↔
      ∀ x ∈ Ioo 0 L, partialY (z - u) (x, 0) = g x - partialY u (x, 0) :=
    ⟨fun hgz x hx ↦ by rw [partialY_sub_at (huy x hx) (hzy x hx), hgz x hx],
      fun hgz x hx ↦ by
        have h0 := hgz x hx; rw [partialY_sub_at (huy x hx) (hzy x hx)] at h0; linarith⟩
  rw [hcont_iff, isPlanarHarmonicOn_iff_sub hopen hu_harm, hf_iff,
    lateralBCZero_iff_sub hu_lat, hgy_iff]

private theorem pack_sub_iff {P₁ P₂ P₃ P₄ P₅ P₆ Q₁ Q₂ Q₃ Q₄ Q₅ Q₆ : Prop}
    (hc : (P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅) ↔ (Q₁ ∧ Q₂ ∧ Q₃ ∧ Q₄ ∧ Q₅)) (htop : P₆ ↔ Q₆) :
    (P₁ ∧ P₂ ∧ P₃ ∧ P₄ ∧ P₅ ∧ P₆) ↔ ((Q₁ ∧ Q₂ ∧ Q₃ ∧ Q₄ ∧ Q₆) ∧ Q₅) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hc.mp ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1', h2', h3', h4', htop.mp h6⟩, h5'⟩
  · rintro ⟨⟨h1', h2', h3', h4', h6'⟩, h5'⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc.mpr ⟨h1', h2', h3', h4', h5'⟩
    exact ⟨h1, h2, h3, h4, h5, htop.mpr h6'⟩

/-- Relation between `(eqn:Newtonstep)` and `(FprimeCauchy2)` in the `(N)` case
(`fracCauchy.tex`, line 598): when `u` solves `(forward)` `(N)`, `z` solves `(eqn:Newtonstep)` iff
`v := z - u` solves `(FprimeCauchy2)` with `v_y|_{Γ_1} = g - u_y|_{Γ_1}`. -/
theorem isNewtonStepNeumann_iff_sub {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC}
    {f g : ℝ → ℝ} {u z : ℝ × ℝ → ℝ} {dl : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hu : IsForwardNeumann L ℓ B f u)
    (hudiff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u (x, ℓ x))
    (hzdiff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ z (x, ℓ x))
    (huy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u (x, y)) 0)
    (hzy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ z (x, y)) 0) :
    IsNewtonStepNeumann L ℓ B f g u dl z ↔
      (IsLinearisedNeumann L ℓ B u dl (z - u) ∧
        ∀ x ∈ Ioo 0 L, partialY (z - u) (x, 0) = g x - partialY u (x, 0)) :=
  pack_sub_iff (common_sub_iff (g := g) hℓ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 huy hzy)
    (forall₂_congr fun x hx ↦ by
      rw [graphNormalDeriv_sub_at (hudiff x hx) (hzdiff x hx), hu.2.2.2.2 x hx, sub_zero])

/-- Relation between `(eqn:Newtonstep)` and `(FprimeCauchy2)` in the `(D)` case. -/
theorem isNewtonStepDirichlet_iff_sub {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC}
    {f g : ℝ → ℝ} {u z : ℝ × ℝ → ℝ} {dl : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hu : IsForwardDirichlet L ℓ B f u)
    (huy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u (x, y)) 0)
    (hzy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ z (x, y)) 0) :
    IsNewtonStepDirichlet L ℓ B f g u dl z ↔
      (IsLinearisedDirichlet L ℓ B u dl (z - u) ∧
        ∀ x ∈ Ioo 0 L, partialY (z - u) (x, 0) = g x - partialY u (x, 0)) :=
  pack_sub_iff (common_sub_iff (g := g) hℓ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 huy hzy)
    (forall₂_congr fun x hx ↦ by simp [hu.2.2.2.2 x hx])

/-- Relation between `(eqn:Newtonstep)` and `(FprimeCauchy2)` in the `(I)` case. -/
theorem isNewtonStepImpedance_iff_sub {L : ℝ} {ℓ γ : ℝ → ℝ} {B : LateralBC}
    {f g : ℝ → ℝ} {u z : ℝ × ℝ → ℝ} {dl : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hu : IsForwardImpedance L ℓ γ B f u)
    (hudiff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ u (x, ℓ x))
    (hzdiff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ z (x, ℓ x))
    (huy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ u (x, y)) 0)
    (hzy : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun y ↦ z (x, y)) 0) :
    IsNewtonStepImpedance L ℓ γ B f g u dl z ↔
      (IsLinearisedImpedance L ℓ γ B u dl (z - u) ∧
        ∀ x ∈ Ioo 0 L, partialY (z - u) (x, 0) = g x - partialY u (x, 0)) :=
  pack_sub_iff (common_sub_iff (g := g) hℓ hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 huy hzy)
    (forall₂_congr fun x hx ↦ by
      rw [impedanceTraceSec2_sub_at (hudiff x hx) (hzdiff x hx), hu.2.2.2.2 x hx, sub_zero])

private theorem exists_rect_subset_subgraphDom {L : ℝ} {ℓ : ℝ → ℝ} (hL : 0 < L)
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x) :
    ∃ a b c : ℝ, a ∈ Ioo 0 L ∧ b ∈ Ioo 0 L ∧ a < b ∧ 0 < c ∧
      Ioo a b ×ˢ Ioo 0 c ⊆ subgraphDom L ℓ := by
  have hx0 : L / 2 ∈ Ioo 0 L := ⟨by linarith, by linarith⟩
  have hℓ0 : 0 < ℓ (L / 2) := hpos (L / 2) hx0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hℓ (L / 2) hx0)
    (ℓ (L / 2) / 2) (half_pos hℓ0)
  set r : ℝ := min δ (L / 4)
  have hr : 0 < r := lt_min hδ_pos (by positivity)
  refine ⟨L / 2 - r, L / 2 + r, ℓ (L / 2) / 2,
    ⟨by linarith [min_le_right δ (L / 4)], by linarith [min_le_right δ (L / 4)]⟩,
    ⟨by linarith [min_le_right δ (L / 4)], by linarith [min_le_right δ (L / 4)]⟩,
    by linarith, half_pos hℓ0, fun p hp ↦ ?_⟩
  have hx : p.1 ∈ Ioo 0 L :=
    ⟨by linarith [hp.1.1, min_le_right δ (L / 4)], by linarith [hp.1.2, min_le_right δ (L / 4)]⟩
  have hdist : dist p.1 (L / 2) < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hp.1.1, min_le_left δ (L / 4)], by linarith [hp.1.2, min_le_left δ (L / 4)]⟩
  have hℓp := hδ hx hdist
  rw [Real.dist_eq, abs_lt] at hℓp
  exact mem_subgraphDom_iff.mpr ⟨hx, hp.2.1, by linarith [hp.2.2]⟩

/-- Planar harmonic uniqueness from bottom Cauchy data on `D(ℓ)` via
`Complex.harmonic_eqOn_zero_of_cauchy_zero_on_segment`. -/
theorem harmonic_sub_eqOn_zero_of_bottom_cauchy {L : ℝ} {ℓ : ℝ → ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L) (hℓ : ContinuousOn ℓ (Ioo 0 L))
    (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x)
    (hu₁ : IsPlanarHarmonicOn u₁ (subgraphDom L ℓ))
    (hu₂ : IsPlanarHarmonicOn u₂ (subgraphDom L ℓ))
    (hcont₁ : ContinuousOn u₁ (closure (subgraphDom L ℓ)))
    (hcont₂ : ContinuousOn u₂ (closure (subgraphDom L ℓ)))
    (heq_bot : ∀ x ∈ Ioo 0 L, u₁ (x, 0) = u₂ (x, 0))
    (hux : ∀ x ∈ Ioo 0 L, ∃ ux₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX (u₁ - u₂) p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 ux₀))
    (huy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY (u₁ - u₂) p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0)) :
    EqOn u₁ u₂ (subgraphDom L ℓ) := by
  obtain ⟨a, b, c, ha, hb, hab, hc, hsub⟩ := exists_rect_subset_subgraphDom hL hℓ hpos
  have hIoo_sub : Ioo a b ⊆ Ioo 0 L := fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hw_harm := isPlanarHarmonicOn_sub (isOpen_subgraphDom hℓ) hu₁ hu₂
  choose ux₀ hux₀ using hux
  let ux₀' : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo 0 L then ux₀ x hx else 0
  have hzero := Complex.harmonic_eqOn_zero_of_cauchy_zero_on_segment (ux₀ := ux₀') hab hc
    (isOpen_subgraphDom hℓ) (isPreconnected_subgraphDom hℓ hpos) hsub hw_harm.1
    (fun p hp ↦ by
      have h := hw_harm.2 p hp
      simp only [planarLaplacian_def, partialXX_def, partialYY_def, partialX_def,
        partialY_def] at h
      exact h)
    (fun x hx ↦ by
      have hx0 : x ∈ Ioo 0 L := hIoo_sub hx
      have hcl : (x, (0 : ℝ)) ∈ closure (subgraphDom L ℓ) := by
        rw [Metric.mem_closure_iff]; intro r hr
        refine ⟨(x, min (c / 2) (r / 2)), hsub ⟨hx, lt_min (half_pos hc) (half_pos hr),
          lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc)⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        simp only [zero_sub, abs_neg, abs_of_pos (lt_min (half_pos hc) (half_pos hr)),
          max_eq_right (lt_min (half_pos hc) (half_pos hr)).le]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
      have hc0 : ContinuousWithinAt (u₁ - u₂) (closure (subgraphDom L ℓ)) (x, 0) :=
        (hcont₁.sub hcont₂) (x, 0) hcl
      have hval : (u₁ - u₂) (x, 0) = 0 := by simp [heq_bot x hx0]
      have hle : 𝓝[Ioo a b ×ˢ Ioo 0 c] (x, (0 : ℝ)) ≤
          𝓝[closure (subgraphDom L ℓ)] (x, (0 : ℝ)) :=
        nhdsWithin_mono _ (hsub.trans subset_closure)
      exact (hval ▸ hc0.tendsto).mono_left hle)
    (fun x hx ↦ by
      have hx0 : x ∈ Ioo 0 L := hIoo_sub hx
      have hle : 𝓝[Ioo a b ×ˢ Ioo 0 c] (x, (0 : ℝ)) ≤ 𝓝[subgraphDom L ℓ] (x, (0 : ℝ)) :=
        nhdsWithin_mono _ hsub
      have hlim := (hux₀ x hx0).mono_left hle
      have hux_eq : ux₀' x = ux₀ x hx0 := by dsimp [ux₀']; split_ifs; rfl
      rw [hux_eq]
      simpa [partialX_def] using hlim)
    (fun x hx ↦ by
      have hle : 𝓝[Ioo a b ×ˢ Ioo 0 c] (x, (0 : ℝ)) ≤ 𝓝[subgraphDom L ℓ] (x, (0 : ℝ)) :=
        nhdsWithin_mono _ hsub
      simpa [partialY_def] using (huy x (hIoo_sub hx)).mono_left hle)
  intro p hp
  exact sub_eq_zero.mp (hzero hp)

/-- Coincidence `z = zbar` on `D(ℓ)` between the Newton-step solution `z` and the precomputed
rectangular hold-all Cauchy solution `zbar` (`fracCauchy.tex`, line 617). -/
theorem eqOn_holdAllCauchy_of_newtonStep {L lbar : ℝ} {ℓ : ℝ → ℝ} {z zbar : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hℓ : ContinuousOn ℓ (Ioo 0 L))
    (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x) (hle : ∀ x ∈ Ioo 0 L, ℓ x ≤ lbar)
    (hz_cont : ContinuousOn z (closure (subgraphDom L ℓ)))
    (hz_harm : IsPlanarHarmonicOn z (subgraphDom L ℓ))
    (hzbar_cont : ContinuousOn zbar (closure (holdAllDom L lbar)))
    (hzbar_harm : IsPlanarHarmonicOn zbar (holdAllDom L lbar))
    (hbot : ∀ x ∈ Ioo 0 L, z (x, 0) = zbar (x, 0))
    (hux : ∀ x ∈ Ioo 0 L, ∃ ux₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX (z - zbar) p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 ux₀))
    (huy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY (z - zbar) p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0)) :
    EqOn z zbar (subgraphDom L ℓ) := by
  have hsub : subgraphDom L ℓ ⊆ holdAllDom L lbar := fun p hp ↦ by
    rw [mem_subgraphDom_iff] at hp
    rw [holdAllDom_def]
    exact ⟨hp.1, hp.2.1, hp.2.2.trans_le (hle p.1 hp.1)⟩
  have hzbar_sub : IsPlanarHarmonicOn zbar (subgraphDom L ℓ) :=
    ⟨hzbar_harm.1.mono hsub, fun p hp ↦ hzbar_harm.2 p (hsub hp)⟩
  exact harmonic_sub_eqOn_zero_of_bottom_cauchy hL hℓ hpos hz_harm hzbar_sub hz_cont
    (hzbar_cont.mono (closure_mono hsub)) hbot hux huy

/-! ### 2. Neumann `(N)` and Dirichlet `(D)` Linearisations and Rolle Zero Theorem -/

/-- Alternative tangential formulation in the Neumann `(N)` linearisation (`fracCauchy.tex`,
lines 556–557): under `∂_ν̃ u = 0`, `∂_τ̃ u / (1 + ℓ'(x)^2) = u_x(x, ℓ(x))`. -/
theorem graphTangentialDeriv_div_of_neumann {u : ℝ × ℝ → ℝ} {ℓ : ℝ → ℝ} {x : ℝ}
    (hN : graphNormalDeriv u ℓ x = 0) :
    graphTangentialDeriv u ℓ x / (1 + deriv ℓ x ^ 2) = partialX u (x, ℓ x) := by
  rw [graphNormalDeriv_def] at hN
  rw [graphTangentialDeriv_def]
  have hy : partialY u (x, ℓ x) = deriv ℓ x * partialX u (x, ℓ x) := sub_eq_zero.mp hN
  have hpos : (1 : ℝ) + deriv ℓ x ^ 2 ≠ 0 := by positivity
  rw [hy]
  field_simp [hpos]

/-- Integration of the `(N)` Newton boundary condition (`fracCauchy.tex`, lines 625–629):
if `∂_ν̃ z(ξ, ℓ ξ) = d/dξ (dl ξ * u_x(ξ, ℓ ξ))` on `(0, x)`, then
`dl x * u_x(x, ℓ x) - dl 0 * u_x(0, ℓ 0) = ∫ ξ in 0..x, ∂_ν̃ z(ξ, ℓ ξ)`. -/
theorem newtonStepNeumann_integral_identity {u z : ℝ × ℝ → ℝ} {ℓ dl : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x)
    (hcont : ContinuousOn (fun s ↦ dl s * partialX u (s, ℓ s)) (Icc 0 x))
    (hdiff : ∀ s ∈ Ioo 0 x, DifferentiableAt ℝ (fun t ↦ dl t * partialX u (t, ℓ t)) s)
    (hN : ∀ s ∈ Ioo 0 x, graphNormalDeriv z ℓ s = deriv (fun t ↦ dl t * partialX u (t, ℓ t)) s)
    (hint : IntervalIntegrable (fun s ↦ graphNormalDeriv z ℓ s) volume 0 x) :
    dl x * partialX u (x, ℓ x) - dl 0 * partialX u (0, ℓ 0) =
      ∫ s in (0 : ℝ)..x, graphNormalDeriv z ℓ s := by
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc 0 x →
      graphNormalDeriv z ℓ s = deriv (fun t ↦ dl t * partialX u (t, ℓ t)) s := by
    rw [MeasureTheory.ae_iff]
    have hsub : {s | ¬ (s ∈ uIoc 0 x →
        graphNormalDeriv z ℓ s = deriv (fun t ↦ dl t * partialX u (t, ℓ t)) s)} ⊆ {x} := by
      intro s hs
      simp only [Set.mem_ofPred_eq, not_forall] at hs
      rcases hs with ⟨hsu, hne⟩
      rw [uIoc_of_le hx] at hsu
      rcases eq_or_lt_of_le hsu.2 with rfl | hslt
      · rfl
      · exact False.elim (hne (hN s ⟨hsu.1, hslt⟩))
    exact measure_mono_null hsub (measure_singleton x)
  have hint' : IntervalIntegrable (fun s ↦ deriv (fun t ↦ dl t * partialX u (t, ℓ t)) s)
      volume 0 x :=
    hint.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hae)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hcont
    (fun s hs ↦ (hdiff s hs).hasDerivAt) hint'
  rw [← hftc]
  exact intervalIntegral.integral_congr_ae (hae.mono fun s hs hsu ↦ (hs hsu).symm)

/-- Explicit `(N)` Newton update formula (`eqn:NewtonstepNeumann`, `fracCauchy.tex`, lines 625–629):
when `dl 0 * u_x(0, ℓ 0) = 0` and `u_x(x, ℓ x) ≠ 0`, `ℓ x + dl x` equals
`ℓ x + (1 / u_x(x, ℓ x)) * ∫ s in 0..x, ∂_ν̃ z(s, ℓ s)`. -/
theorem newtonStepNeumann_update_formula {u z : ℝ × ℝ → ℝ} {ℓ dl : ℝ → ℝ} {x : ℝ}
    (hx : 0 ≤ x)
    (hcont : ContinuousOn (fun s ↦ dl s * partialX u (s, ℓ s)) (Icc 0 x))
    (hdiff : ∀ s ∈ Ioo 0 x, DifferentiableAt ℝ (fun t ↦ dl t * partialX u (t, ℓ t)) s)
    (hN : ∀ s ∈ Ioo 0 x, graphNormalDeriv z ℓ s = deriv (fun t ↦ dl t * partialX u (t, ℓ t)) s)
    (hint : IntervalIntegrable (fun s ↦ graphNormalDeriv z ℓ s) volume 0 x)
    (hzero : dl 0 * partialX u (0, ℓ 0) = 0) (hux : partialX u (x, ℓ x) ≠ 0) :
    ℓ x + dl x = ℓ x + (1 / partialX u (x, ℓ x)) * ∫ s in (0 : ℝ)..x, graphNormalDeriv z ℓ s := by
  have hid := newtonStepNeumann_integral_identity hx hcont hdiff hN hint
  rw [hzero, sub_zero] at hid
  rw [← hid, one_div, mul_comm (dl x), ← mul_assoc, inv_mul_cancel₀ hux, one_mul]

/-- Rolle zero theorem for lateral Dirichlet boundary conditions (`fracCauchy.tex`, lines 631–633):
if `u(0, y) = 0 = u(L, y)`, then `u_x(·, y)` vanishes at an interior point `x ∈ (0, L)`. -/
theorem exists_partialX_eq_zero_of_lateralDirichlet {L y : ℝ} {u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hcont : ContinuousOn (fun x ↦ u (x, y)) (Icc 0 L))
    (h0 : u (0, y) = 0) (hL' : u (L, y) = 0) :
    ∃ x ∈ Ioo 0 L, partialX u (x, y) = 0 := by
  simpa [partialX_def] using exists_deriv_eq_zero hL hcont (h0.trans hL'.symm)

/-- Specialization of Rolle's theorem directly from `LateralBC.dirichlet` on `Γ_2(ℓ)`. -/
theorem exists_partialX_eq_zero_of_lateralBC_dirichlet {L y : ℝ} {ℓ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hy0 : y ∈ Ioo 0 (ℓ 0)) (hyL : y ∈ Ioo 0 (ℓ L))
    (hlat : lateralBCZero L ℓ .dirichlet u)
    (hcont : ContinuousOn (fun x ↦ u (x, y)) (Icc 0 L)) :
    ∃ x ∈ Ioo 0 L, partialX u (x, y) = 0 := by
  rw [lateralBCZero_dirichlet] at hlat
  exact exists_partialX_eq_zero_of_lateralDirichlet hL hcont (hlat.1 y hy0) (hlat.2 y hyL)

/-- Explicit `(D)` Newton update formula (`eqn:NewtonstepDirichlet`, `fracCauchy.tex`, line 653):
from `z(x, ℓ x) = -u_y(x, ℓ x) dl(x)`, `ℓ x + dl x = ℓ x - z(x, ℓ x) / u_y(x, ℓ x)`. -/
theorem newtonStepDirichlet_update_formula {u z : ℝ × ℝ → ℝ} {ℓ dl : ℝ → ℝ} {x : ℝ}
    (hD : z (x, ℓ x) = -partialY u (x, ℓ x) * dl x) (huy : partialY u (x, ℓ x) ≠ 0) :
    ℓ x + dl x = ℓ x - z (x, ℓ x) / partialY u (x, ℓ x) := by
  rw [hD, neg_mul, neg_div, mul_div_cancel_left₀ _ huy, sub_neg_eq_add]

/-- Endpoint vanishing of `u_y` under lateral Dirichlet conditions (`fracCauchy.tex`, line 657):
if `u(0, y) = 0` for `y ∈ (0, ℓ 0)` and `u_y` is continuous along `x = 0` up to `(0, ℓ 0)`,
then `u_y(0, ℓ 0) = 0` (and analogously at `(L, ℓ L)`). -/
theorem partialY_lateralDirichlet_eq_zero {L : ℝ} {ℓ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hpos0 : 0 < ℓ 0) (hposL : 0 < ℓ L) (hlat : lateralBCZero L ℓ .dirichlet u)
    (hcont0 : ContinuousWithinAt (fun y ↦ partialY u (0, y)) (Ioo 0 (ℓ 0) ∪ {ℓ 0}) (ℓ 0))
    (hcontL : ContinuousWithinAt (fun y ↦ partialY u (L, y)) (Ioo 0 (ℓ L) ∪ {ℓ L}) (ℓ L)) :
    partialY u (0, ℓ 0) = 0 ∧ partialY u (L, ℓ L) = 0 := by
  rw [lateralBCZero_dirichlet] at hlat
  have hzero0 : ∀ y ∈ Ioo 0 (ℓ 0), partialY u (0, y) = 0 := fun y hy ↦ by
    have hev : (fun t ↦ u (0, t)) =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun t ht ↦ hlat.1 t ht
    rw [partialY_def, hev.deriv_eq, deriv_const]
  have hzeroL : ∀ y ∈ Ioo 0 (ℓ L), partialY u (L, y) = 0 := fun y hy ↦ by
    have hev : (fun t ↦ u (L, t)) =ᶠ[𝓝 y] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun t ht ↦ hlat.2 t ht
    rw [partialY_def, hev.deriv_eq, deriv_const]
  have hlim0 : Tendsto (fun y ↦ partialY u (0, y)) (𝓝[Ioo 0 (ℓ 0)] (ℓ 0)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hzero0 y hy).symm)
  have hlimL : Tendsto (fun y ↦ partialY u (L, y)) (𝓝[Ioo 0 (ℓ L)] (ℓ L)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hzeroL y hy).symm)
  have hne0 : (𝓝[Ioo 0 (ℓ 0)] (ℓ 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hpos0.ne]; exact right_mem_Icc.mpr hpos0.le)
  have hneL : (𝓝[Ioo 0 (ℓ L)] (ℓ L)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hposL.ne]; exact right_mem_Icc.mpr hposL.le)
  have ht0 := hcont0.tendsto.mono_left (nhdsWithin_mono _ subset_union_left)
  have htL := hcontL.tendsto.mono_left (nhdsWithin_mono _ subset_union_left)
  exact ⟨tendsto_nhds_unique ht0 hlim0, tendsto_nhds_unique htL hlimL⟩

/-! ### 3. Appendix B Identities, Exact Shape Derivative, and Integrating Factor -/

private theorem hasDerivAt_arclengthRatio {ℓ : ℝ → ℝ} {x ℓ' ℓ'' : ℝ}
    (hℓ : HasDerivAt ℓ ℓ' x) (hℓ' : HasDerivAt (deriv ℓ) ℓ'' x) :
    HasDerivAt (fun s ↦ deriv ℓ s / arclengthFactor ℓ s)
      (ℓ'' / (1 + ℓ' ^ 2) ^ ((3 : ℝ) / 2)) x := by
  have hev : (fun s ↦ deriv ℓ s / √(1 + deriv ℓ s ^ 2)) =
      fun s ↦ deriv ℓ s / arclengthFactor ℓ s := by
    ext s; simp [arclengthFactor_def]
  rw [← hev]
  have hsq : HasDerivAt (fun s ↦ 1 + deriv ℓ s ^ 2) (2 * ℓ' * ℓ'') x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_add (hℓ'.fun_pow 2)).congr_deriv
      (by rw [hℓ.deriv]; ring)
  have hpos : 0 < 1 + deriv ℓ x ^ 2 := by positivity
  have hroot : HasDerivAt (fun s ↦ √(1 + deriv ℓ s ^ 2))
      ((2 * ℓ' * ℓ'') / (2 * √(1 + deriv ℓ x ^ 2))) x := hsq.sqrt hpos.ne'
  have hdiv := hℓ'.fun_div hroot (Real.sqrt_pos.mpr hpos).ne'
  have hℓx : deriv ℓ x = ℓ' := hℓ.deriv
  have hrpos : 0 < √(1 + ℓ' ^ 2) := by positivity
  have h1pos : 1 + ℓ' ^ 2 ≠ 0 := by positivity
  refine hdiv.congr_deriv ?_
  rw [hℓx]
  have hpow : (1 + ℓ' ^ 2) ^ ((3 : ℝ) / 2) = (1 + ℓ' ^ 2) * √(1 + ℓ' ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsq_rt : √(1 + ℓ' ^ 2) ^ 2 = 1 + ℓ' ^ 2 := Real.sq_sqrt (by positivity)
  rw [hpow, hsq_rt]
  field_simp [hrpos.ne', h1pos]
  rw [hsq_rt]
  ring

/-- Derivative of the auxiliary impedance boundary product `(ℓ'/√(1+ℓ'^2)) * γ * u(·, ℓ)`
along `Γ_0(ℓ)` (`appendixCauchy2.tex:43–45`). -/
theorem hasDerivAt_coeffFrakA_tail {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x ℓ' ℓ'' γ' : ℝ}
    (hu : DifferentiableAt ℝ u (x, ℓ x))
    (hℓ : HasDerivAt ℓ ℓ' x) (hℓ' : HasDerivAt (deriv ℓ) ℓ'' x) (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (fun s ↦ deriv ℓ s / arclengthFactor ℓ s * γ s * u (s, ℓ s))
      (ℓ'' / (1 + ℓ' ^ 2) ^ ((3 : ℝ) / 2) * γ x * u (x, ℓ x) +
        ℓ' / arclengthFactor ℓ x * γ' * u (x, ℓ x) +
        ℓ' / arclengthFactor ℓ x * γ x *
          (partialX u (x, ℓ x) + ℓ' * partialY u (x, ℓ x))) x := by
  have h1 := hasDerivAt_arclengthRatio hℓ hℓ'
  have h2 := (h1.fun_mul hγ).fun_mul (hasDerivAt_u_comp_graph hu hℓ)
  have hℓx : deriv ℓ x = ℓ' := hℓ.deriv
  refine h2.congr_deriv ?_
  rw [hℓx]
  ring

/-- Derivative of the Appendix B coefficient `coeffFrakA u ℓ γ` along `Γ_0(ℓ)`. -/
theorem hasDerivAt_coeffFrakA {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x ℓ' ℓ'' γ' : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, ℓ x))
    (hℓ : HasDerivAt ℓ ℓ' x) (hℓ' : HasDerivAt (deriv ℓ) ℓ'' x) (hγ : HasDerivAt γ γ' x) :
    HasDerivAt (coeffFrakA u ℓ γ)
      ((partialXX u (x, ℓ x) + ℓ' * partialXY u (x, ℓ x)) -
        (ℓ'' / (1 + ℓ' ^ 2) ^ ((3 : ℝ) / 2) * γ x * u (x, ℓ x) +
          ℓ' / arclengthFactor ℓ x * γ' * u (x, ℓ x) +
          ℓ' / arclengthFactor ℓ x * γ x *
            (partialX u (x, ℓ x) + ℓ' * partialY u (x, ℓ x)))) x := by
  have hev : (fun s ↦ partialX u (s, ℓ s) -
      deriv ℓ s / arclengthFactor ℓ s * γ s * u (s, ℓ s)) = coeffFrakA u ℓ γ := by
    ext s; rw [coeffFrakA_def]
  rw [← hev]
  exact (hasDerivAt_partialX_comp_graph hu hℓ).fun_sub
    (hasDerivAt_coeffFrakA_tail ((hu.of_le one_le_two).differentiableAt one_ne_zero) hℓ hℓ' hγ)

/-- Exact Appendix B identity (`appendixCauchy2.tex:11–12`, **PLUS** sign):
when `-Δu = 0` at `(x, ℓ x)` and `u, ℓ, γ, dl` are smooth at `x`,
`shapeImpedanceSec2G u ℓ γ dl x = deriv (dl * coeffFrakA u ℓ γ) x + dl x * coeffFrakB u ℓ γ x`. -/
theorem shapeImpedanceSec2G_eq_add {u : ℝ × ℝ → ℝ} {ℓ γ dl : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, ℓ x)) (hlap : planarLaplacian u (x, ℓ x) = 0)
    (hℓ : ContDiffAt ℝ 2 ℓ x) (hγ : DifferentiableAt ℝ γ x) (hdl : DifferentiableAt ℝ dl x) :
    shapeImpedanceSec2G u ℓ γ dl x =
      deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) x + dl x * coeffFrakB u ℓ γ x := by
  have hℓ1 : HasDerivAt ℓ (deriv ℓ x) x :=
    ((hℓ.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hℓ2 := hasDerivAt_deriv_of_contDiffAt hℓ
  have hA := hasDerivAt_coeffFrakA hu hℓ1 hℓ2 hγ.hasDerivAt
  have hQ := hasDerivAt_coeffFrakA_tail ((hu.of_le one_le_two).differentiableAt one_ne_zero)
    hℓ1 hℓ2 hγ.hasDerivAt
  have hPX := hasDerivAt_partialX_comp_graph hu hℓ1
  have hprod : deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) x =
      deriv dl x * coeffFrakA u ℓ γ x + dl x * deriv (coeffFrakA u ℓ γ) x :=
    deriv_fun_mul hdl hA.differentiableAt
  have hA_deriv : deriv (coeffFrakA u ℓ γ) x =
      deriv (fun s ↦ partialX u (s, ℓ s)) x -
        deriv (fun s ↦ deriv ℓ s / arclengthFactor ℓ s * γ s * u (s, ℓ s)) x := by
    rw [hA.deriv, hPX.deriv, hQ.deriv]
  have hyy : partialYY u (x, ℓ x) = -partialXX u (x, ℓ x) := by
    rw [planarLaplacian_def] at hlap; linarith
  rw [hprod, hA_deriv, coeffFrakB_def, shapeImpedanceSec2G_def, coeffFrakA_def, hyy, hPX.deriv]
  ring

/-- Appendix B identity `eqn:alpha` (`appendixCauchy2.tex:19–22`): under `(I)`,
`coeffFrakA u ℓ γ x = graphTangentialDeriv u ℓ x / (1 + deriv ℓ x ^ 2)`. -/
theorem coeffFrakA_eq_tangential_of_impedance {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x : ℝ}
    (hI : impedanceTraceSec2 u ℓ γ x = 0) :
    coeffFrakA u ℓ γ x = graphTangentialDeriv u ℓ x / (1 + deriv ℓ x ^ 2) := by
  rw [impedanceTraceSec2_def, graphNormalDeriv_def] at hI
  have harc_pos : 0 < arclengthFactor ℓ x := arclengthFactor_pos ℓ x
  have harc_sq : arclengthFactor ℓ x ^ 2 = 1 + deriv ℓ x ^ 2 := by
    rw [arclengthFactor_def, Real.sq_sqrt (by positivity)]
  have hden : (1 : ℝ) + deriv ℓ x ^ 2 ≠ 0 := by positivity
  have hγu : γ x * u (x, ℓ x) =
      -(partialY u (x, ℓ x) - deriv ℓ x * partialX u (x, ℓ x)) / arclengthFactor ℓ x :=
    eq_div_of_mul_eq harc_pos.ne' (by linarith)
  rw [coeffFrakA_def, graphTangentialDeriv_def,
    show deriv ℓ x / arclengthFactor ℓ x * γ x * u (x, ℓ x) =
      (deriv ℓ x / arclengthFactor ℓ x) * (γ x * u (x, ℓ x)) by ring, hγu]
  field_simp [harc_pos.ne', hden]
  rw [harc_sq]
  ring

/-- Appendix B identity `eqn:alpha` (`appendixCauchy2.tex:23–28`): under `(I)`, `coeffFrakA` agrees
with `(d/dx u(x, ℓ x)) / (1 + ℓ'(x)^2)` and with the piecewise formula (`ℓ' = 0` vs `ℓ' ≠ 0`). -/
theorem coeffFrakA_eq_piecewise_of_impedance {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x : ℝ}
    (hI : impedanceTraceSec2 u ℓ γ x = 0)
    (hu : DifferentiableAt ℝ u (x, ℓ x)) (hℓ : DifferentiableAt ℝ ℓ x) :
    coeffFrakA u ℓ γ x = deriv (fun s ↦ u (s, ℓ s)) x / (1 + deriv ℓ x ^ 2) ∧
    coeffFrakA u ℓ γ x = if deriv ℓ x = 0 then partialX u (x, ℓ x)
      else (γ x / arclengthFactor ℓ x * u (x, ℓ x) + partialY u (x, ℓ x)) / deriv ℓ x := by
  have htan := coeffFrakA_eq_tangential_of_impedance hI
  have hcomp : deriv (fun s ↦ u (s, ℓ s)) x = graphTangentialDeriv u ℓ x := by
    rw [graphTangentialDeriv_def]
    exact (hasDerivAt_u_comp_graph hu hℓ.hasDerivAt).deriv
  refine ⟨by rw [htan, hcomp], ?_⟩
  split_ifs with h0
  · rw [coeffFrakA_def, h0, zero_div, zero_mul, zero_mul, sub_zero]
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def] at hI
    have harc_pos : 0 < arclengthFactor ℓ x := arclengthFactor_pos ℓ x
    have harc_sq : arclengthFactor ℓ x ^ 2 = 1 + deriv ℓ x ^ 2 := by
      rw [arclengthFactor_def, Real.sq_sqrt (by positivity)]
    have hux : partialX u (x, ℓ x) =
        (arclengthFactor ℓ x * γ x * u (x, ℓ x) + partialY u (x, ℓ x)) / deriv ℓ x :=
      eq_div_of_mul_eq h0 (by linarith)
    rw [coeffFrakA_def, hux]
    field_simp [h0, harc_pos.ne']
    have hsq : arclengthFactor ℓ x * arclengthFactor ℓ x = 1 + deriv ℓ x ^ 2 := by
      rw [← sq, harc_sq]
    linear_combination (γ x * u (x, ℓ x)) * hsq

/-- Appendix B identity for `u_x` when `ℓ'(x) ≠ 0` (`appendixCauchy2.tex:34–35`). -/
theorem partialX_eq_of_impedance {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x : ℝ}
    (hI : impedanceTraceSec2 u ℓ γ x = 0) (hℓ0 : deriv ℓ x ≠ 0) :
    partialX u (x, ℓ x) =
      (arclengthFactor ℓ x * γ x * u (x, ℓ x) + partialY u (x, ℓ x)) / deriv ℓ x := by
  rw [impedanceTraceSec2_def, graphNormalDeriv_def] at hI
  exact eq_div_of_mul_eq hℓ0 (by linarith)

/-- Appendix B chain-rule expansion `eqn:beta` (`appendixCauchy2.tex:41–47`): under `(I)`,
`coeffFrakB u ℓ γ x = (ℓ''/(1+ℓ'^2)^(3/2) * γ + ℓ'/√(1+ℓ'^2) * γ' + γ^2) * u(x, ℓ(x))`. -/
theorem coeffFrakB_eq_expansion_of_impedance {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ} {x : ℝ}
    (hI : impedanceTraceSec2 u ℓ γ x = 0)
    (hu : DifferentiableAt ℝ u (x, ℓ x)) (hℓ : ContDiffAt ℝ 2 ℓ x) (hγ : DifferentiableAt ℝ γ x) :
    coeffFrakB u ℓ γ x =
      (deriv (deriv ℓ) x / (1 + deriv ℓ x ^ 2) ^ ((3 : ℝ) / 2) * γ x +
        deriv ℓ x / arclengthFactor ℓ x * deriv γ x + γ x ^ 2) * u (x, ℓ x) := by
  have hℓ1 : HasDerivAt ℓ (deriv ℓ x) x :=
    ((hℓ.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hQ := hasDerivAt_coeffFrakA_tail hu hℓ1 (hasDerivAt_deriv_of_contDiffAt hℓ) hγ.hasDerivAt
  rw [coeffFrakB_def, hQ.deriv]
  rw [impedanceTraceSec2_def, graphNormalDeriv_def] at hI
  have harc_pos : 0 < arclengthFactor ℓ x := arclengthFactor_pos ℓ x
  have harc_sq : arclengthFactor ℓ x ^ 2 = 1 + deriv ℓ x ^ 2 := by
    rw [arclengthFactor_def, Real.sq_sqrt (by positivity)]
  have hcomb : deriv ℓ x * partialX u (x, ℓ x) - partialY u (x, ℓ x) =
      arclengthFactor ℓ x * γ x * u (x, ℓ x) := by linarith
  have hmid : -arclengthFactor ℓ x * γ x * partialY u (x, ℓ x) +
      deriv ℓ x / arclengthFactor ℓ x * γ x *
        (partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x)) =
      γ x ^ 2 * u (x, ℓ x) := by
    calc
      -arclengthFactor ℓ x * γ x * partialY u (x, ℓ x) +
          deriv ℓ x / arclengthFactor ℓ x * γ x *
            (partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x))
        = (γ x / arclengthFactor ℓ x) *
            (-(arclengthFactor ℓ x ^ 2) * partialY u (x, ℓ x) +
              deriv ℓ x * partialX u (x, ℓ x) + deriv ℓ x ^ 2 * partialY u (x, ℓ x)) := by
          field_simp [harc_pos.ne']
          ring
      _ = (γ x / arclengthFactor ℓ x) *
            (deriv ℓ x * partialX u (x, ℓ x) - partialY u (x, ℓ x)) := by
          rw [harc_sq]; ring_nf
      _ = (γ x / arclengthFactor ℓ x) * (arclengthFactor ℓ x * γ x * u (x, ℓ x)) := by
          rw [hcomb]
      _ = γ x ^ 2 * u (x, ℓ x) := by
          field_simp [harc_pos.ne']
  linarith

/-- Integrating-factor solution of the linear first-order ODE `φ' + a φ = b` on `[x₀, x]`. -/
theorem ode_integrating_factor_add {a b φ : ℝ → ℝ} {x₀ x : ℝ} (hx : x₀ ≤ x)
    (ha : ContinuousOn a (Icc x₀ x)) (hb : ContinuousOn b (Icc x₀ x))
    (hφ : ContinuousOn φ (Icc x₀ x))
    (hode : ∀ t ∈ Ioo x₀ x, HasDerivAt φ (b t - a t * φ t) t) :
    φ x = Real.exp (-∫ s in x₀..x, a s) * φ x₀ +
      ∫ s in x₀..x, b s * Real.exp (-∫ t in s..x, a t) := by
  let I : ℝ → ℝ := fun t ↦ ∫ s in x₀..t, a s
  have hI_int : IntervalIntegrable a volume x₀ x := ha.intervalIntegrable_of_Icc hx
  have hI_cont : ContinuousOn I (Icc x₀ x) := by
    simpa [I, uIcc_of_le hx] using
      intervalIntegral.continuousOn_primitive_interval' hI_int left_mem_uIcc
  have hI_deriv : ∀ t ∈ Ioo x₀ x, HasDerivAt I (a t) t := fun t ht ↦ by
    have hsub : Icc x₀ t ⊆ Icc x₀ x := Icc_subset_Icc_right ht.2.le
    have hint_t : IntervalIntegrable a volume x₀ t :=
      (ha.mono hsub).intervalIntegrable_of_Icc ht.1.le
    have hsm : StronglyMeasurableAtFilter a (𝓝 t) volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs ↦ ha.continuousAt (Icc_mem_nhds hs.1 hs.2)) t ht
    exact intervalIntegral.integral_hasDerivAt_right hint_t hsm
      (ha.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hG_deriv : ∀ t ∈ Ioo x₀ x,
      HasDerivAt (fun s ↦ φ s * Real.exp (I s)) (b t * Real.exp (I t)) t := fun t ht ↦ by
    have hprod := (hode t ht).fun_mul (hI_deriv t ht).exp
    refine hprod.congr_deriv ?_
    ring
  have hG_cont : ContinuousOn (fun s ↦ φ s * Real.exp (I s)) (Icc x₀ x) :=
    hφ.mul (Real.continuous_exp.comp_continuousOn hI_cont)
  have hbE_cont : ContinuousOn (fun s ↦ b s * Real.exp (I s)) (Icc x₀ x) :=
    hb.mul (Real.continuous_exp.comp_continuousOn hI_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hG_cont hG_deriv
    (hbE_cont.intervalIntegrable_of_Icc hx)
  have hI0 : I x₀ = 0 := by simp [I]
  rw [hI0, Real.exp_zero, mul_one] at hftc
  have hmul : φ x = Real.exp (-I x) * (φ x₀ + ∫ s in x₀..x, b s * Real.exp (I s)) := by
    have h1 : φ x * Real.exp (I x) = φ x₀ + ∫ s in x₀..x, b s * Real.exp (I s) := by linarith
    calc
      φ x = (φ x * Real.exp (I x)) * Real.exp (-I x) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (-I x) * (φ x₀ + ∫ s in x₀..x, b s * Real.exp (I s)) := by
        rw [h1, mul_comm]
  have hint_const : ∫ s in x₀..x, Real.exp (-I x) * (b s * Real.exp (I s)) =
      Real.exp (-I x) * ∫ s in x₀..x, b s * Real.exp (I s) :=
    intervalIntegral.integral_const_mul _ _
  rw [hmul, mul_add, ← hint_const]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
  rw [uIoc_of_le hx] at hs
  have hadj : (∫ u in x₀..s, a u) + ∫ u in s..x, a u = ∫ u in x₀..x, a u :=
    intervalIntegral.integral_add_adjacent_intervals
      ((ha.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1.le)
      ((ha.mono (Icc_subset_Icc_left hs.1.le)).intervalIntegrable_of_Icc hs.2)
  have hexp : Real.exp (-I x) * Real.exp (I s) = Real.exp (-∫ t in s..x, a t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [I]
    linarith [hadj]
  calc
    Real.exp (-I x) * (b s * Real.exp (I s))
      = b s * (Real.exp (-I x) * Real.exp (I s)) := by ring
    _ = b s * Real.exp (-∫ t in s..x, a t) := by rw [hexp]

/-- Repaired `(I)` Newton integrating-factor solution (`+ dl` and `exp (-∫ a)`, correcting the
outer sign and `φ' - a φ` sign in `fracCauchy.tex:690–697` and `appendixCauchy2.tex:13,62,73`). -/
theorem newtonStepImpedance_integrating_factor {u z : ℝ × ℝ → ℝ} {ℓ γ dl : ℝ → ℝ}
    {x₀ x : ℝ} (hx : x₀ ≤ x)
    (hu : ∀ t ∈ Ioo x₀ x, ContDiffAt ℝ 2 u (t, ℓ t))
    (hlap : ∀ t ∈ Ioo x₀ x, planarLaplacian u (t, ℓ t) = 0)
    (hℓ : ∀ t ∈ Ioo x₀ x, ContDiffAt ℝ 2 ℓ t)
    (hγ : ∀ t ∈ Ioo x₀ x, DifferentiableAt ℝ γ t)
    (hdl : ∀ t ∈ Ioo x₀ x, DifferentiableAt ℝ dl t)
    (hA_cont : ContinuousOn (coeffFrakA u ℓ γ) (Icc x₀ x))
    (hB_cont : ContinuousOn (coeffFrakB u ℓ γ) (Icc x₀ x))
    (hb_cont : ContinuousOn (impedanceTraceSec2 z ℓ γ) (Icc x₀ x))
    (hdl_cont : ContinuousOn dl (Icc x₀ x))
    (hA_ne : ∀ t ∈ Icc x₀ x, coeffFrakA u ℓ γ t ≠ 0)
    (hI_step : ∀ t ∈ Ioo x₀ x, impedanceTraceSec2 z ℓ γ t = shapeImpedanceSec2G u ℓ γ dl t) :
    ℓ x + dl x = ℓ x + (1 / coeffFrakA u ℓ γ x) *
      (Real.exp (-∫ s in x₀..x, coeffFrakB u ℓ γ s / coeffFrakA u ℓ γ s) *
          (dl x₀ * coeffFrakA u ℓ γ x₀) +
        ∫ s in x₀..x, impedanceTraceSec2 z ℓ γ s *
          Real.exp (-∫ t in s..x, coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t)) := by
  let a : ℝ → ℝ := fun t ↦ coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t
  let b : ℝ → ℝ := fun t ↦ impedanceTraceSec2 z ℓ γ t
  let φ : ℝ → ℝ := fun t ↦ dl t * coeffFrakA u ℓ γ t
  have ha_cont : ContinuousOn a (Icc x₀ x) := hB_cont.div hA_cont hA_ne
  have hφ_cont : ContinuousOn φ (Icc x₀ x) := hdl_cont.mul hA_cont
  have hode : ∀ t ∈ Ioo x₀ x, HasDerivAt φ (b t - a t * φ t) t := fun t ht ↦ by
    have hℓt := hℓ t ht
    have hℓ1 : HasDerivAt ℓ (deriv ℓ t) t :=
      ((hℓt.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
    have hA_d := hasDerivAt_coeffFrakA (hu t ht) hℓ1 (hasDerivAt_deriv_of_contDiffAt hℓt)
      (hγ t ht).hasDerivAt
    have hprod := (hdl t ht).hasDerivAt.fun_mul hA_d.differentiableAt.hasDerivAt
    have hG := shapeImpedanceSec2G_eq_add (hu t ht) (hlap t ht) hℓt (hγ t ht) (hdl t ht)
    have hAt : coeffFrakA u ℓ γ t ≠ 0 := hA_ne t (Ioo_subset_Icc_self ht)
    have heq_rhs : deriv dl t * coeffFrakA u ℓ γ t + dl t * deriv (coeffFrakA u ℓ γ) t =
        b t - a t * φ t := by
      dsimp [a, b, φ]
      rw [show coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t * (dl t * coeffFrakA u ℓ γ t) =
        dl t * coeffFrakB u ℓ γ t by field_simp [hAt]]
      have hbt : impedanceTraceSec2 z ℓ γ t =
          deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t + dl t * coeffFrakB u ℓ γ t :=
        (hI_step t ht).trans hG
      rw [hprod.deriv] at hbt
      linarith
    exact hprod.congr_deriv heq_rhs
  have hsol := ode_integrating_factor_add hx ha_cont hb_cont hφ_cont hode
  have hAx : coeffFrakA u ℓ γ x ≠ 0 := hA_ne x (right_mem_Icc.mpr hx)
  congr 1
  dsimp [φ, a, b] at hsol
  rw [← hsol, one_div, mul_comm (dl x), ← mul_assoc, inv_mul_cancel₀ hAx, one_mul]

end Papers.arxiv_2309_13617
