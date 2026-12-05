module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18308.AnnulusSturmLiouvilleCore

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Analysis.PDE.Spectrum.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Order.Northcott.Enumeration

/-!
# Regular Sturm–Liouville Spectral Theorems on the Annulus

Full regular Sturm–Liouville spectral theorems for separated and `SL(2, ℝ)` coupled boundary
conditions on `(R₁, R₂)` (`0 < R₁ < R₂`) from Section 3 of Yongqian Han (`arXiv:2311.18308v1`)
under standard Lean axioms, proving existence of a monotone sequence of real eigenvalues
`μ j → ∞` and smooth orthonormal eigenfunctions `V j` in `L²((R₁, R₂), r dr)`.

## Main declarations

* `Papers.arxiv_2311_18308.exists_sturmLiouville_spectrum_of_boundaryData`: variational spectral
  theorem for general symmetric boundary forms on `Vsub ⊆ H¹((log R₁, log R₂))`.
* `Papers.arxiv_2311_18308.exists_sturmLiouville_spectrum_separated`: full spectral theorem for
  separated boundary conditions.
* `Papers.arxiv_2311_18308.exists_sturmLiouville_spectrum_coupled`: full spectral theorem for
  coupled `SL(2, ℝ)` boundary conditions.

## Source correspondence

* Section 3 of `main.tex` (`arXiv:2311.18308v1`, lines 459–489).

## Formalization Notes

* For general separated or coupled `SL(2, ℝ)` boundary conditions, Sturm–Liouville eigenvalues
  satisfy `μ 0 ≤ μ 1 ≤ ⋯ → +∞` in `ℝ` rather than strict positivity `0 < μ 0`; see Section `3b` of
  `README.md#formalization-notes` and the counterexamples in `AnnulusDirichletSpectrum`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Real Topology

namespace Papers.arxiv_2311_18308

private theorem intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ t in a..b, f t = ∫ t in Set.Ioo a b, f t := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-! ### 1. Coercive Shifted Bilinear Form and Eigenbasis in Logarithmic Coordinates -/

private def slBilinearForm {E G₁ G₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (gradSub : E →L[ℝ] G₁) (trSub : E →L[ℝ] ℝ × ℝ) (J : E →L[ℝ] G₂)
    (cAA cAB cBB M C : ℝ)
    (hbound : ∀ u v : E,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤ C * ‖u‖ * ‖v‖) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
              cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
              cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by
            rw [gradSub.map_add, trSub.map_add, J.map_add, inner_add_right, inner_add_right,
              Prod.fst_add, Prod.snd_add]
            ring
          map_smul' := fun r v ↦ by
            rw [gradSub.map_smul, trSub.map_smul, J.map_smul, inner_smul_right, inner_smul_right,
              Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            simp only [RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [gradSub.map_add, trSub.map_add, J.map_add, inner_add_left, inner_add_left,
          Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [gradSub.map_smul, trSub.map_smul, J.map_smul, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring }
    C hbound

private theorem slBilinearForm_apply {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (gradSub : E →L[ℝ] G₁) (trSub : E →L[ℝ] ℝ × ℝ) (J : E →L[ℝ] G₂)
    (cAA cAB cBB M C : ℝ)
    (hbound : ∀ u v : E,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤ C * ‖u‖ * ‖v‖)
    (u v : E) :
    slBilinearForm gradSub trSub J cAA cAB cBB M C hbound u v =
      ⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ := rfl

private theorem slBilinearForm_symm {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (gradSub : E →L[ℝ] G₁) (trSub : E →L[ℝ] ℝ × ℝ) (J : E →L[ℝ] G₂)
    (cAA cAB cBB M C : ℝ)
    (hbound : ∀ u v : E,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤ C * ‖u‖ * ‖v‖)
    (u v : E) :
    slBilinearForm gradSub trSub J cAA cAB cBB M C hbound u v =
      slBilinearForm gradSub trSub J cAA cAB cBB M C hbound v u := by
  rw [slBilinearForm_apply, slBilinearForm_apply,
    real_inner_comm (J u) (J v), real_inner_comm (gradSub u) (gradSub v)]
  ring

private theorem isCoercive_slBilinearForm_of {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (gradSub : E →L[ℝ] G₁) (trSub : E →L[ℝ] ℝ × ℝ) (J : E →L[ℝ] G₂)
    (cAA cAB cBB M C : ℝ)
    (hbound : ∀ u v : E,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤ C * ‖u‖ * ‖v‖)
    (hcoer : ∀ v : E, (1 / 2) * ‖v‖ * ‖v‖ ≤
      ⟪gradSub v, gradSub v⟫_ℝ + cAA * (trSub v).1 * (trSub v).1 +
        cAB * ((trSub v).1 * (trSub v).2 + (trSub v).2 * (trSub v).1) +
        cBB * (trSub v).2 * (trSub v).2 + M * ⟪J v, J v⟫_ℝ) :
    IsCoercive (slBilinearForm gradSub trSub J cAA cAB cBB M C hbound) :=
  ⟨1 / 2, by norm_num, fun v ↦ by
    rw [slBilinearForm_apply]
    exact hcoer v⟩

private theorem slBilinearForm_bound {E G₁ G₂ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℝ G₂]
    (cAA cAB cBB : ℝ) {M : ℝ} (hM : 0 < M)
    (gradSub : E →L[ℝ] G₁) (trSub : E →L[ℝ] ℝ × ℝ) (J : E →L[ℝ] G₂)
    (hgrad_le : ∀ w : E, ‖gradSub w‖ ≤ ‖w‖) :
    ∀ u v : E,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤
        (1 + (|cAA| + 2 * |cAB| + |cBB|) * ‖trSub‖ ^ 2 + M * ‖J‖ ^ 2) * ‖u‖ * ‖v‖ := by
  intro u v
  set Ctr := ‖trSub‖
  set CJ := ‖J‖
  have htr1 : ∀ w : E, |(trSub w).1| ≤ Ctr * ‖w‖ := fun w ↦
    (le_max_left _ _).trans (trSub.le_opNorm w)
  have htr2 : ∀ w : E, |(trSub w).2| ≤ Ctr * ‖w‖ := fun w ↦
    (le_max_right _ _).trans (trSub.le_opNorm w)
  have hg : |⟪gradSub u, gradSub v⟫_ℝ| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hgrad_le u) (hgrad_le v) (norm_nonneg _) (norm_nonneg _))
  have hAA : |cAA * (trSub u).1 * (trSub v).1| ≤ |cAA| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_mul]
    calc |cAA| * |(trSub u).1| * |(trSub v).1|
        ≤ |cAA| * (Ctr * ‖u‖) * (Ctr * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (htr1 u) (abs_nonneg _)) (htr1 v)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = |cAA| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by ring
  have hAB : |cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1)| ≤
      2 * |cAB| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    have h12 : |(trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1| ≤
        2 * Ctr ^ 2 * ‖u‖ * ‖v‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have p1 := mul_le_mul (htr1 u) (htr2 v) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have p2 := mul_le_mul (htr2 u) (htr1 v) (abs_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      calc |(trSub u).1| * |(trSub v).2| + |(trSub u).2| * |(trSub v).1|
          ≤ Ctr * ‖u‖ * (Ctr * ‖v‖) + Ctr * ‖u‖ * (Ctr * ‖v‖) := add_le_add p1 p2
        _ = 2 * Ctr ^ 2 * ‖u‖ * ‖v‖ := by ring
    calc |cAB| * |(trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1|
        ≤ |cAB| * (2 * Ctr ^ 2 * ‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left h12 (abs_nonneg _)
      _ = 2 * |cAB| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by ring
  have hBB : |cBB * (trSub u).2 * (trSub v).2| ≤ |cBB| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_mul]
    calc |cBB| * |(trSub u).2| * |(trSub v).2|
        ≤ |cBB| * (Ctr * ‖u‖) * (Ctr * ‖v‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (htr2 u) (abs_nonneg _)) (htr2 v)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = |cBB| * Ctr ^ 2 * ‖u‖ * ‖v‖ := by ring
  have hJ : |M * ⟪J u, J v⟫_ℝ| ≤ M * CJ ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul, abs_of_pos hM]
    have h1 := (abs_real_inner_le_norm (J u) (J v)).trans
      (mul_le_mul (J.le_opNorm u) (J.le_opNorm v) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    calc M * |⟪J u, J v⟫_ℝ| ≤ M * (CJ * ‖u‖ * (CJ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left h1 hM.le
      _ = M * CJ ^ 2 * ‖u‖ * ‖v‖ := by ring
  have htri : |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
      cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
      cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ| ≤
      |⟪gradSub u, gradSub v⟫_ℝ| + |cAA * (trSub u).1 * (trSub v).1| +
      |cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1)| +
      |cBB * (trSub u).2 * (trSub v).2| + |M * ⟪J u, J v⟫_ℝ| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  calc _ ≤ ‖u‖ * ‖v‖ + |cAA| * Ctr ^ 2 * ‖u‖ * ‖v‖ + 2 * |cAB| * Ctr ^ 2 * ‖u‖ * ‖v‖ +
        |cBB| * Ctr ^ 2 * ‖u‖ * ‖v‖ + M * CJ ^ 2 * ‖u‖ * ‖v‖ :=
        htri.trans (add_le_add (add_le_add (add_le_add (add_le_add hg hAA) hAB) hBB) hJ)
    _ = (1 + (|cAA| + 2 * |cAB| + |cBB|) * Ctr ^ 2 + M * CJ ^ 2) * ‖u‖ * ‖v‖ := by ring

private def slWeight (a b cAA cAB cBB : ℝ) : ℝ :=
  let C0 : ℝ := |cAA| + 2 * |cAB| + |cBB| + 1
  let ε : ℝ := (4 * C0)⁻¹
  let K1 : ℝ := 2 * C0 * ((b - a)⁻¹ + ε⁻¹)
  max 1 (Real.exp (-2 * a) * (K1 + 1 / 2))

private theorem isCoercive_slBilinearForm {a b : ℝ} (hab : a < b)
    (cAA cAB cBB : ℝ) (u : SLH1Interval a b) :
    (1 / 2) * ‖u‖ * ‖u‖ ≤
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ +
        cAA * (TauCeti.W1p.intervalTraceL hab u).1 *
          (TauCeti.W1p.intervalTraceL hab u).1 +
        cAB * ((TauCeti.W1p.intervalTraceL hab u).1 *
            (TauCeti.W1p.intervalTraceL hab u).2 +
          (TauCeti.W1p.intervalTraceL hab u).2 *
            (TauCeti.W1p.intervalTraceL hab u).1) +
        cBB * (TauCeti.W1p.intervalTraceL hab u).2 *
          (TauCeti.W1p.intervalTraceL hab u).2 +
        slWeight a b cAA cAB cBB *
          ⟪toSLWeightedL2 a b (TauCeti.W1p.value u),
            toSLWeightedL2 a b (TauCeti.W1p.value u)⟫_ℝ := by
  let C0 : ℝ := |cAA| + 2 * |cAB| + |cBB| + 1
  let ε : ℝ := (4 * C0)⁻¹
  let K1 : ℝ := 2 * C0 * ((b - a)⁻¹ + ε⁻¹)
  let M : ℝ := slWeight a b cAA cAB cBB
  have hC0 : 0 < C0 := by positivity
  have hε : 0 < ε := by positivity
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hgrad_sq : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ =
      ∫ s in a..b, TauCeti.W1p.gradient u s ^ 2 := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral_eq_setIntegral_Ioo hab]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hval_sq : ‖TauCeti.W1p.value u‖ ^ 2 = ∫ s in a..b, TauCeti.W1p.value u s ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, intervalIntegral_eq_setIntegral_Ioo hab]
    rfl
  have hgrad_norm : ‖TauCeti.W1p.gradient u‖ ^ 2 =
      ∫ s in a..b, TauCeti.W1p.gradient u s ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      intervalIntegral_eq_setIntegral_Ioo hab]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rfl
  have ha_sq := intervalRepresentativeL_sq_le hab u ⟨a, left_mem_Icc.2 hab.le⟩ hε
  have hb_sq := intervalRepresentativeL_sq_le hab u ⟨b, right_mem_Icc.2 hab.le⟩ hε
  rw [← hgrad_norm, ← hval_sq] at ha_sq hb_sq
  have htr1 : (TauCeti.W1p.intervalTraceL hab u).1 =
      TauCeti.W1p.intervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    rw [TauCeti.W1p.intervalTraceL_apply]
  have htr2 : (TauCeti.W1p.intervalTraceL hab u).2 =
      TauCeti.W1p.intervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    rw [TauCeti.W1p.intervalTraceL_apply]
  set xA := (TauCeti.W1p.intervalTraceL hab u).1
  set xB := (TauCeti.W1p.intervalTraceL hab u).2
  have hbdy_bound : -(C0 * (xA ^ 2 + xB ^ 2)) ≤
      cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB := by
    have h1 : |cAA * xA * xA| ≤ |cAA| * xA ^ 2 := by
      rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs]
    have h2 : |cAB * (xA * xB + xB * xA)| ≤ |cAB| * (xA ^ 2 + xB ^ 2) := by
      have h2ab : |xA * xB + xB * xA| ≤ xA ^ 2 + xB ^ 2 := by
        have hsq : 0 ≤ (|xA| - |xB|) ^ 2 := sq_nonneg _
        rw [show xA * xB + xB * xA = 2 * (xA * xB) by ring, abs_mul, Nat.abs_ofNat, abs_mul]
        linarith [sub_sq |xA| |xB|, sq_abs xA, sq_abs xB]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h2ab (abs_nonneg _)
    have h3 : |cBB * xB * xB| ≤ |cBB| * xB ^ 2 := by
      rw [abs_mul, abs_mul, mul_assoc, ← sq, sq_abs]
    have hsum_abs : |cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB| ≤
        C0 * (xA ^ 2 + xB ^ 2) := by
      have htri : |cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB| ≤
          |cAA * xA * xA| + |cAB * (xA * xB + xB * xA)| + |cBB * xB * xB| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hquad : |cAA| * xA ^ 2 + |cAB| * (xA ^ 2 + xB ^ 2) + |cBB| * xB ^ 2 ≤
          C0 * (xA ^ 2 + xB ^ 2) := by
        have h10 : 0 ≤ xA ^ 2 := sq_nonneg _
        have h20 : 0 ≤ xB ^ 2 := sq_nonneg _
        calc |cAA| * xA ^ 2 + |cAB| * (xA ^ 2 + xB ^ 2) + |cBB| * xB ^ 2
            ≤ |cAA| * (xA ^ 2 + xB ^ 2) + |cAB| * (xA ^ 2 + xB ^ 2) +
                |cBB| * (xA ^ 2 + xB ^ 2) := by
              gcongr
              · exact le_add_of_nonneg_right h20
              · exact le_add_of_nonneg_left h10
          _ = (|cAA| + |cAB| + |cBB|) * (xA ^ 2 + xB ^ 2) := by ring
          _ ≤ C0 * (xA ^ 2 + xB ^ 2) := by
              gcongr
              dsimp only [C0]
              linarith [abs_nonneg cAB]
      exact (htri.trans (add_le_add (add_le_add h1 h2) h3)).trans hquad
    exact neg_le_of_abs_le hsum_abs
  have htrace_sum : C0 * (xA ^ 2 + xB ^ 2) ≤
      (1 / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 + K1 * ‖TauCeti.W1p.value u‖ ^ 2 := by
    have hC0ε : 2 * C0 * ε = 1 / 2 := by dsimp only [ε]; field_simp; ring
    have hxA_sq : xA ^ 2 ≤ ε * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value u‖ ^ 2 := by
      have hx := ha_sq
      rw [← htr1] at hx
      exact hx
    have hxB_sq : xB ^ 2 ≤ ε * ‖TauCeti.W1p.gradient u‖ ^ 2 +
        ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value u‖ ^ 2 := by
      have hx := hb_sq
      rw [← htr2] at hx
      exact hx
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hxA_sq hxB_sq) hC0.le
    calc
      C0 * (xA ^ 2 + xB ^ 2)
          ≤ C0 * ((ε * ‖TauCeti.W1p.gradient u‖ ^ 2 +
              ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value u‖ ^ 2) +
              (ε * ‖TauCeti.W1p.gradient u‖ ^ 2 +
              ((b - a)⁻¹ + ε⁻¹) * ‖TauCeti.W1p.value u‖ ^ 2)) := hmul
      _ = (2 * C0 * ε) * ‖TauCeti.W1p.gradient u‖ ^ 2 +
            K1 * ‖TauCeti.W1p.value u‖ ^ 2 := by dsimp only [K1]; ring
      _ = (1 / 2) * ‖TauCeti.W1p.gradient u‖ ^ 2 +
            K1 * ‖TauCeti.W1p.value u‖ ^ 2 := by rw [hC0ε]
  have hJ_inner : ⟪toSLWeightedL2 a b (TauCeti.W1p.value u),
        toSLWeightedL2 a b (TauCeti.W1p.value u)⟫_ℝ =
      ∫ t in a..b, Real.exp (2 * t) * TauCeti.W1p.value u t ^ 2 := by
    simpa [sq, mul_assoc] using inner_toSLWeightedL2 hab
      (TauCeti.W1p.value u) (TauCeti.W1p.value u)
  have hJ_lb : Real.exp (2 * a) * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      ⟪toSLWeightedL2 a b (TauCeti.W1p.value u),
        toSLWeightedL2 a b (TauCeti.W1p.value u)⟫_ℝ := by
    rw [hJ_inner, hval_sq, ← intervalIntegral.integral_const_mul,
      intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
    have hint1 : IntegrableOn (fun t ↦ Real.exp (2 * a) * TauCeti.W1p.value u t ^ 2)
        (Set.Ioo a b) :=
      (Lp.memLp (TauCeti.W1p.value u)).integrable_sq.const_mul _
    have hint2 : IntegrableOn (fun t ↦ Real.exp (2 * t) * TauCeti.W1p.value u t ^ 2)
        (Set.Ioo a b) := by
      refine (Lp.memLp (TauCeti.W1p.value u)).integrable_sq.bdd_mul
        (c := Real.exp (2 * b)) (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith [ht.2])
    exact setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun t ht ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [ht.1])) (sq_nonneg _)
  have hM_lb : (K1 + 1 / 2) * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      M * ⟪toSLWeightedL2 a b (TauCeti.W1p.value u),
        toSLWeightedL2 a b (TauCeti.W1p.value u)⟫_ℝ := by
    have hM1 : Real.exp (-2 * a) * (K1 + 1 / 2) ≤ M := le_max_right _ _
    have h1 : (K1 + 1 / 2) * ‖TauCeti.W1p.value u‖ ^ 2 =
        (Real.exp (-2 * a) * (K1 + 1 / 2)) *
          (Real.exp (2 * a) * ‖TauCeti.W1p.value u‖ ^ 2) := by
      have hex : Real.exp (-2 * a) * Real.exp (2 * a) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc (K1 + 1 / 2) * ‖TauCeti.W1p.value u‖ ^ 2
          = 1 * ((K1 + 1 / 2) * ‖TauCeti.W1p.value u‖ ^ 2) := (one_mul _).symm
        _ = (Real.exp (-2 * a) * Real.exp (2 * a)) *
              ((K1 + 1 / 2) * ‖TauCeti.W1p.value u‖ ^ 2) := by rw [hex]
        _ = (Real.exp (-2 * a) * (K1 + 1 / 2)) *
              (Real.exp (2 * a) * ‖TauCeti.W1p.value u‖ ^ 2) := by ring
    rw [h1]
    exact mul_le_mul hM1 hJ_lb (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hM.le
  have hnorm_v := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  set G2 : ℝ := ‖TauCeti.W1p.gradient u‖ ^ 2
  set V2 : ℝ := ‖TauCeti.W1p.value u‖ ^ 2
  set J2 : ℝ := ⟪toSLWeightedL2 a b (TauCeti.W1p.value u),
    toSLWeightedL2 a b (TauCeti.W1p.value u)⟫_ℝ
  have hstep1 :
      G2 - ((1 / 2 : ℝ) * G2 + K1 * V2) + (K1 + 1 / 2) * V2 ≤
        G2 - C0 * (xA ^ 2 + xB ^ 2) + M * J2 :=
    add_le_add (sub_le_sub_left htrace_sum G2) hM_lb
  have hstep2 :
      G2 - C0 * (xA ^ 2 + xB ^ 2) + M * J2 ≤
        G2 + (cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB) + M * J2 := by
    linarith
  have hlhs :
      (1 / 2 : ℝ) * ‖u‖ * ‖u‖ =
        G2 - ((1 / 2 : ℝ) * G2 + K1 * V2) + (K1 + 1 / 2) * V2 := by
    rw [show (1 / 2 : ℝ) * ‖u‖ * ‖u‖ = (1 / 2 : ℝ) * ‖u‖ ^ 2 by ring, hnorm_v]
    dsimp only [G2, V2]
    ring
  have hrhs :
      G2 + (cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB) + M * J2 =
        ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ +
          cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB + M * J2 := by
    rw [hgrad_norm, hgrad_sq]
    ring
  change (1 / 2 : ℝ) * ‖u‖ * ‖u‖ ≤
    ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient u⟫_ℝ +
      cAA * xA * xA + cAB * (xA * xB + xB * xA) + cBB * xB * xB + M * J2
  rw [hlhs, ← hrhs]
  exact hstep1.trans hstep2

private lemma sl_form_congr_eq {g g' u1 u2 v1 v2 j j' cAA cAB cBB M : ℝ}
    (hg : g = g') (h1 : u1 = v1) (h2 : u2 = v2) (hj : j = j') :
    g + cAA * u1 * u1 + cAB * (u1 * u2 + u2 * u1) + cBB * u2 * u2 + M * j =
      g' + cAA * v1 * v1 + cAB * (v1 * v2 + v2 * v1) + cBB * v2 * v2 + M * j' := by
  subst hg h1 h2 hj
  rfl

private lemma sl_eig_transport {g u1 u2 v1 v2 J g' u1' u2' v1' v2' J' cAA cAB cBB M κ : ℝ}
    (hg : g = g') (hu1 : u1 = u1') (hu2 : u2 = u2') (hv1 : v1 = v1') (hv2 : v2 = v2')
    (hJ : J = J') (hBM : g' + cAA * u1' * v1' + cAB * (u1' * v2' + u2' * v1') +
      cBB * u2' * v2' + M * J' = κ * J') :
    g + cAA * u1 * v1 + cAB * (u1 * v2 + u2 * v1) + cBB * u2 * v2 = (κ - M) * J := by
  subst hg hu1 hu2 hv1 hv2 hJ
  linarith

private theorem slBilinearForm_coercive_sub {a b : ℝ} (hab : a < b)
    (Vsub : ClosedSubmodule ℝ (SLH1Interval a b)) (cAA cAB cBB CBM : ℝ)
    (gradSub : Vsub →L[ℝ] SLL2Interval a b) (trSub : Vsub →L[ℝ] ℝ × ℝ)
    (J : Vsub →L[ℝ] SLL2Weighted a b)
    (hgrad_apply : ∀ w : Vsub, gradSub w = TauCeti.W1p.gradient (w : SLH1Interval a b))
    (htr_apply : ∀ w : Vsub, trSub w = TauCeti.W1p.intervalTraceL hab (w : SLH1Interval a b))
    (hJ_apply : ∀ w : Vsub, J w = toSLWeightedL2 a b (TauCeti.W1p.value (w : SLH1Interval a b)))
    (hbound : ∀ u v : Vsub,
      |⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + slWeight a b cAA cAB cBB * ⟪J u, J v⟫_ℝ| ≤
        CBM * ‖u‖ * ‖v‖) :
    IsCoercive
      (slBilinearForm gradSub trSub J cAA cAB cBB (slWeight a b cAA cAB cBB) CBM hbound) :=
  isCoercive_slBilinearForm_of gradSub trSub J cAA cAB cBB (slWeight a b cAA cAB cBB) CBM
    hbound fun v ↦ by
      have hnv : (1 / 2 : ℝ) * ‖v‖ * ‖v‖ =
          (1 / 2 : ℝ) * ‖(v : SLH1Interval a b)‖ * ‖(v : SLH1Interval a b)‖ := rfl
      have hgg : ⟪TauCeti.W1p.gradient (v : SLH1Interval a b),
            TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ = ⟪gradSub v, gradSub v⟫_ℝ := by
        rw [hgrad_apply v]
      have htv1 : (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 = (trSub v).1 :=
        (congrArg Prod.fst (htr_apply v)).symm
      have htv2 : (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 = (trSub v).2 :=
        (congrArg Prod.snd (htr_apply v)).symm
      have hJJ : ⟪toSLWeightedL2 a b (TauCeti.W1p.value (v : SLH1Interval a b)),
            toSLWeightedL2 a b (TauCeti.W1p.value (v : SLH1Interval a b))⟫_ℝ = ⟪J v, J v⟫_ℝ := by
        rw [hJ_apply v]
      exact (le_of_eq_of_le hnv
        (isCoercive_slBilinearForm hab cAA cAB cBB (v : SLH1Interval a b))).trans_eq
        (sl_form_congr_eq hgg htv1 htv2 hJJ)

private theorem exists_coercive_sl_eigenbasis_of_ops {a b : ℝ} (hab : a < b)
    (Vsub : ClosedSubmodule ℝ (SLH1Interval a b)) [CompleteSpace Vsub]
    (cAA cAB cBB M : ℝ)
    (gradSub : Vsub →L[ℝ] SLL2Interval a b) (trSub : Vsub →L[ℝ] ℝ × ℝ)
    (J : Vsub →L[ℝ] SLL2Weighted a b) (BM : Vsub →L[ℝ] Vsub →L[ℝ] ℝ)
    (hJ_compact : IsCompactOperator J) (hJ_dense : DenseRange J)
    (hBM_symm : ∀ u v : Vsub, BM u v = BM v u) (hBM_coer : IsCoercive BM)
    (hBM_apply : ∀ u v : Vsub, BM u v =
      ⟪gradSub u, gradSub v⟫_ℝ + cAA * (trSub u).1 * (trSub v).1 +
        cAB * ((trSub u).1 * (trSub v).2 + (trSub u).2 * (trSub v).1) +
        cBB * (trSub u).2 * (trSub v).2 + M * ⟪J u, J v⟫_ℝ)
    (hJ_apply : ∀ w : Vsub, J w = toSLWeightedL2 a b (TauCeti.W1p.value (w : SLH1Interval a b)))
    (hgrad_apply : ∀ w : Vsub, gradSub w = TauCeti.W1p.gradient (w : SLH1Interval a b))
    (htr_apply : ∀ w : Vsub, trSub w = TauCeti.W1p.intervalTraceL hab (w : SLH1Interval a b)) :
    ∃ (μ : ℕ → ℝ) (B : HilbertBasis ℕ ℝ (SLL2Weighted a b)) (u : ℕ → Vsub),
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ j, (toSLWeightedL2 a b) (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b)) = B j) ∧
      ∀ (j : ℕ) (v : Vsub),
        ⟪TauCeti.W1p.gradient ((u j : Vsub) : SLH1Interval a b),
            TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ +
          cAA * (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).1 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
          cAB * ((TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).1 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 +
            (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).2 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1) +
          cBB * (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).2 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 =
          μ j * ∫ t in a..b, Real.exp (2 * t) *
            TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t *
            TauCeti.W1p.value (v : SLH1Interval a b) t := by
  obtain ⟨s, B, kappa, us, hB, hpos, _hne, hJu, heq_BM, hsum⟩ :=
    hBM_coer.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_compact hJ_dense hBM_symm
  have hS (i : s) : hBM_coer.formSolutionOperator J (B i) = (kappa i)⁻¹ • B i := by
    classical
    refine (hsum (B i)).unique ?_
    convert hasSum_single (f := fun i' ↦ (kappa i')⁻¹ • B.repr (B i) i' • B i') i
      (fun i' hi' ↦ by simp [B.repr_self, hi']) using 1
    simp [B.repr_self]
  have hfin (C : ℝ) : {i : s | kappa i ≤ C}.Finite := by
    rcases le_or_gt C 0 with hC | hC
    · exact finite_empty.subset fun i hi ↦ absurd ((hpos i).trans_le hi) hC.not_gt
    refine (B.orthonormal.finite_setOf_le_norm_apply
      (hBM_coer.isCompactOperator_formSolutionOperator hJ_compact)
      (inv_pos.2 hC)).subset fun i (hi : kappa i ≤ C) ↦ ?_
    rw [mem_ofPred_eq, hS, norm_smul, B.orthonormal.1 i, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hpos i))]
    exact inv_anti₀ (hpos i) hi
  have _ : Infinite s := by
    rw [← not_finite_iff_infinite]
    intro hs
    have := Fintype.ofFinite s
    exact not_finiteDimensional_slWeightedL2 hab
      (Module.Finite.of_basis B.toOrthonormalBasis.toBasis)
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le kappa hfin
  let basis : HilbertBasis ℕ ℝ (SLL2Weighted a b) :=
    HilbertBasis.mk (B.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, B.dense_span])
  have hbasis (j : ℕ) : basis j = B (e j) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  refine ⟨fun j ↦ kappa (e j) - M, basis, fun j ↦ us (e j),
    fun i j hij ↦ sub_le_sub_right (he hij) M,
    tendsto_atTop_add_const_right atTop (-M)
      (TauCeti.tendsto_comp_atTop_of_finite_setOf_le hfin e.injective),
    fun j ↦ ?_, fun j v ↦ ?_⟩
  · rw [← hJ_apply (us (e j)), hbasis]
    exact (hJu (e j)).trans (congrArg (fun f : s → SLL2Weighted a b ↦ f (e j)) hB).symm
  · have h1 : BM (us (e j)) v = kappa (e j) * ⟪J (us (e j)), J v⟫_ℝ := heq_BM (e j) v
    rw [hBM_apply (us (e j)) v] at h1
    have hg : ⟪TauCeti.W1p.gradient ((us (e j) : Vsub) : SLH1Interval a b),
          TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ =
        ⟪gradSub (us (e j)), gradSub v⟫_ℝ := by
      rw [hgrad_apply (us (e j)), hgrad_apply v]
    have hu1 : (TauCeti.W1p.intervalTraceL hab ((us (e j) : Vsub) : SLH1Interval a b)).1 =
        (trSub (us (e j))).1 := (congrArg Prod.fst (htr_apply (us (e j)))).symm
    have hu2 : (TauCeti.W1p.intervalTraceL hab ((us (e j) : Vsub) : SLH1Interval a b)).2 =
        (trSub (us (e j))).2 := (congrArg Prod.snd (htr_apply (us (e j)))).symm
    have hv1 : (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 = (trSub v).1 :=
      (congrArg Prod.fst (htr_apply v)).symm
    have hv2 : (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 = (trSub v).2 :=
      (congrArg Prod.snd (htr_apply v)).symm
    have h2 : ∫ t in a..b, Real.exp (2 * t) *
          TauCeti.W1p.value ((us (e j) : Vsub) : SLH1Interval a b) t *
          TauCeti.W1p.value (v : SLH1Interval a b) t =
        ⟪J (us (e j)), J v⟫_ℝ := by
      rw [hJ_apply (us (e j)), hJ_apply v]
      exact (inner_toSLWeightedL2 hab (TauCeti.W1p.value ((us (e j) : Vsub) : SLH1Interval a b))
        (TauCeti.W1p.value (v : SLH1Interval a b))).symm
    exact sl_eig_transport hg hu1 hu2 hv1 hv2 h2 h1

private theorem exists_coercive_sl_eigenbasis {a b : ℝ} (hab : a < b)
    (Vsub : ClosedSubmodule ℝ (SLH1Interval a b))
    (hw1p0 : TauCeti.w1p0Submodule volume (slIntervalOpens a b) 2 ≤ Vsub.toSubmodule)
    (cAA cAB cBB : ℝ) :
    ∃ (μ : ℕ → ℝ) (B : HilbertBasis ℕ ℝ (SLL2Weighted a b)) (u : ℕ → Vsub),
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ j, (toSLWeightedL2 a b) (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b)) = B j) ∧
      ∀ (j : ℕ) (v : Vsub),
        ⟪TauCeti.W1p.gradient ((u j : Vsub) : SLH1Interval a b),
            TauCeti.W1p.gradient (v : SLH1Interval a b)⟫_ℝ +
          cAA * (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).1 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1 +
          cAB * ((TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).1 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 +
            (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).2 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).1) +
          cBB * (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).2 *
            (TauCeti.W1p.intervalTraceL hab (v : SLH1Interval a b)).2 =
          μ j * ∫ t in a..b, Real.exp (2 * t) *
            TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t *
            TauCeti.W1p.value (v : SLH1Interval a b) t := by
  have hcomp : CompleteSpace Vsub := Vsub.isClosed.completeSpace_coe
  let valSub : Vsub →L[ℝ] SLL2Interval a b := TauCeti.W1p.valueL.comp Vsub.toSubmodule.subtypeL
  let J : Vsub →L[ℝ] SLL2Weighted a b := (toSLWeightedL2 a b).comp valSub
  have hJ_compact : IsCompactOperator J :=
    ((isCompactOperator_valueL_interval hab).comp_clm Vsub.toSubmodule.subtypeL).clm_comp
      (toSLWeightedL2 a b)
  have hvalSub_dense : DenseRange valSub := by
    refine (TauCeti.W1p0.denseRange_valueL_two (mu := volume)
      (Omega := slIntervalOpens a b)).mono ?_
    rintro _ ⟨w0, rfl⟩
    refine ⟨⟨w0.1, hw1p0 w0.2⟩, ?_⟩
    dsimp only [valSub]
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply,
      TauCeti.W1p0.valueL_apply]
  have hJ_dense : DenseRange J :=
    denseRange_toSLWeightedL2.comp hvalSub_dense (toSLWeightedL2 a b).continuous
  let M : ℝ := slWeight a b cAA cAB cBB
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let trSub : Vsub →L[ℝ] ℝ × ℝ :=
    (TauCeti.W1p.intervalTraceL (p := 2) hab).comp Vsub.toSubmodule.subtypeL
  let gradSub : Vsub →L[ℝ] SLL2Interval a b :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := slIntervalOpens a b) (p := 2)).comp
      Vsub.toSubmodule.subtypeL
  let CBM : ℝ := 1 + (|cAA| + 2 * |cAB| + |cBB|) * ‖trSub‖ ^ 2 + M * ‖J‖ ^ 2
  have hgrad_le : ∀ w : Vsub, ‖gradSub w‖ ≤ ‖w‖ := fun w ↦ by
    have hsq := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (w : SLH1Interval a b)
    have hval0 : 0 ≤ ‖TauCeti.W1p.value (w : SLH1Interval a b)‖ ^ 2 := sq_nonneg _
    have hnw : ‖(w : SLH1Interval a b)‖ = ‖w‖ := rfl
    have hge : ‖gradSub w‖ = ‖TauCeti.W1p.gradient (w : SLH1Interval a b)‖ := by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]
    rw [hge]
    nlinarith [hsq, hval0, hnw, norm_nonneg (TauCeti.W1p.gradient (w : SLH1Interval a b)),
      norm_nonneg w]
  have hBM_bound := slBilinearForm_bound cAA cAB cBB hM gradSub trSub J hgrad_le
  let BM := slBilinearForm gradSub trSub J cAA cAB cBB M CBM hBM_bound
  have hgrad_apply : ∀ w : Vsub, gradSub w = TauCeti.W1p.gradient (w : SLH1Interval a b) :=
    fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, TauCeti.W1p.gradientL_apply]
  have htr_apply : ∀ w : Vsub, trSub w = TauCeti.W1p.intervalTraceL hab (w : SLH1Interval a b) :=
    fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  have hJ_apply : ∀ w : Vsub, J w = toSLWeightedL2 a b (TauCeti.W1p.value (w : SLH1Interval a b)) :=
    fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, TauCeti.W1p.valueL_apply]
  exact @exists_coercive_sl_eigenbasis_of_ops a b hab Vsub hcomp cAA cAB cBB M gradSub trSub J BM
    hJ_compact hJ_dense (slBilinearForm_symm gradSub trSub J cAA cAB cBB M CBM hBM_bound)
    (slBilinearForm_coercive_sub hab Vsub cAA cAB cBB CBM gradSub trSub J hgrad_apply htr_apply
      hJ_apply hBM_bound)
    (slBilinearForm_apply gradSub trSub J cAA cAB cBB M CBM hBM_bound)
    hJ_apply hgrad_apply htr_apply

private theorem exp_comp_ae_zero_iff {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioo R₁ R₂))) :
    h =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0 ↔
      (fun t ↦ h (Real.exp t)) =ᵐ[volume.restrict (Set.Ioo (Real.log R₁) (Real.log R₂))] 0 := by
  let a := Real.log R₁
  let b := Real.log R₂
  let φ : ℝ → ℝ := fun r ↦ min 1 ‖h r‖
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Set.Ioo R₁ R₂)) :=
    (continuous_const.min continuous_id).comp_aestronglyMeasurable hh_meas.norm
  have hφ_int : IntegrableOn φ (Set.Ioo R₁ R₂) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top hφ_meas 1 ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo a b) measurableSet_Ioo
    (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn φ
  rw [image_exp_Ioo hR₁ hR₁₂] at hcv
  have hφ_zero : h =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0 ↔
      φ =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0 := by
    refine ⟨fun hz ↦ hz.mono fun r hr ↦ by simp [φ, hr], fun hz ↦ hz.mono fun r hr ↦ ?_⟩
    rcases min_cases (1 : ℝ) ‖h r‖ with ⟨h1, _⟩ | ⟨h2, _⟩
    · dsimp only [φ] at hr
      rw [hr] at h1
      norm_num at h1
    · dsimp only [φ] at hr
      rw [hr] at h2
      exact norm_eq_zero.1 h2.symm
  have hψ_zero : (fun t ↦ h (Real.exp t)) =ᵐ[volume.restrict (Set.Ioo a b)] 0 ↔
      (fun t ↦ |Real.exp t| • φ (Real.exp t)) =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
    constructor
    · intro hz
      filter_upwards [hz] with t ht
      simp [φ, ht]
    · intro hz
      filter_upwards [hz] with t ht
      simp only [Pi.zero_apply, smul_eq_mul, abs_of_pos (Real.exp_pos t), mul_eq_zero,
        (Real.exp_pos t).ne', false_or] at ht
      rcases min_cases (1 : ℝ) ‖h (Real.exp t)‖ with ⟨h1, _⟩ | ⟨h2, _⟩
      · dsimp only [φ] at ht
        rw [ht] at h1
        norm_num at h1
      · dsimp only [φ] at ht
        rw [ht] at h2
        exact norm_eq_zero.1 h2.symm
  rw [hφ_zero, hψ_zero]
  constructor
  · intro hz
    have hint0 : ∫ r in Set.Ioo R₁ R₂, φ r = 0 := integral_eq_zero_of_ae hz
    rw [hint0] at hcv
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).1 hcv.symm
    · exact ae_of_all _ fun t ↦ smul_nonneg (abs_nonneg _) (le_min zero_le_one (norm_nonneg _))
    · exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioo (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
        Real.exp_injective.injOn φ).1 ((image_exp_Ioo hR₁ hR₁₂) ▸ hφ_int)
  · intro hz
    have hint0 : ∫ t in Set.Ioo a b, |Real.exp t| • φ (Real.exp t) = 0 := integral_eq_zero_of_ae hz
    rw [hint0] at hcv
    exact (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun r ↦ le_min zero_le_one (norm_nonneg _)) hφ_int).1 hcv

/-! ### 2. Abstract Boundary-Form and Regular Separated / Coupled Spectral Theorems -/

/-- General variational Sturm–Liouville spectral theorem for any closed boundary subspace
`Vsub ⊆ H¹((log R₁, log R₂))` containing `H¹₀((log R₁, log R₂))`. -/
theorem exists_sturmLiouville_spectrum_of_boundaryData
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (Vsub : ClosedSubmodule ℝ (SLH1Interval (Real.log R₁) (Real.log R₂)))
    (hw1p0 : TauCeti.w1p0Submodule volume
      (slIntervalOpens (Real.log R₁) (Real.log R₂)) 2 ≤ Vsub.toSubmodule)
    (cAA cAB cBB : ℝ) :
    ∃ (μ : ℕ → ℝ) (V : ℕ → ℝ → ℝ) (u : ℕ → Vsub),
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ j, ContDiffOn ℝ ∞ (V j) (Set.Icc R₁ R₂)) ∧
      (∀ j, IsRadialSLEigenpair R₁ R₂ (μ j) (V j)) ∧
      (∀ j, V j R₁ = (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
        (u j : SLH1Interval (Real.log R₁) (Real.log R₂))).1 ∧
        V j R₂ = (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (u j : SLH1Interval (Real.log R₁) (Real.log R₂))).2) ∧
      (∀ (j : ℕ) (v : Vsub),
        R₂ * deriv (V j) R₂ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (v : SLH1Interval (Real.log R₁) (Real.log R₂))).2 -
        R₁ * deriv (V j) R₁ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (v : SLH1Interval (Real.log R₁) (Real.log R₂))).1 +
        cAA * V j R₁ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (v : SLH1Interval (Real.log R₁) (Real.log R₂))).1 +
        cAB * (V j R₁ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (v : SLH1Interval (Real.log R₁) (Real.log R₂))).2 +
          V j R₂ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
            (v : SLH1Interval (Real.log R₁) (Real.log R₂))).1) +
        cBB * V j R₂ * (TauCeti.W1p.intervalTraceL (Real.log_lt_log hR₁ hR₁₂)
          (v : SLH1Interval (Real.log R₁) (Real.log R₂))).2 = 0) ∧
      (∀ j, μ j = (∫ r in R₁..R₂, r * deriv (V j) r ^ 2) +
        cAA * V j R₁ ^ 2 + 2 * cAB * V j R₁ * V j R₂ + cBB * V j R₂ ^ 2) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ V j ‖x‖)
        (annulusOpens R₁ R₂)) ∧
      (∀ j k : ℕ, j ≠ k → ∫ r in R₁..R₂, r * V j r * V k r = 0) ∧
      (∀ j : ℕ, ∫ r in R₁..R₂, r * V j r ^ 2 = 1) ∧
      (∀ f : ℝ → ℝ, IntegrableOn (fun r ↦ r * f r ^ 2) (Set.Ioo R₁ R₂) →
        AEStronglyMeasurable f (volume.restrict (Set.Ioo R₁ R₂)) →
        (∀ j : ℕ, ∫ r in R₁..R₂, r * f r * V j r = 0) →
        f =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0) := by
  let a := Real.log R₁
  let b := Real.log R₂
  have hab : a < b := Real.log_lt_log hR₁ hR₁₂
  obtain ⟨μ, B, u, hμ_mono, hμ_top, hu_basis, heq_B0⟩ :=
    exists_coercive_sl_eigenbasis hab Vsub hw1p0 cAA cAB cBB
  choose w hw_smooth hw_deriv hw_ubar hw_grad hw_ode hw_bdy using
    fun j ↦ sl_ode_regularity_bootstrap hab Vsub hw1p0 (u j) (heq_B0 j)
  let V : ℕ → ℝ → ℝ := fun j r ↦ w j (Real.log r)
  have hlog_smooth : ContDiffOn ℝ ∞ Real.log (Set.Icc R₁ R₂) :=
    Real.contDiffOn_log.mono fun r hr ↦ (lt_of_lt_of_le hR₁ hr.1).ne'
  have hlog_maps : MapsTo Real.log (Set.Icc R₁ R₂) (Set.Icc a b) := fun r hr ↦
    ⟨Real.log_le_log hR₁ hr.1, Real.log_le_log (hR₁.trans_le hr.1) hr.2⟩
  have hV_smooth : ∀ j, ContDiffOn ℝ ∞ (V j) (Set.Icc R₁ R₂) := fun j ↦
    (hw_smooth j).comp hlog_smooth hlog_maps
  have hV_hasDeriv : ∀ (j : ℕ) {r : ℝ}, 0 < r →
      HasDerivAt (V j) (deriv (w j) (Real.log r) * r⁻¹) r := fun j {r} hr ↦
    (hw_deriv j (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  have hV_rderiv : ∀ (j : ℕ) {r : ℝ}, 0 < r → r * deriv (V j) r = deriv (w j) (Real.log r) := by
    intro j r hr
    rw [(hV_hasDeriv j hr).deriv]
    field_simp
  have hV_ode : ∀ (j : ℕ) (r : ℝ), r ∈ Set.Ioo R₁ R₂ →
      -deriv (fun s ↦ s * deriv (V j) s) r = μ j * r * V j r := by
    intro j r hr
    have hrpos : 0 < r := hR₁.trans hr.1
    have hev : (fun s ↦ s * deriv (V j) s) =ᶠ[𝓝 r] fun s ↦ deriv (w j) (Real.log s) := by
      filter_upwards [eventually_gt_nhds hrpos] with s hs
      exact hV_rderiv j hs
    have hd_w' : HasDerivAt (deriv (w j)) (deriv (deriv (w j)) (Real.log r)) (Real.log r) := by
      have h2 : ContDiffAt ℝ 2 (w j) (Real.log r) :=
        ((hw_smooth j).of_le (by simp)).contDiffAt
          (mem_nhds_iff.2 ⟨Set.Ioo a b, Ioo_subset_Icc_self, isOpen_Ioo,
            ⟨Real.log_lt_log hR₁ hr.1, Real.log_lt_log hrpos hr.2⟩⟩)
      exact (h2.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasDerivAt
    have hcomp : deriv (fun s ↦ deriv (w j) (Real.log s)) r =
        deriv (deriv (w j)) (Real.log r) * r⁻¹ :=
      (hd_w'.comp r (Real.hasDerivAt_log hrpos.ne')).deriv
    rw [hev.deriv_eq, hcomp]
    have hode_t := hw_ode j (Real.log r) ⟨Real.log_lt_log hR₁ hr.1, Real.log_lt_log hrpos hr.2⟩
    have hexp2 : Real.exp (2 * Real.log r) = r ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log hrpos, sq]
    rw [hexp2] at hode_t
    calc
      -(deriv (deriv (w j)) (Real.log r) * r⁻¹)
          = (-deriv (deriv (w j)) (Real.log r)) * r⁻¹ := by ring
      _ = (μ j * r ^ 2 * w j (Real.log r)) * r⁻¹ := by rw [hode_t]
      _ = μ j * r * V j r := by dsimp only [V]; field_simp
  have hV_tr : ∀ j,
      V j R₁ = (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).1 ∧
      V j R₂ = (TauCeti.W1p.intervalTraceL hab ((u j : Vsub) : SLH1Interval a b)).2 := by
    intro j
    simp only [V, TauCeti.W1p.intervalTraceL_apply]
    exact ⟨hw_ubar j a (left_mem_Icc.2 hab.le), hw_ubar j b (right_mem_Icc.2 hab.le)⟩
  have hval_eq_w : ∀ j, ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t = w j t := by
    intro j
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab
        ((u j : Vsub) : SLH1Interval a b),
      ae_restrict_mem measurableSet_Ioo] with t h1 ht
    rw [h1, projIcc_of_mem hab.le (Ioo_subset_Icc_self ht)]
    exact (hw_ubar j t (Ioo_subset_Icc_self ht)).symm
  have hV_nonvanish : ∀ j, ∃ r ∈ Set.Ioo R₁ R₂, V j r ≠ 0 := by
    intro j
    by_contra! hzero
    have hB0 : B j = 0 := by
      rw [← hu_basis j]
      apply Lp.ext
      have hac := Measure.absolutelyContinuous_of_le_smul (slWeightedMeasure_le (a := a) (b := b))
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (by simp)
          slWeightedMeasure_le (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b)),
        hac.ae_eq (hval_eq_w j),
        hac (ae_restrict_mem measurableSet_Ioo :
          ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), t ∈ Set.Ioo a b),
        Lp.coeFn_zero ℝ 2 (slWeightedMeasure a b)] with t h1 h2 ht h0
      rw [h0]
      change toSLWeightedL2 a b (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b)) t = 0
      rw [toSLWeightedL2_def]
      rw [h1, h2]
      simpa [V, Real.log_exp] using hzero (Real.exp t)
        ⟨(Real.log_lt_iff_lt_exp hR₁).1 ht.1, (Real.lt_log_iff_exp_lt (hR₁.trans hR₁₂)).1 ht.2⟩
    have hnorm1 : ‖B j‖ = 1 := B.orthonormal.1 j
    rw [hB0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  refine ⟨μ, V, u, hμ_mono, hμ_top, hV_smooth, ?_, hV_tr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hV_smooth j).of_le (by simp),
      (hV_hasDeriv j hR₁).differentiableAt,
      (hV_hasDeriv j (hR₁.trans hR₁₂)).differentiableAt,
      hV_nonvanish j, hV_ode j⟩
  · intro j v
    have hb := hw_bdy j v
    rw [← hV_rderiv j (hR₁.trans hR₁₂), ← hV_rderiv j hR₁] at hb
    simpa only [V] using hb
  · intro j
    have h_en := heq_B0 j (u j)
    have hJ1 : ∫ t in a..b, Real.exp (2 * t) *
        TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t *
        TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t = 1 := by
      have h2 := inner_toSLWeightedL2 hab (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b))
        (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b))
      rw [hu_basis j, real_inner_self_eq_norm_sq, B.orthonormal.1 j, one_pow] at h2
      exact h2.symm
    rw [hJ1, mul_one] at h_en
    have hgrad_eq : ⟪TauCeti.W1p.gradient ((u j : Vsub) : SLH1Interval a b),
        TauCeti.W1p.gradient ((u j : Vsub) : SLH1Interval a b)⟫_ℝ =
        ∫ r in R₁..R₂, r * deriv (V j) r ^ 2 := by
      rw [radial_integral_eq_log hR₁ hR₁₂, intervalIntegral_eq_setIntegral_Ioo hab,
        MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_grad j] with t ht
      have hrw : deriv (w j) t = Real.exp t * deriv (V j) (Real.exp t) := by
        rw [hV_rderiv j (Real.exp_pos t), Real.log_exp]
      rw [ht, RCLike.inner_apply, conj_trivial, hrw]
      ring
    rw [hgrad_eq, ← (hV_tr j).1, ← (hV_tr j).2] at h_en
    linarith
  · intro j
    have hnorm_smooth : ContDiffOn ℝ ∞ (norm : EuclideanSpace ℝ (Fin 2) → ℝ)
        (annulusOpens R₁ R₂) :=
      fun x hx ↦ (contDiffAt_norm_of_ne_zero (norm_pos_iff.mp (hR₁.trans hx.1))).contDiffWithinAt
    exact (hV_smooth j).comp hnorm_smooth fun x hx ↦ Ioo_subset_Icc_self hx
  · intro j k hjk
    have horth : ⟪B j, B k⟫_ℝ = 0 := B.orthonormal.2 hjk
    rw [← hu_basis j, ← hu_basis k, inner_toSLWeightedL2 hab] at horth
    rw [radial_integral_eq_log hR₁ hR₁₂, ← horth,
      intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
    refine integral_congr_ae ?_
    filter_upwards [hval_eq_w j, hval_eq_w k] with t hj hk
    rw [hj, hk]
    dsimp only [V]
    rw [Real.log_exp, two_mul, Real.exp_add]
    ring
  · intro j
    have hnorm1 : ⟪B j, B j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, B.orthonormal.1 j, one_pow]
    rw [← hu_basis j, inner_toSLWeightedL2 hab] at hnorm1
    rw [radial_integral_eq_log hR₁ hR₁₂, ← hnorm1,
      intervalIntegral_eq_setIntegral_Ioo hab, intervalIntegral_eq_setIntegral_Ioo hab]
    refine integral_congr_ae ?_
    filter_upwards [hval_eq_w j] with t hj
    rw [hj]
    dsimp only [V]
    rw [Real.log_exp, two_mul, Real.exp_add]
    ring
  · intro f hf_int hf_meas horth
    let f₀ := hf_meas.mk f
    have hf0_meas : StronglyMeasurable f₀ := hf_meas.stronglyMeasurable_mk
    let g : ℝ → ℝ := fun t ↦ f (Real.exp t)
    have hg_eq_f0 : g =ᵐ[volume.restrict (Set.Ioo a b)] (fun t ↦ f₀ (Real.exp t)) :=
      ((exp_comp_ae_zero_iff hR₁ hR₁₂ (hf_meas.sub hf0_meas.aestronglyMeasurable)).1
        (hf_meas.ae_eq_mk.mono fun r hr ↦ sub_eq_zero.2 hr)).mono fun t ht ↦ sub_eq_zero.1 ht
    have hg_meas_vol : AEStronglyMeasurable g (volume.restrict (Set.Ioo a b)) :=
      ⟨fun t ↦ f₀ (Real.exp t), hf0_meas.comp_measurable Real.continuous_exp.measurable, hg_eq_f0⟩
    have hg_mem : MemLp g 2 (slWeightedMeasure a b) := by
      refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
      · exact hg_meas_vol.mono_ac (Measure.absolutelyContinuous_of_le_smul slWeightedMeasure_le)
      · rw [integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hcv := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioo (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
          Real.exp_injective.injOn (fun r ↦ r * f r ^ 2)).1
          ((image_exp_Ioo hR₁ hR₁₂) ▸ hf_int)
        refine hcv.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
        dsimp only
        rw [abs_of_pos (Real.exp_pos t), smul_eq_mul, Real.norm_eq_abs, sq_abs,
          ENNReal.toReal_ofReal (Real.exp_pos _).le]
        dsimp only [g]
        rw [two_mul, Real.exp_add]
        ring
    let G : SLL2Weighted a b := hg_mem.toLp g
    have hG_zero : G = 0 := by
      refine B.repr.map_eq_zero_iff.1 (lp.ext (funext fun j ↦ ?_))
      rw [lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        ← hu_basis j, MeasureTheory.L2.inner_def,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      have hint_eq : ∫ t in Set.Ioo a b,
          (ENNReal.ofReal (Real.exp (2 * t))).toReal •
            inner ℝ (toSLWeightedL2 a b (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b)) t)
              (G t) =
          ∫ r in R₁..R₂, r * f r * V j r := by
        rw [radial_integral_eq_log hR₁ hR₁₂, intervalIntegral_eq_setIntegral_Ioo hab]
        refine integral_congr_ae ?_
        have hac_back := Measure.absolutelyContinuous_of_le_smul
          (restrict_Ioo_le_slWeightedMeasure (a := a) (b := b))
        filter_upwards [hac_back.ae_eq hg_mem.coeFn_toLp,
          hac_back.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (by simp)
            slWeightedMeasure_le (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b))),
          hval_eq_w j] with t hG_t hW_t hval_t
        have hG' : (G : ℝ → ℝ) t = g t := hG_t
        rw [toSLWeightedL2_def]
        rw [hW_t, hG']
        change (ENNReal.ofReal (Real.exp (2 * t))).toReal •
          inner ℝ (TauCeti.W1p.value ((u j : Vsub) : SLH1Interval a b) t) (g t) = _
        rw [hval_t, ENNReal.toReal_ofReal (Real.exp_pos _).le, RCLike.inner_apply, conj_trivial,
          smul_eq_mul]
        dsimp only [g, V]
        rw [Real.log_exp, two_mul, Real.exp_add]
        ring
      rw [hint_eq, horth j]
    have hg_ae : g =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
      have h1 : (G : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] g :=
        (Measure.absolutelyContinuous_of_le_smul
          restrict_Ioo_le_slWeightedMeasure).ae_eq hg_mem.coeFn_toLp
      have h2 : ((0 : SLL2Weighted a b) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
        (Measure.absolutelyContinuous_of_le_smul
          restrict_Ioo_le_slWeightedMeasure).ae_eq
          (Lp.coeFn_zero ℝ 2 (slWeightedMeasure a b))
      rw [hG_zero] at h1
      exact h1.symm.trans h2
    exact (exp_comp_ae_zero_iff hR₁ hR₁₂ hf_meas).2 hg_ae

/-- **Full Regular Sturm–Liouville Spectral Theorem (Separated Boundary Conditions)**:
for any `0 < R₁ < R₂` and any `bc : SeparatedSLBC`, there exist a nondecreasing sequence of real
eigenvalues `μ : ℕ → ℝ` tending to `+∞` and smooth eigenfunctions `V : ℕ → ℝ → ℝ` satisfying
`IsRadialSLEigenpair R₁ R₂ (μ j) (V j)` and `SatisfiesSeparatedSLBC bc R₁ R₂ (V j)`, such that
`x ↦ V j ‖x‖` is smooth on `annulusOpens R₁ R₂` and `(V j)` forms a complete orthonormal system
in `L²((R₁, R₂), r dr)`. -/
theorem exists_sturmLiouville_spectrum_separated {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (bc : SeparatedSLBC) :
    ∃ (μ : ℕ → ℝ) (V : ℕ → ℝ → ℝ),
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ j, ContDiffOn ℝ ∞ (V j) (Set.Icc R₁ R₂)) ∧
      (∀ j, IsRadialSLEigenpair R₁ R₂ (μ j) (V j)) ∧
      (∀ j, SatisfiesSeparatedSLBC bc R₁ R₂ (V j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ V j ‖x‖)
        (annulusOpens R₁ R₂)) ∧
      (∀ j k : ℕ, j ≠ k → ∫ r in R₁..R₂, r * V j r * V k r = 0) ∧
      (∀ j : ℕ, ∫ r in R₁..R₂, r * V j r ^ 2 = 1) ∧
      (∀ f : ℝ → ℝ, IntegrableOn (fun r ↦ r * f r ^ 2) (Set.Ioo R₁ R₂) →
        AEStronglyMeasurable f (volume.restrict (Set.Ioo R₁ R₂)) →
        (∀ j : ℕ, ∫ r in R₁..R₂, r * f r * V j r = 0) →
        f =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0) := by
  let a := Real.log R₁
  let b := Real.log R₂
  have hab : a < b := Real.log_lt_log hR₁ hR₁₂
  let trA : SLH1Interval a b →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hab)
  let trB : SLH1Interval a b →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hab)
  let bcMap : SLH1Interval a b →L[ℝ] ℝ × ℝ :=
    (if bc.m₁₂ = 0 then trA else 0).prod (if bc.m₂₂ = 0 then trB else 0)
  let Vsub : ClosedSubmodule ℝ (SLH1Interval a b) :=
    ⟨LinearMap.ker bcMap.toLinearMap, bcMap.isClosed_ker⟩
  have hw1p0 : TauCeti.w1p0Submodule volume (slIntervalOpens a b) 2 ≤ Vsub.toSubmodule := by
    intro v hv
    have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hv
    change bcMap v = 0
    ext <;> dsimp only [bcMap, ContinuousLinearMap.prod_apply] <;>
      split_ifs <;> simp [trA, trB, htr]
  obtain ⟨μ, V, u, hμ_mono, hμ_top, hV_smooth, hV_eig, hV_tr, hV_bdy, _hV_en,
      hV_ann, hV_orth, hV_norm, hV_comp⟩ :=
    exists_sturmLiouville_spectrum_of_boundaryData hR₁ hR₁₂ Vsub hw1p0
      (-(bc.m₁₁ / bc.m₁₂)) 0 (bc.m₂₁ / bc.m₂₂)
  refine ⟨μ, V, hμ_mono, hμ_top, hV_smooth, hV_eig, fun j ↦ ?_, hV_ann, hV_orth, hV_norm, hV_comp⟩
  have hu_mem : bcMap (u j : SLH1Interval a b) = 0 := (u j).2
  constructor
  · by_cases hm12 : bc.m₁₂ = 0
    · have huA : trA (u j : SLH1Interval a b) = 0 := by
        have := congrArg Prod.fst hu_mem
        simpa [bcMap, hm12] using this
      rw [hm12, (hV_tr j).1.trans huA]
      ring
    · obtain ⟨v0, hv0⟩ := TauCeti.W1p.intervalTraceL_surjective (p := 2) hab (1, 0)
      have hv0_mem : v0 ∈ Vsub := by
        change bcMap v0 = 0
        ext <;> dsimp only [bcMap, ContinuousLinearMap.prod_apply] <;> split_ifs <;>
          simp [trB, hv0]
      have hb := hV_bdy j ⟨v0, hv0_mem⟩
      simp only [hv0, mul_one, mul_zero, add_zero, zero_add] at hb
      have hdiv : bc.m₁₁ / bc.m₁₂ * V j R₁ + R₁ * deriv (V j) R₁ = 0 := by linarith
      have hfac : bc.m₁₁ * V j R₁ + bc.m₁₂ * (R₁ * deriv (V j) R₁) =
          bc.m₁₂ * (bc.m₁₁ / bc.m₁₂ * V j R₁ + R₁ * deriv (V j) R₁) := by
        field_simp [hm12]
      rw [hfac, hdiv, mul_zero]
  · by_cases hm22 : bc.m₂₂ = 0
    · have huB : trB (u j : SLH1Interval a b) = 0 := by
        have := congrArg Prod.snd hu_mem
        simpa [bcMap, hm22] using this
      rw [hm22, (hV_tr j).2.trans huB]
      ring
    · obtain ⟨v0, hv0⟩ := TauCeti.W1p.intervalTraceL_surjective (p := 2) hab (0, 1)
      have hv0_mem : v0 ∈ Vsub := by
        change bcMap v0 = 0
        ext <;> dsimp only [bcMap, ContinuousLinearMap.prod_apply] <;> split_ifs <;>
          simp [trA, hv0]
      have hb := hV_bdy j ⟨v0, hv0_mem⟩
      simp only [hv0, mul_one, mul_zero, sub_zero, add_zero] at hb
      have hdiv : bc.m₂₁ / bc.m₂₂ * V j R₂ + R₂ * deriv (V j) R₂ = 0 := by linarith
      have hfac : bc.m₂₁ * V j R₂ + bc.m₂₂ * (R₂ * deriv (V j) R₂) =
          bc.m₂₂ * (bc.m₂₁ / bc.m₂₂ * V j R₂ + R₂ * deriv (V j) R₂) := by
        field_simp [hm22]
      rw [hfac, hdiv, mul_zero]

/-- **Full Regular Sturm–Liouville Spectral Theorem (Coupled `SL(2, ℝ)` Boundary Conditions)**:
for any `0 < R₁ < R₂` and any `K : Matrix.SpecialLinearGroup (Fin 2) ℝ`, there exist a nondecreasing
sequence of real eigenvalues `μ : ℕ → ℝ` tending to `+∞` and smooth eigenfunctions `V : ℕ → ℝ → ℝ`
satisfying `IsRadialSLEigenpair R₁ R₂ (μ j) (V j)` and `SatisfiesCoupledSLBC K R₁ R₂ (V j)`, such
that `x ↦ V j ‖x‖` is smooth on `annulusOpens R₁ R₂` and `(V j)` forms a complete orthonormal
system in `L²((R₁, R₂), r dr)`. -/
theorem exists_sturmLiouville_spectrum_coupled {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (K : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ (μ : ℕ → ℝ) (V : ℕ → ℝ → ℝ),
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ j, ContDiffOn ℝ ∞ (V j) (Set.Icc R₁ R₂)) ∧
      (∀ j, IsRadialSLEigenpair R₁ R₂ (μ j) (V j)) ∧
      (∀ j, SatisfiesCoupledSLBC K R₁ R₂ (V j)) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ V j ‖x‖)
        (annulusOpens R₁ R₂)) ∧
      (∀ j k : ℕ, j ≠ k → ∫ r in R₁..R₂, r * V j r * V k r = 0) ∧
      (∀ j : ℕ, ∫ r in R₁..R₂, r * V j r ^ 2 = 1) ∧
      (∀ f : ℝ → ℝ, IntegrableOn (fun r ↦ r * f r ^ 2) (Set.Ioo R₁ R₂) →
        AEStronglyMeasurable f (volume.restrict (Set.Ioo R₁ R₂)) →
        (∀ j : ℕ, ∫ r in R₁..R₂, r * f r * V j r = 0) →
        f =ᵐ[volume.restrict (Set.Ioo R₁ R₂)] 0) := by
  let a := Real.log R₁
  let b := Real.log R₂
  have hab : a < b := Real.log_lt_log hR₁ hR₁₂
  let trA : SLH1Interval a b →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hab)
  let trB : SLH1Interval a b →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hab)
  let coupMap : SLH1Interval a b →L[ℝ] ℝ :=
    if K.1 0 1 = 0 then trA - K.1 0 0 • trB else 0
  let Vsub : ClosedSubmodule ℝ (SLH1Interval a b) :=
    ⟨LinearMap.ker coupMap.toLinearMap, coupMap.isClosed_ker⟩
  have hw1p0 : TauCeti.w1p0Submodule volume (slIntervalOpens a b) 2 ≤ Vsub.toSubmodule := by
    intro v hv
    have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hab hv
    change coupMap v = 0
    dsimp only [coupMap]
    split_ifs <;> simp [trA, trB, htr]
  obtain ⟨μ, V, u, hμ_mono, hμ_top, hV_smooth, hV_eig, hV_tr, hV_bdy, _hV_en,
      hV_ann, hV_orth, hV_norm, hV_comp⟩ :=
    exists_sturmLiouville_spectrum_of_boundaryData hR₁ hR₁₂ Vsub hw1p0
      (if K.1 0 1 = 0 then 0 else K.1 1 1 / K.1 0 1)
      (if K.1 0 1 = 0 then 0 else -(1 / K.1 0 1))
      (if K.1 0 1 = 0 then K.1 0 0 * K.1 1 0 else K.1 0 0 / K.1 0 1)
  have hdet : K.1 0 0 * K.1 1 1 - K.1 0 1 * K.1 1 0 = 1 := by
    have h := K.2
    rw [Matrix.det_fin_two] at h
    exact h
  refine ⟨μ, V, hμ_mono, hμ_top, hV_smooth, hV_eig, fun j ↦ ?_, hV_ann, hV_orth, hV_norm, hV_comp⟩
  by_cases hk01 : K.1 0 1 = 0
  · have hu_mem : coupMap (u j : SLH1Interval a b) = 0 := (u j).2
    have hu_eq : trA (u j : SLH1Interval a b) = K.1 0 0 * trB (u j : SLH1Interval a b) := by
      simp only [coupMap, hk01, ↓reduceIte, sub_apply, smul_apply, smul_eq_mul,
        sub_eq_zero] at hu_mem
      exact hu_mem
    have hV1 : V j R₁ = K.1 0 0 * V j R₂ := by
      rw [(hV_tr j).1, (hV_tr j).2]
      exact hu_eq
    have hk_prod : K.1 0 0 * K.1 1 1 = 1 := by
      rw [hk01, zero_mul, sub_zero] at hdet
      exact hdet
    obtain ⟨v0, hv0⟩ := TauCeti.W1p.intervalTraceL_surjective (p := 2) hab (K.1 0 0, 1)
    have hv0_mem : v0 ∈ Vsub := by
      change coupMap v0 = 0
      simp [coupMap, hk01, trA, trB, hv0]
    have hb := hV_bdy j ⟨v0, hv0_mem⟩
    simp only [hk01, ↓reduceIte, hv0, mul_one] at hb
    constructor
    · rw [hk01, zero_mul, add_zero]
      exact hV1
    · calc
        R₁ * deriv (V j) R₁
            = (K.1 0 0 * K.1 1 1) * (R₁ * deriv (V j) R₁) := by rw [hk_prod, one_mul]
        _ = K.1 1 1 * (R₁ * deriv (V j) R₁ * K.1 0 0) := by ring
        _ = K.1 1 1 * (R₂ * deriv (V j) R₂ + K.1 0 0 * K.1 1 0 * V j R₂) := by
          rw [show R₁ * deriv (V j) R₁ * K.1 0 0 =
            R₂ * deriv (V j) R₂ + K.1 0 0 * K.1 1 0 * V j R₂ by linarith]
        _ = (K.1 0 0 * K.1 1 1) * (K.1 1 0 * V j R₂) + K.1 1 1 * (R₂ * deriv (V j) R₂) := by ring
        _ = K.1 1 0 * V j R₂ + K.1 1 1 * (R₂ * deriv (V j) R₂) := by rw [hk_prod, one_mul]
  · obtain ⟨vB, hvB⟩ := TauCeti.W1p.intervalTraceL_surjective (p := 2) hab (0, 1)
    have hvB_mem : vB ∈ Vsub := by change coupMap vB = 0; simp [coupMap, hk01]
    have hbB := hV_bdy j ⟨vB, hvB_mem⟩
    simp only [hk01, ↓reduceIte, hvB, mul_one, mul_zero, sub_zero, add_zero] at hbB
    have h1 : V j R₁ = K.1 0 0 * V j R₂ + K.1 0 1 * (R₂ * deriv (V j) R₂) := by
      have hmul := congrArg (· * K.1 0 1) hbB
      field_simp at hmul
      linarith
    obtain ⟨vA, hvA⟩ := TauCeti.W1p.intervalTraceL_surjective (p := 2) hab (1, 0)
    have hvA_mem : vA ∈ Vsub := by change coupMap vA = 0; simp [coupMap, hk01]
    have hbA := hV_bdy j ⟨vA, hvA_mem⟩
    simp only [hk01, ↓reduceIte, hvA, mul_one, mul_zero, add_zero, zero_add] at hbA
    have h2 : R₁ * deriv (V j) R₁ = K.1 1 0 * V j R₂ + K.1 1 1 * (R₂ * deriv (V j) R₂) := by
      have hmul := congrArg (· * K.1 0 1) hbA
      field_simp at hmul
      rw [h1] at hmul
      have hdet' : K.1 1 1 * K.1 0 0 - 1 = K.1 0 1 * K.1 1 0 := by linarith
      have hprod : K.1 0 1 * (R₁ * deriv (V j) R₁) =
          K.1 0 1 * (K.1 1 0 * V j R₂ + K.1 1 1 * (R₂ * deriv (V j) R₂)) := by
        calc
          K.1 0 1 * (R₁ * deriv (V j) R₁)
              = (K.1 1 1 * K.1 0 0 - 1) * V j R₂ +
                  K.1 1 1 * (K.1 0 1 * (R₂ * deriv (V j) R₂)) := by linarith
          _ = (K.1 0 1 * K.1 1 0) * V j R₂ +
                K.1 1 1 * (K.1 0 1 * (R₂ * deriv (V j) R₂)) := by rw [hdet']
          _ = K.1 0 1 * (K.1 1 0 * V j R₂ + K.1 1 1 * (R₂ * deriv (V j) R₂)) := by ring
      exact mul_left_cancel₀ hk01 hprod
    exact ⟨h1, h2⟩

end Papers.arxiv_2311_18308

end
