module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.RicciRemaindersOrbit
public import Papers.arxiv_2302_06095.O3Witness
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.PosDef

/-!
# Concrete Counterexamples for Source Discrepancies in `arXiv:2302.06095v2`

This module proves compiling counterexamples on genuine compact semisimple $O(3)$ gauge-slice
charts for all statement discrepancies and index errors in `arXiv:2302.06095v2` under standard
Lean axioms:

1. **Rank deficiency (`main.tex` line 385)**: whenever `0 < nG`, on every `GaugeSlice` and every
   `x ∈ fullDomain S` (including $\chi = 0$), `projPPerpP`, `projPPerp`, `horizSchurMatrix`, and
   `adaptedMetric` have determinant `0` (in particular $\det(P_\perp)^A_B \ne 1$), instantiated
   at `o3BasePoint` on `o3GaugeSlice`.
2. **Non-vanishing individual mixed traces (`main.tex` lines 1683–1689, 1761–1763, 1795–1797)**:
   on `o3FlatSlice` at `o3CounterPoint`, $\sum_p \check\Gamma^p_{p0} = 1/5 \ne 0$ and
   $\sum_B \check\Gamma^B_{B0} = -1/5 \ne 0$ individually even though their sum vanishes.
3. **Asymmetric literal `metric2c` (`main.tex` lines 318, 357)**: `adaptedMetricLiteral318`
   omits $(P_\perp)^C_B$ in its bottom-left block, violating symmetry (`-1 ≠ -1/2`) and
   eq. line 357 (`1 ≠ 1/2`) on `o3GaugeSlice` at `o3BasePoint`.
4. **Appendix A index errors (`main.tex` lines 1574, 1610)**: literal eq. `(C)` (`K^R_{\mu,n}`
   instead of `K^R_{\mu,D}`) evaluates to `-1/3 ≠ 0`, and literal Killing relation `II`
   (`K^R_{\alpha,q}` instead of `K^r_{\alpha,q}`) evaluates to `-1 ≠ 0` at `o3BasePoint`.
5. **Section 3.3 `PV` contraction index error (`main.tex` line 1411)**: literal eq. line 1411
   prints upper index `E` in `{}^{\mathrm H}\Gamma^E_{bE}`, giving `0` instead of `-(85 / 216)`
   at `o3BasePoint` (repaired in `RicciRemaindersBlocks.sum_PV_checkGamma_inr_diag`).

## Main declarations

- `det_projPPerpP_eq_zero`, `det_projPPerp_eq_zero`, `det_horizSchurMatrix_eq_zero`,
  `det_adaptedMetric_eq_zero`, `projPPerpP_o3BasePoint_det_ne_one`,
  `adaptedMetric_o3BasePoint_det_eq_zero`.
- `o3FlatSlice`, `o3CounterPoint`, `sum_checkGamma_inl_V_diag_inr_counterexample`,
  `sum_checkGamma_inl_P_diag_inr_counterexample`.
- `adaptedMetricLiteral318`, `adaptedMetricLiteral318_not_isSymm_o3BasePoint`,
  `adaptedMetricPseudoInv_mul_adaptedMetricLiteral318_ne_o3BasePoint`.
- `appA_caseC_1574_counterexample`, `appA_killing_caseII_1610_counterexample`.
- `checkRicciRemainder_PV_1411_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 2 (lines 318, 357, 385), Section 3.3 (line 1411), Appendix A (lines 1574, 1610),
  Appendix B (lines 1683–1689, 1761–1763, 1795–1797).

## Formalization notes

- Disproves the literal printed statements of `main.tex` lines 318, 357, 385, 1411, 1574, 1610,
  and 1683–1689 / 1761–1763 / 1795–1797 under all standing assumptions on $O(3)$ charts.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Filter Manifold Matrix TauCeti Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section RankDeficiency

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

/-! ### 1. Rank deficiency of `projPPerpP`, `projPPerp`, `horizSchurMatrix`, `adaptedMetric` -/

/-- Whenever $0 < n_{\mathcal G}$, the $\mathcal P$-block slice-tangent projector
`(projPPerpP S x)` is singular at every point `x ∈ fullDomain S`, contradicting `main.tex`
line 385 (`det(P_\perp)^A_B = 1`). -/
theorem det_projPPerpP_eq_zero (S : GaugeSlice I_G G nP nV nG) (hnG : 0 < nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) : (projPPerpP S x).det = 0 := by
  let α₀ : Fin nG := ⟨0, hnG⟩
  let v : Fin nP → ℝ := fun A ↦ chiGrad S x α₀ A
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hv0 : v ≠ 0 := by
    intro hv
    have hfp_row : ∀ μ : Fin nG, fpMatrix S x α₀ μ = 0 := fun μ ↦ by
      rw [fpMatrix_apply]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      have hA : chiGrad S x α₀ A = 0 := congrFun hv A
      rw [hA, mul_zero]
    have h1 := congrFun (congrFun (fpMatrix_mul_fpMatrixInv S hxP) α₀) α₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ μ : Fin nG, fpMatrix S x α₀ μ * fpMatrixInv S x μ α₀ = 0 :=
      Finset.sum_eq_zero fun μ _ ↦ by rw [hfp_row μ, zero_mul]
    linarith
  have hker : v ᵥ* projPPerpP S x = 0 := by
    ext B
    simpa [Matrix.vecMul, dotProduct, v] using sum_chiGrad_mul_projPPerpP S hx α₀ B
  by_contra hdet
  have hunit : IsUnit (projPPerpP S x).det := isUnit_iff_ne_zero.mpr hdet
  have hv_eq_zero : v = 0 := by
    calc v = v ᵥ* 1 := (Matrix.vecMul_one v).symm
      _ = v ᵥ* (projPPerpP S x * (projPPerpP S x)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hunit]
      _ = (v ᵥ* projPPerpP S x) ᵥ* (projPPerpP S x)⁻¹ := (Matrix.vecMul_vecMul ..).symm
      _ = 0 := by rw [hker, Matrix.zero_vecMul]
  exact hv0 hv_eq_zero

/-- Whenever $0 < n_{\mathcal G}$, the full block slice-tangent projector `(projPPerp S x)` is
singular at every `x ∈ fullDomain S`. -/
theorem det_projPPerp_eq_zero (S : GaugeSlice I_G G nP nV nG) (hnG : 0 < nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) : (projPPerp S x).det = 0 := by
  rw [projPPerp_def, Matrix.det_fromBlocks_zero₂₁, det_projPPerpP_eq_zero S hnG hx, zero_mul]

/-- Whenever $0 < n_{\mathcal G}$, the slice-projected horizontal Schur matrix
`(horizSchurMatrix S x)` is singular at every `x ∈ fullDomain S`. -/
theorem det_horizSchurMatrix_eq_zero (S : GaugeSlice I_G G nP nV nG) (hnG : 0 < nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) : (horizSchurMatrix S x).det = 0 := by
  rw [horizSchurMatrix_def, Matrix.det_mul, Matrix.det_mul, det_projPPerp_eq_zero S hnG hx,
    mul_zero]

/-- Whenever $0 < n_{\mathcal G}$, the adapted bundle metric `(adaptedMetric S x uBar)` is
singular at every `x ∈ fullDomain S` and for every `uBar : Matrix (Fin nG) (Fin nG) ℝ`,
contradicting `main.tex` line 385. -/
theorem det_adaptedMetric_eq_zero (S : GaugeSlice I_G G nP nV nG) (hnG : 0 < nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (uBar : Matrix (Fin nG) (Fin nG) ℝ) :
    (adaptedMetric S x uBar).det = 0 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (det_projPPerp_eq_zero S hnG hx)
  let w : BundleIdx nP nV nG → ℝ := Sum.elim v 0
  have hw0 : w ≠ 0 := fun hw ↦ hv0 <| by
    ext I
    exact congrFun hw (Sum.inl I)
  have hw : adaptedMetric S x uBar *ᵥ w = 0 := by
    ext J
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hR : ∑ α : Fin nG, adaptedMetric S x uBar J (Sum.inr α) * w (Sum.inr α) = 0 := by
      simp [w]
    rw [hR, add_zero]
    cases J with
    | inl A =>
      change ∑ I : Idx nP nV, adaptedMetric S x uBar (Sum.inl A) (Sum.inl I) * v I = 0
      simp_rw [adaptedMetric_inl_inl]
      have hmul : (∑ I : Idx nP nV,
          ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) A I * v I) =
          (((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) *ᵥ v) A := rfl
      rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Pi.zero_apply]
    | inr β =>
      change ∑ I : Idx nP nV, adaptedMetric S x uBar (Sum.inr β) (Sum.inl I) * v I = 0
      simp_rw [adaptedMetric_inr_inl, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun C _ ↦ ?_
      have hcol : ∑ I : Idx nP nV, projPPerp S x C I * v I = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hv C
      have hfac : (∑ I : Idx nP nV, ∑ D : Idx nP nV, ∑ ν : Fin nG,
          projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν β * v I) =
          (∑ I : Idx nP nV, projPPerp S x C I * v I) *
            ∑ D : Idx nP nV, ∑ ν : Fin nG,
              metricFull S x C D * killingFull S ν x D * uBar ν β := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ν _ ↦ by ring
      rw [hfac, hcol, zero_mul]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw0, hw⟩

end RankDeficiency

/-- On `o3GaugeSlice` at `o3BasePoint` (which satisfies `o3Chi_basePoint` on $\Sigma$),
$\det(P_\perp)^A_B(x_0) = 0$. -/
theorem projPPerpP_o3BasePoint_det_eq_zero :
    (projPPerpP o3GaugeSlice o3BasePoint).det = 0 :=
  det_projPPerpP_eq_zero o3GaugeSlice (by norm_num) o3BasePoint_mem_fullDomain

/-- Concrete counterexample to `main.tex` line 385: at `o3BasePoint` on the gauge-fixing surface
$\Sigma = \{\chi = 0\}$, $\det(P_\perp)^A_B(x_0) \ne 1$. -/
theorem projPPerpP_o3BasePoint_det_ne_one :
    (projPPerpP o3GaugeSlice o3BasePoint).det ≠ 1 := by
  rw [projPPerpP_o3BasePoint_det_eq_zero]
  norm_num

/-- Concrete counterexample to `main.tex` line 385: at `o3BasePoint` on the gauge-fixing surface
$\Sigma = \{\chi = 0\}$, $\det \tilde G_{\mathcal A \mathcal B}(x_0) = 0$ for every `uBar`. -/
theorem adaptedMetric_o3BasePoint_det_eq_zero (uBar : Matrix (Fin 3) (Fin 3) ℝ) :
    (adaptedMetric o3GaugeSlice o3BasePoint uBar).det = 0 :=
  det_adaptedMetric_eq_zero o3GaugeSlice (by norm_num) o3BasePoint_mem_fullDomain uBar

/-! ### 2. Concrete flat-slice `O3` chart `o3FlatSlice` and mixed-trace counterexample -/

private def o3FlatSo3Mat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => Matrix.single 2 1 1 - Matrix.single 1 2 1
  | 1 => Matrix.single 0 2 1 - Matrix.single 2 0 1
  | 2 => Matrix.single 1 0 1 - Matrix.single 0 1 1

private def o3FlatEps (γ α β : Fin 3) : ℝ :=
  if (α = 0 ∧ β = 1 ∧ γ = 2) ∨ (α = 1 ∧ β = 2 ∧ γ = 0) ∨ (α = 2 ∧ β = 0 ∧ γ = 1) then 1
  else if (α = 1 ∧ β = 0 ∧ γ = 2) ∨ (α = 2 ∧ β = 1 ∧ γ = 0) ∨ (α = 0 ∧ β = 2 ∧ γ = 1) then -1
  else 0

private theorem o3FlatSo3Mat_commutator (α β : Fin 3) :
    o3FlatSo3Mat α * o3FlatSo3Mat β - o3FlatSo3Mat β * o3FlatSo3Mat α =
      ∑ γ, o3FlatEps γ α β • o3FlatSo3Mat γ := by
  ext i j
  fin_cases α <;> fin_cases β <;> fin_cases i <;> fin_cases j <;>
    simp [o3FlatSo3Mat, o3FlatEps, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_three]

private def o3FlatRepGenV (μ : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  -o3FlatSo3Mat μ

private abbrev o3FlatFin6Equiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
  finSumFinEquiv (m := 3) (n := 3)

private def o3FlatKillingPBlock (μ : Fin 3) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex o3FlatFin6Equiv o3FlatFin6Equiv
    (Matrix.fromBlocks (o3FlatRepGenV μ) 0 0 (o3FlatRepGenV μ))

private def o3FlatKillingP (μ : Fin 3) (Q : Fin 6 → ℝ) : Fin 6 → ℝ :=
  o3FlatKillingPBlock μ *ᵥ Q

private def o3FlatChi (Q : Fin 6 → ℝ) : Fin 3 → ℝ
  | 0 => Q 5
  | 1 => Q 2
  | 2 => Q 1

private def o3FlatOrbitMetricPMat (Q : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun μ ν ↦ ∑ A : Fin 6, ∑ B : Fin 6,
    o3FlatKillingP μ Q A * (1 : Matrix (Fin 6) (Fin 6) ℝ) A B * o3FlatKillingP ν Q B

private def o3FlatFpMat (Q : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun α μ ↦ ∑ A : Fin 6,
    o3FlatKillingP μ Q A * pderiv A (fun Q' ↦ o3FlatChi Q' α) Q

private def o3FlatDomain : Set (Fin 6 → ℝ) :=
  {Q : Fin 6 → ℝ | (o3FlatOrbitMetricPMat Q).PosDef ∧ IsUnit (o3FlatFpMat Q)}

private theorem pderiv_o3FlatChi (α : Fin 3) (A : Fin 6) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3FlatChi Q' α) Q =
      match α with
      | 0 => if A = 5 then 1 else 0
      | 1 => if A = 2 then 1 else 0
      | 2 => if A = 1 then 1 else 0 := by
  fin_cases α <;> exact pderiv_coord A _ Q

private theorem pderiv_o3FlatKillingP (A B : Fin 6) (μ : Fin 3) (Q : Fin 6 → ℝ) :
    pderiv A (fun Q' ↦ o3FlatKillingP μ Q' B) Q = o3FlatKillingPBlock μ B A := by
  have heq : (fun Q' ↦ o3FlatKillingP μ Q' B) =
      fun Q' ↦ ∑ C : Fin 6, o3FlatKillingPBlock μ B C * Q' C := by
    ext Q'; simp [o3FlatKillingP, Matrix.mulVec, dotProduct]
  rw [heq, pderiv_sum Finset.univ A
    (fun C _ ↦ (differentiableAt_const _).mul (differentiableAt_apply C Q))]
  simp [pderiv_const_mul]

private theorem o3FlatRepGenV_transpose (μ : Fin 3) :
    (o3FlatRepGenV μ)ᵀ = -o3FlatRepGenV μ := by
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [o3FlatRepGenV, o3FlatSo3Mat, Matrix.transpose_apply]

private theorem o3FlatKillingPBlock_transpose (μ : Fin 3) :
    (o3FlatKillingPBlock μ)ᵀ = -o3FlatKillingPBlock μ := by
  ext A B
  simp only [o3FlatKillingPBlock, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.neg_apply]
  rcases o3FlatFin6Equiv.symm A with i | i <;> rcases o3FlatFin6Equiv.symm B with j | j <;>
    simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (o3FlatRepGenV_transpose μ) i) j
  · simpa [Matrix.transpose_apply] using congrFun (congrFun (o3FlatRepGenV_transpose μ) i) j

private theorem o3FlatKillingPBlock_skew (μ : Fin 3) (A B : Fin 6) :
    o3FlatKillingPBlock μ B A + o3FlatKillingPBlock μ A B = 0 := by
  have h := congrFun (congrFun (o3FlatKillingPBlock_transpose μ) A) B
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

private theorem o3FlatRepGenV_bracket (μ ν : Fin 3) :
    o3FlatRepGenV ν * o3FlatRepGenV μ - o3FlatRepGenV μ * o3FlatRepGenV ν =
      ∑ σ, structConst o3Basis σ μ ν • o3FlatRepGenV σ := by
  simp only [o3FlatRepGenV, neg_mul, mul_neg, neg_neg, smul_neg, Finset.sum_neg_distrib,
    structConst_o3Basis]
  have h := o3FlatSo3Mat_commutator μ ν
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sub_apply, Matrix.neg_apply, o3FlatEps] at hij ⊢
  linarith

private theorem o3FlatKillingPBlock_commutator (μ ν : Fin 3) :
    o3FlatKillingPBlock ν * o3FlatKillingPBlock μ -
        o3FlatKillingPBlock μ * o3FlatKillingPBlock ν =
      ∑ σ, structConst o3Basis σ μ ν • o3FlatKillingPBlock σ := by
  let e : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ ≃ₐ[ℝ] Matrix (Fin 6) (Fin 6) ℝ :=
    Matrix.reindexAlgEquiv ℝ ℝ o3FlatFin6Equiv
  have hblock : ∀ τ, o3FlatKillingPBlock τ =
      e (Matrix.fromBlocks (o3FlatRepGenV τ) 0 0 (o3FlatRepGenV τ)) := fun _ ↦ rfl
  simp only [hblock, ← map_mul, ← map_sub, ← map_smul, ← map_sum]
  congr 1
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have hbr := o3FlatRepGenV_bracket μ ν
  ext i j
  cases i with
  | inl a =>
    cases j with
    | inl b => simpa [Matrix.sum_apply] using congrFun (congrFun hbr a) b
    | inr b => simp [Matrix.sum_apply]
  | inr a =>
    cases j with
    | inl b => simp [Matrix.sum_apply]
    | inr b => simpa [Matrix.sum_apply] using congrFun (congrFun hbr a) b

private theorem isHermitian_o3FlatOrbitMetricPMat (Q : Fin 6 → ℝ) :
    (o3FlatOrbitMetricPMat Q).IsHermitian := by
  ext μ ν
  simp only [Matrix.conjTranspose_apply, star_trivial, o3FlatOrbitMetricPMat, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  have h1 : (1 : Matrix (Fin 6) (Fin 6) ℝ) A B = (1 : Matrix (Fin 6) (Fin 6) ℝ) B A := by
    simp [Matrix.one_apply, eq_comm]
  rw [h1]; ring

private theorem contDiff_o3FlatKillingP {n : WithTop ℕ∞} (μ : Fin 3) (A : Fin 6) :
    ContDiff ℝ n (fun Q : Fin 6 → ℝ ↦ o3FlatKillingP μ Q A) := by
  have heq : (fun Q : Fin 6 → ℝ ↦ o3FlatKillingP μ Q A) =
      fun Q ↦ ∑ B : Fin 6, o3FlatKillingPBlock μ A B * Q B := by
    ext Q; simp [o3FlatKillingP, Matrix.mulVec, dotProduct]
  rw [heq]
  exact ContDiff.sum fun B _ ↦ contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) B)

private theorem isOpen_o3FlatDomain : IsOpen o3FlatDomain := by
  have hcont_orb : Continuous (fun Q : Fin 6 → ℝ ↦
      (⟨o3FlatOrbitMetricPMat Q, isHermitian_o3FlatOrbitMetricPMat Q⟩ :
        selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ))) := by
    refine Continuous.subtype_mk (continuous_matrix fun μ ν ↦ ?_) _
    simp only [o3FlatOrbitMetricPMat, Matrix.of_apply]
    exact (ContDiff.sum (n := 0) fun A _ ↦ ContDiff.sum fun B _ ↦
      ((contDiff_o3FlatKillingP μ A).mul contDiff_const).mul
        (contDiff_o3FlatKillingP ν B)).continuous
  have hopen1 : IsOpen {Q : Fin 6 → ℝ | (o3FlatOrbitMetricPMat Q).PosDef} :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin 3) (𝕜 := ℝ)).preimage hcont_orb
  have hcont_fp : Continuous o3FlatFpMat := by
    refine continuous_matrix fun α μ ↦ ?_
    simp only [o3FlatFpMat, Matrix.of_apply]
    simp_rw [pderiv_o3FlatChi]
    exact (ContDiff.sum (n := 0) fun A _ ↦
      (contDiff_o3FlatKillingP μ A).mul contDiff_const).continuous
  have hopen2 : IsOpen {Q : Fin 6 → ℝ | IsUnit (o3FlatFpMat Q)} := by
    have heq : {Q : Fin 6 → ℝ | IsUnit (o3FlatFpMat Q)} =
        {Q : Fin 6 → ℝ | (o3FlatFpMat Q).det ≠ 0} := by
      ext Q; simp [Matrix.isUnit_iff_isUnit_det]
    rw [heq]
    exact isOpen_ne.preimage hcont_fp.matrix_det
  exact hopen1.inter hopen2

/-- Concrete principal-bundle gauge-fixing chart `o3FlatSlice` for $G = O(3)$ on
$\mathbb R^6 \times \mathbb R^3$ with flat gauge-fixing surface
$\chi(Q) = (Q_5, Q_2, Q_1)$. -/
def o3FlatSlice : GaugeSlice o3Model O3 6 3 3 where
  basis := o3Basis
  domain := o3FlatDomain
  isOpen_domain := isOpen_o3FlatDomain
  metricP := fun _ ↦ 1
  contDiffOn_metricP := fun _ _ ↦ contDiffOn_const
  posDef_metricP := fun _ _ ↦ Matrix.PosDef.one
  metricV := 1
  posDef_metricV := Matrix.PosDef.one
  killingP := o3FlatKillingP
  contDiffOn_killingP := fun μ A ↦ (contDiff_o3FlatKillingP μ A).contDiffOn
  repGenV := o3FlatRepGenV
  killing_metricP := fun Q _ μ A B ↦ by
    simp only [pderiv_const, mul_zero, Finset.sum_const_zero, zero_add, pderiv_o3FlatKillingP,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact o3FlatKillingPBlock_skew μ A B
  killing_metricV := fun μ ↦ by
    rw [Matrix.mul_one, Matrix.one_mul, o3FlatRepGenV_transpose, neg_add_cancel]
  killingP_bracket := fun Q _ μ ν A ↦ by
    simp only [pderiv_o3FlatKillingP]
    have hcomm := congrFun (congrFun (o3FlatKillingPBlock_commutator μ ν) A)
    calc ∑ D : Fin 6, (o3FlatKillingP μ Q D * o3FlatKillingPBlock ν A D -
            o3FlatKillingP ν Q D * o3FlatKillingPBlock μ A D)
        = ∑ E : Fin 6, (o3FlatKillingPBlock ν * o3FlatKillingPBlock μ -
            o3FlatKillingPBlock μ * o3FlatKillingPBlock ν) A E * Q E := by
          simp only [o3FlatKillingP, Matrix.mulVec, dotProduct, Finset.sum_mul, Matrix.sub_apply,
            Matrix.mul_apply, sub_mul]
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          congr 1 <;>
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring
      _ = ∑ E : Fin 6, (∑ σ : Fin 3, structConst o3Basis σ μ ν •
            o3FlatKillingPBlock σ) A E * Q E := by
          refine Finset.sum_congr rfl fun E _ ↦ by rw [hcomm E]
      _ = ∑ σ : Fin 3, structConst o3Basis σ μ ν * o3FlatKillingP σ Q A := by
          simp only [o3FlatKillingP, Matrix.mulVec, dotProduct, Matrix.sum_apply,
            Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun E _ ↦ by ring
  repGenV_bracket := o3FlatRepGenV_bracket
  posDef_orbitMetricP := fun Q hQ ↦ hQ.1
  chi := o3FlatChi
  contDiffOn_chi := fun α ↦ by
    fin_cases α
    · exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 5).contDiffOn
    · exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2).contDiffOn
    · exact (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 1).contDiffOn
  isUnit_fpMatrix := fun Q hQ ↦ hQ.2

/-- Witness point `o3CounterPoint = ((1,0,0), (0,1,0); (0,1,1)) ∈ ℝ⁶ × ℝ³` on the flat gauge
slice `o3FlatSlice`. -/
def o3CounterPoint : CoordSpace 6 3 :=
  mkCoord ![1, 0, 0, 0, 1, 0] ![0, 1, 1]

/-- Defining formula for `o3CounterPoint`. -/
theorem o3CounterPoint_def :
    o3CounterPoint = mkCoord ![1, 0, 0, 0, 1, 0] ![0, 1, 1] := by
  rw [o3CounterPoint]

private theorem coordP_o3CounterPoint : coordP o3CounterPoint = ![1, 0, 0, 0, 1, 0] := by
  rw [o3CounterPoint_def, coordP_mkCoord]

private theorem coordV_o3CounterPoint : coordV o3CounterPoint = ![0, 1, 1] := by
  rw [o3CounterPoint_def, coordV_mkCoord]

private theorem o3FlatFin6Equiv_symm_vals :
    o3FlatFin6Equiv.symm 0 = Sum.inl 0 ∧ o3FlatFin6Equiv.symm 1 = Sum.inl 1 ∧
    o3FlatFin6Equiv.symm 2 = Sum.inl 2 ∧ o3FlatFin6Equiv.symm 3 = Sum.inr 0 ∧
    o3FlatFin6Equiv.symm 4 = Sum.inr 1 ∧ o3FlatFin6Equiv.symm 5 = Sum.inr 2 := by
  decide

private theorem o3FlatKillingP_apply_explicit (μ : Fin 3) (Q : Fin 6 → ℝ) (A : Fin 6) :
    o3FlatKillingP μ Q A =
      match μ, A with
      | 0, 1 => Q 2
      | 0, 2 => -Q 1
      | 0, 4 => Q 5
      | 0, 5 => -Q 4
      | 1, 0 => -Q 2
      | 1, 2 => Q 0
      | 1, 3 => -Q 5
      | 1, 5 => Q 3
      | 2, 0 => Q 1
      | 2, 1 => -Q 0
      | 2, 3 => Q 4
      | 2, 4 => -Q 3
      | _, _ => 0 := by
  rcases o3FlatFin6Equiv_symm_vals with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases μ <;> fin_cases A <;>
    simp [o3FlatKillingP, Matrix.mulVec, dotProduct, Fin.sum_univ_six, o3FlatKillingPBlock,
      h0, h1, h2, h3, h4, h5, o3FlatRepGenV, o3FlatSo3Mat]

private theorem o3FlatKillingP_counterPoint (μ : Fin 3) :
    o3FlatKillingP μ (coordP o3CounterPoint) =
      match μ with
      | 0 => ![0, 0, 0, 0, 0, -1]
      | 1 => ![0, 0, 1, 0, 0, 0]
      | 2 => ![0, -1, 0, 1, 0, 0] := by
  ext A
  rw [o3FlatKillingP_apply_explicit, coordP_o3CounterPoint]
  fin_cases μ <;> fin_cases A <;> simp

private theorem killingV_o3Flat_explicit (μ : Fin 3) (f : Fin 3 → ℝ) (a : Fin 3) :
    killingV o3FlatSlice μ f a =
      match μ, a with
      | 0, 1 => f 2
      | 0, 2 => -f 1
      | 1, 0 => -f 2
      | 1, 2 => f 0
      | 2, 0 => f 1
      | 2, 1 => -f 0
      | _, _ => 0 := by
  fin_cases μ <;> fin_cases a <;>
    simp [killingV_apply, o3FlatSlice, o3FlatRepGenV, o3FlatSo3Mat, Matrix.single_apply]

private theorem killingV_o3CounterPoint (μ : Fin 3) :
    killingV o3FlatSlice μ (coordV o3CounterPoint) =
      match μ with
      | 0 => ![0, 1, -1]
      | 1 => ![-1, 0, 0]
      | 2 => ![1, 0, 0] := by
  ext a
  rw [killingV_o3Flat_explicit, coordV_o3CounterPoint]
  fin_cases μ <;> fin_cases a <;> simp

private theorem o3FlatOrbitMetricPMat_counterPoint :
    o3FlatOrbitMetricPMat (coordP o3CounterPoint) = Matrix.diagonal ![1, 1, 2] := by
  ext μ ν
  simp only [o3FlatOrbitMetricPMat, Matrix.of_apply, o3FlatKillingP_counterPoint]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_six]; norm_num

private theorem o3FlatFpMat_counterPoint :
    o3FlatFpMat (coordP o3CounterPoint) = Matrix.diagonal ![-1, 1, -1] := by
  ext α μ
  simp only [o3FlatFpMat, Matrix.of_apply, o3FlatKillingP_counterPoint, pderiv_o3FlatChi]
  fin_cases α <;> fin_cases μ <;> simp

/-- `o3CounterPoint` belongs to the open chart domain `fullDomain o3FlatSlice`. -/
theorem o3CounterPoint_mem_fullDomain : o3CounterPoint ∈ fullDomain o3FlatSlice := by
  rw [mem_fullDomain]
  refine ⟨?_, ?_⟩
  · rw [o3FlatOrbitMetricPMat_counterPoint]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  · rw [o3FlatFpMat_counterPoint, Matrix.isUnit_diagonal]
    refine Pi.isUnit_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp

/-- `o3CounterPoint` lies on the flat gauge-fixing surface $\chi = 0$. -/
theorem o3FlatSlice_chi_counterPoint : o3FlatSlice.chi (coordP o3CounterPoint) = 0 := by
  rw [coordP_o3CounterPoint]
  ext α
  fin_cases α <;> simp [o3FlatSlice, o3FlatChi]

/-- Exact orbit metric at `o3CounterPoint` on `o3FlatSlice`. -/
theorem orbitMetric_o3CounterPoint :
    orbitMetric o3FlatSlice o3CounterPoint = !![3, 0, 0; 0, 2, -1; 0, -1, 3] := by
  have hP : orbitMetricP o3FlatSlice o3CounterPoint = Matrix.diagonal ![1, 1, 2] := by
    rw [orbitMetricP_def]
    exact o3FlatOrbitMetricPMat_counterPoint
  have hV : orbitMetricV o3FlatSlice o3CounterPoint = !![2, 0, 0; 0, 1, -1; 0, -1, 1] := by
    ext μ ν
    simp only [orbitMetricV_apply]
    simp_rw [killingV_o3CounterPoint]
    fin_cases μ <;> fin_cases ν <;>
      simp [Fin.sum_univ_three, o3FlatSlice, Matrix.one_apply]; norm_num
  rw [orbitMetric_def, hP, hV]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp <;> norm_num

/-- Exact inverse orbit metric at `o3CounterPoint` on `o3FlatSlice`. -/
theorem orbitMetricInv_o3CounterPoint :
    orbitMetricInv o3FlatSlice o3CounterPoint =
      !![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] := by
  rw [orbitMetricInv_def, orbitMetric_o3CounterPoint]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private theorem chiGrad_o3Flat (x : CoordSpace 6 3) (α : Fin 3) (A : Fin 6) :
    chiGrad o3FlatSlice x α A =
      match α with
      | 0 => if A = 5 then 1 else 0
      | 1 => if A = 2 then 1 else 0
      | 2 => if A = 1 then 1 else 0 := by
  rw [chiGrad_eq_pderiv_coordP]
  exact pderiv_o3FlatChi α A (coordP x)

private theorem fpMatrix_o3Flat_eq (x : CoordSpace 6 3) :
    fpMatrix o3FlatSlice x = o3FlatFpMat (coordP x) := by
  ext α μ
  rw [fpMatrix_apply, o3FlatFpMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [chiGrad_eq_pderiv_coordP]
  rfl

private theorem fpMatrixInv_o3CounterPoint :
    fpMatrixInv o3FlatSlice o3CounterPoint = Matrix.diagonal ![-1, 1, -1] := by
  rw [fpMatrixInv_def, fpMatrix_o3Flat_eq, o3FlatFpMat_counterPoint]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]

private theorem lambdaMat_o3CounterPoint (ν : Fin 3) (E : Fin 6) :
    lambdaMat o3FlatSlice o3CounterPoint ν E =
      match ν with
      | 0 => if E = 5 then -1 else 0
      | 1 => if E = 2 then 1 else 0
      | 2 => if E = 1 then -1 else 0 := by
  rw [lambdaMat_def, fpMatrixInv_o3CounterPoint]
  simp only [chiGrad_o3Flat, Matrix.diagonal_apply]
  fin_cases ν <;> fin_cases E <;> simp

private theorem projN_o3CounterPoint_inl_inl (A B : Fin 6) :
    projN o3FlatSlice o3CounterPoint (Sum.inl A) (Sum.inl B) =
      if (A = 0 ∧ B = 0) ∨ (A = 3 ∧ B = 1) ∨ (A = 3 ∧ B = 3) ∨
         (A = 4 ∧ B = 4) then 1 else 0 := by
  rw [projN_inl_inl]
  change (if A = B then (1 : ℝ) else 0) -
    ∑ α : Fin 3, o3FlatKillingP α (coordP o3CounterPoint) A *
      lambdaMat o3FlatSlice o3CounterPoint α B = _
  simp only [o3FlatKillingP_counterPoint, lambdaMat_o3CounterPoint]
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_three]

private theorem projN_o3CounterPoint_inr_inl (p : Fin 3) (B : Fin 6) :
    projN o3FlatSlice o3CounterPoint (Sum.inr p) (Sum.inl B) =
      if (p = 0 ∧ B = 1) ∨ (p = 0 ∧ B = 2) ∨ (p = 1 ∧ B = 5) then 1
      else if p = 2 ∧ B = 5 then -1
      else 0 := by
  rw [projN_inr_inl]
  simp only [killingV_o3CounterPoint, lambdaMat_o3CounterPoint]
  fin_cases p <;> fin_cases B <;> simp [Fin.sum_univ_three]

/-- Exact mixed $\mathcal P\text{–}\mathcal V$ block $h^{Ep}$ of `horizMetricInv` at
`o3CounterPoint` on `o3FlatSlice`: the sole nonzero entry is $h^{3,0} = 1$. -/
theorem horizMetricInv_o3CounterPoint_inl_inr (E : Fin 6) (p : Fin 3) :
    horizMetricInv o3FlatSlice o3CounterPoint (Sum.inl E) (Sum.inr p) =
      if E = 3 ∧ p = 0 then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inl_inr, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero]
  have hm : (o3FlatSlice.metricP (coordP o3CounterPoint))⁻¹ = 1 := by simp [o3FlatSlice]
  rw [hm]
  simp only [projN_o3CounterPoint_inl_inl, projN_o3CounterPoint_inr_inl, Matrix.one_apply]
  fin_cases E <;> fin_cases p <;> simp [Fin.sum_univ_six]

/-- Exact $\mathcal P$-component `mechConn o3FlatSlice o3CounterPoint ν (Sum.inl 3)`. -/
theorem mechConn_o3CounterPoint_inl_3 (ν : Fin 3) :
    mechConn o3FlatSlice o3CounterPoint ν (Sum.inl 3) =
      match ν with
      | 0 => 0
      | 1 => 1 / 5
      | 2 => 2 / 5 := by
  rw [mechConn_def]
  simp only [Fintype.sum_sum_type, metricFull_inl_inl, metricFull_inr_inl, mul_zero,
    Finset.sum_const_zero, add_zero, killingFull_inl]
  have hm : ∀ A : Fin 6, o3FlatSlice.metricP (coordP o3CounterPoint) A 3 =
      if A = 3 then 1 else 0 := fun A ↦ by simp [o3FlatSlice, Matrix.one_apply]
  simp only [hm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    orbitMetricInv_o3CounterPoint]
  change ∑ μ : Fin 3, !![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] ν μ *
      o3FlatKillingP μ (coordP o3CounterPoint) 3 = _
  simp only [o3FlatKillingP_counterPoint]
  fin_cases ν <;> simp [Fin.sum_univ_three]

/-- Exact $\mathcal V$-component `mechConn o3FlatSlice o3CounterPoint ν (Sum.inr 0)`. -/
theorem mechConn_o3CounterPoint_inr_0 (ν : Fin 3) :
    mechConn o3FlatSlice o3CounterPoint ν (Sum.inr 0) =
      match ν with
      | 0 => 0
      | 1 => -(2 / 5)
      | 2 => 1 / 5 := by
  rw [mechConn_def]
  simp only [Fintype.sum_sum_type, metricFull_inl_inr, metricFull_inr_inr, mul_zero,
    Finset.sum_const_zero, zero_add, killingFull_inr]
  have hm : ∀ a : Fin 3, o3FlatSlice.metricV a 0 = if a = 0 then 1 else 0 := fun a ↦ by
    simp [o3FlatSlice, Matrix.one_apply]
  simp only [hm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    orbitMetricInv_o3CounterPoint, killingV_o3CounterPoint]
  fin_cases ν <;> simp [Fin.sum_univ_three] <;> norm_num

private lemma diffAt_killingFull_o3Flat (μ : Fin 3) (A : Idx 6 3) :
    DifferentiableAt ℝ (fun y ↦ killingFull o3FlatSlice μ y A) o3CounterPoint :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain o3FlatSlice) (by norm_num)
    (contDiffOn_killingFull_entry o3FlatSlice μ A) o3CounterPoint_mem_fullDomain

private lemma diffAt_orbitMetric_o3Flat (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ orbitMetric o3FlatSlice y i j) o3CounterPoint :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain o3FlatSlice) (by norm_num)
    (contDiffOn_orbitMetric_entry o3FlatSlice i j) o3CounterPoint_mem_fullDomain

private lemma diffAt_orbitMetricInv_o3Flat (α β : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ orbitMetricInv o3FlatSlice y α β) o3CounterPoint :=
  differentiableAt_of_contDiffOn (isOpen_fullDomain o3FlatSlice) (by norm_num)
    (contDiffOn_orbitMetricInv_entry o3FlatSlice α β) o3CounterPoint_mem_fullDomain

private theorem pderiv_orbitMetric_inl_3_zero_row (l : Fin 3) :
    pderiv (Sum.inl 3) (fun y ↦ orbitMetric o3FlatSlice y 0 l) o3CounterPoint =
      if l = 1 then -1 else 0 := by
  have heq : (fun y ↦ orbitMetric o3FlatSlice y 0 l) = fun y ↦
      ∑ A : Fin 6, o3FlatKillingP 0 (coordP y) A * o3FlatKillingP l (coordP y) A +
        orbitMetricV o3FlatSlice y 0 l := by
    ext y
    rw [orbitMetric_apply, orbitMetricP_apply]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have hm : ∀ B : Fin 6, o3FlatSlice.metricP (coordP y) A B =
        if A = B then 1 else 0 := fun B ↦ by simp [o3FlatSlice, Matrix.one_apply]
    simp only [hm, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rfl
  have hV_diff : DifferentiableAt ℝ (fun y ↦ orbitMetricV o3FlatSlice y 0 l) o3CounterPoint :=
    differentiableAt_of_contDiffOn (isOpen_fullDomain o3FlatSlice) (by norm_num)
      (contDiffOn_orbitMetricV_entry o3FlatSlice 0 l) o3CounterPoint_mem_fullDomain
  have hK_diff : ∀ μ (A : Fin 6), DifferentiableAt ℝ
      (fun y ↦ o3FlatKillingP μ (coordP y) A) o3CounterPoint := fun μ A ↦
    show DifferentiableAt ℝ ((fun Q ↦ o3FlatKillingP μ Q A) ∘ coordP) o3CounterPoint from
      ((contDiff_o3FlatKillingP (n := 1) μ A).comp contDiff_coordP).differentiable
        one_ne_zero o3CounterPoint
  have hP_diff : ∀ A : Fin 6, DifferentiableAt ℝ
      (fun y ↦ o3FlatKillingP 0 (coordP y) A * o3FlatKillingP l (coordP y) A) o3CounterPoint :=
    fun A ↦ (hK_diff 0 A).fun_mul (hK_diff l A)
  rw [heq, pderiv_add (Sum.inl 3) (DifferentiableAt.fun_sum fun A _ ↦ hP_diff A) hV_diff]
  have hV0 : pderiv (Sum.inl 3) (fun y ↦ orbitMetricV o3FlatSlice y 0 l) o3CounterPoint = 0 := by
    have heqV : (fun y ↦ orbitMetricV o3FlatSlice y 0 l) =
        fun y ↦ ∑ a, ∑ b, killingV o3FlatSlice 0 (coordV y) a *
          o3FlatSlice.metricV a b * killingV o3FlatSlice l (coordV y) b := by
      ext y; rw [orbitMetricV_apply]
    rw [heqV]
    exact pderiv_comp_coordV_inl 3 (fun f ↦ ∑ a, ∑ b,
      killingV o3FlatSlice 0 f a * o3FlatSlice.metricV a b * killingV o3FlatSlice l f b)
      o3CounterPoint
  rw [hV0, add_zero, pderiv_sum Finset.univ (Sum.inl 3) fun A _ ↦ hP_diff A]
  have hK0 : ∀ A : Fin 6,
      pderiv (Sum.inl 3) (fun y ↦ o3FlatKillingP 0 (coordP y) A) o3CounterPoint = 0 := fun A ↦ by
    rw [pderiv_comp_coordP_inl 3 (fun Q ↦ o3FlatKillingP 0 Q A) o3CounterPoint,
      pderiv_o3FlatKillingP]
    fin_cases A <;> simp [o3FlatKillingPBlock, o3FlatFin6Equiv_symm_vals, o3FlatRepGenV,
      o3FlatSo3Mat]
  have hKp : ∀ A : Fin 6,
      pderiv (Sum.inl 3) (fun y ↦ o3FlatKillingP l (coordP y) A) o3CounterPoint =
        o3FlatKillingPBlock l A 3 := fun A ↦ by
    rw [pderiv_comp_coordP_inl 3 (fun Q ↦ o3FlatKillingP l Q A) o3CounterPoint,
      pderiv_o3FlatKillingP]
  have hterm : ∀ A : Fin 6, pderiv (Sum.inl 3)
      (fun y ↦ o3FlatKillingP 0 (coordP y) A * o3FlatKillingP l (coordP y) A) o3CounterPoint =
      o3FlatKillingP 0 (coordP o3CounterPoint) A * o3FlatKillingPBlock l A 3 := fun A ↦ by
    have hm := pderiv_mul (Sum.inl 3) (hK_diff 0 A) (hK_diff l A)
    rw [hK0 A, zero_mul, zero_add, hKp A] at hm
    exact hm
  simp_rw [hterm, o3FlatKillingP_counterPoint]
  have h5 : o3FlatKillingPBlock l 5 3 = if l = 1 then 1 else 0 := by
    rcases o3FlatFin6Equiv_symm_vals with ⟨_, _, _, h3, _, h5⟩
    fin_cases l <;> simp [o3FlatKillingPBlock, h3, h5, o3FlatRepGenV, o3FlatSo3Mat]
  simp_rw [Fin.sum_univ_six, h5]
  fin_cases l <;> simp

private theorem pderiv_orbitMetric_inr_0_zero_row (l : Fin 3) :
    pderiv (Sum.inr 0) (fun y ↦ orbitMetric o3FlatSlice y 0 l) o3CounterPoint =
      if l = 1 ∨ l = 2 then -1 else 0 := by
  have heq : (fun y ↦ orbitMetric o3FlatSlice y 0 l) = fun y ↦
      orbitMetricP o3FlatSlice y 0 l +
        ∑ a : Fin 3, killingV o3FlatSlice 0 (coordV y) a *
          killingV o3FlatSlice l (coordV y) a := by
    ext y
    rw [orbitMetric_apply, orbitMetricV_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hm : ∀ b : Fin 3, o3FlatSlice.metricV a b = if a = b then 1 else 0 := fun b ↦ by
      simp [o3FlatSlice, Matrix.one_apply]
    simp only [hm, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  have hP_diff : DifferentiableAt ℝ (fun y ↦ orbitMetricP o3FlatSlice y 0 l) o3CounterPoint :=
    differentiableAt_of_contDiffOn (isOpen_fullDomain o3FlatSlice) (by norm_num)
      (contDiffOn_orbitMetricP_entry o3FlatSlice 0 l) o3CounterPoint_mem_fullDomain
  have hKV_diff : ∀ μ a, DifferentiableAt ℝ
      (fun y ↦ killingV o3FlatSlice μ (coordV y) a) o3CounterPoint := fun μ a ↦
    show DifferentiableAt ℝ ((fun f ↦ killingV o3FlatSlice μ f a) ∘ coordV) o3CounterPoint from
      ((contDiff_killingV o3FlatSlice (m := 1) μ a).comp contDiff_coordV).differentiable
        one_ne_zero o3CounterPoint
  have hV_diff : ∀ a : Fin 3, DifferentiableAt ℝ
      (fun y ↦ killingV o3FlatSlice 0 (coordV y) a *
        killingV o3FlatSlice l (coordV y) a) o3CounterPoint :=
    fun a ↦ (hKV_diff 0 a).fun_mul (hKV_diff l a)
  rw [heq, pderiv_add (Sum.inr 0) hP_diff (DifferentiableAt.fun_sum fun a _ ↦ hV_diff a)]
  have hP0 : pderiv (Sum.inr 0) (fun y ↦ orbitMetricP o3FlatSlice y 0 l) o3CounterPoint = 0 := by
    have heqP : (fun y ↦ orbitMetricP o3FlatSlice y 0 l) =
        fun y ↦ ∑ A, ∑ B, o3FlatKillingP 0 (coordP y) A *
          o3FlatSlice.metricP (coordP y) A B * o3FlatKillingP l (coordP y) B := by
      ext y; rw [orbitMetricP_apply]; rfl
    rw [heqP]
    exact pderiv_comp_coordP_inr 0 (fun Q ↦ ∑ A, ∑ B,
      o3FlatKillingP 0 Q A * o3FlatSlice.metricP Q A B * o3FlatKillingP l Q B) o3CounterPoint
  rw [hP0, zero_add, pderiv_sum Finset.univ (Sum.inr 0) fun a _ ↦ hV_diff a]
  have hKV0 : ∀ a : Fin 3,
      pderiv (Sum.inr 0) (fun y ↦ killingV o3FlatSlice 0 (coordV y) a) o3CounterPoint = 0 :=
    fun a ↦ by
      rw [pderiv_comp_coordV_inr 0 (fun f ↦ killingV o3FlatSlice 0 f a) o3CounterPoint,
        pderiv_killingV]
      fin_cases a <;> simp [o3FlatSlice, o3FlatRepGenV, o3FlatSo3Mat]
  have hKVp : ∀ a : Fin 3,
      pderiv (Sum.inr 0) (fun y ↦ killingV o3FlatSlice l (coordV y) a) o3CounterPoint =
        o3FlatSlice.repGenV l a 0 := fun a ↦ by
    rw [pderiv_comp_coordV_inr 0 (fun f ↦ killingV o3FlatSlice l f a) o3CounterPoint,
      pderiv_killingV]
  have hterm : ∀ a : Fin 3, pderiv (Sum.inr 0)
      (fun y ↦ killingV o3FlatSlice 0 (coordV y) a *
        killingV o3FlatSlice l (coordV y) a) o3CounterPoint =
      killingV o3FlatSlice 0 (coordV o3CounterPoint) a * o3FlatSlice.repGenV l a 0 := fun a ↦ by
    have hm := pderiv_mul (Sum.inr 0) (hKV_diff 0 a) (hKV_diff l a)
    rw [hKV0 a, zero_mul, zero_add, hKVp a] at hm
    exact hm
  simp_rw [hterm, killingV_o3CounterPoint]
  fin_cases l <;>
    simp [o3FlatSlice, o3FlatRepGenV, o3FlatSo3Mat, Matrix.single_apply]

private theorem pderiv_orbitMetricInv_inl_3_zero (μ : Fin 3) :
    pderiv (Sum.inl 3) (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ) o3CounterPoint =
      match μ with
      | 0 => 0
      | 1 => 1 / 5
      | 2 => 1 / 15 := by
  have heq : (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ) =
      fun y ↦ (orbitMetric o3FlatSlice y)⁻¹ 0 μ := by ext y; rw [orbitMetricInv_def]
  have hxP : coordP o3CounterPoint ∈ o3FlatSlice.domain :=
    (mem_fullDomain o3FlatSlice o3CounterPoint).mp o3CounterPoint_mem_fullDomain
  rw [heq, pderiv_matrix_inv diffAt_orbitMetric_o3Flat (isUnit_orbitMetric o3FlatSlice hxP)
    (Sum.inl 3) 0 μ]
  have hinv : (orbitMetric o3FlatSlice o3CounterPoint)⁻¹ =
      !![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] := by
    rw [← orbitMetricInv_def, orbitMetricInv_o3CounterPoint]
  rw [hinv]
  have h0k : ∀ k : Fin 3,
      (!![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] : Matrix (Fin 3) (Fin 3) ℝ) 0 k =
        if k = 0 then 1 / 3 else 0 := fun k ↦ by fin_cases k <;> simp
  rw [Finset.sum_comm]
  simp only [h0k, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    pderiv_orbitMetric_inl_3_zero_row]
  fin_cases μ <;> simp <;> norm_num

private theorem pderiv_orbitMetricInv_inr_0_zero_two :
    pderiv (Sum.inr 0) (fun y ↦ orbitMetricInv o3FlatSlice y 0 2) o3CounterPoint = 1 / 5 := by
  have heq : (fun y ↦ orbitMetricInv o3FlatSlice y 0 2) =
      fun y ↦ (orbitMetric o3FlatSlice y)⁻¹ 0 2 := by ext y; rw [orbitMetricInv_def]
  have hxP : coordP o3CounterPoint ∈ o3FlatSlice.domain :=
    (mem_fullDomain o3FlatSlice o3CounterPoint).mp o3CounterPoint_mem_fullDomain
  rw [heq, pderiv_matrix_inv diffAt_orbitMetric_o3Flat (isUnit_orbitMetric o3FlatSlice hxP)
    (Sum.inr 0) 0 2]
  have hinv : (orbitMetric o3FlatSlice o3CounterPoint)⁻¹ =
      !![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] := by
    rw [← orbitMetricInv_def, orbitMetricInv_o3CounterPoint]
  rw [hinv]
  have h0k : ∀ k : Fin 3,
      (!![1 / 3, 0, 0; 0, 3 / 5, 1 / 5; 0, 1 / 5, 2 / 5] : Matrix (Fin 3) (Fin 3) ℝ) 0 k =
        if k = 0 then 1 / 3 else 0 := fun k ↦ by fin_cases k <;> simp
  rw [Finset.sum_comm]
  simp only [h0k, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    pderiv_orbitMetric_inr_0_zero_row]
  simp [Fin.sum_univ_three]; norm_num

private theorem pderiv_mechConn_inl_3_inr_0_o3CounterPoint :
    pderiv (Sum.inl 3) (fun y ↦ mechConn o3FlatSlice y 0 (Sum.inr 0)) o3CounterPoint =
      -(2 / 15 : ℝ) := by
  have heq : (fun y ↦ mechConn o3FlatSlice y 0 (Sum.inr 0)) =
      fun y ↦ ∑ μ : Fin 3,
        orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inr 0) := by
    ext y
    rw [mechConn_def]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hm : ∀ a : Fin 3, o3FlatSlice.metricV a 0 = if a = 0 then 1 else 0 := fun a ↦ by
      simp [o3FlatSlice, Matrix.one_apply]
    simp [hm]
  rw [heq, pderiv_sum Finset.univ (Sum.inl 3)
    (φ := fun μ y ↦ orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inr 0))
    fun μ _ ↦ (diffAt_orbitMetricInv_o3Flat 0 μ).fun_mul
      (diffAt_killingFull_o3Flat μ (Sum.inr 0))]
  have hK0 : ∀ μ : Fin 3,
      pderiv (Sum.inl 3) (fun y ↦ killingFull o3FlatSlice μ y (Sum.inr 0)) o3CounterPoint = 0 :=
    fun μ ↦ by
      have heqK : (fun y ↦ killingFull o3FlatSlice μ y (Sum.inr 0)) =
          fun y ↦ killingV o3FlatSlice μ (coordV y) 0 := by ext y; simp
      rw [heqK]
      exact pderiv_comp_coordV_inl 3 (fun f ↦ killingV o3FlatSlice μ f 0) o3CounterPoint
  have hterm : ∀ μ : Fin 3, pderiv (Sum.inl 3)
      (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inr 0))
      o3CounterPoint =
      pderiv (Sum.inl 3) (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ) o3CounterPoint *
        killingV o3FlatSlice μ (coordV o3CounterPoint) 0 := fun μ ↦ by
    have hm := pderiv_mul (Sum.inl 3) (diffAt_orbitMetricInv_o3Flat 0 μ)
      (diffAt_killingFull_o3Flat μ (Sum.inr 0))
    rw [hK0 μ, mul_zero, add_zero, killingFull_inr] at hm
    exact hm
  simp_rw [hterm, pderiv_orbitMetricInv_inl_3_zero, killingV_o3CounterPoint]
  simp [Fin.sum_univ_three]; norm_num

private theorem pderiv_mechConn_inr_0_inl_3_o3CounterPoint :
    pderiv (Sum.inr 0) (fun y ↦ mechConn o3FlatSlice y 0 (Sum.inl 3)) o3CounterPoint =
      1 / 5 := by
  have heq : (fun y ↦ mechConn o3FlatSlice y 0 (Sum.inl 3)) =
      fun y ↦ ∑ μ : Fin 3,
        orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inl 3) := by
    ext y
    rw [mechConn_def]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hm : ∀ A : Fin 6, o3FlatSlice.metricP (coordP y) A 3 =
        if A = 3 then 1 else 0 := fun A ↦ by simp [o3FlatSlice, Matrix.one_apply]
    simp [hm]
  rw [heq, pderiv_sum Finset.univ (Sum.inr 0)
    (φ := fun μ y ↦ orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inl 3))
    fun μ _ ↦ (diffAt_orbitMetricInv_o3Flat 0 μ).fun_mul
      (diffAt_killingFull_o3Flat μ (Sum.inl 3))]
  have hK0 : ∀ μ : Fin 3,
      pderiv (Sum.inr 0) (fun y ↦ killingFull o3FlatSlice μ y (Sum.inl 3)) o3CounterPoint = 0 :=
    fun μ ↦ by
      have heqK : (fun y ↦ killingFull o3FlatSlice μ y (Sum.inl 3)) =
          fun y ↦ o3FlatKillingP μ (coordP y) 3 := by ext y; simp [o3FlatSlice]
      rw [heqK]
      exact pderiv_comp_coordP_inr 0 (fun Q ↦ o3FlatKillingP μ Q 3) o3CounterPoint
  have hterm : ∀ μ : Fin 3, pderiv (Sum.inr 0)
      (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ * killingFull o3FlatSlice μ y (Sum.inl 3))
      o3CounterPoint =
      pderiv (Sum.inr 0) (fun y ↦ orbitMetricInv o3FlatSlice y 0 μ) o3CounterPoint *
        o3FlatKillingP μ (coordP o3CounterPoint) 3 := fun μ ↦ by
    have hm := pderiv_mul (Sum.inr 0) (diffAt_orbitMetricInv_o3Flat 0 μ)
      (diffAt_killingFull_o3Flat μ (Sum.inl 3))
    rw [hK0 μ, mul_zero, add_zero, killingFull_inl] at hm
    exact hm
  simp_rw [hterm, o3FlatKillingP_counterPoint]
  simp [Fin.sum_univ_three, pderiv_orbitMetricInv_inr_0_zero_two]

/-- Exact mixed mechanical curvature $\mathscr F^0_{3, \tilde 0}(x_{\mathrm c}) = -2/15$ at
`o3CounterPoint` on `o3FlatSlice`. -/
theorem mechCurv_o3CounterPoint_0_inl_3_inr_0 :
    mechCurv o3FlatSlice o3CounterPoint 0 (Sum.inl 3) (Sum.inr 0) = -(2 / 15 : ℝ) := by
  rw [mechCurv_def, pderiv_mechConn_inl_3_inr_0_o3CounterPoint,
    pderiv_mechConn_inr_0_inl_3_o3CounterPoint]
  have hsc : ∀ ν σ : Fin 3, structConst o3FlatSlice.basis 0 ν σ =
      if ν = 1 ∧ σ = 2 then 1 else if ν = 2 ∧ σ = 1 then -1 else 0 := fun ν σ ↦ by
    change structConst o3Basis 0 ν σ = _
    rw [structConst_o3Basis]
    fin_cases ν <;> fin_cases σ <;> simp
  simp_rw [hsc, mechConn_o3CounterPoint_inl_3, mechConn_o3CounterPoint_inr_0]
  simp [Fin.sum_univ_three]
  norm_num

/-- Exact evaluation of the $\mathcal V$-block mixed Christoffel trace at `a = 1`, `α = 0` on
`o3FlatSlice` at `o3CounterPoint`: $\sum_p \check\Gamma^p_{p0} = 1/5$. -/
theorem sum_checkGamma_inl_V_diag_inr_o3Counter_eq :
    ∑ p : Fin 3, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr p)) (Sum.inr 0) = 1 / 5 := by
  rw [sum_checkGamma_inl_V_diag_inr o3FlatSlice o3CounterPoint_mem_fullDomain 1 0]
  simp_rw [horizMetricInv_o3CounterPoint_inl_inr, twistedMetric_one, orbitMetric_o3CounterPoint]
  have hcurv : twistedMechCurv o3FlatSlice o3CounterPoint 1 0 (Sum.inl 3) (Sum.inr 0) =
      -(2 / 15 : ℝ) := by
    rw [twistedMechCurv_eq_sum_adMatrixInv_mechCurv o3FlatSlice o3CounterPoint_mem_fullDomain 1 0
      (Sum.inl 3) (Sum.inr 0), adMatrixInv_one]
    simp [Matrix.one_apply, mechCurv_o3CounterPoint_0_inl_3_inr_0]
  simp [Fin.sum_univ_three, hcurv]
  norm_num

/-- Concrete counterexample to `main.tex` lines 1683–1689, 1761–1763, and 1795–1797: the
individual $\mathcal V$-block mixed Christoffel trace $\sum_p \check\Gamma^p_{p0}$ does not
vanish at `o3CounterPoint` on `o3FlatSlice`. -/
theorem sum_checkGamma_inl_V_diag_inr_counterexample :
    ∑ p : Fin 3, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr p)) (Sum.inr 0) ≠ 0 := by
  rw [sum_checkGamma_inl_V_diag_inr_o3Counter_eq]
  norm_num

/-- Exact evaluation of the $\mathcal P$-block mixed Christoffel trace at `a = 1`, `α = 0` on
`o3FlatSlice` at `o3CounterPoint`: $\sum_B \check\Gamma^B_{B0} = -1/5$. -/
theorem sum_checkGamma_inl_P_diag_inr_o3Counter_eq :
    ∑ B : Fin 6, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr 0) = -(1 / 5 : ℝ) := by
  have hV := sum_checkGamma_inl_V_diag_inr_o3Counter_eq
  rw [sum_checkGamma_inl_V_diag_inr o3FlatSlice o3CounterPoint_mem_fullDomain 1 0] at hV
  rw [sum_checkGamma_inl_P_diag_inr o3FlatSlice o3CounterPoint_mem_fullDomain 1 0]
  linarith

/-- Concrete counterexample to `main.tex` lines 1683–1689, 1761–1763, and 1795–1797: the
individual $\mathcal P$-block mixed Christoffel trace $\sum_B \check\Gamma^B_{B0}$ does not
vanish at `o3CounterPoint` on `o3FlatSlice`. -/
theorem sum_checkGamma_inl_P_diag_inr_counterexample :
    ∑ B : Fin 6, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr 0) ≠ 0 := by
  rw [sum_checkGamma_inl_P_diag_inr_o3Counter_eq]
  norm_num

/-! ### 3. Asymmetric literal `metric2c` (`main.tex` lines 318, 357) -/

section Metric318Erratum

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

/-- Literal matrix of eq. `(metric2c)` (`main.tex` line 318), whose bottom-left $(\beta, J)$
block prints $G_{BC} K^C_\mu \bar u^\mu_\beta$ and $G_{bp} K^p_\nu \bar u^\nu_\beta$
without the projector factor $(P_\perp)^C_B$ present in the top-right block (`main.tex` line
316). -/
def adaptedMetricLiteral318 (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) :
    Matrix (BundleIdx nP nV nG) (BundleIdx nP nV nG) ℝ :=
  let topRight : Matrix (Idx nP nV) (Fin nG) ℝ := Matrix.of fun I α ↦
    ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α
  let botLeft : Matrix (Fin nG) (Idx nP nV) ℝ := Matrix.of fun β J ↦
    ∑ C, ∑ ν, metricFull S x J C * killingFull S ν x C * uBar ν β
  Matrix.fromBlocks ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) topRight botLeft
    (uBarᵀ * orbitMetric S x * uBar)

/-- Defining formula for `adaptedMetricLiteral318`. -/
theorem adaptedMetricLiteral318_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (uBar : Matrix (Fin nG) (Fin nG) ℝ) :
    adaptedMetricLiteral318 S x uBar = Matrix.fromBlocks
      ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x)
      (Matrix.of fun I α ↦
        ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α)
      (Matrix.of fun β J ↦
        ∑ C, ∑ ν, metricFull S x J C * killingFull S ν x C * uBar ν β)
      (uBarᵀ * orbitMetric S x * uBar) := by
  rw [adaptedMetricLiteral318]

/-- Horizontal–horizontal block of `adaptedMetricLiteral318`. -/
@[simp] theorem adaptedMetricLiteral318_inl_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (uBar : Matrix (Fin nG) (Fin nG) ℝ) (I J : Idx nP nV) :
    adaptedMetricLiteral318 S x uBar (Sum.inl I) (Sum.inl J) =
      ((projPPerp S x)ᵀ * metricFull S x * projPPerp S x) I J := by
  rw [adaptedMetricLiteral318, Matrix.fromBlocks_apply₁₁]

/-- Horizontal–vertical block of `adaptedMetricLiteral318`. -/
@[simp] theorem adaptedMetricLiteral318_inl_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (uBar : Matrix (Fin nG) (Fin nG) ℝ)
    (I : Idx nP nV) (α : Fin nG) :
    adaptedMetricLiteral318 S x uBar (Sum.inl I) (Sum.inr α) =
      ∑ C, ∑ D, ∑ ν, projPPerp S x C I * metricFull S x C D * killingFull S ν x D * uBar ν α := by
  rw [adaptedMetricLiteral318, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]

/-- Vertical–horizontal block of `adaptedMetricLiteral318`. -/
@[simp] theorem adaptedMetricLiteral318_inr_inl (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (uBar : Matrix (Fin nG) (Fin nG) ℝ)
    (β : Fin nG) (J : Idx nP nV) :
    adaptedMetricLiteral318 S x uBar (Sum.inr β) (Sum.inl J) =
      ∑ C, ∑ ν, metricFull S x J C * killingFull S ν x C * uBar ν β := by
  rw [adaptedMetricLiteral318, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]

/-- Vertical–vertical block of `adaptedMetricLiteral318`. -/
@[simp] theorem adaptedMetricLiteral318_inr_inr (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (uBar : Matrix (Fin nG) (Fin nG) ℝ) (α β : Fin nG) :
    adaptedMetricLiteral318 S x uBar (Sum.inr α) (Sum.inr β) =
      (uBarᵀ * orbitMetric S x * uBar) α β := by
  rw [adaptedMetricLiteral318, Matrix.fromBlocks_apply₂₂]

end Metric318Erratum

private theorem metricFull_o3_apply (y : CoordSpace 6 3) (A B : Idx 6 3) :
    metricFull o3GaugeSlice y A B = if A = B then 1 else 0 := by
  cases A <;> cases B <;> simp [o3GaugeSlice_metricP, o3GaugeSlice_metricV, Matrix.one_apply]

private theorem orbitMetricP_o3BasePoint :
    orbitMetricP o3GaugeSlice o3BasePoint = Matrix.diagonal ![1, 1, 2] := by
  ext μ ν
  rw [orbitMetricP_apply]
  simp_rw [← killingFull_inl, killingFull_o3BasePoint, o3GaugeSlice_metricP, Matrix.one_apply]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_six]; norm_num

private theorem chiChiTranspose_o3BasePoint :
    chiChiTranspose o3GaugeSlice o3BasePoint = Matrix.diagonal ![2, 1, 2] := by
  ext α β
  simp only [chiChiTranspose_apply, chiTranspose_def, o3GaugeSlice_metricP, inv_one,
    orbitMetricP_o3BasePoint, chiGrad_o3, coordP_o3BasePoint, Matrix.diagonal_apply,
    Matrix.one_apply]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_six]; norm_num

private theorem chiChiTranspose_inv_o3BasePoint :
    (chiChiTranspose o3GaugeSlice o3BasePoint)⁻¹ = Matrix.diagonal ![1 / 2, 1, 1 / 2] := by
  rw [chiChiTranspose_o3BasePoint]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]

private theorem projPPerpP_o3BasePoint (A B : Fin 6) :
    projPPerpP o3GaugeSlice o3BasePoint A B =
      if (A = 0 ∧ B = 0) ∨ (A = 0 ∧ B = 5) ∨ (A = 5 ∧ B = 0) ∨ (A = 5 ∧ B = 5) then
        1 / 2
      else if (A = 3 ∧ B = 3) ∨ (A = 4 ∧ B = 4) then 1
      else 0 := by
  rw [projPPerpP_apply, chiChiTranspose_inv_o3BasePoint]
  simp only [chiTranspose_def, o3GaugeSlice_metricP, inv_one, orbitMetricP_o3BasePoint,
    chiGrad_o3, coordP_o3BasePoint, Matrix.diagonal_apply, Matrix.one_apply]
  fin_cases A <;> fin_cases B <;> simp [Fin.sum_univ_three] <;> norm_num

private theorem horizMetricInv_o3BasePoint_inl_inr (E : Fin 6) (b : Fin 3) :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) =
      if (E = 0 ∧ b = 2) ∨ (E = 5 ∧ b = 2) ∨ (E = 3 ∧ b = 0) then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inl_inr, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero, o3GaugeSlice_metricP, inv_one, Matrix.one_apply]
  simp only [projN_o3BasePoint_inl_inl, projN_o3BasePoint_inr_inl]
  fin_cases E <;> fin_cases b <;> simp [Fin.sum_univ_six]

private theorem adaptedMetricPseudoInv_o3BasePoint_zero (J : BundleIdx 6 3 3) :
    adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1 (Sum.inl (Sum.inl 0)) J =
      if J = Sum.inl (Sum.inl 0) ∨ J = Sum.inl (Sum.inl 5) ∨
         J = Sum.inl (Sum.inr 2) ∨ J = Sum.inr 0 then 1 else 0 := by
  cases J with
  | inl K =>
    rw [adaptedMetricPseudoInv_inl_inl, horizMetricInv_o3BasePoint_zero]
    simp
  | inr α =>
    rw [adaptedMetricPseudoInv_inl_inr]
    simp only [Fintype.sum_sum_type, projN_inl_inr, metricFullInv_inl_inl, metricFullInv_inl_inr,
      metricFullInv_inr_inl, metricFullInv_inr_inr, o3GaugeSlice_metricP, inv_one, mul_zero,
      zero_mul, add_zero, Finset.sum_const_zero, projN_o3BasePoint_inl_inl, lambdaFull_inl,
      lambdaMat_o3BasePoint, Matrix.one_apply]
    fin_cases α <;> simp

private theorem adaptedMetricLiteral318_o3BasePoint_inl_inl_zero (I : Idx 6 3) :
    adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1 (Sum.inl I) (Sum.inl (Sum.inl 0)) =
      if I = Sum.inl 0 ∨ I = Sum.inl 5 then 1 / 2 else 0 := by
  rw [adaptedMetricLiteral318_inl_inl]
  cases I with
  | inl A =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      metricFull_o3_apply, projPPerp_inl_inl, projPPerp_inr_inl]
    simp_rw [projPPerpP_o3BasePoint]
    fin_cases A <;> simp [Fin.sum_univ_six] <;> norm_num
  | inr a =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      metricFull_o3_apply, projPPerp_inl_inr, projPPerp_inr_inl, projPPerp_inr_inr]
    fin_cases a <;> simp

/-- Explicit asymmetric entries of `adaptedMetricLiteral318` on `o3GaugeSlice` at
`o3BasePoint` with `uBar = 1`: `(BL)[0, 5] = -1` while `(TR)[5, 0] = -1/2`. -/
theorem adaptedMetricLiteral318_o3BasePoint_asym :
    adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1 (Sum.inr 0) (Sum.inl (Sum.inl 5)) = -1 ∧
    adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1 (Sum.inl (Sum.inl 5)) (Sum.inr 0) =
      -(1 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [adaptedMetricLiteral318_inr_inl]
    simp only [Fintype.sum_sum_type, metricFull_o3_apply, killingFull_o3BasePoint,
      Matrix.one_apply]
    simp
  · rw [adaptedMetricLiteral318_inl_inr]
    simp only [Fintype.sum_sum_type, projPPerp_inl_inl, projPPerp_inr_inl,
      projPPerpP_o3BasePoint, metricFull_o3_apply, killingFull_o3BasePoint, Matrix.one_apply]
    simp [Fin.sum_univ_six]

/-- Compiling counterexample to `main.tex` line 318 (`metric2c`): literal
`adaptedMetricLiteral318` on `o3GaugeSlice` at `o3BasePoint` (`uBar = 1`) is not symmetric. -/
theorem adaptedMetricLiteral318_not_isSymm_o3BasePoint :
    ¬ (adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1).IsSymm := by
  intro hsym
  have h := congrFun (congrFun hsym (Sum.inl (Sum.inl 5))) (Sum.inr 0)
  rw [Matrix.transpose_apply] at h
  have ha := adaptedMetricLiteral318_o3BasePoint_asym
  linarith

/-- Compiling counterexample to `main.tex` lines 318 and 357: on `o3GaugeSlice` at
`o3BasePoint` with `uBar = vBar = 1`, the `(inl (inl 0), inl (inl 0))` entry of
`adaptedMetricPseudoInv * adaptedMetricLiteral318` equals `1`, whereas
`projPPerp (inl 0) (inl 0) = 1/2`. -/
theorem adaptedMetricPseudoInv_mul_adaptedMetricLiteral318_ne_o3BasePoint :
    (adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1 *
      adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1)
      (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 0)) ≠
      projPPerp o3GaugeSlice o3BasePoint (Sum.inl 0) (Sum.inl 0) := by
  have hlhs :
      (adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1 *
        adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1)
        (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl 0)) = 1 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hP : ∑ I : Fin 6,
        adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1
          (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inl I)) *
        adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1
          (Sum.inl (Sum.inl I)) (Sum.inl (Sum.inl 0)) = 1 := by
      simp_rw [adaptedMetricPseudoInv_o3BasePoint_zero,
        adaptedMetricLiteral318_o3BasePoint_inl_inl_zero]
      simp [Fin.sum_univ_six]
      norm_num
    have hV : ∑ a : Fin 3,
        adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1
          (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr a)) *
        adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1
          (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl 0)) = 0 := by
      simp_rw [adaptedMetricPseudoInv_o3BasePoint_zero,
        adaptedMetricLiteral318_o3BasePoint_inl_inl_zero]
      simp
    have hG : ∑ α : Fin 3,
        adaptedMetricPseudoInv o3GaugeSlice o3BasePoint 1
          (Sum.inl (Sum.inl 0)) (Sum.inr α) *
        adaptedMetricLiteral318 o3GaugeSlice o3BasePoint 1
          (Sum.inr α) (Sum.inl (Sum.inl 0)) = 0 := by
      simp_rw [adaptedMetricPseudoInv_o3BasePoint_zero, adaptedMetricLiteral318_inr_inl,
        Fintype.sum_sum_type, metricFull_o3_apply, killingFull_o3BasePoint, Matrix.one_apply]
      simp
    linarith
  have hrhs : projPPerp o3GaugeSlice o3BasePoint (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by
    rw [projPPerp_inl_inl, projPPerpP_o3BasePoint]
    simp
  rw [hlhs, hrhs]
  norm_num

/-! ### 4. Derivative helper and Appendix A counterexamples (`main.tex` lines 1574 and 1610) -/

private def dKillingO3 (M : Idx 6 3) (α : Fin 3) (A : Idx 6 3) : ℝ :=
  match α, A with
  | 0, Sum.inl 1 => if M = Sum.inl 2 then 1 else 0
  | 0, Sum.inl 2 => if M = Sum.inl 1 then -1 else 0
  | 0, Sum.inl 4 => if M = Sum.inl 5 then 1 else 0
  | 0, Sum.inl 5 => if M = Sum.inl 4 then -1 else 0
  | 1, Sum.inl 0 => if M = Sum.inl 2 then -1 else 0
  | 1, Sum.inl 2 => if M = Sum.inl 0 then 1 else 0
  | 1, Sum.inl 3 => if M = Sum.inl 5 then -1 else 0
  | 1, Sum.inl 5 => if M = Sum.inl 3 then 1 else 0
  | 2, Sum.inl 0 => if M = Sum.inl 1 then 1 else 0
  | 2, Sum.inl 1 => if M = Sum.inl 0 then -1 else 0
  | 2, Sum.inl 3 => if M = Sum.inl 4 then 1 else 0
  | 2, Sum.inl 4 => if M = Sum.inl 3 then -1 else 0
  | 0, Sum.inr 1 => if M = Sum.inr 2 then 1 else 0
  | 0, Sum.inr 2 => if M = Sum.inr 1 then -1 else 0
  | 1, Sum.inr 0 => if M = Sum.inr 2 then -1 else 0
  | 1, Sum.inr 2 => if M = Sum.inr 0 then 1 else 0
  | 2, Sum.inr 0 => if M = Sum.inr 1 then 1 else 0
  | 2, Sum.inr 1 => if M = Sum.inr 0 then -1 else 0
  | _, _ => 0

private lemma neg_ite_one_eq {P : Prop} [Decidable P] :
    -(if P then (1 : ℝ) else 0) = if P then -1 else 0 := by
  split_ifs <;> simp

private theorem pderiv_killingFull_o3_eq (M : Idx 6 3) (α : Fin 3) (A : Idx 6 3)
    (x : CoordSpace 6 3) :
    pderiv M (fun y ↦ killingFull o3GaugeSlice α y A) x = dKillingO3 M α A := by
  cases A with
  | inl B =>
    simp_rw [killingFull_o3_inl]
    fin_cases α <;> fin_cases B <;> simp [dKillingO3, pderiv_neg, pderiv_coord, neg_ite_one_eq]
  | inr b =>
    simp_rw [killingFull_o3_inr]
    fin_cases α <;> fin_cases b <;> simp [dKillingO3, pderiv_neg, pderiv_coord, neg_ite_one_eq]

private theorem horizMetric_o3BasePoint_inr_0_inl (R : Fin 6) :
    horizMetric o3GaugeSlice o3BasePoint (Sum.inr 0) (Sum.inl R) =
      if R = 1 then 1 / 3 else if R = 3 then -(1 / 3 : ℝ) else 0 := by
  rw [horizMetric_o3_eq]
  simp only [killingFull_o3BasePoint, orbitMetricInv_o3BasePoint, Matrix.diagonal_apply]
  fin_cases R <;> simp [Fin.sum_univ_three]

private theorem horizMetric_o3BasePoint_inr_1_inr (r : Fin 3) :
    horizMetric o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr r) = if r = 1 then 1 else 0 := by
  rw [horizMetric_o3_eq]
  simp only [killingFull_o3BasePoint, orbitMetricInv_o3BasePoint, Matrix.diagonal_apply]
  fin_cases r <;> simp

/-- Compiling counterexample to Appendix A relation `(C)` (`main.tex` line 1574) on
`o3GaugeSlice` at `o3BasePoint` ($\mu = 0, p = 0, D = 2$): the printed final term with
$K^R_{0,n}$ (`pderiv (Sum.inr n)`) vanishes identically for every `n : Fin 3`, leaving the
literal left-hand side equal to $-(1 / 3) \ne 0$. -/
theorem appA_caseC_1574_counterexample (n : Fin 3) :
    (∑ R : Fin 6,
        pderiv (Sum.inl 2) (fun y ↦ horizMetric o3GaugeSlice y (Sum.inr 0) (Sum.inl R))
          o3BasePoint * killingFull o3GaugeSlice 0 o3BasePoint (Sum.inl R)) +
      (∑ r : Fin 3,
        pderiv (Sum.inl 2) (fun y ↦ horizMetric o3GaugeSlice y (Sum.inr 0) (Sum.inr r))
          o3BasePoint * killingFull o3GaugeSlice 0 o3BasePoint (Sum.inr r)) +
      (∑ R : Fin 6,
        horizMetric o3GaugeSlice o3BasePoint (Sum.inr 0) (Sum.inl R) *
          pderiv (Sum.inr n) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inl R))
            o3BasePoint) ≠ 0 := by
  have hC := pderiv_killingFull_mul_horizMetric_caseC o3GaugeSlice o3BasePoint_mem_fullDomain 0 0 2
  have hK_inr : ∀ R : Fin 6,
      pderiv (Sum.inr n) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inl R)) o3BasePoint = 0 :=
    fun R ↦ by rw [pderiv_killingFull_o3_eq]; fin_cases R <;> simp [dKillingO3]
  have hsum3 : (∑ R : Fin 6, horizMetric o3GaugeSlice o3BasePoint (Sum.inr 0) (Sum.inl R) *
      pderiv (Sum.inl 2) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inl R)) o3BasePoint) =
      1 / 3 := by
    simp_rw [horizMetric_o3BasePoint_inr_0_inl, pderiv_killingFull_o3_eq]
    simp [Fin.sum_univ_six, dKillingO3]
  simp only [hK_inr, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-- Compiling counterexample to Appendix A Killing relation `II` (`main.tex` line 1610) on
`o3GaugeSlice` at `o3BasePoint` ($\alpha = 0, p = 1, q = 2$): the printed final term with
$K^R_{0,2}$ (`Sum.inl R`) vanishes identically for every `R : Fin 6`, leaving the literal
left-hand side equal to $-1 \ne 0$. -/
theorem appA_killing_caseII_1610_counterexample (R : Fin 6) :
    (∑ D : Fin 6,
        pderiv (Sum.inl D) (fun y ↦ horizMetric o3GaugeSlice y (Sum.inr 1) (Sum.inr 2))
          o3BasePoint * killingFull o3GaugeSlice 0 o3BasePoint (Sum.inl D)) +
      (∑ r : Fin 3,
        pderiv (Sum.inr r) (fun y ↦ horizMetric o3GaugeSlice y (Sum.inr 1) (Sum.inr 2))
          o3BasePoint * killingFull o3GaugeSlice 0 o3BasePoint (Sum.inr r)) +
      (∑ r : Fin 3,
        horizMetric o3GaugeSlice o3BasePoint (Sum.inr r) (Sum.inr 2) *
          pderiv (Sum.inr 1) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inr r))
            o3BasePoint) +
      (∑ r : Fin 3,
        horizMetric o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr r) *
          pderiv (Sum.inr 2) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inl R))
            o3BasePoint) ≠ 0 := by
  have hII := killing_horizMetric_caseII o3GaugeSlice o3BasePoint_mem_fullDomain 0 1 2
  have hK_inl :
      pderiv (Sum.inr 2) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inl R)) o3BasePoint = 0 := by
    rw [pderiv_killingFull_o3_eq]; fin_cases R <;> simp [dKillingO3]
  have hsum4 : (∑ r : Fin 3, horizMetric o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr r) *
      pderiv (Sum.inr 2) (fun y ↦ killingFull o3GaugeSlice 0 y (Sum.inr r)) o3BasePoint) = 1 := by
    simp_rw [horizMetric_o3BasePoint_inr_1_inr, pderiv_killingFull_o3_eq]
    simp [dKillingO3]
  simp only [hK_inl, mul_zero, Finset.sum_const_zero, add_zero]
  linarith

/-! ### 5. Section 3.3 `PV` contraction counterexample (`main.tex` line 1411) -/

private theorem pderiv_orbitMetric_o3BasePoint (M : Idx 6 3) (α β : Fin 3) :
    pderiv M (fun y ↦ orbitMetric o3GaugeSlice y α β) o3BasePoint =
      ∑ A : Idx 6 3,
        (dKillingO3 M α A * killingFull o3GaugeSlice β o3BasePoint A +
          killingFull o3GaugeSlice α o3BasePoint A * dKillingO3 M β A) := by
  have heq : (fun y ↦ orbitMetric o3GaugeSlice y α β) = fun y ↦
      ∑ A : Idx 6 3, killingFull o3GaugeSlice α y A * killingFull o3GaugeSlice β y A := by
    ext y
    rw [orbitMetric_eq_sum_killingFull]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp_rw [metricFull_o3_apply]
    simp
  rw [heq, pderiv_sum Finset.univ M
    (φ := fun A y ↦ killingFull o3GaugeSlice α y A * killingFull o3GaugeSlice β y A)
    fun A _ ↦ (differentiableAt_killingFull_o3 α A o3BasePoint).mul
      (differentiableAt_killingFull_o3 β A o3BasePoint)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [pderiv_mul M (differentiableAt_killingFull_o3 α A o3BasePoint)
    (differentiableAt_killingFull_o3 β A o3BasePoint),
    pderiv_killingFull_o3_eq, pderiv_killingFull_o3_eq]

private theorem sigmaDeriv_o3BasePoint_inr (q : Fin 3) :
    sigmaDeriv o3GaugeSlice o3BasePoint (Sum.inr q) = if q = 1 then 5 / 3 else 0 := by
  rw [sigmaDeriv_eq_sum_orbitMetricInv_pderiv o3GaugeSlice o3BasePoint_mem_fullDomain (Sum.inr q)]
  simp_rw [orbitMetricInv_o3BasePoint, Matrix.diagonal_apply, pderiv_orbitMetric_o3BasePoint,
    killingFull_o3BasePoint]
  fin_cases q <;>
    simp [dKillingO3, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_six]; norm_num

private theorem pderiv_orbitMetricInv_o3BasePoint (M : Idx 6 3) (α β : Fin 3) :
    pderiv M (fun y ↦ orbitMetricInv o3GaugeSlice y α β) o3BasePoint =
      -(orbitMetricInv o3GaugeSlice o3BasePoint α α *
        (∑ A : Idx 6 3,
          (dKillingO3 M α A * killingFull o3GaugeSlice β o3BasePoint A +
            killingFull o3GaugeSlice α o3BasePoint A * dKillingO3 M β A)) *
        orbitMetricInv o3GaugeSlice o3BasePoint β β) := by
  have hdiff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ orbitMetric o3GaugeSlice y i j)
      o3BasePoint := fun i j ↦
    differentiableAt_of_contDiffOn (isOpen_fullDomain o3GaugeSlice) (by norm_num)
      (contDiffOn_orbitMetric_entry o3GaugeSlice i j) o3BasePoint_mem_fullDomain
  have hxP : coordP o3BasePoint ∈ o3GaugeSlice.domain :=
    (mem_fullDomain o3GaugeSlice o3BasePoint).mp o3BasePoint_mem_fullDomain
  have heq : (fun y ↦ orbitMetricInv o3GaugeSlice y α β) =
      fun y ↦ (orbitMetric o3GaugeSlice y)⁻¹ α β := by ext y; rw [orbitMetricInv_def]
  rw [heq, pderiv_matrix_inv hdiff (isUnit_orbitMetric o3GaugeSlice hxP) M α β,
    ← orbitMetricInv_def, orbitMetricInv_o3BasePoint]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    pderiv_orbitMetric_o3BasePoint]

private theorem pderiv_horizMetric_o3BasePoint (M I J : Idx 6 3) :
    pderiv M (fun y ↦ horizMetric o3GaugeSlice y I J) o3BasePoint =
      -∑ α : Fin 3, ∑ β : Fin 3,
        (dKillingO3 M α I * orbitMetricInv o3GaugeSlice o3BasePoint α β *
            killingFull o3GaugeSlice β o3BasePoint J +
          killingFull o3GaugeSlice α o3BasePoint I *
            pderiv M (fun y ↦ orbitMetricInv o3GaugeSlice y α β) o3BasePoint *
            killingFull o3GaugeSlice β o3BasePoint J +
          killingFull o3GaugeSlice α o3BasePoint I * orbitMetricInv o3GaugeSlice o3BasePoint α β *
            dKillingO3 M β J) := by
  have heq : (fun y ↦ horizMetric o3GaugeSlice y I J) = fun y ↦
      (if I = J then 1 else 0) - ∑ α : Fin 3, ∑ β : Fin 3,
        killingFull o3GaugeSlice α y I *
          (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y J) := by
    ext y
    rw [horizMetric_o3_eq]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hd2 : ∀ α β : Fin 3, DifferentiableAt ℝ
      (fun y ↦ orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y J)
      o3BasePoint := fun α β ↦
    (differentiableAt_orbitMetricInv_o3BasePoint α β).mul
      (differentiableAt_killingFull_o3 β J o3BasePoint)
  rw [heq, pderiv_sub M (φ := fun _ ↦ (if I = J then (1 : ℝ) else 0))
    (ψ := fun y ↦ ∑ α : Fin 3, ∑ β : Fin 3, killingFull o3GaugeSlice α y I *
      (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y J))
    (differentiableAt_const _)
    (DifferentiableAt.fun_sum fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
      (differentiableAt_killingFull_o3 α I o3BasePoint).mul (hd2 α β)),
    pderiv_const, zero_sub,
    pderiv_sum Finset.univ M
      (φ := fun α y ↦ ∑ β : Fin 3, killingFull o3GaugeSlice α y I *
        (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y J))
      fun α _ ↦ DifferentiableAt.fun_sum fun β _ ↦
        (differentiableAt_killingFull_o3 α I o3BasePoint).mul (hd2 α β)]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [pderiv_sum Finset.univ M
    (φ := fun β y ↦ killingFull o3GaugeSlice α y I *
      (orbitMetricInv o3GaugeSlice y α β * killingFull o3GaugeSlice β y J))
    fun β _ ↦ (differentiableAt_killingFull_o3 α I o3BasePoint).mul (hd2 α β)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [pderiv_mul M (differentiableAt_killingFull_o3 α I o3BasePoint) (hd2 α β),
    pderiv_mul M (differentiableAt_orbitMetricInv_o3BasePoint α β)
      (differentiableAt_killingFull_o3 β J o3BasePoint),
    pderiv_killingFull_o3_eq, pderiv_killingFull_o3_eq]
  ring

private theorem horizMetricInv_o3BasePoint_three (J : Idx 6 3) :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl 3) J =
      if J = Sum.inl 3 then 2 else if J = Sum.inr 0 then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inl_inr, mul_zero, zero_mul, add_zero,
    Finset.sum_const_zero, o3GaugeSlice_metricP, inv_one, Matrix.one_apply]
  cases J with
  | inl B =>
    simp only [projN_o3BasePoint_inl_inl]
    fin_cases B <;> simp [Fin.sum_univ_six]; norm_num
  | inr b =>
    simp only [projN_o3BasePoint_inl_inl, projN_o3BasePoint_inr_inl]
    fin_cases b <;> simp [Fin.sum_univ_six]

private theorem horizMetricInv_o3BasePoint_inr_one (J : Idx 6 3) :
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inr 1) J =
      if J = Sum.inr 1 then 1 else 0 := by
  rw [horizMetricInv_apply]
  simp only [Fintype.sum_sum_type, metricFullInv_inl_inl, metricFullInv_inl_inr,
    metricFullInv_inr_inl, metricFullInv_inr_inr, projN_inr_inr,
    o3GaugeSlice_metricV, inv_one, Matrix.one_apply]
  cases J with
  | inl B => simp [projN_o3BasePoint_inr_inl]
  | inr b =>
    simp only [projN_o3BasePoint_inr_inl]
    fin_cases b <;> simp

private theorem horizChristoffel_o3BasePoint_eval :
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr 2) (Sum.inl 0) = 0 ∧
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr 2) (Sum.inl 5) = 1 / 4 ∧
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inr 1) (Sum.inr 0) (Sum.inl 3) = 2 / 9 ∧
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 0) (Sum.inr 2) (Sum.inl 0) = 0 ∧
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 5) (Sum.inr 2) (Sum.inl 5) = 0 ∧
    horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl 3) (Sum.inr 0) (Sum.inl 3) = 0 := by
  simp only [horizChristoffel_def, horizMetricInv_o3BasePoint_inr_one,
    horizMetricInv_o3BasePoint_zero, horizMetricInv_o3BasePoint_five,
    horizMetricInv_o3BasePoint_three]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_six, Fin.sum_univ_three]
  simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq, ↓reduceIte,
    or_self, or_false, false_or, one_mul, zero_mul, add_zero, zero_add]
  simp only [horizChristoffelLower_def, pderiv_horizMetric_o3BasePoint,
    orbitMetricInv_o3BasePoint, killingFull_o3BasePoint, Matrix.diagonal_apply]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
  simp only [pderiv_orbitMetricInv_o3BasePoint, orbitMetricInv_o3BasePoint,
    killingFull_o3BasePoint, Matrix.diagonal_apply, dKillingO3, Fintype.sum_sum_type,
    Fin.sum_univ_six, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_two, ↓reduceIte, Fin.reduceEq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Compiling counterexample to Section 3.3 eq. line 1411 of `arXiv:2302.06095v2`: on
`o3GaugeSlice` at `o3BasePoint` (`a = 1`), the left-hand side equals `-(85 / 216)`, whereas the
literal printed right-hand side with upper Christoffel index `E` (`Sum.inl E`) equals `0`. -/
theorem checkRicciRemainder_PV_1411_counterexample :
    -(∑ A : Fin 6, ∑ b : Fin 3, ∑ q : Fin 3,
        horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl A) (Sum.inr b) *
          checkGamma o3GaugeSlice o3BasePoint 1
            (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) *
          ∑ α : Fin 3, checkGamma o3GaugeSlice o3BasePoint 1
            (Sum.inr α) (Sum.inr α) (Sum.inl (Sum.inr q))) ≠
      -(1 / 2 : ℝ) * ∑ E : Fin 6, ∑ b : Fin 3, ∑ q : Fin 3,
        horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) *
          horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) (Sum.inl E) *
          sigmaDeriv o3GaugeSlice o3BasePoint (Sum.inr q) := by
  have hU : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra o3Model O3) :=
    @isUnimodular_of_compactSpace _ _ _ _ _ _ o3Model O3 _ _ _ _ compactSpace_o3
  rw [sum_PV_checkGamma_inr_diag o3GaugeSlice o3BasePoint_mem_fullDomain 1]
  rcases horizChristoffel_o3BasePoint_eval with ⟨h120, h125, h103, h020, h525, h303⟩
  have hlhs : (-(1 / 2 : ℝ) * ∑ E : Fin 6, ∑ b : Fin 3, ∑ q : Fin 3,
      horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) *
        horizChristoffel o3GaugeSlice o3BasePoint (Sum.inr q) (Sum.inr b) (Sum.inl E) *
        sigmaDeriv o3GaugeSlice o3BasePoint (Sum.inr q)) = -(85 / 216 : ℝ) := by
    simp_rw [horizMetricInv_o3BasePoint_inl_inr, sigmaDeriv_o3BasePoint_inr]
    simp [Fin.sum_univ_six, Fin.sum_univ_three, h120, h125, h103]
    norm_num
  have hrhs : (-(1 / 2 : ℝ) * ∑ E : Fin 6, ∑ b : Fin 3, ∑ q : Fin 3,
      horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) *
        horizChristoffel o3GaugeSlice o3BasePoint (Sum.inl E) (Sum.inr b) (Sum.inl E) *
        sigmaDeriv o3GaugeSlice o3BasePoint (Sum.inr q)) = 0 := by
    simp_rw [horizMetricInv_o3BasePoint_inl_inr, sigmaDeriv_o3BasePoint_inr]
    simp [Fin.sum_univ_six, Fin.sum_univ_three, h020, h525, h303]
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2302_06095

end
