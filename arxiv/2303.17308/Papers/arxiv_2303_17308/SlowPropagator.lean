module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.FastManifold
public import Papers.arxiv_2303_17308.SlowManifold

import PaperLib.Analysis.Matrix.ContinuumStrain
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Slow Propagator, Overlap Matrix, Direct-Sum Decomposition, and Shadow Approximation

Formalizes Section 5 lines 394–442 of `arXiv:2303.17308v2` ($\mathcal{K}_{\epsilon, T}$,
overlap matrix $E(\epsilon) = I_{\bar{d}} + \epsilon^2 C(\epsilon)$, Lemma 3, direct sum
$\mathcal{D}_\epsilon \oplus \mathcal{F}_\epsilon = M_n(\mathbb{C})$, and uniqueness of
$\mathcal{D}_\epsilon$) under standard Lean axioms; Lemma 4 lives in `SecondOrderApprox`.

## Main declarations
- `HermitianQuasiBasis.dBar_pos`, `isCompl_range_k0Bar_fastSubspace0`, `finrank_fastSubspace0`
- `TwoScaleGKSL.kEpsT`, `kEpsTOnSlow0`, `isCPTP_kEpsT`, `trace_kEpsTOnSlow0`,
  `posSemidef_kEpsTOnSlow0`, `HermitianQuasiBasis.trace_S_mul_kEpsT`
- `HermitianQuasiBasis.overlapMatrix`, `overlapC`, `overlapRem`, `slowPropEpsThreshold`,
  `isUnit_overlapMatrix`, `norm_overlapMatrix_inv_sub_one_le`, `overlapInitCoord`
- `HermitianQuasiBasis.isCompl_slowSubspace_fastSubspace`, `slowSubspace_eq_backward_subexp`,
  `slowSubspace_unique_of_invariant`, `slowShadowCoord`, `lemma_approx`

## Source correspondence & errata
Cites Section 2.2 (lines 215–219), Section 3 (line 315), and Section 5 (`\label{sec:slowPropa}`,
lines 394–442, Lemma 3 `\label{lem:Approx}`) of `main.tex`
(`arXiv:2303.17308v2`). No errata in Section 5.
-/

public section
noncomputable section
namespace Papers.arxiv_2303_17308
open scoped Matrix ComplexOrder InnerProductSpace
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

private def traceBilinReCLM (n : Type*) [Fintype n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (X Y : Matrix n n ℂ) ↦ ((X * Y).trace).re)
      (fun _ _ _ ↦ by rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re])
      (fun r X Y ↦ by
        change ((((r : ℂ) • X) * Y).trace).re = r * ((X * Y).trace).re
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul])
      (fun _ _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re])
      (fun r X Y ↦ by
        change ((X * ((r : ℂ) • Y)).trace).re = r * ((X * Y).trace).re
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]))
    1 fun X Y ↦ by
      simp only [LinearMap.mk₂_apply, one_mul, Real.norm_eq_abs]
      have hcs := norm_trace_conjTranspose_mul_le (Xᴴ) Y
      rw [Matrix.conjTranspose_conjTranspose, Matrix.frobenius_norm_conjTranspose] at hcs
      exact (Complex.abs_re_le_norm _).trans hcs

private lemma superopExp_comm {n : Type*} [Fintype n] (ℒ : Module.End ℂ (Matrix n n ℂ))
    (s : ℝ) (X : Matrix n n ℂ) : Matrix.superopExp s ℒ (ℒ X) = ℒ (Matrix.superopExp s ℒ X) := by
  let +nondep : CompleteSpace (Matrix n n ℂ →L[ℂ] Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ
    _
  let Lc := LinearMap.toContinuousLinearMap ℒ
  change (NormedSpace.exp (s • Lc) * Lc) X = (Lc * NormedSpace.exp (s • Lc)) X
  rw [((Commute.refl Lc).smul_right s).exp_right]

/-! ### Positive slow dimension and unperturbed direct sum $\mathcal{D}_0 \oplus \mathcal{F}_0$ -/

namespace HermitianQuasiBasis
variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

/-- The slow dimension $\bar{d} = \dim_{\mathbb{C}} \mathcal{D}_0$ is strictly positive. -/
theorem dBar_pos : 0 < B.dBar := by
  classical
  by_contra! h0
  have hk1 : G.k0Bar (1 : Matrix G.n G.n ℂ) = 0 := by
    rw [B.k0Bar_eq_sum]
    exact Finset.sum_eq_zero fun d _ ↦ Fin.elim0 (Nat.eq_zero_of_le_zero h0 ▸ d)
  have htr := congrArg Matrix.trace hk1
  rw [G.isCPTP_k0Bar.2 1, Matrix.trace_one, Matrix.trace_zero] at htr
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htr

/-- Unperturbed direct-sum decomposition $\mathcal{D}_0 \oplus \mathcal{F}_0 = M_n(\mathbb{C})$. -/
theorem isCompl_range_k0Bar_fastSubspace0 : IsCompl (LinearMap.range G.k0Bar) B.fastSubspace0 := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro ρ ⟨h1, h2⟩
    rw [Submodule.mem_bot, ← G.mem_range_k0Bar_iff.mp h1,
      LinearMap.mem_ker.mp (B.fastSubspace0_eq_ker_k0Bar ▸ h2)]
  · rw [Submodule.eq_top_iff']; intro ρ
    have h1 : G.k0Bar ρ ∈ LinearMap.range G.k0Bar := ⟨ρ, rfl⟩
    have h2 : ρ - G.k0Bar ρ ∈ B.fastSubspace0 := by
      rw [B.fastSubspace0_eq_ker_k0Bar, LinearMap.mem_ker, map_sub, G.k0Bar_k0Bar, sub_self]
    simpa [add_sub_cancel] using Submodule.add_mem_sup h1 h2

/-- Codimension $\bar{d}$ of $\mathcal{F}_0$:
$\dim_{\mathbb{C}} \mathcal{F}_0 + \bar{d} = |n|^2$. -/
theorem finrank_fastSubspace0 :
    Module.finrank ℂ B.fastSubspace0 + B.dBar = Fintype.card G.n ^ 2 := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq B.fastSubspace0 (LinearMap.range G.k0Bar)
  rw [B.isCompl_range_k0Bar_fastSubspace0.symm.sup_eq_top,
    B.isCompl_range_k0Bar_fastSubspace0.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    B.finrank_range_k0Bar, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hsup
  exact hsup.symm
end HermitianQuasiBasis

/-! ### Projected slow propagator $\mathcal{K}_{\epsilon, T}$ -/

namespace TwoScaleGKSL
variable (G : TwoScaleGKSL)

/-- Projected slow propagator $\mathcal{K}_{\epsilon, T}(\rho_0) :=
\overline{\mathcal{K}}_0(\exp(T(\mathcal{L}_0 + \epsilon \mathcal{L}_1))(\rho_0))$. -/
def kEpsT (ε T : ℝ) : Module.End ℂ (Matrix G.n G.n ℂ) :=
  G.k0Bar.comp (Matrix.superopExp T (G.lEps ε))
theorem kEpsT_def (ε T : ℝ) :
    G.kEpsT ε T = G.k0Bar.comp (Matrix.superopExp T (G.lEps ε)) := by rfl
@[simp] theorem kEpsT_apply (ε T : ℝ) (ρ₀ : Matrix G.n G.n ℂ) :
    G.kEpsT ε T ρ₀ = G.k0Bar (Matrix.superopExp T (G.lEps ε) ρ₀) := by rfl
theorem kEpsT_mem_range_k0Bar (ε T : ℝ) (ρ₀ : Matrix G.n G.n ℂ) :
    G.kEpsT ε T ρ₀ ∈ LinearMap.range G.k0Bar := ⟨Matrix.superopExp T (G.lEps ε) ρ₀, rfl⟩
/-- Restriction of $\mathcal{K}_{\epsilon, T}$ as an endomorphism
$\mathcal{D}_0 \to \mathcal{D}_0$. -/
def kEpsTOnSlow0 (ε T : ℝ) : Module.End ℂ (LinearMap.range G.k0Bar) :=
  LinearMap.restrict (G.kEpsT ε T) fun ρ _ ↦ G.kEpsT_mem_range_k0Bar ε T ρ
theorem kEpsTOnSlow0_def (ε T : ℝ) :
    G.kEpsTOnSlow0 ε T =
      LinearMap.restrict (G.kEpsT ε T) fun ρ _ ↦ G.kEpsT_mem_range_k0Bar ε T ρ := by rfl
@[simp] theorem coe_kEpsTOnSlow0_apply (ε T : ℝ) (ρ₀ : LinearMap.range G.k0Bar) :
    (G.kEpsTOnSlow0 ε T ρ₀ : Matrix G.n G.n ℂ) = G.kEpsT ε T ρ₀ := by rfl
theorem isCPTP_kEpsT {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) : Matrix.IsCPTP (G.kEpsT ε T) :=
  G.isCPTP_k0Bar.comp (G.isCPTP_superopExp_lEps hε hT)
theorem trace_kEpsTOnSlow0 {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (ρ₀ : LinearMap.range G.k0Bar) :
    (G.kEpsTOnSlow0 ε T ρ₀ : Matrix G.n G.n ℂ).trace = (ρ₀ : Matrix G.n G.n ℂ).trace := by
  rw [coe_kEpsTOnSlow0_apply]; exact (G.isCPTP_kEpsT hε hT).2 ρ₀
theorem posSemidef_kEpsTOnSlow0 {ε T : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T)
    {ρ₀ : LinearMap.range G.k0Bar} (hρ₀ : (ρ₀ : Matrix G.n G.n ℂ).PosSemidef) :
    (G.kEpsTOnSlow0 ε T ρ₀ : Matrix G.n G.n ℂ).PosSemidef := by
  rw [coe_kEpsTOnSlow0_apply]; exact (G.isCPTP_kEpsT hε hT).1.posSemidef hρ₀
theorem isHermitian_kEpsT (ε T : ℝ) {ρ₀ : Matrix G.n G.n ℂ} (hρ₀ : ρ₀.IsHermitian) :
    (G.kEpsT ε T ρ₀).IsHermitian := by
  rw [kEpsT_apply]; refine G.isHermitian_k0Bar ?_
  rw [Matrix.IsHermitian, ← G.superopExp_lEps_conjTranspose, hρ₀.eq]
end TwoScaleGKSL

namespace HermitianQuasiBasis
variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

theorem trace_S_mul_kEpsT (d : Fin B.dBar) (ε T : ℝ) (ρ₀ : Matrix G.n G.n ℂ) :
    (B.S d * G.kEpsT ε T ρ₀).trace = (B.J d * Matrix.superopExp T (G.lEps ε) ρ₀).trace := by
  rw [G.kEpsT_apply, B.trace_S_mul_k0Bar]

/-! ### Overlap matrix $E(\epsilon) = I_{\bar{d}} + \epsilon^2 C(\epsilon)$ -/
section OverlapMatrix

private lemma tsum_sub_zero_eq_smul_tail {v : ℕ → Matrix G.n G.n ℂ} {M K ε : ℝ} (hK : 0 < K)
    (hv : ∀ n, ‖v n‖ ≤ M * K ^ n) (hε : |ε| < K⁻¹) :
    (∑' n : ℕ, (ε ^ n) • v n) - v 0 = (ε : ℂ) • ∑' n : ℕ, (ε ^ n) • v (n + 1) := by
  have hv1 : ∀ n, ‖v (n + 1)‖ ≤ (M * K) * K ^ n :=
    fun n ↦ (hv (n + 1)).trans_eq (by rw [pow_succ']; ring)
  rw [(summable_pow_smul_of_bound hK hv hε).tsum_eq_zero_add, pow_zero, one_smul,
    add_sub_cancel_left]
  let L : Matrix G.n G.n ℂ →L[ℝ] Matrix G.n G.n ℂ := ε • ContinuousLinearMap.id ℝ _
  have hL : (ε : ℂ) • ∑' n : ℕ, (ε ^ n) • v (n + 1) = L (∑' n : ℕ, (ε ^ n) • v (n + 1)) := by
    ext i j; simp [L, Complex.real_smul]
  rw [hL, L.map_tsum (summable_pow_smul_of_bound hK hv1 hε)]
  exact tsum_congr fun n ↦ by simp [L, smul_smul, ← pow_succ]

private lemma norm_tsum_tail_le {w : ℕ → Matrix G.n G.n ℂ} {M K ε : ℝ} (hK : 0 < K)
    (hw : ∀ n, ‖w n‖ ≤ M * K ^ n) (hε : |ε| ≤ (2 * K)⁻¹) : ‖∑' n : ℕ, (ε ^ n) • w n‖ ≤ 2 * M := by
  have hsub := norm_tsum_pow_smul_sub_zero_le hK hw hε
  have h0 : ‖w 0‖ ≤ M := by simpa using hw 0
  have hM : 0 ≤ M := (norm_nonneg _).trans h0
  have h2 : 2 * M * K * |ε| ≤ M :=
    (mul_le_mul_of_nonneg_left hε (by positivity)).trans_eq (by field_simp [hK.ne'])
  simpa using (norm_add_le ((∑' n : ℕ, (ε ^ n) • w n) - w 0) (w 0)).trans (by linarith)

/-- Shifted fast-operator tail series $\sum_{n=0}^\infty \epsilon^n \widehat{J}_d^{(n+1)}$. -/
def fastOpTail (ε : ℝ) (d : Fin B.dBar) : Matrix G.n G.n ℂ :=
  ∑' n, (ε ^ n) • B.fastOpCoeff (n + 1) d
theorem fastOpTail_def (ε : ℝ) (d : Fin B.dBar) :
    B.fastOpTail ε d = ∑' n : ℕ, (ε ^ n) • B.fastOpCoeff (n + 1) d := by rfl
/-- Shifted slow-basis tail series $\sum_{n=0}^\infty \epsilon^n \mathbf{S}_d^{(n+1)}$. -/
def slowBasisTail (ε : ℝ) (d : Fin B.dBar) : Matrix G.n G.n ℂ :=
  ∑' n, (ε ^ n) • B.slowBasisCoeff (n + 1) d
theorem slowBasisTail_def (ε : ℝ) (d : Fin B.dBar) :
    B.slowBasisTail ε d = ∑' n : ℕ, (ε ^ n) • B.slowBasisCoeff (n + 1) d := by rfl
theorem fastOp_sub_J {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    B.fastOp ε d - B.J d = (ε : ℂ) • B.fastOpTail ε d := by
  rw [fastOp_def, fastOpTail_def, ← B.fastOpCoeff_zero d]
  exact tsum_sub_zero_eq_smul_tail B.fastGrowthK_pos (fun n ↦ B.norm_fastOpCoeff_le n d) hε
theorem slowBasis_sub_S {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    B.slowBasis ε d - B.S d = (ε : ℂ) • B.slowBasisTail ε d := by
  rw [slowBasis_def, slowBasisTail_def, ← B.slowBasisCoeff_zero d]
  exact tsum_sub_zero_eq_smul_tail B.slowGrowthK_pos (fun n ↦ B.norm_slowBasisCoeff_le n d) hε
theorem analyticAt_fastOpTail {ε : ℝ} (hε : |ε| < B.fastGrowthK⁻¹) (d : Fin B.dBar) :
    AnalyticAt ℝ (fun x ↦ B.fastOpTail x d) ε :=
  analyticAt_tsum_pow_smul_of_bound (M := B.fastGrowthM * B.fastGrowthK) B.fastGrowthK_pos
    (fun n ↦ (B.norm_fastOpCoeff_le (n + 1) d).trans_eq (by rw [pow_succ']; ring)) hε
theorem analyticAt_slowBasisTail {ε : ℝ} (hε : |ε| < B.slowGrowthK⁻¹) (d : Fin B.dBar) :
    AnalyticAt ℝ (fun x ↦ B.slowBasisTail x d) ε :=
  analyticAt_tsum_pow_smul_of_bound (M := B.slowGrowthM * B.slowGrowthK) B.slowGrowthK_pos
    (fun n ↦ (B.norm_slowBasisCoeff_le (n + 1) d).trans_eq (by rw [pow_succ']; ring)) hε
theorem norm_fastOpTail_le {ε : ℝ} (hε : |ε| ≤ (2 * B.fastGrowthK)⁻¹) (d : Fin B.dBar) :
    ‖B.fastOpTail ε d‖ ≤ 2 * B.fastGrowthM * B.fastGrowthK := by
  rw [fastOpTail_def]
  exact (norm_tsum_tail_le (M := B.fastGrowthM * B.fastGrowthK) B.fastGrowthK_pos
    (fun n ↦ (B.norm_fastOpCoeff_le (n + 1) d).trans_eq (by rw [pow_succ']; ring))
    hε).trans_eq (by ring)
theorem norm_slowBasisTail_le {ε : ℝ} (hε : |ε| ≤ (2 * B.slowGrowthK)⁻¹) (d : Fin B.dBar) :
    ‖B.slowBasisTail ε d‖ ≤ 2 * B.slowGrowthM * B.slowGrowthK := by
  rw [slowBasisTail_def]
  exact (norm_tsum_tail_le (M := B.slowGrowthM * B.slowGrowthK) B.slowGrowthK_pos
    (fun n ↦ (B.norm_slowBasisCoeff_le (n + 1) d).trans_eq (by rw [pow_succ']; ring))
    hε).trans_eq (by ring)
theorem norm_slowBasis_sub_S_le {ε : ℝ} (hε : |ε| ≤ (2 * B.slowGrowthK)⁻¹) (d : Fin B.dBar) :
    ‖B.slowBasis ε d - B.S d‖ ≤ 2 * B.slowGrowthM * B.slowGrowthK * |ε| := by
  simpa [slowBasis_def] using
    norm_tsum_pow_smul_sub_zero_le B.slowGrowthK_pos (fun n ↦ B.norm_slowBasisCoeff_le n d) hε

/-- Overlap matrix $E(\epsilon) \in M_{\bar{d}}(\mathbb{R})$ (`main.tex` line 402). -/
def overlapMatrix (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ :=
  Matrix.of fun d d' ↦ ((B.fastOp ε d * B.slowBasis ε d').trace).re
theorem overlapMatrix_def (ε : ℝ) :
    B.overlapMatrix ε = Matrix.of fun d d' ↦ ((B.fastOp ε d * B.slowBasis ε d').trace).re := by rfl
@[simp] theorem overlapMatrix_apply (ε : ℝ) (d d' : Fin B.dBar) :
    B.overlapMatrix ε d d' = ((B.fastOp ε d * B.slowBasis ε d').trace).re := by rfl
@[simp] theorem overlapMatrix_zero : B.overlapMatrix 0 = 1 := by
  ext d d'; simp [Matrix.one_apply]; split_ifs <;> simp
theorem overlapMatrix_coe (ε : ℝ) (d d' : Fin B.dBar) :
    ((B.overlapMatrix ε d d' : ℝ) : ℂ) = (B.fastOp ε d * B.slowBasis ε d').trace := by
  have him := trace_mul_im_eq_zero_of_isHermitian
    (B.isHermitian_fastOp ε d) (B.isHermitian_slowBasis ε d')
  exact Complex.ext (by simp) (by simp [him])

/-- Second-order coefficient $C(\epsilon)$ in $E(\epsilon) = I_{\bar{d}} + \epsilon^2 C(\epsilon)$.
-/
def overlapC (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ :=
  Matrix.of fun d d' ↦ ((B.fastOpTail ε d * B.slowBasisTail ε d').trace).re
theorem overlapC_def (ε : ℝ) :
    B.overlapC ε =
      Matrix.of fun d d' ↦ ((B.fastOpTail ε d * B.slowBasisTail ε d').trace).re := by rfl
@[simp] theorem overlapC_apply (ε : ℝ) (d d' : Fin B.dBar) :
    B.overlapC ε d d' = ((B.fastOpTail ε d * B.slowBasisTail ε d').trace).re := by rfl
theorem overlapMatrix_eq_one_add_sq_smul {ε : ℝ}
    (hε : |ε| < min B.slowGrowthK⁻¹ B.fastGrowthK⁻¹) :
    B.overlapMatrix ε = 1 + (ε ^ 2) • B.overlapC ε := by
  have hε_s := lt_of_lt_of_le hε (min_le_left _ _)
  have hε_f := lt_of_lt_of_le hε (min_le_right _ _)
  ext d d'
  have hid : (B.fastOp ε d - B.J d) * (B.slowBasis ε d' - B.S d') =
      B.fastOp ε d * B.slowBasis ε d' - B.fastOp ε d * B.S d' -
        B.J d * B.slowBasis ε d' + B.J d * B.S d' := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hprod : (B.fastOp ε d - B.J d) * (B.slowBasis ε d' - B.S d') =
      ((ε ^ 2 : ℝ) : ℂ) • (B.fastOpTail ε d * B.slowBasisTail ε d') := by
    rw [B.fastOp_sub_J hε_f d, B.slowBasis_sub_S hε_s d', Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Complex.ofReal_mul, ← sq]
  have htr := congrArg (fun M : Matrix G.n G.n ℂ ↦ M.trace.re) (hid.symm.trans hprod)
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    B.trace_fastOp_mul_S hε_f d d', B.trace_J_mul_slowBasis hε_s d d', B.trace_J_mul_S d d',
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, overlapMatrix_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, overlapC_apply] at htr ⊢
  by_cases hdd : d = d' <;> simp [hdd] at htr ⊢ <;> linarith

private lemma analyticAt_matrix_trace_re {f g : Fin B.dBar → ℝ → Matrix G.n G.n ℂ} {ε : ℝ}
    (hf : ∀ d, AnalyticAt ℝ (f d) ε) (hg : ∀ d, AnalyticAt ℝ (g d) ε) :
    AnalyticAt ℝ (fun x ↦ Matrix.of fun d d' ↦ ((f d x * g d' x).trace).re) ε := by
  classical
  have hsum : (fun x ↦ Matrix.of fun d d' ↦ ((f d x * g d' x).trace).re) = fun x ↦
      ∑ d : Fin B.dBar, ∑ d' : Fin B.dBar,
        ((f d x * g d' x).trace).re • Matrix.single d d' (1 : ℝ) := by
    ext x a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single a fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi],
      Fintype.sum_eq_single b fun j hj ↦ by simp [hj]]; simp
  rw [hsum]
  exact Finset.analyticAt_fun_sum _ fun d _ ↦ Finset.analyticAt_fun_sum _ fun d' _ ↦
    ((((traceBilinReCLM G.n).analyticAt_bilinear (f d ε, g d' ε)).comp₂ (hf d) (hg d')).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)).smul analyticAt_const

theorem analyticAt_overlapC {ε : ℝ} (hε : |ε| < min B.slowGrowthK⁻¹ B.fastGrowthK⁻¹) :
    AnalyticAt ℝ B.overlapC ε := B.analyticAt_matrix_trace_re
  (fun d ↦ B.analyticAt_fastOpTail (lt_of_lt_of_le hε (min_le_right _ _)) d)
  (fun d ↦ B.analyticAt_slowBasisTail (lt_of_lt_of_le hε (min_le_left _ _)) d)
theorem analyticAt_overlapMatrix {ε : ℝ} (hε : |ε| < min B.slowGrowthK⁻¹ B.fastGrowthK⁻¹) :
    AnalyticAt ℝ B.overlapMatrix ε := B.analyticAt_matrix_trace_re
  (fun d ↦ B.analyticAt_fastOp (lt_of_lt_of_le hε (min_le_right _ _)) d)
  (fun d ↦ B.analyticAt_slowBasis (lt_of_lt_of_le hε (min_le_left _ _)) d)

/-- Overlap remainder $E(\epsilon) - I_{\bar{d}} \in M_{\bar{d}}(\mathbb{R})$. -/
def overlapRem (ε : ℝ) : Matrix (Fin B.dBar) (Fin B.dBar) ℝ := B.overlapMatrix ε - 1
theorem overlapRem_def (ε : ℝ) : B.overlapRem ε = B.overlapMatrix ε - 1 := by rfl
/-- Bound on $\|C(\epsilon)\|_F$ for
$|\epsilon| \le (2\max(K_{\mathrm{slow}},K_{\mathrm{fast}}))^{-1}$. -/
def overlapCBound : ℝ :=
  4 * (B.dBar : ℝ) * B.fastGrowthM * B.fastGrowthK * B.slowGrowthM * B.slowGrowthK + 1
theorem overlapCBound_pos : 0 < B.overlapCBound := by
  rw [overlapCBound]; have := B.fastGrowthM_pos; have := B.fastGrowthK_pos
  have := B.slowGrowthM_pos; have := B.slowGrowthK_pos; positivity

private lemma norm_overlapC_le {ε : ℝ} (hε : |ε| ≤ (2 * max B.slowGrowthK B.fastGrowthK)⁻¹) :
    ‖B.overlapC ε‖ ≤ B.overlapCBound := by
  have hs := B.slowGrowthK_pos; have hf := B.fastGrowthK_pos
  have hε_s : |ε| ≤ (2 * B.slowGrowthK)⁻¹ :=
    hε.trans (inv_anti₀ (by positivity) (by linarith [le_max_left B.slowGrowthK B.fastGrowthK]))
  have hε_f : |ε| ≤ (2 * B.fastGrowthK)⁻¹ :=
    hε.trans (inv_anti₀ (by positivity) (by linarith [le_max_right B.slowGrowthK B.fastGrowthK]))
  let K := 4 * B.fastGrowthM * B.fastGrowthK * B.slowGrowthM * B.slowGrowthK
  have hK : 0 ≤ K := by have := B.fastGrowthM_pos; have := B.slowGrowthM_pos; dsimp [K]; positivity
  have hpt (d d' : Fin B.dBar) : |B.overlapC ε d d'| ≤ K := by
    rw [overlapC_apply]
    have hcs := norm_trace_conjTranspose_mul_le ((B.fastOpTail ε d)ᴴ) (B.slowBasisTail ε d')
    rw [Matrix.conjTranspose_conjTranspose, Matrix.frobenius_norm_conjTranspose] at hcs
    calc |((B.fastOpTail ε d * B.slowBasisTail ε d').trace).re|
        ≤ ‖(B.fastOpTail ε d * B.slowBasisTail ε d').trace‖ := Complex.abs_re_le_norm _
      _ ≤ ‖B.fastOpTail ε d‖ * ‖B.slowBasisTail ε d'‖ := hcs
      _ ≤ (2 * B.fastGrowthM * B.fastGrowthK) * (2 * B.slowGrowthM * B.slowGrowthK) := mul_le_mul
          (B.norm_fastOpTail_le hε_f d) (B.norm_slowBasisTail_le hε_s d') (norm_nonneg _)
          (by have := B.fastGrowthM_pos; positivity)
      _ = K := by dsimp [K]; ring
  have hsq : ‖B.overlapC ε‖ ^ 2 ≤ ((B.dBar : ℝ) * K) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [Real.rpow_two, Real.norm_eq_abs]
    exact (Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun d' _ ↦
      pow_le_pow_left₀ (abs_nonneg _) (hpt d d') 2).trans_eq (by simp [sq]; ring)
  have hle : ‖B.overlapC ε‖ ≤ (B.dBar : ℝ) * K :=
    le_of_sq_le_sq hsq (mul_nonneg (Nat.cast_nonneg _) hK)
  rw [overlapCBound]; dsimp [K] at hle; linarith

/-- Threshold $\epsilon_0 > 0$ ensuring convergence,
$\|E(\epsilon) - I_{\bar{d}}\|_{\mathrm{op}} \le 1/2$, and
$\|F(\epsilon)\|_{\mathrm{op}} < \gamma_0 / 4$. -/
def slowPropEpsThreshold : ℝ :=
  min (min B.fastEpsThreshold (2 * max B.slowGrowthK B.fastGrowthK)⁻¹)
    (min (1 / Real.sqrt (2 * B.overlapCBound)) (G.γ₀ / (9 * B.slowGenGrowthM * B.slowGrowthK)))
theorem slowPropEpsThreshold_pos : 0 < B.slowPropEpsThreshold := by
  rw [slowPropEpsThreshold]; have := B.fastEpsThreshold_pos; have := B.overlapCBound_pos
  have := G.hγ₀; have := B.slowGenGrowthM_pos; have := B.slowGrowthK_pos
  have : 0 < max B.slowGrowthK B.fastGrowthK := lt_of_lt_of_le B.slowGrowthK_pos (le_max_left _ _)
  exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
theorem slowPropEpsThreshold_le_fast : B.slowPropEpsThreshold ≤ B.fastEpsThreshold :=
  (min_le_left _ _).trans (min_le_left _ _)
theorem slowPropEpsThreshold_le_inv_two_max :
    B.slowPropEpsThreshold ≤ (2 * max B.slowGrowthK B.fastGrowthK)⁻¹ :=
  (min_le_left _ _).trans (min_le_right _ _)
theorem abs_le_two_slow_of_le_threshold {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    |ε| ≤ (2 * B.slowGrowthK)⁻¹ := by
  have hs := B.slowGrowthK_pos
  exact (hε.trans B.slowPropEpsThreshold_le_inv_two_max).trans
    (inv_anti₀ (by positivity) (by linarith [le_max_left B.slowGrowthK B.fastGrowthK]))
theorem abs_lt_min_inv_of_le_threshold {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    |ε| < min B.slowGrowthK⁻¹ B.fastGrowthK⁻¹ := by
  have hs := B.slowGrowthK_pos; have hf := B.fastGrowthK_pos
  have hmax : |ε| ≤ (2 * B.fastGrowthK)⁻¹ := (hε.trans B.slowPropEpsThreshold_le_inv_two_max).trans
    (inv_anti₀ (by positivity) (by linarith [le_max_right B.slowGrowthK B.fastGrowthK]))
  exact lt_min
    (lt_of_le_of_lt (B.abs_le_two_slow_of_le_threshold hε) (inv_strictAnti₀ hs (by linarith)))
    (lt_of_le_of_lt hmax (inv_strictAnti₀ hf (by linarith)))
theorem norm_toEuclideanCLM_overlapRem_le_sq {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapRem ε)‖ ≤ B.overlapCBound * ε ^ 2 := by
  have hrem : B.overlapRem ε = (ε ^ 2) • B.overlapC ε := by
    rw [overlapRem_def, B.overlapMatrix_eq_one_add_sq_smul (B.abs_lt_min_inv_of_le_threshold hε),
      add_sub_cancel_left]
  refine (Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm _).trans ?_
  rw [hrem, norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (B.norm_overlapC_le (hε.trans B.slowPropEpsThreshold_le_inv_two_max)) (sq_nonneg ε)
theorem norm_toEuclideanCLM_overlapRem_le_half {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapRem ε)‖ ≤ 1 / 2 := by
  have hC := B.overlapCBound_pos
  have h1 : |ε| ≤ 1 / Real.sqrt (2 * B.overlapCBound) :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsq : ε ^ 2 ≤ (2 * B.overlapCBound)⁻¹ := by
    rw [← sq_abs]
    calc |ε| ^ 2 ≤ (1 / Real.sqrt (2 * B.overlapCBound)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (2 * B.overlapCBound)⁻¹ := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]
  exact (B.norm_toEuclideanCLM_overlapRem_le_sq hε).trans
    ((mul_le_mul_of_nonneg_left hsq hC.le).trans_eq (by field_simp [hC.ne']))
theorem norm_toEuclideanCLM_slowGen_lt {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (B.slowGen ε)‖ < G.γ₀ / 4 := by
  have hsub := norm_tsum_pow_smul_sub_zero_le B.slowGrowthK_pos B.norm_slowGenCoeff_le
    (B.abs_le_two_slow_of_le_threshold hε)
  rw [← B.slowGen_def, B.slowGenCoeff_zero, sub_zero] at hsub
  have h1 : |ε| ≤ G.γ₀ / (9 * B.slowGenGrowthM * B.slowGrowthK) :=
    hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMF := B.slowGenGrowthM_pos; have hK := B.slowGrowthK_pos; have hγ := G.hγ₀
  have hop := (Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm (B.slowGen ε)).trans hsub
  have hmul : 2 * B.slowGenGrowthM * B.slowGrowthK * |ε| ≤ (2 / 9 : ℝ) * G.γ₀ :=
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp [hMF.ne', hK.ne'])
  linarith

private lemma overlapMatrix_neumannInv {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    IsUnit (B.overlapMatrix ε) ∧
    Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹ =
      neumannInv (Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) (B.overlapRem ε)) := by
  let e := Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ)
  have ha : ‖e (B.overlapRem ε)‖ < 1 :=
    lt_of_le_of_lt (B.norm_toEuclideanCLM_overlapRem_le_half hε) (by norm_num)
  have h1a : 1 + e (B.overlapRem ε) = e (B.overlapMatrix ε) := by
    rw [overlapRem_def, map_sub, map_one, add_sub_cancel]
  have hr : B.overlapMatrix ε * e.symm (neumannInv (e (B.overlapRem ε))) = 1 := e.injective (by
    change e (B.overlapMatrix ε * e.symm (neumannInv (e (B.overlapRem ε)))) = e 1
    rw [map_mul, map_one, e.apply_symm_apply, ← h1a]; exact one_add_mul_neumannInv ha)
  have hl : e.symm (neumannInv (e (B.overlapRem ε))) * B.overlapMatrix ε = 1 := e.injective (by
    change e (e.symm (neumannInv (e (B.overlapRem ε))) * B.overlapMatrix ε) = e 1
    rw [map_mul, map_one, e.apply_symm_apply, ← h1a]; exact neumannInv_mul_one_add ha)
  have hu : IsUnit (B.overlapMatrix ε) := ⟨⟨B.overlapMatrix ε, _, hr, hl⟩, rfl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hinv : (B.overlapMatrix ε)⁻¹ = e.symm (neumannInv (e (B.overlapRem ε))) := by
    calc (B.overlapMatrix ε)⁻¹
        = (_ * B.overlapMatrix ε) * (B.overlapMatrix ε)⁻¹ := by rw [hl, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  exact ⟨hu, by rw [hinv]; exact e.apply_symm_apply _⟩

theorem isUnit_overlapMatrix {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    IsUnit (B.overlapMatrix ε) := (B.overlapMatrix_neumannInv hε).1
theorem norm_toEuclideanCLM_overlapMatrix_inv_sub_one_le {ε : ℝ}
    (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) ((B.overlapMatrix ε)⁻¹ - 1)‖ ≤
      (2 * B.overlapCBound) * ε ^ 2 := by
  rw [map_sub, map_one, (B.overlapMatrix_neumannInv hε).2]
  exact (norm_neumannInv_sub_one_le (B.norm_toEuclideanCLM_overlapRem_le_half hε)).trans
    ((mul_le_mul_of_nonneg_left (B.norm_toEuclideanCLM_overlapRem_le_sq hε) zero_le_two).trans_eq
      (by ring))
theorem norm_toEuclideanCLM_overlapMatrix_inv_le {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹‖ ≤ 2 := by
  have hsub :
      ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) ((B.overlapMatrix ε)⁻¹ - 1)‖ ≤ 1 := by
    rw [map_sub, map_one, (B.overlapMatrix_neumannInv hε).2]
    exact (norm_neumannInv_sub_one_le (B.norm_toEuclideanCLM_overlapRem_le_half hε)).trans
      (by linarith [B.norm_toEuclideanCLM_overlapRem_le_half hε])
  have htri : ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) ((B.overlapMatrix ε)⁻¹ - 1)‖ +
        ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) 1‖ := by
    have heq : (B.overlapMatrix ε)⁻¹ = ((B.overlapMatrix ε)⁻¹ - 1) + 1 := (sub_add_cancel _ _).symm
    conv_lhs => rw [heq, map_add]
    exact norm_add_le _ _
  have h1 : ‖Matrix.toEuclideanCLM (n := Fin B.dBar) (𝕜 := ℝ) 1‖ ≤ 1 := by
    rw [map_one]; exact ContinuousLinearMap.norm_id_le
  linarith
theorem norm_overlapMatrix_inv_sub_one_le {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    ‖(B.overlapMatrix ε)⁻¹ - 1‖ ≤ (2 * Real.sqrt B.dBar * B.overlapCBound) * ε ^ 2 := by
  refine (Matrix.frobenius_norm_le_sqrt_card_mul_opNorm_toEuclideanCLM _).trans ?_
  rw [Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (B.norm_toEuclideanCLM_overlapMatrix_inv_sub_one_le hε)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Initial shadow coordinate $z_\epsilon(0) := E(\epsilon)^{-1} x(0)$ (`main.tex` line 409). -/
def overlapInitCoord (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) : EuclideanSpace ℝ (Fin B.dBar) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹ x₀
theorem overlapInitCoord_def (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    B.overlapInitCoord ε x₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹ x₀ := by rfl
theorem toEuclideanCLM_overlapMatrix_overlapInitCoord {ε : ℝ}
    (hε : |ε| ≤ B.slowPropEpsThreshold) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapMatrix ε) (B.overlapInitCoord ε x₀) = x₀ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (B.isUnit_overlapMatrix hε)
  rw [overlapInitCoord_def]
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapMatrix ε) *
    Matrix.toEuclideanCLM (𝕜 := ℝ) (B.overlapMatrix ε)⁻¹) x₀ = x₀
  rw [← map_mul, Matrix.mul_nonsing_inv _ hdet, map_one, one_apply_eq_self]
end OverlapMatrix

/-! ### Perturbed direct sum $\mathcal{D}_\epsilon \oplus \mathcal{F}_\epsilon$ and uniqueness -/
section DirectSumAndUniqueness

private def obliqueSlowProj (ε : ℝ) (ρ : Matrix G.n G.n ℂ) : Matrix G.n G.n ℂ :=
  ∑ d' : Fin B.dBar, (∑ d'' : Fin B.dBar, (((B.overlapMatrix ε)⁻¹ d' d'' : ℝ) : ℂ) *
    (B.fastOp ε d'' * ρ).trace) • B.slowBasis ε d'

private lemma sub_obliqueSlowProj_mem_fastSubspace {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold)
    (ρ : Matrix G.n G.n ℂ) : ρ - B.obliqueSlowProj ε ρ ∈ B.fastSubspace ε := by
  have hmul := Matrix.mul_nonsing_inv (B.overlapMatrix ε)
    ((Matrix.isUnit_iff_isUnit_det _).mp (B.isUnit_overlapMatrix hε))
  rw [B.mem_fastSubspace]; intro d
  rw [Matrix.mul_sub, Matrix.trace_sub, obliqueSlowProj, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← B.overlapMatrix_coe,
    mul_comm _ (B.overlapMatrix ε d _ : ℂ)]
  have hsum : (∑ d' : Fin B.dBar, (B.overlapMatrix ε d d' : ℂ) *
        ∑ d'' : Fin B.dBar, (((B.overlapMatrix ε)⁻¹ d' d'' : ℝ) : ℂ) *
          (B.fastOp ε d'' * ρ).trace) = (B.fastOp ε d * ρ).trace := by
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    have hentry (d'' : Fin B.dBar) :
        (∑ x : Fin B.dBar, (B.overlapMatrix ε d x : ℂ) * (((B.overlapMatrix ε)⁻¹ x d'' : ℝ) : ℂ)) =
          if d = d'' then 1 else 0 := by
      have hm := congrArg (fun M : Matrix (Fin B.dBar) (Fin B.dBar) ℝ ↦ (M d d'' : ℂ)) hmul
      by_cases hdd : d = d'' <;> simpa [Matrix.mul_apply, Matrix.one_apply, hdd] using hm
    simp_rw [← Finset.sum_mul, hentry]; simp
  rw [hsum, sub_self]

/-- **Perturbed Direct-Sum Decomposition**: $\mathcal{D}_\epsilon \oplus \mathcal{F}_\epsilon =
M_n(\mathbb{C})$ for $|\epsilon| \le \mathrm{slowPropEpsThreshold}$. -/
theorem isCompl_slowSubspace_fastSubspace {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    IsCompl (B.slowSubspace ε) (B.fastSubspace ε) := by
  have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (B.isUnit_overlapMatrix hε)
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro ρ ⟨h1, h2⟩
    have hρ := B.eq_sum_trace_J_mul_of_mem_slowSubspace hε_s h1
    let z : Fin B.dBar → ℂ := fun d ↦ (B.J d * ρ).trace
    have hz : ∀ d, ∑ d', (B.overlapMatrix ε d d' : ℂ) * z d' = 0 := fun d ↦ by
      have hf := B.mem_fastSubspace.mp h2 d; conv_lhs at hf => rw [hρ]
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
        ← B.overlapMatrix_coe, mul_comm _ (B.overlapMatrix ε d _ : ℂ)] at hf; exact hf
    have hinj (w : Fin B.dBar → ℝ) (hw : (B.overlapMatrix ε) *ᵥ w = 0) : w = 0 := by
      have := congrArg ((B.overlapMatrix ε)⁻¹ *ᵥ ·) hw
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have hz0 : z = 0 := funext fun d ↦ Complex.ext
      (congrFun (hinj (fun d ↦ (z d).re) (funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (hz i))) d)
      (congrFun (hinj (fun d ↦ (z d).im) (funext fun i ↦ by
        simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (hz i))) d)
    rw [Submodule.mem_bot, hρ]
    exact Finset.sum_eq_zero fun d _ ↦ by rw [show (B.J d * ρ).trace = z d from rfl, hz0]; simp
  · rw [Submodule.eq_top_iff']; intro ρ
    have h1 : B.obliqueSlowProj ε ρ ∈ B.slowSubspace ε := Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem _ _ (B.slowBasis_mem_slowSubspace ε d)
    rw [show ρ = B.obliqueSlowProj ε ρ + (ρ - B.obliqueSlowProj ε ρ) by abel]
    exact Submodule.add_mem_sup h1 (B.sub_obliqueSlowProj_mem_fastSubspace hε ρ)

/-- Codimension $\bar{d}$ of $\mathcal{F}_\epsilon$:
$\dim_{\mathbb{C}} \mathcal{F}_\epsilon + \bar{d} = |n|^2$. -/
theorem finrank_fastSubspace {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold) :
    Module.finrank ℂ (B.fastSubspace ε) + B.dBar = Fintype.card G.n ^ 2 := by
  have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
  have hc := B.isCompl_slowSubspace_fastSubspace hε
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (B.fastSubspace ε) (B.slowSubspace ε)
  rw [hc.symm.sup_eq_top, hc.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
    B.finrank_slowSubspace hε_s, Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at hsup
  exact hsup.symm

private lemma norm_slowEmbed_le (ε : ℝ) (x : EuclideanSpace ℝ (Fin B.dBar)) :
    ‖B.slowEmbed ε x‖ ≤ (∑ d : Fin B.dBar, ‖B.slowBasis ε d‖) * ‖x‖ := by
  rw [slowEmbed_def, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [norm_smul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x d) (norm_nonneg _)

private lemma slow_backward_growth {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold)
    {ρ : Matrix G.n G.n ℂ} (hρ : ρ ∈ B.slowSubspace ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.superopExp (-t) (G.lEps ε) ρ‖ ≤ C * Real.exp ((G.γ₀ / 4) * t) := by
  have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
  let xRe : EuclideanSpace ℝ (Fin B.dBar) := WithLp.toLp 2 fun d ↦ ((B.J d * ρ).trace).re
  let xIm : EuclideanSpace ℝ (Fin B.dBar) := WithLp.toLp 2 fun d ↦ ((B.J d * ρ).trace).im
  have hdecomp : ρ = B.slowEmbed ε xRe + Complex.I • B.slowEmbed ε xIm := by
    conv_lhs => rw [B.eq_sum_trace_J_mul_of_mem_slowSubspace hε_s hρ]
    simp only [slowEmbed_def, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [smul_smul, ← add_smul, mul_comm Complex.I]
      exact congrArg (· • B.slowBasis ε d) (Complex.re_add_im _).symm
  let Ssum : ℝ := ∑ d : Fin B.dBar, ‖B.slowBasis ε d‖
  have hS : 0 ≤ Ssum := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨Ssum * (‖xRe‖ + ‖xIm‖) + 1, by positivity, fun t ht ↦ ?_⟩
  rw [hdecomp, map_add, map_smul, B.superopExp_lEps_slowEmbed hε_s (-t) xRe,
    B.superopExp_lEps_slowEmbed hε_s (-t) xIm]
  have hprop_le : ‖B.slowPropagator ε (-t)‖ ≤ Real.exp ((G.γ₀ / 4) * t) := by
    let +nondep :
        NormedAlgebra ℚ (EuclideanSpace ℝ (Fin B.dBar) →L[ℝ] EuclideanSpace ℝ (Fin B.dBar)) :=
      .restrictScalars ℚ ℝ _
    rw [slowPropagator_def]
    refine (TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le _).trans
      (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (B.norm_toEuclideanCLM_slowGen_lt hε).le ht
  have hx (x : EuclideanSpace ℝ (Fin B.dBar)) :
      ‖B.slowEmbed ε (B.slowPropagator ε (-t) x)‖ ≤ Ssum * ‖x‖ * Real.exp ((G.γ₀ / 4) * t) :=
    (B.norm_slowEmbed_le ε _).trans ((mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ x).trans
        (mul_le_mul_of_nonneg_right hprop_le (norm_nonneg x))) hS).trans_eq (by ring))
  have hI : ‖Complex.I • B.slowEmbed ε (B.slowPropagator ε (-t) xIm)‖ ≤
      Ssum * ‖xIm‖ * Real.exp ((G.γ₀ / 4) * t) := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hx xIm
  have hexp : 0 ≤ Real.exp ((G.γ₀ / 4) * t) := (Real.exp_pos _).le
  refine (norm_add_le _ _).trans ((add_le_add (hx xRe) hI).trans ?_); nlinarith

private lemma mem_slowSubspace_of_backward_growth {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold)
    {ρ : Matrix G.n G.n ℂ} {μ C : ℝ} (hμ : μ < G.γ₀ / 2) (hC : 0 < C)
    (hgrowth : ∀ t : ℝ, 0 ≤ t → ‖Matrix.superopExp (-t) (G.lEps ε) ρ‖ ≤ C * Real.exp (μ * t)) :
    ρ ∈ B.slowSubspace ε := by
  have hε_f := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_right _ _)
  let ρ_s := B.obliqueSlowProj ε ρ; let ρ_f := ρ - ρ_s
  have hρ_s : ρ_s ∈ B.slowSubspace ε := Submodule.sum_mem _ fun d _ ↦
    Submodule.smul_mem _ _ (B.slowBasis_mem_slowSubspace ε d)
  obtain ⟨Cs, hCs, hgs⟩ := B.slow_backward_growth hε hρ_s
  let μ' := max μ (G.γ₀ / 4); have hμ' : μ' < G.γ₀ / 2 := max_lt hμ (by linarith [G.hγ₀])
  let K₀ : ℝ := G.M₀ + 2 * (Fintype.card G.n : ℝ)
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      ‖ρ_f‖ ≤ K₀ * (C + Cs) * Real.exp (-((G.γ₀ / 2) - μ') * t) := by
    let w_t := Matrix.superopExp (-t) (G.lEps ε) ρ_f
    have hinv : Matrix.superopExp t (G.lEps ε) w_t = ρ_f := by
      dsimp [w_t]; rw [← LinearMap.comp_apply, ← Matrix.superopExp_add, add_neg_cancel,
        Matrix.superopExp_zero, LinearMap.id_apply]
    have hmem_fast := B.superopExp_lEps_mem_fastSubspace hε_f
      (B.sub_obliqueSlowProj_mem_fastSubspace hε ρ) (-t)
    have hdecay := hinv ▸ B.norm_superopExp_lEps_le_of_mem_fastSubspace
      (hε.trans B.slowPropEpsThreshold_le_fast) hmem_fast ht
    have hw_norm : ‖w_t‖ ≤ (C + Cs) * Real.exp (μ' * t) := by
      rw [show w_t = Matrix.superopExp (-t) (G.lEps ε) ρ - Matrix.superopExp (-t) (G.lEps ε) ρ_s
          by dsimp [w_t, ρ_f]; rw [map_sub]]
      have h1 : ‖Matrix.superopExp (-t) (G.lEps ε) ρ‖ ≤ C * Real.exp (μ' * t) :=
        (hgrowth t ht).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)) hC.le)
      have h2 : ‖Matrix.superopExp (-t) (G.lEps ε) ρ_s‖ ≤ Cs * Real.exp (μ' * t) :=
        (hgs t ht).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)) hCs.le)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hK₀ : 0 ≤ K₀ := by
      have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; dsimp [K₀]; linarith [G.hM₀]
    calc ‖ρ_f‖ ≤ K₀ * Real.exp (-(G.γ₀ / 2) * t) * ‖w_t‖ := hdecay
      _ ≤ K₀ * Real.exp (-(G.γ₀ / 2) * t) * ((C + Cs) * Real.exp (μ' * t)) := by gcongr
      _ = K₀ * (C + Cs) * (Real.exp (-(G.γ₀ / 2) * t) * Real.exp (μ' * t)) := by ring
      _ = K₀ * (C + Cs) * Real.exp (-((G.γ₀ / 2) - μ') * t) := by
          rw [← Real.exp_add]; congr 2; ring
  have htend : Filter.Tendsto (fun t : ℝ ↦ K₀ * (C + Cs) * Real.exp (-((G.γ₀ / 2) - μ') * t))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg
        (by linarith : -((G.γ₀ / 2) - μ') < 0))).const_mul (K₀ * (C + Cs))
  have hρ_eq : ρ = ρ_s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨(0 : ℝ), fun t ht ↦ hbound t ht⟩))
    (norm_nonneg _)))
  rwa [hρ_eq]

/-- **Intrinsic Dynamical Characterization of $\mathcal{D}_\epsilon$**. -/
theorem slowSubspace_eq_backward_subexp {ε : ℝ} (hε : |ε| ≤ B.slowPropEpsThreshold)
    (ρ : Matrix G.n G.n ℂ) :
    ρ ∈ B.slowSubspace ε ↔
      ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
        ‖Matrix.superopExp (-t) (G.lEps ε) ρ‖ ≤ C * Real.exp ((G.γ₀ / 4) * t) :=
  ⟨B.slow_backward_growth hε,
    fun ⟨_, hC, hg⟩ ↦ B.mem_slowSubspace_of_backward_growth hε (by linarith [G.hγ₀]) hC hg⟩

/-- **Gauge-Independence of $\mathcal{D}_\epsilon$** across orthonormal bases of $\mathcal{D}_0$. -/
theorem slowSubspace_eq_of_basis (B' : HermitianQuasiBasis G) {ε : ℝ}
    (hε : |ε| ≤ min B.slowPropEpsThreshold B'.slowPropEpsThreshold) :
    B.slowSubspace ε = B'.slowSubspace ε := by
  ext ρ; rw [B.slowSubspace_eq_backward_subexp (hε.trans (min_le_left _ _)),
    B'.slowSubspace_eq_backward_subexp (hε.trans (min_le_right _ _))]

private lemma superopExp_mem_of_lEps_invariant {ε : ℝ} {V : Submodule ℂ (Matrix G.n G.n ℂ)}
    (hinv : ∀ v ∈ V, G.lEps ε v ∈ V) (t : ℝ) {v : Matrix G.n G.n ℂ} (hv : v ∈ V) :
    Matrix.superopExp t (G.lEps ε) v ∈ V := by
  let +nondep : CompleteSpace (Matrix G.n G.n ℂ →L[ℂ] Matrix G.n G.n ℂ) :=
    FiniteDimensional.completeSpace ℂ _
  let A := LinearMap.toContinuousLinearMap (G.lEps ε)
  have hpow (k : ℕ) : (((t : ℂ) • A) ^ k) v ∈ V := by
    induction k with
    | zero => simpa using hv
    | succ k ih => rw [pow_succ']; exact V.smul_mem (t : ℂ) (hinv _ ih)
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • ((t : ℂ) • A) ^ k) v)
      (Matrix.superopExp t (G.lEps ε) v) := by
    rw [Matrix.superopExp_def]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).map
      (ContinuousLinearMap.apply ℂ (Matrix G.n G.n ℂ) v)
      (ContinuousLinearMap.apply ℂ _ v).continuous).congr_fun fun _ ↦ rfl
  exact (V.isClosed_of_finiteDimensional).mem_of_tendsto hsum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ V.sum_mem fun k _ ↦ V.smul_mem _ (hpow k))

/-- Threshold $\epsilon_{\mathrm{geom}} > 0$ ensuring geometric uniqueness of
$\mathcal{D}_\epsilon$. -/
def slowGeomEpsThreshold : ℝ :=
  min B.slowPropEpsThreshold (G.γ₀ / (16 * (Fintype.card G.n : ℝ) * G.l1Norm + 1))
theorem slowGeomEpsThreshold_pos : 0 < B.slowGeomEpsThreshold := by
  rw [slowGeomEpsThreshold]; have := B.slowPropEpsThreshold_pos; have := G.hγ₀
  have := G.l1Norm_nonneg; have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; positivity
theorem slowGeomEpsThreshold_le_slowProp :
    B.slowGeomEpsThreshold ≤ B.slowPropEpsThreshold := min_le_left _ _

private lemma norm_lEps_le_on_close_invariant {ε : ℝ} (hε : |ε| ≤ B.slowGeomEpsThreshold)
    {V : Submodule ℂ (Matrix G.n G.n ℂ)} (hinv : ∀ v ∈ V, G.lEps ε v ∈ V)
    (hclose : ∀ v ∈ V, ‖v - G.k0Bar v‖ ≤ (1 / 2 : ℝ) * ‖v‖) {v : Matrix G.n G.n ℂ} (hv : v ∈ V) :
    ‖G.lEps ε v‖ ≤ (G.γ₀ / 4) * ‖v‖ := by
  have hw_close := hclose _ (hinv v hv)
  have hk_w : ‖G.k0Bar (G.lEps ε v)‖ ≤ 2 * (Fintype.card G.n : ℝ) * G.l1Norm * |ε| * ‖v‖ := by
    have hk : G.k0Bar (G.lEps ε v) = (ε : ℂ) • G.k0Bar (G.l1 v) := by
      rw [TwoScaleGKSL.lEps_def, LinearMap.add_apply, LinearMap.smul_apply, map_add, G.k0Bar_l0,
        zero_add, map_smul]
    rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((G.norm_k0Bar_le (G.l1 v)).trans
      (mul_le_mul_of_nonneg_left (G.norm_l1_apply_le v) (by positivity)))
      (abs_nonneg ε)).trans_eq (by ring)
  have htri : ‖G.lEps ε v‖ ≤ ‖G.lEps ε v - G.k0Bar (G.lEps ε v)‖ + ‖G.k0Bar (G.lEps ε v)‖ := by
    simpa using norm_add_le (G.lEps ε v - G.k0Bar (G.lEps ε v)) (G.k0Bar (G.lEps ε v))
  have hw_prelim : ‖G.lEps ε v‖ ≤ 4 * (Fintype.card G.n : ℝ) * G.l1Norm * |ε| * ‖v‖ := by linarith
  have hden : 0 < 16 * (Fintype.card G.n : ℝ) * G.l1Norm + 1 := by
    have := G.l1Norm_nonneg; have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; positivity
  have hcoeff : 4 * (Fintype.card G.n : ℝ) * G.l1Norm * |ε| ≤ G.γ₀ / 4 := by
    have hnonneg : 0 ≤ 4 * (Fintype.card G.n : ℝ) * G.l1Norm := by
      have := G.l1Norm_nonneg; have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; positivity
    calc 4 * (Fintype.card G.n : ℝ) * G.l1Norm * |ε|
        ≤ 4 * (Fintype.card G.n : ℝ) * G.l1Norm *
            (G.γ₀ / (16 * (Fintype.card G.n : ℝ) * G.l1Norm + 1)) :=
          mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hnonneg
      _ = (4 * (Fintype.card G.n : ℝ) * G.l1Norm /
            (16 * (Fintype.card G.n : ℝ) * G.l1Norm + 1)) * G.γ₀ := by ring
      _ ≤ (1 / 4 : ℝ) * G.γ₀ := mul_le_mul_of_nonneg_right
          ((div_le_div_iff₀ hden (by norm_num)).mpr (by linarith)) G.hγ₀.le
      _ = G.γ₀ / 4 := by ring
  exact hw_prelim.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v))

private lemma backward_growth_of_close_invariant {ε : ℝ} (hε : |ε| ≤ B.slowGeomEpsThreshold)
    {V : Submodule ℂ (Matrix G.n G.n ℂ)} (hinv : ∀ v ∈ V, G.lEps ε v ∈ V)
    (hclose : ∀ v ∈ V, ‖v - G.k0Bar v‖ ≤ (1 / 2 : ℝ) * ‖v‖) {v : Matrix G.n G.n ℂ} (hv : v ∈ V) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Matrix.superopExp (-t) (G.lEps ε) v‖ ≤ C * Real.exp ((G.γ₀ / 4) * t) := by
  let w : ℝ → Matrix G.n G.n ℂ := fun s ↦ Matrix.superopExp (-s) (G.lEps ε) v
  have hw_deriv (s : ℝ) : HasDerivAt w (-G.lEps ε (w s)) s := by
    have hd := (Matrix.hasDerivAt_superopExp (G.lEps ε) v (-s)).scomp s (hasDerivAt_neg s)
    refine hd.congr_deriv ?_
    change (-1 : ℝ) • Matrix.superopExp (-s) (G.lEps ε) (G.lEps ε v) = -G.lEps ε (w s)
    rw [neg_one_smul, superopExp_comm]
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun s ↦ (hw_deriv s).continuousAt
  have hLw_cont : Continuous (fun s : ℝ ↦ -G.lEps ε (w s)) :=
    ((LinearMap.toContinuousLinearMap (G.lEps ε)).continuous.neg).comp hw_cont
  have hnorm_ineq (r : ℝ) (hr : 0 ≤ r) :
      ‖w r‖ ≤ ‖v‖ + (G.γ₀ / 4) * ∫ s in (0 : ℝ)..r, ‖w s‖ := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s)
      (hLw_cont.intervalIntegrable 0 r)
    have hwr : w r = v + ∫ s in (0 : ℝ)..r, -G.lEps ε (w s) := by
      rw [hint, show w 0 = v by simp [w]]; abel
    have hint_le :
        ∫ s in (0 : ℝ)..r, ‖-G.lEps ε (w s)‖ ≤ (G.γ₀ / 4) * ∫ s in (0 : ℝ)..r, ‖w s‖ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr (hLw_cont.norm.intervalIntegrable 0 r)
        ((continuous_const.mul hw_cont.norm).intervalIntegrable 0 r) fun s _ ↦ by
          rw [norm_neg]; exact B.norm_lEps_le_on_close_invariant hε hinv hclose
            (superopExp_mem_of_lEps_invariant hinv (-s) hv)
    calc ‖w r‖ ≤ ‖v‖ + ‖∫ s in (0 : ℝ)..r, -G.lEps ε (w s)‖ := by rw [hwr]; exact norm_add_le _ _
      _ ≤ ‖v‖ + ∫ s in (0 : ℝ)..r, ‖-G.lEps ε (w s)‖ :=
          add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr)
      _ ≤ ‖v‖ + (G.γ₀ / 4) * ∫ s in (0 : ℝ)..r, ‖w s‖ := add_le_add le_rfl hint_le
  refine ⟨‖v‖ + 1, by positivity, fun t ht ↦ ?_⟩
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hw_cont.norm.continuousOn
    (by linarith [G.hγ₀]) (fun r hr ↦ hnorm_ineq r hr.1) t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  exact hgron.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

/-- **Dynamical and Geometric Uniqueness of $\mathcal{D}_\epsilon$**: any $\bar{d}$-dimensional
$(\mathcal{L}_0 + \epsilon\mathcal{L}_1)$-invariant subspace $V$ satisfying either backward growth
strictly slower than $\gamma_0 / 2$ or $\|v - \overline{\mathcal{K}}_0(v)\|_F \le \frac{1}{2}
\|v\|_F$ coincides with $\mathcal{D}_\epsilon$. -/
theorem slowSubspace_unique_of_invariant {ε : ℝ} {V : Submodule ℂ (Matrix G.n G.n ℂ)}
    (hinv : ∀ v ∈ V, G.lEps ε v ∈ V) (hdim : Module.finrank ℂ V = B.dBar)
    (hcond : (|ε| ≤ B.slowPropEpsThreshold ∧
        ∀ v ∈ V, ∃ μ < G.γ₀ / 2, ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
          ‖Matrix.superopExp (-t) (G.lEps ε) v‖ ≤ C * Real.exp (μ * t)) ∨
      (|ε| ≤ B.slowGeomEpsThreshold ∧ ∀ v ∈ V, ‖v - G.k0Bar v‖ ≤ (1 / 2 : ℝ) * ‖v‖)) :
    V = B.slowSubspace ε := by
  rcases hcond with ⟨hε, hbw⟩ | ⟨hε_geom, hclose⟩
  · have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_)
      (hdim.trans (B.finrank_slowSubspace hε_s).symm)
    obtain ⟨μ, hμ, C, hC, hg⟩ := hbw v hv; exact B.mem_slowSubspace_of_backward_growth hε hμ hC hg
  · have hε := hε_geom.trans B.slowGeomEpsThreshold_le_slowProp
    have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_)
      (hdim.trans (B.finrank_slowSubspace hε_s).symm)
    obtain ⟨C, hC, hg⟩ := B.backward_growth_of_close_invariant hε_geom hinv hclose hv
    exact B.mem_slowSubspace_of_backward_growth hε (by linarith [G.hγ₀]) hC hg
end DirectSumAndUniqueness

/-! ### Shadow trajectory approximation (Lemma 3, `\label{lem:Approx}`) -/
section ShadowApproximation

/-- Shadow trajectory coordinates $z_\epsilon(T) := \exp(T F(\epsilon))\, E(\epsilon)^{-1} x(0)$.
-/
def slowShadowCoord (ε T : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    EuclideanSpace ℝ (Fin B.dBar) :=
  B.slowPropagator ε T (B.overlapInitCoord ε x₀)
theorem slowShadowCoord_def (ε T : ℝ) (x₀ : EuclideanSpace ℝ (Fin B.dBar)) :
    B.slowShadowCoord ε T x₀ = B.slowPropagator ε T (B.overlapInitCoord ε x₀) := by rfl

/-- **Lemma 3 (`\label{lem:Approx}`, `main.tex` lines 420–442)**: for $|\epsilon|$ small enough,
there exist $\gamma > 0$ and $M > 0$ such that for all $T \ge 0$ and $x(0) \in
\mathbb{R}^{\bar{d}}$, setting $\rho_0 = \sum_d x_d(0) \mathbf{S}_d$,
$\sum_d \bigl|\mathrm{Tr}(\mathbf{S}_d \mathcal{K}_{\epsilon, T}(\rho_0)) - z_{\epsilon, d}(T)\bigr|
\le M \mathrm{e}^{-\gamma T} \sqrt{\mathrm{Re}\,\mathrm{Tr}(\rho_0^2)}$. -/
theorem lemma_approx :
    ∃ ε₀ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ M > (0 : ℝ),
      ∀ {ε : ℝ}, |ε| ≤ ε₀ → ∀ {T : ℝ}, 0 ≤ T → ∀ x₀ : EuclideanSpace ℝ (Fin B.dBar),
        let ρ₀ := B.slowEmbed 0 x₀
        ∑ d : Fin B.dBar,
            ‖(B.S d * G.kEpsT ε T ρ₀).trace - ((B.slowShadowCoord ε T x₀ d : ℝ) : ℂ)‖ ≤
          M * Real.exp (-γ * T) * Real.sqrt (((ρ₀ * ρ₀).trace).re) := by
  let K₀ : ℝ := G.M₀ + 2 * (Fintype.card G.n : ℝ)
  have hK₀ : 0 < K₀ := by
    have : (0 : ℝ) ≤ Fintype.card G.n := Nat.cast_nonneg _; dsimp [K₀]; linarith [G.hM₀]
  let Jsum : ℝ := ∑ d : Fin B.dBar, ‖B.J d‖
  let Sbd : ℝ := (B.dBar : ℝ) * (1 + 2 * B.slowGrowthM * B.slowGrowthK * B.slowPropEpsThreshold)
  let C_init : ℝ := 1 + 2 * Sbd
  have hSbd : 0 ≤ Sbd := by
    have := B.slowGrowthM_pos; have := B.slowGrowthK_pos; have := B.slowPropEpsThreshold_pos
    dsimp [Sbd]; positivity
  refine ⟨B.slowPropEpsThreshold, B.slowPropEpsThreshold_pos, G.γ₀ / 2, half_pos G.hγ₀,
    Jsum * K₀ * C_init + 1, by positivity, fun {ε} hε {T} hT x₀ ↦ ?_⟩
  dsimp only; have hε_s := lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_left _ _)
  let ρ₀ := B.slowEmbed 0 x₀; let z₀ := B.overlapInitCoord ε x₀; let ρ_eps0 := B.slowEmbed ε z₀
  have htr_z (d : Fin B.dBar) :
      (B.J d * Matrix.superopExp T (G.lEps ε) ρ_eps0).trace =
        ((B.slowShadowCoord ε T x₀ d : ℝ) : ℂ) := by
    rw [show Matrix.superopExp T (G.lEps ε) ρ_eps0 = B.slowEmbed ε (B.slowShadowCoord ε T x₀)
        from B.superopExp_lEps_slowEmbed hε_s T z₀, B.trace_J_mul_slowEmbed hε_s d]
  have hfast : ρ₀ - ρ_eps0 ∈ B.fastSubspace ε := by
    rw [B.mem_fastSubspace]; intro d; rw [Matrix.mul_sub, Matrix.trace_sub]
    have h1 : (B.fastOp ε d * ρ₀).trace = (x₀ d : ℂ) := by
      rw [show ρ₀ = B.slowEmbed 0 x₀ from rfl, B.slowEmbed_zero_left]
      simp [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        B.trace_fastOp_mul_S
          (lt_of_lt_of_le (B.abs_lt_min_inv_of_le_threshold hε) (min_le_right _ _))]
    have h2 : (B.fastOp ε d * ρ_eps0).trace = (x₀ d : ℂ) := by
      dsimp only [ρ_eps0]; rw [B.slowEmbed_def]
      simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
        ← B.overlapMatrix_coe, smul_eq_mul]
      have happ := congrArg (fun v : EuclideanSpace ℝ (Fin B.dBar) ↦ (v d : ℂ))
        (B.toEuclideanCLM_overlapMatrix_overlapInitCoord hε x₀)
      simpa [z₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, mul_comm] using happ
    rw [h1, h2, sub_self]
  have hdecay := B.norm_superopExp_lEps_le_of_mem_fastSubspace
    (hε.trans B.slowPropEpsThreshold_le_fast) hfast hT
  have hρ₀_norm : ‖ρ₀‖ = ‖x₀‖ := by
    rw [show ρ₀ = B.slowEmbed 0 x₀ from rfl, B.slowEmbed_zero_left, B.norm_sum_real_smul_S_eq]
  have hz₀_norm : ‖z₀‖ ≤ 2 * ‖x₀‖ := (ContinuousLinearMap.le_opNorm _ x₀).trans
    (mul_le_mul_of_nonneg_right (B.norm_toEuclideanCLM_overlapMatrix_inv_le hε) (norm_nonneg x₀))
  have hS_sum : ∑ d : Fin B.dBar, ‖B.slowBasis ε d‖ ≤ Sbd := by
    have hpt (d : Fin B.dBar) :
        ‖B.slowBasis ε d‖ ≤ 1 + 2 * B.slowGrowthM * B.slowGrowthK * B.slowPropEpsThreshold := by
      have htri : ‖B.slowBasis ε d‖ ≤ ‖B.slowBasis ε d - B.S d‖ + ‖B.S d‖ := by
        simpa using norm_add_le (B.slowBasis ε d - B.S d) (B.S d)
      have h1 := B.norm_slowBasis_sub_S_le (B.abs_le_two_slow_of_le_threshold hε) d
      have h2 : 2 * B.slowGrowthM * B.slowGrowthK * |ε| ≤
          2 * B.slowGrowthM * B.slowGrowthK * B.slowPropEpsThreshold :=
        mul_le_mul_of_nonneg_left hε
          (by have := B.slowGrowthM_pos; have := B.slowGrowthK_pos; positivity)
      linarith [B.norm_S d]
    exact (Finset.sum_le_sum fun d _ ↦ hpt d).trans_eq (by simp [Sbd, mul_add])
  have hdiff_norm : ‖ρ₀ - ρ_eps0‖ ≤ C_init * ‖ρ₀‖ := by
    have hρ_eps0 : ‖ρ_eps0‖ ≤ 2 * Sbd * ‖ρ₀‖ := (B.norm_slowEmbed_le ε z₀).trans
      ((mul_le_mul hS_sum hz₀_norm (norm_nonneg _) hSbd).trans_eq (by rw [hρ₀_norm]; ring))
    calc ‖ρ₀ - ρ_eps0‖ ≤ ‖ρ₀‖ + ‖ρ_eps0‖ := norm_sub_le _ _
      _ ≤ ‖ρ₀‖ + 2 * Sbd * ‖ρ₀‖ := add_le_add le_rfl hρ_eps0
      _ = C_init * ‖ρ₀‖ := by dsimp [C_init]; ring
  rw [(norm_eq_sqrt_re_trace_mul_self_of_isHermitian (B.isHermitian_slowEmbed 0 x₀)).symm]
  have hpt (d : Fin B.dBar) :
      ‖(B.S d * G.kEpsT ε T ρ₀).trace - ((B.slowShadowCoord ε T x₀ d : ℝ) : ℂ)‖ ≤
        ‖B.J d‖ * (K₀ * Real.exp (-(G.γ₀ / 2) * T) * (C_init * ‖ρ₀‖)) := by
    rw [B.trace_S_mul_kEpsT, ← htr_z d, ← Matrix.trace_sub, ← Matrix.mul_sub, ← map_sub]
    exact (B.norm_trace_J_mul_le d _).trans (mul_le_mul_of_nonneg_left
      (hdecay.trans (mul_le_mul_of_nonneg_left hdiff_norm (by positivity))) (norm_nonneg _))
  calc ∑ d : Fin B.dBar,
        ‖(B.S d * G.kEpsT ε T ρ₀).trace - ((B.slowShadowCoord ε T x₀ d : ℝ) : ℂ)‖
      ≤ ∑ d : Fin B.dBar, ‖B.J d‖ * (K₀ * Real.exp (-(G.γ₀ / 2) * T) * (C_init * ‖ρ₀‖)) :=
        Finset.sum_le_sum fun d _ ↦ hpt d
    _ = Jsum * K₀ * C_init * Real.exp (-(G.γ₀ / 2) * T) * ‖ρ₀‖ := by
        rw [← Finset.sum_mul]; dsimp [Jsum]; ring
    _ ≤ (Jsum * K₀ * C_init + 1) * Real.exp (-(G.γ₀ / 2) * T) * ‖ρ₀‖ := by
        have hnn : 0 ≤ Real.exp (-(G.γ₀ / 2) * T) * ‖ρ₀‖ := by positivity
        nlinarith

end ShadowApproximation
end HermitianQuasiBasis
end Papers.arxiv_2303_17308
