module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.QuasiEquilibria
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Reduced Resolvents $\overline{\mathcal{R}}_0$ and $\overline{\mathcal{R}}_0^*$

Improper-integral definition, resolvent identities, Frobenius adjoint relation, operator bounds,
Hermiticity preservation, and uniqueness characterizations of the reduced resolvent
$\overline{\mathcal{R}}_0$ and its adjoint $\overline{\mathcal{R}}_0^*$.

## Main declarations

- `Papers.«arxiv-2303.17308».TwoScaleGKSL.r0Bar`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.l0_r0Bar`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.k0Bar_r0Bar`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.r0Bar_l0`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.norm_r0Bar_le`: reduced resolvent
  $\overline{\mathcal{R}}_0$, resolvent identities, and Frobenius operator bound.
- `Papers.«arxiv-2303.17308».TwoScaleGKSL.r0BarAdj`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.r0BarAdj_eq_frobeniusAdjoint`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.l0Adj_r0BarAdj`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.norm_r0BarAdj_le`: adjoint reduced resolvent
  $\overline{\mathcal{R}}_0^*$ and its duality with $\overline{\mathcal{R}}_0$.
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.r0Bar_unique`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.r0BarAdj_unique`: uniqueness characterizations
  of $\overline{\mathcal{R}}_0$ and $\overline{\mathcal{R}}_0^*$.

## Source correspondence

Cites Sections 3 and 4 of `main.tex` (`arXiv:2303.17308v2`):
- Section 3 (`\label{sec:slowManifold}`, lines 280–289): Eq. `\eqref{eq:R}`.
- Section 4 (`\label{sec:fastMani}`, lines 369–373): Eq. `\eqref{eq:Rad}`.
See `README.md#formalization-notes` for Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

section PrivateHelpers

private lemma integral_exp_neg_mul_Ioi_zero {γ : ℝ} (hγ : 0 < γ) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-γ * s) = γ⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0]
  simp [neg_div, one_div]

private def traceConjMulLeftCLM {n : Type*} [Fintype n] (B : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (Xᴴ * B).trace
      map_add' := fun X Y ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        have hsm : (r • X)ᴴ = (r : ℂ) • Xᴴ := by ext i j; simp [Complex.real_smul]
        rw [hsm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul] }

private def traceConjMulRightCLM {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ (Aᴴ * Y).trace
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r Y ↦ by
        have hsm : r • Y = (r : ℂ) • Y := by ext i j; simp [Complex.real_smul]
        rw [hsm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply,
          Complex.real_smul] }

private def conjTransposeCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X ↦ by ext i j; simp [Complex.real_smul] }

end PrivateHelpers

/-! ### Reduced resolvents $\overline{\mathcal{R}}_0$ and $\overline{\mathcal{R}}_0^*$ -/

namespace TwoScaleGKSL

variable (G : TwoScaleGKSL)

private lemma integrableOn_superopExp_sub_k0Bar (W : Matrix G.n G.n ℂ) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ Matrix.superopExp s G.l0 (W - G.k0Bar W)) (Set.Ioi 0) := by
  have hcont : Continuous (fun s : ℝ ↦ Matrix.superopExp s G.l0 (W - G.k0Bar W)) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (Matrix.hasDerivAt_superopExp G.l0 (W - G.k0Bar W) s).continuousAt
  have hexp : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ G.M₀ * Real.exp (-G.γ₀ * s) * ‖W - G.k0Bar W‖) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr G.hγ₀) 0).const_mul G.M₀).mul_const _
  refine hexp.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
  have hk0 : G.k0Bar (W - G.k0Bar W) = 0 := by simp
  have hconv : ‖Matrix.superopExp s G.l0 (W - G.k0Bar W) - G.k0Bar (W - G.k0Bar W)‖ ≤
      G.M₀ * Real.exp (-G.γ₀ * s) * ‖W - G.k0Bar W‖ := by
    rw [l0_def]; exact G.exp_conv s (le_of_lt hs) (W - G.k0Bar W)
  simpa [hk0] using hconv

/-- The reduced resolvent superoperator (Eq. `\eqref{eq:R}`):
$\overline{\mathcal{R}}_0(\mathbf{W}) := \int_0^{+\infty} \exp(s\mathcal{L}_0)(\mathbf{W} -
\overline{\mathcal{K}}_0(\mathbf{W}))\, \mathrm{d}s$. -/
def r0Bar : Module.End ℂ (Matrix G.n G.n ℂ) where
  toFun W := ∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0 (W - G.k0Bar W)
  map_add' W₁ W₂ := by
    have heq : (fun s : ℝ ↦ Matrix.superopExp s G.l0 ((W₁ + W₂) - G.k0Bar (W₁ + W₂))) =
        fun s : ℝ ↦ Matrix.superopExp s G.l0 (W₁ - G.k0Bar W₁) +
          Matrix.superopExp s G.l0 (W₂ - G.k0Bar W₂) := by
      ext1 s; simp only [map_add, map_sub]; abel
    rw [heq, MeasureTheory.integral_add
      (G.integrableOn_superopExp_sub_k0Bar W₁) (G.integrableOn_superopExp_sub_k0Bar W₂)]
  map_smul' c W := by
    have heq : (fun s : ℝ ↦ Matrix.superopExp s G.l0 ((c • W) - G.k0Bar (c • W))) =
        fun s : ℝ ↦ c • Matrix.superopExp s G.l0 (W - G.k0Bar W) := by
      ext1 s; simp only [map_smul, map_sub, smul_sub]
    rw [heq, MeasureTheory.integral_smul, RingHom.id_apply]

theorem r0Bar_def (W : Matrix G.n G.n ℂ) :
    G.r0Bar W = ∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0 (W - G.k0Bar W) := by rfl

/-- Fundamental resolvent identity $\mathcal{L}_0(\overline{\mathcal{R}}_0(\mathbf{W})) =
\overline{\mathcal{K}}_0(\mathbf{W}) - \mathbf{W}$ (Section 3 of `arXiv:2303.17308v2`). -/
@[simp]
theorem l0_r0Bar (W : Matrix G.n G.n ℂ) : G.l0 (G.r0Bar W) = G.k0Bar W - W := by
  let u := W - G.k0Bar W
  let Lc := LinearMap.toContinuousLinearMap G.l0
  have hcomm (s : ℝ) :
      G.l0 (Matrix.superopExp s G.l0 u) = Matrix.superopExp s G.l0 (G.l0 u) := by
    change (Lc * NormedSpace.exp (s • Lc)) u = (NormedSpace.exp (s • Lc) * Lc) u
    rw [((Commute.refl Lc).smul_right s).exp_right]
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Matrix.superopExp x G.l0 u)
        (G.l0 (Matrix.superopExp s G.l0 u)) s := fun s _ ↦ by
    rw [hcomm s]; exact Matrix.hasDerivAt_superopExp G.l0 u s
  have htend : Filter.Tendsto (fun x : ℝ ↦ Matrix.superopExp x G.l0 u) Filter.atTop (nhds 0) := by
    have hk0 : G.k0Bar u = 0 := by simp [u]
    simpa [hk0] using G.tendsto_superopExp_l0 u
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((Lc.restrictScalars ℝ).integrable_comp (G.integrableOn_superopExp_sub_k0Bar W)) htend
  have hpull : G.l0 (G.r0Bar W) =
      ∫ s in Set.Ioi (0 : ℝ), G.l0 (Matrix.superopExp s G.l0 u) := by
    rw [r0Bar_def]
    exact (Lc.restrictScalars ℝ).integral_comp_comm (G.integrableOn_superopExp_sub_k0Bar W) |>.symm
  rw [hpull, hint]
  simp [u]

/-- $\overline{\mathcal{K}}_0(\overline{\mathcal{R}}_0(\mathbf{W})) = 0$. -/
@[simp]
theorem k0Bar_r0Bar (W : Matrix G.n G.n ℂ) : G.k0Bar (G.r0Bar W) = 0 := by
  let Kc := (LinearMap.toContinuousLinearMap G.k0Bar).restrictScalars ℝ
  have hpull : G.k0Bar (G.r0Bar W) =
      ∫ s in Set.Ioi (0 : ℝ), G.k0Bar (Matrix.superopExp s G.l0 (W - G.k0Bar W)) := by
    rw [r0Bar_def]
    exact (Kc.integral_comp_comm (G.integrableOn_superopExp_sub_k0Bar W)).symm
  have hzero :
      (fun s : ℝ ↦ G.k0Bar (Matrix.superopExp s G.l0 (W - G.k0Bar W))) = fun _ ↦ 0 := by
    ext1 s; simp
  rw [hpull, hzero, MeasureTheory.integral_zero]

@[simp]
theorem r0Bar_l0 (W : Matrix G.n G.n ℂ) : G.r0Bar (G.l0 W) = G.k0Bar W - W := by
  have hker : G.r0Bar (G.l0 W) - (G.k0Bar W - W) ∈ LinearMap.ker G.l0 := by
    rw [LinearMap.mem_ker, map_sub, G.l0_r0Bar, G.k0Bar_l0, zero_sub, map_sub, G.l0_k0Bar,
      zero_sub, sub_self]
  rw [← G.range_k0Bar_eq_ker_l0, G.mem_range_k0Bar_iff] at hker
  have h1 : G.k0Bar (G.r0Bar (G.l0 W) - (G.k0Bar W - W)) = 0 := by simp
  rw [h1] at hker
  exact sub_eq_zero.mp hker.symm

@[simp]
theorem r0Bar_k0Bar (W : Matrix G.n G.n ℂ) : G.r0Bar (G.k0Bar W) = 0 := by
  rw [r0Bar_def, G.k0Bar_k0Bar, sub_self]
  simp [Matrix.superopExp_def]

theorem r0Bar_conjTranspose (W : Matrix G.n G.n ℂ) : G.r0Bar (Wᴴ) = (G.r0Bar W)ᴴ := by
  have hpull : (G.r0Bar W)ᴴ =
      ∫ s in Set.Ioi (0 : ℝ), (Matrix.superopExp s G.l0 (W - G.k0Bar W))ᴴ := by
    rw [r0Bar_def]
    exact ((conjTransposeCLM G.n).integral_comp_comm (G.integrableOn_superopExp_sub_k0Bar W)).symm
  rw [hpull, r0Bar_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [map_sub, G.k0Bar_conjTranspose, (G.isQDSGenerator_l0 s (le_of_lt hs)).1.map_conjTranspose W,
    (G.isQDSGenerator_l0 s (le_of_lt hs)).1.map_conjTranspose (G.k0Bar W),
    ← Matrix.conjTranspose_sub, map_sub]

theorem isHermitian_r0Bar {W : Matrix G.n G.n ℂ} (hW : W.IsHermitian) :
    (G.r0Bar W).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.r0Bar_conjTranspose, hW.eq]

/-- Uniform operator bound $\|\overline{\mathcal{R}}_0(\mathbf{W})\|_F \le
\mathrm{r0BarBound} \cdot \|\mathbf{W}\|_F$. -/
theorem norm_r0Bar_le (W : Matrix G.n G.n ℂ) :
    ‖G.r0Bar W‖ ≤ G.r0BarBound * ‖W‖ := by
  rw [r0Bar_def]
  have hbound : ∀ s ∈ Set.Ioi (0 : ℝ),
      ‖Matrix.superopExp s G.l0 (W - G.k0Bar W)‖ ≤
        G.M₀ * ‖W - G.k0Bar W‖ * Real.exp (-G.γ₀ * s) := fun s hs ↦ by
    have hk0 : G.k0Bar (W - G.k0Bar W) = 0 := by simp
    have hconv : ‖Matrix.superopExp s G.l0 (W - G.k0Bar W) - G.k0Bar (W - G.k0Bar W)‖ ≤
        G.M₀ * Real.exp (-G.γ₀ * s) * ‖W - G.k0Bar W‖ := by
      rw [l0_def]; exact G.exp_conv s (le_of_lt hs) (W - G.k0Bar W)
    rw [hk0, sub_zero] at hconv
    linarith
  have hint_exp : MeasureTheory.IntegrableOn (fun s : ℝ ↦ Real.exp (-G.γ₀ * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr G.hγ₀) 0
  have h1 : ‖∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0 (W - G.k0Bar W)‖ ≤
      (G.M₀ * ‖W - G.k0Bar W‖) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-G.γ₀ * s) := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le
      (hint_exp.const_mul (G.M₀ * ‖W - G.k0Bar W‖))
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound))
  rw [integral_exp_neg_mul_Ioi_zero G.hγ₀] at h1
  have hW_diff : ‖W - G.k0Bar W‖ ≤ (1 + 2 * (Fintype.card G.n : ℝ)) * ‖W‖ := by
    have hsub : ‖W - G.k0Bar W‖ ≤ ‖W‖ + ‖G.k0Bar W‖ := norm_sub_le W (G.k0Bar W)
    have hk : ‖G.k0Bar W‖ ≤ 2 * (Fintype.card G.n : ℝ) * ‖W‖ := G.norm_k0Bar_le W
    linarith
  have hM0 : 0 ≤ G.M₀ := G.hM₀.le
  have hγ0 : 0 ≤ G.γ₀⁻¹ := inv_nonneg.mpr G.hγ₀.le
  calc ‖∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0 (W - G.k0Bar W)‖
      ≤ (G.M₀ * ‖W - G.k0Bar W‖) * G.γ₀⁻¹ := h1
    _ ≤ (G.M₀ * ((1 + 2 * (Fintype.card G.n : ℝ)) * ‖W‖)) * G.γ₀⁻¹ := by gcongr
    _ = G.r0BarBound * ‖W‖ := by rw [r0BarBound_def]; ring

private lemma integrableOn_superopExp_l0Adj_sub_k0BarAdj (W : Matrix G.n G.n ℂ) :
    MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ Matrix.superopExp s G.l0Adj (W - G.k0BarAdj W)) (Set.Ioi 0) := by
  have hcont : Continuous (fun s : ℝ ↦ Matrix.superopExp s G.l0Adj (W - G.k0BarAdj W)) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (Matrix.hasDerivAt_superopExp G.l0Adj (W - G.k0BarAdj W) s).continuousAt
  have hexp : MeasureTheory.IntegrableOn
      (fun s : ℝ ↦ G.M₀ * Real.exp (-G.γ₀ * s) * ‖W - G.k0BarAdj W‖) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr G.hγ₀) 0).const_mul G.M₀).mul_const _
  refine hexp.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
  have hk0 : G.k0BarAdj (W - G.k0BarAdj W) = 0 := by simp
  simpa [hk0] using G.exp_conv_adjoint s (le_of_lt hs) (W - G.k0BarAdj W)

/-- The adjoint reduced resolvent superoperator (Eq. `\eqref{eq:Rad}`):
$\overline{\mathcal{R}}_0^*(\mathbf{W}) := \int_0^{+\infty} \exp(s\mathcal{L}_0^*)(\mathbf{W} -
\overline{\mathcal{K}}_0^*(\mathbf{W}))\, \mathrm{d}s$. -/
def r0BarAdj : Module.End ℂ (Matrix G.n G.n ℂ) where
  toFun W := ∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0Adj (W - G.k0BarAdj W)
  map_add' W₁ W₂ := by
    have heq : (fun s : ℝ ↦ Matrix.superopExp s G.l0Adj ((W₁ + W₂) - G.k0BarAdj (W₁ + W₂))) =
        fun s : ℝ ↦ Matrix.superopExp s G.l0Adj (W₁ - G.k0BarAdj W₁) +
          Matrix.superopExp s G.l0Adj (W₂ - G.k0BarAdj W₂) := by
      ext1 s; simp only [map_add, map_sub]; abel
    rw [heq, MeasureTheory.integral_add
      (G.integrableOn_superopExp_l0Adj_sub_k0BarAdj W₁)
      (G.integrableOn_superopExp_l0Adj_sub_k0BarAdj W₂)]
  map_smul' c W := by
    have heq : (fun s : ℝ ↦ Matrix.superopExp s G.l0Adj ((c • W) - G.k0BarAdj (c • W))) =
        fun s : ℝ ↦ c • Matrix.superopExp s G.l0Adj (W - G.k0BarAdj W) := by
      ext1 s; simp only [map_smul, map_sub, smul_sub]
    rw [heq, MeasureTheory.integral_smul, RingHom.id_apply]

theorem r0BarAdj_def (W : Matrix G.n G.n ℂ) :
    G.r0BarAdj W = ∫ s in Set.Ioi (0 : ℝ), Matrix.superopExp s G.l0Adj (W - G.k0BarAdj W) := by
  rfl

/-- `r0BarAdj` coincides with `frobeniusAdjoint G.r0Bar`. -/
theorem r0BarAdj_eq_frobeniusAdjoint : G.r0BarAdj = frobeniusAdjoint G.r0Bar := by
  rw [eq_frobeniusAdjoint_iff]
  intro A B
  have hleft : ((G.r0BarAdj A)ᴴ * B).trace =
      ∫ s in Set.Ioi (0 : ℝ), ((Matrix.superopExp s G.l0Adj (A - G.k0BarAdj A))ᴴ * B).trace := by
    rw [r0BarAdj_def]
    exact ((traceConjMulLeftCLM B).integral_comp_comm
      (G.integrableOn_superopExp_l0Adj_sub_k0BarAdj A)).symm
  have hright : (Aᴴ * G.r0Bar B).trace =
      ∫ s in Set.Ioi (0 : ℝ), (Aᴴ * Matrix.superopExp s G.l0 (B - G.k0Bar B)).trace := by
    rw [r0Bar_def]
    exact ((traceConjMulRightCLM A).integral_comp_comm
      (G.integrableOn_superopExp_sub_k0Bar B)).symm
  rw [hleft, hright]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [l0Adj_def, superopExp_frobeniusAdjoint, trace_conjTranspose_mul_frobeniusAdjoint,
    Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, k0BarAdj_def,
    trace_conjTranspose_mul_frobeniusAdjoint, G.k0Bar_superopExp_l0, map_sub,
    G.superopExp_l0_k0Bar, Matrix.mul_sub, Matrix.trace_sub]

@[simp]
theorem l0Adj_r0BarAdj (W : Matrix G.n G.n ℂ) : G.l0Adj (G.r0BarAdj W) = G.k0BarAdj W - W := by
  rw [l0Adj_def, r0BarAdj_eq_frobeniusAdjoint, ← LinearMap.comp_apply, ← frobeniusAdjoint_comp]
  have hcomp : G.r0Bar.comp G.l0 = G.k0Bar - LinearMap.id := LinearMap.ext G.r0Bar_l0
  rw [hcomp, frobeniusAdjoint_sub, frobeniusAdjoint_id, LinearMap.sub_apply,
    LinearMap.id_apply, k0BarAdj_def]

@[simp]
theorem k0BarAdj_r0BarAdj (W : Matrix G.n G.n ℂ) : G.k0BarAdj (G.r0BarAdj W) = 0 := by
  rw [k0BarAdj_def, r0BarAdj_eq_frobeniusAdjoint, ← LinearMap.comp_apply, ← frobeniusAdjoint_comp]
  have hcomp : G.r0Bar.comp G.k0Bar = 0 := LinearMap.ext G.r0Bar_k0Bar
  rw [hcomp, frobeniusAdjoint_zero, LinearMap.zero_apply]

@[simp]
theorem r0BarAdj_k0BarAdj (W : Matrix G.n G.n ℂ) : G.r0BarAdj (G.k0BarAdj W) = 0 := by
  rw [r0BarAdj_def, G.k0BarAdj_k0BarAdj, sub_self]
  simp [Matrix.superopExp_def]

theorem r0BarAdj_conjTranspose (W : Matrix G.n G.n ℂ) :
    G.r0BarAdj (Wᴴ) = (G.r0BarAdj W)ᴴ := by
  rw [r0BarAdj_eq_frobeniusAdjoint]
  exact frobeniusAdjoint_conjTranspose G.r0Bar_conjTranspose W

theorem isHermitian_r0BarAdj {W : Matrix G.n G.n ℂ} (hW : W.IsHermitian) :
    (G.r0BarAdj W).IsHermitian := by
  rw [Matrix.IsHermitian, ← G.r0BarAdj_conjTranspose, hW.eq]

/-- Uniform operator bound $\|\overline{\mathcal{R}}_0^*(\mathbf{W})\|_F \le
\mathrm{r0BarBound} \cdot \|\mathbf{W}\|_F$. -/
theorem norm_r0BarAdj_le (W : Matrix G.n G.n ℂ) :
    ‖G.r0BarAdj W‖ ≤ G.r0BarBound * ‖W‖ := by
  rw [r0BarAdj_eq_frobeniusAdjoint]
  refine (norm_frobeniusAdjoint_apply_le G.r0Bar W).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg W)
  exact ContinuousLinearMap.opNorm_le_bound _ G.r0BarBound_pos.le G.norm_r0Bar_le

end TwoScaleGKSL

namespace HermitianQuasiBasis

variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

@[simp]
theorem r0Bar_S (d : Fin B.dBar) : G.r0Bar (B.S d) = 0 := by
  rw [← B.k0Bar_S d, G.r0Bar_k0Bar]

@[simp]
theorem r0BarAdj_J (d : Fin B.dBar) : G.r0BarAdj (B.J d) = 0 := by
  rw [← B.k0BarAdj_J d, G.r0BarAdj_k0BarAdj]

@[simp]
theorem trace_J_mul_r0Bar (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    (B.J d * G.r0Bar W).trace = 0 := by
  have hker : G.r0Bar W ∈ B.fastSubspace0 := B.fastSubspace0_eq_ker_k0Bar ▸ G.k0Bar_r0Bar W
  exact (B.mem_fastSubspace0.mp hker) d

/-- Uniqueness characterization of $\overline{\mathcal{R}}_0(\mathbf{W})$: $\mathbf{X} =
\overline{\mathcal{R}}_0(\mathbf{W})$ is the unique solution of $\mathcal{L}_0(\mathbf{X}) =
\overline{\mathcal{K}}_0(\mathbf{W}) - \mathbf{W}$ satisfying $\mathrm{Tr}(\mathbf{J}_d \mathbf{X})
= 0$ for all $d$ (Section 3 of `arXiv:2303.17308v2`). -/
theorem r0Bar_unique {W X : Matrix G.n G.n ℂ} (hl0 : G.l0 X = G.k0Bar W - W)
    (htr : ∀ d : Fin B.dBar, (B.J d * X).trace = 0) : X = G.r0Bar W := by
  have hker_l0 : X - G.r0Bar W ∈ LinearMap.ker G.l0 := by
    rw [LinearMap.mem_ker, map_sub, hl0, G.l0_r0Bar, sub_self]
  rw [← G.range_k0Bar_eq_ker_l0, G.mem_range_k0Bar_iff] at hker_l0
  have hker_k0 : X - G.r0Bar W ∈ LinearMap.ker G.k0Bar := by
    rw [← B.fastSubspace0_eq_ker_k0Bar, B.mem_fastSubspace0]
    intro d
    rw [Matrix.mul_sub, Matrix.trace_sub, htr d, B.trace_J_mul_r0Bar, sub_zero]
  rw [LinearMap.mem_ker] at hker_k0
  rw [hker_k0] at hker_l0
  exact sub_eq_zero.mp hker_l0.symm

@[simp]
theorem trace_S_mul_r0BarAdj (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    (B.S d * G.r0BarAdj W).trace = 0 := by
  have h := trace_conjTranspose_mul_frobeniusAdjoint (frobeniusAdjoint G.r0Bar) (B.S d) W
  rw [frobeniusAdjoint_frobeniusAdjoint, ← G.r0BarAdj_eq_frobeniusAdjoint, (B.isHermitian d).eq,
    B.r0Bar_S d, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero] at h
  exact h.symm

@[simp]
theorem trace_r0BarAdj_mul_S (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    (G.r0BarAdj W * B.S d).trace = 0 := by
  rw [Matrix.trace_mul_comm, B.trace_S_mul_r0BarAdj]

/-- Uniqueness characterization of $\overline{\mathcal{R}}_0^*(\mathbf{W})$: $\mathbf{X} =
\overline{\mathcal{R}}_0^*(\mathbf{W})$ is the unique solution of
$\mathcal{L}_0^*(\mathbf{X}) = \overline{\mathcal{K}}_0^*(\mathbf{W}) - \mathbf{W}$ satisfying
$\mathrm{Tr}(\mathbf{S}_d \mathbf{X}) = 0$ for all $d$ (Section 4 of `arXiv:2303.17308v2`). -/
theorem r0BarAdj_unique {W X : Matrix G.n G.n ℂ} (hl0 : G.l0Adj X = G.k0BarAdj W - W)
    (htr : ∀ d : Fin B.dBar, (B.S d * X).trace = 0) : X = G.r0BarAdj W := by
  set Y := X - G.r0BarAdj W
  have hl0Y : G.l0Adj Y = 0 := by
    rw [map_sub, hl0, G.l0Adj_r0BarAdj, sub_self]
  have hconst : ∀ t : ℝ, Matrix.superopExp t G.l0Adj Y = Y :=
    superopExp_eq_of_eq_zero hl0Y
  have ht1 : Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0Adj Y)
      Filter.atTop (nhds (G.k0BarAdj Y)) := G.tendsto_superopExp_l0Adj Y
  have ht2 : Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0Adj Y)
      Filter.atTop (nhds Y) := tendsto_const_nhds.congr fun t ↦ (hconst t).symm
  have hY_eq : Y = G.k0BarAdj Y := tendsto_nhds_unique ht2 ht1
  have htrY : ∀ d : Fin B.dBar, (B.S d * Y).trace = 0 := fun d ↦ by
    rw [Matrix.mul_sub, Matrix.trace_sub, htr d, B.trace_S_mul_r0BarAdj, sub_zero]
  have hzero : G.k0BarAdj Y = 0 := by
    rw [B.k0BarAdj_eq_sum]
    exact Finset.sum_eq_zero fun d _ ↦ by simp [htrY d]
  exact sub_eq_zero.mp (hY_eq.trans hzero)

end HermitianQuasiBasis

end Papers.arxiv_2303_17308
