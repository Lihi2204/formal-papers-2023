module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Flynn, Vassilios A. Tsachouridis,
   Andreas Amann, "Seeing double with a multifunctional reservoir computer", arXiv:2305.05799,
   https://arxiv.org/abs/2305.05799. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousFlow
public import PaperLib.Analysis.ODE.LinearGrowthFlow
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Dynamics.Flow.MinimalSet
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import PaperLib.Statistics.HighDimensional.MatrixRegression
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reservoir Computing, Spectral Radius Rescaling, Ridge Regression, and Flows

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the Lu–Hunt–Ott reservoir computer (RC) foundations used in Flynn, Tsachouridis, and Amann,
*Seeing double with a multifunctional reservoir computer* (`arXiv:2305.05799`):

1. **Spectral radius scaling and rescaling**: `realSpectralRadius_smul`,
   `rescaledReservoirMatrix`, and `realSpectralRadius_rescaledReservoirMatrix`.
2. **Quadratic feature lifting and block readout**: `sqVec`, `qFeature` (smoothness $C^\omega$),
   block projections `readoutLinear`, `readoutSquare`, `blockReadoutMatrix`, and readout map
   `psiHat` with `psiHat_eq_add`.
3. **Single- and multi-attractor ridge regression**: `sampleMatrix`, `rcRidgeObj`,
   `rcRidgeSolution`, strict positive definiteness `posDef_sampleMatrix_mul_transpose_add_smul_one`,
   uniqueness/optimality `isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution`, and extensions
   `rcRidgeObjTwo`, `isMinOn_rcRidgeObjTwo_univ_iff`, `flattenSamples`, `rcRidgeObjMulti`,
   `isMinOn_rcRidgeObjMulti_univ_iff`, and `rcReadoutMatrix`.
4. **Open-loop RC ODE**: `openLoopField`, `lipschitz_openLoopField` with constant
   $|\gamma|(1 + \|\mathbf{M}\|_{\mathrm{op},2})$, `openLoopTrajectory` via `ODE.nonautFlowGlobal`,
   `openLoopTrajectory_zero_input`, and forward $(-1, 1)^N$ invariance
   (`abs_openLoopTrajectory_lt_one`).
5. **Closed-loop RC ODE and global flow**: `unitCube`, `openUnitCube`, `openBox2`,
   `closedLoopField` ($C^\infty$ with linear growth `norm_closedLoopField_le`), compact trapping
   and `closedLoopTrajectory` via `ODE.existsUnique_globalForward_of_compactTrapping`,
   `closedLoopPrediction`, and the true un-cutoff global flow `closedLoopFlow` via
   `ODE.flowOfLinearGrowth` agreeing with `closedLoopTrajectory` on `unitCube` for $t \ge 0$ with
   exact equilibrium characterization `closedLoopField ... e = 0` everywhere on $\mathbb{R}^N$.

## Source correspondence (`MAIN_rev2_2.tex`)

* Sec. II.B, Appendix A (lines 175, 924): `realSpectralRadius_smul`,
  `rescaledReservoirMatrix`, `realSpectralRadius_rescaledReservoirMatrix`.
* Sec. II.B, Eqs. (1)–(2) (lines 170–171): `openLoopField`, `lipschitz_openLoopField`,
  `openLoopTrajectory`, `hasDerivAt_openLoopTrajectory`, `eq_openLoopTrajectory`,
  `openLoopTrajectory_zero_input`, `abs_openLoopTrajectory_lt_one`.
* Sec. II.B, Eqs. (3)–(5) (lines 181–192): `sqVec`, `qFeature`, `readoutLinear`, `readoutSquare`,
  `blockReadoutMatrix`, `psiHat`, `psiHat_eq_add`.
* Sec. II.B, Eqs. (6)–(9) (lines 198–220): `sampleMatrix`, `rcRidgeObj`, `rcRidgeSolution`,
  `rcRidgeSolution_eq_ridgeLeastSquares`, `isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution`.
* Sec. II.B, Eqs. (10)–(12) (lines 226–233): `closedLoopField`, `closedLoopTrajectory`,
  `closedLoopPrediction`, `norm_closedLoopField_le`, `closedLoopFlow`,
  `closedLoopFlow_eq_closedLoopTrajectory`, `isStationaryPt_closedLoopFlow_iff`,
  `isStationaryPt_closedLoopFlow_zero`.
* Sec. II.C, Eqs. (13)–(14) (lines 261–269) and multi-attractor extension: `rcRidgeObjTwo`,
  `isMinOn_rcRidgeObjTwo_univ_iff`, `flattenSamples`, `rcRidgeObjMulti`,
  `isMinOn_rcRidgeObjMulti_univ_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_05799

open Filter Finset Function Set Topology
open scoped ContDiff Matrix NNReal

private noncomputable def coordCLM {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-! ### 1. Spectral Radius Scaling and Reservoir Matrix Rescaling -/

section SpectralRadiusRescaling

private lemma linftyOpNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    (c • M).linftyOpNorm = |c| * M.linftyOpNorm := by
  rw [Matrix.linftyOpNorm_def, Matrix.linftyOpNorm_def]
  have hmul : ∀ i : m, (∑ j : n, ‖(c • M) i j‖₊) = ‖c‖₊ * ∑ j : n, ‖M i j‖₊ := fun i ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.smul_apply, nnNorm_mul]
  simp_rw [hmul]
  have hsup : (Finset.univ.sup fun i : m ↦ ‖c‖₊ * ∑ j : n, ‖M i j‖₊) =
      ‖c‖₊ * Finset.univ.sup (fun i : m ↦ ∑ j : n, ‖M i j‖₊) := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hcpos : 0 < ‖c‖₊ := nnNorm_pos.mpr hc
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i _ ↦ ?_
        gcongr
        exact Finset.le_sup (f := fun i : m ↦ ∑ j : n, ‖M i j‖₊) (Finset.mem_univ i)
      · rw [← le_div_iff₀' hcpos]
        refine Finset.sup_le fun i _ ↦ ?_
        rw [le_div_iff₀' hcpos]
        exact Finset.le_sup (f := fun i : m ↦ ‖c‖₊ * ∑ j : n, ‖M i j‖₊) (Finset.mem_univ i)
  rw [hsup, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]

/-- Homogeneous scaling $\mathrm{sp}(c A) = |c| \, \mathrm{sp}(A)$ of the real spectral radius
for any finite real square matrix $A$ and scalar $c \in \mathbb{R}$. -/
theorem realSpectralRadius_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).realSpectralRadius = |c| * A.realSpectralRadius := by
  classical
  have hpow := Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius (c • A)
  have hmul := (tendsto_const_nhds (x := |c|)).mul
    (Matrix.tendsto_linftyOpNorm_pow_one_div_realSpectralRadius A)
  have hev : (fun k : ℕ ↦ (((c • A) ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) =ᶠ[atTop]
      (fun k : ℕ ↦ |c| * ((A ^ k).linftyOpNorm) ^ (1 / (k : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
    rw [smul_pow, linftyOpNorm_smul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg c) k)
      (Matrix.linftyOpNorm_nonneg _), ← Real.rpow_natCast |c| k,
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hk0, Real.rpow_one]
  exact tendsto_nhds_unique (hpow.congr' hev) hmul

/-- Rescale a square reservoir matrix $M$ so that its target spectral radius is $\rho$. -/
noncomputable def rescaledReservoirMatrix {N : ℕ} (ρ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ρ • (M.realSpectralRadius⁻¹ • M)

/-- Definitional equality for `rescaledReservoirMatrix`. -/
lemma rescaledReservoirMatrix_def {N : ℕ} (ρ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    rescaledReservoirMatrix ρ M = ρ • (M.realSpectralRadius⁻¹ • M) := by rfl

/-- Entrywise evaluation of `rescaledReservoirMatrix`. -/
@[simp] lemma rescaledReservoirMatrix_apply {N : ℕ} (ρ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) : rescaledReservoirMatrix ρ M i j = ρ * (M.realSpectralRadius⁻¹ * M i j) := by
  rfl

/-- Writing `rescaledReservoirMatrix` as `(ρ / M.realSpectralRadius) • M`. -/
theorem rescaledReservoirMatrix_eq_smul {N : ℕ} (ρ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) :
    rescaledReservoirMatrix ρ M = (ρ / M.realSpectralRadius) • M := by
  rw [rescaledReservoirMatrix_def, smul_smul, div_eq_mul_inv]

/-- Rescaling $M$ with $\mathrm{sp}(M) > 0$ by $\rho \ge 0$ sets its spectral radius to $\rho$. -/
theorem realSpectralRadius_rescaledReservoirMatrix {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : 0 < M.realSpectralRadius) :
    (rescaledReservoirMatrix ρ M).realSpectralRadius = ρ := by
  rw [rescaledReservoirMatrix_eq_smul, realSpectralRadius_smul,
    abs_of_nonneg (div_nonneg hρ hM.le), div_mul_cancel₀ _ hM.ne']

end SpectralRadiusRescaling

/-! ### 2. Quadratic Feature Lifting and Block Readout -/

section FeaturesAndReadout

/-- Componentwise square $\boldsymbol{r}^2 = (r_1^2, \dots, r_N^2)$. -/
noncomputable def sqVec {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦ r i ^ 2

/-- Definitional equality for `sqVec`. -/
lemma sqVec_def {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    sqVec r = (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦ r i ^ 2 := by rfl

/-- Coordinate evaluation of `sqVec`. -/
@[simp] lemma sqVec_apply {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    sqVec r i = r i ^ 2 := by rfl

/-- Negating the state leaves `sqVec` unchanged. -/
@[simp] lemma sqVec_neg {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) : sqVec (-r) = sqVec r := by
  ext i; simp

/-- `sqVec` vanishes at the origin. -/
@[simp] lemma sqVec_zero {N : ℕ} : sqVec (0 : EuclideanSpace ℝ (Fin N)) = 0 := by ext i; simp

/-- `sqVec` is real-analytic ($C^\omega$) on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_sqVec {N : ℕ} : ContDiff ℝ ⊤ (sqVec (N := N)) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp <|
    contDiff_pi' fun i ↦ (coordCLM i).contDiff.pow 2

/-- Quadratic reservoir feature lifting $\boldsymbol{q}(\boldsymbol{r}) = (\boldsymbol{r},
\boldsymbol{r}^2)$ into `EuclideanSpace ℝ (Fin N ⊕ Fin N)`. -/
noncomputable def qFeature {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N ⊕ Fin N) :=
  (EuclideanSpace.equiv (Fin N ⊕ Fin N) ℝ).symm (Sum.elim (fun i ↦ r i) (fun i ↦ r i ^ 2))

/-- Definitional equality for `qFeature`. -/
lemma qFeature_def {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    qFeature r = (EuclideanSpace.equiv (Fin N ⊕ Fin N) ℝ).symm
      (Sum.elim (fun i ↦ r i) (fun i ↦ r i ^ 2)) := by rfl

/-- Evaluation of `qFeature` on `Sum.inl i`. -/
@[simp] lemma qFeature_apply_inl {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    qFeature r (Sum.inl i) = r i := by rfl

/-- Evaluation of `qFeature` on `Sum.inr i`. -/
@[simp] lemma qFeature_apply_inr {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    qFeature r (Sum.inr i) = r i ^ 2 := by rfl

/-- `qFeature` vanishes at the origin. -/
@[simp] lemma qFeature_zero {N : ℕ} : qFeature (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext s; rcases s with i | i <;> simp

/-- Action of `qFeature` under sign reversal `-r`. -/
theorem qFeature_neg {N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    qFeature (-r) = (EuclideanSpace.equiv (Fin N ⊕ Fin N) ℝ).symm
      (Sum.elim (fun i ↦ -r i) (fun i ↦ r i ^ 2)) := by
  ext s; rcases s with i | i <;> simp

/-- The quadratic feature map `qFeature` is real-analytic ($C^\omega$). -/
theorem contDiff_qFeature {N : ℕ} : ContDiff ℝ ⊤ (qFeature (N := N)) := by
  refine (EuclideanSpace.equiv (Fin N ⊕ Fin N) ℝ).symm.contDiff.comp (contDiff_pi' fun s ↦ ?_)
  rcases s with i | i
  · exact (coordCLM i).contDiff
  · exact (coordCLM i).contDiff.pow 2

/-- Linear readout block $\mathbf{W}_{\mathrm{out}}^{(1)}$ from the left `Fin N` columns. -/
def readoutLinear {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin D) (Fin N) ℝ := Matrix.of fun i j ↦ Wout i (Sum.inl j)

/-- Definitional equality for `readoutLinear`. -/
lemma readoutLinear_def {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutLinear Wout = Matrix.of fun i j ↦ Wout i (Sum.inl j) := by rfl

/-- Entrywise evaluation of `readoutLinear`. -/
@[simp] lemma readoutLinear_apply {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (i : Fin D) (j : Fin N) : readoutLinear Wout i j = Wout i (Sum.inl j) := by rfl

/-- Quadratic readout block $\mathbf{W}_{\mathrm{out}}^{(2)}$ from the right `Fin N` columns. -/
def readoutSquare {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    Matrix (Fin D) (Fin N) ℝ := Matrix.of fun i j ↦ Wout i (Sum.inr j)

/-- Definitional equality for `readoutSquare`. -/
lemma readoutSquare_def {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutSquare Wout = Matrix.of fun i j ↦ Wout i (Sum.inr j) := by rfl

/-- Entrywise evaluation of `readoutSquare`. -/
@[simp] lemma readoutSquare_apply {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (i : Fin D) (j : Fin N) : readoutSquare Wout i j = Wout i (Sum.inr j) := by rfl

/-- Horizontal block concatenation $[W_1 \mid W_2]$ forming a readout matrix. -/
def blockReadoutMatrix {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ) :
    Matrix (Fin D) (Fin N ⊕ Fin N) ℝ := Matrix.of fun i ↦ Sum.elim (W1 i) (W2 i)

/-- Definitional equality for `blockReadoutMatrix`. -/
lemma blockReadoutMatrix_def {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ) :
    blockReadoutMatrix W1 W2 = Matrix.of fun i ↦ Sum.elim (W1 i) (W2 i) := by rfl

/-- Entrywise evaluation of `blockReadoutMatrix` on left-block columns. -/
@[simp] lemma blockReadoutMatrix_apply_inl {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ)
    (i : Fin D) (j : Fin N) : blockReadoutMatrix W1 W2 i (Sum.inl j) = W1 i j := by rfl

/-- Entrywise evaluation of `blockReadoutMatrix` on right-block columns. -/
@[simp] lemma blockReadoutMatrix_apply_inr {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ)
    (i : Fin D) (j : Fin N) : blockReadoutMatrix W1 W2 i (Sum.inr j) = W2 i j := by rfl

/-- Extracting the linear block of `blockReadoutMatrix W1 W2` recovers `W1`. -/
@[simp] lemma readoutLinear_blockReadoutMatrix {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ) :
    readoutLinear (blockReadoutMatrix W1 W2) = W1 := by ext i j; simp

/-- Extracting the quadratic block of `blockReadoutMatrix W1 W2` recovers `W2`. -/
@[simp] lemma readoutSquare_blockReadoutMatrix {D N : ℕ} (W1 W2 : Matrix (Fin D) (Fin N) ℝ) :
    readoutSquare (blockReadoutMatrix W1 W2) = W2 := by ext i j; simp

/-- Any readout matrix equals the block concatenation of its linear and quadratic blocks. -/
@[simp] lemma blockReadoutMatrix_readoutLinear_readoutSquare {D N : ℕ}
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    blockReadoutMatrix (readoutLinear Wout) (readoutSquare Wout) = Wout := by
  ext i s; rcases s with j | j <;> simp

/-- `readoutLinear` preserves matrix addition. -/
@[simp] lemma readoutLinear_add {D N : ℕ} (A B : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutLinear (A + B) = readoutLinear A + readoutLinear B := by ext i j; simp

/-- `readoutSquare` preserves matrix addition. -/
@[simp] lemma readoutSquare_add {D N : ℕ} (A B : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutSquare (A + B) = readoutSquare A + readoutSquare B := by ext i j; simp

/-- `readoutLinear` preserves negation. -/
@[simp] lemma readoutLinear_neg {D N : ℕ} (A : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutLinear (-A) = -readoutLinear A := by ext i j; simp

/-- `readoutSquare` preserves negation. -/
@[simp] lemma readoutSquare_neg {D N : ℕ} (A : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    readoutSquare (-A) = -readoutSquare A := by ext i j; simp

/-- `readoutLinear` sends `0` to `0`. -/
@[simp] lemma readoutLinear_zero {D N : ℕ} :
    readoutLinear (0 : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) = 0 := by ext i j; simp

/-- `readoutSquare` sends `0` to `0`. -/
@[simp] lemma readoutSquare_zero {D N : ℕ} :
    readoutSquare (0 : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) = 0 := by ext i j; simp

/-- Reservoir readout $\hat{\boldsymbol{\psi}}(\boldsymbol{r}) = \mathbf{W}_{\mathrm{out}}
\boldsymbol{q}(\boldsymbol{r})$ mapping reservoir states to $\mathbb{R}^D$. -/
noncomputable def psiHat {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin D) :=
  Wout.toEuclideanLin (qFeature r)

/-- Definitional equality for `psiHat`. -/
lemma psiHat_def {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) : psiHat Wout r = Wout.toEuclideanLin (qFeature r) := by rfl

/-- Coordinate evaluation of `psiHat`. -/
@[simp] lemma psiHat_apply {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) (i : Fin D) :
    psiHat Wout r i = ∑ j : Fin N ⊕ Fin N, Wout i j * qFeature r j := by
  simp [psiHat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- `psiHat` vanishes at `r = 0`. -/
@[simp] lemma psiHat_zero {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    psiHat Wout 0 = 0 := by simp [psiHat]

/-- `psiHat` vanishes for the zero readout matrix. -/
@[simp] lemma psiHat_zero_matrix {D N : ℕ} (r : EuclideanSpace ℝ (Fin N)) :
    psiHat (0 : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) r = 0 := by simp [psiHat]

/-- Block decomposition $\hat{\boldsymbol{\psi}}(\boldsymbol{r}) =
\mathbf{W}_{\mathrm{out}}^{(1)}\boldsymbol{r} + \mathbf{W}_{\mathrm{out}}^{(2)}\boldsymbol{r}^2$.
-/
theorem psiHat_eq_add {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    psiHat Wout r =
      (readoutLinear Wout).toEuclideanLin r + (readoutSquare Wout).toEuclideanLin (sqVec r) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Readout evaluation at `-r`: linear block negates while square block stays unchanged. -/
theorem psiHat_neg {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    psiHat Wout (-r) =
      -((readoutLinear Wout).toEuclideanLin r) + (readoutSquare Wout).toEuclideanLin (sqVec r) := by
  rw [psiHat_eq_add, map_neg, sqVec_neg]

/-- When the square readout block vanishes, `psiHat` reduces to an odd linear map. -/
theorem psiHat_neg_of_readoutSquare_eq_zero {D N : ℕ}
    {Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ} (h2 : readoutSquare Wout = 0)
    (r : EuclideanSpace ℝ (Fin N)) : psiHat Wout (-r) = -psiHat Wout r := by
  rw [psiHat_neg, psiHat_eq_add, h2, map_zero]; simp

/-- Smoothness ($C^\omega$) of the readout map `psiHat Wout`. -/
theorem contDiff_psiHat {D N : ℕ} (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    ContDiff ℝ ⊤ (psiHat Wout) :=
  Wout.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_qFeature

end FeaturesAndReadout

/-! ### 3. Single-Attractor and Multi-Attractor Ridge Regression -/

section RidgeRegression

open scoped Matrix.Norms.Frobenius

/-- Sample matrix stacking column vectors $X_0, \dots, X_{M-1} \in \mathbb{R}^p$. -/
def sampleMatrix {p : Type*} {M : ℕ} (X : Fin M → EuclideanSpace ℝ p) :
    Matrix p (Fin M) ℝ := Matrix.of fun i k ↦ X k i

/-- Definitional equality for `sampleMatrix`. -/
lemma sampleMatrix_def {p : Type*} {M : ℕ} (X : Fin M → EuclideanSpace ℝ p) :
    sampleMatrix X = Matrix.of fun i k ↦ X k i := by rfl

/-- Entrywise evaluation of `sampleMatrix`. -/
@[simp] lemma sampleMatrix_apply {p : Type*} {M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (i : p) (k : Fin M) : sampleMatrix X i k = X k i := by rfl

/-- `sampleMatrix` vanishes when the sample family is zero. -/
@[simp] lemma sampleMatrix_zero {p : Type*} {M : ℕ} :
    sampleMatrix (fun _ : Fin M ↦ (0 : EuclideanSpace ℝ p)) = 0 := by ext i k; simp

/-- Normalized outer-product Gramian $M^{-1} X X^\top$ coincides with `Matrix.empGram X`. -/
theorem inv_smul_sampleMatrix_mul_transpose_eq_empGram {p : Type*} {M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) :
    (M : ℝ)⁻¹ • (sampleMatrix X * (sampleMatrix X)ᵀ) = Matrix.empGram X := by
  ext i j; simp [Matrix.mul_apply, Matrix.empGram_apply]

/-- Normalized cross-covariance $M^{-1} Y X^\top$ coincides with `Matrix.empCross X Y`. -/
theorem inv_smul_sampleMatrix_mul_transpose_eq_empCross {p q : Type*}
    {M : ℕ} (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ q) :
    (M : ℝ)⁻¹ • (sampleMatrix Y * (sampleMatrix X)ᵀ) = Matrix.empCross X Y := by
  ext i j; simp [Matrix.mul_apply, Matrix.empCross_apply]

/-- For $M > 0$, $X X^\top = M \cdot \mathrm{empGram}(X)$. -/
theorem sampleMatrix_mul_transpose_eq_smul_empGram {p : Type*} {M : ℕ} (hM : 0 < M)
    (X : Fin M → EuclideanSpace ℝ p) :
    sampleMatrix X * (sampleMatrix X)ᵀ = (M : ℝ) • Matrix.empGram X := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← inv_smul_sampleMatrix_mul_transpose_eq_empGram X, smul_smul, mul_inv_cancel₀ hMne, one_smul]

/-- For $M > 0$, $Y X^\top = M \cdot \mathrm{empCross}(X, Y)$. -/
theorem sampleMatrix_mul_transpose_eq_smul_empCross {p q : Type*}
    {M : ℕ} (hM : 0 < M) (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ q) :
    sampleMatrix Y * (sampleMatrix X)ᵀ = (M : ℝ) • Matrix.empCross X Y := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← inv_smul_sampleMatrix_mul_transpose_eq_empCross X Y, smul_smul,
    mul_inv_cancel₀ hMne, one_smul]

/-- Positive semidefiniteness of the unnormalized Gramian $X X^\top$. -/
theorem posSemidef_sampleMatrix_mul_transpose {p : Type*} [Finite p] {M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) : (sampleMatrix X * (sampleMatrix X)ᵀ).PosSemidef := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hz : sampleMatrix X * (sampleMatrix X)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [hz]; exact Matrix.PosSemidef.zero
  · rw [sampleMatrix_mul_transpose_eq_smul_empGram hM X]
    exact (Matrix.posSemidef_empGram X).smul (Nat.cast_nonneg M)

/-- Regularized Gramian $X X^\top + \beta I$ is symmetric positive definite for $\beta > 0$. -/
theorem posDef_sampleMatrix_mul_transpose_add_smul_one {p : Type*} [Finite p] [DecidableEq p]
    {M : ℕ} (X : Fin M → EuclideanSpace ℝ p) {β : ℝ} (hβ : 0 < β) :
    (sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ)).PosDef := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hz : sampleMatrix X * (sampleMatrix X)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
    rw [hz, zero_add]; exact Matrix.PosDef.one.smul hβ
  · have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have heq : sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ) =
        (M : ℝ) • (Matrix.empGram X + (β / M) • (1 : Matrix p p ℝ)) := by
      rw [smul_add, sampleMatrix_mul_transpose_eq_smul_empGram hM X, smul_smul,
        mul_div_cancel₀ _ hMpos.ne']
    rw [heq]; exact (Matrix.posDef_empGram_add_smul_one X (div_pos hβ hMpos)).smul hMpos

/-- Unnormalized ridge objective
$c \left(\sum_{k=0}^{M-1} \| W X_k - Y_k \|_2^2 + \beta \|W\|_F^2\right)$. -/
noncomputable def rcRidgeObj {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ} (c : ℝ)
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ)
    (W : Matrix (Fin D) p ℝ) : ℝ :=
  c * (∑ k : Fin M, ‖W.toEuclideanLin (X k) - Y k‖ ^ 2 + β * ‖W‖ ^ 2)

/-- Definitional equality for `rcRidgeObj`. -/
lemma rcRidgeObj_def {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ} (c : ℝ)
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ)
    (W : Matrix (Fin D) p ℝ) :
    rcRidgeObj c X Y β W =
      c * (∑ k : Fin M, ‖W.toEuclideanLin (X k) - Y k‖ ^ 2 + β * ‖W‖ ^ 2) := by rfl

/-- With zero samples, `rcRidgeObj` reduces to the scaled regularization penalty. -/
@[simp] lemma rcRidgeObj_zero_samples {p : Type*} [Fintype p] [DecidableEq p] {D : ℕ} (c : ℝ)
    (X : Fin 0 → EuclideanSpace ℝ p) (Y : Fin 0 → EuclideanSpace ℝ (Fin D)) (β : ℝ)
    (W : Matrix (Fin D) p ℝ) : rcRidgeObj c X Y β W = c * (β * ‖W‖ ^ 2) := by
  simp [rcRidgeObj]

/-- With scale `c = 0`, `rcRidgeObj` vanishes identically. -/
@[simp] lemma rcRidgeObj_zero_scale {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ)
    (W : Matrix (Fin D) p ℝ) : rcRidgeObj 0 X Y β W = 0 := by simp [rcRidgeObj]

/-- Exact proportionality between `rcRidgeObj` and `Matrix.empiricalMatrixRidgeObj`. -/
theorem rcRidgeObj_eq_mul_empiricalMatrixRidgeObj {p : Type*} [Fintype p] [DecidableEq p]
    {D M : ℕ} (hM : 0 < M) (c : ℝ) (X : Fin M → EuclideanSpace ℝ p)
    (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObj c X Y β W = (c * M) * Matrix.empiricalMatrixRidgeObj X Y (β / M) W := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [rcRidgeObj_def, Matrix.empiricalMatrixRidgeObj_def, Matrix.empiricalMatrixRisk_def]
  have hnorm : ∑ k : Fin M, ‖W.toEuclideanLin (X k) - Y k‖ ^ 2 =
      ∑ k : Fin M, ‖Y k - W.toEuclideanLin (X k)‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [norm_sub_rev]
  rw [hnorm]; field_simp

/-- With $c = M^{-1}$, `rcRidgeObj` equals `Matrix.empiricalMatrixRidgeObj X Y (β / M)`. -/
theorem rcRidgeObj_inv_card_eq {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (hM : 0 < M) (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObj (M : ℝ)⁻¹ X Y β W = Matrix.empiricalMatrixRidgeObj X Y (β / M) W := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [rcRidgeObj_eq_mul_empiricalMatrixRidgeObj hM, inv_mul_cancel₀ hMne, one_mul]

/-- Closed-form ridge regression readout estimator
$\mathbf{Y}\mathbf{X}^\top (\mathbf{X}\mathbf{X}^\top + \beta \mathbf{I})^{-1}$. -/
noncomputable def rcRidgeSolution {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    Matrix (Fin D) p ℝ :=
  sampleMatrix Y * (sampleMatrix X)ᵀ *
    (sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ))⁻¹

/-- Definitional equality for `rcRidgeSolution`. -/
lemma rcRidgeSolution_def {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    rcRidgeSolution X Y β = sampleMatrix Y * (sampleMatrix X)ᵀ *
      (sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ))⁻¹ := by rfl

/-- With zero samples, `rcRidgeSolution` is the zero matrix. -/
@[simp] lemma rcRidgeSolution_zero_samples {p : Type*} [Fintype p] [DecidableEq p] {D : ℕ}
    (X : Fin 0 → EuclideanSpace ℝ p) (Y : Fin 0 → EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    rcRidgeSolution X Y β = 0 := by
  have h0 : sampleMatrix Y * (sampleMatrix X)ᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  rw [rcRidgeSolution_def, h0, Matrix.zero_mul]

/-- With zero targets, `rcRidgeSolution` is the zero matrix. -/
@[simp] lemma rcRidgeSolution_zero_targets {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (β : ℝ) :
    rcRidgeSolution X (fun _ : Fin M ↦ (0 : EuclideanSpace ℝ (Fin D))) β = 0 := by
  rw [rcRidgeSolution_def, sampleMatrix_zero, Matrix.zero_mul, Matrix.zero_mul]

/-- Identification of `rcRidgeSolution` with `Matrix.ridgeLeastSquares X Y (β / M)`. -/
theorem rcRidgeSolution_eq_ridgeLeastSquares {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (hM : 0 < M) (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D))
    {β : ℝ} (hβ : 0 < β) :
    rcRidgeSolution X Y β = Matrix.ridgeLeastSquares X Y (β / M) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set A : Matrix p p ℝ := Matrix.empGram X + (β / M) • (1 : Matrix p p ℝ)
  have hu : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.posDef_empGram_add_smul_one X (div_pos hβ hMpos)).isUnit
  have hGram : sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ) = (M : ℝ) • A := by
    simp only [A, smul_add, sampleMatrix_mul_transpose_eq_smul_empGram hM X, smul_smul,
      mul_div_cancel₀ _ hMne]
  have hInv : ((M : ℝ) • A)⁻¹ = (M : ℝ)⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hMne, one_smul,
      Matrix.mul_nonsing_inv A hu]
  rw [rcRidgeSolution_def, Matrix.ridgeLeastSquares_def,
    sampleMatrix_mul_transpose_eq_smul_empCross hM X Y, hGram, hInv, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hMne, one_smul]

/-- Normal-equation identity $W (X X^\top + \beta I) = Y X^\top$ for $\beta > 0$. -/
theorem rcRidgeSolution_mul_gram_add_smul_one {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    (X : Fin M → EuclideanSpace ℝ p) (Y : Fin M → EuclideanSpace ℝ (Fin D))
    {β : ℝ} (hβ : 0 < β) :
    rcRidgeSolution X Y β * (sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ)) =
      sampleMatrix Y * (sampleMatrix X)ᵀ := by
  have hu : IsUnit (sampleMatrix X * (sampleMatrix X)ᵀ + β • (1 : Matrix p p ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_sampleMatrix_mul_transpose_add_smul_one X hβ).isUnit
  rw [rcRidgeSolution_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

/-- Unconstrained global optimality for single-attractor ridge regression ($c, M, \beta > 0$). -/
theorem isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution {p : Type*} [Fintype p] [DecidableEq p]
    {D M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (X : Fin M → EuclideanSpace ℝ p)
    (Y : Fin M → EuclideanSpace ℝ (Fin D)) {β : ℝ} (hβ : 0 < β) (W : Matrix (Fin D) p ℝ) :
    IsMinOn (rcRidgeObj c X Y β) Set.univ W ↔ W = rcRidgeSolution X Y β := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcM : 0 < c * M := mul_pos hc hMpos
  have hMinIff : IsMinOn (rcRidgeObj c X Y β) Set.univ W ↔
      IsMinOn (Matrix.empiricalMatrixRidgeObj X Y (β / M)) Set.univ W := by
    refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
    · have hle := h hK
      change rcRidgeObj c X Y β W ≤ rcRidgeObj c X Y β K at hle
      rw [rcRidgeObj_eq_mul_empiricalMatrixRidgeObj hM,
        rcRidgeObj_eq_mul_empiricalMatrixRidgeObj hM] at hle
      exact (mul_le_mul_iff_right₀ hcM).mp hle
    · change rcRidgeObj c X Y β W ≤ rcRidgeObj c X Y β K
      rw [rcRidgeObj_eq_mul_empiricalMatrixRidgeObj hM,
        rcRidgeObj_eq_mul_empiricalMatrixRidgeObj hM]
      exact mul_le_mul_of_nonneg_left (h hK) hcM.le
  rw [hMinIff,
    Matrix.isMinOn_empiricalMatrixRidgeObj_univ_iff_eq_ridgeLeastSquares X Y (div_pos hβ hMpos),
    rcRidgeSolution_eq_ridgeLeastSquares hM X Y hβ]

/-- Existence and uniqueness of the global minimizer of `rcRidgeObj c X Y β`. -/
theorem existsUnique_isMinOn_rcRidgeObj {p : Type*} [Fintype p] [DecidableEq p] {D M : ℕ}
    {c : ℝ} (hc : 0 < c) (hM : 0 < M) (X : Fin M → EuclideanSpace ℝ p)
    (Y : Fin M → EuclideanSpace ℝ (Fin D)) {β : ℝ} (hβ : 0 < β) :
    ∃! W : Matrix (Fin D) p ℝ, IsMinOn (rcRidgeObj c X Y β) Set.univ W :=
  ⟨rcRidgeSolution X Y β,
    (isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution hc hM X Y hβ _).mpr rfl,
    fun W hW ↦ (isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution hc hM X Y hβ W).mp hW⟩

/-- Two-attractor ridge regression objective combining squared residuals from two driving
trajectories with a single regularization penalty $\beta \|W\|_F^2$. -/
noncomputable def rcRidgeObjTwo {p : Type*} [Fintype p] [DecidableEq p] {D K1 K2 : ℕ} (c : ℝ)
    (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ (Fin D))
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) : ℝ :=
  c * (∑ k : Fin K1, ‖W.toEuclideanLin (XA k) - YA k‖ ^ 2 +
    ∑ k : Fin K2, ‖W.toEuclideanLin (XB k) - YB k‖ ^ 2 + β * ‖W‖ ^ 2)

/-- Definitional equality for `rcRidgeObjTwo`. -/
lemma rcRidgeObjTwo_def {p : Type*} [Fintype p] [DecidableEq p] {D K1 K2 : ℕ} (c : ℝ)
    (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ (Fin D))
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObjTwo c XA YA XB YB β W =
      c * (∑ k : Fin K1, ‖W.toEuclideanLin (XA k) - YA k‖ ^ 2 +
        ∑ k : Fin K2, ‖W.toEuclideanLin (XB k) - YB k‖ ^ 2 + β * ‖W‖ ^ 2) := by rfl

/-- The two-attractor ridge objective equals the single-attractor objective on `Fin.append`. -/
@[simp] theorem rcRidgeObjTwo_eq_append {p : Type*} [Fintype p] [DecidableEq p] {D K1 K2 : ℕ}
    (c : ℝ) (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ (Fin D))
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObjTwo c XA YA XB YB β W =
      rcRidgeObj c (Fin.append XA XB) (Fin.append YA YB) β W := by
  rw [rcRidgeObjTwo_def, rcRidgeObj_def, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Concatenated Gramian decomposition $X_C X_C^\top = X_A X_A^\top + X_B X_B^\top$. -/
theorem sampleMatrix_append_mul_transpose {p : Type*} {K1 K2 : ℕ}
    (XA : Fin K1 → EuclideanSpace ℝ p) (XB : Fin K2 → EuclideanSpace ℝ p) :
    sampleMatrix (Fin.append XA XB) * (sampleMatrix (Fin.append XA XB))ᵀ =
      sampleMatrix XA * (sampleMatrix XA)ᵀ + sampleMatrix XB * (sampleMatrix XB)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

/-- Concatenated cross-product decomposition $Y_C X_C^\top = Y_A X_A^\top + Y_B X_B^\top$. -/
theorem sampleMatrix_append_cross_mul_transpose {p q : Type*}
    {K1 K2 : ℕ} (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ q)
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ q) :
    sampleMatrix (Fin.append YA YB) * (sampleMatrix (Fin.append XA XB))ᵀ =
      sampleMatrix YA * (sampleMatrix XA)ᵀ + sampleMatrix YB * (sampleMatrix XB)ᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply, Matrix.add_apply]
  rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

/-- Unconstrained global optimality for two-attractor ridge regression ($c, K_1 + K_2, \beta > 0$).
-/
theorem isMinOn_rcRidgeObjTwo_univ_iff {p : Type*} [Fintype p] [DecidableEq p] {D K1 K2 : ℕ}
    {c : ℝ} (hc : 0 < c) (hK : 0 < K1 + K2)
    (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ (Fin D))
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ (Fin D))
    {β : ℝ} (hβ : 0 < β) (W : Matrix (Fin D) p ℝ) :
    IsMinOn (rcRidgeObjTwo c XA YA XB YB β) Set.univ W ↔
      W = rcRidgeSolution (Fin.append XA XB) (Fin.append YA YB) β := by
  have hfun : rcRidgeObjTwo c XA YA XB YB β =
      rcRidgeObj c (Fin.append XA XB) (Fin.append YA YB) β := funext fun K ↦
    rcRidgeObjTwo_eq_append c XA YA XB YB β K
  rw [hfun]; exact isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution hc hK _ _ hβ W

/-- Explicit additive block expansion of the two-attractor ridge estimator. -/
theorem rcRidgeSolution_append_eq {p : Type*} [Fintype p] [DecidableEq p] {D K1 K2 : ℕ}
    (XA : Fin K1 → EuclideanSpace ℝ p) (YA : Fin K1 → EuclideanSpace ℝ (Fin D))
    (XB : Fin K2 → EuclideanSpace ℝ p) (YB : Fin K2 → EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    rcRidgeSolution (Fin.append XA XB) (Fin.append YA YB) β =
      (sampleMatrix YA * (sampleMatrix XA)ᵀ + sampleMatrix YB * (sampleMatrix XB)ᵀ) *
        (sampleMatrix XA * (sampleMatrix XA)ᵀ + sampleMatrix XB * (sampleMatrix XB)ᵀ +
          β • (1 : Matrix p p ℝ))⁻¹ := by
  rw [rcRidgeSolution_def, sampleMatrix_append_cross_mul_transpose,
    sampleMatrix_append_mul_transpose]

/-- Flatten an $n$-attractor family of $M$-sample trajectories via `finProdFinEquiv`. -/
def flattenSamples {α : Type*} {n M : ℕ} (X : Fin n → Fin M → α) : Fin (n * M) → α :=
  fun idx ↦ X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional equality for `flattenSamples`. -/
lemma flattenSamples_def {α : Type*} {n M : ℕ} (X : Fin n → Fin M → α) :
    flattenSamples X = fun idx ↦ X (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Evaluation of `flattenSamples` on `finProdFinEquiv (j, k)`. -/
@[simp] lemma flattenSamples_apply {α : Type*} {n M : ℕ} (X : Fin n → Fin M → α)
    (j : Fin n) (k : Fin M) : flattenSamples X (finProdFinEquiv (j, k)) = X j k := by
  simp [flattenSamples]

/-- Multi-attractor ridge regression objective over $n$ attractors each sampled $M$ times. -/
noncomputable def rcRidgeObjMulti {p : Type*} [Fintype p] [DecidableEq p] {D n M : ℕ} (c : ℝ)
    (X : Fin n → Fin M → EuclideanSpace ℝ p) (Y : Fin n → Fin M → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) : ℝ :=
  c * (∑ j : Fin n, ∑ k : Fin M, ‖W.toEuclideanLin (X j k) - Y j k‖ ^ 2 + β * ‖W‖ ^ 2)

/-- Definitional equality for `rcRidgeObjMulti`. -/
lemma rcRidgeObjMulti_def {p : Type*} [Fintype p] [DecidableEq p] {D n M : ℕ} (c : ℝ)
    (X : Fin n → Fin M → EuclideanSpace ℝ p) (Y : Fin n → Fin M → EuclideanSpace ℝ (Fin D))
    (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObjMulti c X Y β W =
      c * (∑ j : Fin n, ∑ k : Fin M, ‖W.toEuclideanLin (X j k) - Y j k‖ ^ 2 + β * ‖W‖ ^ 2) := by
  rfl

/-- Reindexing equates `rcRidgeObjMulti` with `rcRidgeObj` on `flattenSamples`. -/
@[simp] theorem rcRidgeObjMulti_eq_flatten {p : Type*} [Fintype p] [DecidableEq p] {D n M : ℕ}
    (c : ℝ) (X : Fin n → Fin M → EuclideanSpace ℝ p)
    (Y : Fin n → Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ) (W : Matrix (Fin D) p ℝ) :
    rcRidgeObjMulti c X Y β W = rcRidgeObj c (flattenSamples X) (flattenSamples Y) β W := by
  rw [rcRidgeObjMulti_def, rcRidgeObj_def]
  congr 1; congr 1
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
  exact Finset.sum_congr rfl fun jk _ ↦ by rcases jk with ⟨j, k⟩; simp

/-- Unnormalized Gramian of flattened multi-attractor samples equals the sum of Gramians. -/
theorem sampleMatrix_flatten_mul_transpose {p : Type*} {n M : ℕ}
    (X : Fin n → Fin M → EuclideanSpace ℝ p) :
    sampleMatrix (flattenSamples X) * (sampleMatrix (flattenSamples X))ᵀ =
      ∑ j : Fin n, sampleMatrix (X j) * (sampleMatrix (X j))ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp

/-- Unnormalized cross-product of flattened multi-attractor samples equals the sum of
per-attractor cross-products. -/
theorem sampleMatrix_flatten_cross_mul_transpose {p q : Type*}
    {n M : ℕ} (X : Fin n → Fin M → EuclideanSpace ℝ p) (Y : Fin n → Fin M → EuclideanSpace ℝ q) :
    sampleMatrix (flattenSamples Y) * (sampleMatrix (flattenSamples X))ᵀ =
      ∑ j : Fin n, sampleMatrix (Y j) * (sampleMatrix (X j))ᵀ := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sampleMatrix_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by simp

/-- Unconstrained global optimality for $n$-attractor ridge regression ($n, M, \beta, c > 0$). -/
theorem isMinOn_rcRidgeObjMulti_univ_iff {p : Type*} [Fintype p] [DecidableEq p] {D n M : ℕ}
    {c : ℝ} (hc : 0 < c) (hn : 0 < n) (hM : 0 < M)
    (X : Fin n → Fin M → EuclideanSpace ℝ p) (Y : Fin n → Fin M → EuclideanSpace ℝ (Fin D))
    {β : ℝ} (hβ : 0 < β) (W : Matrix (Fin D) p ℝ) :
    IsMinOn (rcRidgeObjMulti c X Y β) Set.univ W ↔
      W = rcRidgeSolution (flattenSamples X) (flattenSamples Y) β := by
  have hfun : rcRidgeObjMulti c X Y β =
      rcRidgeObj c (flattenSamples X) (flattenSamples Y) β := funext fun K ↦
    rcRidgeObjMulti_eq_flatten c X Y β K
  rw [hfun]; exact isMinOn_rcRidgeObj_univ_iff_eq_rcRidgeSolution hc (Nat.mul_pos hn hM) _ _ hβ W

/-- Explicit additive block expansion of the $n$-attractor ridge estimator. -/
theorem rcRidgeSolution_flatten_eq {p : Type*} [Fintype p] [DecidableEq p] {D n M : ℕ}
    (X : Fin n → Fin M → EuclideanSpace ℝ p) (Y : Fin n → Fin M → EuclideanSpace ℝ (Fin D))
    (β : ℝ) :
    rcRidgeSolution (flattenSamples X) (flattenSamples Y) β =
      (∑ j : Fin n, sampleMatrix (Y j) * (sampleMatrix (X j))ᵀ) *
        (∑ j : Fin n, sampleMatrix (X j) * (sampleMatrix (X j))ᵀ +
          β • (1 : Matrix p p ℝ))⁻¹ := by
  rw [rcRidgeSolution_def, sampleMatrix_flatten_cross_mul_transpose,
    sampleMatrix_flatten_mul_transpose]

/-- Trained RC readout matrix $\mathbf{W}_{\mathrm{out}}$ from reservoir states and targets. -/
noncomputable def rcReadoutMatrix {N D M : ℕ}
    (r : Fin M → EuclideanSpace ℝ (Fin N)) (u : Fin M → EuclideanSpace ℝ (Fin D))
    (β : ℝ) : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ :=
  rcRidgeSolution (fun k ↦ qFeature (r k)) u β

/-- Definitional equality for `rcReadoutMatrix`. -/
lemma rcReadoutMatrix_def {N D M : ℕ}
    (r : Fin M → EuclideanSpace ℝ (Fin N)) (u : Fin M → EuclideanSpace ℝ (Fin D)) (β : ℝ) :
    rcReadoutMatrix r u β = rcRidgeSolution (fun k ↦ qFeature (r k)) u β := by rfl

/-- Zero target samples yield the zero trained readout matrix. -/
@[simp] lemma rcReadoutMatrix_zero_targets {N D M : ℕ}
    (r : Fin M → EuclideanSpace ℝ (Fin N)) (β : ℝ) :
    rcReadoutMatrix r (fun _ : Fin M ↦ (0 : EuclideanSpace ℝ (Fin D))) β = 0 :=
  rcRidgeSolution_zero_targets _ β

end RidgeRegression

/-! ### 4. Open-Loop Reservoir Computer ODE -/

section OpenLoopRC

private lemma abs_tanh_sub_tanh_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hstep : ∀ a b : ℝ, a < b → |Real.tanh a - Real.tanh b| ≤ |a - b| := fun a b hab ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.tanh (fun _ ↦ 1 / Real.cosh _ ^ 2) hab
      (fun z _ ↦ Real.continuous_tanh.continuousWithinAt) (fun z _ ↦ Real.hasDerivAt_tanh z)
    have hle : |1 / Real.cosh c ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), one_div, inv_le_one₀ (by positivity)]
      exact one_le_pow₀ (Real.one_le_cosh c)
    have hslope : Real.tanh b - Real.tanh a = (1 / Real.cosh c ^ 2) * (b - a) := by
      rw [hc, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [abs_sub_comm a b, abs_sub_comm (Real.tanh a), hslope, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hle
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hstep x y hxy
  · simp
  · rw [abs_sub_comm (Real.tanh x), abs_sub_comm x]; exact hstep y x hyx

/-- Nonautonomous open-loop reservoir computer vector field
$\gamma \left[ -\boldsymbol{r} + \tanh(\mathbf{M}\boldsymbol{r} +
\sigma \mathbf{W}_{\mathrm{in}} \boldsymbol{u}(t)) \right]$. -/
noncomputable def openLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
    γ * (-r i + Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (u t)) i))

/-- Definitional equality for `openLoopField`. -/
lemma openLoopField_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    openLoopField γ σ M Win u t r = (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
      γ * (-r i + Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (u t)) i)) := by rfl

/-- Coordinatewise evaluation of `openLoopField`. -/
@[simp] lemma openLoopField_apply {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    openLoopField γ σ M Win u t r i =
      γ * (-r i + Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (u t)) i)) := by rfl

/-- Under zero driving input, `openLoopField` vanishes at the origin. -/
@[simp] lemma openLoopField_zero_input_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ) (t : ℝ) :
    openLoopField γ σ M Win (fun _ ↦ 0) t 0 = 0 := by ext i; simp

/-- Joint continuity of `(t, r) ↦ openLoopField γ σ M Win u t r` when `u` is continuous. -/
theorem continuous_uncurry_openLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) :
    Continuous (uncurry (openLoopField γ σ M Win u)) := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hr : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ p.2 i :=
    (coordCLM i).continuous.comp continuous_snd
  have hM : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (M.toEuclideanLin p.2) i :=
    ((coordCLM i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).continuous.comp continuous_snd
  have hW : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (Win.toEuclideanLin (u p.1)) i :=
    ((coordCLM i).comp Win.toEuclideanLin.toContinuousLinearMap).continuous.comp
      (hu.comp continuous_fst)
  exact continuous_const.mul
    (hr.neg.add (Real.continuous_tanh.comp (hM.add (continuous_const.mul hW))))

/-- Global Lipschitz bound for `openLoopField` in the state variable with constant
$|\gamma|(1 + \|\mathbf{M}\|_{\mathrm{op}, 2})$, uniformly in time $t$. -/
theorem lipschitz_openLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin N)) :
    ‖openLoopField γ σ M Win u t r₁ - openLoopField γ σ M Win u t r₂‖ ≤
      (|γ| * (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖)) * ‖r₁ - r₂‖ := by
  let v₁ : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
    Real.tanh ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin (u t)) i)
  let v₂ : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
    Real.tanh ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin (u t)) i)
  have hdiff : openLoopField γ σ M Win u t r₁ - openLoopField γ σ M Win u t r₂ =
      γ • (-(r₁ - r₂) + (v₁ - v₂)) := by ext i; simp [v₁, v₂]; ring
  have hv_le : ‖v₁ - v₂‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖r₁ - r₂‖ := by
    have hsq : ‖v₁ - v₂‖ ^ 2 ≤ ‖M.toEuclideanLin (r₁ - r₂)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      refine sq_le_sq.mpr ?_
      have hv₁ : v₁ i =
          Real.tanh ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin (u t)) i) := rfl
      have hv₂ : v₂ i =
          Real.tanh ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin (u t)) i) := rfl
      have harg : ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin (u t)) i) -
          ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin (u t)) i) =
          (M.toEuclideanLin (r₁ - r₂)) i := by
        rw [map_sub]; simp only [PiLp.sub_apply]; ring
      have hab := abs_tanh_sub_tanh_le
        ((M.toEuclideanLin r₁) i + σ * (Win.toEuclideanLin (u t)) i)
        ((M.toEuclideanLin r₂) i + σ * (Win.toEuclideanLin (u t)) i)
      rw [harg] at hab
      simpa [hv₁, hv₂] using hab
    refine (le_of_sq_le_sq hsq (norm_nonneg _)).trans ?_
    simpa [Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (r₁ - r₂)
  calc ‖openLoopField γ σ M Win u t r₁ - openLoopField γ σ M Win u t r₂‖
      = |γ| * ‖-(r₁ - r₂) + (v₁ - v₂)‖ := by rw [hdiff, norm_smul, Real.norm_eq_abs]
    _ ≤ |γ| * (‖-(r₁ - r₂)‖ + ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ ≤ |γ| * (‖r₁ - r₂‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖r₁ - r₂‖) := by
        rw [norm_neg]; gcongr
    _ = (|γ| * (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖)) * ‖r₁ - r₂‖ := by ring

section L2OpNorm
open scoped Matrix.Norms.L2Operator

/-- Global Lipschitz bound for `openLoopField` written with the scoped $\ell^2$ operator norm. -/
theorem lipschitz_openLoopField_l2OpNorm {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (r₁ r₂ : EuclideanSpace ℝ (Fin N)) :
    ‖openLoopField γ σ M Win u t r₁ - openLoopField γ σ M Win u t r₂‖ ≤
      (|γ| * (1 + ‖M‖)) * ‖r₁ - r₂‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact lipschitz_openLoopField γ σ M Win u t r₁ r₂

end L2OpNorm

/-- Global trajectory $\boldsymbol{r}(t)$ of the open-loop RC starting from $\boldsymbol{r}(0) =
\boldsymbol{0}$, defined on all of $\mathbb{R}$ via `ODE.nonautFlowGlobal`. -/
noncomputable def openLoopTrajectory {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  ODE.nonautFlowGlobal (openLoopField γ σ M Win u) 0 0 t

/-- Definitional equality for `openLoopTrajectory`. -/
lemma openLoopTrajectory_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    openLoopTrajectory γ σ M Win u t =
      ODE.nonautFlowGlobal (openLoopField γ σ M Win u) 0 0 t := by rfl

/-- Initial condition $\boldsymbol{r}(0) = \boldsymbol{0}$ for `openLoopTrajectory`. -/
@[simp] theorem openLoopTrajectory_zero {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (u : ℝ → EuclideanSpace ℝ (Fin D)) :
    openLoopTrajectory γ σ M Win u 0 = 0 := ODE.nonautFlowGlobal_init _ 0 0

/-- Derivative of `openLoopTrajectory` at every $t \in \mathbb{R}$ when `u` is continuous. -/
theorem hasDerivAt_openLoopTrajectory {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u)
    (t : ℝ) :
    HasDerivAt (openLoopTrajectory γ σ M Win u)
      (openLoopField γ σ M Win u t (openLoopTrajectory γ σ M Win u t)) t :=
  ODE.hasDerivAt_nonautFlowGlobal (continuous_uncurry_openLoopField γ σ M Win hu)
    (lipschitz_openLoopField γ σ M Win u) 0 0 t

/-- Global uniqueness: any solution of the open-loop RC ODE starting at `0` at `t = 0` coincides
with `openLoopTrajectory` on all of $\mathbb{R}$. -/
theorem eq_openLoopTrajectory {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u)
    {r : ℝ → EuclideanSpace ℝ (Fin N)} (hr0 : r 0 = 0)
    (hr : ∀ t : ℝ, HasDerivAt r (openLoopField γ σ M Win u t (r t)) t) (t : ℝ) :
    r t = openLoopTrajectory γ σ M Win u t :=
  ODE.eq_nonautFlowGlobal_of_hasDerivAt (continuous_uncurry_openLoopField γ σ M Win hu)
    (lipschitz_openLoopField γ σ M Win u) hr0 hr t

/-- Zero driving input preserves the zero reservoir state for all $t \in \mathbb{R}$. -/
@[simp] theorem openLoopTrajectory_zero_input {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ) (t : ℝ) :
    openLoopTrajectory γ σ M Win (fun _ ↦ 0) t = 0 := by
  symm
  exact eq_openLoopTrajectory γ σ M Win (u := fun _ ↦ 0) continuous_const (r := fun _ ↦ 0) rfl
    (fun s ↦ by
      simpa only [openLoopField_zero_input_zero] using
        hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin N))) t

/-- Forward $(-1, 1)^N$ invariance of `openLoopTrajectory` for $\gamma > 0$ and continuous $u$. -/
theorem abs_openLoopTrajectory_lt_one {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |openLoopTrajectory γ σ M Win u t i| < 1 := by
  have hpos : ∀ s ∈ Set.Ici (0 : ℝ), openLoopTrajectory γ σ M Win u s i < 1 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ openLoopTrajectory γ σ M Win u s i)
      (y' := fun s ↦ openLoopField γ σ M Win u s (openLoopTrajectory γ σ M Win u s) i)
      (fun s _ ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_openLoopTrajectory γ σ M Win hu s)).hasDerivWithinAt)
      (by simp) (fun s _ hge ↦ ?_)
    have hlt := Real.tanh_lt_one ((M.toEuclideanLin (openLoopTrajectory γ σ M Win u s)) i +
      σ * (Win.toEuclideanLin (u s)) i)
    rw [openLoopField_apply]; exact mul_neg_of_pos_of_neg hγ (by linarith)
  have hneg : ∀ s ∈ Set.Ici (0 : ℝ), -(openLoopTrajectory γ σ M Win u s i) < 1 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ -(openLoopTrajectory γ σ M Win u s i))
      (y' := fun s ↦ -(openLoopField γ σ M Win u s (openLoopTrajectory γ σ M Win u s) i))
      (fun s _ ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_openLoopTrajectory γ σ M Win hu s)).neg.hasDerivWithinAt)
      (by simp) (fun s _ hge ↦ ?_)
    have hgt := Real.neg_one_lt_tanh ((M.toEuclideanLin (openLoopTrajectory γ σ M Win u s)) i +
      σ * (Win.toEuclideanLin (u s)) i)
    rw [openLoopField_apply]
    have hmul := mul_pos hγ (show 0 < -(openLoopTrajectory γ σ M Win u s i) +
      Real.tanh ((M.toEuclideanLin (openLoopTrajectory γ σ M Win u s)) i +
        σ * (Win.toEuclideanLin (u s)) i) by linarith)
    linarith
  exact abs_lt.mpr ⟨by linarith [hneg t ht], hpos t ht⟩

end OpenLoopRC

/-! ### 5. Closed-Loop Reservoir Computer ODE, Trapping, and Smooth Cutoff Flow -/

section ClosedLoopRC

/-- Closed unit cube $[-1, 1]^N$ in `EuclideanSpace ℝ (Fin N)`. -/
def unitCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {r | ∀ i : Fin N, |r i| ≤ 1}

/-- Definitional equality for `unitCube`. -/
lemma unitCube_def (N : ℕ) : unitCube N = {r | ∀ i : Fin N, |r i| ≤ 1} := by rfl

/-- Membership characterization for `unitCube`. -/
@[simp] lemma mem_unitCube {N : ℕ} {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ unitCube N ↔ ∀ i : Fin N, |r i| ≤ 1 := by exact Iff.rfl

/-- Open unit cube $(-1, 1)^N$ in `EuclideanSpace ℝ (Fin N)`. -/
def openUnitCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {r | ∀ i : Fin N, |r i| < 1}

/-- Definitional equality for `openUnitCube`. -/
lemma openUnitCube_def (N : ℕ) : openUnitCube N = {r | ∀ i : Fin N, |r i| < 1} := by rfl

/-- Membership characterization for `openUnitCube`. -/
@[simp] lemma mem_openUnitCube {N : ℕ} {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ openUnitCube N ↔ ∀ i : Fin N, |r i| < 1 := by exact Iff.rfl

/-- Open coordinate box $(-2, 2)^N$ containing `unitCube N`. -/
def openBox2 (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {r | ∀ i : Fin N, |r i| < 2}

/-- Definitional equality for `openBox2`. -/
lemma openBox2_def (N : ℕ) : openBox2 N = {r | ∀ i : Fin N, |r i| < 2} := by rfl

/-- Membership characterization for `openBox2`. -/
@[simp] lemma mem_openBox2 {N : ℕ} {r : EuclideanSpace ℝ (Fin N)} :
    r ∈ openBox2 N ↔ ∀ i : Fin N, |r i| < 2 := by exact Iff.rfl

/-- The origin belongs to `openUnitCube N`. -/
lemma zero_mem_openUnitCube {N : ℕ} :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ openUnitCube N := fun _ ↦ by simp

/-- The origin belongs to `unitCube N`. -/
lemma zero_mem_unitCube {N : ℕ} :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ unitCube N := fun _ ↦ by simp

/-- Inclusion `openUnitCube N ⊆ unitCube N`. -/
lemma openUnitCube_subset_unitCube {N : ℕ} : openUnitCube N ⊆ unitCube N :=
  fun _ hr i ↦ (hr i).le

/-- Inclusion `unitCube N ⊆ openBox2 N`. -/
lemma unitCube_subset_openBox2 {N : ℕ} : unitCube N ⊆ openBox2 N :=
  fun _ hr i ↦ lt_of_le_of_lt (hr i) one_lt_two

/-- `openUnitCube N` is forward-invariant for `openLoopTrajectory` when $\gamma > 0$. -/
theorem openLoopTrajectory_mem_openUnitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    openLoopTrajectory γ σ M Win u t ∈ openUnitCube N :=
  fun i ↦ abs_openLoopTrajectory_lt_one hγ σ M Win hu ht i

/-- `unitCube N` is forward-invariant for `openLoopTrajectory` when $\gamma > 0$. -/
theorem openLoopTrajectory_mem_unitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin D)} (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    openLoopTrajectory γ σ M Win u t ∈ unitCube N :=
  openUnitCube_subset_unitCube (openLoopTrajectory_mem_openUnitCube hγ σ M Win hu ht)

/-- `openUnitCube N` is open in `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_openUnitCube {N : ℕ} : IsOpen (openUnitCube N) := by
  have heq : openUnitCube N = ⋂ i : Fin N, (coordCLM i) ⁻¹' Metric.ball (0 : ℝ) 1 := by
    ext r; simp [coordCLM, Metric.mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (coordCLM i).continuous

/-- `openBox2 N` is open in `EuclideanSpace ℝ (Fin N)`. -/
theorem isOpen_openBox2 {N : ℕ} : IsOpen (openBox2 N) := by
  have heq : openBox2 N = ⋂ i : Fin N, (coordCLM i) ⁻¹' Metric.ball (0 : ℝ) 2 := by
    ext r; simp [coordCLM, Metric.mem_ball]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (coordCLM i).continuous

/-- `unitCube N` is closed in `EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_unitCube {N : ℕ} : IsClosed (unitCube N) := by
  have heq : unitCube N = ⋂ i : Fin N, (coordCLM i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext r; simp [coordCLM, abs_le]
  rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (coordCLM i).continuous

/-- Euclidean norm bound `‖r‖ ≤ √N` on `unitCube N`. -/
theorem norm_le_sqrt_of_mem_unitCube {N : ℕ} {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ unitCube N) : ‖r‖ ≤ Real.sqrt N := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin N, ‖r i‖ ^ 2
      ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [abs_le.mp (hr i)]
    _ = N := by simp

/-- `unitCube N` is compact in `EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_unitCube {N : ℕ} : IsCompact (unitCube N) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N)).of_isClosed_subset
    isClosed_unitCube fun r hr ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt_of_mem_unitCube hr

/-- Autonomous closed-loop reservoir computer vector field
$\gamma \left[ -\hat{\boldsymbol{r}} + \tanh(\mathbf{M}\hat{\boldsymbol{r}} +
\sigma \mathbf{W}_{\mathrm{in}} \hat{\boldsymbol{\psi}}(\hat{\boldsymbol{r}})) \right]$. -/
noncomputable def closedLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
    γ * (-r i + Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i))

/-- Definitional equality for `closedLoopField`. -/
lemma closedLoopField_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopField γ σ M Win Wout r = (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
      γ * (-r i + Real.tanh ((M.toEuclideanLin r) i +
        σ * (Win.toEuclideanLin (psiHat Wout r)) i)) := by rfl

/-- Coordinatewise evaluation of `closedLoopField`. -/
@[simp] lemma closedLoopField_apply {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    closedLoopField γ σ M Win Wout r i =
      γ * (-r i + Real.tanh ((M.toEuclideanLin r) i +
        σ * (Win.toEuclideanLin (psiHat Wout r)) i)) := by rfl

/-- The origin is an equilibrium of `closedLoopField`. -/
@[simp] theorem isZero_closedLoopField_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    closedLoopField γ σ M Win Wout 0 = 0 := by ext i; simp

/-- `closedLoopField` is obtained from `openLoopField` by feeding back `psiHat Wout r`. -/
theorem closedLoopField_eq_openLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    closedLoopField γ σ M Win Wout r =
      openLoopField γ σ M Win (fun _ ↦ psiHat Wout r) 0 r := by rfl

/-- `closedLoopField` is real-analytic ($C^\omega$) on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_top_closedLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    ContDiff ℝ ⊤ (closedLoopField γ σ M Win Wout) := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi' fun i ↦ ?_)
  have hr : ContDiff ℝ ⊤ fun r : EuclideanSpace ℝ (Fin N) ↦ r i := (coordCLM i).contDiff
  have hM : ContDiff ℝ ⊤ fun r : EuclideanSpace ℝ (Fin N) ↦ (M.toEuclideanLin r) i :=
    ((coordCLM i).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M)).contDiff
  have hW : ContDiff ℝ ⊤ fun r : EuclideanSpace ℝ (Fin N) ↦
      (Win.toEuclideanLin (psiHat Wout r)) i :=
    ((coordCLM i).comp Win.toEuclideanLin.toContinuousLinearMap).contDiff.comp
      (contDiff_psiHat Wout)
  exact contDiff_const.mul
    (hr.neg.add (Real.contDiff_tanh.comp (hM.add (contDiff_const.mul hW))))

/-- `closedLoopField` is $C^\infty$ smooth on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_closedLoopField {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    ContDiff ℝ ∞ (closedLoopField γ σ M Win Wout) :=
  (contDiff_top_closedLoopField γ σ M Win Wout).of_le le_top

private lemma mem_unitCube_of_hasDerivWithinAt_Ico {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {T : ℝ} {δ : ℝ → EuclideanSpace ℝ (Fin N)} (hδ0 : δ 0 = r₀)
    (hδ : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt δ (closedLoopField γ σ M Win Wout (δ t)) (Set.Ici 0) t) :
    ∀ t ∈ Set.Ico 0 T, δ t ∈ unitCube N := by
  intro t ht i
  have hy_cont : ContinuousOn (fun s ↦ δ s i) (Set.Ico 0 T) := fun s hs ↦
    ((coordCLM i).continuous.continuousAt.comp_continuousWithinAt
      (hδ s hs).continuousWithinAt).mono Set.Ico_subset_Ici_self
  have hpos : ∀ t ∈ Set.Ico 0 T, δ t i ≤ 1 := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt
      (y := fun s ↦ δ s i) (y' := fun s ↦ closedLoopField γ σ M Win Wout (δ s) i)
      hy_cont (fun s hs ↦ (coordCLM i).hasFDerivAt.comp_hasDerivWithinAt s
        ((hδ s hs).mono (Set.Ici_subset_Ici.mpr hs.1)))
      (by rw [hδ0]; exact (abs_le.mp (hr₀ i)).2) (fun s _ hgt ↦ ?_)
    have hlt := Real.tanh_lt_one ((M.toEuclideanLin (δ s)) i +
      σ * (Win.toEuclideanLin (psiHat Wout (δ s))) i)
    rw [closedLoopField_apply]; exact (mul_neg_of_pos_of_neg hγ (by linarith)).le
  have hneg : ∀ t ∈ Set.Ico 0 T, -(δ t i) ≤ 1 := by
    refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt
      (y := fun s ↦ -(δ s i)) (y' := fun s ↦ -(closedLoopField γ σ M Win Wout (δ s) i))
      hy_cont.neg (fun s hs ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivWithinAt s
        ((hδ s hs).mono (Set.Ici_subset_Ici.mpr hs.1))).neg)
      (by rw [hδ0]; linarith [(abs_le.mp (hr₀ i)).1]) (fun s _ hgt ↦ ?_)
    have hgt_tanh := Real.neg_one_lt_tanh ((M.toEuclideanLin (δ s)) i +
      σ * (Win.toEuclideanLin (psiHat Wout (δ s))) i)
    rw [closedLoopField_apply]
    have hmul := mul_pos hγ (show 0 < -(δ s i) +
      Real.tanh ((M.toEuclideanLin (δ s)) i +
        σ * (Win.toEuclideanLin (psiHat Wout (δ s))) i) by linarith)
    linarith
  exact abs_le.mpr ⟨by linarith [hneg t ht], hpos t ht⟩

/-- **Global forward existence, uniqueness, and compact trapping** on `unitCube N` for the
closed-loop RC ODE with $\gamma > 0$. -/
theorem existsUnique_globalForward_closedLoop {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) :
    ∃ γ_sol : ℝ → EuclideanSpace ℝ (Fin N),
      γ_sol 0 = r₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), γ_sol t ∈ unitCube N ∧
        HasDerivAt γ_sol (closedLoopField γ σ M Win Wout (γ_sol t)) t) ∧
      ∀ δ : ℝ → EuclideanSpace ℝ (Fin N), δ 0 = r₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), δ t ∈ openBox2 N ∧
          HasDerivWithinAt δ (closedLoopField γ σ M Win Wout (δ t)) (Set.Ici 0) t) →
        Set.EqOn δ γ_sol (Set.Ici 0) := by
  have hv1 : ContDiffOn ℝ 1 (closedLoopField γ σ M Win Wout) (openBox2 N) :=
    ((contDiff_closedLoopField γ σ M Win Wout).of_le (by simp)).contDiffOn
  obtain ⟨γ_sol, h0, hsol, huniq⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_openBox2 hv1 (unitCube_subset_openBox2 hr₀) isCompact_unitCube unitCube_subset_openBox2
    (fun T δ _ hδ0 hδ ↦ mem_unitCube_of_hasDerivWithinAt_Ico hγ σ M Win Wout hr₀ hδ0
      (fun t ht ↦ (hδ t ht).2))
  exact ⟨γ_sol, h0, fun t ht ↦ ⟨(hsol t ht).2.1, (hsol t ht).2.2⟩, huniq⟩

/-- Global forward trajectory $\hat{\boldsymbol{r}}(t)$ of the closed-loop RC starting at
$\hat{\boldsymbol{r}}(0) = \boldsymbol{r}_0$. -/
noncomputable def closedLoopTrajectory {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  @dite _ (0 < γ ∧ r₀ ∈ unitCube N) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2) t)
    (fun _ ↦ r₀)

/-- Definitional equality for `closedLoopTrajectory`. -/
lemma closedLoopTrajectory_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    closedLoopTrajectory γ σ M Win Wout r₀ t =
      @dite _ (0 < γ ∧ r₀ ∈ unitCube N) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2) t)
        (fun _ ↦ r₀) := by rfl

/-- Initial condition $\hat{\boldsymbol{r}}(0) = \boldsymbol{r}_0$ for `closedLoopTrajectory`. -/
@[simp] theorem closedLoopTrajectory_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) (r₀ : EuclideanSpace ℝ (Fin N)) :
    closedLoopTrajectory γ σ M Win Wout r₀ 0 = r₀ := by
  rw [closedLoopTrajectory_def]
  by_cases h : 0 < γ ∧ r₀ ∈ unitCube N
  · rw [dite_eq_left h]
    exact (Classical.choose_spec (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2)).1
  · rw [dite_eq_right h]

/-- Derivative of `closedLoopTrajectory` at every $t \ge 0$ for $\gamma > 0$ and
$\boldsymbol{r}_0 \in [-1, 1]^N$. -/
theorem hasDerivAt_closedLoopTrajectory {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (closedLoopTrajectory γ σ M Win Wout r₀)
      (closedLoopField γ σ M Win Wout (closedLoopTrajectory γ σ M Win Wout r₀ t)) t := by
  have h : 0 < γ ∧ r₀ ∈ unitCube N := ⟨hγ, hr₀⟩
  have heq : closedLoopTrajectory γ σ M Win Wout r₀ =
      Classical.choose (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2) := by
    ext s; rw [closedLoopTrajectory_def, dite_eq_left h]
  rw [heq]
  exact ((Classical.choose_spec
    (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2)).2.1 t ht).2

/-- Closed unit cube `unitCube N` is forward-invariant under `closedLoopTrajectory`. -/
theorem closedLoopTrajectory_mem_unitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopTrajectory γ σ M Win Wout r₀ t ∈ unitCube N := by
  have h : 0 < γ ∧ r₀ ∈ unitCube N := ⟨hγ, hr₀⟩
  rw [closedLoopTrajectory_def, dite_eq_left h]
  exact ((Classical.choose_spec
    (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2)).2.1 t ht).1

/-- Open unit cube `openUnitCube N` is strictly forward-invariant under `closedLoopTrajectory`. -/
theorem closedLoopTrajectory_mem_openUnitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ openUnitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopTrajectory γ σ M Win Wout r₀ t ∈ openUnitCube N := by
  have hr₀_closed : r₀ ∈ unitCube N := openUnitCube_subset_unitCube hr₀
  set r := closedLoopTrajectory γ σ M Win Wout r₀
  intro i
  have hpos : ∀ s ∈ Set.Ici (0 : ℝ), r s i < 1 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ r s i) (y' := fun s ↦ closedLoopField γ σ M Win Wout (r s) i)
      (fun s hs ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_closedLoopTrajectory hγ σ M Win Wout hr₀_closed hs)).hasDerivWithinAt)
      (by simp only [r, closedLoopTrajectory_zero]; exact (abs_lt.mp (hr₀ i)).2)
      (fun s _ hge ↦ ?_)
    have hlt := Real.tanh_lt_one ((M.toEuclideanLin (r s)) i +
      σ * (Win.toEuclideanLin (psiHat Wout (r s))) i)
    rw [closedLoopField_apply]; exact mul_neg_of_pos_of_neg hγ (by linarith)
  have hneg : ∀ s ∈ Set.Ici (0 : ℝ), -(r s i) < 1 := by
    refine ODE.lt_of_hasDerivWithinAt_neg_of_ge_Ici
      (y := fun s ↦ -(r s i)) (y' := fun s ↦ -(closedLoopField γ σ M Win Wout (r s) i))
      (fun s hs ↦ ((coordCLM i).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_closedLoopTrajectory hγ σ M Win Wout hr₀_closed hs)).neg.hasDerivWithinAt)
      (by simp only [r, closedLoopTrajectory_zero]; linarith [(abs_lt.mp (hr₀ i)).1])
      (fun s _ hge ↦ ?_)
    have hgt := Real.neg_one_lt_tanh ((M.toEuclideanLin (r s)) i +
      σ * (Win.toEuclideanLin (psiHat Wout (r s))) i)
    rw [closedLoopField_apply]
    have hmul := mul_pos hγ (show 0 < -(r s i) + Real.tanh ((M.toEuclideanLin (r s)) i +
      σ * (Win.toEuclideanLin (psiHat Wout (r s))) i) by linarith)
    linarith
  exact abs_lt.mpr ⟨by linarith [hneg t ht], hpos t ht⟩

/-- Difference of two closed-loop trajectories initialized in `openUnitCube N` lies strictly in
$(-2, 2)$ coordinatewise for all $t \ge 0$. -/
theorem abs_sub_closedLoopTrajectory_lt_two {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {rA rB : EuclideanSpace ℝ (Fin N)}
    (hrA : rA ∈ openUnitCube N) (hrB : rB ∈ openUnitCube N) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |closedLoopTrajectory γ σ M Win Wout rA t i -
      closedLoopTrajectory γ σ M Win Wout rB t i| < 2 := by
  have hA := closedLoopTrajectory_mem_openUnitCube hγ σ M Win Wout hrA ht i
  have hB := closedLoopTrajectory_mem_openUnitCube hγ σ M Win Wout hrB ht i
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Forward uniqueness for `closedLoopTrajectory` on `[0, ∞)`. -/
theorem eq_closedLoopTrajectory {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {δ : ℝ → EuclideanSpace ℝ (Fin N)} (hδ0 : δ 0 = r₀)
    (hδ : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt δ (closedLoopField γ σ M Win Wout (δ t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    δ t = closedLoopTrajectory γ σ M Win Wout r₀ t := by
  have h : 0 < γ ∧ r₀ ∈ unitCube N := ⟨hγ, hr₀⟩
  have htrap : ∀ s ∈ Set.Ici (0 : ℝ), δ s ∈ openBox2 N := fun s hs ↦
    unitCube_subset_openBox2 (mem_unitCube_of_hasDerivWithinAt_Ico hγ σ M Win Wout hr₀ hδ0
      (T := s + 1) (fun τ hτ ↦ hδ τ hτ.1) s ⟨hs, by linarith⟩)
  have heq := (Classical.choose_spec
    (existsUnique_globalForward_closedLoop h.1 σ M Win Wout h.2)).2.2 δ hδ0
    (fun s hs ↦ ⟨htrap s hs, hδ s hs⟩) ht
  rw [closedLoopTrajectory_def, dite_eq_left h]; exact heq

/-- Constant zero trajectory: starting at `0`, `closedLoopTrajectory` stays at `0` for $t \ge 0$.
-/
@[simp] theorem closedLoopTrajectory_zero_state {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopTrajectory γ σ M Win Wout 0 t = 0 := by
  by_cases hγ : 0 < γ
  · symm
    exact eq_closedLoopTrajectory hγ σ M Win Wout zero_mem_unitCube (δ := fun _ ↦ 0) rfl
      (fun s _ ↦ by
        simpa only [isZero_closedLoopField_zero] using
          (hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin N))).hasDerivWithinAt) ht
  · rw [closedLoopTrajectory_def, dite_eq_right (fun h ↦ hγ h.1)]

/-- Closed-loop predicted output $\hat{\boldsymbol{u}}(t) =
\hat{\boldsymbol{\psi}}(\hat{\boldsymbol{r}}(t))$ in $\mathbb{R}^D$. -/
noncomputable def closedLoopPrediction {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) : EuclideanSpace ℝ (Fin D) :=
  psiHat Wout (closedLoopTrajectory γ σ M Win Wout r₀ t)

/-- Definitional equality for `closedLoopPrediction`. -/
lemma closedLoopPrediction_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    closedLoopPrediction γ σ M Win Wout r₀ t =
      psiHat Wout (closedLoopTrajectory γ σ M Win Wout r₀ t) := by rfl

/-- Initial prediction equals $\hat{\boldsymbol{\psi}}(\boldsymbol{r}_0)$. -/
@[simp] lemma closedLoopPrediction_zero {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) :
    closedLoopPrediction γ σ M Win Wout r₀ 0 = psiHat Wout r₀ := by
  simp [closedLoopPrediction]

/-- Starting at $\boldsymbol{r}_0 = \boldsymbol{0}$, `closedLoopPrediction` vanishes for $t \ge 0$.
-/
@[simp] theorem closedLoopPrediction_zero_state {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopPrediction γ σ M Win Wout 0 t = 0 := by simp [closedLoopPrediction, ht]

/-- Global linear growth bound `‖closedLoopField γ σ M Win Wout r‖ ≤ |γ| * ‖r‖ + |γ| * √N`. -/
theorem norm_closedLoopField_le {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r : EuclideanSpace ℝ (Fin N)) :
    ‖closedLoopField γ σ M Win Wout r‖ ≤ |γ| * ‖r‖ + |γ| * Real.sqrt N := by
  let tanhVec : EuclideanSpace ℝ (Fin N) := (EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦
    Real.tanh ((M.toEuclideanLin r) i + σ * (Win.toEuclideanLin (psiHat Wout r)) i)
  have hdeq : closedLoopField γ σ M Win Wout r = γ • (-r + tanhVec) := by
    ext i; simp [closedLoopField_apply, tanhVec]; ring
  have htanh_mem : tanhVec ∈ unitCube N := fun i ↦ by
    dsimp [tanhVec]; exact (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le
  have htanh_le : ‖tanhVec‖ ≤ Real.sqrt N := norm_le_sqrt_of_mem_unitCube htanh_mem
  rw [hdeq, norm_smul, Real.norm_eq_abs]
  calc |γ| * ‖-r + tanhVec‖
      ≤ |γ| * (‖-r‖ + ‖tanhVec‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg γ)
    _ = |γ| * (‖r‖ + ‖tanhVec‖) := by rw [norm_neg]
    _ ≤ |γ| * (‖r‖ + Real.sqrt N) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl htanh_le) (abs_nonneg γ)
    _ = |γ| * ‖r‖ + |γ| * Real.sqrt N := mul_add _ _ _

/-- True un-cutoff global autonomous continuous flow `Flow ℝ (EuclideanSpace ℝ (Fin N))` generated
by `closedLoopField` via `ODE.flowOfLinearGrowth`. -/
noncomputable def closedLoopFlow {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin N)) :=
  ODE.flowOfLinearGrowth (closedLoopField γ σ M Win Wout)
    (contDiff_closedLoopField γ σ M Win Wout) (abs_nonneg γ) (by positivity)
    (norm_closedLoopField_le γ σ M Win Wout)

/-- Definitional equality for `closedLoopFlow`. -/
lemma closedLoopFlow_def {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    closedLoopFlow γ σ M Win Wout =
      ODE.flowOfLinearGrowth (closedLoopField γ σ M Win Wout)
        (contDiff_closedLoopField γ σ M Win Wout) (abs_nonneg γ) (by positivity)
        (norm_closedLoopField_le γ σ M Win Wout) := by
  rfl

/-- At time `t = 0`, `closedLoopFlow` acts as the identity map. -/
@[simp] lemma closedLoopFlow_zero {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) :
    closedLoopFlow γ σ M Win Wout 0 r₀ = r₀ := Flow.map_zero_apply _ r₀

/-- Orbits of `closedLoopFlow` solve the exact un-cutoff closed-loop ODE for all $t \in \mathbb{R}$
and all initial states $\boldsymbol{r}_0 \in \mathbb{R}^N$. -/
theorem hasDerivAt_closedLoopFlow {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (r₀ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s ↦ closedLoopFlow γ σ M Win Wout s r₀)
      (closedLoopField γ σ M Win Wout (closedLoopFlow γ σ M Win Wout t r₀)) t :=
  ODE.hasDerivAt_flowOfLinearGrowth _ _ _ _ _ r₀ t

/-- Global uniqueness: any differentiable solution of `closedLoopField` on $\mathbb{R}$ coincides
with `closedLoopFlow`. -/
theorem eq_closedLoopFlow_of_hasDerivAt {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    {r_sol : ℝ → EuclideanSpace ℝ (Fin N)}
    (hr : ∀ t : ℝ, HasDerivAt r_sol (closedLoopField γ σ M Win Wout (r_sol t)) t) (t : ℝ) :
    r_sol t = closedLoopFlow γ σ M Win Wout t (r_sol 0) :=
  ODE.eq_flowOfLinearGrowth_of_hasDerivAt _ _ _ _ _ hr t

/-- Uniqueness on any interval `s` containing `uIcc 0 t` for integral curves of `closedLoopField`.
-/
theorem eq_closedLoopFlow_of_isIntegralCurveOn {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    {r_sol : ℝ → EuclideanSpace ℝ (Fin N)} {s : Set ℝ}
    (hr : IsIntegralCurveOn r_sol (fun _ y ↦ closedLoopField γ σ M Win Wout y) s) {t : ℝ}
    (hst : Set.uIcc 0 t ⊆ s) :
    r_sol t = closedLoopFlow γ σ M Win Wout t (r_sol 0) :=
  ODE.eq_flowOfLinearGrowth_of_isIntegralCurveOn _ _ _ _ _ hr hst

/-- Exact equilibrium characterization of `closedLoopFlow` everywhere on $\mathbb{R}^N$. -/
theorem isStationaryPt_closedLoopFlow_iff {N D : ℕ} (γ σ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (Win : Matrix (Fin N) (Fin D) ℝ) (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ)
    (e : EuclideanSpace ℝ (Fin N)) :
    (closedLoopFlow γ σ M Win Wout).IsStationaryPt e ↔ closedLoopField γ σ M Win Wout e = 0 :=
  ODE.forall_flowOfLinearGrowth_eq_self_iff _ _ _ _ _ e

/-- The origin `0` is a stationary point of `closedLoopFlow` for all $t \in \mathbb{R}$. -/
theorem isStationaryPt_closedLoopFlow_zero {N D : ℕ} (γ σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) :
    (closedLoopFlow γ σ M Win Wout).IsStationaryPt 0 :=
  (isStationaryPt_closedLoopFlow_iff γ σ M Win Wout 0).mpr
    (isZero_closedLoopField_zero γ σ M Win Wout)

/-- Agreement of `closedLoopFlow` with `closedLoopTrajectory` on `unitCube N` for $t \ge 0$
($\gamma > 0$). -/
theorem closedLoopFlow_eq_closedLoopTrajectory {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFlow γ σ M Win Wout t r₀ = closedLoopTrajectory γ σ M Win Wout r₀ t := by
  have hcurv : IsIntegralCurveOn (closedLoopTrajectory γ σ M Win Wout r₀)
      (fun _ y ↦ closedLoopField γ σ M Win Wout y) (Set.Ici 0) := fun s hs ↦
    (hasDerivAt_closedLoopTrajectory hγ σ M Win Wout hr₀ hs).hasDerivWithinAt
  have heq := eq_closedLoopFlow_of_isIntegralCurveOn γ σ M Win Wout hcurv
    (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)
  rw [closedLoopTrajectory_zero] at heq; exact heq.symm

/-- For $\gamma > 0$, `closedLoopFlow` leaves `unitCube N` forward-invariant for $t \ge 0$. -/
theorem closedLoopFlow_mem_unitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ unitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFlow γ σ M Win Wout t r₀ ∈ unitCube N := by
  rw [closedLoopFlow_eq_closedLoopTrajectory hγ σ M Win Wout hr₀ ht]
  exact closedLoopTrajectory_mem_unitCube hγ σ M Win Wout hr₀ ht

/-- For $\gamma > 0$, `closedLoopFlow` leaves `openUnitCube N` forward-invariant for $t \ge 0$. -/
theorem closedLoopFlow_mem_openUnitCube {N D : ℕ} {γ : ℝ} (hγ : 0 < γ) (σ : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (Win : Matrix (Fin N) (Fin D) ℝ)
    (Wout : Matrix (Fin D) (Fin N ⊕ Fin N) ℝ) {r₀ : EuclideanSpace ℝ (Fin N)}
    (hr₀ : r₀ ∈ openUnitCube N) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFlow γ σ M Win Wout t r₀ ∈ openUnitCube N := by
  rw [closedLoopFlow_eq_closedLoopTrajectory hγ σ M Win Wout
    (openUnitCube_subset_unitCube hr₀) ht]
  exact closedLoopTrajectory_mem_openUnitCube hγ σ M Win Wout hr₀ ht

end ClosedLoopRC

end Papers.arxiv_2305_05799
