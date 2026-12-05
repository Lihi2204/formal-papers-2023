module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10287.Basic
public import PaperLib.Statistics.ExponentialFamily.Basic
public import PaperLib.Analysis.Matrix.SchurLoewner
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Single-Component Truncated Multivariate Normal Exponential Family: Parameter Space

Formalization of Section 5 (`\label{sec_several_untruncated}`, Proposition 5.1
`\label{prop_space_single}`) and its proof in Section 7.4
of Levine, Richards, and Su (`arXiv:2303.10287v3`) under standard Lean axioms: the multivariate
normal exponential family with a single left-truncated coordinate $X_1 > 0$ and $d - 1$
untruncated coordinates $X_2, \ldots, X_d \in \mathbb{R}$.

## Main declarations

- Core family and normalization: `singleTruncSet`, `singleTruncLebesgue`,
  `singleLaplaceTransform`, `singleNaturalParamSpace`, `singleCGF`, `singleNefDensity`,
  `singleNefMeasure`, `integrable_singleNefDensity`, `integral_singleNefDensity_eq_one`,
  `isProbabilityMeasure_singleNefMeasure`.
- Block decomposition and Schur complement: `singleBlockEquiv`, `subMat11`, `subMat12`, `subMat22`,
  `condTheta1`, `condMat11`, `singleOmegaZero`, `singleOmegaFull`,
  `posDef_iff_subMat22_posDef_and_condMat11_pos`.
- Proposition 5.1: `singleLaplaceTransform_eq_integral_Ioi`,
  `singleNaturalParamSpace_eq`, `affineSpan_singleNaturalParamSpace_eq_top`,
  `singleDualParamOfNat_image_eq_naturalParamDomain`, `natLinearForm_ae_const_iff_singleTrunc`,
  `isMinimalExpFamily_singleTrunc`.
-/

public section

namespace Papers.arxiv_2303_10287

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix MatrixOrder

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev Mat (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private lemma isSymm_apply {m : ℕ} {A : Mat m} (h : A.IsSymm) (i j : Fin m) :
    A j i = A i j := congrFun (congrFun h.eq i) j

/-! ### Single-Component Truncated Support, Measure, and Exponential Family -/

/-- The single-component truncated domain $\{\mathbf{t} \in \mathbb{R}^d : t_1 > 0\}$. -/
def singleTruncSet (d : ℕ) (hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d)) := {t | 0 < t ⟨0, hd⟩}
@[simp] theorem mem_singleTruncSet_iff {d : ℕ} (hd : 1 ≤ d) {t : EuclideanSpace ℝ (Fin d)} :
    t ∈ singleTruncSet d hd ↔ 0 < t ⟨0, hd⟩ := Iff.rfl
theorem isOpen_singleTruncSet (d : ℕ) (hd : 1 ≤ d) : IsOpen (singleTruncSet d hd) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (⟨0, hd⟩ : Fin d))
theorem measurableSet_singleTruncSet (d : ℕ) (hd : 1 ≤ d) :
    MeasurableSet (singleTruncSet d hd) := (isOpen_singleTruncSet d hd).measurableSet
theorem nonempty_singleTruncSet (d : ℕ) (hd : 1 ≤ d) : (singleTruncSet d hd).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), by simp [mem_singleTruncSet_iff]⟩
/-- Lebesgue measure on $\mathbb{R}^d$ restricted to $\{t_1 > 0\}$. -/
noncomputable def singleTruncLebesgue (d : ℕ) (hd : 1 ≤ d) :
    Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (singleTruncSet d hd)
theorem singleTruncLebesgue_def (d : ℕ) (hd : 1 ≤ d) :
    singleTruncLebesgue d hd = volume.restrict (singleTruncSet d hd) := by rw [singleTruncLebesgue]
private theorem neZero_singleTruncLebesgue (d : ℕ) (hd : 1 ≤ d) :
    NeZero (singleTruncLebesgue d hd) := ⟨fun h0 ↦ by
  rw [singleTruncLebesgue_def, Measure.restrict_eq_zero] at h0
  exact (isOpen_singleTruncSet d hd).measure_ne_zero volume (nonempty_singleTruncSet d hd) h0⟩
/-- Laplace transform $L_T(\boldsymbol{\theta}, \boldsymbol{\Theta})$ (`eq_LT_1_truncated_sec5`). -/
noncomputable def singleLaplaceTransform (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : ℝ :=
  ∫ w, Real.exp (natLinearForm d θ M w) ∂(singleTruncLebesgue d hd)
theorem singleLaplaceTransform_def (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    singleLaplaceTransform d hd θ M =
      ∫ w, Real.exp (natLinearForm d θ M w) ∂(singleTruncLebesgue d hd) := by
  rw [singleLaplaceTransform]
/-- Canonical parameter space $\mathcal{D}$ for the single-component truncated normal family. -/
def singleNaturalParamSpace (d : ℕ) (hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | Integrable (fun w ↦ Real.exp (natLinearForm d p.1 p.2 w)) (singleTruncLebesgue d hd)}
@[simp] theorem mem_singleNaturalParamSpace_iff {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ singleNaturalParamSpace d hd ↔
      Integrable (fun w ↦ Real.exp (natLinearForm d p.1 p.2 w)) (singleTruncLebesgue d hd) :=
  Iff.rfl
/-- Strict positivity of `singleLaplaceTransform` on `singleNaturalParamSpace`. -/
theorem singleLaplaceTransform_pos_of_mem {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} (hp : p ∈ singleNaturalParamSpace d hd) :
    0 < singleLaplaceTransform d hd p.1 p.2 := by
  have : NeZero (singleTruncLebesgue d hd) := neZero_singleTruncLebesgue d hd
  rw [singleLaplaceTransform_def]
  refine lt_of_le_of_ne (integral_nonneg fun w ↦ Real.exp_nonneg _) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨w, hw⟩ := ((integral_eq_zero_iff_of_nonneg (fun w ↦ Real.exp_nonneg _) hp).mp h0).exists
  exact (Real.exp_pos _).ne' hw
/-- Cumulant-generating function $K_T = \log L_T$. -/
noncomputable def singleCGF (d : ℕ) (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    ℝ := Real.log (singleLaplaceTransform d hd θ M)
theorem singleCGF_def (d : ℕ) (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    singleCGF d hd θ M = Real.log (singleLaplaceTransform d hd θ M) := by rw [singleCGF]
/-- Probability density of the single-component truncated normal family on $\{t_1 > 0\}$. -/
noncomputable def singleNefDensity (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (singleTruncSet d hd).indicator
    (fun w ↦ Real.exp (natLinearForm d θ M w - singleCGF d hd θ M)) t
@[simp] theorem singleNefDensity_of_mem {d : ℕ} (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d))
    (M : SymMat d) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∈ singleTruncSet d hd) :
    singleNefDensity d hd θ M t = Real.exp (natLinearForm d θ M t - singleCGF d hd θ M) := by
  rw [singleNefDensity, indicator_of_mem ht]
@[simp] theorem singleNefDensity_of_notMem {d : ℕ} (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d))
    (M : SymMat d) {t : EuclideanSpace ℝ (Fin d)} (ht : t ∉ singleTruncSet d hd) :
    singleNefDensity d hd θ M t = 0 := by rw [singleNefDensity, indicator_of_notMem ht]
/-- Exponential-family probability measure for the single-component truncated normal family. -/
noncomputable def singleNefMeasure (d : ℕ) (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (singleTruncLebesgue d hd).withDensity (fun t ↦ ENNReal.ofReal (singleNefDensity d hd θ M t))
theorem singleNefMeasure_def (d : ℕ) (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    singleNefMeasure d hd θ M = (singleTruncLebesgue d hd).withDensity
      (fun t ↦ ENNReal.ofReal (singleNefDensity d hd θ M t)) := by rw [singleNefMeasure]

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, `singleNefDensity` is
integrable with respect to `singleTruncLebesgue d hd`. -/
theorem integrable_singleNefDensity {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} (hp : p ∈ singleNaturalParamSpace d hd) :
    Integrable (singleNefDensity d hd p.1 p.2) (singleTruncLebesgue d hd) := by
  have hp' := (mem_singleNaturalParamSpace_iff hd).mp hp
  have hmul : Integrable
      (fun t ↦ Real.exp (natLinearForm d p.1 p.2 t) * (singleLaplaceTransform d hd p.1 p.2)⁻¹)
      (singleTruncLebesgue d hd) :=
    hp'.mul_const _
  rw [singleTruncLebesgue_def] at hmul ⊢
  refine hmul.congr (ae_restrict_of_forall_mem (measurableSet_singleTruncSet d hd) fun t ht ↦ ?_)
  rw [singleNefDensity_of_mem hd p.1 p.2 ht, Real.exp_sub, div_eq_mul_inv, singleCGF_def,
    Real.exp_log (singleLaplaceTransform_pos_of_mem hd hp)]

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, `singleNefDensity`
integrates to $1$ on $\{t_1 > 0\}$. -/
theorem integral_singleNefDensity_eq_one {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} (hp : p ∈ singleNaturalParamSpace d hd) :
    ∫ t, singleNefDensity d hd p.1 p.2 t ∂(singleTruncLebesgue d hd) = 1 := by
  have hpos : 0 < singleLaplaceTransform d hd p.1 p.2 := singleLaplaceTransform_pos_of_mem hd hp
  have heq : ∫ t, singleNefDensity d hd p.1 p.2 t ∂(singleTruncLebesgue d hd) =
      ∫ t, Real.exp (natLinearForm d p.1 p.2 t) * (singleLaplaceTransform d hd p.1 p.2)⁻¹
        ∂(singleTruncLebesgue d hd) := by
    rw [singleTruncLebesgue_def]
    refine setIntegral_congr_fun (measurableSet_singleTruncSet d hd) fun t ht ↦ ?_
    rw [singleNefDensity_of_mem hd p.1 p.2 ht, Real.exp_sub, div_eq_mul_inv, singleCGF_def,
      Real.exp_log hpos]
  rw [heq, integral_mul_const, ← singleLaplaceTransform_def, mul_inv_cancel₀ hpos.ne']

/-- For every $(\boldsymbol{\theta}, \boldsymbol{\Theta}) \in \mathcal{D}$, `singleNefMeasure`
is a probability measure on $\mathbb{R}^d$ supported on $\{t_1 > 0\}$. -/
theorem isProbabilityMeasure_singleNefMeasure {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} (hp : p ∈ singleNaturalParamSpace d hd) :
    IsProbabilityMeasure (singleNefMeasure d hd p.1 p.2) := by
  refine ⟨?_⟩
  rw [singleNefMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_singleNefDensity hd hp)
      (ae_of_all _ fun t ↦ ?_),
    integral_singleNefDensity_eq_one hd hp, ENNReal.ofReal_one]
  by_cases ht : t ∈ singleTruncSet d hd
  · rw [singleNefDensity_of_mem hd p.1 p.2 ht]; exact Real.exp_nonneg _
  · rw [singleNefDensity_of_notMem hd p.1 p.2 ht]; simp

/-! ### Block Decomposition, Schur Complement, and Parameter Strata -/

/-- Canonical index partition `Fin 1 ⊕ Fin (d - 1) ≃ Fin d` separating coordinate `0`. -/
def singleBlockEquiv {d : ℕ} (hd : 1 ≤ d) : Fin 1 ⊕ Fin (d - 1) ≃ Fin d :=
  (finSumFinEquiv (m := 1) (n := d - 1)).trans (finCongr (by omega))
@[simp] theorem singleBlockEquiv_inl {d : ℕ} (hd : 1 ≤ d) (i : Fin 1) :
    singleBlockEquiv hd (Sum.inl i) = ⟨0, hd⟩ := by fin_cases i; ext; simp [singleBlockEquiv]
@[simp] theorem singleBlockEquiv_inr {d : ℕ} (hd : 1 ≤ d) (j : Fin (d - 1)) :
    singleBlockEquiv hd (Sum.inr j) = ⟨j.1 + 1, by omega⟩ := by
  ext; simp [singleBlockEquiv, add_comm]
/-- Top-left $1 \times 1$ block $\Theta_{11}$. -/
def subMat11 {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun i j ↦ (M : Mat d) (singleBlockEquiv hd (Sum.inl i))
    (singleBlockEquiv hd (Sum.inl j))
@[simp] theorem subMat11_apply {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) (i j : Fin 1) :
    subMat11 hd M i j = (M : Matrix (Fin d) (Fin d) ℝ) ⟨0, hd⟩ ⟨0, hd⟩ := by
  rw [subMat11, Matrix.of_apply, singleBlockEquiv_inl, singleBlockEquiv_inl]
/-- Top-right $1 \times (d - 1)$ block $\boldsymbol{\Theta}_{12}$. -/
def subMat12 {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) : Matrix (Fin 1) (Fin (d - 1)) ℝ :=
  Matrix.of fun i j ↦ (M : Mat d) (singleBlockEquiv hd (Sum.inl i))
    (singleBlockEquiv hd (Sum.inr j))
@[simp] theorem subMat12_apply {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) (i : Fin 1) (j : Fin (d - 1)) :
    subMat12 hd M i j =
      (M : Matrix (Fin d) (Fin d) ℝ) ⟨0, hd⟩ (singleBlockEquiv hd (Sum.inr j)) := by
  rw [subMat12, Matrix.of_apply, singleBlockEquiv_inl]
/-- Bottom-right $(d - 1) \times (d - 1)$ block $\boldsymbol{\Theta}_{22}$. -/
def subMat22 {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
  Matrix.of fun i j ↦ (M : Mat d) (singleBlockEquiv hd (Sum.inr i))
    (singleBlockEquiv hd (Sum.inr j))
@[simp] theorem subMat22_apply {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) (i j : Fin (d - 1)) :
    subMat22 hd M i j = (M : Matrix (Fin d) (Fin d) ℝ)
      (singleBlockEquiv hd (Sum.inr i)) (singleBlockEquiv hd (Sum.inr j)) := by
  rw [subMat22, Matrix.of_apply]
theorem subMat22_isSymm {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) : (subMat22 hd M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply,
    subMat22_apply]; exact isSymm_apply (symMat_isSymm M) _ _
/-- Conditional linear parameter $\theta_{1\cdot 2}$ (`eq_conditional_thetas`). -/
noncomputable def condTheta1 (d : ℕ) (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    ℝ := θ ⟨0, hd⟩ -
  ((subMat12 hd M) *ᵥ ((subMat22 hd M)⁻¹ *ᵥ fun j ↦ θ (singleBlockEquiv hd (Sum.inr j)))) 0
theorem condTheta1_def (d : ℕ) (hd : 1 ≤ d) (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) :
    condTheta1 d hd θ M = θ ⟨0, hd⟩ - ((subMat12 hd M) *ᵥ
      ((subMat22 hd M)⁻¹ *ᵥ fun j ↦ θ (singleBlockEquiv hd (Sum.inr j)))) 0 := by rw [condTheta1]
/-- Conditional quadratic parameter (Schur complement) $\Theta_{11\cdot 2}$. -/
noncomputable def condMat11 (d : ℕ) (hd : 1 ≤ d) (M : SymMat d) : ℝ :=
  Matrix.schurComplement (subMat11 hd M) (subMat12 hd M) (subMat22 hd M) 0 0
theorem condMat11_def (d : ℕ) (hd : 1 ≤ d) (M : SymMat d) :
    condMat11 d hd M = Matrix.schurComplement (subMat11 hd M) (subMat12 hd M) (subMat22 hd M) 0 0 :=
  by rw [condMat11]
/-- Boundary stratum $\mathcal{D}_0$ (`eq_D_0_space`). -/
def singleOmegaZero (d : ℕ) (hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | condTheta1 d hd p.1 p.2 < 0 ∧ (subMat22 hd p.2).PosDef ∧ condMat11 d hd p.2 = 0}
@[simp] theorem mem_singleOmegaZero_iff {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ singleOmegaZero d hd ↔
      condTheta1 d hd p.1 p.2 < 0 ∧ (subMat22 hd p.2).PosDef ∧ condMat11 d hd p.2 = 0 := Iff.rfl
/-- Full-rank stratum $\mathcal{D}_1 = \mathbb{R}^d \times \mathcal{S}_d^{d \times d}$. -/
def singleOmegaFull (d : ℕ) (_hd : 1 ≤ d) : Set (EuclideanSpace ℝ (Fin d) × SymMat d) :=
  {p | p.2 ∈ symPosSemidefRank d d}
@[simp] theorem mem_singleOmegaFull_iff {d : ℕ} (hd : 1 ≤ d)
    {p : EuclideanSpace ℝ (Fin d) × SymMat d} :
    p ∈ singleOmegaFull d hd ↔ (p.2 : Matrix (Fin d) (Fin d) ℝ).PosDef :=
  mem_symPosSemidefRank_full_iff
theorem isOpen_singleOmegaFull (d : ℕ) (hd : 1 ≤ d) : IsOpen (singleOmegaFull d hd) := by
  rw [show singleOmegaFull d hd = Prod.snd ⁻¹' {M : SymMat d | (M : Mat d).PosDef} by
    ext p; simp [mem_singleOmegaFull_iff]]
  exact (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin d) (𝕜 := ℝ)).preimage continuous_snd
/-- Schur complement characterization of positive definiteness for `M : SymMat d`. -/
theorem posDef_iff_subMat22_posDef_and_condMat11_pos {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) :
    (M : Matrix (Fin d) (Fin d) ℝ).PosDef ↔ (subMat22 hd M).PosDef ∧ 0 < condMat11 d hd M := by
  have hsub : (M : Mat d).PosDef ↔
      ((M : Mat d).submatrix (singleBlockEquiv hd) (singleBlockEquiv hd)).PosDef := by
    refine ⟨fun h ↦ h.submatrix (singleBlockEquiv hd).injective, fun h ↦ ?_⟩
    have hback := h.submatrix (singleBlockEquiv hd).symm.injective
    rwa [show ((M : Mat d).submatrix (singleBlockEquiv hd) (singleBlockEquiv hd)).submatrix
      (singleBlockEquiv hd).symm (singleBlockEquiv hd).symm = (M : Mat d) by ext i j; simp] at hback
  have hblk : (M : Mat d).submatrix (singleBlockEquiv hd) (singleBlockEquiv hd) =
      Matrix.fromBlocks (subMat11 hd M) (subMat12 hd M) (subMat12 hd M)ᴴ (subMat22 hd M) := by
    ext (i | i) (j | j) <;> simp [subMat11, subMat12, subMat22, isSymm_apply (symMat_isSymm M)]
  have h1 : ∀ A : Mat 1, A.PosDef ↔ 0 < A 0 0 := fun A ↦ by
    rw [show A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp, Matrix.posDef_diagonal_iff]; simp
  rw [hsub, hblk, Matrix.fromBlocks_posDef_iff_posDef_schurComplement, h1, condMat11_def]

/-! ### Coordinate Splitting, Spectral Gaussian Integrals, and Proposition 5.1 -/

private noncomputable def singleSplitMeasEquiv {d : ℕ} (hd : 1 ≤ d) : E d ≃ᵐ ℝ × E (d - 1) :=
  ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin ((d - 1) + 1) ↦ ℝ)
      (finCongr (by omega : d = (d - 1) + 1))).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin (d - 1) → ℝ)))
private lemma singleSplitMeasEquiv_fst {d : ℕ} (hd : 1 ≤ d) (w : E d) :
    (singleSplitMeasEquiv hd w).1 = w ⟨0, hd⟩ := congrArg w.ofLp (by ext; simp)
private lemma singleSplitMeasEquiv_snd {d : ℕ} (hd : 1 ≤ d) (w : E d) (j : Fin (d - 1)) :
    (singleSplitMeasEquiv hd w).2 j = w (singleBlockEquiv hd (Sum.inr j)) :=
  congrArg w.ofLp (by ext; simp)
private lemma measurePreserving_singleSplit_restrict {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (singleSplitMeasEquiv hd) (singleTruncLebesgue d hd)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure (E (d - 1)))) := by
  have hvol : MeasurePreserving (singleSplitMeasEquiv hd) volume
      (volume.prod (volume : Measure (E (d - 1)))) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d - 1))).symm).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0).comp
        ((volume_measurePreserving_piCongrLeft (fun _ : Fin ((d - 1) + 1) ↦ ℝ)
          (finCongr (by omega : d = (d - 1) + 1))).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))))
  have hpre : (singleSplitMeasEquiv hd) ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set (E (d - 1)))) =
      singleTruncSet d hd := by
    ext w; simp only [mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true,
      mem_singleTruncSet_iff, singleSplitMeasEquiv_fst]
  have hmp := hvol.restrict_preimage_emb (singleSplitMeasEquiv hd).measurableEmbedding
    (Ioi (0 : ℝ) ×ˢ (univ : Set (E (d - 1))))
  rwa [hpre, ← singleTruncLebesgue_def, ← Measure.restrict_prod_eq_prod_univ] at hmp
private noncomputable def tailVec {d : ℕ} (hd : 1 ≤ d) (v : E d) : E (d - 1) :=
  WithLp.toLp 2 fun j : Fin (d - 1) ↦ v (singleBlockEquiv hd (Sum.inr j))
private noncomputable def crossVec {d : ℕ} (hd : 1 ≤ d) (M : SymMat d) : E (d - 1) :=
  WithLp.toLp 2 fun j : Fin (d - 1) ↦ subMat12 hd M 0 j
private lemma inner_toEuclideanLin_eq_sum' {m : ℕ} (A : Mat m) (u v : E m) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma natLinearForm_split {d : ℕ} (hd : 1 ≤ d) (θ : E d) (M : SymMat d)
    (t₁ : ℝ) (t₂ : E (d - 1)) :
    natLinearForm d θ M ((singleSplitMeasEquiv hd).symm (t₁, t₂)) =
      θ ⟨0, hd⟩ * t₁ - subMat11 hd M 0 0 * t₁ ^ 2 +
        (⟪tailVec hd θ - (2 * t₁) • crossVec hd M, t₂⟫ -
          ⟪t₂, (subMat22 hd M).toEuclideanLin t₂⟫) := by
  set w := (singleSplitMeasEquiv hd).symm (t₁, t₂)
  have hw0 : w ⟨0, hd⟩ = t₁ := by simpa [w] using (singleSplitMeasEquiv_fst hd w).symm
  have hwj : ∀ j, w (singleBlockEquiv hd (Sum.inr j)) = t₂ j := fun j ↦ by
    simpa [w] using (singleSplitMeasEquiv_snd hd w j).symm
  rw [natLinearForm_eq_sum, inner_toEuclideanLin_eq_sum', PiLp.inner_apply]
  have hlin : (∑ i : Fin d, θ i * w i) =
      θ ⟨0, hd⟩ * t₁ + ∑ j, θ (singleBlockEquiv hd (Sum.inr j)) * t₂ j := by
    rw [← Equiv.sum_comp (singleBlockEquiv hd), Fintype.sum_sum_type, Fin.sum_univ_one]
    simp [hw0, hwj]
  have hquad : (∑ i, ∑ j, (M : Mat d) i j * w i * w j) =
      subMat11 hd M 0 0 * t₁ ^ 2 + 2 * t₁ * (∑ j, subMat12 hd M 0 j * t₂ j) +
        ∑ i, ∑ j, subMat22 hd M i j * t₂ i * t₂ j := by
    rw [← Equiv.sum_comp (singleBlockEquiv hd), Fintype.sum_sum_type, Fin.sum_univ_one]
    simp_rw [← Equiv.sum_comp (singleBlockEquiv hd), Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [singleBlockEquiv_inl, hw0, hwj, subMat11_apply, subMat12_apply, subMat22_apply]
    have hcross : (∑ i : Fin (d - 1), (M : Mat d) (singleBlockEquiv hd (Sum.inr i)) ⟨0, hd⟩ *
        t₂ i * t₁) = ∑ j, (M : Mat d) ⟨0, hd⟩ (singleBlockEquiv hd (Sum.inr j)) * t₁ * t₂ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [isSymm_apply (symMat_isSymm M)]; ring
    rw [Finset.sum_add_distrib, hcross, Finset.mul_sum]
    have h2 : (∑ j, (M : Mat d) ⟨0, hd⟩ (singleBlockEquiv hd (Sum.inr j)) * t₁ * t₂ j) +
        (∑ j, (M : Mat d) ⟨0, hd⟩ (singleBlockEquiv hd (Sum.inr j)) * t₁ * t₂ j) =
        ∑ j, 2 * t₁ * ((M : Mat d) ⟨0, hd⟩ (singleBlockEquiv hd (Sum.inr j)) * t₂ j) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [h2, show (M : Mat d) ⟨0, hd⟩ ⟨0, hd⟩ * t₁ * t₁ =
      (M : Mat d) ⟨0, hd⟩ ⟨0, hd⟩ * t₁ ^ 2 by ring]
  have hsub : (∑ j : Fin (d - 1), ⟪(tailVec hd θ - (2 * t₁) • crossVec hd M).ofLp j, t₂.ofLp j⟫) =
      (∑ j, θ (singleBlockEquiv hd (Sum.inr j)) * t₂ j) -
        2 * t₁ * ∑ j, subMat12 hd M 0 j * t₂ j := by
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      tailVec, crossVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, hquad, hsub]; ring
private lemma exp_quad_spectral {m : ℕ} {A : Mat m} (hH : A.IsHermitian) (b : E m) (z : Fin m → ℝ) :
    let U := hH.eigenvectorBasis.repr.symm
    ⟪b, U (WithLp.toLp 2 z)⟫ - ⟪U (WithLp.toLp 2 z), A.toEuclideanLin (U (WithLp.toLp 2 z))⟫ =
      ∑ i : Fin m, (⟪b, hH.eigenvectorBasis i⟫ * z i - hH.eigenvalues i * z i ^ 2) := by
  intro U
  have hU : U (WithLp.toLp 2 z) = ∑ i : Fin m, z i • hH.eigenvectorBasis i := by
    simpa [U] using (hH.eigenvectorBasis.sum_repr (U (WithLp.toLp 2 z))).symm
  have hAU : A.toEuclideanLin (U (WithLp.toLp 2 z)) =
      ∑ i : Fin m, (z i * hH.eigenvalues i) • hH.eigenvectorBasis i := by
    rw [hU, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, show A.toEuclideanLin (hH.eigenvectorBasis i) =
        hH.eigenvalues i • hH.eigenvectorBasis i from
        by ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j, smul_smul]
  have hlin : ⟪b, U (WithLp.toLp 2 z)⟫ = ∑ i, ⟪b, hH.eigenvectorBasis i⟫ * z i := by
    rw [hU, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; ring
  have hq : ⟪U (WithLp.toLp 2 z), A.toEuclideanLin (U (WithLp.toLp 2 z))⟫ =
      ∑ i, hH.eigenvalues i * z i ^ 2 := by
    rw [hAU, hU, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        hH.eigenvectorBasis.orthonormal.1 i]; simp; ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, hH.eigenvectorBasis.orthonormal.2 (Ne.symm hji)]; simp
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
  rw [hlin, hq, ← Finset.sum_sub_distrib]
private lemma spectral_mp {m : ℕ} {A : Mat m} (hH : A.IsHermitian) :
    MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).trans
      hH.eigenvectorBasis.repr.symm.toHomeomorph.toMeasurableEquiv) volume volume :=
  hH.eigenvectorBasis.repr.symm.measurePreserving.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
private lemma integral_exp_quad_posDef {m : ℕ} {A : Mat m} (hA : A.PosDef) (b : E m) :
    Integrable (fun x : E m ↦ Real.exp (⟪b, x⟫ - ⟪x, A.toEuclideanLin x⟫)) volume ∧
    (∫ x : E m, Real.exp (⟪b, x⟫ - ⟪x, A.toEuclideanLin x⟫)) =
      Real.pi ^ ((m : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 4 : ℝ) * ⟪b, A⁻¹.toEuclideanLin b⟫) := by
  classical
  have hH := hA.1; let eU := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).trans
    hH.eigenvectorBasis.repr.symm.toHomeomorph.toMeasurableEquiv
  let c : Fin m → ℝ := fun i ↦ ⟪b, hH.eigenvectorBasis i⟫
  let g : Fin m → ℝ → ℝ := fun i z ↦ Real.exp (c i * z - hH.eigenvalues i * z ^ 2)
  have hmp : MeasurePreserving eU volume volume := spectral_mp hH
  have h1d : ∀ i, Integrable (g i) volume ∧ (∫ z : ℝ, g i z) =
      Real.sqrt (Real.pi / hH.eigenvalues i) * Real.exp (c i ^ 2 / (4 * hH.eigenvalues i)) :=
    fun i ↦ by
      have hlam := hA.eigenvalues_pos i
      have hsq : ∀ z : ℝ, g i z = Real.exp (c i ^ 2 / (4 * hH.eigenvalues i)) *
          Real.exp (-hH.eigenvalues i * (z - c i / (2 * hH.eigenvalues i)) ^ 2) := fun z ↦ by
        dsimp only [g]; rw [← Real.exp_add]; congr 1; field_simp [hlam.ne']; ring
      refine ⟨(((integrable_exp_neg_mul_sq hlam).comp_sub_right _).const_mul _).congr
        (ae_of_all _ fun z ↦ (hsq z).symm), ?_⟩
      rw [integral_congr_ae (ae_of_all _ hsq), integral_const_mul,
        integral_sub_right_eq_self (fun z : ℝ ↦ Real.exp (-hH.eigenvalues i * z ^ 2))
          (c i / (2 * hH.eigenvalues i)), integral_gaussian, mul_comm]
  have hcomp : (fun z : Fin m → ℝ ↦ Real.exp (⟪b, eU z⟫ - ⟪eU z, A.toEuclideanLin (eU z)⟫)) =
      fun z ↦ ∏ i : Fin m, g i (z i) := funext fun z ↦ by
    let U := hH.eigenvectorBasis.repr.symm
    change Real.exp (⟪b, U (WithLp.toLp 2 z)⟫ -
      ⟪U (WithLp.toLp 2 z), A.toEuclideanLin (U (WithLp.toLp 2 z))⟫) = _
    rw [exp_quad_spectral hH b z, Real.exp_sum]
  refine ⟨(hmp.symm.integrable_comp_of_integrable (hcomp ▸
    Integrable.fintype_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) fun i ↦ (h1d i).1)).congr
      (ae_of_all _ fun x ↦ by simp), ?_⟩
  rw [← hmp.integral_comp', hcomp,
    show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
      from rfl, integral_fintype_prod_eq_prod,
    Finset.prod_congr rfl fun i _ ↦ (h1d i).2, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hdet : ∏ i : Fin m, Real.sqrt (Real.pi / hH.eigenvalues i) =
      Real.pi ^ ((m : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by
    have hlam := hA.eigenvalues_pos
    have hpr : (∏ i, (hH.eigenvalues i) ^ (-(1 : ℝ) / 2)) =
        (∏ i, hH.eigenvalues i) ^ (-(1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ ↦ hlam i),
        Real.log_prod (fun i _ ↦ (hlam i).ne'), Finset.sum_mul, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ Real.rpow_def_of_pos (hlam i) _
    rw [Finset.prod_congr rfl fun i _ ↦ show Real.sqrt (Real.pi / hH.eigenvalues i) =
        Real.pi ^ ((1 : ℝ) / 2) * (hH.eigenvalues i) ^ (-(1 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, Real.div_rpow Real.pi_pos.le (hlam i).le, div_eq_mul_inv,
          ← Real.rpow_neg (hlam i).le, show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast (Real.pi ^ _), ← Real.rpow_mul Real.pi_pos.le, hpr,
      ← (by simpa using hH.det_eq_prod_eigenvalues : A.det = ∏ i, hH.eigenvalues i)]; congr 2; ring
  have hqi : (∑ i : Fin m, c i ^ 2 / (4 * hH.eigenvalues i)) =
      (1 / 4 : ℝ) * ⟪b, A⁻¹.toEuclideanLin b⟫ := by
    have hb : b = ∑ i : Fin m, c i • hH.eigenvectorBasis i := by
      simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm] using
        (hH.eigenvectorBasis.sum_repr b).symm
    have hAinv := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    have hev : ∀ i, A⁻¹.toEuclideanLin (hH.eigenvectorBasis i) =
        (hH.eigenvalues i)⁻¹ • hH.eigenvectorBasis i := fun i ↦ by
      have h2 := congrArg A⁻¹.toEuclideanLin (show A.toEuclideanLin (hH.eigenvectorBasis i) =
          hH.eigenvalues i • hH.eigenvectorBasis i from
        by ext j; exact congrFun (hH.mulVec_eigenvectorBasis i) j)
      rw [map_smul, show A⁻¹.toEuclideanLin (A.toEuclideanLin (hH.eigenvectorBasis i)) =
          hH.eigenvectorBasis i by
        ext j; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]] at h2
      have h4 := congrArg ((hH.eigenvalues i)⁻¹ • ·) h2
      rw [smul_smul, inv_mul_cancel₀ (hA.eigenvalues_pos i).ne', one_smul] at h4; exact h4.symm
    rw [show A⁻¹.toEuclideanLin b = ∑ i, (c i * (hH.eigenvalues i)⁻¹) • hH.eigenvectorBasis i by
        conv_lhs => rw [hb]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hev i, smul_smul],
      inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]; dsimp only [c]; ring
  rw [hdet, hqi]
private lemma cond_exponent_identity {d : ℕ} (hd : 1 ≤ d) (θ : E d) (M : SymMat d) (t₁ : ℝ) :
    θ ⟨0, hd⟩ * t₁ - subMat11 hd M 0 0 * t₁ ^ 2 +
        (1 / 4 : ℝ) * ⟪tailVec hd θ - (2 * t₁) • crossVec hd M,
          (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ - (2 * t₁) • crossVec hd M)⟫ =
      -condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁ +
        (1 / 4 : ℝ) * ⟪tailVec hd θ, (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ)⟫ := by
  have hinv := (subMat22_isSymm hd M).inv
  have hsym : ∀ u v : E (d - 1),
      ⟪u, (subMat22 hd M)⁻¹.toEuclideanLin v⟫ = ⟪v, (subMat22 hd M)⁻¹.toEuclideanLin u⟫ :=
    fun u v ↦ by
      rw [inner_toEuclideanLin_eq_sum', inner_toEuclideanLin_eq_sum', Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [isSymm_apply hinv]; ring
  have hqc : ⟪crossVec hd M, (subMat22 hd M)⁻¹.toEuclideanLin (crossVec hd M)⟫ =
      (subMat12 hd M * (subMat22 hd M)⁻¹ * (subMat12 hd M)ᵀ) 0 0 := by
    rw [inner_toEuclideanLin_eq_sum']
    simp only [Matrix.mul_apply, Matrix.transpose_apply, crossVec, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [isSymm_apply hinv]; ring
  have hlc : ⟪crossVec hd M, (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ)⟫ =
      ((subMat12 hd M) *ᵥ
        ((subMat22 hd M)⁻¹ *ᵥ fun j ↦ θ (singleBlockEquiv hd (Sum.inr j)))) 0 := by
    rw [inner_toEuclideanLin_eq_sum']
    simp only [Matrix.mulVec, dotProduct, crossVec, tailVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
    hsym (tailVec hd θ) (crossVec hd M),
    show condMat11 d hd M = subMat11 hd M 0 0 -
      ⟪crossVec hd M, (subMat22 hd M)⁻¹.toEuclideanLin (crossVec hd M)⟫ by
      rw [condMat11_def, Matrix.schurComplement_eq_sub_transpose, Matrix.sub_apply, hqc],
    show condTheta1 d hd θ M = θ ⟨0, hd⟩ -
      ⟪crossVec hd M, (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ)⟫ by
      rw [condTheta1_def, hlc]]
  simp only [conj_trivial]; ring
private lemma inner_split_integral {d : ℕ} (hd : 1 ≤ d) (θ : E d) (M : SymMat d)
    (hM22 : (subMat22 hd M).PosDef) (t₁ : ℝ) :
    Integrable (fun t₂ : E (d - 1) ↦
      Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm (t₁, t₂)))) volume ∧
    (∫ t₂ : E (d - 1), Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm (t₁, t₂)))) =
      (Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) * (subMat22 hd M).det ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 4 : ℝ) * ⟪tailVec hd θ, (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ)⟫)) *
        Real.exp (-condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁) := by
  have hfact : (fun t₂ : E (d - 1) ↦
      Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm (t₁, t₂)))) = fun t₂ ↦
      Real.exp (θ ⟨0, hd⟩ * t₁ - subMat11 hd M 0 0 * t₁ ^ 2) *
        Real.exp (⟪tailVec hd θ - (2 * t₁) • crossVec hd M, t₂⟫ -
          ⟪t₂, (subMat22 hd M).toEuclideanLin t₂⟫) :=
    funext fun t₂ ↦ by simp only [natLinearForm_split, Real.exp_add]
  obtain ⟨hint, heval⟩ := integral_exp_quad_posDef hM22 (tailVec hd θ - (2 * t₁) • crossVec hd M)
  rw [hfact]; refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, heval, ← mul_assoc, mul_comm (Real.exp _), mul_assoc, mul_assoc,
    ← Real.exp_add, cond_exponent_identity hd θ M t₁, Real.exp_add]; ring
private lemma split_integrable_iff_1d {d : ℕ} (hd : 1 ≤ d) (θ : E d) (M : SymMat d)
    (hM22 : (subMat22 hd M).PosDef) :
    Integrable (fun p : ℝ × E (d - 1) ↦
        Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm p)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) ↔
      IntegrableOn (fun t₁ : ℝ ↦
        Real.exp (-condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁)) (Ioi 0) := by
  let C : ℝ := Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) * (subMat22 hd M).det ^ (-(1 : ℝ) / 2) *
    Real.exp ((1 / 4 : ℝ) * ⟪tailVec hd θ, (subMat22 hd M)⁻¹.toEuclideanLin (tailVec hd θ)⟫)
  have hC : 0 < C := by have := hM22.det_pos; positivity
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × E (d - 1) ↦
      Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm p)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (Real.continuous_exp.measurable.comp ((continuous_natLinearForm θ M).measurable.comp
      (singleSplitMeasEquiv hd).symm.measurable)).aestronglyMeasurable
  have hnorm : (fun t₁ ↦ ∫ t₂ : E (d - 1),
      ‖Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm (t₁, t₂)))‖) =
      fun t₁ ↦ C * Real.exp (-condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁) :=
    funext fun t₁ ↦ by
      simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (inner_split_integral hd θ M hM22 t₁).2
  rw [integrable_prod_iff hF_meas, hnorm]
  refine ⟨fun h ↦ (h.2.const_mul C⁻¹).congr (ae_of_all _ fun t₁ ↦ by
      change C⁻¹ * (C * _) = _; rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]),
    fun h ↦ ⟨ae_of_all _ fun t₁ ↦ (inner_split_integral hd θ M hM22 t₁).1, h.const_mul C⟩⟩
/-- Proposition 5.1 integral identity. -/
theorem singleLaplaceTransform_eq_integral_Ioi {d : ℕ} (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (hM22 : (subMat22 hd M).PosDef) :
    singleLaplaceTransform d hd θ M =
      Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) * (subMat22 hd M).det ^ (-(1 : ℝ) / 2) *
        Real.exp ((1 / 4 : ℝ) *
          ⟪WithLp.toLp 2 (fun j : Fin (d - 1) ↦ θ (singleBlockEquiv hd (Sum.inr j))),
            (subMat22 hd M)⁻¹.toEuclideanLin
              (WithLp.toLp 2 (fun j : Fin (d - 1) ↦ θ (singleBlockEquiv hd (Sum.inr j))))⟫) *
        ∫ t₁ in Ioi (0 : ℝ), Real.exp (-condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁) := by
  let F : ℝ × E (d - 1) → ℝ := fun p ↦
    Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm p))
  have hL : singleLaplaceTransform d hd θ M =
      ∫ p, F p ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [singleLaplaceTransform_def, ← (measurePreserving_singleSplit_restrict hd).integral_comp'
      (g := F)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      dsimp only [F]; rw [MeasurableEquiv.symm_apply_apply])
  by_cases h1d : IntegrableOn
      (fun t₁ : ℝ ↦ Real.exp (-condMat11 d hd M * t₁ ^ 2 + condTheta1 d hd θ M * t₁)) (Ioi 0)
  · rw [hL, integral_prod F ((split_integrable_iff_1d hd θ M hM22).mpr h1d)]
    dsimp only [F]; simp_rw [(inner_split_integral hd θ M hM22 _).2]; rw [integral_const_mul]; rfl
  · rw [hL, integral_undef (mt (split_integrable_iff_1d hd θ M hM22).mp h1d),
      integral_undef h1d, mul_zero]
private lemma not_integrableOn_of_one_le {s : Set ℝ} (hs : MeasurableSet s)
    (hinf : volume s = ⊤) {f : ℝ → ℝ} (hge : ∀ x ∈ s, (1 : ℝ) ≤ f x) :
    ¬ IntegrableOn f s volume := fun hint ↦ by
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) s volume :=
    hint.mono' aestronglyMeasurable_const ((ae_restrict_iff' hs).mpr
      (Eventually.of_forall fun x hx ↦ by rw [Real.norm_of_nonneg zero_le_one]; exact hge x hx))
  rw [integrableOn_const_iff] at h1; rcases h1 with h0 | hlt
  · simp at h0
  · exact hlt.ne hinf
private lemma not_integrable_exp_quad_of_not_posDef {m : ℕ} {A : Mat m}
    (hAsymm : A.IsSymm) (hnot : ¬ A.PosDef) (b : E m) :
    ¬ Integrable (fun x : E m ↦ Real.exp (⟪b, x⟫ - ⟪x, A.toEuclideanLin x⟫)) volume := by
  classical
  intro hint; have hH : A.IsHermitian := hAsymm
  obtain ⟨k, hk⟩ : ∃ k : Fin m, hH.eigenvalues k ≤ 0 := by
    by_contra hall; push Not at hall; exact hnot (hH.posDef_iff_eigenvalues_pos.mpr hall)
  let c : Fin m → ℝ := fun i ↦ ⟪b, hH.eigenvectorBasis i⟫
  let g : Fin m → ℝ → ℝ := fun i z ↦ Real.exp (c i * z - hH.eigenvalues i * z ^ 2)
  have hint_pi : Integrable (fun z : Fin m → ℝ ↦ ∏ i : Fin m, g i (z i)) volume :=
    ((spectral_mp hH).integrable_comp_of_integrable hint).congr (ae_of_all _ fun z ↦ by
      let U := hH.eigenvectorBasis.repr.symm
      change Real.exp (⟪b, U (WithLp.toLp 2 z)⟫ -
        ⟪U (WithLp.toLp 2 z), A.toEuclideanLin (U (WithLp.toLp 2 z))⟫) = _
      rw [exp_quad_spectral hH b z, Real.exp_sum])
  have hfin : (∫⁻ z : Fin m → ℝ, ∏ i : Fin m, ENNReal.ofReal (g i (z i)) ∂volume) < ⊤ := by
    have hfin' := hint_pi.hasFiniteIntegral; rw [HasFiniteIntegral] at hfin'
    convert hfin' using 1; exact lintegral_congr fun z ↦ by
      rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun i _ ↦ Real.exp_nonneg _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.exp_nonneg _)]
  have hmg : ∀ i, Measurable (fun x : ℝ ↦ ENNReal.ofReal (g i x)) := fun i ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((continuous_const.mul continuous_id).sub
        (continuous_const.mul (continuous_pow 2))).measurable)
  rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ))
    from rfl, TauCeti.lintegral_fintype_prod_eq_prod _ hmg] at hfin
  have hpos_all : ∀ i, (∫⁻ x : ℝ, ENNReal.ofReal (g i x) ∂volume) ≠ 0 := fun i h0 ↦ by
    rw [lintegral_eq_zero_iff (hmg i)] at h0
    obtain ⟨x, hx⟩ := h0.exists; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hx
  have hk_lt : (∫⁻ x : ℝ, ENNReal.ofReal (g k x) ∂volume) < ⊤ := by
    by_contra htop
    exact hfin.ne (by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), top_unique (not_lt.mp htop),
        ENNReal.top_mul]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hpos_all i)
  have hk_int : Integrable (g k) volume :=
    ⟨(Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable, by
      rw [HasFiniteIntegral]; convert hk_lt using 1
      exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (Real.exp_nonneg _)⟩
  rcases le_or_gt 0 (c k) with hc | hc
  · exact not_integrableOn_of_one_le measurableSet_Ioi (by simp)
      (fun x hx ↦ Real.one_le_exp (by nlinarith [mem_Ioi.mp hx, sq_nonneg x])) hk_int.integrableOn
  · exact not_integrableOn_of_one_le measurableSet_Iio (by simp)
      (fun x hx ↦ Real.one_le_exp (by nlinarith [mem_Iio.mp hx, sq_nonneg x])) hk_int.integrableOn
private lemma integrableOn_Ioi_exp_neg_quad_iff (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t ^ 2 + b * t)) (Ioi 0) ↔
      0 < a ∨ (a = 0 ∧ b < 0) := by
  constructor
  · intro hint; rcases lt_trichotomy a 0 with ha | rfl | ha
    · exfalso; let M : ℝ := max 1 (|b| / (-a)); have hM1 : 1 ≤ M := le_max_left _ _
      exact not_integrableOn_of_one_le measurableSet_Ioi (by simp) (fun t ht ↦ by
        have htM : M < t := mem_Ioi.mp ht
        have hba : |b| ≤ t * (-a) :=
          (div_le_iff₀ (neg_pos.mpr ha)).mp ((le_max_right 1 (|b| / (-a))).trans htM.le)
        rw [show -a * t ^ 2 + b * t = t * ((-a) * t + b) by ring]
        exact Real.one_le_exp (mul_nonneg (by linarith) (by linarith [neg_le_abs b])))
        (hint.mono_set fun t ht ↦ mem_Ioi.mpr (by linarith [mem_Ioi.mp ht]))
    · right; refine ⟨rfl, ?_⟩; by_contra hnb; push Not at hnb
      exact not_integrableOn_of_one_le measurableSet_Ioi (by simp)
        (fun t ht ↦ Real.one_le_exp (by nlinarith [mem_Ioi.mp ht])) hint
    · exact Or.inl ha
  · rintro (ha | ⟨rfl, hb⟩)
    · refine (((integrable_exp_neg_mul_sq ha).comp_sub_right (b / (2 * a))).const_mul
        (Real.exp (b ^ 2 / (4 * a)))).integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only; rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
    · simpa using integrableOn_Ioi_exp_mul hb
/-- Proposition 5.1: $\mathcal{D} = \mathcal{D}_0 \cup \mathcal{D}_1$
for all $d \ge 1$. -/
theorem singleNaturalParamSpace_eq (d : ℕ) (hd : 1 ≤ d) :
    singleNaturalParamSpace d hd = singleOmegaZero d hd ∪ singleOmegaFull d hd := by
  ext ⟨θ, M⟩
  simp only [mem_singleNaturalParamSpace_iff, mem_union, mem_singleOmegaZero_iff,
    mem_singleOmegaFull_iff]
  let F : ℝ × E (d - 1) → ℝ := fun p ↦
    Real.exp (natLinearForm d θ M ((singleSplitMeasEquiv hd).symm p))
  have hmp := measurePreserving_singleSplit_restrict hd
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (Real.continuous_exp.measurable.comp ((continuous_natLinearForm θ M).measurable.comp
      (singleSplitMeasEquiv hd).symm.measurable)).aestronglyMeasurable
  rw [show Integrable (fun w ↦ Real.exp (natLinearForm d θ M w)) (singleTruncLebesgue d hd) ↔
      Integrable F ((volume.restrict (Ioi (0 : ℝ))).prod volume) from
    ⟨fun h ↦ hmp.symm.integrable_comp_of_integrable h,
      fun h ↦ (hmp.integrable_comp_of_integrable h).congr (ae_of_all _ fun w ↦ by simp [F])⟩]
  constructor
  · intro hF
    have hM22 : (subMat22 hd M).PosDef := by
      by_contra hnot
      have : NeZero (volume.restrict (Ioi (0 : ℝ))) := ⟨fun h0 ↦ by
        rw [Measure.restrict_eq_zero] at h0
        exact isOpen_Ioi.measure_ne_zero volume nonempty_Ioi h0⟩
      obtain ⟨t₁, ht₁⟩ := ((integrable_prod_iff hF_meas).mp hF).1.exists
      apply not_integrable_exp_quad_of_not_posDef (subMat22_isSymm hd M) hnot
        (tailVec hd θ - (2 * t₁) • crossVec hd M)
      rw [show (fun t₂ ↦ F (t₁, t₂)) = fun t₂ ↦
          Real.exp (θ ⟨0, hd⟩ * t₁ - subMat11 hd M 0 0 * t₁ ^ 2) *
            Real.exp (⟪tailVec hd θ - (2 * t₁) • crossVec hd M, t₂⟫ -
              ⟪t₂, (subMat22 hd M).toEuclideanLin t₂⟫) from
        funext fun t₂ ↦ by simp only [F, natLinearForm_split, Real.exp_add]] at ht₁
      exact (ht₁.const_mul (Real.exp (θ ⟨0, hd⟩ * t₁ - subMat11 hd M 0 0 * t₁ ^ 2))⁻¹).congr
        (ae_of_all _ fun t₂ ↦ by simp)
    rcases (integrableOn_Ioi_exp_neg_quad_iff _ _).mp
        ((split_integrable_iff_1d hd θ M hM22).mp hF) with hpos | ⟨h0, hlt⟩
    · exact Or.inr ((posDef_iff_subMat22_posDef_and_condMat11_pos hd M).mpr ⟨hM22, hpos⟩)
    · exact Or.inl ⟨hlt, hM22, h0⟩
  · rintro (⟨hlt, hM22, h0⟩ | hpd)
    · exact (split_integrable_iff_1d hd θ M hM22).mpr
        ((integrableOn_Ioi_exp_neg_quad_iff _ _).mpr (Or.inr ⟨h0, hlt⟩))
    · obtain ⟨hM22, hpos⟩ := (posDef_iff_subMat22_posDef_and_condMat11_pos hd M).mp hpd
      exact (split_integrable_iff_1d hd θ M hM22).mpr
        ((integrableOn_Ioi_exp_neg_quad_iff _ _).mpr (Or.inl hpos))
theorem singleOmegaFull_subset_singleNaturalParamSpace (d : ℕ) (hd : 1 ≤ d) :
    singleOmegaFull d hd ⊆ singleNaturalParamSpace d hd := by
  rw [singleNaturalParamSpace_eq]; exact subset_union_right

/-! ### Fullness, Canonical Exponential-Family Bridge, and Minimality -/

/-- Fullness of the single-component truncated parameter space:
$\mathrm{aff}(\mathcal{D}) = \mathbb{R}^d \times \mathcal{S}^{d \times d}$. -/
theorem affineSpan_singleNaturalParamSpace_eq_top (d : ℕ) (hd : 1 ≤ d) :
    affineSpan ℝ (singleNaturalParamSpace d hd) = ⊤ := by
  let p0 : E d × SymMat d := (0, mkSymMat 1 Matrix.isSymm_one)
  have hp0 : p0 ∈ singleOmegaFull d hd :=
    (mem_singleOmegaFull_iff hd).mpr (by rw [coe_mkSymMat]; exact Matrix.PosDef.one)
  have hp0_mem := subset_affineSpan ℝ _ (singleOmegaFull_subset_singleNaturalParamSpace d hd hp0)
  rw [eq_top_iff]; intro q _
  have hcont : Continuous (fun t : ℝ ↦ p0 + t • (q - p0)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk
      (Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((hcont.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa using (isOpen_singleOmegaFull d hd).mem_nhds hp0))
  have ht_mem : p0 + (r / 2) • (q - p0) ∈ singleNaturalParamSpace d hd :=
    singleOmegaFull_subset_singleNaturalParamSpace d hd (hr_ball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (half_pos hr_pos).le]
      exact half_lt_self hr_pos))
  have hdir : (r / 2) • (q - p0) ∈ (affineSpan ℝ (singleNaturalParamSpace d hd)).direction := by
    simpa [vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ht_mem) hp0_mem
  have hq_dir : q - p0 ∈ (affineSpan ℝ (singleNaturalParamSpace d hd)).direction := by
    have h2 := Submodule.smul_mem _ (r / 2)⁻¹ hdir
    rwa [smul_smul, inv_mul_cancel₀ (half_pos hr_pos).ne', one_smul] at h2
  simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hq_dir hp0_mem
/-- Equivalence indexing the $d + d(d+1)/2$ sufficient statistics by `Fin`. -/
noncomputable def singleStatIdxEquiv (d : ℕ) :
    (Fin d ⊕ UpperTriIdx d) ≃ Fin (Fintype.card (Fin d ⊕ UpperTriIdx d)) :=
  Fintype.equivFin (Fin d ⊕ UpperTriIdx d)
/-- Sufficient-statistic map into `Fin q → ℝ` for the canonical exponential-family interface. -/
noncomputable def singleTruncStat (d : ℕ) (t : EuclideanSpace ℝ (Fin d))
    (k : Fin (Fintype.card (Fin d ⊕ UpperTriIdx d))) : ℝ :=
  sufficientStat d t ((singleStatIdxEquiv d).symm k)
theorem measurable_singleTruncStat (d : ℕ) : Measurable (singleTruncStat d) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  cases h : (singleStatIdxEquiv d).symm k with
  | inl i =>
    simpa [singleTruncStat, h] using (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable
  | inr p =>
    rw [show (fun t : E d ↦ singleTruncStat d t k) = fun t ↦ t p.1.1 * t p.1.2 from
      funext fun t ↦ by simp [singleTruncStat, h]]
    exact ((PiLp.continuous_apply 2 _ p.1.1).mul (PiLp.continuous_apply 2 _ p.1.2)).measurable
/-- Canonical bijection from $(\boldsymbol{\theta}, \boldsymbol{\Theta})$ to dual
exponential-family parameters $\boldsymbol{\eta} \in \mathbb{R}^q$. -/
noncomputable def singleDualParamOfNat (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × SymMat d)
    (k : Fin (Fintype.card (Fin d ⊕ UpperTriIdx d))) : ℝ :=
  match (singleStatIdxEquiv d).symm k with
  | Sum.inl i => p.1 i
  | Sum.inr q =>
    if q.1.1 = q.1.2 then -(p.2 : Mat d) q.1.1 q.1.2 else -2 * (p.2 : Mat d) q.1.1 q.1.2
private noncomputable def natOfDualMat (d : ℕ)
    (η : Fin (Fintype.card (Fin d ⊕ UpperTriIdx d)) → ℝ) : SymMat d :=
  let A : Mat d := Matrix.of fun i j ↦
    if h : i = j then -η (singleStatIdxEquiv d (Sum.inr ⟨(i, j), le_of_eq h⟩))
    else if hij : i ≤ j then -(η (singleStatIdxEquiv d (Sum.inr ⟨(i, j), hij⟩)) / 2)
    else -(η (singleStatIdxEquiv d (Sum.inr ⟨(j, i), le_of_not_ge hij⟩)) / 2)
  mkSymMat A (show A.IsSymm by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, A]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hle : i ≤ j
      · simp [hij, Ne.symm hij, hle, not_le.mpr (lt_of_le_of_ne hle hij)]
      · simp [hij, Ne.symm hij, hle, le_of_not_ge hle])
private lemma coe_natOfDualMat (d : ℕ) (η : Fin (Fintype.card (Fin d ⊕ UpperTriIdx d)) → ℝ)
    (i j : Fin d) :
    (natOfDualMat d η : Mat d) i j =
      if h : i = j then -η (singleStatIdxEquiv d (Sum.inr ⟨(i, j), le_of_eq h⟩))
      else if hij : i ≤ j then -(η (singleStatIdxEquiv d (Sum.inr ⟨(i, j), hij⟩)) / 2)
      else -(η (singleStatIdxEquiv d (Sum.inr ⟨(j, i), le_of_not_ge hij⟩)) / 2) := by
  dsimp only [natOfDualMat]; rw [coe_mkSymMat, Matrix.of_apply]
/-- The natural-parameter exponent equals the canonical exponential-family inner product. -/
theorem sum_singleDualParamOfNat_mul_stat (d : ℕ) (p : EuclideanSpace ℝ (Fin d) × SymMat d)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∑ k, singleDualParamOfNat d p k * singleTruncStat d w k) = natLinearForm d p.1 p.2 w := by
  rw [← Equiv.sum_comp (singleStatIdxEquiv d), Fintype.sum_sum_type, natLinearForm_eq_sum]
  simp only [singleDualParamOfNat, singleTruncStat, Equiv.symm_apply_apply,
    sufficientStat_inl, sufficientStat_inr]
  have hquad : (∑ q : UpperTriIdx d,
      (if q.1.1 = q.1.2 then -(p.2 : Mat d) q.1.1 q.1.2
        else -2 * (p.2 : Mat d) q.1.1 q.1.2) * (w q.1.1 * w q.1.2)) =
      -(∑ i, ∑ j, (p.2 : Mat d) i j * w i * w j) := by
    let f : Fin d × Fin d → UpperTriIdx d := fun q ↦
      if h : q.1 ≤ q.2 then ⟨(q.1, q.2), h⟩ else ⟨(q.2, q.1), le_of_not_ge h⟩
    rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    by_cases heq : a = b
    · subst heq
      have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, a), le_rfl⟩) =
          {(a, a)} := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, f]; split_ifs <;> simp [and_comm]
      rw [hfib, Finset.sum_singleton]; simp; ring
    · have hfib : (Finset.univ.filter fun q : Fin d × Fin d ↦ f q = ⟨(a, b), hab⟩) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, f]
        split_ifs with huv <;> simp only [Subtype.mk.injEq, Prod.mk.injEq]
        · refine ⟨Or.inl, ?_⟩; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨rfl, rfl⟩
          · exact False.elim (heq (le_antisymm hab huv))
        · refine ⟨fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩, ?_⟩; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact False.elim (huv hab)
          · exact ⟨rfl, rfl⟩
      rw [hfib, Finset.sum_pair (fun h ↦ heq (Prod.mk.inj h).1),
        isSymm_apply (symMat_isSymm p.2) a b]; simp only [heq, ↓reduceIte]; ring
  rw [hquad]; ring
private lemma bijective_singleDualParamOfNat (d : ℕ) :
    Function.Bijective (singleDualParamOfNat d) := by
  let inv : (Fin (Fintype.card (Fin d ⊕ UpperTriIdx d)) → ℝ) → E d × SymMat d := fun η ↦
    (WithLp.toLp 2 fun i ↦ η (singleStatIdxEquiv d (Sum.inl i)), natOfDualMat d η)
  refine ⟨Function.LeftInverse.injective (g := inv) fun ⟨θ, M⟩ ↦ ?_,
    Function.RightInverse.surjective (g := inv) fun η ↦ ?_⟩
  · refine Prod.ext (by ext i; simp [inv, singleDualParamOfNat]) (Subtype.ext (by
      ext i j; rw [show (inv (singleDualParamOfNat d (θ, M))).2 =
        natOfDualMat d (singleDualParamOfNat d (θ, M)) from rfl, coe_natOfDualMat]
      by_cases hij : i = j
      · subst hij; simp [singleDualParamOfNat]
      · by_cases hle : i ≤ j
        · simp only [hij, hle, ↓reduceDIte, singleDualParamOfNat, Equiv.symm_apply_apply,
            ↓reduceIte]; ring
        · simp only [hij, hle, ↓reduceDIte, singleDualParamOfNat, Equiv.symm_apply_apply,
            Ne.symm hij, ↓reduceIte]; rw [isSymm_apply (symMat_isSymm M) i j]; ring))
  · ext k; rw [singleDualParamOfNat]
    cases hs : (singleStatIdxEquiv d).symm k with
    | inl i =>
      simp [inv, show singleStatIdxEquiv d (Sum.inl i) = k by rw [← hs, Equiv.apply_symm_apply]]
    | inr q =>
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have hk : singleStatIdxEquiv d (Sum.inr ⟨(a, b), hab⟩) = k := by
        rw [← hs, Equiv.apply_symm_apply]
      dsimp only; rw [show (inv η).2 = natOfDualMat d η from rfl, coe_natOfDualMat]
      by_cases h : a = b
      · subst h; simp only [↓reduceIte, ↓reduceDIte, hk, neg_neg]
      · simp only [h, ↓reduceIte, ↓reduceDIte, hab, hk]; ring
/-- Exact correspondence between `singleNaturalParamSpace d hd` and
`ProbabilityTheory.naturalParamDomain` from `PaperLib.Statistics.ExponentialFamily.Basic`. -/
theorem singleDualParamOfNat_image_eq_naturalParamDomain (d : ℕ) (hd : 1 ≤ d) :
    singleDualParamOfNat d '' singleNaturalParamSpace d hd =
      naturalParamDomain (singleTruncLebesgue d hd) (fun _ ↦ 1) (singleTruncStat d) := by
  ext η; obtain ⟨p, rfl⟩ := (bijective_singleDualParamOfNat d).2 η
  rw [(bijective_singleDualParamOfNat d).1.mem_set_image, mem_singleNaturalParamSpace_iff,
    mem_naturalParamDomain_iff]
  have hfun : expFamilyIntegrand (fun _ ↦ (1 : ℝ)) (singleTruncStat d)
      (singleDualParamOfNat d p) = fun w ↦ Real.exp (natLinearForm d p.1 p.2 w) :=
    funext fun w ↦ by rw [expFamilyIntegrand_apply, one_mul, sum_singleDualParamOfNat_mul_stat]
  rw [hfun]; refine ⟨fun hint ↦ ⟨hint, ?_⟩, fun h ↦ h.1⟩
  rw [partitionFn_apply, hfun, ← singleLaplaceTransform_def]
  exact singleLaplaceTransform_pos_of_mem hd hint
/-- Affine non-degeneracy of `natLinearForm` on `singleTruncSet d hd`. -/
theorem natLinearForm_ae_const_iff_singleTrunc {d : ℕ} (hd : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) (M : SymMat d) (c : ℝ) :
    (∀ᵐ w ∂(singleTruncLebesgue d hd), natLinearForm d θ M w = c) ↔
      θ = 0 ∧ M = 0 ∧ c = 0 := by
  constructor
  · intro hae
    have heq_open : ∀ w ∈ singleTruncSet d hd, natLinearForm d θ M w = c := fun w hw ↦ by
      by_contra hne
      have hopen : IsOpen ({w | natLinearForm d θ M w ≠ c} ∩ singleTruncSet d hd) :=
        (isOpen_ne_fun (continuous_natLinearForm θ M) continuous_const).inter
          (isOpen_singleTruncSet d hd)
      have hzero : singleTruncLebesgue d hd {w | natLinearForm d θ M w ≠ c} = 0 := by
        simpa [ae_iff] using hae
      rw [singleTruncLebesgue_def, Measure.restrict_apply' (measurableSet_singleTruncSet d hd)]
        at hzero
      exact (hopen.measure_pos volume ⟨w, hne, hw⟩).ne' hzero
    let w0 : E d := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let e : Fin d → E d := fun i ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ))
    have hadd_c : ∀ v : E d, 0 ≤ v ⟨0, hd⟩ → natLinearForm d θ M (w0 + v) = c := fun v hv ↦
      heq_open _ (by rw [mem_singleTruncSet_iff]; simp only [PiLp.add_apply, w0]; linarith)
    have he_nn : ∀ i : Fin d, 0 ≤ e i ⟨0, hd⟩ := fun i ↦ by
      change 0 ≤ Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) ⟨0, hd⟩
      by_cases h : (⟨0, hd⟩ : Fin d) = i <;> simp [h]
    have hw0 : natLinearForm d θ M w0 = c := heq_open w0 (by rw [mem_singleTruncSet_iff]; simp [w0])
    have hM0 : M = 0 := by
      have hquad : ∀ u v : E d, natLinearForm d θ M (u + v) - natLinearForm d θ M u -
          natLinearForm d θ M v + natLinearForm d θ M 0 =
          -(2 * ⟪u, (M : Mat d).toEuclideanLin v⟫) := fun u v ↦ by
        have hsym : ⟪v, (M : Mat d).toEuclideanLin u⟫ = ⟪u, (M : Mat d).toEuclideanLin v⟫ := by
          rw [inner_toEuclideanLin_eq_sum', inner_toEuclideanLin_eq_sum', Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [isSymm_apply (symMat_isSymm M)]; ring
        rw [natLinearForm_def, natLinearForm_def, natLinearForm_def, natLinearForm_def]
        simp only [map_add, inner_add_right, inner_add_left, inner_zero_right, map_zero,
          sub_zero, hsym]; ring
      apply Subtype.ext; ext i j
      have h1 : natLinearForm d θ M (w0 + e i + e j) = c := by
        rw [add_assoc]
        exact hadd_c (e i + e j) (by simp only [PiLp.add_apply]; linarith [he_nn i, he_nn j])
      have h2 := hadd_c (e i) (he_nn i); have h3 := hadd_c (e j) (he_nn j)
      have hA := hquad (w0 + e i) (e j); have hB := hquad w0 (e j)
      rw [inner_add_left] at hA
      have hinner_ij : ⟪e i, (M : Mat d).toEuclideanLin (e j)⟫ = (M : Mat d) i j := by
        rw [inner_toEuclideanLin_eq_sum', Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j] <;> simp +contextual [e]
        · exact fun a _ hai ↦ Finset.sum_eq_zero fun b _ ↦ by simp [e, Pi.single_eq_of_ne hai]
        · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
      change (M : Mat d) i j = 0; linarith
    subst hM0
    have hθ0 : θ = 0 := by
      ext i; have h1 := hadd_c (e i) (he_nn i); have h2 := hw0
      rw [natLinearForm_def] at h1 h2
      simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, inner_zero_right,
        sub_zero, inner_add_right] at h1 h2
      have hi : ⟪θ, e i⟫ = θ i := by
        rw [PiLp.inner_apply, Finset.sum_eq_single i] <;> simp +contextual [e]
      simp only [PiLp.zero_apply]; linarith
    subst hθ0
    rw [natLinearForm_def] at hw0; simp only [inner_zero_left, ZeroMemClass.coe_zero, map_zero,
      LinearMap.zero_apply, inner_zero_right, sub_zero] at hw0
    exact ⟨rfl, rfl, hw0.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ae_of_all _ fun w ↦ by rw [natLinearForm_def]; simp
/-- Minimality of the single-component truncated multivariate normal exponential family via
`PaperLib.Statistics.ExponentialFamily.Basic`. -/
theorem isMinimalExpFamily_singleTrunc (d : ℕ) (hd : 1 ≤ d) :
    IsMinimalExpFamily (singleTruncLebesgue d hd) (fun _ ↦ 1) (singleTruncStat d)
      (naturalParamDomain (singleTruncLebesgue d hd) (fun _ ↦ 1) (singleTruncStat d)) := by
  intro η _ y ⟨c, hae⟩
  have hpdf_meas : Measurable (fun w ↦ ENNReal.ofReal
      (expFamilyPDFReal (singleTruncLebesgue d hd) (fun _ ↦ 1) (singleTruncStat d) η w)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_expFamilyPDFReal _ measurable_const (measurable_singleTruncStat d) η)
  rw [expFamilyMeasure_def, ae_withDensity_iff hpdf_meas] at hae
  obtain ⟨⟨θ, M⟩, hpy⟩ := (bijective_singleDualParamOfNat d).2 y
  have hae_nat : ∀ᵐ w ∂(singleTruncLebesgue d hd), natLinearForm d θ M w = c :=
    hae.mono fun w hw ↦ by
      rw [← sum_singleDualParamOfNat_mul_stat d (θ, M) w, hpy]
      have hpos : 0 < expFamilyPDFReal (singleTruncLebesgue d hd)
          (fun _ ↦ 1) (singleTruncStat d) η w := by
        rw [expFamilyPDFReal_apply, one_mul]; exact Real.exp_pos _
      exact hw (ENNReal.ofReal_pos.mpr hpos).ne'
  obtain ⟨rfl, rfl, _⟩ := (natLinearForm_ae_const_iff_singleTrunc hd θ M c).mp hae_nat
  rw [← hpy]; ext k; dsimp only [singleDualParamOfNat]
  cases (singleStatIdxEquiv d).symm k <;> simp

end Papers.arxiv_2303_10287
