module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vudtiwat Ngampruetikorn, David J. Schwab,
   "Generalized Information Bottleneck for Gaussian Variables", arXiv:2303.17762 (v1),
   https://arxiv.org/abs/2303.17762v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.Renyi.Divergence
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.LinearAlgebra.Matrix.BlockCholesky
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Generalized Information Bottleneck for Gaussian Variables

This module defines the mathematical objects of Ngampruetikorn and Schwab (`arXiv:2303.17762v1`,
Sections 1–5 and Appendices A–B) on canonical `Mathlib` and `PaperLib` carriers:

1. **Divergence-based mutual dependence measures**: Rényi $q$-information
   $I_q(X; Y) = \mathcal{R}_q(P_{XY} \parallel P_X \otimes P_Y)$ (`renyiInfo`) and
   $\tfrac{1}{2}$-normalized Jeffreys divergence and information
   $J(X; Y) = \mathrm{D}_{\mathrm{J}}(P_{XY} \parallel P_X \otimes P_Y)$
   (`paperJeffreysDiv`, `jeffreysInfo`).
2. **Joint Gaussian block covariance structure**: block-diagonal independent covariance
   $\bar{\Sigma} = \mathrm{diag}(\Sigma_X, \Sigma_Y)$ (`indepBlockCov`), Schur complement
   conditional covariance $\Sigma_{X|Y} = \Sigma_X - \Sigma_{XY} \Sigma_Y^{-1} \Sigma_{YX}$
   (`condCov`), normalized regression matrix $\Sigma_{X|Y} \Sigma_X^{-1}$ (`normRegMatrix`),
   positive-definiteness preservation, and block determinant identities.
3. **Noisy linear Gaussian encoder and IB objectives**: encoder output covariance
   $\Sigma_T = I + A \Sigma_X A^\top$ (`encoderOutputCov`), conditional output covariance
   $\Sigma_{T|Y} = I + A \Sigma_{X|Y} A^\top$ (`encoderCondCov`), Rényi IB Lagrangian
   $\mathcal{L}_q(A; \beta)$ (`renyiIBLoss`), and Jeffreys IB Lagrangian
   $\mathcal{L}_{\mathrm{J}}(A; \beta)$ (`jeffreysIBLoss`).
4. **Mode-wise analytical functions**: Rényi mode gain function $g_q(u, \lambda)$ (`renyiModeGain`),
   critical tradeoff parameter $\beta_c(\lambda) = (1 - \lambda)^{-1}$ (`criticalBeta`),
   equivalent Rényi cubic polynomial (`renyiCubicPoly`), and Jeffreys optimal mode weight
   $u_{\mathrm{J}}(\beta, \lambda) = (\sqrt{\beta(1 - \lambda)} - 1)/\lambda$ (`jeffreysOptWeight`).

## Main declarations

* `Papers.arxiv_2303_17762.renyiInfo`, `Papers.arxiv_2303_17762.toRealRenyiInfo`,
  `Papers.arxiv_2303_17762.paperJeffreysDiv`, `Papers.arxiv_2303_17762.jeffreysInfo`,
  `Papers.arxiv_2303_17762.toRealJeffreysInfo`: Rényi $q$-information and Jeffreys information.
* `Papers.arxiv_2303_17762.indepBlockCov`, `Papers.arxiv_2303_17762.condCov`,
  `Papers.arxiv_2303_17762.normRegMatrix`, `Papers.arxiv_2303_17762.posDef_condCov`,
  `Papers.arxiv_2303_17762.det_fromBlocks_eq_mul_condCov`,
  `Papers.arxiv_2303_17762.det_indepBlockCov`: Gaussian block covariance and Schur complement API.
* `Papers.arxiv_2303_17762.encoderOutputCov`, `Papers.arxiv_2303_17762.encoderCondCov`,
  `Papers.arxiv_2303_17762.renyiIBLoss`, `Papers.arxiv_2303_17762.jeffreysIBLoss`:
  linear Gaussian encoder covariances and generalized IB objective functionals.
* `Papers.arxiv_2303_17762.renyiModeGain`, `Papers.arxiv_2303_17762.criticalBeta`,
  `Papers.arxiv_2303_17762.renyiCubicPoly`, `Papers.arxiv_2303_17762.jeffreysOptWeight`:
  mode-wise analytical functions for Rényi and Jeffreys Gaussian IB.

## Source correspondence

* `main.tex`:
  - `\label{eq:ib_loss}`, `\label{eq:J_IB_loss}`:
    `renyiIBLoss`, `jeffreysIBLoss`.
  - `\label{eq:renyi_info}`, `\label{eq:renyi_divergence}`:
    `renyiInfo`, `toRealRenyiInfo`, `renyiInfo_one_eq_mutualInfo`, `renyiInfo_data_processing`.
  - `\label{eq:DJ_defo}`:
    `paperJeffreysDiv`, `jeffreysInfo`, `toRealJeffreysInfo`.
  - `\label{eq:xy_gauss}`, `\label{eq:det_identity}`:
    `indepBlockCov`, `condCov`, `normRegMatrix`, `det_fromBlocks_eq_mul_condCov`,
    `det_indepBlockCov`.
  - `\label{eq:linear_encoder}`, `\label{eq:beta_c_JIB}`:
    `encoderOutputCov`, `encoderCondCov`, `renyiModeGain`, `criticalBeta`,
    `renyiCubicPoly`, `jeffreysOptWeight`.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory Matrix Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_17762

/-! ### Divergence-based mutual dependence measures -/

section MutualDependence

variable {α β γ δ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]

/-- **Rényi $q$-information** $I_q(X; Y) = \mathcal{R}_q(P_{XY} \parallel P_X \otimes P_Y)$ of
extended order $q \in [0, \infty]$ for a joint probability measure `PXY` on `α × β`. -/
noncomputable def renyiInfo (q : ℝ≥0∞) (PXY : Measure (α × β)) : ℝ≥0∞ :=
  renyiDiv q PXY (PXY.fst.prod PXY.snd)

/-- Definitional unfolding of `renyiInfo`. -/
theorem renyiInfo_def (q : ℝ≥0∞) (PXY : Measure (α × β)) :
    renyiInfo q PXY = renyiDiv q PXY (PXY.fst.prod PXY.snd) := by rfl

/-- Real-valued Rényi $q$-information $(I_q(X; Y)).\mathrm{toReal}$ at finite order $q \ge 0$. -/
noncomputable def toRealRenyiInfo (q : ℝ) (PXY : Measure (α × β)) : ℝ :=
  (renyiInfo (ENNReal.ofReal q) PXY).toReal

/-- Definitional unfolding of `toRealRenyiInfo`. -/
theorem toRealRenyiInfo_def (q : ℝ) (PXY : Measure (α × β)) :
    toRealRenyiInfo q PXY = (renyiInfo (ENNReal.ofReal q) PXY).toReal := by rfl

/-- At order $q = 1$, Rényi $1$-information coincides with Shannon mutual information
`InformationTheory.mutualInfo`. -/
@[simp, grind =]
theorem renyiInfo_one_eq_mutualInfo (PXY : Measure (α × β)) :
    renyiInfo 1 PXY = mutualInfo PXY := by
  rw [renyiInfo_def, renyiDiv_one, mutualInfo_def]

/-- Rényi $q$-information vanishes on product measures for every extended order $q$. -/
@[simp, grind =]
theorem renyiInfo_prod_eq_zero (q : ℝ≥0∞) (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiInfo q (μ.prod ν) = 0 := by
  rw [renyiInfo_def, Measure.fst_prod, Measure.snd_prod, renyiDiv_self q (μ.prod ν)]

/-- Rényi $q$-information of order $q \ne 0$ vanishes if and only if the joint probability law
equals the product of its marginals. -/
theorem renyiInfo_eq_zero_iff {q : ℝ≥0∞} (hq : q ≠ 0) (PXY : Measure (α × β))
    [IsProbabilityMeasure PXY] :
    renyiInfo q PXY = 0 ↔ PXY = PXY.fst.prod PXY.snd := by
  rw [renyiInfo_def]
  exact renyiDiv_eq_zero_iff hq

/-- **Data processing inequality for Rényi $q$-information**: applying measurable maps
$f : \alpha \to \gamma$ and $g : \beta \to \delta$ does not increase $I_q(X; Y)$. -/
theorem renyiInfo_data_processing (q : ℝ≥0∞) (PXY : Measure (α × β))
    [IsProbabilityMeasure PXY] {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    renyiInfo q (PXY.map (Prod.map f g)) ≤ renyiInfo q PXY := by
  have hfst : (PXY.map (Prod.map f g)).fst = PXY.fst.map f := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply (hf.prodMap hg) (measurable_fst hs),
      Measure.map_apply hf hs, Measure.fst_apply (hf hs)]
    rfl
  have hsnd : (PXY.map (Prod.map f g)).snd = PXY.snd.map g := by
    ext s hs
    rw [Measure.snd_apply hs, Measure.map_apply (hf.prodMap hg) (measurable_snd hs),
      Measure.map_apply hg hs, Measure.snd_apply (hg hs)]
    rfl
  have hprod : (PXY.fst.map f).prod (PXY.snd.map g) =
      (PXY.fst.prod PXY.snd).map (Prod.map f g) :=
    Measure.map_prod_map PXY.fst PXY.snd hf hg
  rw [renyiInfo_def, renyiInfo_def, hfst, hsnd, hprod]
  exact renyiDiv_map_le q (hf.prodMap hg)

/-- **Symmetrized Jeffreys divergence**
$\mathrm{D}_{\mathrm{J}}(\mu \parallel \nu) = \tfrac{1}{2}[\mathrm{KL}(\mu \parallel \nu) +
\mathrm{KL}(\nu \parallel \mu)]$. -/
noncomputable def paperJeffreysDiv (μ ν : Measure α) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * jeffreysDiv μ ν

/-- Definitional unfolding of `paperJeffreysDiv`. -/
theorem paperJeffreysDiv_def (μ ν : Measure α) :
    paperJeffreysDiv μ ν = (2 : ℝ≥0∞)⁻¹ * jeffreysDiv μ ν := by rfl

/-- **Jeffreys information** $J(X; Y) = \mathrm{D}_{\mathrm{J}}(P_{XY} \parallel P_X \otimes P_Y)$
for a joint measure `PXY` on `α × β`. -/
noncomputable def jeffreysInfo (PXY : Measure (α × β)) : ℝ≥0∞ :=
  paperJeffreysDiv PXY (PXY.fst.prod PXY.snd)

/-- Definitional unfolding of `jeffreysInfo`. -/
theorem jeffreysInfo_def (PXY : Measure (α × β)) :
    jeffreysInfo PXY = paperJeffreysDiv PXY (PXY.fst.prod PXY.snd) := by rfl

/-- Jeffreys information vanishes if and only if the joint probability law equals the product of
its marginals. -/
theorem jeffreysInfo_eq_zero_iff (PXY : Measure (α × β)) [IsProbabilityMeasure PXY] :
    jeffreysInfo PXY = 0 ↔ PXY = PXY.fst.prod PXY.snd := by
  rw [jeffreysInfo_def, paperJeffreysDiv_def, mul_eq_zero, or_iff_right (by norm_num)]
  exact jeffreysDiv_eq_zero_iff

/-- Real-valued Jeffreys information $(J(X; Y)).\mathrm{toReal}$. -/
noncomputable def toRealJeffreysInfo (PXY : Measure (α × β)) : ℝ :=
  (jeffreysInfo PXY).toReal

/-- Definitional unfolding of `toRealJeffreysInfo`. -/
theorem toRealJeffreysInfo_def (PXY : Measure (α × β)) :
    toRealJeffreysInfo PXY = (jeffreysInfo PXY).toReal := by rfl

/-- Real-valued expansion of `jeffreysInfo` as half the sum of forward and reverse KL
divergences when both are finite. -/
theorem toRealJeffreysInfo_eq_half_add {PXY : Measure (α × β)}
    (hfwd : klDiv PXY (PXY.fst.prod PXY.snd) ≠ ∞)
    (hrev : klDiv (PXY.fst.prod PXY.snd) PXY ≠ ∞) :
    toRealJeffreysInfo PXY =
      2⁻¹ * ((klDiv PXY (PXY.fst.prod PXY.snd)).toReal +
        (klDiv (PXY.fst.prod PXY.snd) PXY).toReal) := by
  rw [toRealJeffreysInfo_def, jeffreysInfo_def, paperJeffreysDiv_def,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, jeffreysDiv_def,
    ENNReal.toReal_add hfwd hrev]

end MutualDependence

/-! ### Joint Gaussian block covariance structure -/

section GaussianBlocks

variable {ιX ιY : Type*}

/-- Product-of-marginals block-diagonal covariance matrix
$\bar{\Sigma} = \mathrm{fromBlocks}\,\Sigma_X\,0\,0\,\Sigma_Y$. -/
def indepBlockCov (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ :=
  Matrix.fromBlocks SX 0 0 SY

/-- Definitional unfolding of `indepBlockCov`. -/
theorem indepBlockCov_def (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    indepBlockCov SX SY = Matrix.fromBlocks SX 0 0 SY := by rfl

@[simp, grind =]
theorem indepBlockCov_toBlocks₁₁ (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    (indepBlockCov SX SY).toBlocks₁₁ = SX := by rfl

@[simp, grind =]
theorem indepBlockCov_toBlocks₁₂ (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    (indepBlockCov SX SY).toBlocks₁₂ = 0 := by rfl

@[simp, grind =]
theorem indepBlockCov_toBlocks₂₁ (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    (indepBlockCov SX SY).toBlocks₂₁ = 0 := by rfl

@[simp, grind =]
theorem indepBlockCov_toBlocks₂₂ (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    (indepBlockCov SX SY).toBlocks₂₂ = SY := by rfl

/-- Positive definiteness of `indepBlockCov SX SY` when `SX` and `SY` are positive definite. -/
theorem posDef_indepBlockCov {SX : Matrix ιX ιX ℝ} {SY : Matrix ιY ιY ℝ}
    (hX : SX.PosDef) (hY : SY.PosDef) :
    (indepBlockCov SX SY).PosDef := by
  classical
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [indepBlockCov_def] using hX.isHermitian.apply i j
    · simp [indepBlockCov_def]
    · simp [indepBlockCov_def]
    · simpa [indepBlockCov_def] using hY.isHermitian.apply i j
  · set x₁ : ιX →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    set x₂ : ιY →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * indepBlockCov SX SY i j * xj) =
          (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * SX i j * xj) +
            (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * SY i j * xj) := by
      have hsplit (f : ιX ⊕ ιY → ℝ → ℝ) :
          x.sum f = (x₁.sum fun i a ↦ f (Sum.inl i) a) + (x₂.sum fun j b ↦ f (Sum.inr j) b) := by
        have hsupp : x.support =
            x₁.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              x₂.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i | j) <;> simp [x₁, x₂]
        have hdisj : Disjoint
            (x₁.support.map ⟨Sum.inl, Sum.inl_injective⟩)
            (x₂.support.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          simp
        rw [Finsupp.sum, hsupp, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hsplit]
      simp_rw [hsplit]
      simp [indepBlockCov_def]
    rw [hquad]
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := by
        intro h0
        apply hx
        ext (i | j)
        · exact DFunLike.congr_fun hx₁ i
        · exact DFunLike.congr_fun h0 j
      have h1 : (x₁.sum fun i xi ↦ x₁.sum fun j xj ↦ star xi * SX i j * xj) = 0 := by
        simp [hx₁]
      rw [h1, zero_add]
      exact hY.2 hx₂
    · by_cases hx₂ : x₂ = 0
      · have h2 : (x₂.sum fun i xi ↦ x₂.sum fun j xj ↦ star xi * SY i j * xj) = 0 := by
          simp [hx₂]
        rw [h2, add_zero]
        exact hX.2 hx₁
      · exact add_pos (hX.2 hx₁) (hY.2 hx₂)

/-- Top-left marginal covariance block $\Sigma_X = \Sigma.\mathrm{toBlocks}_{11}$ is positive
definite whenever the joint covariance $\Sigma$ is positive definite. -/
theorem posDef_toBlocks₁₁ {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    S.toBlocks₁₁.PosDef :=
  hS.submatrix Sum.inl_injective

/-- Bottom-right marginal covariance block $\Sigma_Y = \Sigma.\mathrm{toBlocks}_{22}$ is positive
definite whenever the joint covariance $\Sigma$ is positive definite. -/
theorem posDef_toBlocks₂₂ {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    S.toBlocks₂₂.PosDef :=
  hS.submatrix Sum.inr_injective

/-- Determinant of the block-diagonal independent covariance matrix:
$\det \bar{\Sigma} = \det \Sigma_Y \cdot \det \Sigma_X$. -/
theorem det_indepBlockCov [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (SX : Matrix ιX ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    (indepBlockCov SX SY).det = SY.det * SX.det := by
  rw [indepBlockCov_def, Matrix.det_fromBlocks_zero₁₂, mul_comm]

/-- Inverse of `indepBlockCov SX SY` when `SX` and `SY` are positive definite. -/
theorem inv_indepBlockCov [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {SX : Matrix ιX ιX ℝ} {SY : Matrix ιY ιY ℝ} (hX : SX.PosDef) (hY : SY.PosDef) :
    (indepBlockCov SX SY)⁻¹ = Matrix.fromBlocks SX⁻¹ 0 0 SY⁻¹ := by
  have hinvX : SX * SX⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SX (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  have hinvY : SY * SY⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SY (isUnit_iff_ne_zero.mpr hY.det_pos.ne')
  refine Matrix.inv_eq_right_inv ?_
  rw [indepBlockCov_def, Matrix.fromBlocks_multiply]
  simp [hinvX, hinvY, ← Matrix.fromBlocks_one]

/-- Conditional covariance matrix (Schur complement)
$\Sigma_{X|Y} = \Sigma_X - \Sigma_{XY} \Sigma_Y^{-1} \Sigma_{YX}$. -/
noncomputable def condCov [Fintype ιY] [DecidableEq ιY]
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) : Matrix ιX ιX ℝ :=
  S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁

/-- Definitional unfolding of `condCov`. -/
theorem condCov_def [Fintype ιY] [DecidableEq ιY] (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    condCov S = S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ := by rfl

/-- Evaluation of `condCov` on an explicit `fromBlocks` matrix. -/
@[simp, grind =]
theorem condCov_fromBlocks [Fintype ιY] [DecidableEq ιY]
    (SX : Matrix ιX ιX ℝ) (SXY : Matrix ιX ιY ℝ)
    (SYX : Matrix ιY ιX ℝ) (SY : Matrix ιY ιY ℝ) :
    condCov (Matrix.fromBlocks SX SXY SYX SY) = SX - SXY * SY⁻¹ * SYX := by rfl

/-- Positive definiteness of the conditional covariance $\Sigma_{X|Y}$ when $\Sigma \succ 0$. -/
theorem posDef_condCov [Finite ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (condCov S).PosDef :=
  Matrix.PosDef.schurComplement_toBlocks₂₂ hS

/-- Normalized regression matrix $M_{X|Y} = \Sigma_{X|Y} \Sigma_X^{-1}$. -/
noncomputable def normRegMatrix [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) : Matrix ιX ιX ℝ :=
  condCov S * S.toBlocks₁₁⁻¹

/-- Definitional unfolding of `normRegMatrix`. -/
theorem normRegMatrix_def [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    normRegMatrix S = condCov S * S.toBlocks₁₁⁻¹ := by rfl

/-- Schur determinant factorization $\det \Sigma = \det \Sigma_Y \cdot \det \Sigma_{X|Y}$
for positive-definite joint covariance $\Sigma$. -/
theorem det_fromBlocks_eq_mul_condCov
    [Fintype ιX] [DecidableEq ιX] [Fintype ιY] [DecidableEq ιY]
    {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    S.det = S.toBlocks₂₂.det * (condCov S).det := by
  have hY : S.toBlocks₂₂.PosDef := posDef_toBlocks₂₂ hS
  have hunit : IsUnit S.toBlocks₂₂.det := isUnit_iff_ne_zero.mpr hY.det_pos.ne'
  have : Invertible S.toBlocks₂₂ := Matrix.invertibleOfIsUnitDet S.toBlocks₂₂ hunit
  have hfb : Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ = S :=
    Matrix.fromBlocks_toBlocks S
  calc
    S.det = (Matrix.fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂).det := by
      rw [hfb]
    _ = S.toBlocks₂₂.det *
          (S.toBlocks₁₁ - S.toBlocks₁₂ * ⅟S.toBlocks₂₂ * S.toBlocks₂₁).det :=
      Matrix.det_fromBlocks₂₂ S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂
    _ = S.toBlocks₂₂.det * (condCov S).det := by
      rw [Matrix.invOf_eq_nonsing_inv, condCov_def]

end GaussianBlocks

/-! ### Linear Gaussian encoder covariances and IB Lagrangians -/

section LinearEncoder

variable {ιX ιT : Type*} [Fintype ιX] [DecidableEq ιT]

/-- Marginal covariance matrix $\Sigma_T = I + A \Sigma_X A^\top$ of the noisy linear Gaussian
encoder $T = A X + \xi$, $\xi \sim \mathcal{N}(0, I)$. -/
def encoderOutputCov (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) : Matrix ιT ιT ℝ :=
  1 + A * SX * Aᵀ

/-- Definitional unfolding of `encoderOutputCov`. -/
theorem encoderOutputCov_def (A : Matrix ιT ιX ℝ) (SX : Matrix ιX ιX ℝ) :
    encoderOutputCov A SX = 1 + A * SX * Aᵀ := by rfl

/-- Conditional covariance matrix $\Sigma_{T|Y} = I + A \Sigma_{X|Y} A^\top$ of the noisy linear
Gaussian encoder $T = A X + \xi$ given $Y$. -/
def encoderCondCov (A : Matrix ιT ιX ℝ) (SX_given_Y : Matrix ιX ιX ℝ) : Matrix ιT ιT ℝ :=
  1 + A * SX_given_Y * Aᵀ

/-- Definitional unfolding of `encoderCondCov`. -/
theorem encoderCondCov_def (A : Matrix ιT ιX ℝ) (SX_given_Y : Matrix ιX ιX ℝ) :
    encoderCondCov A SX_given_Y = 1 + A * SX_given_Y * Aᵀ := by rfl

/-- Positive definiteness of `encoderOutputCov A SX` whenever `SX` is positive semidefinite. -/
theorem posDef_encoderOutputCov [Finite ιT] (A : Matrix ιT ιX ℝ) {SX : Matrix ιX ιX ℝ}
    (hX : SX.PosSemidef) :
    (encoderOutputCov A SX).PosDef := by
  have hconj : (A * SX * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same A
  exact (Matrix.PosDef.one (R := ℝ)).add_posSemidef hconj

/-- Positive definiteness of `encoderCondCov A SX_given_Y` whenever `SX_given_Y` is positive
semidefinite. -/
theorem posDef_encoderCondCov [Finite ιT] (A : Matrix ιT ιX ℝ) {SX_given_Y : Matrix ιX ιX ℝ}
    (hXY : SX_given_Y.PosSemidef) :
    (encoderCondCov A SX_given_Y).PosDef :=
  posDef_encoderOutputCov A hXY

end LinearEncoder

section JointEncoderCov

variable {ιX ιY ιT : Type*}

/-- Joint covariance matrix $\Sigma_{TX}$ of $(T, X)$ for the noisy linear Gaussian encoder
$T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ independent of
$X \sim \mathcal{N}(\mu_X, \Sigma_X)$. -/
def encoderTXCov [Fintype ιX] (A : Matrix ιT ιX ℝ) (Sξ : Matrix ιT ιT ℝ)
    (SX : Matrix ιX ιX ℝ) : Matrix (ιT ⊕ ιX) (ιT ⊕ ιX) ℝ :=
  Matrix.fromBlocks (Sξ + A * SX * Aᵀ) (A * SX) (SX * Aᵀ) SX

/-- Definitional unfolding of `encoderTXCov`. -/
theorem encoderTXCov_def [Fintype ιX] (A : Matrix ιT ιX ℝ) (Sξ : Matrix ιT ιT ℝ)
    (SX : Matrix ιX ιX ℝ) :
    encoderTXCov A Sξ SX = Matrix.fromBlocks (Sξ + A * SX * Aᵀ) (A * SX) (SX * Aᵀ) SX := by
  rfl

/-- Conditional covariance (Schur complement) $\Sigma_{T|X} = \Sigma_\xi$ of `encoderTXCov`
when $\Sigma_X \succ 0$. -/
theorem condCov_encoderTXCov [Fintype ιX] [DecidableEq ιX] (A : Matrix ιT ιX ℝ)
    (Sξ : Matrix ιT ιT ℝ) {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) :
    condCov (encoderTXCov A Sξ SX) = Sξ := by
  have hinv : SX * SX⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SX (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
  rw [encoderTXCov_def, condCov_fromBlocks, Matrix.mul_assoc A SX SX⁻¹, hinv, Matrix.mul_one,
    ← Matrix.mul_assoc, add_sub_cancel_right]

private lemma quadForm_fromBlocks {m n : Type*}
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m ⊕ n →₀ ℝ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * Matrix.fromBlocks A B C D i j * xj) =
      ((x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i xi ↦
        (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i' xi' ↦ xi * A i i' * xi') +
      ((x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i xi ↦
        (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j' xj' ↦ xi * B i j' * xj') +
      ((x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j xj ↦
        (x.comapDomain Sum.inl Sum.inl_injective.injOn).sum fun i' xi' ↦ xj * C j i' * xi') +
      ((x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j xj ↦
        (x.comapDomain Sum.inr Sum.inr_injective.injOn).sum fun j' xj' ↦ xj * D j j' * xj') := by
  classical
  set x₁ : m →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  set x₂ : n →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hsplit (f : m ⊕ n → ℝ → ℝ) :
      x.sum f = (x₁.sum fun i a ↦ f (Sum.inl i) a) + (x₂.sum fun j b ↦ f (Sum.inr j) b) := by
    have hsupp : x.support =
        x₁.support.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          x₂.support.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (i | j) <;> simp [x₁, x₂]
    have hdisj : Disjoint
        (x₁.support.map ⟨Sum.inl, Sum.inl_injective⟩)
        (x₂.support.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; simp
    rw [Finsupp.sum, hsupp, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
  rw [hsplit]
  simp_rw [hsplit]
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Finsupp.sum_add]
  linarith

private lemma posSemidef_fromBlocks_zero_zero {m n : Type*} {M : Matrix m m ℝ}
    (hM : M.PosSemidef) :
    (Matrix.fromBlocks M (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) (0 : Matrix n n ℝ)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have hMs : Mᵀ = M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hMs]
    simp only [Matrix.transpose_zero]
  · simp only [star_trivial]
    rw [quadForm_fromBlocks]
    simp only [Matrix.zero_apply, mul_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero, add_zero]
    have h0 := hM.2 (x.comapDomain Sum.inl Sum.inl_injective.injOn)
    simpa only [star_trivial, Finsupp.sum] using h0

private lemma finset_sum_single_inl_sum {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → ℝ) (g : α ⊕ β → ℝ → M)
    (hg0 : ∀ u, g u 0 = 0) (hg_add : ∀ u r₁ r₂, g u (r₁ + r₂) = g u r₁ + g u r₂) :
    (∑ j ∈ s, Finsupp.single (Sum.inl j : α ⊕ β) (f j)).sum g = ∑ j ∈ s, g (Sum.inl j) (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finsupp.sum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hg_add, Finsupp.sum_single_index (hg0 _),
      Finset.sum_insert ha, ih]

private lemma finset_sum4_swap {α β : Type*} (s₁ s₂ : Finset α) (t₁ t₂ : Finset β)
    (f : α → α → β → β → ℝ) :
    (∑ i ∈ s₁, ∑ i' ∈ s₂, ∑ j ∈ t₁, ∑ j' ∈ t₂, f i i' j j') =
      ∑ j' ∈ t₂, ∑ j ∈ t₁, ∑ i' ∈ s₂, ∑ i ∈ s₁, f i i' j j' := by
  calc
    _ = ∑ i ∈ s₁, ∑ j ∈ t₁, ∑ i' ∈ s₂, ∑ j' ∈ t₂, f i i' j j' :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j ∈ t₁, ∑ i ∈ s₁, ∑ i' ∈ s₂, ∑ j' ∈ t₂, f i i' j j' := Finset.sum_comm
    _ = ∑ j ∈ t₁, ∑ i ∈ s₁, ∑ j' ∈ t₂, ∑ i' ∈ s₂, f i i' j j' :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j ∈ t₁, ∑ j' ∈ t₂, ∑ i ∈ s₁, ∑ i' ∈ s₂, f i i' j j' :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j' ∈ t₂, ∑ j ∈ t₁, ∑ i ∈ s₁, ∑ i' ∈ s₂, f i i' j j' := Finset.sum_comm
    _ = ∑ j' ∈ t₂, ∑ j ∈ t₁, ∑ i' ∈ s₂, ∑ i ∈ s₁, f i i' j j' :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma finset_sum3_swap {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (t : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ i ∈ s₁, ∑ k ∈ s₂, ∑ j ∈ t, f i k j) =
      ∑ j ∈ t, ∑ k ∈ s₂, ∑ i ∈ s₁, f i k j := by
  calc
    _ = ∑ i ∈ s₁, ∑ j ∈ t, ∑ k ∈ s₂, f i k j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j ∈ t, ∑ i ∈ s₁, ∑ k ∈ s₂, f i k j := Finset.sum_comm
    _ = ∑ j ∈ t, ∑ k ∈ s₂, ∑ i ∈ s₁, f i k j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Positive definiteness of `encoderTXCov A Sξ SX` when `Sξ` and `SX` are positive definite. -/
theorem posDef_encoderTXCov [Fintype ιX] (A : Matrix ιT ιX ℝ)
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) {SX : Matrix ιX ιX ℝ} (hX : SX.PosDef) :
    (encoderTXCov A Sξ SX).PosDef := by
  let M₁ : Matrix (ιT ⊕ ιX) (ιT ⊕ ιX) ℝ :=
    Matrix.fromBlocks Sξ (0 : Matrix ιT ιX ℝ) (0 : Matrix ιX ιT ℝ) (0 : Matrix ιX ιX ℝ)
  let M₂ : Matrix (ιT ⊕ ιX) (ιT ⊕ ιX) ℝ :=
    Matrix.fromBlocks (A * SX * Aᵀ) (A * SX) (SX * Aᵀ) SX
  have hdecomp : encoderTXCov A Sξ SX = M₁ + M₂ := by
    dsimp [M₁, M₂]
    rw [encoderTXCov_def, Matrix.fromBlocks_add]
    simp
  have h1_psd := posSemidef_fromBlocks_zero_zero (n := ιX) hξ.posSemidef
  have h2_psd : M₂.PosSemidef := by
    refine ⟨?_, fun x ↦ ?_⟩
    · have hX_symm : SXᵀ = SX := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hX.isHermitian.eq
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [M₂]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc A SXᵀ Aᵀ, hX_symm]
    · simp only [star_trivial]
      set x₁ : ιT →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
      set x₂ : ιX →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
      set y : ιX →₀ ℝ :=
        (∑ j : ιX, Finsupp.single j (x₁.sum fun i xi ↦ A i j * xi)) + x₂
      have hy_sum (g : ιX → ℝ → ℝ) (hg0 : ∀ j, g j 0 = 0)
          (hg_add : ∀ j r₁ r₂, g j (r₁ + r₂) = g j r₁ + g j r₂) :
          y.sum g =
            (∑ j : ιX, g j (x₁.sum fun i xi ↦ A i j * xi)) + (x₂.sum fun j xj ↦ g j xj) := by
        dsimp [y]
        rw [Finsupp.sum_add_index' hg0 hg_add]
        congr 1
        classical
        induction (Finset.univ : Finset ιX) using Finset.induction_on with
        | empty => simp [Finsupp.sum]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hg_add,
            Finsupp.sum_single_index (hg0 _), Finset.sum_insert ha, ih]
      have hy_inner (j : ιX) (yj : ℝ) :
          (y.sum fun j' yj' ↦ yj * SX j j' * yj') =
            (∑ j' : ιX, yj * SX j j' * (x₁.sum fun i xi ↦ A i j' * xi)) +
              (x₂.sum fun j' xj' ↦ yj * SX j j' * xj') :=
        hy_sum (fun j' yj' ↦ yj * SX j j' * yj') (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp only [mul_add])
      have hquad_eq :
          (x.sum fun a xa ↦ x.sum fun b xb ↦ xa * M₂ a b * xb) =
            (y.sum fun j yj ↦ y.sum fun j' yj' ↦ yj * SX j j' * yj') := by
        rw [hy_sum (fun j yj ↦ y.sum fun j' yj' ↦ yj * SX j j' * yj')
          (fun _ ↦ by simp)
          (fun j r₁ r₂ ↦ by simp only [add_mul, Finsupp.sum_add])]
        simp_rw [hy_inner]
        dsimp [M₂]
        rw [quadForm_fromBlocks]
        change ((x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * (A * SX * Aᵀ) i i' * xi') +
            (x₁.sum fun i xi ↦ x₂.sum fun j' xj' ↦ xi * (A * SX) i j' * xj') +
            (x₂.sum fun j xj ↦ x₁.sum fun i' xi' ↦ xj * (SX * Aᵀ) j i' * xi') +
            (x₂.sum fun j xj ↦ x₂.sum fun j' xj' ↦ xj * SX j j' * xj')) =
          ((∑ j, ((∑ j', (x₁.sum fun i xi ↦ A i j * xi) * SX j j' *
              (x₁.sum fun i xi ↦ A i j' * xi)) +
            (x₂.sum fun j' xj' ↦ (x₁.sum fun i xi ↦ A i j * xi) * SX j j' * xj'))) +
          (x₂.sum fun j xj ↦ (∑ j', xj * SX j j' * (x₁.sum fun i xi ↦ A i j' * xi)) +
            (x₂.sum fun j' xj' ↦ xj * SX j j' * xj')))
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finsupp.sum_add (h₁ := fun j xj ↦ ∑ j', xj * SX j j' * (x₁.sum fun i xi ↦ A i j' * xi))
          (h₂ := fun j xj ↦ x₂.sum fun j' xj' ↦ xj * SX j j' * xj'),
          ← add_assoc (Finset.univ.sum _), Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
              rw [finset_sum4_swap]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
            · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
              rw [finset_sum3_swap (s₁ := x₁.support)]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
                Finset.sum_congr rfl fun i _ ↦ by ring
          · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
      rw [hquad_eq]
      have hy_pos := hX.posSemidef.2 y
      simpa only [star_trivial] using hy_pos
  have h_psd : (encoderTXCov A Sξ SX).PosSemidef := by
    rw [hdecomp]; exact h1_psd.add h2_psd
  refine ⟨h_psd.isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  set x₁ : ιT →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  set x₂ : ιX →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro h0; apply hx; ext (i | j)
      · exact DFunLike.congr_fun hx₁ i
      · exact DFunLike.congr_fun h0 j
    rw [encoderTXCov_def, quadForm_fromBlocks]
    change (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * (Sξ + A * SX * Aᵀ) i i' * xi') +
      (x₁.sum fun i xi ↦ x₂.sum fun j' xj' ↦ xi * (A * SX) i j' * xj') +
      (x₂.sum fun j xj ↦ x₁.sum fun i' xi' ↦ xj * (SX * Aᵀ) j i' * xi') +
      (x₂.sum fun j xj ↦ x₂.sum fun j' xj' ↦ xj * SX j j' * xj') > 0
    rw [hx₁]
    simp only [Finsupp.sum, Finsupp.support_zero, Finset.sum_empty, Finset.sum_const_zero, zero_add]
    have hx2_pos := hX.2 hx₂
    simpa only [star_trivial, Finsupp.sum] using hx2_pos
  · have hq_decomp :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * encoderTXCov A Sξ SX i j * xj) =
          (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₁ i j * xj) +
          (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₂ i j * xj) := by
      simp only [Finsupp.sum, hdecomp, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hq1 :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₁ i j * xj) =
          (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * Sξ i i' * xi') := by
      dsimp [M₁]
      rw [quadForm_fromBlocks]
      simp only [Matrix.zero_apply, mul_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero,
        add_zero]
      rfl
    rw [hq_decomp, hq1]
    have hx1_pos : 0 < (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * Sξ i i' * xi') := by
      simpa only [star_trivial] using hξ.2 hx₁
    have hx_nonneg : 0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₂ i j * xj) := by
      simpa only [star_trivial] using h2_psd.2 x
    exact add_pos_of_pos_of_nonneg hx1_pos hx_nonneg

/-- Joint covariance matrix $\Sigma_{TY}$ of $(T, Y)$ for the noisy linear Gaussian encoder
$T = A X + \xi$ with $\xi \sim \mathcal{N}(0, \Sigma_\xi)$ independent of
$(X, Y) \sim \mathcal{N}(\mu, \Sigma)$. -/
def encoderTYCov [Fintype ιX] (A : Matrix ιT ιX ℝ) (Sξ : Matrix ιT ιT ℝ)
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    Matrix (ιT ⊕ ιY) (ιT ⊕ ιY) ℝ :=
  Matrix.fromBlocks (Sξ + A * S.toBlocks₁₁ * Aᵀ) (A * S.toBlocks₁₂)
    (S.toBlocks₂₁ * Aᵀ) S.toBlocks₂₂

/-- Definitional unfolding of `encoderTYCov`. -/
theorem encoderTYCov_def [Fintype ιX] (A : Matrix ιT ιX ℝ) (Sξ : Matrix ιT ιT ℝ)
    (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    encoderTYCov A Sξ S =
      Matrix.fromBlocks (Sξ + A * S.toBlocks₁₁ * Aᵀ) (A * S.toBlocks₁₂)
        (S.toBlocks₂₁ * Aᵀ) S.toBlocks₂₂ := by rfl

/-- Conditional covariance (Schur complement) $\Sigma_{T|Y} = \Sigma_\xi + A \Sigma_{X|Y} A^\top$
of `encoderTYCov`. -/
theorem condCov_encoderTYCov [Fintype ιX] [Fintype ιY] [DecidableEq ιY]
    (A : Matrix ιT ιX ℝ) (Sξ : Matrix ιT ιT ℝ) (S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ) :
    condCov (encoderTYCov A Sξ S) = Sξ + A * condCov S * Aᵀ := by
  rw [encoderTYCov_def, condCov_fromBlocks, condCov_def, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

/-- Positive definiteness of `encoderTYCov A Sξ S` when `Sξ` and `S` are positive definite. -/
theorem posDef_encoderTYCov [Fintype ιX] (A : Matrix ιT ιX ℝ)
    {Sξ : Matrix ιT ιT ℝ} (hξ : Sξ.PosDef) {S : Matrix (ιX ⊕ ιY) (ιX ⊕ ιY) ℝ} (hS : S.PosDef) :
    (encoderTYCov A Sξ S).PosDef := by
  classical
  let M₁ : Matrix (ιT ⊕ ιY) (ιT ⊕ ιY) ℝ :=
    Matrix.fromBlocks Sξ (0 : Matrix ιT ιY ℝ) (0 : Matrix ιY ιT ℝ) (0 : Matrix ιY ιY ℝ)
  let M₂ : Matrix (ιT ⊕ ιY) (ιT ⊕ ιY) ℝ :=
    Matrix.fromBlocks (A * S.toBlocks₁₁ * Aᵀ) (A * S.toBlocks₁₂)
      (S.toBlocks₂₁ * Aᵀ) S.toBlocks₂₂
  have hdecomp : encoderTYCov A Sξ S = M₁ + M₂ := by
    dsimp [M₁, M₂]
    rw [encoderTYCov_def, Matrix.fromBlocks_add]
    simp
  have h1_psd := posSemidef_fromBlocks_zero_zero (n := ιY) hξ.posSemidef
  have h2_psd : M₂.PosSemidef := by
    refine ⟨?_, fun x ↦ ?_⟩
    · have hS11_symm : S.toBlocks₁₁ᵀ = S.toBlocks₁₁ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (posDef_toBlocks₁₁ hS).isHermitian.eq
      have hS22_symm : S.toBlocks₂₂ᵀ = S.toBlocks₂₂ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (posDef_toBlocks₂₂ hS).isHermitian.eq
      have hS21_eq : S.toBlocks₂₁ = S.toBlocks₁₂ᵀ := by
        ext a b; exact (hS.isHermitian.apply (Sum.inr a) (Sum.inl b)).symm
      have hS12_eq : S.toBlocks₁₂ = S.toBlocks₂₁ᵀ := by rw [hS21_eq, Matrix.transpose_transpose]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp [M₂]
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_mul, ← Matrix.mul_assoc A S.toBlocks₁₁ᵀ Aᵀ,
        hS11_symm, hS22_symm, ← hS21_eq, ← hS12_eq]
    · simp only [star_trivial]
      set x₁ : ιT →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
      set x₂ : ιY →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
      set z : (ιX ⊕ ιY) →₀ ℝ :=
        (∑ j : ιX, Finsupp.single (Sum.inl j) (x₁.sum fun i xi ↦ A i j * xi)) +
          x₂.mapDomain Sum.inr
      have hz_sum (g : ιX ⊕ ιY → ℝ → ℝ) (hg0 : ∀ u, g u 0 = 0)
          (hg_add : ∀ u r₁ r₂, g u (r₁ + r₂) = g u r₁ + g u r₂) :
          z.sum g =
            (∑ j : ιX, g (Sum.inl j) (x₁.sum fun i xi ↦ A i j * xi)) +
              (x₂.sum fun k xk ↦ g (Sum.inr k) xk) := by
        dsimp [z]
        rw [Finsupp.sum_add_index' hg0 hg_add,
          finset_sum_single_inl_sum Finset.univ _ g hg0 hg_add,
          Finsupp.sum_mapDomain_index hg0 hg_add]
      have hz_inner (u : ιX ⊕ ιY) (zu : ℝ) :
          (z.sum fun v zv ↦ zu * S u v * zv) =
            (∑ j' : ιX, zu * S u (Sum.inl j') * (x₁.sum fun i xi ↦ A i j' * xi)) +
              (x₂.sum fun k xk ↦ zu * S u (Sum.inr k) * xk) :=
        hz_sum (fun v zv ↦ zu * S u v * zv) (fun _ ↦ by simp)
          (fun _ _ _ ↦ by simp only [mul_add])
      have hquad_eq :
          (x.sum fun a xa ↦ x.sum fun b xb ↦ xa * M₂ a b * xb) =
            (z.sum fun u zu ↦ z.sum fun v zv ↦ zu * S u v * zv) := by
        rw [hz_sum (fun u zu ↦ z.sum fun v zv ↦ zu * S u v * zv)
          (fun _ ↦ by simp)
          (fun u r₁ r₂ ↦ by simp only [add_mul, Finsupp.sum_add])]
        simp_rw [hz_inner]
        dsimp [M₂]
        rw [quadForm_fromBlocks]
        change ((x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * (A * S.toBlocks₁₁ * Aᵀ) i i' * xi') +
            (x₁.sum fun i xi ↦ x₂.sum fun k' xk' ↦ xi * (A * S.toBlocks₁₂) i k' * xk') +
            (x₂.sum fun k xk ↦ x₁.sum fun i' xi' ↦ xk * (S.toBlocks₂₁ * Aᵀ) k i' * xi') +
            (x₂.sum fun k xk ↦ x₂.sum fun k' xk' ↦ xk * S.toBlocks₂₂ k k' * xk')) =
          ((∑ j, ((∑ j', (x₁.sum fun i xi ↦ A i j * xi) * S (Sum.inl j) (Sum.inl j') *
              (x₁.sum fun i xi ↦ A i j' * xi)) +
            (x₂.sum fun k xk ↦ (x₁.sum fun i xi ↦ A i j * xi) * S (Sum.inl j) (Sum.inr k) * xk))) +
          (x₂.sum fun k xk ↦ (∑ j', xk * S (Sum.inr k) (Sum.inl j') *
              (x₁.sum fun i xi ↦ A i j' * xi)) +
            (x₂.sum fun k' xk' ↦ xk * S (Sum.inr k) (Sum.inr k') * xk')))
        simp only [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
          Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finsupp.sum_add (h₁ := fun k xk ↦ ∑ j', xk * S (Sum.inr k) (Sum.inl j') *
              (x₁.sum fun i xi ↦ A i j' * xi))
          (h₂ := fun k xk ↦ x₂.sum fun k' xk' ↦ xk * S (Sum.inr k) (Sum.inr k') * xk'),
          ← add_assoc (Finset.univ.sum _), Finset.sum_add_distrib]
        congr 1
        · congr 1
          · congr 1
            · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
              rw [finset_sum4_swap]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
            · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
              rw [finset_sum3_swap (s₁ := x₁.support)]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun i _ ↦ by ring
          · simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ by ring
      rw [hquad_eq]
      have hz_pos := hS.posSemidef.2 z
      simpa only [star_trivial] using hz_pos
  have h_psd : (encoderTYCov A Sξ S).PosSemidef := by
    rw [hdecomp]; exact h1_psd.add h2_psd
  refine ⟨h_psd.isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  set x₁ : ιT →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  set x₂ : ιY →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  by_cases hx₁ : x₁ = 0
  · have hx₂ : x₂ ≠ 0 := by
      intro h0; apply hx; ext (i | k)
      · exact DFunLike.congr_fun hx₁ i
      · exact DFunLike.congr_fun h0 k
    rw [encoderTYCov_def, quadForm_fromBlocks]
    change (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * (Sξ + A * S.toBlocks₁₁ * Aᵀ) i i' * xi') +
      (x₁.sum fun i xi ↦ x₂.sum fun k' xk' ↦ xi * (A * S.toBlocks₁₂) i k' * xk') +
      (x₂.sum fun k xk ↦ x₁.sum fun i' xi' ↦ xk * (S.toBlocks₂₁ * Aᵀ) k i' * xi') +
      (x₂.sum fun k xk ↦ x₂.sum fun k' xk' ↦ xk * S.toBlocks₂₂ k k' * xk') > 0
    rw [hx₁]
    simp only [Finsupp.sum, Finsupp.support_zero, Finset.sum_empty, Finset.sum_const_zero, zero_add]
    have hx2_pos := (posDef_toBlocks₂₂ hS).2 hx₂
    simpa only [star_trivial, Finsupp.sum] using hx2_pos
  · have hq_decomp :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * encoderTYCov A Sξ S i j * xj) =
          (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₁ i j * xj) +
          (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₂ i j * xj) := by
      simp only [Finsupp.sum, hdecomp, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hq1 :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₁ i j * xj) =
          (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * Sξ i i' * xi') := by
      dsimp [M₁]
      rw [quadForm_fromBlocks]
      simp only [Matrix.zero_apply, mul_zero, zero_mul, Finsupp.sum, Finset.sum_const_zero,
        add_zero]
      rfl
    rw [hq_decomp, hq1]
    have hx1_pos : 0 < (x₁.sum fun i xi ↦ x₁.sum fun i' xi' ↦ xi * Sξ i i' * xi') := by
      simpa only [star_trivial] using hξ.2 hx₁
    have hx_nonneg : 0 ≤ (x.sum fun i xi ↦ x.sum fun j xj ↦ xi * M₂ i j * xj) := by
      simpa only [star_trivial] using h2_psd.2 x
    exact add_pos_of_pos_of_nonneg hx1_pos hx_nonneg

end JointEncoderCov

section IBLosses

/-- **Rényi Information Bottleneck Lagrangian**
$\mathcal{L}_q[Q_{T|X}] = I_q(T; X) - \beta I_q(T; Y)$. -/
noncomputable def renyiIBLoss {α β' γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β'] [MeasurableSpace γ]
    (q : ℝ≥0∞) (beta : ℝ) (PTX : Measure (γ × α)) (PTY : Measure (γ × β')) : ℝ :=
  (renyiInfo q PTX).toReal - beta * (renyiInfo q PTY).toReal

/-- Definitional unfolding of `renyiIBLoss`. -/
theorem renyiIBLoss_def {α β' γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β'] [MeasurableSpace γ]
    (q : ℝ≥0∞) (beta : ℝ) (PTX : Measure (γ × α)) (PTY : Measure (γ × β')) :
    renyiIBLoss q beta PTX PTY =
      (renyiInfo q PTX).toReal - beta * (renyiInfo q PTY).toReal := by rfl

/-- **Jeffreys Information Bottleneck Lagrangian**
$\mathcal{L}_{\mathrm{J}}[Q_{T|X}] = J(T; X) - \beta J(T; Y)$. -/
noncomputable def jeffreysIBLoss {α β' γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β'] [MeasurableSpace γ]
    (beta : ℝ) (PTX : Measure (γ × α)) (PTY : Measure (γ × β')) : ℝ :=
  toRealJeffreysInfo PTX - beta * toRealJeffreysInfo PTY

/-- Definitional unfolding of `jeffreysIBLoss`. -/
theorem jeffreysIBLoss_def {α β' γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β'] [MeasurableSpace γ]
    (beta : ℝ) (PTX : Measure (γ × α)) (PTY : Measure (γ × β')) :
    jeffreysIBLoss beta PTX PTY =
      toRealJeffreysInfo PTX - beta * toRealJeffreysInfo PTY := by rfl

end IBLosses

/-! ### Mode-wise analytical functions for Rényi and Jeffreys Gaussian IB -/

section ModeFunctions

/-- **Rényi IB mode gain function** $g_q(u, \lambda)$, parameterized by Rényi order
$q \in \mathbb{R}$ (with $\bar{q} = 1 - q$), reduced mixing weight $u \ge 0$, and normalized
regression eigenvalue $\lambda \in (0, 1)$. -/
noncomputable def renyiModeGain (q u lam : ℝ) : ℝ :=
  let qbar := 1 - q
  ((1 - lam) / (1 + u * lam)) *
    ((1 + qbar * (1 + qbar) * (1 - lam) * u / (1 + (1 - qbar ^ 2 * (1 - lam)) * u)) /
      (1 + qbar * (1 + qbar) * u / (1 + (1 - qbar ^ 2) * u)))

/-- Definitional unfolding of `renyiModeGain`. -/
theorem renyiModeGain_def (q u lam : ℝ) :
    renyiModeGain q u lam =
      let qbar := 1 - q
      ((1 - lam) / (1 + u * lam)) *
        ((1 + qbar * (1 + qbar) * (1 - lam) * u / (1 + (1 - qbar ^ 2 * (1 - lam)) * u)) /
          (1 + qbar * (1 + qbar) * u / (1 + (1 - qbar ^ 2) * u))) := by rfl

/-- Evaluation of `renyiModeGain` at $u = 0$: $g_q(0, \lambda) = 1 - \lambda$ for all
$q, \lambda$. -/
@[simp, grind =]
theorem renyiModeGain_zero (q lam : ℝ) : renyiModeGain q 0 lam = 1 - lam := by
  simp [renyiModeGain_def]

/-- Evaluation of `renyiModeGain` at $q = 1$: $g_1(u, \lambda) = \frac{1 - \lambda}{1 + u \lambda}$
(recovering the Shannon Gaussian IB mode gain). -/
@[simp, grind =]
theorem renyiModeGain_one (u lam : ℝ) : renyiModeGain 1 u lam = (1 - lam) / (1 + u * lam) := by
  simp [renyiModeGain_def]

/-- **Critical tradeoff parameter** $\beta_c(\lambda) = (1 - \lambda)^{-1}$, shared identically
across Shannon, Rényi, and Jeffreys Gaussian Information Bottleneck problems. -/
noncomputable def criticalBeta (lam : ℝ) : ℝ :=
  (1 - lam)⁻¹

/-- Definitional unfolding of `criticalBeta`. -/
theorem criticalBeta_def (lam : ℝ) : criticalBeta lam = (1 - lam)⁻¹ := by rfl

/-- Equivalent cubic polynomial $a u^3 + b u^2 + c u + d$ whose positive root solves
$\beta^{-1} = g_q(u, \lambda)$, where $\bar{q} = 1 - q$ and $d = 1 - \beta(1 - \lambda)$. -/
def renyiCubicPoly (q beta lam u : ℝ) : ℝ :=
  let qbar := 1 - q
  let d := 1 - beta * (1 - lam)
  let a := lam * (1 + qbar) * (1 - (1 - lam) * qbar ^ 2)
  let b := lam * (2 + 2 * qbar + lam * qbar ^ 2) +
    d * (1 + qbar) * (1 - lam * qbar - (1 - lam) * qbar ^ 2)
  let c := lam * (1 + qbar + qbar ^ 2) + d * (2 + (1 - lam) * qbar - qbar ^ 2)
  a * u ^ 3 + b * u ^ 2 + c * u + d

/-- Definitional unfolding of `renyiCubicPoly`. -/
theorem renyiCubicPoly_def (q beta lam u : ℝ) :
    renyiCubicPoly q beta lam u =
      let qbar := 1 - q
      let d := 1 - beta * (1 - lam)
      let a := lam * (1 + qbar) * (1 - (1 - lam) * qbar ^ 2)
      let b := lam * (2 + 2 * qbar + lam * qbar ^ 2) +
        d * (1 + qbar) * (1 - lam * qbar - (1 - lam) * qbar ^ 2)
      let c := lam * (1 + qbar + qbar ^ 2) + d * (2 + (1 - lam) * qbar - qbar ^ 2)
      a * u ^ 3 + b * u ^ 2 + c * u + d := by rfl

/-- **Closed-form Jeffreys IB reduced mixing weight**
$u_{\mathrm{J}}(\beta, \lambda) = \frac{\sqrt{\beta(1 - \lambda)} - 1}{\lambda}$. -/
noncomputable def jeffreysOptWeight (beta lam : ℝ) : ℝ :=
  (Real.sqrt (beta * (1 - lam)) - 1) / lam

/-- Definitional unfolding of `jeffreysOptWeight`. -/
theorem jeffreysOptWeight_def (beta lam : ℝ) :
    jeffreysOptWeight beta lam = (Real.sqrt (beta * (1 - lam)) - 1) / lam := by rfl

end ModeFunctions

end Papers.arxiv_2303_17762
