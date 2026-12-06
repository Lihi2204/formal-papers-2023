module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v1), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

/-!
# Definitions for Gaussian Distribution-on-Distribution Regression

Core structures, linear matrix tangent spaces, Gaussian logarithmic and exponential maps,
fourth-order regression tensors, parameter spaces, empirical risk minimization objectives,
boundary projection, and half-vectorization maps for `arXiv:2307.06137v1`.

## Main declarations

- `XiSpace`: the tangent matrix space $\Xi_d = \mathbb{R}^d \times \mathrm{Sym}(d)$, with inner
  product `xiInner` and norm `xiNorm` induced by a reference Gaussian $N(m_*, \Sigma_*)$.
- `gaussianTransportMat`, `gaussianLogMap`, `gaussianExpMap`, `IsInGaussianLogRange`,
  `IsDiagInBasis`, `wassersteinDistGaussian`: Gaussian optimal transport and tangent maps.
- `Tensor4`, `outerProd4`, `cpTensor4`, `tensorContract₂`, `symmAugMat`, `symmTensor4`,
  `IsBasicTensor`, `IsLowRankTensor`, `gammaLin`, `gammaGaussian`: tensor regression maps.
- `frechetRiskEmpirical`, `lsqObjective`, `blockTensor4`, `blockObjective`, `sampleMean`,
  `sampleCov`, `boundaryProjFactor`, `boundaryProjXi`, `inSampleWassersteinRisk`: estimation
  and prediction error quantities.
- `IsIdentBasicTensor`, `IsScaledFactorMatrices`, `IsOrderedFactorMatrices`,
  `IsIdentLowRankTensor`, `freeAugIdx`, `vechStar`, `vechStarInv`, `vecStar`, `vecStarInv`,
  `mCriterion`: identifiability constraints and half-vectorizations.

## Source correspondence

- Section 1.2 (notation): `Tensor4`, `outerProd4`, `matInner`, `tensorContract₂`.
- Section 2.2–2.3 (tangent space & Gaussian transport): `gaussianTransportMat`,
  `wassersteinDistGaussian`.
- Section 3.1 (Gaussian log/exp maps): `XiSpace`, `xiInner`, `xiNorm`, `gaussianLogMap`,
  `gaussianExpMap`, `IsInGaussianLogRange`, `IsDiagInBasis`.
- Section 3.2 (basic and low-rank models): `IsBasicTensor`, `gammaLin`, `gammaGaussian`,
  `cpTensor4`, `symmAugMat`, `symmTensor4`, `IsLowRankTensor`.
- Section 4 (empirical risk minimization): `frechetRiskEmpirical`, `lsqObjective`,
  `blockTensor4`, `blockObjective`, `sampleMean`, `sampleCov`.
- Section 5 (prediction error): `inSampleWassersteinRisk`.
- Section 6.2 (`draft_arXiv.tex:1006`, Eq. (41)): `boundaryProjFactor`, `boundaryProjXi`.
- Appendices B–C: `IsIdentBasicTensor`, `IsScaledFactorMatrices`, `IsOrderedFactorMatrices`,
  `IsIdentLowRankTensor`, `freeAugIdx`, `vechStar`, `vecStar`, `mCriterion`.

## Formalization notes

- In `IsIdentBasicTensor`, the upper column bound is $q \le d_1 + 1$ (correcting $q \le d_2 + 1$ in
  Appendix B.1).
- In `vecStar`, the free parameter index set `freeAugIdx d₁ × freeAugIdx d₂` has cardinality
  $d_1(d_1+3)d_2(d_2+3)/4$ (correcting $d_1(d_1+1)d_2(d_2+1)/4$ in Appendix C).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Ring
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2307_06137

/-! ### 1. Linear Matrix Tangent Space `XiSpace` -/

/-- The tangent matrix space $\Xi_d = \{(a, V) : a \in \mathbb{R}^d,\; V \in \mathrm{Sym}(d)\}$
representing affine transport fields $x \mapsto a + V x$ on $\mathbb{R}^d$. -/
@[ext]
structure XiSpace (d : ℕ) where
  /-- Translational vector component $a \in \mathbb{R}^d$. -/
  a : EuclideanSpace ℝ (Fin d)
  /-- Symmetric linear matrix component $V \in \mathrm{Sym}(d)$. -/
  V : Matrix (Fin d) (Fin d) ℝ
  /-- Symmetry condition $V^\top = V$. -/
  symm : V.IsSymm

attribute [nolint defsWithUnderscore] XiSpace.a XiSpace.V

namespace XiSpace

variable {d : ℕ}

@[nolint defsWithUnderscore]
instance : Zero (XiSpace d) where
  zero := ⟨0, 0, Matrix.isSymm_zero⟩

@[simp] theorem zero_a : (0 : XiSpace d).a = 0 := rfl
@[simp] theorem zero_V : (0 : XiSpace d).V = 0 := rfl

@[nolint defsWithUnderscore]
instance : Add (XiSpace d) where
  add x y := ⟨x.a + y.a, x.V + y.V, x.symm.add y.symm⟩

@[simp] theorem add_a (x y : XiSpace d) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_V (x y : XiSpace d) : (x + y).V = x.V + y.V := rfl

@[nolint defsWithUnderscore]
instance : Neg (XiSpace d) where
  neg x := ⟨-x.a, -x.V, x.symm.neg⟩

@[simp] theorem neg_a (x : XiSpace d) : (-x).a = -x.a := rfl
@[simp] theorem neg_V (x : XiSpace d) : (-x).V = -x.V := rfl

@[nolint defsWithUnderscore]
instance : Sub (XiSpace d) where
  sub x y := ⟨x.a - y.a, x.V - y.V, x.symm.sub y.symm⟩

@[simp] theorem sub_a (x y : XiSpace d) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_V (x y : XiSpace d) : (x - y).V = x.V - y.V := rfl

@[nolint defsWithUnderscore]
instance : SMul ℝ (XiSpace d) where
  smul c x := ⟨c • x.a, c • x.V, x.symm.smul c⟩

@[simp] theorem smul_a (c : ℝ) (x : XiSpace d) : (c • x).a = c • x.a := rfl
@[simp] theorem smul_V (c : ℝ) (x : XiSpace d) : (c • x).V = c • x.V := rfl

@[nolint defsWithUnderscore]
instance : AddCommGroup (XiSpace d) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]

@[nolint defsWithUnderscore]
instance : Module ℝ (XiSpace d) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by
    ext i
    · simp [mul_smul]
    · simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by
    ext i
    · simp [smul_add]
    · simp [mul_add]
  add_smul _ _ _ := by
    ext i
    · simp [add_smul]
    · simp [add_mul]
  zero_smul _ := by ext <;> simp

end XiSpace

/-- The reference-dependent bilinear form $\langle (a, V), (b, U) \rangle_{(m_*, \Sigma_*)} =
\langle a + V m_*, b + U m_* \rangle + \mathrm{tr}(V \Sigma_* U)$ on $\Xi_d$. -/
@[nolint defsWithUnderscore]
def xiInner {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)
    (x y : XiSpace d) : ℝ :=
  ⟪x.a + x.V.toEuclideanLin mStar, y.a + y.V.toEuclideanLin mStar⟫ +
    (x.V * SStar * y.V).trace

/-- Definitional unfolding of `xiInner`. -/
theorem xiInner_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x y : XiSpace d) :
    xiInner mStar SStar x y =
      ⟪x.a + x.V.toEuclideanLin mStar, y.a + y.V.toEuclideanLin mStar⟫ +
        (x.V * SStar * y.V).trace := by rfl

/-- The squared norm $\|(a, V)\|_{(m_*, \Sigma_*)}^2 = \|a + V m_*\|^2 + \mathrm{tr}(V \Sigma_* V)$
induced by `xiInner`. -/
@[nolint defsWithUnderscore]
def xiNormSq {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)
    (x : XiSpace d) : ℝ :=
  ‖x.a + x.V.toEuclideanLin mStar‖ ^ 2 + (x.V * SStar * x.V).trace

/-- Definitional unfolding of `xiNormSq`. -/
theorem xiNormSq_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) :
    xiNormSq mStar SStar x =
      ‖x.a + x.V.toEuclideanLin mStar‖ ^ 2 + (x.V * SStar * x.V).trace := by rfl

/-- The norm $\|(a, V)\|_{(m_*, \Sigma_*)} = \sqrt{\|a + V m_*\|^2 + \mathrm{tr}(V \Sigma_* V)}$
on $\Xi_d$. -/
@[nolint defsWithUnderscore]
def xiNorm {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d)) (SStar : Matrix (Fin d) (Fin d) ℝ)
    (x : XiSpace d) : ℝ :=
  Real.sqrt (xiNormSq mStar SStar x)

/-- Definitional unfolding of `xiNorm`. -/
theorem xiNorm_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) :
    xiNorm mStar SStar x = Real.sqrt (xiNormSq mStar SStar x) := by rfl

/-! ### 2. Gaussian Transport, Logarithmic Map, Exponential Map, and Wasserstein Metric -/

/-- The optimal linear transport matrix $S(\Sigma_1, \Sigma_2) =
\Sigma_1^{-1/2} (\Sigma_1^{1/2} \Sigma_2 \Sigma_1^{1/2})^{1/2} \Sigma_1^{-1/2} =
\mathrm{geometricMean}(\Sigma_1^{-1}, \Sigma_2)$ between Gaussian covariances. -/
@[nolint defsWithUnderscore]
def gaussianTransportMat {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  TauCeti.geometricMean S₁⁻¹ʳ S₂

/-- Definitional unfolding of `gaussianTransportMat`. -/
theorem gaussianTransportMat_def {d : ℕ} (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    gaussianTransportMat S₁ S₂ = TauCeti.geometricMean S₁⁻¹ʳ S₂ := by rfl

/-- The logarithmic map $\varphi_{\mu_*}(N(m, \Sigma)) =
(m - S(\Sigma_*, \Sigma) m_*, S(\Sigma_*, \Sigma) - I_d) \in \Xi_d$ centered at
$\mu_* = N(m_*, \Sigma_*)$. -/
@[nolint defsWithUnderscore]
def gaussianLogMap {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) : XiSpace d where
  a := m - (gaussianTransportMat SStar S).toEuclideanLin mStar
  V := gaussianTransportMat SStar S - 1
  symm := by
    have hH : (gaussianTransportMat SStar S).IsHermitian := Matrix.isHermitian_geometricMean
    have hSym : (gaussianTransportMat SStar S).IsSymm := by
      change (gaussianTransportMat SStar S)ᵀ = gaussianTransportMat SStar S
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
    exact hSym.sub Matrix.isSymm_one

@[simp]
theorem gaussianLogMap_a {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianLogMap mStar SStar m S).a =
      m - (gaussianTransportMat SStar S).toEuclideanLin mStar := by rfl

@[simp]
theorem gaussianLogMap_V {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianLogMap mStar SStar m S).V = gaussianTransportMat SStar S - 1 := by rfl

/-- The exponential / left-inverse map $\xi_{\mu_*}(a, V) =
(a + (V + I_d) m_*, (V + I_d) \Sigma_* (V + I_d))$ sending $\Xi_d$ back to Gaussian
mean-covariance parameters. -/
@[nolint defsWithUnderscore]
def gaussianExpMap {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ :=
  (x.a + (x.V + 1).toEuclideanLin mStar, (x.V + 1) * SStar * (x.V + 1))

/-- Definitional unfolding of `gaussianExpMap`. -/
theorem gaussianExpMap_def {d : ℕ} (mStar : EuclideanSpace ℝ (Fin d))
    (SStar : Matrix (Fin d) (Fin d) ℝ) (x : XiSpace d) :
    gaussianExpMap mStar SStar x =
      (x.a + (x.V + 1).toEuclideanLin mStar, (x.V + 1) * SStar * (x.V + 1)) := by rfl

/-- Characterization of the image $\varphi_{\mu_*} \mathcal{G}(\mathbb{R}^d) =
\{(a, V) \in \Xi_d : V + I_d \succeq 0\}$. -/
@[nolint defsWithUnderscore]
def IsInGaussianLogRange {d : ℕ} (x : XiSpace d) : Prop :=
  (x.V + 1).PosSemidef

/-- Definitional unfolding of `IsInGaussianLogRange`. -/
@[simp]
theorem isInGaussianLogRange_iff {d : ℕ} (x : XiSpace d) :
    IsInGaussianLogRange x ↔ (x.V + 1).PosSemidef := by rfl

/-- Membership of a covariance matrix $\Sigma$ in the simultaneously diagonalizable class
$\mathscr{C}_U = \{N(m, \Sigma) : U \Sigma U^\top \text{ is diagonal}\}$ for orthogonal $U$. -/
@[expose, nolint defsWithUnderscore]
def IsDiagInBasis {d : ℕ} (U S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, i ≠ j → (U * S * Uᵀ) i j = 0

/-- Definitional unfolding of `IsDiagInBasis`. -/
@[simp]
theorem isDiagInBasis_iff {d : ℕ} (U S : Matrix (Fin d) (Fin d) ℝ) :
    IsDiagInBasis U S ↔ ∀ i j : Fin d, i ≠ j → (U * S * Uᵀ) i j = 0 := Iff.rfl

/-- The $2$-Wasserstein distance $d_W(N(m_1, \Sigma_1), N(m_2, \Sigma_2))$ between two
$d$-dimensional Gaussian distributions. -/
@[nolint defsWithUnderscore]
def wassersteinDistGaussian {d : ℕ} (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal

/-- Definitional unfolding of `wassersteinDistGaussian`. -/
theorem wassersteinDistGaussian_def {d : ℕ} (m₁ : EuclideanSpace ℝ (Fin d))
    (S₁ : Matrix (Fin d) (Fin d) ℝ) (m₂ : EuclideanSpace ℝ (Fin d))
    (S₂ : Matrix (Fin d) (Fin d) ℝ) :
    wassersteinDistGaussian m₁ S₁ m₂ S₂ =
      (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁)
        (multivariateGaussian m₂ S₂)).toReal := by rfl

/-! ### 3. Fourth-Order Regression Tensors, Contractions, and Symmetrization -/

/-- Fourth-order real regression tensor $\mathbb{A} \in \mathbb{R}^{d_1 \times (d_1+1) \times
d_2 \times (d_2+1)}$. -/
@[nolint defsWithUnderscore]
abbrev Tensor4 (d₁ d₂ : ℕ) : Type :=
  Fin d₁ → Fin (d₁ + 1) → Fin d₂ → Fin (d₂ + 1) → ℝ

/-- Four-way outer product $(a_1 \circ a_2 \circ a_3 \circ a_4)[p, q, r, s] =
a_1[p] a_2[q] a_3[r] a_4[s]$. -/
@[nolint defsWithUnderscore]
def outerProd4 {d₁ d₂ : ℕ} (a₁ : Fin d₁ → ℝ) (a₂ : Fin (d₁ + 1) → ℝ) (a₃ : Fin d₂ → ℝ)
    (a₄ : Fin (d₂ + 1) → ℝ) : Tensor4 d₁ d₂ :=
  fun p q r s ↦ a₁ p * a₂ q * a₃ r * a₄ s

@[simp]
theorem outerProd4_apply {d₁ d₂ : ℕ} (a₁ : Fin d₁ → ℝ) (a₂ : Fin (d₁ + 1) → ℝ)
    (a₃ : Fin d₂ → ℝ) (a₄ : Fin (d₂ + 1) → ℝ) (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂)
    (s : Fin (d₂ + 1)) :
    outerProd4 a₁ a₂ a₃ a₄ p q r s = a₁ p * a₂ q * a₃ r * a₄ s := by rfl

/-- Rank-$K$ CP tensor $\llbracket A_1, A_2, A_3, A_4 \rrbracket =
\sum_{k=1}^K a_1^{(k)} \circ a_2^{(k)} \circ a_3^{(k)} \circ a_4^{(k)}$. -/
@[nolint defsWithUnderscore]
def cpTensor4 {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : Tensor4 d₁ d₂ :=
  ∑ k : Fin K, outerProd4 (A₁.col k) (A₂.col k) (A₃.col k) (A₄.col k)

/-- Definitional unfolding of `cpTensor4`. -/
theorem cpTensor4_def {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    cpTensor4 A₁ A₂ A₃ A₄ =
      ∑ k : Fin K, outerProd4 (A₁.col k) (A₂.col k) (A₃.col k) (A₄.col k) := by rfl

/-- Embed $(a, V) \in \Xi_d$ as an augmented $d \times (d+1)$ matrix $[a \mid V]$. -/
@[nolint defsWithUnderscore]
def xiToAugMat {d : ℕ} (x : XiSpace d) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun p q ↦ Fin.cases (x.a.ofLp p) (fun j ↦ x.V p j) q

@[simp]
theorem xiToAugMat_zero_col {d : ℕ} (x : XiSpace d) (p : Fin d) :
    xiToAugMat x p 0 = x.a.ofLp p := by rfl

@[simp]
theorem xiToAugMat_succ_col {d : ℕ} (x : XiSpace d) (p j : Fin d) :
    xiToAugMat x p j.succ = x.V p j := by rfl

/-- Reconstruct $(a, V) \in \Xi_d$ from a $d \times (d+1)$ matrix whose trailing $d \times d$
block is symmetric. -/
@[nolint defsWithUnderscore]
def augMatToXi {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (hsymm : ∀ r s : Fin d, C r s.succ = C s r.succ) : XiSpace d where
  a := WithLp.toLp 2 fun p ↦ C p 0
  V := Matrix.of fun r s ↦ C r s.succ
  symm := by
    ext r s
    exact hsymm s r

@[simp]
theorem augMatToXi_a {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (hsymm : ∀ r s : Fin d, C r s.succ = C s r.succ) (p : Fin d) :
    (augMatToXi C hsymm).a.ofLp p = C p 0 := by rfl

@[simp]
theorem augMatToXi_V {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ)
    (hsymm : ∀ r s : Fin d, C r s.succ = C s r.succ) (r s : Fin d) :
    (augMatToXi C hsymm).V r s = C r s.succ := by rfl

/-- Entrywise Frobenius inner product $\langle A_1, A_2 \rangle =
\sum_{p=1}^{d_1} \sum_{q=1}^{d_2} A_1[p, q] A_2[p, q]$ of two matrices. -/
@[nolint defsWithUnderscore]
def matInner {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₂) ℝ) : ℝ :=
  ∑ p : Fin d₁, ∑ q : Fin d₂, A₁ p q * A₂ p q

/-- Definitional unfolding of `matInner`. -/
theorem matInner_def {d₁ d₂ : ℕ} (A₁ A₂ : Matrix (Fin d₁) (Fin d₂) ℝ) :
    matInner A₁ A₂ = ∑ p : Fin d₁, ∑ q : Fin d₂, A₁ p q * A₂ p q := by rfl

/-- Mode-$(1,2)$ tensor contraction $\langle A, \mathbb{A} \rangle_2 \in \mathbb{R}^{d_2 \times
(d_2+1)}$ given by
$\langle A, \mathbb{A} \rangle_2[r, s] = \sum_{p,q} A[p, q] \mathbb{A}[p, q, r, s]$. -/
@[nolint defsWithUnderscore]
def tensorContract₂ {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin (d₁ + 1)) ℝ) (B : Tensor4 d₁ d₂) :
    Matrix (Fin d₂) (Fin (d₂ + 1)) ℝ :=
  Matrix.of fun r s ↦ ∑ p : Fin d₁, ∑ q : Fin (d₁ + 1), A p q * B p q r s

@[simp]
theorem tensorContract₂_apply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin (d₁ + 1)) ℝ)
    (B : Tensor4 d₁ d₂) (r : Fin d₂) (s : Fin (d₂ + 1)) :
    tensorContract₂ A B r s = ∑ p : Fin d₁, ∑ q : Fin (d₁ + 1), A p q * B p q r s := by rfl

/-- Transpose the trailing $d \times d$ block of an augmented matrix $C \in \mathbb{R}^{d \times
(d+1)}$: $C^*[r, 1] = C[r, 1]$ and $C^*[r, s+1] = C[s, r+1]$. -/
@[nolint defsWithUnderscore]
def symmAugMat {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ) : Matrix (Fin d) (Fin (d + 1)) ℝ :=
  Matrix.of fun r s ↦ Fin.cases (C r 0) (fun j ↦ C j r.succ) s

@[simp]
theorem symmAugMat_zero_col {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ) (r : Fin d) :
    symmAugMat C r 0 = C r 0 := by rfl

@[simp]
theorem symmAugMat_succ_col {d : ℕ} (C : Matrix (Fin d) (Fin (d + 1)) ℝ) (r j : Fin d) :
    symmAugMat C r j.succ = C j r.succ := by rfl

/-- Output-symmetrized fourth-order tensor $\mathbb{A}^*$ defined slicewise by
$\mathbb{A}^*[p, q, \cdot, \cdot] = \mathbb{A}[p, q, \cdot, \cdot]^*$. -/
@[nolint defsWithUnderscore]
def symmTensor4 {d₁ d₂ : ℕ} (A : Tensor4 d₁ d₂) : Tensor4 d₁ d₂ :=
  fun p q r s ↦ symmAugMat (Matrix.of fun r' s' ↦ A p q r' s') r s

@[simp]
theorem symmTensor4_zero_col {d₁ d₂ : ℕ} (A : Tensor4 d₁ d₂) (p : Fin d₁) (q : Fin (d₁ + 1))
    (r : Fin d₂) :
    symmTensor4 A p q r 0 = A p q r 0 := by rfl

@[simp]
theorem symmTensor4_succ_col {d₁ d₂ : ℕ} (A : Tensor4 d₁ d₂) (p : Fin d₁) (q : Fin (d₁ + 1))
    (r j : Fin d₂) :
    symmTensor4 A p q r j.succ = A p q j r.succ := by rfl

/-- Membership in the basic-model parameter space $\mathcal{B}$:
$\mathbb{B}[\cdot, \cdot, r, s+1] = \mathbb{B}[\cdot, \cdot, s, r+1]$ for all $r, s$. -/
@[expose, nolint defsWithUnderscore]
def IsBasicTensor {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) : Prop :=
  ∀ (p : Fin d₁) (q : Fin (d₁ + 1)) (r s : Fin d₂), B p q r s.succ = B p q s r.succ

/-- Definitional unfolding of `IsBasicTensor`. -/
@[simp]
theorem isBasicTensor_iff {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) :
    IsBasicTensor B ↔
      ∀ (p : Fin d₁) (q : Fin (d₁ + 1)) (r s : Fin d₂), B p q r s.succ = B p q s r.succ :=
  Iff.rfl

/-- Augmented matrix output $\langle [a \mid V], \mathbb{B} \rangle_2$ of the linear regression
operator $\Gamma_{\mathbb{B}}$. -/
@[nolint defsWithUnderscore]
def gammaAugMat {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (X : XiSpace d₁) :
    Matrix (Fin d₂) (Fin (d₂ + 1)) ℝ :=
  tensorContract₂ (xiToAugMat X) B

/-- Definitional unfolding of `gammaAugMat`. -/
theorem gammaAugMat_def {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (X : XiSpace d₁) :
    gammaAugMat B X = tensorContract₂ (xiToAugMat X) B := by rfl

/-- Linear regression operator $\Gamma_{\mathbb{B}} : \Xi_{d_1} \to \Xi_{d_2}$ for
$\mathbb{B} \in \mathcal{B}$. -/
@[nolint defsWithUnderscore]
def gammaLin {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) (X : XiSpace d₁) :
    XiSpace d₂ :=
  augMatToXi (gammaAugMat B X) fun r s ↦ by
    simp only [gammaAugMat_def, tensorContract₂_apply]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hB p q r s]

@[simp]
theorem gammaLin_a {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) (X : XiSpace d₁)
    (r : Fin d₂) :
    (gammaLin B hB X).a.ofLp r = gammaAugMat B X r 0 := by rfl

@[simp]
theorem gammaLin_V {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) (X : XiSpace d₁)
    (r s : Fin d₂) :
    (gammaLin B hB X).V r s = gammaAugMat B X r s.succ := by rfl

/-- Gaussian-to-Gaussian regression map
$\Gamma_{\mathcal{G}, \mathbb{B}} = \xi_{\nu_{2\oplus}} \circ \Gamma_{\mathbb{B}} \circ
\varphi_{\nu_{1\oplus}}$. -/
@[nolint defsWithUnderscore]
def gammaGaussian {d₁ d₂ : ℕ} (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B)
    (m : EuclideanSpace ℝ (Fin d₁)) (S : Matrix (Fin d₁) (Fin d₁) ℝ) :
    EuclideanSpace ℝ (Fin d₂) × Matrix (Fin d₂) (Fin d₂) ℝ :=
  gaussianExpMap m₂Star S₂Star (gammaLin B hB (gaussianLogMap m₁Star S₁Star m S))

/-- Definitional unfolding of `gammaGaussian`. -/
theorem gammaGaussian_def {d₁ d₂ : ℕ} (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B)
    (m : EuclideanSpace ℝ (Fin d₁)) (S : Matrix (Fin d₁) (Fin d₁) ℝ) :
    gammaGaussian m₁Star S₁Star m₂Star S₂Star B hB m S =
      gaussianExpMap m₂Star S₂Star (gammaLin B hB (gaussianLogMap m₁Star S₁Star m S)) := by rfl

/-- Symmetrized rank-$K$ tensor $(\llbracket A_1, A_2, A_3, A_4 \rrbracket +
\llbracket A_1, A_2, A_3, A_4 \rrbracket^*) / 2$. -/
@[nolint defsWithUnderscore]
def blockTensor4 {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : Tensor4 d₁ d₂ :=
  (1 / 2 : ℝ) • (cpTensor4 A₁ A₂ A₃ A₄ + symmTensor4 (cpTensor4 A₁ A₂ A₃ A₄))

/-- Definitional unfolding of `blockTensor4`. -/
theorem blockTensor4_def {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockTensor4 A₁ A₂ A₃ A₄ =
      (1 / 2 : ℝ) • (cpTensor4 A₁ A₂ A₃ A₄ + symmTensor4 (cpTensor4 A₁ A₂ A₃ A₄)) := by rfl

/-- Membership in the low-rank parameter space $\mathcal{B}_{\mathrm{low}}$ of symmetrized
rank-$K$ CP tensors. -/
@[expose, nolint defsWithUnderscore]
def IsLowRankTensor {d₁ d₂ : ℕ} (K : ℕ) (B : Tensor4 d₁ d₂) : Prop :=
  ∃ (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ),
    B = blockTensor4 A₁ A₂ A₃ A₄

/-- Definitional unfolding of `IsLowRankTensor`. -/
@[simp]
theorem isLowRankTensor_iff {d₁ d₂ : ℕ} (K : ℕ) (B : Tensor4 d₁ d₂) :
    IsLowRankTensor K B ↔
      ∃ (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
        (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ),
        B = blockTensor4 A₁ A₂ A₃ A₄ := Iff.rfl

/-! ### 4. Empirical Risk, Block Relaxation, Sampled Proxies, and Boundary Projection -/

/-- Empirical Fréchet risk $n^{-1} \sum_{i=1}^n d_W^2(\mu, \nu_{ji})$ for computing empirical
Gaussian Fréchet means. -/
@[nolint defsWithUnderscore]
def frechetRiskEmpirical {d n : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ms : Fin n → EuclideanSpace ℝ (Fin d))
    (Ss : Fin n → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, wassersteinDistGaussian m S (ms i) (Ss i) ^ 2

/-- Definitional unfolding of `frechetRiskEmpirical`. -/
theorem frechetRiskEmpirical_def {d n : ℕ} (m : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (ms : Fin n → EuclideanSpace ℝ (Fin d))
    (Ss : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    frechetRiskEmpirical m S ms Ss =
      (n : ℝ)⁻¹ * ∑ i : Fin n, wassersteinDistGaussian m S (ms i) (Ss i) ^ 2 := by rfl

/-- Empirical least-squares objective $\sum_{i=1}^n \|Y_i - \Gamma_{\mathbb{B}}(X_i)\|_{(m_{2*},
\Sigma_{2*})}^2$ on $\Xi_{d_2}$. -/
@[nolint defsWithUnderscore]
def lsqObjective {d₁ d₂ n : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) : ℝ :=
  ∑ i : Fin n, xiNormSq m₂Star S₂Star (Ys i - gammaLin B hB (Xs i))

/-- Definitional unfolding of `lsqObjective`. -/
theorem lsqObjective_def {d₁ d₂ n : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (B : Tensor4 d₁ d₂) (hB : IsBasicTensor B) :
    lsqObjective m₂Star S₂Star Xs Ys B hB =
      ∑ i : Fin n, xiNormSq m₂Star S₂Star (Ys i - gammaLin B hB (Xs i)) := by rfl

/-- `blockTensor4` always satisfies `IsBasicTensor`. -/
theorem blockTensor4_isBasicTensor {d₁ d₂ K : ℕ} (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    IsBasicTensor (blockTensor4 A₁ A₂ A₃ A₄) := by
  intro p q r s
  simp only [blockTensor4_def, Pi.smul_apply, Pi.add_apply, symmTensor4_succ_col, smul_eq_mul]
  ring

/-- Block-relaxation objective $\ell(A_1, A_2, A_3, A_4) =
\sum_{i=1}^n \|\tilde{Y}_i - \Gamma_{(\mathbb{A}+\mathbb{A}^*)/2}(\tilde{X}_i)\|_{(m_{2*},
\Sigma_{2*})}^2$ for the rank-$K$ model. -/
@[nolint defsWithUnderscore]
def blockObjective {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : ℝ :=
  lsqObjective m₂Star S₂Star Xs Ys (blockTensor4 A₁ A₂ A₃ A₄)
    (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄)

/-- Definitional unfolding of `blockObjective`. -/
theorem blockObjective_def {d₁ d₂ n K : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Xs : Fin n → XiSpace d₁)
    (Ys : Fin n → XiSpace d₂) (A₁ : Matrix (Fin d₁) (Fin K) ℝ)
    (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ) (A₃ : Matrix (Fin d₂) (Fin K) ℝ)
    (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    blockObjective m₂Star S₂Star Xs Ys A₁ A₂ A₃ A₄ =
      lsqObjective m₂Star S₂Star Xs Ys (blockTensor4 A₁ A₂ A₃ A₄)
        (blockTensor4_isBasicTensor A₁ A₂ A₃ A₄) := by rfl

/-- Sample mean $\hat{\mu} = N^{-1} \sum_{m=1}^N W_m$ of $N$ vectors in $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def sampleMean {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ m : Fin N, W m

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleMean W = (N : ℝ)⁻¹ • ∑ m : Fin N, W m := by rfl

/-- Sample covariance matrix $\hat{\Sigma} = N^{-1} \sum_{m=1}^N (W_m - \hat{\mu})(W_m -
\hat{\mu})^\top$ of $N$ vectors in $\mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def sampleCov {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (N : ℝ)⁻¹ • ∑ m : Fin N,
    Matrix.vecMulVec (W m - sampleMean W).ofLp (W m - sampleMean W).ofLp

/-- Definitional unfolding of `sampleCov`. -/
theorem sampleCov_def {d N : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin d)) :
    sampleCov W = (N : ℝ)⁻¹ • ∑ m : Fin N,
      Matrix.vecMulVec (W m - sampleMean W).ofLp (W m - sampleMean W).ofLp := by rfl

/-- Boundary projection factor $\eta = \max\{\eta \in [0, 1] : \eta V + I_d \succeq 0\}$
mapping out-of-range tangent elements onto the boundary of
$\varphi_{\mu_*}\mathcal{G}(\mathbb{R}^d)$. -/
@[nolint defsWithUnderscore]
def boundaryProjFactor {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup {η : ℝ | η ∈ Set.Icc (0 : ℝ) 1 ∧ (η • V + 1).PosSemidef}

/-- Definitional unfolding of `boundaryProjFactor`. -/
theorem boundaryProjFactor_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) :
    boundaryProjFactor V = sSup {η : ℝ | η ∈ Set.Icc (0 : ℝ) 1 ∧ (η • V + 1).PosSemidef} := by rfl

/-- Boundary projection $\eta \cdot y \in \Xi_d$ of a fitted tangent element $y$. -/
@[nolint defsWithUnderscore]
def boundaryProjXi {d : ℕ} (y : XiSpace d) : XiSpace d :=
  boundaryProjFactor y.V • y

/-- Definitional unfolding of `boundaryProjXi`. -/
theorem boundaryProjXi_def {d : ℕ} (y : XiSpace d) :
    boundaryProjXi y = boundaryProjFactor y.V • y := by rfl

/-- In-sample Wasserstein prediction error
$\mathcal{R}_n(\Gamma_{\mathcal{G}, \tilde{\mathbb{B}}}, \Gamma_{\mathcal{G}, \mathbb{B}_0}) =
\sqrt{n^{-1} \sum_{i=1}^n d_W^2(\Gamma_{\mathcal{G}, \tilde{\mathbb{B}}}(\nu_{1i}),
\Gamma_{\mathcal{G}, \mathbb{B}_0}(\nu_{1i}))}$. -/
@[nolint defsWithUnderscore]
def inSampleWassersteinRisk {d₁ d₂ n : ℕ} (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Bhat : Tensor4 d₁ d₂) (hBhat : IsBasicTensor Bhat)
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsBasicTensor B₀) (ms : Fin n → EuclideanSpace ℝ (Fin d₁))
    (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
    wassersteinDistGaussian
      (gammaGaussian m₁Star S₁Star m₂Star S₂Star Bhat hBhat (ms i) (Ss i)).1
      (gammaGaussian m₁Star S₁Star m₂Star S₂Star Bhat hBhat (ms i) (Ss i)).2
      (gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀ hB₀ (ms i) (Ss i)).1
      (gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀ hB₀ (ms i) (Ss i)).2 ^ 2)

/-- Definitional unfolding of `inSampleWassersteinRisk`. -/
theorem inSampleWassersteinRisk_def {d₁ d₂ n : ℕ} (m₁Star : EuclideanSpace ℝ (Fin d₁))
    (S₁Star : Matrix (Fin d₁) (Fin d₁) ℝ) (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (Bhat : Tensor4 d₁ d₂) (hBhat : IsBasicTensor Bhat)
    (B₀ : Tensor4 d₁ d₂) (hB₀ : IsBasicTensor B₀) (ms : Fin n → EuclideanSpace ℝ (Fin d₁))
    (Ss : Fin n → Matrix (Fin d₁) (Fin d₁) ℝ) :
    inSampleWassersteinRisk m₁Star S₁Star m₂Star S₂Star Bhat hBhat B₀ hB₀ ms Ss =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n,
        wassersteinDistGaussian
          (gammaGaussian m₁Star S₁Star m₂Star S₂Star Bhat hBhat (ms i) (Ss i)).1
          (gammaGaussian m₁Star S₁Star m₂Star S₂Star Bhat hBhat (ms i) (Ss i)).2
          (gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀ hB₀ (ms i) (Ss i)).1
          (gammaGaussian m₁Star S₁Star m₂Star S₂Star B₀ hB₀ (ms i) (Ss i)).2 ^ 2) := by rfl

/-! ### 5. Identifiability Spaces and Half-Vectorization -/

/-- Identified basic-model parameter space $\mathcal{B}^*$: tensors $\mathbb{B} \in \mathcal{B}$
satisfying the lower-triangular zero constraint $\mathbb{B}[p, q, r, s] = 0$ for
$p + 2 \le q \le d_1 + 1$ (0-indexed: `p.1 + 1 < q.1`). -/
@[expose, nolint defsWithUnderscore]
def IsIdentBasicTensor {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) : Prop :=
  IsBasicTensor B ∧
    ∀ (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂) (s : Fin (d₂ + 1)),
      p.1 + 1 < q.1 → B p q r s = 0

/-- Definitional unfolding of `IsIdentBasicTensor`. -/
@[simp]
theorem isIdentBasicTensor_iff {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) :
    IsIdentBasicTensor B ↔
      IsBasicTensor B ∧
        ∀ (p : Fin d₁) (q : Fin (d₁ + 1)) (r : Fin d₂) (s : Fin (d₂ + 1)),
          p.1 + 1 < q.1 → B p q r s = 0 := Iff.rfl

/-- First-row unit scaling constraint
$a_1^{(k)}[1] = a_2^{(k)}[1] = a_3^{(k)}[1] = a_4^{(k)}[1] = 1$ fixing the scaling indeterminacy of
the rank-$K$ CP factors. -/
@[expose, nolint defsWithUnderscore]
def IsScaledFactorMatrices {d₁ d₂ K : ℕ} [NeZero d₁] [NeZero d₂]
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : Prop :=
  ∀ k : Fin K, A₁ 0 k = 1 ∧ A₂ 0 k = 1 ∧ A₃ 0 k = 1 ∧ A₄ 0 k = 1

/-- Definitional unfolding of `IsScaledFactorMatrices`. -/
@[simp]
theorem isScaledFactorMatrices_iff {d₁ d₂ K : ℕ} [NeZero d₁] [NeZero d₂]
    (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) :
    IsScaledFactorMatrices A₁ A₂ A₃ A₄ ↔
      ∀ k : Fin K, A₁ 0 k = 1 ∧ A₂ 0 k = 1 ∧ A₃ 0 k = 1 ∧ A₄ 0 k = 1 := Iff.rfl

/-- Strict descending order on the last-row entries
$a_4^{(1)}[d_2+1] > \dots > a_4^{(K)}[d_2+1] > a_3^{(1)}[d_2] > \dots > a_3^{(K)}[d_2]$
fixing the permutation indeterminacy of the rank-$2K$ symmetzed CP expansion. -/
@[expose, nolint defsWithUnderscore]
def IsOrderedFactorMatrices {d₂ K : ℕ} [NeZero d₂]
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ) : Prop :=
  let lastIdx₃ : Fin d₂ := ⟨d₂ - 1, Nat.sub_lt (NeZero.pos d₂) Nat.one_pos⟩
  let lastIdx₄ : Fin (d₂ + 1) := Fin.last d₂
  (∀ k₁ k₂ : Fin K, k₁ < k₂ → A₄ lastIdx₄ k₂ < A₄ lastIdx₄ k₁) ∧
  (∀ k₁ k₂ : Fin K, A₃ lastIdx₃ k₂ < A₄ lastIdx₄ k₁) ∧
  (∀ k₁ k₂ : Fin K, k₁ < k₂ → A₃ lastIdx₃ k₂ < A₃ lastIdx₃ k₁)

/-- Identified low-rank parameter space $\mathcal{B}_{\mathrm{low}}^*$. -/
@[expose, nolint defsWithUnderscore]
def IsIdentLowRankTensor {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] (K : ℕ) (B : Tensor4 d₁ d₂) : Prop :=
  ∃ (A₁ : Matrix (Fin d₁) (Fin K) ℝ) (A₂ : Matrix (Fin (d₁ + 1)) (Fin K) ℝ)
    (A₃ : Matrix (Fin d₂) (Fin K) ℝ) (A₄ : Matrix (Fin (d₂ + 1)) (Fin K) ℝ),
    B = blockTensor4 A₁ A₂ A₃ A₄ ∧
      IsScaledFactorMatrices A₁ A₂ A₃ A₄ ∧
      IsOrderedFactorMatrices A₃ A₄

/-- Free lower-triangular index set $\{(p, q) \in \mathrm{Fin}\,d \times \mathrm{Fin}(d+1) :
q \le p + 1\}$ of cardinality $d(d+3)/2$ parametrizing $\Xi_d$. -/
@[nolint defsWithUnderscore]
abbrev freeAugIdx (d : ℕ) : Type :=
  {pq : Fin d × Fin (d + 1) // pq.2.1 ≤ pq.1.1 + 1}

/-- Half-vectorization $\mathrm{vech}^*(A)$ restricting an augmented matrix $A \in \mathbb{R}^{d
\times (d+1)}$ to its $d(d+3)/2$ lower-triangular coordinates $q \le p + 1$. -/
@[nolint defsWithUnderscore]
def vechStar {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ) : freeAugIdx d → ℝ :=
  fun idx ↦ A idx.1.1 idx.1.2

@[simp]
theorem vechStar_apply {d : ℕ} (A : Matrix (Fin d) (Fin (d + 1)) ℝ) (idx : freeAugIdx d) :
    vechStar A idx = A idx.1.1 idx.1.2 := by rfl

/-- Inverse half-vectorization reconstructing $(a, V) \in \Xi_d$ from its $d(d+3)/2$ free
coordinates. -/
@[nolint defsWithUnderscore]
def vechStarInv {d : ℕ} (z : freeAugIdx d → ℝ) : XiSpace d where
  a := WithLp.toLp 2 fun p ↦ z ⟨(p, 0), Nat.zero_le _⟩
  V := Matrix.of fun r s ↦
    if h : s.1 ≤ r.1 then
      z ⟨(r, s.succ), Nat.succ_le_succ h⟩
    else
      z ⟨(s, r.succ), Nat.succ_le_succ (Nat.le_of_not_ge h)⟩
  symm := by
    ext r s
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h1 : r.1 ≤ s.1
    · by_cases h2 : s.1 ≤ r.1
      · have hrs : r = s := Fin.ext (Nat.le_antisymm h1 h2)
        subst hrs; simp
      · simp [h1, h2]
    · have h2 : s.1 ≤ r.1 := Nat.le_of_not_ge h1
      simp [h1, h2]

@[simp]
theorem vechStarInv_a {d : ℕ} (z : freeAugIdx d → ℝ) (p : Fin d) :
    (vechStarInv z).a.ofLp p = z ⟨(p, 0), Nat.zero_le _⟩ := by rfl

@[simp]
theorem vechStarInv_V_of_le {d : ℕ} (z : freeAugIdx d → ℝ) {r s : Fin d} (hrs : s.1 ≤ r.1) :
    (vechStarInv z).V r s = z ⟨(r, s.succ), Nat.succ_le_succ hrs⟩ := by
  have hrs' : s ≤ r := hrs
  simp [vechStarInv, hrs']

/-- Tensor vectorization $\mathrm{vec}^*(\mathbb{B})$ extracting the $d_1(d_1+3)d_2(d_2+3)/4$
free coordinates of $\mathbb{B} \in \mathcal{B}^*$. -/
@[nolint defsWithUnderscore]
def vecStar {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) : freeAugIdx d₁ × freeAugIdx d₂ → ℝ :=
  fun idx ↦ B idx.1.1.1 idx.1.1.2 idx.2.1.1 idx.2.1.2

@[simp]
theorem vecStar_apply {d₁ d₂ : ℕ} (B : Tensor4 d₁ d₂) (idx : freeAugIdx d₁ × freeAugIdx d₂) :
    vecStar B idx = B idx.1.1.1 idx.1.1.2 idx.2.1.1 idx.2.1.2 := by rfl

/-- Inverse tensor vectorization reconstructing the unique tensor $\mathbb{B}(\theta) \in
\mathcal{B}^*$ from $\theta \in \mathbb{R}^{d_1(d_1+3)d_2(d_2+3)/4}$. -/
@[expose, nolint defsWithUnderscore]
def vecStarInv {d₁ d₂ : ℕ} (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) : Tensor4 d₁ d₂ :=
  fun p q r s ↦
    if hq : q.1 ≤ p.1 + 1 then
      Fin.cases
        (θ (⟨(p, q), hq⟩, ⟨(r, 0), Nat.zero_le _⟩))
        (fun j ↦
          if hj : j.1 ≤ r.1 then
            θ (⟨(p, q), hq⟩, ⟨(r, j.succ), Nat.succ_le_succ hj⟩)
          else
            θ (⟨(p, q), hq⟩, ⟨(j, r.succ), Nat.succ_le_succ (Nat.le_of_not_ge hj)⟩))
        s
    else
      0

/-- `vecStarInv θ` always belongs to the identified parameter space $\mathcal{B}^*$. -/
theorem vecStarInv_isIdentBasicTensor {d₁ d₂ : ℕ}
    (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    IsIdentBasicTensor (vecStarInv θ) := by
  refine ⟨fun p q r s ↦ ?_, fun p q r s hq ↦ ?_⟩
  · simp only [vecStarInv]
    by_cases hqp : q.1 ≤ p.1 + 1
    · simp only [hqp, ↓reduceDIte, Fin.cases_succ]
      by_cases hrs : s.1 ≤ r.1
      · by_cases hsr : r.1 ≤ s.1
        · have heq : r = s := Fin.ext (Nat.le_antisymm hsr hrs)
          subst heq; simp
        · simp [hrs, hsr]
      · have hsr : r.1 ≤ s.1 := Nat.le_of_not_ge hrs
        simp [hrs, hsr]
    · simp [hqp]
  · have hnot : ¬ q.1 ≤ p.1 + 1 := Nat.not_le.mpr hq
    simp [vecStarInv, hnot]

/-- `vecStarInv θ` satisfies the basic symmetry predicate `IsBasicTensor`. -/
theorem vecStarInv_isBasicTensor {d₁ d₂ : ℕ}
    (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ) :
    IsBasicTensor (vecStarInv θ) :=
  (isIdentBasicTensor_iff _).mp (vecStarInv_isIdentBasicTensor θ) |>.1

/-- M-estimation squared-residual criterion
$m_\theta(\mathrm{vech}^*(X), \mathrm{vech}^*(Y)) =
\|\mathrm{vech}^*(Y) - \mathrm{vech}^*(\langle X, \mathbb{B}(\theta) \rangle_2)\|_{(m_{2\oplus},
\Sigma_{2\oplus})}^2$. -/
@[nolint defsWithUnderscore]
def mCriterion {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ)
    (zX : freeAugIdx d₁ → ℝ) (zY : freeAugIdx d₂ → ℝ) : ℝ :=
  xiNormSq m₂Star S₂Star
    (vechStarInv zY - gammaLin (vecStarInv θ) (vecStarInv_isBasicTensor θ) (vechStarInv zX))

/-- Definitional unfolding of `mCriterion`. -/
theorem mCriterion_def {d₁ d₂ : ℕ} (m₂Star : EuclideanSpace ℝ (Fin d₂))
    (S₂Star : Matrix (Fin d₂) (Fin d₂) ℝ) (θ : freeAugIdx d₁ × freeAugIdx d₂ → ℝ)
    (zX : freeAugIdx d₁ → ℝ) (zY : freeAugIdx d₂ → ℝ) :
    mCriterion m₂Star S₂Star θ zX zY =
      xiNormSq m₂Star S₂Star
        (vechStarInv zY -
          gammaLin (vecStarInv θ) (vecStarInv_isBasicTensor θ) (vechStarInv zX)) := by rfl

end Papers.arxiv_2307_06137

end
