module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Fully Lifted Bilinear Random Processes, Nested Moment Cascades, and Gibbs Weights

This module defines the canonical Gaussian laws, bilinearly indexed interpolating Hamiltonian,
nested fractional moment cascade, reweighting operators, and replica Gibbs weights from
`arXiv:2311.18092v1` (`nflgscompxy.tex`).

All random objects are modeled directly on canonical shared carriers:
- Index vectors in `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with Euclidean `L²`
  norm `‖·‖` and inner product `⟪·, ·⟫_ℝ`.
- Random coupling matrix `G : Matrix (Fin m) (Fin n) ℝ` distributed according to the standard
  matrix normal law `TauCeti.Probability.matrixNormalMeasure 0 1 1` (i.i.d. `gaussianReal 0 1`
  entries), acting via `Matrix.toEuclideanLin`.
- Auxiliary level-`k` Gaussian triples `(u^{(4,k)}, u^{(2,k)}, h^{(k)})` in
  `ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)` distributed according to the product
  of `ProbabilityTheory.gaussianReal` and isotropic `ProbabilityTheory.multivariateGaussian` laws.

## Main declarations

- `Papers.arxiv_2311_18092.LevelSample`, `Papers.arxiv_2311_18092.matrixStdGaussian`,
  `Papers.arxiv_2311_18092.isoVecGaussian`, `Papers.arxiv_2311_18092.levelGaussian`,
  `Papers.arxiv_2311_18092.levelMeasure`: canonical Gaussian carriers and laws, together with
  measure-preserving equivalences to finite product `gaussianReal` measures.
- `Papers.arxiv_2311_18092.bilinearProcess`, `Papers.arxiv_2311_18092.u1Norm`,
  `Papers.arxiv_2311_18092.u3Norm`, `Papers.arxiv_2311_18092.bProcess`,
  `Papers.arxiv_2311_18092.dProcess`, `Papers.arxiv_2311_18092.boltzmannWeight`,
  `Papers.arxiv_2311_18092.innerPartition`, `Papers.arxiv_2311_18092.partitionZ`: bilinearly
  indexed interpolating process $D_0^{(i_1, i_2)}$, normalized coordinates, Boltzmann weights
  $A^{(i_1, i_2)}$, inner sums $C^{(i_1)}$, and partition sum $Z$.
- `Papers.arxiv_2311_18092.sampleFreeEnergy`, `Papers.arxiv_2311_18092.coupledFreeEnergy`,
  `Papers.arxiv_2311_18092.zetaCascade`, `Papers.arxiv_2311_18092.expectOuter`,
  `Papers.arxiv_2311_18092.psiInterp`: sample free energy $f$, coupled free energy $\xi$,
  $r$-level moment cascade $\zeta_k$, and fully lifted interpolating functional $\psi$.
- `Papers.arxiv_2311_18092.phiOp`, `Papers.arxiv_2311_18092.phiChain`,
  `Papers.arxiv_2311_18092.gamma0`, `Papers.arxiv_2311_18092.gamma02Base`,
  `Papers.arxiv_2311_18092.gamma01`, `Papers.arxiv_2311_18092.gamma02`,
  `Papers.arxiv_2311_18092.gamma02Printed`, `Papers.arxiv_2311_18092.gammaPair`: nested
  reweighting operators $\Phi_{\mathcal{U}_k}$ and single- and two-replica Gibbs weights.
- `Papers.arxiv_2311_18092.phiTerm`, `Papers.arxiv_2311_18092.phi01Term`,
  `Papers.arxiv_2311_18092.phi02Term`, `Papers.arxiv_2311_18092.phi02TermPrinted`: overlap
  functionals appearing in the $t$-derivative of $\psi$.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`):
  - `\label{eq:genanal1}`, `\label{eq:genanal2}`: `sampleFreeEnergy`, `coupledFreeEnergy`.
  - `\label{eq:genanal3}`–`\label{eq:genanal7}`, `\label{eq:lev2genanal3}`–
    `\label{eq:lev2genanal7}`, `\label{eq:rthlev2genanal3}`–`\label{eq:rthlev2genanal7b}`,
    `\label{eq:thm3eq2}`: `bilinearProcess`, `u1Norm`, `u3Norm`, `bProcess`,
    `dProcess`, `boltzmannWeight`, `innerPartition`, `partitionZ`, `zetaCascade`, `psiInterp`.
  - `\label{eq:genAanal19e}`–`\label{eq:genAanal19f}`, `\label{eq:lev2genAanal19d2}`–
    `\label{eq:lev2genAanal19f}`,
    `\label{eq:thm3eq4}`: `phiOp`, `phiChain`, `gamma0`, `gamma02Base`, `gamma01`, `gamma02`,
    `gammaPair`, `sum_gamma0_eq_one`.
  - `\label{eq:cpt8}`, `\label{eq:thm3eq5}`: `phiTerm`, `phi01Term`,
    `phi02Term`.

## Formalization Notes

In `\label{eq:genAanal19e1}`, and
`\label{eq:thm3eq4}`, the same-row weight $\gamma_{02}^{(r)}$ is written with
$\gamma_0(i_1, i_2) \times \gamma_0(i_1, p_2)$ (captured by `gamma02Printed`), which squares
$(C^{(i_1)})^s / Z$, whereas `\label{eq:liftgenAanal19d}` yields the normalized probability weight
$\gamma_0(i_1, i_2) (A^{(i_1, p_2)} / C^{(i_1)})$ (`gamma02Base`, `gamma02`). In
`\label{eq:cpt8}`, and `\label{eq:thm3eq5}`, summing $\Omega_G + \Omega_1 + \Omega_2 + \Omega_3$
gives a minus sign on $\phi_{02}^{(r)}$ (`phi02Term`), and `\label{eq:lev2cpt8}` additionally omits
the factor $(s - 1)$. See `README.md#formalization-notes` and `ErrataCounterexamples.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Canonical Gaussian measures and product-space bridges -/

/-- Type of a single auxiliary Gaussian level $\mathcal{U}_k = (u^{(4,k)}, u^{(2,k)}, h^{(k)})$
with scalar component in `ℝ` and vector components in `EuclideanSpace ℝ (Fin m)` and
`EuclideanSpace ℝ (Fin n)`. -/
abbrev LevelSample (m n : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)

/-- Standard Gaussian matrix law on `Matrix (Fin m) (Fin n) ℝ` with independent standard normal
entries, realized as `TauCeti.Probability.matrixNormalMeasure 0 1 1`. -/
noncomputable def matrixStdGaussian (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  TauCeti.Probability.matrixNormalMeasure 0 1 1

lemma matrixStdGaussian_def (m n : ℕ) :
    matrixStdGaussian m n = TauCeti.Probability.matrixNormalMeasure 0 1 1 := rfl

instance instIsProbabilityMeasureMatrixStdGaussian (m n : ℕ) :
    IsProbabilityMeasure (matrixStdGaussian m n) := by
  rw [matrixStdGaussian_def]; infer_instance

/-- Isotropic centered Gaussian law on `EuclideanSpace ℝ (Fin d)` with scalar entry variance
`max v 0` (via `v.toNNReal`), realized as `multivariateGaussian 0 ((v.toNNReal : ℝ) • 1)`. -/
noncomputable def isoVecGaussian (d : ℕ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 ((v.toNNReal : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))

lemma isoVecGaussian_def (d : ℕ) (v : ℝ) :
    isoVecGaussian d v =
      multivariateGaussian 0 ((v.toNNReal : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

instance instIsProbabilityMeasureIsoVecGaussian (d : ℕ) (v : ℝ) :
    IsProbabilityMeasure (isoVecGaussian d v) := by
  rw [isoVecGaussian_def]; infer_instance

/-- Joint centered Gaussian law of an auxiliary level $(u^{(4)}, u^{(2)}, h)$ with variances
`v₄`, `v₂`, and `v₃` (clamped via `toNNReal` when nonpositive). -/
noncomputable def levelGaussian (m n : ℕ) (v₄ v₂ v₃ : ℝ) : Measure (LevelSample m n) :=
  (gaussianReal 0 v₄.toNNReal).prod ((isoVecGaussian m v₂).prod (isoVecGaussian n v₃))

lemma levelGaussian_def (m n : ℕ) (v₄ v₂ v₃ : ℝ) :
    levelGaussian m n v₄ v₂ v₃ =
      (gaussianReal 0 v₄.toNNReal).prod ((isoVecGaussian m v₂).prod (isoVecGaussian n v₃)) := rfl

instance instIsProbabilityMeasureLevelGaussian (m n : ℕ) (v₄ v₂ v₃ : ℝ) :
    IsProbabilityMeasure (levelGaussian m n v₄ v₂ v₃) := by
  rw [levelGaussian_def]; infer_instance

/-- Canonical Gaussian law of the $k$-th auxiliary level $\mathcal{U}_{k+1}$ (`k : Fin (r + 1)`)
associated with variance sequences `p q : Fin (r + 2) → ℝ`, with component variances
`p_k q_k - p_{k+1} q_{k+1}`, `p_k - p_{k+1}`, and `q_k - q_{k+1}`. -/
noncomputable def levelMeasure (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ)
    (k : Fin (r + 1)) : Measure (LevelSample m n) :=
  levelGaussian m n
    (p k.castSucc * q k.castSucc - p k.succ * q k.succ)
    (p k.castSucc - p k.succ)
    (q k.castSucc - q k.succ)

lemma levelMeasure_def (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    levelMeasure m n p q k =
      levelGaussian m n
        (p k.castSucc * q k.castSucc - p k.succ * q k.succ)
        (p k.castSucc - p k.succ)
        (q k.castSucc - q k.succ) := rfl

instance instIsProbabilityMeasureLevelMeasure (m n : ℕ) {r : ℕ}
    (p q : Fin (r + 2) → ℝ) (k : Fin (r + 1)) :
    IsProbabilityMeasure (levelMeasure m n p q k) := by
  rw [levelMeasure_def]; infer_instance

/-- Pushing the i.i.d. product measure `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 v.toNNReal)`
forward along `WithLp.toLp 2` yields `isoVecGaussian d v`. -/
theorem map_toLp_pi_gaussianReal (d : ℕ) (v : ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v.toNNReal).map (WithLp.toLp 2) =
      isoVecGaussian d v := by
  rw [isoVecGaussian_def]
  have hpsd : ((v.toNNReal : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (NNReal.coe_nonneg v.toNNReal)
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d))
  ext t
  rw [charFun_pi, charFun_multivariateGaussian hpsd]
  simp_rw [charFun_gaussianReal]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_zero,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  have hdot : t.ofLp ⬝ᵥ ((v.toNNReal : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ t.ofLp =
      ∑ i : Fin d, (v.toNNReal : ℝ) * t.ofLp i ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdot]
  simp [Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

/-- Coordinatewise `MeasurePreserving` equivalence from `Fin d → ℝ` with i.i.d.
`gaussianReal 0 v.toNNReal` coordinates onto `isoVecGaussian d v`. -/
theorem measurePreserving_toLp_isoVecGaussian (d : ℕ) (v : ℝ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v.toNNReal)
      (isoVecGaussian d v) :=
  ⟨(MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable, map_toLp_pi_gaussianReal d v⟩

/-- Measurable equivalence reshaping `(Fin n × Fin m) → ℝ` into `Matrix (Fin m) (Fin n) ℝ` via
column-stacking indices `(col, row)`. -/
def piToMatrixMeasurableEquiv (m n : ℕ) :
    (Fin n × Fin m → ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
  (MeasurableEquiv.toLp 2 (Fin n × Fin m → ℝ)).trans (TauCeti.matrixVecMeasurableEquiv 2).symm

@[simp]
lemma piToMatrixMeasurableEquiv_apply (m n : ℕ) (g : Fin n × Fin m → ℝ) (j : Fin m) (a : Fin n) :
    piToMatrixMeasurableEquiv m n g j a = g (a, j) := by
  simp [piToMatrixMeasurableEquiv, TauCeti.matrixVecMeasurableEquiv_symm_apply]

/-- Measure-preserving equivalence from i.i.d. `gaussianReal 0 1` entries on `Fin n × Fin m → ℝ`
onto `matrixStdGaussian m n`. -/
theorem measurePreserving_piToMatrix (m n : ℕ) :
    MeasurePreserving (piToMatrixMeasurableEquiv m n)
      (Measure.pi fun _ : Fin n × Fin m ↦ gaussianReal 0 1)
      (matrixStdGaussian m n) := by
  refine ⟨(piToMatrixMeasurableEquiv m n).measurable, ?_⟩
  have h0 : WithLp.toLp 2 (0 : Matrix (Fin m) (Fin n) ℝ).vec = 0 := by ext ⟨a, j⟩; rfl
  rw [matrixStdGaussian_def,
    TauCeti.Probability.matrixNormalMeasure_of_posSemidef 0
      Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, h0, multivariateGaussian_zero_one]
  dsimp only [piToMatrixMeasurableEquiv, MeasurableEquiv.coe_trans]
  rw [← Measure.map_map (TauCeti.matrixVecMeasurableEquiv 2).symm.measurable
    (MeasurableEquiv.toLp 2 _).measurable]
  congr 1
  exact map_pi_eq_stdGaussian

/-! ### 2. Bilinearly indexed interpolating process and partition cascade -/

/-- Coordinate expansion of the Euclidean bilinear form `⟪y, G.toEuclideanLin x⟫_ℝ`. -/
lemma inner_toEuclideanLin_eq_sum {m n : ℕ} (y : EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪y, G.toEuclideanLin x⟫_ℝ = ∑ j : Fin m, ∑ a : Fin n, y.ofLp j * G j a * x.ofLp a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hGx : (G.toEuclideanLin x).ofLp j = ∑ a : Fin n, G j a * x.ofLp a := by
    rw [Matrix.toLpLin_apply]; rfl
  rw [hGx, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The bilinearly indexed interpolating Gaussian field $D_0^{(i_1, i_2)}(t)$ across $r + 1$
auxiliary Gaussian levels. -/
noncomputable def bilinearProcess {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  Real.sqrt t * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
    Real.sqrt (1 - t) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ +
    Real.sqrt t * ‖x i₁‖ * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) +
    Real.sqrt (1 - t) * ‖y i₂‖ * ⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ

lemma bilinearProcess_def {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    bilinearProcess x y t G U i₁ i₂ =
      Real.sqrt t * ⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
        Real.sqrt (1 - t) * ‖x i₁‖ * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ +
        Real.sqrt t * ‖x i₁‖ * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) +
        Real.sqrt (1 - t) * ‖y i₂‖ * ⟪∑ k : Fin (r + 1), (U k).2.2, x i₁⟫_ℝ := rfl

/-- Normalized vector $u^{(i_1, 1)} = G x^{(i_1)} / \|x^{(i_1)}\|_2$ on
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def u1Norm {I₁ : Type*} {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin m) (Fin n) ℝ) (i₁ : I₁) :
    EuclideanSpace ℝ (Fin m) :=
  (‖x i₁‖)⁻¹ • G.toEuclideanLin (x i₁)

lemma u1Norm_def {I₁ : Type*} {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (G : Matrix (Fin m) (Fin n) ℝ) (i₁ : I₁) :
    u1Norm x G i₁ = (‖x i₁‖)⁻¹ • G.toEuclideanLin (x i₁) := rfl

/-- Normalized scalar $u^{(i_1, 3, k)} = \langle h^{(k)}, x^{(i_1)} \rangle / \|x^{(i_1)}\|_2$. -/
noncomputable def u3Norm {I₁ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (k : Fin (r + 1)) : ℝ :=
  ⟪(U k).2.2, x i₁⟫_ℝ / ‖x i₁‖

lemma u3Norm_def {I₁ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (k : Fin (r + 1)) :
    u3Norm x U i₁ k = ⟪(U k).2.2, x i₁⟫_ℝ / ‖x i₁‖ := rfl

/-- Normalized intermediate bilinear process $B^{(i_1, i_2)}$. -/
noncomputable def bProcess {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  Real.sqrt t * ⟪y i₂, u1Norm x G i₁⟫_ℝ +
    Real.sqrt (1 - t) * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ

lemma bProcess_def {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    bProcess x y t G U i₁ i₂ =
      Real.sqrt t * ⟪y i₂, u1Norm x G i₁⟫_ℝ +
        Real.sqrt (1 - t) * ⟪y i₂, ∑ k : Fin (r + 1), (U k).2.1⟫_ℝ := rfl

/-- Normalized intermediate field $D^{(i_1, i_2)}$. -/
noncomputable def dProcess {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  bProcess x y t G U i₁ i₂ +
    Real.sqrt t * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) +
    Real.sqrt (1 - t) * ‖y i₂‖ * (∑ k : Fin (r + 1), u3Norm x U i₁ k)

lemma dProcess_def {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    dProcess x y t G U i₁ i₂ =
      bProcess x y t G U i₁ i₂ +
        Real.sqrt t * ‖y i₂‖ * (∑ k : Fin (r + 1), (U k).1) +
        Real.sqrt (1 - t) * ‖y i₂‖ * (∑ k : Fin (r + 1), u3Norm x U i₁ k) := rfl

/-- For any nonzero index vector `x i₁ ≠ 0`, rescaling `dProcess` by `β * ‖x i₁‖` recovers
`β * bilinearProcess`. -/
theorem mul_norm_dProcess_eq {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    {i₁ : I₁} (hx : x i₁ ≠ 0) (i₂ : I₂) :
    (β * ‖x i₁‖) * dProcess x y t G U i₁ i₂ = β * bilinearProcess x y t G U i₁ i₂ := by
  have hnorm : ‖x i₁‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [dProcess, bProcess, u1Norm, u3Norm, bilinearProcess, real_inner_smul_right,
    sum_inner, ← Finset.sum_div]
  field_simp [hnorm]

/-- Boltzmann weight $A^{(i_1, i_2)} = \exp(\beta D_0^{(i_1, i_2)})$. -/
noncomputable def boltzmannWeight {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  Real.exp (β * bilinearProcess x y t G U i₁ i₂)

lemma boltzmannWeight_def {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    boltzmannWeight x y β t G U i₁ i₂ = Real.exp (β * bilinearProcess x y t G U i₁ i₂) := rfl

lemma boltzmannWeight_pos {I₁ I₂ : Type*} {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    0 < boltzmannWeight x y β t G U i₁ i₂ :=
  Real.exp_pos _

/-- Inner partition sum $C^{(i_1)} = \sum_{i_2} A^{(i_1, i_2)}$. -/
noncomputable def innerPartition {I₁ I₂ : Type*} [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) : ℝ :=
  ∑ i₂ : I₂, boltzmannWeight x y β t G U i₁ i₂

lemma innerPartition_def {I₁ I₂ : Type*} [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) :
    innerPartition x y β t G U i₁ = ∑ i₂ : I₂, boltzmannWeight x y β t G U i₁ i₂ := rfl

lemma innerPartition_pos {I₁ I₂ : Type*} [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) :
    0 < innerPartition x y β t G U i₁ :=
  Finset.sum_pos (fun i₂ _ ↦ boltzmannWeight_pos x y β t G U i₁ i₂) Finset.univ_nonempty

/-- Outer power-sum partition function $Z = \sum_{i_1} (C^{(i_1)})^s$. -/
noncomputable def partitionZ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) : ℝ :=
  ∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s

lemma partitionZ_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    partitionZ x y β s t G U = ∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s := rfl

lemma partitionZ_pos {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    0 < partitionZ x y β s t G U :=
  Finset.sum_pos
    (fun i₁ _ ↦ Real.rpow_pos_of_pos (innerPartition_pos x y β t G U i₁) s)
    Finset.univ_nonempty

/-- Sample bilinear free energy functional $f(G, u^{(4,1)}, u^{(4,2)}, \mathcal{X}, \mathcal{Y},
\beta, s)$ from the opening formulation of the first lifting level. -/
noncomputable def sampleFreeEnergy {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (u41 u42 : ℝ)
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s : ℝ) : ℝ :=
  (1 / (β * |s| * Real.sqrt (n : ℝ))) *
    Real.log (∑ i₁ : I₁, (∑ i₂ : I₂,
      Real.exp (β * (⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
        ‖x i₁‖ * ‖y i₂‖ * (u41 + u42)))) ^ s)

lemma sampleFreeEnergy_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (G : Matrix (Fin m) (Fin n) ℝ) (u41 u42 : ℝ)
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s : ℝ) :
    sampleFreeEnergy G u41 u42 x y β s =
      (1 / (β * |s| * Real.sqrt (n : ℝ))) *
        Real.log (∑ i₁ : I₁, (∑ i₂ : I₂,
          Real.exp (β * (⟪y i₂, G.toEuclideanLin (x i₁)⟫_ℝ +
            ‖x i₁‖ * ‖y i₂‖ * (u41 + u42)))) ^ s) := rfl

/-- Coupled level-1 quenched free energy $\xi(\mathcal{X}, \mathcal{Y}, p, q, m_1, \beta, s)$. -/
noncomputable def coupledFreeEnergy {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q : Fin 3 → ℝ) (m₁ β s : ℝ) : ℝ :=
  ∫ ω : Matrix (Fin m) (Fin n) ℝ × ℝ,
    (1 / (β * |s| * Real.sqrt (n : ℝ) * m₁)) *
      Real.log (∫ u41 : ℝ,
        (∑ i₁ : I₁, (∑ i₂ : I₂,
          Real.exp (β * (⟪y i₂, ω.1.toEuclideanLin (x i₁)⟫_ℝ +
            ‖x i₁‖ * ‖y i₂‖ * (u41 + ω.2)))) ^ s) ^ m₁
        ∂gaussianReal 0 (p 0 * q 0 - p 1 * q 1).toNNReal)
    ∂((matrixStdGaussian m n).prod (gaussianReal 0 (p 1 * q 1).toNNReal))

lemma coupledFreeEnergy_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q : Fin 3 → ℝ) (m₁ β s : ℝ) :
    coupledFreeEnergy x y p q m₁ β s =
      ∫ ω : Matrix (Fin m) (Fin n) ℝ × ℝ,
        (1 / (β * |s| * Real.sqrt (n : ℝ) * m₁)) *
          Real.log (∫ u41 : ℝ,
            (∑ i₁ : I₁, (∑ i₂ : I₂,
              Real.exp (β * (⟪y i₂, ω.1.toEuclideanLin (x i₁)⟫_ℝ +
                ‖x i₁‖ * ‖y i₂‖ * (u41 + ω.2)))) ^ s) ^ m₁
            ∂gaussianReal 0 (p 0 * q 0 - p 1 * q 1).toNNReal)
        ∂((matrixStdGaussian m n).prod (gaussianReal 0 (p 1 * q 1).toNNReal)) := rfl

/-! ### 3. Nested fractional moment cascade and interpolating free energy -/

/-- Nested fractional moment cascade $\zeta_k$ (`0 ≤ k ≤ r`): $\zeta_0 = Z$ and
$\zeta_{k+1} = \mathbb{E}_{\mathcal{U}_{k+1}}[\zeta_k^{m_{k+1} / m_k}]$. -/
noncomputable def zetaCascade {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    (k : ℕ) → k ≤ r → Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ
  | 0, _, G, U => partitionZ x y β s t G U
  | k + 1, hk, G, U =>
      let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      ∫ uk : LevelSample m n,
        (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
          (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc)
        ∂(levelMeasure m n p q idx)

@[simp]
lemma zetaCascade_zero {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (hk : 0 ≤ r)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    zetaCascade x y p q mVec β s t 0 hk G U = partitionZ x y β s t G U := rfl

lemma zetaCascade_succ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (k : ℕ) (hk : k + 1 ≤ r)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    zetaCascade x y p q mVec β s t (k + 1) hk G U =
      let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      ∫ uk : LevelSample m n,
        (zetaCascade x y p q mVec β s t k (Nat.le_of_succ_le hk) G
          (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc)
        ∂(levelMeasure m n p q idx) := rfl

/-- Outer expectation $\mathbb{E}_{G, \mathcal{U}_{r+1}}$ integrating over the coupling matrix `G`
and the outermost auxiliary level $\mathcal{U}_{r+1}$. -/
noncomputable def expectOuter {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) : ℝ :=
  ∫ ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n,
    F ω.1 (Function.update 0 (Fin.last r) ω.2)
    ∂((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r)))

lemma expectOuter_def {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    expectOuter p q F =
      ∫ ω : Matrix (Fin m) (Fin n) ℝ × LevelSample m n,
        F ω.1 (Function.update 0 (Fin.last r) ω.2)
        ∂((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) := rfl

/-- Fully lifted $r$-level interpolating functional $\psi(\mathcal{X}, \mathcal{Y}, p, q, m,
\beta, s, t)$. -/
noncomputable def psiInterp {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  expectOuter p q fun G U ↦
    (1 / (β * |s| * Real.sqrt (n : ℝ) * mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)) *
      Real.log (zetaCascade x y p q mVec β s t r le_rfl G U)

lemma psiInterp_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    psiInterp x y p q mVec β s t =
      expectOuter p q fun G U ↦
        (1 / (β * |s| * Real.sqrt (n : ℝ) * mVec ⟨r, Nat.lt_add_of_pos_right zero_lt_two⟩)) *
          Real.log (zetaCascade x y p q mVec β s t r le_rfl G U) := rfl

/-! ### 4. Reweighting operators, replica Gibbs measures, and overlap functionals -/

/-- Single-level tilted expectation operator $\Phi_{\mathcal{U}_{k+1}}$ (`k < r`). -/
noncomputable def phiOp {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k : ℕ) (hk : k < r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) : ℝ :=
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  ∫ uk : LevelSample m n,
    ((zetaCascade x y p q mVec β s t k hk.le G (Function.update U idx uk)) ^
        (mVec idx.succ / mVec idx.castSucc) /
      zetaCascade x y p q mVec β s t (k + 1) hk G U) *
      F G (Function.update U idx uk)
    ∂(levelMeasure m n p q idx)

lemma phiOp_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (k : ℕ) (hk : k < r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    phiOp x y p q mVec β s t k hk F G U =
      let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      ∫ uk : LevelSample m n,
        ((zetaCascade x y p q mVec β s t k hk.le G (Function.update U idx uk)) ^
            (mVec idx.succ / mVec idx.castSucc) /
          zetaCascade x y p q mVec β s t (k + 1) hk G U) *
          F G (Function.update U idx uk)
        ∂(levelMeasure m n p q idx) := rfl

/-- Decreasing operator product $\Phi_{\mathcal{U}_b} \circ \dots \circ \Phi_{\mathcal{U}_{a+1}}$
for `0 ≤ a ≤ b ≤ r`. -/
noncomputable def phiChain {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (a : ℕ) : (b : ℕ) → b ≤ r →
    (Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) →
    Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ
  | 0, _, F => F
  | b + 1, hb, F =>
      if a ≤ b then
        phiOp x y p q mVec β s t b hb
          (phiChain x y p q mVec β s t a b (Nat.le_of_succ_le hb) F)
      else F

@[simp]
lemma phiChain_zero {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (a : ℕ) (hb : 0 ≤ r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    phiChain x y p q mVec β s t a 0 hb F = F := rfl

lemma phiChain_succ {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (a b : ℕ) (hb : b + 1 ≤ r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    phiChain x y p q mVec β s t a (b + 1) hb F =
      if a ≤ b then
        phiOp x y p q mVec β s t b hb
          (phiChain x y p q mVec β s t a b (Nat.le_of_succ_le hb) F)
      else F := rfl

lemma phiChain_self {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (b : ℕ) (hb : b ≤ r)
    (F : Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ) :
    phiChain x y p q mVec β s t b b hb F = F := by
  cases b with
  | zero => rfl
  | succ b => simp [phiChain]

/-- Base Gibbs probability weight $\gamma_0(i_1, i_2) = ((C^{(i_1)})^s / Z) (A^{(i_1, i_2)} /
C^{(i_1)})$. -/
noncomputable def gamma0 {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  ((innerPartition x y β t G U i₁) ^ s / partitionZ x y β s t G U) *
    (boltzmannWeight x y β t G U i₁ i₂ / innerPartition x y β t G U i₁)

lemma gamma0_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    gamma0 x y β s t G U i₁ i₂ =
      ((innerPartition x y β t G U i₁) ^ s / partitionZ x y β s t G U) *
        (boltzmannWeight x y β t G U i₁ i₂ / innerPartition x y β t G U i₁) := rfl

/-- Base same-row two-replica Gibbs probability weight
$\gamma_0(i_1, i_2) (A^{(i_1, p_2)} / C^{(i_1)})$. -/
noncomputable def gamma02Base {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) : ℝ :=
  gamma0 x y β s t G U i₁ i₂ *
    (boltzmannWeight x y β t G U i₁ p₂ / innerPartition x y β t G U i₁)

lemma gamma02Base_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02Base x y β s t G U i₁ i₂ p₂ =
      gamma0 x y β s t G U i₁ i₂ *
        (boltzmannWeight x y β t G U i₁ p₂ / innerPartition x y β t G U i₁) := rfl

lemma gamma0_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    0 ≤ gamma0 x y β s t G U i₁ i₂ := by
  unfold gamma0
  refine mul_nonneg (div_nonneg ?_ ?_) (div_nonneg (boltzmannWeight_pos _ _ _ _ _ _ _ _).le ?_)
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (boltzmannWeight_pos _ _ _ _ _ _ _ _).le) s
  · exact Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ (boltzmannWeight_pos _ _ _ _ _ _ _ _).le) s
  · exact Finset.sum_nonneg fun _ _ ↦ (boltzmannWeight_pos _ _ _ _ _ _ _ _).le

/-- On nonempty index sets, `gamma0` sums to `1` over `(i₁, i₂) : I₁ × I₂`. -/
theorem sum_gamma0_eq_one {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    {n m r : ℕ} (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, gamma0 x y β s t G U i₁ i₂ = 1 := by
  have hZ : partitionZ x y β s t G U ≠ 0 := (partitionZ_pos x y β s t G U).ne'
  have hrow (i₁ : I₁) : ∑ i₂ : I₂, boltzmannWeight x y β t G U i₁ i₂ /
      innerPartition x y β t G U i₁ = 1 := by
    rw [← Finset.sum_div]
    exact div_self (innerPartition_pos x y β t G U i₁).ne'
  calc ∑ i₁ : I₁, ∑ i₂ : I₂, gamma0 x y β s t G U i₁ i₂
      = ∑ i₁ : I₁, ((innerPartition x y β t G U i₁) ^ s / partitionZ x y β s t G U) *
          ∑ i₂ : I₂, (boltzmannWeight x y β t G U i₁ i₂ / innerPartition x y β t G U i₁) := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.mul_sum]; rfl
    _ = (∑ i₁ : I₁, (innerPartition x y β t G U i₁) ^ s) / partitionZ x y β s t G U := by
        simp_rw [hrow, mul_one, ← Finset.sum_div]
    _ = 1 := div_self hZ

/-- On nonempty index sets, `gamma02Base` sums to `1` over `(i₁, i₂, p₂) : I₁ × I₂ × I₂`. -/
theorem sum_gamma02Base_eq_one {I₁ I₂ : Type*} [Fintype I₁] [Nonempty I₁]
    [Fintype I₂] [Nonempty I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (β s t : ℝ) (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n) :
    ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂, gamma02Base x y β s t G U i₁ i₂ p₂ = 1 := by
  have hrow (i₁ : I₁) : ∑ p₂ : I₂, boltzmannWeight x y β t G U i₁ p₂ /
      innerPartition x y β t G U i₁ = 1 := by
    rw [← Finset.sum_div]
    exact div_self (innerPartition_pos x y β t G U i₁).ne'
  calc ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂, gamma02Base x y β s t G U i₁ i₂ p₂
      = ∑ i₁ : I₁, ∑ i₂ : I₂, gamma0 x y β s t G U i₁ i₂ *
          ∑ p₂ : I₂, (boltzmannWeight x y β t G U i₁ p₂ / innerPartition x y β t G U i₁) := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Finset.mul_sum]; rfl
    _ = ∑ i₁ : I₁, ∑ i₂ : I₂, gamma0 x y β s t G U i₁ i₂ := by simp_rw [hrow, mul_one]
    _ = 1 := sum_gamma0_eq_one x y β s t G U

/-- Reweighted single-replica Gibbs measure $\gamma_{01}^{(r)}(i_1, i_2) = (\prod_{k=r}^1
\Phi_{\mathcal{U}_k})(\gamma_0(i_1, i_2))$. -/
noncomputable def gamma01 {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) : ℝ :=
  phiChain x y p q mVec β s t 0 r le_rfl (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂) G U

lemma gamma01_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ : I₂) :
    gamma01 x y p q mVec β s t G U i₁ i₂ =
      phiChain x y p q mVec β s t 0 r le_rfl (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂) G U := rfl

/-- Reweighted normalized same-row two-replica Gibbs measure $\gamma_{02}^{(r)}(i_1, i_2, p_2)$. -/
noncomputable def gamma02 {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) : ℝ :=
  phiChain x y p q mVec β s t 0 r le_rfl (fun G' U' ↦ gamma02Base x y β s t G' U' i₁ i₂ p₂) G U

lemma gamma02_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02 x y p q mVec β s t G U i₁ i₂ p₂ =
      phiChain x y p q mVec β s t 0 r le_rfl
        (fun G' U' ↦ gamma02Base x y β s t G' U' i₁ i₂ p₂) G U := rfl

/-- Unnormalized literal expression $(\prod_{k=r}^1 \Phi_{\mathcal{U}_k})(\gamma_0(i_1, i_2)
\gamma_0(i_1, p_2))$ as printed in the source display equations, retained for counterexample
verification. -/
noncomputable def gamma02Printed {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) : ℝ :=
  phiChain x y p q mVec β s t 0 r le_rfl
    (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂ * gamma0 x y β s t G' U' i₁ p₂) G U

lemma gamma02Printed_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ : I₁) (i₂ p₂ : I₂) :
    gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ =
      phiChain x y p q mVec β s t 0 r le_rfl
        (fun G' U' ↦ gamma0 x y β s t G' U' i₁ i₂ * gamma0 x y β s t G' U' i₁ p₂) G U := rfl

/-- Level-`c` two-replica Gibbs measure $\gamma_{c+1}^{(r)}((i_1, i_2), (p_1, p_2))$ for
`c : Fin (r + 1)` (representing $k_1 = c + 1 \in \{1, \dots, r + 1\}$). -/
noncomputable def gammaPair {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1))
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ p₁ : I₁) (i₂ p₂ : I₂) : ℝ :=
  phiChain x y p q mVec β s t c.1 r le_rfl
    (fun G' U' ↦
      phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
        (fun G'' U'' ↦ gamma0 x y β s t G'' U'' i₁ i₂) G' U' *
      phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
        (fun G'' U'' ↦ gamma0 x y β s t G'' U'' p₁ p₂) G' U') G U

lemma gammaPair_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1))
    (G : Matrix (Fin m) (Fin n) ℝ) (U : Fin (r + 1) → LevelSample m n)
    (i₁ p₁ : I₁) (i₂ p₂ : I₂) :
    gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ =
      phiChain x y p q mVec β s t c.1 r le_rfl
        (fun G' U' ↦
          phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
            (fun G'' U'' ↦ gamma0 x y β s t G'' U'' i₁ i₂) G' U' *
          phiChain x y p q mVec β s t 0 c.1 (Nat.le_of_lt_succ c.2)
            (fun G'' U'' ↦ gamma0 x y β s t G'' U'' p₁ p₂) G' U') G U := rfl

/-- Level-`c` overlap term $\phi_{c+1}^{(r)}$ (`c : Fin (r + 1)`). -/
noncomputable def phiTerm {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1)) : ℝ :=
  -s * (mVec c.castSucc - mVec c.succ) *
    expectOuter p q fun G U ↦
      ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
        gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
          ((p c.castSucc * ‖x i₁‖ * ‖x p₁‖ - ⟪x p₁, x i₁⟫_ℝ) *
            (q c.castSucc * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ))

lemma phiTerm_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (c : Fin (r + 1)) :
    phiTerm x y p q mVec β s t c =
      -s * (mVec c.castSucc - mVec c.succ) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₁ : I₁, ∑ p₂ : I₂,
            gammaPair x y p q mVec β s t c G U i₁ p₁ i₂ p₂ *
              ((p c.castSucc * ‖x i₁‖ * ‖x p₁‖ - ⟪x p₁, x i₁⟫_ℝ) *
                (q c.castSucc * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

/-- Single-replica diagonal residual term $\phi_{01}^{(r)}$. -/
noncomputable def phi01Term {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (1 - p 0) * (1 - q 0) *
    expectOuter p q fun G U ↦
      ∑ i₁ : I₁, ∑ i₂ : I₂,
        gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2)

lemma phi01Term_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi01Term x y p q mVec β s t =
      (1 - p 0) * (1 - q 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂,
            gamma01 x y p q mVec β s t G U i₁ i₂ * (‖x i₁‖ ^ 2 * ‖y i₂‖ ^ 2) := rfl

/-- Same-row two-replica residual term $\phi_{02}^{(r)}$ (with repaired sign and normalized
measure `gamma02`). -/
noncomputable def phi02Term {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  -(s - 1) * (1 - p 0) *
    expectOuter p q fun G U ↦
      ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        gamma02 x y p q mVec β s t G U i₁ i₂ p₂ *
          (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ))

lemma phi02Term_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02Term x y p q mVec β s t =
      -(s - 1) * (1 - p 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02 x y p q mVec β s t G U i₁ i₂ p₂ *
              (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

/-- Literal printed expression for $\phi_{02}^{(r)}$ (positive sign and `gamma02Printed`), retained
for counterexample verification in `ErrataCounterexamples.lean`. -/
noncomputable def phi02TermPrinted {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) : ℝ :=
  (s - 1) * (1 - p 0) *
    expectOuter p q fun G U ↦
      ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
        gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ *
          (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ))

lemma phi02TermPrinted_def {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) :
    phi02TermPrinted x y p q mVec β s t =
      (s - 1) * (1 - p 0) *
        expectOuter p q fun G U ↦
          ∑ i₁ : I₁, ∑ i₂ : I₂, ∑ p₂ : I₂,
            gamma02Printed x y p q mVec β s t G U i₁ i₂ p₂ *
              (‖x i₁‖ ^ 2 * (q 0 * ‖y i₂‖ * ‖y p₂‖ - ⟪y p₂, y i₂⟫_ℝ)) := rfl

@[simp]
lemma phi01Term_of_p0_eq_one {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q mVec : Fin (r + 2) → ℝ} (hp0 : p 0 = 1) (β s t : ℝ) :
    phi01Term x y p q mVec β s t = 0 := by
  simp [phi01Term, hp0]

@[simp]
lemma phi02Term_of_p0_eq_one {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
    (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
    {p q mVec : Fin (r + 2) → ℝ} (hp0 : p 0 = 1) (β s t : ℝ) :
    phi02Term x y p q mVec β s t = 0 := by
  simp [phi02Term, hp0]

end Papers.arxiv_2311_18092
