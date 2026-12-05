module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Mathlib.Probability.CondVar
public import Papers.arxiv_2308_09207.IntegrationByParts

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Linear Score Basis Equivalence (`thm:basisgaussian`) and Partially Linear Target

Formalization of Appendix E.2 Theorem 9 (`\label{thm:basisgaussian}`, equivalence between linear
score basis expansions and conditional Gaussian linear models via Schur complements from
`PaperLib.LinearAlgebra.Matrix.BlockBorder`) and Appendix E.3.3
(`\label{eqn:partiallylinearparameter}`, partially linear regression target and misspecification
non-equality witness) from Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using
double machine learning* (`main_aos.tex`).

## Main declarations

- **Appendix E.2**:
  - `univariateScore_gaussianPDFReal`, `centeredBasis`, `centeredBasis_def`, `centeredBasis_apply`,
    `ols_centeredBasis_pos_and_optimal`, `condScore1D_eq_ols_gaussian_of_linear_basis`,
    `condScore1D_eq_linear_basis_iff_gaussian_linear`.
- **Appendix E.3.3**:
  - `partiallyLinearTarget`, `partiallyLinearTarget_def`,
    `partiallyLinearTarget_eq_condExp_div_condVar`,
    `partiallyLinearTarget_eq_avgPartialEffect_of_linear`,
    `exists_partiallyLinearTarget_ne_avgPartialEffect`.

## Source correspondence

- `main_aos.tex`:
  - Appendix E.2 (`\label{thm:basisgaussian}`, lines 2518–2600): `centeredBasis`,
    `univariateScore_gaussianPDFReal`, `ols_centeredBasis_pos_and_optimal`,
    `condScore1D_eq_ols_gaussian_of_linear_basis`,
    `condScore1D_eq_linear_basis_iff_gaussian_linear`.
  - Appendix E.3.3 (`\label{eqn:partiallylinearparameter}`, lines 2649–2654):
    `partiallyLinearTarget`, `partiallyLinearTarget_eq_condExp_div_condVar`,
    `partiallyLinearTarget_eq_avgPartialEffect_of_linear`,
    `exists_partiallyLinearTarget_ne_avgPartialEffect`.

## Formalization Notes

- Appendix E.2 (`\label{thm:basisgaussian}`, line 2520): the vanishing-tail assumption
  `\lim_{|x| \to \infty} b(x, z) p(x \mid z) = 0` is redundant given `L^2` integrability and
  differentiability of `b(\cdot, z)` and `p(\cdot \mid z)`, since integrable continuous functions
  admit sequences `a_n \to -\infty` and `b_n \to +\infty` along which `b \cdot p \to 0`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory Topology

/-! ### 1. Appendix E.2: Linear Score Functions -/

section BasisGaussian

/-- Location score of a general univariate Gaussian density `gaussianPDFReal m ⟨S, hS.le⟩`
with variance `S > 0`: `univariateScore (gaussianPDFReal m ⟨S, hS.le⟩) x = -(S⁻¹) * (x - m)`. -/
theorem univariateScore_gaussianPDFReal (m : ℝ) {S : ℝ} (hS : 0 < S) (x : ℝ) :
    univariateScore (gaussianPDFReal m (⟨S, hS.le⟩ : ℝ≥0)) x = -(S⁻¹) * (x - m) := by
  let v : ℝ≥0 := ⟨S, hS.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hS.ne'
  change univariateScore (gaussianPDFReal m v) x = -(S⁻¹) * (x - m)
  have hd : HasDerivAt (gaussianPDFReal m v)
      (-(S⁻¹) * (x - m) * gaussianPDFReal m v x) x := by
    rw [gaussianPDFReal_def]
    have hq : HasDerivAt (fun y : ℝ ↦ -(y - m) ^ 2 / (2 * S)) (-(S⁻¹) * (x - m)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2) ((2 : ℕ) * (x - m) ^ (2 - 1) * 1) x :=
        ((hasDerivAt_id x).sub_const m).pow 2
      exact (h1.neg.div_const (2 * S)).congr_deriv (by field_simp [hS.ne']; ring)
    exact (hq.exp.const_mul (Real.sqrt (2 * Real.pi * S))⁻¹).congr_deriv
      (by rw [show (v : ℝ) = S from rfl]; ring)
  rw [univariateScore_apply, hd.deriv,
    mul_div_cancel_right₀ _ (gaussianPDFReal_pos m v x hv).ne']

/-- Centered auxiliary basis `ḡ(x, z) = g(x, z) - x • E_P[∂_x g(X, Z)]` from Appendix E.2. -/
noncomputable def centeredBasis {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) (g : ℝ → 𝒵 → Fin k → ℝ) (x : ℝ) (z : 𝒵) (i : Fin k) : ℝ :=
  g x z i - x * ∫ ω, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P

/-- Definitional unfolding of `centeredBasis`. -/
theorem centeredBasis_def {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) (g : ℝ → 𝒵 → Fin k → ℝ) :
    centeredBasis P g =
      fun x z i ↦ g x z i - x * ∫ ω, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P := by
  rfl

/-- Pointwise evaluation of `centeredBasis`. -/
@[simp, grind =]
theorem centeredBasis_apply {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) (g : ℝ → 𝒵 → Fin k → ℝ) (x : ℝ) (z : 𝒵) (i : Fin k) :
    centeredBasis P g x z i = g x z i - x * ∫ ω, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P := by
  rfl

private lemma dotProduct_blockBorder_gram {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {φ : Ω → Fin k → ℝ}
    (hX : MemLp X 2 P) (hφ : ∀ i, MemLp (fun ω ↦ φ ω i) 2 P) (c : Fin k → ℝ) (r : ℝ) :
    Sum.elim c (fun _ ↦ r) ⬝ᵥ
        (Matrix.blockBorder (Matrix.of fun i j ↦ ∫ ω, φ ω i * φ ω j ∂P)
          (fun i ↦ ∫ ω, X ω * φ ω i ∂P) (∫ ω, X ω ^ 2 ∂P) *ᵥ Sum.elim c (fun _ ↦ r)) =
      ∫ ω, (c ⬝ᵥ φ ω + r * X ω) ^ 2 ∂P := by
  rw [Matrix.dotProduct_blockBorder_mulVec]
  have hmem_c : MemLp (fun ω ↦ c ⬝ᵥ φ ω) 2 P := by
    simpa only [dotProduct] using memLp_finsetSum Finset.univ fun i _ ↦ (hφ i).const_mul (c i)
  have hmem_rX : MemLp (fun ω ↦ r * X ω) 2 P := hX.const_mul r
  have hint_ij : ∀ i j, Integrable (fun ω ↦ c i * (c j * (φ ω i * φ ω j))) P := fun i j ↦
    (((hφ i).integrable_mul (hφ j)).const_mul (c j)).const_mul (c i)
  have hquad_A : c ⬝ᵥ ((Matrix.of fun i j ↦ ∫ ω, φ ω i * φ ω j ∂P) *ᵥ c) =
      ∫ ω, (c ⬝ᵥ φ ω) ^ 2 ∂P := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    have hinner : ∀ i : Fin k,
        ∑ j : Fin k, c i * ((∫ ω, φ ω i * φ ω j ∂P) * c j) =
          ∑ j : Fin k, ∫ ω, c i * (c j * (φ ω i * φ ω j)) ∂P := fun i ↦ by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm _ (c j), ← integral_const_mul, ← integral_const_mul]
    simp_rw [hinner, ← integral_finsetSum _ fun j _ ↦ hint_ij _ j,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcross : 2 * r * ((fun i ↦ ∫ ω, X ω * φ ω i ∂P) ⬝ᵥ c) =
      ∫ ω, 2 * (c ⬝ᵥ φ ω) * (r * X ω) ∂P := by
    have hterm : ∀ i : Fin k, Integrable (fun ω ↦ 2 * r * (c i * (X ω * φ ω i))) P := fun i ↦
      (((hX.integrable_mul (hφ i)).const_mul (c i)).const_mul (2 * r))
    simp only [dotProduct, Finset.mul_sum]
    have h1 : ∑ i : Fin k, 2 * r * ((∫ ω, X ω * φ ω i ∂P) * c i) =
        ∑ i : Fin k, ∫ ω, 2 * r * (c i * (X ω * φ ω i)) ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm _ (c i), ← integral_const_mul, ← integral_const_mul]
    rw [h1, ← integral_finsetSum _ fun i _ ↦ hterm i]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hr2 : r ^ 2 * ∫ ω, X ω ^ 2 ∂P = ∫ ω, (r * X ω) ^ 2 ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hcross_int : Integrable (fun ω ↦ 2 * (c ⬝ᵥ φ ω) * (r * X ω)) P :=
    ((hmem_c.integrable_mul hmem_rX).const_mul 2).congr
      (.of_forall fun ω ↦ by dsimp only [Pi.mul_apply]; ring)
  have h1 := integral_add hmem_c.integrable_sq hcross_int
  have h2 := integral_add (hmem_c.integrable_sq.add hcross_int) hmem_rX.integrable_sq
  dsimp only [Pi.add_apply] at h1 h2
  rw [hquad_A, hcross, hr2, ← h1, ← h2]
  exact integral_congr_ae (.of_forall fun ω ↦ by ring)

/-- **Exact OLS Schur-Complement Formulas and Optimality (`thm:basisgaussian`)**:
under the `PosDef` Gram condition on `(g(X, Z), X)`, the centered Gram matrix `A₁₁` of
`centeredBasis P g` is positive definite, the scalar Schur complement
`S = E[(X - γᵀ ḡ)^2]` is strictly positive (with `γ = A₁₁⁻¹ E[ḡ X]`), and `γ` minimizes
`E[(X - wᵀ ḡ)^2]` over all `w : Fin k → ℝ`. -/
theorem ols_centeredBasis_pos_and_optimal {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)}
    {g : ℝ → 𝒵 → Fin k → ℝ}
    (hx_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) 2 P)
    (hg_lp : ∀ i : Fin k, MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.1 ω.2.2 i) 2 P)
    (hposDef : (Matrix.blockBorder
      (Matrix.of fun i j : Fin k ↦ ∫ ω, g ω.2.1 ω.2.2 i * g ω.2.1 ω.2.2 j ∂P)
      (fun i : Fin k ↦ ∫ ω, ω.2.1 * g ω.2.1 ω.2.2 i ∂P)
      (∫ ω : ℝ × ℝ × 𝒵, ω.2.1 ^ 2 ∂P)).PosDef) :
    let gBar := centeredBasis P g
    let A₁₁ : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ ∫ ω, gBar ω.2.1 ω.2.2 i * gBar ω.2.1 ω.2.2 j ∂P
    let u : Fin k → ℝ := fun i ↦ ∫ ω, ω.2.1 * gBar ω.2.1 ω.2.2 i ∂P
    let s : ℝ := ∫ ω : ℝ × ℝ × 𝒵, ω.2.1 ^ 2 ∂P
    let γ : Fin k → ℝ := A₁₁⁻¹ *ᵥ u
    let S : ℝ := Matrix.schurComplementScalar A₁₁ u s
    (Matrix.blockBorder A₁₁ u s).PosDef ∧ A₁₁.PosDef ∧ 0 < S ∧
      S = ∫ ω, (ω.2.1 - γ ⬝ᵥ gBar ω.2.1 ω.2.2) ^ 2 ∂P ∧
      ∀ w : Fin k → ℝ, S ≤ ∫ ω, (ω.2.1 - w ⬝ᵥ gBar ω.2.1 ω.2.2) ^ 2 ∂P := by
  intro gBar A₁₁ u s γ S
  let d_g : Fin k → ℝ := fun i ↦ ∫ ω : ℝ × ℝ × 𝒵, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P
  have hgBar_lp : ∀ i : Fin k, MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ gBar ω.2.1 ω.2.2 i) 2 P := fun i ↦
    (hg_lp i).sub (hx_lp.mul_const (d_g i))
  have hBbar_pos : (Matrix.blockBorder A₁₁ u s).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((Matrix.isHermitian_blockBorder_iff_of_trivialStar A₁₁ u s).mpr ?_) fun w hw ↦ ?_
    · refine Matrix.isHermitian_iff_isSymm.mpr ?_
      ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, A₁₁]
      exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
    · let c : Fin k → ℝ := w ∘ Sum.inl
      let a : ℝ := w (Sum.inr ())
      have hw_elim : w = Sum.elim c (fun _ ↦ a) := by ext (i | ⟨⟩) <;> rfl
      let w' : Fin k ⊕ Unit → ℝ := Sum.elim c (fun _ ↦ a - c ⬝ᵥ d_g)
      have hw' : w' ≠ 0 := by
        intro h0
        apply hw
        have hc0 : c = 0 := funext fun i ↦ by simpa [w'] using congrFun h0 (Sum.inl i)
        have ha0 : a = 0 := by simpa [w', hc0] using congrFun h0 (Sum.inr ())
        rw [hw_elim, hc0, ha0]
        ext (i | ⟨⟩) <;> rfl
      have h1 : star w ⬝ᵥ (Matrix.blockBorder A₁₁ u s *ᵥ w) =
          ∫ ω, (c ⬝ᵥ gBar ω.2.1 ω.2.2 + a * ω.2.1) ^ 2 ∂P := by
        rw [star_trivial, hw_elim]
        exact dotProduct_blockBorder_gram hx_lp hgBar_lp c a
      have h2 : star w' ⬝ᵥ (Matrix.blockBorder
            (Matrix.of fun i j ↦ ∫ ω, g ω.2.1 ω.2.2 i * g ω.2.1 ω.2.2 j ∂P)
            (fun i ↦ ∫ ω, ω.2.1 * g ω.2.1 ω.2.2 i ∂P) s *ᵥ w') =
          ∫ ω, (c ⬝ᵥ g ω.2.1 ω.2.2 + (a - c ⬝ᵥ d_g) * ω.2.1) ^ 2 ∂P := by
        rw [star_trivial]
        exact dotProduct_blockBorder_gram hx_lp hg_lp c (a - c ⬝ᵥ d_g)
      have heq_fn : (fun ω : ℝ × ℝ × 𝒵 ↦ (c ⬝ᵥ gBar ω.2.1 ω.2.2 + a * ω.2.1) ^ 2) =
          fun ω ↦ (c ⬝ᵥ g ω.2.1 ω.2.2 + (a - c ⬝ᵥ d_g) * ω.2.1) ^ 2 := by
        ext ω; congr 1
        simp only [dotProduct, gBar, centeredBasis_apply, d_g]
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _) ω.2.1, ← Finset.mul_sum]
        ring
      rw [h1, heq_fn, ← h2]
      exact hposDef.dotProduct_mulVec_pos hw'
  obtain ⟨hA₁₁, hS_pos⟩ := Matrix.posDef_blockBorder_iff.mp hBbar_pos
  have hsymm : A₁₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₁₁.isHermitian
  have hdet : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
  have hquad_w : ∀ w : Fin k → ℝ,
      ∫ ω, (ω.2.1 - w ⬝ᵥ gBar ω.2.1 ω.2.2) ^ 2 ∂P =
        (γ - w) ⬝ᵥ (A₁₁ *ᵥ (γ - w)) + S := fun w ↦ by
    have heq_int : ∫ ω, (ω.2.1 - w ⬝ᵥ gBar ω.2.1 ω.2.2) ^ 2 ∂P =
        Sum.elim (-w) (fun _ ↦ 1) ⬝ᵥ
          (Matrix.blockBorder A₁₁ u s *ᵥ Sum.elim (-w) (fun _ ↦ 1)) := by
      rw [dotProduct_blockBorder_gram hx_lp hgBar_lp (-w) 1]
      exact integral_congr_ae (.of_forall fun ω ↦ by simp [dotProduct]; ring)
    rw [heq_int, Matrix.dotProduct_blockBorder_mulVec_eq_add_sq hsymm hdet]
    simp [γ, S, sub_eq_add_neg, add_comm]
  refine ⟨hBbar_pos, hA₁₁, hS_pos, ?_, fun w ↦ ?_⟩
  · rw [hquad_w γ, sub_self, Matrix.mulVec_zero, dotProduct_zero, zero_add]
  · rw [hquad_w w]
    have hnn : 0 ≤ (γ - w) ⬝ᵥ (A₁₁ *ᵥ (γ - w)) := by
      simpa only [star_trivial] using hA₁₁.posSemidef.dotProduct_mulVec_nonneg (γ - w)
    linarith

/-- **Explicit OLS Gaussian Formula under Linear Score Basis**:
if `condScore1D p x z = βx * x + βg ⬝ᵥ g x z`, then
`condScore1D p x z = -(S⁻¹) * (x - γ ⬝ᵥ ḡ(x, z))` with explicit OLS parameters `γ = A₁₁⁻¹ u`
and `S = schurComplementScalar A₁₁ u s > 0`, matching
`univariateScore (gaussianPDFReal (γ ⬝ᵥ ḡ(x, z)) ⟨S, hS.le⟩) x`. -/
theorem condScore1D_eq_ols_gaussian_of_linear_basis {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {P_Z : Measure 𝒵} [SFinite P_Z]
    {p : ℝ → 𝒵 → ℝ} {g : ℝ → 𝒵 → Fin k → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧ ∀ x, 0 < p x z)
    (hg_aem : ∀ i : Fin k, AEMeasurable (fun xz : ℝ × 𝒵 ↦ g xz.1 xz.2 i) (volume.prod P_Z))
    (hg_diff : ∀ᵐ z ∂P_Z, ∀ i : Fin k, Differentiable ℝ (fun x ↦ g x z i))
    (hx_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) 2 P)
    (hg_lp : ∀ i : Fin k, MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.1 ω.2.2 i) 2 P)
    (hg_deriv_int : ∀ i : Fin k,
      Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ g u ω.2.2 i) ω.2.1) P)
    (hposDef : (Matrix.blockBorder
      (Matrix.of fun i j : Fin k ↦ ∫ ω, g ω.2.1 ω.2.2 i * g ω.2.1 ω.2.2 j ∂P)
      (fun i : Fin k ↦ ∫ ω, ω.2.1 * g ω.2.1 ω.2.2 i ∂P)
      (∫ ω : ℝ × ℝ × 𝒵, ω.2.1 ^ 2 ∂P)).PosDef)
    {βx : ℝ} {βg : Fin k → ℝ}
    (hlin : ∀ x z, condScore1D p x z = βx * x + βg ⬝ᵥ g x z) :
    let gBar := centeredBasis P g
    let A₁₁ : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j ↦ ∫ ω, gBar ω.2.1 ω.2.2 i * gBar ω.2.1 ω.2.2 j ∂P
    let u : Fin k → ℝ := fun i ↦ ∫ ω, ω.2.1 * gBar ω.2.1 ω.2.2 i ∂P
    let s : ℝ := ∫ ω : ℝ × ℝ × 𝒵, ω.2.1 ^ 2 ∂P
    let γ : Fin k → ℝ := A₁₁⁻¹ *ᵥ u
    let S : ℝ := Matrix.schurComplementScalar A₁₁ u s
    ∃ hS : 0 < S,
      (∀ x z, condScore1D p x z = -(S⁻¹) * (x - γ ⬝ᵥ gBar x z)) ∧
        ∀ x z, condScore1D p x z =
          univariateScore (gaussianPDFReal (γ ⬝ᵥ gBar x z) ⟨S, hS.le⟩) x := by
  intro gBar A₁₁ u s γ S
  obtain ⟨hBbar_pos, hA₁₁, hS_pos, -, -⟩ :=
    ols_centeredBasis_pos_and_optimal hx_lp hg_lp hposDef
  let d_g : Fin k → ℝ := fun i ↦ ∫ ω : ℝ × ℝ × 𝒵, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P
  let βbar_x : ℝ := βx + βg ⬝ᵥ d_g
  have hrho_bar : ∀ x z, condScore1D p x z = βbar_x * x + βg ⬝ᵥ gBar x z := fun x z ↦ by
    rw [hlin]
    simp only [βbar_x, gBar, centeredBasis_apply, dotProduct]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (βg _) x, ← Finset.mul_sum]
    ring
  have hgBar_lp : ∀ i : Fin k, MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ gBar ω.2.1 ω.2.2 i) 2 P := fun i ↦
    (hg_lp i).sub (hx_lp.mul_const (d_g i))
  have hrho_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ condScore1D p ω.2.1 ω.2.2) 2 P := by
    have heq : (fun ω : ℝ × ℝ × 𝒵 ↦ condScore1D p ω.2.1 ω.2.2) =
        (fun ω ↦ βx * ω.2.1) + fun ω ↦ ∑ i : Fin k, βg i * g ω.2.1 ω.2.2 i := by
      ext ω
      rw [hlin ω.2.1 ω.2.2]
      simp only [Pi.add_apply, dotProduct]
    rw [heq]
    exact (hx_lp.const_mul βx).add
      (memLp_finsetSum Finset.univ fun i _ ↦ (hg_lp i).const_mul (βg i))
  have hd_gBar_ae : ∀ i : Fin k, ∀ᵐ ω : ℝ × ℝ × 𝒵 ∂P,
      deriv (fun t ↦ gBar t ω.2.2 i) ω.2.1 = deriv (fun t ↦ g t ω.2.2 i) ω.2.1 - d_g i :=
    fun i ↦ by
      have hae_ν : ∀ᵐ xz : ℝ × 𝒵 ∂(P.map Prod.snd), Differentiable ℝ (fun t ↦ g t xz.2 i) := by
        rw [hXZ]
        exact (withDensity_absolutelyContinuous _ _)
          (Measure.quasiMeasurePreserving_snd.ae (hg_diff.mono fun z hz ↦ hz i))
      filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hae_ν] with ω hω
      have h1 := ((hω ω.2.1).hasDerivAt.sub ((hasDerivAt_id ω.2.1).mul_const (d_g i))).deriv
      have hfun : (fun t ↦ gBar t ω.2.2 i) = (fun t ↦ g t ω.2.2 i) - fun y ↦ id y * d_g i :=
        funext fun t ↦ centeredBasis_apply P g t ω.2.2 i
      rw [hfun, h1, one_mul]
  have hint_dgBar : ∀ i : Fin k,
      Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun t ↦ gBar t ω.2.2 i) ω.2.1) P := fun i ↦
    ((hg_deriv_int i).sub (integrable_const (d_g i))).congr
      ((hd_gBar_ae i).mono fun _ hω ↦ hω.symm)
  have h_ibp_gBar : ∀ i : Fin k,
      ∫ ω : ℝ × ℝ × 𝒵, (deriv (fun t ↦ gBar t ω.2.2 i) ω.2.1 +
        condScore1D p ω.2.1 ω.2.2 * gBar ω.2.1 ω.2.2 i) ∂P = 0 := fun i ↦ by
    have hgBar_aem :
        AEMeasurable (Function.uncurry fun x z ↦ gBar x z i) (volume.prod P_Z) :=
      (hg_aem i).sub (measurable_fst.aemeasurable.mul_const (d_g i))
    have hgBar_diff : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun t ↦ gBar t z i) :=
      hg_diff.mono fun z hz ↦ (hz i).sub (differentiable_id.mul_const (d_g i))
    exact integral_deriv_add_condScore1D_mul_eq_zero_of_integrable hp_aem hgBar_aem hXZ
      hp_cond hgBar_diff ((hgBar_lp i).integrable one_le_two)
      ((hint_dgBar i).add (hrho_lp.integrable_mul (hgBar_lp i)))
  have h_ibp_x :
      ∫ ω : ℝ × ℝ × 𝒵, (deriv (fun t : ℝ ↦ t) ω.2.1 +
        condScore1D p ω.2.1 ω.2.2 * ω.2.1) ∂P = 0 := by
    have hint_all : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        deriv (fun t : ℝ ↦ t) ω.2.1 + condScore1D p ω.2.1 ω.2.2 * ω.2.1) P :=
      ((integrable_const (1 : ℝ)).congr (.of_forall fun _ ↦ by simp)).add
        (hrho_lp.integrable_mul hx_lp)
    exact integral_deriv_add_condScore1D_mul_eq_zero_of_integrable hp_aem
      measurable_fst.aemeasurable hXZ hp_cond (.of_forall fun _ ↦ differentiable_id)
      (hx_lp.integrable one_le_two) hint_all
  have heq_row_i : ∀ i : Fin k, (A₁₁ *ᵥ βg + βbar_x • u) i = 0 := fun i ↦ by
    have h0 := h_ibp_gBar i
    have hd_zero : ∫ ω : ℝ × ℝ × 𝒵, deriv (fun t ↦ gBar t ω.2.2 i) ω.2.1 ∂P = 0 := by
      rw [integral_congr_ae (hd_gBar_ae i), integral_sub (hg_deriv_int i) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      exact sub_self (d_g i)
    have hmul_i : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        condScore1D p ω.2.1 ω.2.2 * gBar ω.2.1 ω.2.2 i) P :=
      hrho_lp.integrable_mul (hgBar_lp i)
    rw [integral_add (hint_dgBar i) hmul_i, hd_zero, zero_add] at h0
    have hexp : (fun ω : ℝ × ℝ × 𝒵 ↦ condScore1D p ω.2.1 ω.2.2 * gBar ω.2.1 ω.2.2 i) =
        fun ω ↦ βbar_x * (ω.2.1 * gBar ω.2.1 ω.2.2 i) +
          ∑ j : Fin k, βg j * (gBar ω.2.1 ω.2.2 i * gBar ω.2.1 ω.2.2 j) := by
      ext ω; rw [hrho_bar]; simp only [dotProduct, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_x : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ βbar_x * (ω.2.1 * gBar ω.2.1 ω.2.2 i)) P :=
      (hx_lp.integrable_mul (hgBar_lp i)).const_mul βbar_x
    have hterm_j : ∀ j : Fin k,
        Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ βg j * (gBar ω.2.1 ω.2.2 i * gBar ω.2.1 ω.2.2 j)) P :=
      fun j ↦ ((hgBar_lp i).integrable_mul (hgBar_lp j)).const_mul _
    have hint_sum : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        ∑ j : Fin k, βg j * (gBar ω.2.1 ω.2.2 i * gBar ω.2.1 ω.2.2 j)) P :=
      integrable_finsetSum _ fun j _ ↦ hterm_j j
    rw [hexp, integral_add hterm_x hint_sum, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hterm_j j] at h0
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, A₁₁, u]
    simp_rw [integral_const_mul, mul_comm (βg _)] at h0
    linarith
  have heq_last : u ⬝ᵥ βg + βbar_x * s = -1 := by
    have h0 := h_ibp_x
    have hint_one : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun t : ℝ ↦ t) ω.2.1) P :=
      (integrable_const (1 : ℝ)).congr (.of_forall fun _ ↦ by simp)
    have hmul_x : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ condScore1D p ω.2.1 ω.2.2 * ω.2.1) P :=
      hrho_lp.integrable_mul hx_lp
    rw [integral_add hint_one hmul_x] at h0
    have h1 : ∫ ω : ℝ × ℝ × 𝒵, deriv (fun t : ℝ ↦ t) ω.2.1 ∂P = 1 := by simp
    have hexp : (fun ω : ℝ × ℝ × 𝒵 ↦ condScore1D p ω.2.1 ω.2.2 * ω.2.1) =
        fun ω ↦ βbar_x * (ω.2.1 ^ 2) +
          ∑ j : Fin k, βg j * (ω.2.1 * gBar ω.2.1 ω.2.2 j) := by
      ext ω; rw [hrho_bar]; simp only [dotProduct, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_j : ∀ j : Fin k,
        Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ βg j * (ω.2.1 * gBar ω.2.1 ω.2.2 j)) P :=
      fun j ↦ (hx_lp.integrable_mul (hgBar_lp j)).const_mul _
    have hint_sum : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        ∑ j : Fin k, βg j * (ω.2.1 * gBar ω.2.1 ω.2.2 j)) P :=
      integrable_finsetSum _ fun j _ ↦ hterm_j j
    rw [h1, hexp, integral_add (hx_lp.integrable_sq.const_mul βbar_x) hint_sum, integral_const_mul,
      integral_finsetSum _ fun j _ ↦ hterm_j j] at h0
    simp only [dotProduct, u, s]
    simp_rw [integral_const_mul, mul_comm (βg _)] at h0
    linarith
  have hsys : Matrix.blockBorder A₁₁ u s *ᵥ Sum.elim βg (fun _ ↦ βbar_x) =
      -(Sum.elim (0 : Fin k → ℝ) (fun _ ↦ 1)) := by
    rw [Matrix.blockBorder_mulVec]
    ext (i | ⟨⟩)
    · simpa using heq_row_i i
    · simpa using heq_last
  have hBbar_det : IsUnit (Matrix.blockBorder A₁₁ u s).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hBbar_pos.isUnit
  have hsol : Sum.elim βg (fun _ ↦ βbar_x) =
      -((Matrix.blockBorder A₁₁ u s)⁻¹ *ᵥ Sum.elim (0 : Fin k → ℝ) (fun _ ↦ 1)) := by
    have hmul := congrArg ((Matrix.blockBorder A₁₁ u s)⁻¹ *ᵥ ·) hsys
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBbar_det, Matrix.one_mulVec,
      Matrix.mulVec_neg] at hmul
  have hsymm : A₁₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₁₁.isHermitian
  have hdet : IsUnit A₁₁.det := (Matrix.isUnit_iff_isUnit_det A₁₁).mp hA₁₁.isUnit
  rw [Matrix.inv_blockBorder_of_isSymm hsymm hdet u hS_pos.ne', Matrix.blockBorder_mulVec] at hsol
  have hβg : βg = S⁻¹ • γ := by
    ext i
    simpa [γ, S] using congrFun hsol (Sum.inl i)
  have hβx : βbar_x = -(S⁻¹) := by
    simpa [S] using congrFun hsol (Sum.inr ())
  have h1 : ∀ x z, condScore1D p x z = -(S⁻¹) * (x - γ ⬝ᵥ gBar x z) := fun x z ↦ by
    rw [hrho_bar, hβx, hβg, smul_dotProduct, smul_eq_mul]; ring
  refine ⟨hS_pos, h1, fun x z ↦ ?_⟩
  rw [univariateScore_gaussianPDFReal _ (show 0 < S from hS_pos), h1]

/-- **Linear Score Basis Characterization**:
a conditional score `condScore1D p x z` lies in the linear span `{x, g(x, z)}` if and only if
it coincides with the Gaussian linear conditional score `-(S⁻¹) * (x - γ ⬝ᵥ ḡ(x, z))`
(`= univariateScore (gaussianPDFReal (γ ⬝ᵥ ḡ(x, z)) ⟨S, hS.le⟩) x`) for some `γ : Fin k → ℝ`
and `S > 0`. -/
theorem condScore1D_eq_linear_basis_iff_gaussian_linear {k : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {P_Z : Measure 𝒵} [SFinite P_Z]
    {p : ℝ → 𝒵 → ℝ} {g : ℝ → 𝒵 → Fin k → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hXZ : P.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)))
    (hp_cond : ∀ᵐ z ∂P_Z, Differentiable ℝ (fun x ↦ p x z) ∧ ∀ x, 0 < p x z)
    (hg_aem : ∀ i : Fin k, AEMeasurable (fun xz : ℝ × 𝒵 ↦ g xz.1 xz.2 i) (volume.prod P_Z))
    (hg_diff : ∀ᵐ z ∂P_Z, ∀ i : Fin k, Differentiable ℝ (fun x ↦ g x z i))
    (hx_lp : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) 2 P)
    (hg_lp : ∀ i : Fin k, MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.1 ω.2.2 i) 2 P)
    (hg_deriv_int : ∀ i : Fin k,
      Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ deriv (fun u ↦ g u ω.2.2 i) ω.2.1) P)
    (hposDef : (Matrix.blockBorder
      (Matrix.of fun i j : Fin k ↦ ∫ ω, g ω.2.1 ω.2.2 i * g ω.2.1 ω.2.2 j ∂P)
      (fun i : Fin k ↦ ∫ ω, ω.2.1 * g ω.2.1 ω.2.2 i ∂P)
      (∫ ω : ℝ × ℝ × 𝒵, ω.2.1 ^ 2 ∂P)).PosDef) :
    (∃ (βx : ℝ) (βg : Fin k → ℝ), ∀ x z, condScore1D p x z = βx * x + βg ⬝ᵥ g x z) ↔
      ∃ (γ : Fin k → ℝ) (S : ℝ) (hS : 0 < S),
        (∀ x z, condScore1D p x z = -(S⁻¹) * (x - γ ⬝ᵥ centeredBasis P g x z)) ∧
          ∀ x z, condScore1D p x z =
            univariateScore (gaussianPDFReal (γ ⬝ᵥ centeredBasis P g x z) ⟨S, hS.le⟩) x := by
  constructor
  · rintro ⟨βx, βg, hlin⟩
    obtain ⟨hS, h1, h2⟩ := condScore1D_eq_ols_gaussian_of_linear_basis hp_aem hXZ hp_cond
      hg_aem hg_diff hx_lp hg_lp hg_deriv_int hposDef hlin
    exact ⟨_, _, hS, h1, h2⟩
  · rintro ⟨γ, S, _, h1, _⟩
    let d_g : Fin k → ℝ := fun i ↦ ∫ ω : ℝ × ℝ × 𝒵, deriv (fun u ↦ g u ω.2.2 i) ω.2.1 ∂P
    refine ⟨-(S⁻¹) * (1 + γ ⬝ᵥ d_g), S⁻¹ • γ, fun x z ↦ ?_⟩
    rw [h1 x z]
    simp only [centeredBasis_apply, dotProduct, Pi.smul_apply, smul_eq_mul, d_g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (γ _) x, mul_assoc S⁻¹ (γ _),
      ← Finset.mul_sum]
    ring

end BasisGaussian

/-! ### 2. Appendix E.3.3: Partially Linear Target -/

section PartiallyLinear

/-- Partially linear regression target
`θ_P^* = E_P[Cov_P(X, Y | Z)] / E_P[Var_P(X | Z)]`. -/
noncomputable def partiallyLinearTarget {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) : ℝ :=
  let mZ : MeasurableSpace (ℝ × ℝ × 𝒵) :=
    MeasurableSpace.comap (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.2) inferInstance
  (∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P) /
    (∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P)

/-- Definitional unfolding of `partiallyLinearTarget`. -/
theorem partiallyLinearTarget_def {𝒵 : Type*} [MeasurableSpace 𝒵]
    (P : Measure (ℝ × ℝ × 𝒵)) :
    partiallyLinearTarget P =
      let mZ : MeasurableSpace (ℝ × ℝ × 𝒵) :=
        MeasurableSpace.comap (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.2) inferInstance
      (∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P) /
        (∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P) := by
  rfl

/-- Conditional-expectation and `condVar` representation of `partiallyLinearTarget` when
`X, Y ∈ L²(P)` and `E_P[Var_P(X | Z)] ≠ 0`. -/
theorem partiallyLinearTarget_eq_condExp_div_condVar {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsFiniteMeasure P]
    (hX : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) 2 P)
    (hY : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) 2 P)
    (hden : ∫ ω, (Var[fun ω' ↦ ω'.2.1; P |
        MeasurableSpace.comap (fun ω' : ℝ × ℝ × 𝒵 ↦ ω'.2.2) inferInstance]) ω ∂P ≠ 0) :
    let mZ : MeasurableSpace (ℝ × ℝ × 𝒵) :=
      MeasurableSpace.comap (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.2) inferInstance
    Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω)) P ∧
      Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω) P ∧
      0 < ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P ∧
      partiallyLinearTarget P =
        (∫ ω, P[fun ω' ↦ (ω'.2.1 - P[fun ω'' ↦ ω''.2.1 | mZ] ω') *
            (ω'.1 - P[fun ω'' ↦ ω''.1 | mZ] ω') | mZ] ω ∂P) /
          (∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P) := by
  intro mZ
  have hmZ_le : mZ ≤ Prod.instMeasurableSpace :=
    (measurable_snd.comp measurable_snd).comap_le
  have hX_res : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) 2 P :=
    hX.sub (hX.condExp one_le_two)
  have hY_res : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) 2 P :=
    hY.sub (hY.condExp one_le_two)
  have hcov_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
      (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω)) P :=
    hX_res.integrable_mul hY_res
  have hvar_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω) P :=
    integrable_condVar
  have hnum : ∫ ω, P[fun ω' ↦ (ω'.2.1 - P[fun ω'' ↦ ω''.2.1 | mZ] ω') *
      (ω'.1 - P[fun ω'' ↦ ω''.1 | mZ] ω') | mZ] ω ∂P =
      ∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P :=
    integral_condExp hmZ_le
  have hden_eq : ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P =
      ∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P := by
    rw [← setIntegral_univ, setIntegral_condVar (hm := hmZ_le) hX_res.integrable_sq .univ,
      setIntegral_univ]
  have hden_nn : 0 ≤ ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P := by
    rw [hden_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hden_pos : 0 < ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P :=
    lt_of_le_of_ne hden_nn (Ne.symm hden)
  refine ⟨hcov_int, hvar_int, hden_pos, ?_⟩
  rw [partiallyLinearTarget_def, hnum, hden_eq]

/-- When the conditional mean is partially linear `f(x, z) = θ * x + g(z)` and
`0 < E_P[Var_P(X | Z)]`, `partiallyLinearTarget P` equals `avgPartialEffect1D P f`. -/
theorem partiallyLinearTarget_eq_avgPartialEffect_of_linear {𝒵 : Type*} [MeasurableSpace 𝒵]
    {P : Measure (ℝ × ℝ × 𝒵)} [IsProbabilityMeasure P] {f : ℝ → 𝒵 → ℝ} {θ : ℝ} {g : 𝒵 → ℝ}
    (hX : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) 2 P)
    (hY : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) 2 P)
    (hf_ce : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 |
        MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2)
    (hg_meas : Measurable g)
    (hf_eq : ∀ x z, f x z = θ * x + g z)
    (hden : 0 < ∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 |
        MeasurableSpace.comap (fun ω' : ℝ × ℝ × 𝒵 ↦ ω'.2.2) inferInstance] ω) ^ 2 ∂P) :
    partiallyLinearTarget P = avgPartialEffect1D P f := by
  let mXZ : MeasurableSpace (ℝ × ℝ × 𝒵) := MeasurableSpace.comap Prod.snd inferInstance
  let mZ : MeasurableSpace (ℝ × ℝ × 𝒵) :=
    MeasurableSpace.comap (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.2) inferInstance
  have hmZ_le_mXZ : mZ ≤ mXZ := by
    rintro s ⟨t, ht, rfl⟩
    exact ⟨Set.univ ×ˢ t, MeasurableSet.univ.prod ht, by ext ω; simp⟩
  have hmXZ_le : mXZ ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have hY_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1) P := hY.integrable one_le_two
  have hX_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) P := hX.integrable one_le_two
  have hf_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ f ω.2.1 ω.2.2) P :=
    integrable_condExp.congr hf_ce
  have hg_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.2) P := by
    have heq : (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.2) =
        fun ω ↦ f ω.2.1 ω.2.2 - θ * ω.2.1 := funext fun ω ↦ by rw [hf_eq]; ring
    rw [heq]; exact hf_int.sub (hX_int.const_mul θ)
  have hg_sm : StronglyMeasurable[mZ] (fun ω : ℝ × ℝ × 𝒵 ↦ g ω.2.2) :=
    (hg_meas.comp (show Measurable[mZ] (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.2) from
      fun _ hs ↦ ⟨_, hs, rfl⟩)).stronglyMeasurable
  have hce_Y_mZ : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 | mZ] =ᵐ[P]
      fun ω ↦ θ * P[fun ω' ↦ ω'.2.1 | mZ] ω + g ω.2.2 := by
    have htower :=
      condExp_condExp_of_le (μ := P) hmZ_le_mXZ hmXZ_le (f := fun ω : ℝ × ℝ × 𝒵 ↦ ω.1)
    have hcongr := condExp_congr_ae (μ := P) (m := mZ) hf_ce
    have heq_f : (fun ω : ℝ × ℝ × 𝒵 ↦ f ω.2.1 ω.2.2) =
        (θ • fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) + fun ω ↦ g ω.2.2 := funext fun ω ↦ by simp [hf_eq]
    have hadd := condExp_add (m := mZ) (hX_int.smul θ) hg_int
    have hsmul := condExp_smul (μ := P) θ (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) mZ
    have hself := condExp_of_stronglyMeasurable (hmZ_le_mXZ.trans hmXZ_le) hg_sm hg_int
    filter_upwards [htower, hcongr, hadd, hsmul] with ω h1 h2 h3 h4
    have h5 := congrFun hself ω
    rw [← h1, h2, heq_f, h3, Pi.add_apply, h4, Pi.smul_apply, smul_eq_mul, h5]
  have hX_res : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) 2 P :=
    hX.sub (hX.condExp one_le_two)
  have hY_res : MemLp (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) 2 P :=
    hY.sub (hY.condExp one_le_two)
  have hcross_zero : ∫ ω : ℝ × ℝ × 𝒵,
      (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2) ∂P = 0 := by
    have hint_c : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2)) P := by
      have heq : (fun ω : ℝ × ℝ × 𝒵 ↦
          (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2)) =ᵐ[P]
          fun ω ↦ (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) *
            ((ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) -
              θ * (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω)) := by
        filter_upwards [hce_Y_mZ] with ω hω
        rw [hf_eq, hω]; ring
      exact ((hX_res.integrable_mul hY_res).sub (hX_res.integrable_sq.const_mul θ)).congr
        (heq.symm.mono fun ω hω ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply] at hω ⊢
          rw [← hω]; ring)
    have hm_fst_mXZ : Measurable[mXZ] (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1) :=
      measurable_fst.comp (show Measurable[mXZ] (Prod.snd : ℝ × ℝ × 𝒵 → ℝ × 𝒵) from
        fun _ hs ↦ ⟨_, hs, rfl⟩)
    have hw_sm : AEStronglyMeasurable[mXZ]
        (fun ω : ℝ × ℝ × 𝒵 ↦ ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) P :=
      (hm_fst_mXZ.stronglyMeasurable.sub
        (stronglyMeasurable_condExp.mono hmZ_le_mXZ)).aestronglyMeasurable
    have hmul_fn : (fun ω : ℝ × ℝ × 𝒵 ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2)) =
        (fun ω ↦ ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * fun ω ↦ ω.1 - f ω.2.1 ω.2.2 := rfl
    have hpull := condExp_mul_of_aestronglyMeasurable_left hw_sm (hmul_fn ▸ hint_c)
      (hY_int.sub hf_int)
    have hf_sm_XZ : StronglyMeasurable[mXZ] (fun ω : ℝ × ℝ × 𝒵 ↦ f ω.2.1 ω.2.2) := by
      have heq : (fun ω : ℝ × ℝ × 𝒵 ↦ f ω.2.1 ω.2.2) =
          fun ω ↦ θ * ω.2.1 + g ω.2.2 := funext fun ω ↦ hf_eq ω.2.1 ω.2.2
      rw [heq]
      exact (hm_fst_mXZ.stronglyMeasurable.const_mul θ).add (hg_sm.mono hmZ_le_mXZ)
    have hce_zero : P[fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 - f ω.2.1 ω.2.2 | mXZ] =ᵐ[P] 0 := by
      have hsub := condExp_sub (m := mXZ) hY_int hf_int
      have hself := condExp_of_stronglyMeasurable hmXZ_le hf_sm_XZ hf_int
      have hfn : (fun ω : ℝ × ℝ × 𝒵 ↦ ω.1 - f ω.2.1 ω.2.2) =
          (fun ω ↦ ω.1) - fun ω ↦ f ω.2.1 ω.2.2 := rfl
      filter_upwards [hsub, hf_ce] with ω h1 h2
      have h3 := congrFun hself ω
      change (P[fun ω' ↦ ω'.1 - f ω'.2.1 ω'.2.2 | mXZ]) ω = 0
      rw [hfn, h1, Pi.sub_apply, h2, h3, sub_self]
    rw [← integral_condExp hmXZ_le]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hce_zero] with ω h1 h2
    have hpull' : (P[fun ω' ↦ (ω'.2.1 - P[fun ω'' ↦ ω''.2.1 | mZ] ω') *
        (ω'.1 - f ω'.2.1 ω'.2.2) | mXZ]) ω =
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) *
          (P[fun ω' ↦ ω'.1 - f ω'.2.1 ω'.2.2 | mXZ]) ω := h1
    change (P[fun ω' ↦ (ω'.2.1 - P[fun ω'' ↦ ω''.2.1 | mZ] ω') *
      (ω'.1 - f ω'.2.1 ω'.2.2) | mXZ]) ω = 0
    rw [hpull', h2, Pi.zero_apply, mul_zero]
  have hnum_eq : ∫ ω : ℝ × ℝ × 𝒵,
      (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P =
      θ * ∫ ω : ℝ × ℝ × 𝒵, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P := by
    have heq : (fun ω : ℝ × ℝ × 𝒵 ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω)) =ᵐ[P]
        fun ω ↦ (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2) +
          θ * (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 := by
      filter_upwards [hce_Y_mZ] with ω hω
      rw [hf_eq, hω]; ring
    have hmul_int : Integrable (fun ω : ℝ × ℝ × 𝒵 ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2)) P := by
      have heq2 : (fun ω : ℝ × ℝ × 𝒵 ↦
          (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - f ω.2.1 ω.2.2)) =ᵐ[P]
          fun ω ↦ (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) -
            θ * (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 := by
        filter_upwards [hce_Y_mZ] with ω hω
        rw [hf_eq, hω]; ring
      exact ((hX_res.integrable_mul hY_res).sub (hX_res.integrable_sq.const_mul θ)).congr
        heq2.symm
    have hadd := integral_add hmul_int (hX_res.integrable_sq.const_mul θ)
    rw [integral_congr_ae heq, hadd, hcross_zero, zero_add, integral_const_mul]
  have hape : avgPartialEffect1D P f = θ := by
    rw [avgPartialEffect1D_def]
    have hd : ∀ ω : ℝ × ℝ × 𝒵, deriv (fun u ↦ f u ω.2.2) ω.2.1 = θ := fun ω ↦ by
      have heq : (fun u ↦ f u ω.2.2) = fun u ↦ θ * u + g ω.2.2 := funext fun u ↦ hf_eq u ω.2.2
      rw [heq]
      exact (((hasDerivAt_id ω.2.1).const_mul θ).add_const (g ω.2.2)).congr_deriv
        (by ring) |>.deriv
    simp_rw [hd, integral_const, probReal_univ, one_smul]
  rw [partiallyLinearTarget_def]
  change (∫ ω : ℝ × ℝ × 𝒵,
      (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P) /
      (∫ ω : ℝ × ℝ × 𝒵, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P) =
    avgPartialEffect1D P f
  rw [hnum_eq, mul_div_cancel_right₀ _ hden.ne', hape]

/-- **Non-Equality Witness for Misspecified Partially Linear Target** (Appendix E.3.3,
line 2653): on the heteroscedastic `Bool`-mixture Gaussian law `P_Z = (1/2) δ_false + (1/2) δ_true`
with `X | false ~ N(0, 1)`, `X | true ~ N(0, 2)`, and `Y = f(X, Z) = if Z then X else 0`,
`partiallyLinearTarget P = 2 / 3 ≠ 1 / 2 = avgPartialEffect1D P f`. -/
theorem exists_partiallyLinearTarget_ne_avgPartialEffect :
    ∃ (P : Measure (ℝ × ℝ × Bool)) (p f : ℝ → Bool → ℝ),
      IsProbabilityMeasure P ∧
        (∀ x z, 0 < p x z) ∧
        (∀ z, ∫ x, p x z = 1) ∧
        (P[fun ω ↦ ω.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
          fun ω ↦ f ω.2.1 ω.2.2) ∧
        MemLp (fun ω : ℝ × ℝ × Bool ↦ ω.2.1) 2 P ∧
        MemLp (fun ω : ℝ × ℝ × Bool ↦ ω.1) 2 P ∧
        0 < ∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 |
            MeasurableSpace.comap (fun ω' : ℝ × ℝ × Bool ↦ ω'.2.2) inferInstance] ω) ^ 2 ∂P ∧
        partiallyLinearTarget P = 2 / 3 ∧
        avgPartialEffect1D P f = 1 / 2 ∧
        partiallyLinearTarget P ≠ avgPartialEffect1D P f := by
  let P_Z : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let p : ℝ → Bool → ℝ := fun x z ↦ if z then gaussianPDFReal 0 2 x else gaussianPDFReal 0 1 x
  let f : ℝ → Bool → ℝ := fun x z ↦ if z then x else 0
  let ν : Measure (ℝ × Bool) :=
    (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2))
  let Φ : ℝ × Bool → ℝ × ℝ × Bool := fun xz ↦ (f xz.1 xz.2, xz)
  let P : Measure (ℝ × ℝ × Bool) := ν.map Φ
  have hPZ_univ : P_Z Set.univ = 1 := by
    simp only [P_Z, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hPZ_prob : IsProbabilityMeasure P_Z := ⟨hPZ_univ⟩
  have hp_meas : Measurable (Function.uncurry p) :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
      ((measurable_gaussianPDFReal 0 2).comp measurable_fst)
      ((measurable_gaussianPDFReal 0 1).comp measurable_fst)
  have hf_meas : Measurable (Function.uncurry f) :=
    Measurable.ite ((measurableSet_singleton true).preimage measurable_snd)
      measurable_fst measurable_const
  have hΦ_meas : Measurable Φ := hf_meas.prodMk measurable_id
  have hPZ_sm : ∀ (h : Bool → ℝ), ∫ z, h z ∂P_Z = (1 / 2 : ℝ) * h false + (1 / 2 : ℝ) * h true :=
    fun h ↦ by
      have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      simp only [P_Z]
      rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num
  have hp_pos : ∀ x z, 0 < p x z := fun x z ↦ by
    cases z <;> exact gaussianPDFReal_pos 0 _ x (by norm_num)
  have hp_int1 : ∀ z, ∫ x, p x z = 1 := fun z ↦ by
    cases z <;> exact integral_gaussianPDFReal_eq_one 0 (by norm_num)
  have hν_univ : ν Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show (fun xz : ℝ × Bool ↦ ENNReal.ofReal (p xz.1 xz.2)) =
        fun xz ↦ ENNReal.ofReal (Function.uncurry p xz) from rfl,
      lintegral_prod_symm _ hp_meas.ennreal_ofReal.aemeasurable]
    have hfib : ∀ z : Bool, ∫⁻ x : ℝ, ENNReal.ofReal (Function.uncurry p (x, z)) = 1 := fun z ↦ by
      cases z
      · simpa [p] using lintegral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
      · simpa [p] using lintegral_gaussianPDFReal_eq_one 0 (v := 2) (by norm_num)
    simp_rw [hfib]
    rw [lintegral_const, one_mul, hPZ_univ]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ, hν_univ]⟩
  have hP_eval : ∀ (Ψ : ℝ × ℝ × Bool → ℝ), Measurable Ψ →
      Integrable (fun x : ℝ ↦ Ψ (0, x, false)) (gaussianReal 0 1) →
      Integrable (fun x : ℝ ↦ Ψ (x, x, true)) (gaussianReal 0 2) →
      Integrable Ψ P ∧
        ∫ ω, Ψ ω ∂P = (1 / 2 : ℝ) * ∫ x, Ψ (0, x, false) ∂gaussianReal 0 1 +
          (1 / 2 : ℝ) * ∫ x, Ψ (x, x, true) ∂gaussianReal 0 2 := by
    intro Ψ hΨ h0 h1
    have h0_vol : Integrable (fun x : ℝ ↦ Ψ (0, x, false) * p x false) volume := by
      have h0' := h0
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        integrable_withDensity_iff (measurable_gaussianPDF 0 1)
          (.of_forall fun _ ↦ gaussianPDF_lt_top)] at h0'
      refine h0'.congr (.of_forall fun x ↦ ?_)
      simp [p, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
    have h1_vol : Integrable (fun x : ℝ ↦ Ψ (x, x, true) * p x true) volume := by
      have h1' := h1
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : ℝ≥0) ≠ 0),
        integrable_withDensity_iff (measurable_gaussianPDF 0 2)
          (.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1'
      refine h1'.congr (.of_forall fun x ↦ ?_)
      simp [p, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 2 x)]
    have h_fib : ∀ z : Bool, Integrable (fun x : ℝ ↦ Ψ (Φ (x, z)) * p x z) volume := by
      intro z; cases z
      · simpa [Φ, f] using h0_vol
      · simpa [Φ, f] using h1_vol
    have h_prod_int : Integrable (fun xz : ℝ × Bool ↦ Ψ (Φ xz) * p xz.1 xz.2)
        (volume.prod P_Z) := by
      have hmul_eq : (fun xz : ℝ × Bool ↦ Ψ (Φ xz) * p xz.1 xz.2) =
          (Ψ ∘ Φ) * Function.uncurry p := rfl
      rw [hmul_eq, integrable_prod_iff' ((hΨ.comp hΦ_meas).mul hp_meas).aestronglyMeasurable]
      exact ⟨.of_forall h_fib, Integrable.of_finite⟩
    have hν_int : Integrable (fun xz : ℝ × Bool ↦ Ψ (Φ xz)) ν := by
      rw [show ν = (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (Function.uncurry p xz))
          from rfl,
        integrable_withDensity_iff_integrable_smul' hp_meas.ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine h_prod_int.congr (.of_forall fun ⟨x, z⟩ ↦ ?_)
      dsimp only
      rw [Function.uncurry_apply_pair, ENNReal.toReal_ofReal (hp_pos x z).le,
        smul_eq_mul, mul_comm]
    have hP_int : Integrable Ψ P :=
      (integrable_map_measure hΨ.aestronglyMeasurable hΦ_meas.aemeasurable).mpr hν_int
    refine ⟨hP_int, ?_⟩
    rw [integral_map hΦ_meas.aemeasurable hΨ.aestronglyMeasurable]
    change ∫ xz : ℝ × Bool, Ψ (Φ xz) ∂((volume.prod P_Z).withDensity
      (fun xz ↦ ENNReal.ofReal (Function.uncurry p xz))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq1 : (fun xz : ℝ × Bool ↦
        (ENNReal.ofReal (Function.uncurry p xz)).toReal • Ψ (Φ xz)) =
        fun xz ↦ Ψ (Φ xz) * p xz.1 xz.2 := funext fun ⟨x, z⟩ ↦ by
      rw [Function.uncurry_apply_pair, ENNReal.toReal_ofReal (hp_pos x z).le,
        smul_eq_mul, mul_comm]
    rw [heq1, integral_prod_symm _ h_prod_int, hPZ_sm]
    have hf0 : ∫ x, Ψ (Φ (x, false)) * p x false = ∫ x, Ψ (0, x, false) ∂gaussianReal 0 1 := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Φ, f, p, smul_eq_mul, mul_comm])
    have hf1 : ∫ x, Ψ (Φ (x, true)) * p x true = ∫ x, Ψ (x, x, true) ∂gaussianReal 0 2 := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (2 : ℝ≥0) ≠ 0)]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Φ, f, p, smul_eq_mul, mul_comm])
    rw [hf0, hf1]
  have hid_mem1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hid_mem2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 2) := memLp_id_gaussianReal 2
  have hX_sq_int : Integrable (fun ω : ℝ × ℝ × Bool ↦ ω.2.1 ^ 2) P :=
    (hP_eval (fun ω ↦ ω.2.1 ^ 2) ((measurable_fst.comp measurable_snd).pow_const 2)
      hid_mem1.integrable_sq hid_mem2.integrable_sq).1
  have hX_lp : MemLp (fun ω : ℝ × ℝ × Bool ↦ ω.2.1) 2 P :=
    (memLp_two_iff_integrable_sq_norm (measurable_fst.comp measurable_snd).aestronglyMeasurable).mpr
      (hX_sq_int.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
  have hY_sq_int : Integrable (fun ω : ℝ × ℝ × Bool ↦ ω.1 ^ 2) P :=
    (hP_eval (fun ω ↦ ω.1 ^ 2) (measurable_fst.pow_const 2)
      (by simp) hid_mem2.integrable_sq).1
  have hY_lp : MemLp (fun ω : ℝ × ℝ × Bool ↦ ω.1) 2 P :=
    (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mpr
      (hY_sq_int.congr (.of_forall fun ω ↦ by simp [Real.norm_eq_abs]))
  let mXZ : MeasurableSpace (ℝ × ℝ × Bool) := MeasurableSpace.comap Prod.snd inferInstance
  let mZ : MeasurableSpace (ℝ × ℝ × Bool) :=
    MeasurableSpace.comap (fun ω : ℝ × ℝ × Bool ↦ ω.2.2) inferInstance
  have hf_ce : P[fun ω ↦ ω.1 | mXZ] =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2 := by
    have hae : (fun ω : ℝ × ℝ × Bool ↦ ω.1) =ᵐ[P] fun ω ↦ f ω.2.1 ω.2.2 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hmeas : @MeasurableSet (ℝ × ℝ × Bool) Prod.instMeasurableSpace
          {ω : ℝ × ℝ × Bool | ω.1 = f ω.2.1 ω.2.2}ᶜ :=
        (measurableSet_eq_fun measurable_fst (hf_meas.comp measurable_snd)).compl
      have hpre : Φ ⁻¹' {ω : ℝ × ℝ × Bool | ω.1 = f ω.2.1 ω.2.2}ᶜ = ∅ := by
        ext xz; simp [Φ]
      change P {ω : ℝ × ℝ × Bool | ω.1 = f ω.2.1 ω.2.2}ᶜ = 0
      dsimp only [P]
      rw [Measure.map_apply hΦ_meas hmeas, hpre, measure_empty]
    have hf_sm : StronglyMeasurable[mXZ] (fun ω : ℝ × ℝ × Bool ↦ f ω.2.1 ω.2.2) :=
      (hf_meas.comp (show Measurable[mXZ] (Prod.snd : ℝ × ℝ × Bool → ℝ × Bool) from
        fun _ hs ↦ ⟨_, hs, rfl⟩)).stronglyMeasurable
    have hf_int : Integrable (fun ω : ℝ × ℝ × Bool ↦ f ω.2.1 ω.2.2) P :=
      (hY_lp.integrable one_le_two).congr hae
    exact (condExp_congr_ae hae).trans
      (.of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable measurable_snd.comap_le
        hf_sm hf_int) ω)
  have hmZ_le : mZ ≤ Prod.instMeasurableSpace :=
    (measurable_snd.comp measurable_snd).comap_le
  have hid_int1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    hid_mem1.integrable one_le_two
  have hid_int2 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 2) :=
    hid_mem2.integrable one_le_two
  have hX_ce_Z : P[fun ω : ℝ × ℝ × Bool ↦ ω.2.1 | mZ] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ_le (hX_lp.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rcases hs with ⟨A, hA, rfl⟩
    have h_ind := (hP_eval (fun ω ↦ ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}).indicator
        (fun ω' ↦ ω'.2.1) ω)
      ((measurable_fst.comp measurable_snd).indicator
        (hA.preimage (measurable_snd.comp measurable_snd)))
      (by
        by_cases hfA : false ∈ A
        · simpa [Set.indicator, hfA] using hid_int1
        · simp [Set.indicator, hfA])
      (by
        by_cases htA : true ∈ A
        · simpa [Set.indicator, htA] using hid_int2
        · simp [Set.indicator, htA])).2
    have h0 : ∫ x, ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}.indicator
        (fun ω' ↦ ω'.2.1) (0, x, false)) ∂gaussianReal 0 1 = 0 := by
      by_cases hfA : false ∈ A <;> simp [Set.indicator, hfA]
    have h1 : ∫ x, ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}.indicator
        (fun ω' ↦ ω'.2.1) (x, x, true)) ∂gaussianReal 0 2 = 0 := by
      by_cases htA : true ∈ A <;> simp [Set.indicator, htA]
    change ∫ ω in {ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}, (0 : ℝ) ∂P =
      ∫ ω in (fun ω : ℝ × ℝ × Bool ↦ ω.2.2) ⁻¹' A, ω.2.1 ∂P
    rw [integral_zero, ← integral_indicator (hmZ_le _ ⟨A, hA, rfl⟩)]
    exact (h_ind.trans (by rw [h0, h1, mul_zero, add_zero])).symm
  have hY_ce_Z : P[fun ω : ℝ × ℝ × Bool ↦ ω.1 | mZ] =ᵐ[P] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmZ_le (hY_lp.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rcases hs with ⟨A, hA, rfl⟩
    have h_ind := (hP_eval (fun ω ↦ ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}).indicator
        (fun ω' ↦ ω'.1) ω)
      (measurable_fst.indicator (hA.preimage (measurable_snd.comp measurable_snd)))
      (by
        by_cases hfA : false ∈ A <;> simp [Set.indicator, hfA])
      (by
        by_cases htA : true ∈ A
        · simpa [Set.indicator, htA] using hid_int2
        · simp [Set.indicator, htA])).2
    have h0 : ∫ x, ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}.indicator
        (fun ω' ↦ ω'.1) (0, x, false)) ∂gaussianReal 0 1 = 0 := by
      by_cases hfA : false ∈ A <;> simp [Set.indicator, hfA]
    have h1 : ∫ x, ({ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}.indicator
        (fun ω' ↦ ω'.1) (x, x, true)) ∂gaussianReal 0 2 = 0 := by
      by_cases htA : true ∈ A <;> simp [Set.indicator, htA]
    change ∫ ω in {ω' : ℝ × ℝ × Bool | ω'.2.2 ∈ A}, (0 : ℝ) ∂P =
      ∫ ω in (fun ω : ℝ × ℝ × Bool ↦ ω.2.2) ⁻¹' A, ω.1 ∂P
    rw [integral_zero, ← integral_indicator (hmZ_le _ ⟨A, hA, rfl⟩)]
    exact (h_ind.trans (by rw [h0, h1, mul_zero, add_zero])).symm
  have hsq1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hsq2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 2 = 2 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 2)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa using hv
  have hden_eq : ∫ ω : ℝ × ℝ × Bool, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P = 3 / 2 := by
    have hae : (fun ω : ℝ × ℝ × Bool ↦ (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2) =ᵐ[P]
        fun ω ↦ ω.2.1 ^ 2 := by
      filter_upwards [hX_ce_Z] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, (hP_eval (fun ω ↦ ω.2.1 ^ 2)
      ((measurable_fst.comp measurable_snd).pow_const 2) hid_mem1.integrable_sq
      hid_mem2.integrable_sq).2]
    simp only [hsq1, hsq2]; norm_num
  have hnum_eq : ∫ ω : ℝ × ℝ × Bool,
      (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω) ∂P = 1 := by
    have hae : (fun ω : ℝ × ℝ × Bool ↦
        (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) * (ω.1 - P[fun ω' ↦ ω'.1 | mZ] ω)) =ᵐ[P]
        fun ω ↦ ω.2.1 * ω.1 := by
      filter_upwards [hX_ce_Z, hY_ce_Z] with ω h1 h2
      simp [h1, h2]
    rw [integral_congr_ae hae, (hP_eval (fun ω ↦ ω.2.1 * ω.1)
      ((measurable_fst.comp measurable_snd).mul measurable_fst)
      (by simp)
      (hid_mem2.integrable_sq.congr (.of_forall fun x ↦ by simp only [id_eq, sq]))).2]
    have h0 : ∫ x : ℝ, x * (0 : ℝ) ∂gaussianReal 0 1 = 0 := by simp
    have h1 : ∫ x : ℝ, x * x ∂gaussianReal 0 2 = 2 := by simpa only [sq] using hsq2
    rw [h0, h1]; norm_num
  have hX_res : MemLp (fun ω : ℝ × ℝ × Bool ↦ ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) 2 P :=
    hX_lp.sub (hX_lp.condExp one_le_two)
  have hvar_eq : ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P =
      ∫ ω, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P := by
    rw [← setIntegral_univ, setIntegral_condVar (hm := hmZ_le) hX_res.integrable_sq .univ,
      setIntegral_univ]
  have hvar_ne : ∫ ω, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P ≠ 0 := by
    rw [hvar_eq, hden_eq]; norm_num
  obtain ⟨-, -, hvar_pos, hplt_rep⟩ :=
    partiallyLinearTarget_eq_condExp_div_condVar hX_lp hY_lp hvar_ne
  have hplt : partiallyLinearTarget P = 2 / 3 := by
    rw [hplt_rep]
    change (∫ ω : ℝ × ℝ × Bool, P[fun ω' ↦ (ω'.2.1 - P[fun ω'' ↦ ω''.2.1 | mZ] ω') *
        (ω'.1 - P[fun ω'' ↦ ω''.1 | mZ] ω') | mZ] ω ∂P) /
      (∫ ω : ℝ × ℝ × Bool, (Var[fun ω' ↦ ω'.2.1; P | mZ]) ω ∂P) = 2 / 3
    rw [integral_condExp hmZ_le, hvar_eq, hnum_eq, hden_eq]
    norm_num
  have hape : avgPartialEffect1D P f = 1 / 2 := by
    rw [avgPartialEffect1D_def]
    have hderiv_eq : (fun ω : ℝ × ℝ × Bool ↦ deriv (fun u ↦ f u ω.2.2) ω.2.1) =
        fun ω ↦ if ω.2.2 then (1 : ℝ) else 0 := by
      ext ω; cases ω.2.2 <;> simp [f]
    rw [hderiv_eq, (hP_eval (fun ω ↦ if ω.2.2 then (1 : ℝ) else 0)
      (Measurable.ite ((measurableSet_singleton true).preimage (measurable_snd.comp measurable_snd))
        measurable_const measurable_const)
      (integrable_const (0 : ℝ)) (integrable_const (1 : ℝ))).2]
    simp
  refine ⟨P, p, f, hP_prob, hp_pos, hp_int1, hf_ce, hX_lp, hY_lp, ?_, hplt, hape, ?_⟩
  · change 0 < ∫ ω : ℝ × ℝ × Bool, (ω.2.1 - P[fun ω' ↦ ω'.2.1 | mZ] ω) ^ 2 ∂P
    rw [← hvar_eq]
    exact hvar_pos
  · rw [hplt, hape]; norm_num

end PartiallyLinear

end Papers.arxiv_2308_09207
