module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ante Bing, Donna Spiegelman, Daniel Nevo,
   Judith J. Lok, "Learn-As-you-GO (LAGO) Trials: Optimizing Treatments and Preventing Trial
   Failure Through Ongoing Learning", arXiv:2307.06552 (v1), https://arxiv.org/abs/2307.06552.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LAGO Generalized Linear Model Setting and Score Calculus

This module formalizes the generalized linear model (GLM) regression carriers, design algebra,
single-observation estimating scores, exact Fréchet derivatives, and canonical link specializations
for Learn-As-you-GO (LAGO) trials from Bing, Spiegelman, Nevo, and Lok (`arXiv:2307.06552v1`):

1. **GLM Parameter Space & Design Algebra**: parameter index type
   `ParamIdx p q := Unit ⊕ Fin p ⊕ Fin q`, coordinate projections (`intercept`, `treatmentCoeff`,
   `covariateCoeff`), constructor `mkParam`, design vector `designVec`, and inner-product
   decomposition (`inner_designVec`).
2. **GLM Conditional Mean, Score Factor & Exact Derivatives**: conditional mean `glmMean` and its
   link-scale identity `link_glmMean_eq`, gradient factor `glmScoreFactor`, rank-one symmetric outer
   product `outerProd`, single-observation estimating score `glmObsScore`, and exact Fréchet
   derivatives (`hasFDerivAt_glmMean`, `hasFDerivAt_glmScoreFactor`, `hasFDerivAt_glmObsScore`,
   `hasFDerivAt_glmObsScore_self`).
3. **Log Link and Logit Link Specializations**: explicit score formulas for the log link
   (`glmScoreFactor_exp`, `glmObsScore_exp`) and smooth regularity, strict monotonicity, range in
   `(0, 1)`, and logit inversion identity for the logistic inverse link `logisticInvLink`.

## Main declarations

* `Papers.arxiv_2307_06552.ParamIdx`, `Papers.arxiv_2307_06552.designVec`,
  `Papers.arxiv_2307_06552.inner_designVec`: GLM parameter and design space.
* `Papers.arxiv_2307_06552.glmMean`, `Papers.arxiv_2307_06552.link_glmMean_eq`,
  `Papers.arxiv_2307_06552.glmScoreFactor`, `Papers.arxiv_2307_06552.outerProd`,
  `Papers.arxiv_2307_06552.glmObsScore`, `Papers.arxiv_2307_06552.hasFDerivAt_glmMean`,
  `Papers.arxiv_2307_06552.hasFDerivAt_glmObsScore`,
  `Papers.arxiv_2307_06552.hasFDerivAt_glmObsScore_self`: GLM conditional mean, estimating
  score, and exact Jacobian formulas.
* `Papers.arxiv_2307_06552.glmScoreFactor_exp`, `Papers.arxiv_2307_06552.glmObsScore_exp`,
  `Papers.arxiv_2307_06552.logisticInvLink`, `Papers.arxiv_2307_06552.logit_logisticInvLink`,
  `Papers.arxiv_2307_06552.contDiff_logisticInvLink`,
  `Papers.arxiv_2307_06552.strictMono_logisticInvLink`,
  `Papers.arxiv_2307_06552.deriv_logisticInvLink_pos`: log-link and logit-link specializations.

## Source correspondence

From `main.tex` (`arXiv:2307.06552v1`):

* Section `\ref{setting}`, Assumption `\ref{glm_model_assumption}`, eq. `(\ref{contmodel})`:
  `ParamIdx`, `designVec`, `inner_designVec`, `glmMean`, `link_glmMean_eq`, `glmScoreFactor`,
  `glmObsScore`.
* Sections `\ref{simulation section}` and `\ref{application}` (logit link): `logisticInvLink`,
  `logit_logisticInvLink`, `contDiff_logisticInvLink`, `strictMono_logisticInvLink`,
  `deriv_logisticInvLink_pos`.
* Appendix `\ref{appendix_loglink}`, eq. `(\ref{big_U_1})`: `glmScoreFactor_exp`,
  `glmObsScore_exp`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2307_06552

/-! ### 1. GLM Parameter Space, Design Algebra, and Estimating Score -/

/-- Index type for the GLM regression parameter vector
$\beta = (\beta_0, \beta_1^T, \beta_2^T)^T \in \mathbb{R}^{1 + p + q}$, consisting of an
intercept (`Unit`), $p$ treatment-package components (`Fin p`), and $q$ baseline center-level
covariates (`Fin q`). -/
abbrev ParamIdx (p q : ℕ) : Type := Unit ⊕ Fin p ⊕ Fin q

/-- Intercept coordinate $\beta_0$ of a GLM parameter vector. -/
def intercept {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) : ℝ :=
  β (Sum.inl ())

/-- Treatment-package coefficient vector $\beta_1 \in \mathbb{R}^p$ of a GLM parameter
vector. -/
def treatmentCoeff {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun r ↦ β (Sum.inr (Sum.inl r))

/-- Center-covariate coefficient vector $\beta_2 \in \mathbb{R}^q$ of a GLM parameter vector. -/
def covariateCoeff {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 fun s ↦ β (Sum.inr (Sum.inr s))

/-- Assemble a GLM parameter vector $(\beta_0, \beta_1, \beta_2)$ in
$\mathbb{R}^{1 + p + q}$. -/
def mkParam {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (ParamIdx p q) :=
  WithLp.toLp 2 (Sum.elim (fun _ ↦ β₀) (Sum.elim (fun r ↦ β₁ r) (fun s ↦ β₂ s)))

/-- GLM design vector $(1, a^T, z^T)^T \in \mathbb{R}^{1 + p + q}$ formed from treatment
dosages $a \in \mathbb{R}^p$ and center covariates $z \in \mathbb{R}^q$. -/
def designVec {p q : ℕ} (a : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  mkParam 1 a z

theorem intercept_apply {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) :
    intercept β = β (Sum.inl ()) := rfl

@[simp]
theorem treatmentCoeff_apply {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) (r : Fin p) :
    treatmentCoeff β r = β (Sum.inr (Sum.inl r)) := rfl

@[simp]
theorem covariateCoeff_apply {p q : ℕ} (β : EuclideanSpace ℝ (ParamIdx p q)) (s : Fin q) :
    covariateCoeff β s = β (Sum.inr (Sum.inr s)) := rfl

@[simp]
theorem mkParam_inl {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) :
    mkParam β₀ β₁ β₂ (Sum.inl ()) = β₀ := rfl

@[simp]
theorem mkParam_inr_inl {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) (r : Fin p) :
    mkParam β₀ β₁ β₂ (Sum.inr (Sum.inl r)) = β₁ r := rfl

@[simp]
theorem mkParam_inr_inr {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) (s : Fin q) :
    mkParam β₀ β₁ β₂ (Sum.inr (Sum.inr s)) = β₂ s := rfl

@[simp]
theorem intercept_mkParam {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) :
    intercept (mkParam β₀ β₁ β₂) = β₀ := rfl

@[simp]
theorem treatmentCoeff_mkParam {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) :
    treatmentCoeff (mkParam β₀ β₁ β₂) = β₁ := by ext r; rfl

@[simp]
theorem covariateCoeff_mkParam {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) :
    covariateCoeff (mkParam β₀ β₁ β₂) = β₂ := by ext s; rfl

@[simp]
theorem mkParam_intercept_treatment_covariate {p q : ℕ}
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    mkParam (intercept β) (treatmentCoeff β) (covariateCoeff β) = β := by
  ext i; rcases i with ⟨⟩ | r | s <;> rfl

@[simp]
theorem designVec_inl {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    designVec a z (Sum.inl ()) = 1 := rfl

@[simp]
theorem designVec_inr_inl {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (r : Fin p) :
    designVec a z (Sum.inr (Sum.inl r)) = a r := rfl

@[simp]
theorem designVec_inr_inr {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (s : Fin q) :
    designVec a z (Sum.inr (Sum.inr s)) = z s := rfl

@[simp]
theorem intercept_designVec {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    intercept (designVec a z) = 1 := rfl

@[simp]
theorem treatmentCoeff_designVec {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    treatmentCoeff (designVec a z) = a := by ext r; rfl

@[simp]
theorem covariateCoeff_designVec {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    covariateCoeff (designVec a z) = z := by ext s; rfl

/-- Continuity of `designVec · z` with respect to treatment dosages `a`. -/
theorem continuous_designVec_left {p q : ℕ} (z : EuclideanSpace ℝ (Fin q)) :
    Continuous (fun a : EuclideanSpace ℝ (Fin p) ↦ designVec a z) := by
  refine PiLp.continuous_toLp 2 (fun _ : ParamIdx p q ↦ ℝ) |>.comp (continuous_pi_iff.mpr ?_)
  rintro (⟨⟩ | r | s)
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) r
  · exact continuous_const

/-- Continuity of `designVec` jointly in `(a, z)`. -/
theorem continuous_designVec {p q : ℕ} :
    Continuous (fun az : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
      designVec az.1 az.2) := by
  refine PiLp.continuous_toLp 2 (fun _ : ParamIdx p q ↦ ℝ) |>.comp (continuous_pi_iff.mpr ?_)
  rintro (⟨⟩ | r | s)
  · exact continuous_const
  · exact (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) r).comp continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) s).comp continuous_snd

/-- Inner product of an assembled parameter vector `mkParam β₀ β₁ β₂` with `β`. -/
theorem inner_mkParam {p q : ℕ} (β₀ : ℝ) (β₁ : EuclideanSpace ℝ (Fin p))
    (β₂ : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    ⟪mkParam β₀ β₁ β₂, β⟫_ℝ =
      β₀ * intercept β + ⟪β₁, treatmentCoeff β⟫_ℝ + ⟪β₂, covariateCoeff β⟫_ℝ := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_unique, RCLike.inner_apply,
    conj_trivial]
  have h0 : (default : Unit) = () := rfl
  simp only [h0, intercept_apply, treatmentCoeff_apply, covariateCoeff_apply, mkParam_inl,
    mkParam_inr_inl, mkParam_inr_inr]
  ring

/-- Inner product of the GLM design vector `designVec a z` with parameter vector `β`:
$\langle (1, a^T, z^T)^T, \beta \rangle = \beta_0 + \langle \beta_1, a \rangle +
\langle \beta_2, z \rangle$. -/
@[simp]
theorem inner_designVec {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    ⟪designVec a z, β⟫_ℝ =
      intercept β + ⟪treatmentCoeff β, a⟫_ℝ + ⟪covariateCoeff β, z⟫_ℝ := by
  rw [designVec, inner_mkParam, one_mul, real_inner_comm (treatmentCoeff β) a,
    real_inner_comm (covariateCoeff β) z]

/-- GLM conditional mean $h(\langle (1, a^T, z^T)^T, \beta \rangle)$ where $h = g^{-1}$ is the
inverse link function. -/
noncomputable def glmMean {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) : ℝ :=
  h ⟪designVec a z, β⟫_ℝ

/-- Unfolding lemma for `glmMean`. -/
theorem glmMean_def {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmMean h a z β = h ⟪designVec a z, β⟫_ℝ := rfl

/-- Evaluation lemma for `glmMean`. -/
@[grind =]
theorem glmMean_apply {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmMean h a z β = h ⟪designVec a z, β⟫_ℝ := rfl

/-- Link-scale GLM identity $g(\mu(a, z; \beta)) = \beta_0 + \langle \beta_1, a \rangle +
\langle \beta_2, z \rangle$ whenever $g$ is a left inverse of the inverse link $h$. -/
theorem link_glmMean_eq {p q : ℕ} {g h : ℝ → ℝ} (hgh : Function.LeftInverse g h)
    (a : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q))
    (β : EuclideanSpace ℝ (ParamIdx p q)) :
    g (glmMean h a z β) = intercept β + ⟪treatmentCoeff β, a⟫_ℝ + ⟪covariateCoeff β, z⟫_ℝ := by
  rw [glmMean_def, hgh _, inner_designVec]

/-- Continuity of `glmMean h · z β` in the intervention vector `a` when `h` is continuous. -/
theorem continuous_glmMean_left {p q : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ glmMean h x z β) :=
  hh.comp ((continuous_designVec_left z).inner continuous_const)

/-- Joint continuity of `glmMean h` when `h` is continuous. -/
theorem continuous_glmMean {p q : ℕ} {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      glmMean h x.1.1 x.1.2 x.2) :=
  hh.comp ((continuous_designVec.comp continuous_fst).inner continuous_snd)

/-- Gradient factor $\frac{\partial}{\partial \beta} h(\langle (1, a^T, z^T)^T, \beta \rangle)
= h'(\langle (1, a^T, z^T)^T, \beta \rangle) (1, a^T, z^T)^T$ of the GLM conditional mean. -/
noncomputable def glmScoreFactor {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  (deriv h ⟪designVec a z, β⟫_ℝ) • designVec a z

/-- Unfolding lemma for `glmScoreFactor`. -/
theorem glmScoreFactor_def {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmScoreFactor h a z β = (deriv h ⟪designVec a z, β⟫_ℝ) • designVec a z := rfl

/-- Evaluation lemma for `glmScoreFactor`. -/
@[grind =]
theorem glmScoreFactor_apply {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmScoreFactor h a z β = (deriv h ⟪designVec a z, β⟫_ℝ) • designVec a z := rfl

/-- Joint continuity of `glmScoreFactor h` when `h` is $C^1$. -/
theorem continuous_glmScoreFactor {p q : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      glmScoreFactor h x.1.1 x.1.2 x.2) := by
  have hd : Continuous (deriv h) := hh.continuous_deriv_one
  have hη : Continuous (fun x :
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        EuclideanSpace ℝ (ParamIdx p q) ↦
      ⟪designVec x.1.1 x.1.2, x.2⟫_ℝ) :=
    (continuous_designVec.comp continuous_fst).inner continuous_snd
  exact (hd.comp hη).smul (continuous_designVec.comp continuous_fst)

/-- Rank-one symmetric outer product $v v^T$ of a real Euclidean vector $v$. -/
def outerProd {ι : Type*} (v : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun r c ↦ v r * v c

/-- Unfolding lemma for `outerProd`. -/
theorem outerProd_def {ι : Type*} (v : EuclideanSpace ℝ ι) :
    outerProd v = Matrix.of fun r c ↦ v r * v c := rfl

/-- Entrywise evaluation of `outerProd`. -/
@[simp, grind =]
theorem outerProd_apply {ι : Type*} (v : EuclideanSpace ℝ ι) (r c : ι) :
    outerProd v r c = v r * v c := rfl

/-- Continuity of `outerProd`. -/
theorem continuous_outerProd {ι : Type*} :
    Continuous (outerProd : EuclideanSpace ℝ ι → Matrix ι ι ℝ) := by
  refine continuous_pi_iff.mpr fun r ↦ continuous_pi_iff.mpr fun c ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) r).mul
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) c)

/-- The rank-one outer product $v v^T$ is Hermitian (symmetric). -/
theorem isHermitian_outerProd {ι : Type*} (v : EuclideanSpace ℝ ι) :
    (outerProd v).IsHermitian := by
  ext r c; simp [mul_comm]

/-- Quadratic form evaluation of `outerProd v` on a coordinate vector `x`. -/
theorem dotProduct_mulVec_outerProd {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (x : ι → ℝ) :
    star x ⬝ᵥ outerProd v *ᵥ x = ⟪v, WithLp.toLp 2 x⟫_ℝ ^ 2 := by
  have h1 : star x ⬝ᵥ outerProd v *ᵥ x = (∑ r : ι, v r * x r) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, Finset.sum_mul, sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp [outerProd_apply]; ring
  have h2 : ⟪v, WithLp.toLp 2 x⟫_ℝ = ∑ r : ι, v r * x r := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [h1, h2]

/-- The rank-one outer product $v v^T$ is positive semidefinite. -/
theorem posSemidef_outerProd {ι : Type*} [Finite ι] (v : EuclideanSpace ℝ ι) :
    (outerProd v).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_outerProd v) fun x ↦ ?_
  rw [dotProduct_mulVec_outerProd]
  exact sq_nonneg _

/-- Action of the Euclidean operator `Matrix.toEuclideanCLM (outerProd v)` on a vector `w`:
$(v v^T) w = \langle v, w \rangle v$. -/
theorem toEuclideanCLM_outerProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (outerProd v) w = ⟪v, w⟫_ℝ • v := by
  ext r
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [outerProd_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Single-observation GLM estimating score
$(y - h(\langle (1, a^T, z^T)^T, \beta \rangle)) \frac{\partial}{\partial \beta}
h(\langle (1, a^T, z^T)^T, \beta \rangle)$. -/
noncomputable def glmObsScore {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (y : ℝ) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    EuclideanSpace ℝ (ParamIdx p q) :=
  (y - glmMean h a z β) • glmScoreFactor h a z β

/-- Unfolding lemma for `glmObsScore`. -/
theorem glmObsScore_def {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (y : ℝ) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmObsScore h a z y β = (y - glmMean h a z β) • glmScoreFactor h a z β := rfl

/-- Evaluation lemma for `glmObsScore`. -/
@[grind =]
theorem glmObsScore_apply {p q : ℕ} (h : ℝ → ℝ) (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (y : ℝ) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmObsScore h a z y β = (y - glmMean h a z β) • glmScoreFactor h a z β := rfl

private theorem innerSL_smul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (v : E) :
    innerSL ℝ (c • v) = c • innerSL ℝ v := by
  ext w; simp

/-- Fréchet derivative of the GLM conditional mean $\beta \mapsto h(\langle x, \beta \rangle)$
with respect to $\beta$. -/
theorem hasFDerivAt_glmMean {p q : ℕ} {h : ℝ → ℝ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q))
    (hh : DifferentiableAt ℝ h ⟪designVec a z, β⟫_ℝ) :
    HasFDerivAt (fun β' ↦ glmMean h a z β')
      (innerSL ℝ (glmScoreFactor h a z β)) β := by
  have hcomp := hh.hasDerivAt.comp_hasFDerivAt β (innerSL ℝ (designVec a z)).hasFDerivAt
  rw [glmScoreFactor_def, innerSL_smul_real]
  exact hcomp

/-- Fréchet derivative of the GLM gradient factor `glmScoreFactor h a z` with respect to
$\beta$ when $h$ is $C^2$. -/
theorem hasFDerivAt_glmScoreFactor {p q : ℕ} {h : ℝ → ℝ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q))
    (hh : ContDiff ℝ 2 h) :
    HasFDerivAt (fun β' ↦ glmScoreFactor h a z β')
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (deriv (deriv h) ⟪designVec a z, β⟫_ℝ • outerProd (designVec a z))) β := by
  have hderiv : HasDerivAt (deriv h) (deriv (deriv h) ⟪designVec a z, β⟫_ℝ)
      ⟪designVec a z, β⟫_ℝ :=
    (hh.differentiable_deriv_two _).hasDerivAt
  have hcomp :=
    (hderiv.comp_hasFDerivAt β (innerSL ℝ (designVec a z)).hasFDerivAt).smul_const
      (designVec a z)
  have hfun : (fun β' ↦ glmScoreFactor h a z β') =
      fun y ↦ (deriv h ∘ inner ℝ (designVec a z)) y • designVec a z := rfl
  rw [hfun]
  convert hcomp using 1
  ext w
  rw [map_smul, _root_.smul_apply, toEuclideanCLM_outerProd, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]

/-- Fréchet derivative of the single-observation GLM estimating score `glmObsScore h a z y`
with respect to $\beta$ when $h$ is $C^2$. -/
theorem hasFDerivAt_glmObsScore {p q : ℕ} {h : ℝ → ℝ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (y : ℝ) (β : EuclideanSpace ℝ (ParamIdx p q))
    (hh : ContDiff ℝ 2 h) :
    HasFDerivAt (fun β' ↦ glmObsScore h a z y β')
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (((y - glmMean h a z β) * deriv (deriv h) ⟪designVec a z, β⟫_ℝ) •
          outerProd (designVec a z) -
          outerProd (glmScoreFactor h a z β))) β := by
  have hmean : HasFDerivAt (fun β' ↦ y - glmMean h a z β')
      (-innerSL ℝ (glmScoreFactor h a z β)) β :=
    (hasFDerivAt_glmMean a z β ((hh.differentiable (by norm_num)).differentiableAt)).const_sub y
  have hprod := hmean.smul (hasFDerivAt_glmScoreFactor a z β hh)
  have hfun : (fun β' ↦ glmObsScore h a z y β') =
      (fun β' ↦ y - glmMean h a z β') • (fun β' ↦ glmScoreFactor h a z β') := rfl
  rw [hfun]
  convert hprod using 1
  ext w
  rw [map_sub, map_smul, sub_apply, smul_apply, toEuclideanCLM_outerProd,
    toEuclideanCLM_outerProd, add_apply, smul_apply, map_smul, smul_apply,
    toEuclideanCLM_outerProd, ContinuousLinearMap.smulRight_apply, neg_apply,
    innerSL_apply_apply, smul_smul, smul_smul, smul_smul, mul_assoc, neg_smul, sub_eq_add_neg]

/-- At $y = \mathrm{glmMean}\; h\; a\; z\; \beta$, the Fréchet derivative of the single-observation
estimating score simplifies to the negative rank-one Fisher information matrix
$-\mathrm{outerProd}(\mathrm{glmScoreFactor}\; h\; a\; z\; \beta)$. -/
theorem hasFDerivAt_glmObsScore_self {p q : ℕ} {h : ℝ → ℝ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q))
    (hh : ContDiff ℝ 2 h) :
    HasFDerivAt (fun β' ↦ glmObsScore h a z (glmMean h a z β) β')
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-outerProd (glmScoreFactor h a z β))) β := by
  simpa only [sub_self, zero_mul, zero_smul, zero_sub] using
    hasFDerivAt_glmObsScore a z (glmMean h a z β) β hh

/-! ### 2. Log Link and Logit Link Specializations -/

/-- For the log link ($h = \exp$), the gradient factor is
$\exp(\langle (1, a^T, z^T)^T, \beta \rangle) (1, a^T, z^T)^T$. -/
theorem glmScoreFactor_exp {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmScoreFactor Real.exp a z β =
      Real.exp ⟪designVec a z, β⟫_ℝ • designVec a z := by
  rw [glmScoreFactor_def, Real.deriv_exp]

/-- For the log link ($h = \exp$), the single-observation estimating score is
$(y - \exp(\eta)) \exp(\eta) (1, a^T, z^T)^T$ where
$\eta = \langle (1, a^T, z^T)^T, \beta \rangle$. -/
theorem glmObsScore_exp {p q : ℕ} (a : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) (y : ℝ) (β : EuclideanSpace ℝ (ParamIdx p q)) :
    glmObsScore Real.exp a z y β =
      ((y - Real.exp ⟪designVec a z, β⟫_ℝ) * Real.exp ⟪designVec a z, β⟫_ℝ) •
        designVec a z := by
  rw [glmObsScore_def, glmMean_def, glmScoreFactor_exp, smul_smul]

/-- Standard logistic inverse link $h(\eta) = (1 + e^{-\eta})^{-1}$ corresponding to the logit
link $g(\mu) = \log(\mu / (1 - \mu))$ for bounded fractional outcomes in $(0, 1)$. -/
noncomputable def logisticInvLink (η : ℝ) : ℝ :=
  (1 + Real.exp (-η))⁻¹

/-- Unfolding lemma for `logisticInvLink`. -/
theorem logisticInvLink_def (η : ℝ) :
    logisticInvLink η = (1 + Real.exp (-η))⁻¹ := rfl

/-- `logisticInvLink η` is strictly positive for every $\eta \in \mathbb{R}$. -/
theorem logisticInvLink_pos (η : ℝ) : 0 < logisticInvLink η :=
  inv_pos.mpr (by linarith [Real.exp_pos (-η)])

/-- `logisticInvLink η` is strictly less than $1$ for every $\eta \in \mathbb{R}$. -/
theorem logisticInvLink_lt_one (η : ℝ) : logisticInvLink η < 1 := by
  rw [logisticInvLink_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-η)]

/-- Logit inversion identity $\log(\mathrm{logisticInvLink}(\eta) /
(1 - \mathrm{logisticInvLink}(\eta))) = \eta$. -/
theorem logit_logisticInvLink (η : ℝ) :
    Real.log (logisticInvLink η / (1 - logisticInvLink η)) = η := by
  have hden : 1 + Real.exp (-η) ≠ 0 := (by linarith [Real.exp_pos (-η)] : 0 < 1 + Real.exp (-η)).ne'
  have hsub : 1 - logisticInvLink η = Real.exp (-η) * (1 + Real.exp (-η))⁻¹ := by
    rw [logisticInvLink_def]
    field_simp
    ring
  have hquot : logisticInvLink η / (1 - logisticInvLink η) = Real.exp η := by
    have hexp_ne : Real.exp (-η) ≠ 0 := (Real.exp_pos (-η)).ne'
    rw [hsub, logisticInvLink_def, Real.exp_neg]
    field_simp
  rw [hquot, Real.log_exp]

/-- The logistic inverse link `logisticInvLink` is $C^2$ (and smooth) on $\mathbb{R}$. -/
theorem contDiff_logisticInvLink : ContDiff ℝ 2 logisticInvLink := by
  refine ContDiff.inv ?_ fun η ↦ (by linarith [Real.exp_pos (-η)] : 0 < 1 + Real.exp (-η)).ne'
  exact contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)

/-- Exact derivative of `logisticInvLink`: $h'(\eta) = h(\eta)(1 - h(\eta))$. -/
theorem hasDerivAt_logisticInvLink (η : ℝ) :
    HasDerivAt logisticInvLink (logisticInvLink η * (1 - logisticInvLink η)) η := by
  have hden_pos : 0 < 1 + Real.exp (-η) := by linarith [Real.exp_pos (-η)]
  have hinner : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-η)) η := by
    simpa using ((hasDerivAt_neg η).exp).const_add (1 : ℝ)
  have hinv : HasDerivAt logisticInvLink (- -Real.exp (-η) / (1 + Real.exp (-η)) ^ 2) η :=
    hinner.inv hden_pos.ne'
  convert hinv using 1
  rw [logisticInvLink_def]
  have hden_ne : 1 + Real.exp (-η) ≠ 0 := hden_pos.ne'
  field_simp
  ring

/-- The derivative of `logisticInvLink` is strictly positive everywhere on $\mathbb{R}$. -/
theorem deriv_logisticInvLink_pos (η : ℝ) : 0 < deriv logisticInvLink η := by
  rw [(hasDerivAt_logisticInvLink η).deriv]
  exact mul_pos (logisticInvLink_pos η) (sub_pos.mpr (logisticInvLink_lt_one η))

/-- The logistic inverse link `logisticInvLink` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_logisticInvLink : StrictMono logisticInvLink := by
  intro a b hab
  have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  exact inv_strictAnti₀ (by linarith [Real.exp_pos (-b)]) (by linarith)

end Papers.arxiv_2307_06552
