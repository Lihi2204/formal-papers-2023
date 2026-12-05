module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v1), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Set.Function
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Legendre

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Second Legendre Transform, Luttinger-Ward Functional, and Bethe-Salpeter Equation

Formalization of Section 4 (first part) and Appendix A of
`Paper.tex` (arXiv:2305.16050v1): the pairing diffeomorphism on
`ParamSpace p`, connected Green's functions on `(V₁, V₂)` with the second Schwinger identity, the
substitution `(G₁, G₂) ↔ (G₁, \widetilde{G}₂)`, the second Legendre transform `Λ₂`, its substituted
form `\hat{Λ}₂`, the Luttinger-Ward functional `Λ₂^{int}`, the repaired inverse second-derivative
identities, and the Bethe-Salpeter equation (`eq:BSEfinal` and `eq:BSEfinalfinal`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_16050.paramInnerCLM`, `Papers.arxiv_2305_16050.invParamGrad`,
  `Papers.arxiv_2305_16050.paramGrad_diffeo`: parameter-space inner pairing and diffeomorphism.
* `Papers.arxiv_2305_16050.paramG1` .. `Papers.arxiv_2305_16050.paramG4`,
  `Papers.arxiv_2305_16050.paramG2Matrix`, `Papers.arxiv_2305_16050.paramG2Sym`,
  `Papers.arxiv_2305_16050.paramTildeG2`, `Papers.arxiv_2305_16050.HasSchwinger2Rel`,
  `Papers.arxiv_2305_16050.partial2_paramG2_eq_of_v1_zero`: Green's functions and Schwinger PDE.
* `Papers.arxiv_2305_16050.outerSym`, `Papers.arxiv_2305_16050.alphaOfBeta`,
  `Papers.arxiv_2305_16050.betaOfAlpha`, `Papers.arxiv_2305_16050.paramHatGrad`,
  `Papers.arxiv_2305_16050.invHatGrad`, `Papers.arxiv_2305_16050.paramHatGrad_diffeo`.
* `Papers.arxiv_2305_16050.Lambda2`, `Papers.arxiv_2305_16050.hatLambda2`,
  `Papers.arxiv_2305_16050.Lambda2Int`: second Legendre transform and Luttinger-Ward functional.
* `Papers.arxiv_2305_16050.effMass2`, `Papers.arxiv_2305_16050.effMass2Matrix`,
  `Papers.arxiv_2305_16050.second_inverse_derivative_11_repaired`,
  `Papers.arxiv_2305_16050.paramG2_eq_neg_inv_effMass2Matrix_sub_repaired`,
  `Papers.arxiv_2305_16050.effMass2Matrix_eq_neg_inv_paramG2Matrix`.
* `Papers.arxiv_2305_16050.bse_expanded`, `Papers.arxiv_2305_16050.betheSalpeter`:
  expanded and simplified Bethe-Salpeter equations.

## Source correspondence

Corresponds to Section 4 (`eq:secondLegendreTransform` through `eq:mybeta-2-at-mya-1-is-0`,
incorporating the Case-1 repairs for `alphaOfBeta` at L510 and for
`eq:second-inverse-derivative-11` and `eq:mybeta-2`) and Appendix A (`eq:inverseSecondDerivative4`
through `eq:BSEfinalfinal`) of `Paper.tex` (arXiv:2305.16050v1).

## Formalization Notes

See `README.md#formalization-notes` for the Case-1 repairs to `eq:alphaBetaSubstitution`
prose (L510), `eq:second-inverse-derivative-11`, and `eq:mybeta-2`.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Pairing and Diffeomorphism on `ParamSpace p` -/

section ParamDiffeo

variable {p : ℕ}

private def paramInnerLeft (p : ℕ) (z : ParamSpace p) : ParamSpace p →L[ℝ] ℝ :=
  (innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)) +
    (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))

private lemma paramInnerLeft_apply (p : ℕ) (z w : ParamSpace p) :
    paramInnerLeft p z w = ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ := rfl

private lemma paramInnerLeft_add (p : ℕ) (z₁ z₂ : ParamSpace p) :
    paramInnerLeft p (z₁ + z₂) = paramInnerLeft p z₁ + paramInnerLeft p z₂ :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [paramInnerLeft_apply, add_apply, Prod.fst_add, Prod.snd_add, inner_add_left]; ring

private lemma paramInnerLeft_smul (p : ℕ) (c : ℝ) (z : ParamSpace p) :
    paramInnerLeft p (c • z) = c • paramInnerLeft p z :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [paramInnerLeft_apply, smul_apply, Prod.smul_fst, Prod.smul_snd, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]; ring

private def paramInnerLM (p : ℕ) : ParamSpace p →ₗ[ℝ] (ParamSpace p →L[ℝ] ℝ) where
  toFun := paramInnerLeft p
  map_add' := paramInnerLeft_add p
  map_smul' := paramInnerLeft_smul p

/-- Canonical continuous bilinear inner pairing `⟪z.1, w.1⟫ + ⟪z.2, w.2⟫` on `ParamSpace p`. -/
def paramInnerCLM (p : ℕ) : ParamSpace p →L[ℝ] ParamSpace p →L[ℝ] ℝ :=
  { toLinearMap := paramInnerLM p
    cont := (paramInnerLM p).continuous_of_finiteDimensional }

theorem paramInnerCLM_def (p : ℕ) (z w : ParamSpace p) :
    paramInnerCLM p z w = ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ := by rfl

@[simp]
theorem paramInnerCLM_apply (p : ℕ) (z w : ParamSpace p) :
    paramInnerCLM p z w = ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫ := by rfl

theorem paramInnerCLM_symm (p : ℕ) (z w : ParamSpace p) :
    paramInnerCLM p z w = paramInnerCLM p w z := by
  simp only [paramInnerCLM_apply, real_inner_comm]

theorem paramInnerCLM_paramGrad_eq_fderiv (F : ParamSpace p → ℝ) (z h : ParamSpace p) :
    paramInnerCLM p (paramGrad F z) h = fderiv ℝ F z h := by
  rw [paramInnerCLM_apply, fderiv_eq_inner_paramGrad]

/-- Smoothness of `paramGrad W` on an open set `U` when `W` is `C^(n+1)`. -/
theorem contDiffOn_paramGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {n : ℕ} (hW : ContDiffOn ℝ (n + 1 : ℕ) W U) :
    ContDiffOn ℝ (n : ℕ) (paramGrad W) U := by
  have heq : paramGrad W = fun w ↦ (∑ a : Fin p, partial1 W a w • eVec a,
      ∑ a : Fin p, ∑ b : Fin p, partial2 W a b w • symBasisMat a b) := funext (paramGrad_def W)
  rw [heq]
  exact (ContDiffOn.sum fun a _ ↦ (contDiffOn_partial1 hU_open hW a).smul contDiffOn_const).prodMk
    (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
      (contDiffOn_partial2 hU_open hW a b).smul contDiffOn_const)

/-- Canonical global inverse of `paramGrad W` on `U`. -/
def invParamGrad (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    ParamSpace p → ParamSpace p :=
  Function.invFunOn (paramGrad W) U

theorem invParamGrad_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    invParamGrad W U = Function.invFunOn (paramGrad W) U := by rfl

/-- Diffeomorphism package for `paramGrad W : U → paramGrad W '' U` when `W` is `C^(n+1)`
(`n ≥ 1`) on an open convex set `U` with positive-definite directional Hessian. -/
theorem paramGrad_diffeo {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    Set.InjOn (paramGrad W) U ∧
    IsOpen (paramGrad W '' U) ∧
    ContDiffOn ℝ (n : ℕ) (invParamGrad W U) (paramGrad W '' U) ∧
    (∀ x ∈ paramGrad W '' U,
      invParamGrad W U x ∈ U ∧ paramGrad W (invParamGrad W U x) = x) ∧
    (∀ z ∈ U, invParamGrad W U (paramGrad W z) = z) ∧
    (∀ z ∈ U, DifferentiableAt ℝ (invParamGrad W U) (paramGrad W z) ∧
      (fderiv ℝ (paramGrad W) z).comp (fderiv ℝ (invParamGrad W U) (paramGrad W z)) =
        ContinuousLinearMap.id ℝ (ParamSpace p) ∧
      (fderiv ℝ (invParamGrad W U) (paramGrad W z)).comp (fderiv ℝ (paramGrad W) z) =
        ContinuousLinearMap.id ℝ (ParamSpace p)) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  have hg_sm : ContDiffOn ℝ (n : ℕ) (paramGrad W) U := contDiffOn_paramGrad hU_open hW
  have hm : (1 : ℕ∞ω) ≤ (n : ℕ) := by exact_mod_cast hn
  simpa only [invParamGrad_def] using
    openConvex_pairing_diffeo (paramInnerCLM p) hU_open hU_conv hm hW2 hg_sm
      (fun x _ v ↦ paramInnerCLM_paramGrad_eq_fderiv W x v) hhess

end ParamDiffeo

/-! ### 2. Connected Green's Functions on `ParamSpace p` and Second Schwinger Relation -/

section ParamGreenAndSchwinger

variable {p : ℕ}

private lemma sum_smul_symBasisMat_apply (M : Fin p → Fin p → ℝ) (a b : Fin p) :
    ((∑ c : Fin p, ∑ d : Fin p, M c d • symBasisMat c d : SymMat p) :
        Matrix (Fin p) (Fin p) ℝ) a b =
      (1 / 2 : ℝ) * (M a b + M b a) := by
  simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, coe_symBasisMat_apply, mul_add, Finset.sum_add_distrib]
  have ht (N : Fin p → Fin p → ℝ) (r s : Fin p) : (∑ c : Fin p, ∑ d : Fin p,
      N c d * ((1 / 2 : ℝ) * (if r = c ∧ s = d then 1 else 0))) = (1 / 2 : ℝ) * N r s := by
    rw [Finset.sum_eq_single r (fun c _ hc ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hc.symm])
      (fun hr ↦ absurd (Finset.mem_univ r) hr),
      Finset.sum_eq_single s (fun d _ hd ↦ by simp [hd.symm])
      (fun hs ↦ absurd (Finset.mem_univ s) hs)]
    simp [mul_comm]
  have ht2 : (∑ c : Fin p, ∑ d : Fin p,
      M c d * ((1 / 2 : ℝ) * (if a = d ∧ b = c then 1 else 0))) = (1 / 2 : ℝ) * M b a := by
    rw [Finset.sum_comm]; exact ht (fun d c ↦ M c d) a b
  rw [ht M a b, ht2]

/-- Connected `1`-point Green's function `G₁ᵃ = ∂W/∂V₁ᵃ` on `ParamSpace p`. -/
def paramG1 (W : ParamSpace p → ℝ) (z : ParamSpace p) (a : Fin p) : ℝ := partial1 W a z
theorem paramG1_def (W : ParamSpace p → ℝ) (z : ParamSpace p) (a : Fin p) :
    paramG1 W z a = partial1 W a z := by rfl

/-- Connected `2`-point Green's function `G₂^{ab} = ∂²W/(∂V₁ᵃ ∂V₁ᵇ)` on `ParamSpace p`. -/
def paramG2 (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) : ℝ :=
  partial1 (partial1 W a) b z
theorem paramG2_def (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    paramG2 W z a b = partial1 (partial1 W a) b z := by rfl

/-- Matrix representation of `paramG2 W z`. -/
def paramG2Matrix (W : ParamSpace p → ℝ) (z : ParamSpace p) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ paramG2 W z a b
theorem paramG2Matrix_def (W : ParamSpace p → ℝ) (z : ParamSpace p) :
    paramG2Matrix W z = Matrix.of fun a b ↦ paramG2 W z a b := by rfl
@[simp]
theorem paramG2Matrix_apply (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    paramG2Matrix W z a b = paramG2 W z a b := by rfl

/-- Symmetric-matrix projection of `paramG2 W z` in `SymMat p`. -/
def paramG2Sym (W : ParamSpace p → ℝ) (z : ParamSpace p) : SymMat p :=
  ∑ a : Fin p, ∑ b : Fin p, paramG2 W z a b • symBasisMat a b
theorem paramG2Sym_def (W : ParamSpace p → ℝ) (z : ParamSpace p) :
    paramG2Sym W z = ∑ a : Fin p, ∑ b : Fin p, paramG2 W z a b • symBasisMat a b := by rfl
theorem paramG2Sym_apply (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    ((paramG2Sym W z : SymMat p) : Matrix (Fin p) (Fin p) ℝ) a b =
      (1 / 2 : ℝ) * (paramG2 W z a b + paramG2 W z b a) := by
  rw [paramG2Sym_def]; exact sum_smul_symBasisMat_apply (paramG2 W z) a b

/-- Connected `3`-point Green's function `G₃^{abc} = ∂³W/(∂V₁ᵃ ∂V₁ᵇ ∂V₁ᶜ)` on `ParamSpace p`. -/
def paramG3 (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b c : Fin p) : ℝ :=
  partial1 (fun w ↦ paramG2 W w a b) c z
theorem paramG3_def (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b c : Fin p) :
    paramG3 W z a b c = partial1 (fun w ↦ paramG2 W w a b) c z := by rfl

/-- Connected `4`-point Green's function `G₄^{abcd}` on `ParamSpace p`. -/
def paramG4 (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b c d : Fin p) : ℝ :=
  partial1 (fun w ↦ paramG3 W w a b c) d z
theorem paramG4_def (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b c d : Fin p) :
    paramG4 W z a b c d = partial1 (fun w ↦ paramG3 W w a b c) d z := by rfl

/-- Disconnected `2`-point expectation value `\widetilde{G}₂^{ab} = ∂W/∂V₂^{ab}`. -/
def paramTildeG2 (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) : ℝ := partial2 W a b z
theorem paramTildeG2_def (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    paramTildeG2 W z a b = partial2 W a b z := by rfl
theorem paramTildeG2_symm (W : ParamSpace p → ℝ) (z : ParamSpace p) (a b : Fin p) :
    paramTildeG2 W z a b = paramTildeG2 W z b a := by
  simp only [paramTildeG2_def, partial2_symm]

private lemma paramG1_fun_eq (W : ParamSpace p → ℝ) (a : Fin p) :
    (fun w ↦ paramG1 W w a) = partial1 W a := funext fun w ↦ paramG1_def W w a
private lemma paramG2_fun_eq (W : ParamSpace p → ℝ) (a b : Fin p) :
    (fun w ↦ paramG2 W w a b) = partial1 (partial1 W a) b :=
  funext fun w ↦ paramG2_def W w a b

theorem paramG2_symm {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 2 W z)
    (a b : Fin p) : paramG2 W z a b = paramG2 W z b a := by
  simp only [paramG2_def]; exact partial1_partial1_comm hW a b

theorem paramG2Sym_apply_of_contDiffAt {W : ParamSpace p → ℝ} {z : ParamSpace p}
    (hW : ContDiffAt ℝ 2 W z) (a b : Fin p) :
    ((paramG2Sym W z : SymMat p) : Matrix (Fin p) (Fin p) ℝ) a b = paramG2 W z a b := by
  rw [paramG2Sym_apply, paramG2_symm hW b a]; ring

theorem coe_paramG2Sym_eq {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 2 W z) :
    (paramG2Sym W z : Matrix (Fin p) (Fin p) ℝ) = paramG2Matrix W z := by
  ext a b; exact paramG2Sym_apply_of_contDiffAt hW a b

theorem paramG2Matrix_isSymm {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 2 W z) :
    (paramG2Matrix W z).IsSymm := by ext a b; exact paramG2_symm hW b a

/-- Positive-definiteness of `paramG2Matrix W z` from positive-definite Hessian of `W`. -/
theorem paramG2Matrix_posDef {W : ParamSpace p → ℝ} {z : ParamSpace p}
    (hW : ContDiffAt ℝ 2 W z) (hhess : ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    (paramG2Matrix W z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (paramG2Matrix_isSymm hW) fun x hx ↦ ?_
  let v : FieldSpace p := ∑ a : Fin p, x a • eVec a
  have hv_apply (a : Fin p) : v a = x a := by
    rw [← inner_eVec_left a v]
    simp only [v, inner_sum, inner_smul_right, inner_eVec_left, eVec_apply]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp
  have hv_ne : (v, (0 : SymMat p)) ≠ 0 := fun h0 ↦ hx <| by
    ext a; simpa [hv_apply a] using congrArg (fun u : FieldSpace p ↦ u a) (congrArg Prod.fst h0)
  have hderiv_v (a : Fin p) :
      partial1 (fun y ↦ fderiv ℝ W y (v, 0)) a z = ∑ b : Fin p, x b * paramG2 W z a b := by
    have heq : (fun y ↦ fderiv ℝ W y (v, (0 : SymMat p))) =
        fun y ↦ ∑ b : Fin p, x b * partial1 W b y := by
      ext y; rw [fderiv_paramSpace_apply]; simp [hv_apply]
    have hdiff (b : Fin p) : DifferentiableAt ℝ (fun y ↦ x b * partial1 W b y) z :=
      ((contDiffAt_partial1 (m := 1) hW b).differentiableAt one_ne_zero).const_mul (x b)
    have h1 := partial1_sum Finset.univ (fun b y ↦ x b * partial1 W b y) (fun b _ ↦ hdiff b) a
    simp only [partial1_const_mul] at h1
    rw [heq, h1]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← paramG2_def, paramG2_symm hW b a]
  have hhess_v : fderiv ℝ (fun y ↦ fderiv ℝ W y (v, (0 : SymMat p))) z (v, (0 : SymMat p)) =
      star x ⬝ᵥ (paramG2Matrix W z *ᵥ x) := by
    rw [fderiv_paramSpace_apply]
    simp only [star_trivial, dotProduct, mulVec, hv_apply, ZeroMemClass.coe_zero,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hderiv_v a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp only [paramG2Matrix_apply, paramG2_symm hW a b]; ring
  rw [← hhess_v]; exact hhess (v, 0) hv_ne

theorem contDiffOn_paramG1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 1 : ℕ) W U) (a : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun z ↦ paramG1 W z a) U := by
  rw [paramG1_fun_eq]; exact contDiffOn_partial1 hU_open hW a

theorem contDiffOn_paramG2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 2 : ℕ) W U) (a b : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun z ↦ paramG2 W z a b) U := by
  rw [paramG2_fun_eq]
  have h1 : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (partial1 W a) U :=
    contDiffOn_partial1 hU_open (by simpa [add_assoc] using hW) a
  exact contDiffOn_partial1 hU_open h1 b

theorem contDiffOn_paramG3 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 3 : ℕ) W U) (a b c : Fin p) :
    ContDiffOn ℝ (m : ℕ) (fun z ↦ paramG3 W z a b c) U := by
  have heq : (fun z ↦ paramG3 W z a b c) = partial1 (fun w ↦ paramG2 W w a b) c :=
    funext fun z ↦ paramG3_def W z a b c
  have h2 : ContDiffOn ℝ (m + 1 : ℕ) (fun w ↦ paramG2 W w a b) U :=
    contDiffOn_paramG2 hU_open (by simpa [add_assoc] using hW) a b
  rw [heq]; exact contDiffOn_partial1 hU_open h2 c

theorem contDiffOn_paramG2Sym {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {m : ℕ} (hW : ContDiffOn ℝ (m + 2 : ℕ) W U) :
    ContDiffOn ℝ (m : ℕ) (paramG2Sym W) U := by
  have heq : paramG2Sym W = fun z ↦
      ∑ a : Fin p, ∑ b : Fin p, paramG2 W z a b • symBasisMat a b :=
    funext (paramG2Sym_def W)
  rw [heq]
  exact ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦
    (contDiffOn_paramG2 hU_open hW a b).smul contDiffOn_const

theorem paramG3_swap₁₂ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 3 W z)
    (a b c : Fin p) : paramG3 W z a b c = paramG3 W z b a c :=
  partial1_congr_of_eventuallyEq
    (by filter_upwards [hW.eventually (by simp)] with w hw
        exact paramG2_symm (hw.of_le (by norm_num)) a b) c

theorem paramG3_swap₂₃ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 3 W z)
    (a b c : Fin p) : paramG3 W z a b c = paramG3 W z a c b := by
  simp only [paramG3_def, paramG2_fun_eq]
  exact partial1_partial1_comm (contDiffAt_partial1 (m := 2) hW a) b c

theorem paramG3_swap₁₃ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 3 W z)
    (a b c : Fin p) : paramG3 W z a b c = paramG3 W z c b a := by
  rw [paramG3_swap₁₂ hW, paramG3_swap₂₃ hW, paramG3_swap₁₂ hW]

theorem paramG4_swap₁₂ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 4 W z)
    (a b c d : Fin p) : paramG4 W z a b c d = paramG4 W z b a c d :=
  partial1_congr_of_eventuallyEq
    (by filter_upwards [hW.eventually (by simp)] with w hw
        exact paramG3_swap₁₂ (hw.of_le (by norm_num)) a b c) d

theorem paramG4_swap₂₃ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 4 W z)
    (a b c d : Fin p) : paramG4 W z a b c d = paramG4 W z a c b d :=
  partial1_congr_of_eventuallyEq
    (by filter_upwards [hW.eventually (by simp)] with w hw
        exact paramG3_swap₂₃ (hw.of_le (by norm_num)) a b c) d

theorem paramG4_swap₃₄ {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 4 W z)
    (a b c d : Fin p) : paramG4 W z a b c d = paramG4 W z a b d c := by
  have h2 : ContDiffAt ℝ 2 (fun w ↦ paramG2 W w a b) z := by
    rw [paramG2_fun_eq]; exact contDiffAt_partial1 (m := 2) (contDiffAt_partial1 (m := 3) hW a) b
  simp only [paramG4_def, paramG3_def]; exact partial1_partial1_comm h2 c d

theorem paramG4_symm_pair {W : ParamSpace p → ℝ} {z : ParamSpace p} (hW : ContDiffAt ℝ 4 W z)
    (a b c d : Fin p) : paramG4 W z c d a b = paramG4 W z a b c d := by
  rw [paramG4_swap₂₃ hW c d a b, paramG4_swap₁₂ hW c a d b, paramG4_swap₃₄ hW a c d b,
    paramG4_swap₂₃ hW a c b d, paramG4_swap₃₄ hW a b c d]

/-- The second Schwinger relation linking `∂W/∂V₂^{ab}` to `G₂^{ab} + G₁ᵃ G₁ᵇ` on `U`. -/
def HasSchwinger2Rel (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) : Prop :=
  ∀ z ∈ U, ∀ a b : Fin p,
    partial2 W a b z = (1 / 2 : ℝ) * (paramG2 W z a b + paramG1 W z a * paramG1 W z b)

theorem HasSchwinger2Rel_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    HasSchwinger2Rel W U = (∀ z ∈ U, ∀ a b : Fin p,
      partial2 W a b z = (1 / 2 : ℝ) * (paramG2 W z a b + paramG1 W z a * paramG1 W z b)) := by rfl

theorem HasSchwinger2Rel_iff (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    HasSchwinger2Rel W U ↔ ∀ z ∈ U, ∀ a b : Fin p,
      partial2 W a b z = (1 / 2 : ℝ) * (paramG2 W z a b + paramG1 W z a * paramG1 W z b) := Iff.rfl

/-- Differentiating `HasSchwinger2Rel` once wrt `V₁`: `∂₂^{cd} G₁ᵃ` in terms of `G₁, G₂, G₃`. -/
theorem partial2_paramG1_eq_of_schwinger {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 3 W U) (hSch : HasSchwinger2Rel W U)
    {z : ParamSpace p} (hz : z ∈ U) (a c d : Fin p) :
    partial2 (fun w ↦ paramG1 W w a) c d z =
      (1 / 2 : ℝ) * (paramG3 W z a c d + paramG2 W z c a * paramG1 W z d +
        paramG1 W z c * paramG2 W z d a) := by
  have hW_at3 : ContDiffAt ℝ 3 W z := hW.contDiffAt (hU_open.mem_nhds hz)
  rw [paramG1_fun_eq, ← partial1_partial2_comm (hW_at3.of_le (by norm_num)) a c d]
  have hev : partial2 W c d =ᶠ[𝓝 z]
      fun w ↦ (1 / 2 : ℝ) * (paramG2 W w c d + paramG1 W w c * paramG1 W w d) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    exact (HasSchwinger2Rel_iff W U).mp hSch w hw c d
  rw [partial1_congr_of_eventuallyEq hev, partial1_const_mul]
  have hG2_diff : DifferentiableAt ℝ (fun w ↦ paramG2 W w c d) z :=
    ((contDiffOn_paramG2 hU_open (m := 1) hW c d).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hG1_diff (i : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG1 W w i) z :=
    ((contDiffOn_paramG1 hU_open (m := 2) hW i).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  rw [partial1_add (F := fun w ↦ paramG2 W w c d)
      (G := fun w ↦ paramG1 W w c * paramG1 W w d) hG2_diff ((hG1_diff c).mul (hG1_diff d)),
    partial1_mul (hG1_diff c) (hG1_diff d)]
  have hpG1 (i : Fin p) : partial1 (fun w ↦ paramG1 W w i) a z = paramG2 W z i a := by
    rw [paramG1_fun_eq, ← paramG2_def]
  have hpG2 : partial1 (fun w ↦ paramG2 W w c d) a z = paramG3 W z a c d := by
    rw [← paramG3_def, paramG3_swap₁₃ hW_at3 c d a, paramG3_swap₂₃ hW_at3 a d c]
  rw [hpG1 c, hpG1 d, hpG2]; ring

/-- Differentiating `HasSchwinger2Rel` twice wrt `V₁` at `G₁ = 0`:
`∂₂^{cd} G₂^{ab} = (1 / 2) * (G₄^{abcd} + G₂^{ac} G₂^{bd} + G₂^{ad} G₂^{bc})`. -/
theorem partial2_paramG2_eq_of_v1_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 4 W U) (hSch : HasSchwinger2Rel W U)
    {z : ParamSpace p} (hz : z ∈ U) (hg1 : ∀ i : Fin p, paramG1 W z i = 0) (a b c d : Fin p) :
    partial2 (fun w ↦ paramG2 W w a b) c d z =
      (1 / 2 : ℝ) * (paramG4 W z a b c d + paramG2 W z a c * paramG2 W z b d +
        paramG2 W z a d * paramG2 W z b c) := by
  have hW_at4 : ContDiffAt ℝ 4 W z := hW.contDiffAt (hU_open.mem_nhds hz)
  have hW_at2 : ContDiffAt ℝ 2 W z := hW_at4.of_le (by norm_num)
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  rw [paramG2_fun_eq, ← partial1_partial2_comm
    ((contDiffAt_partial1 (m := 3) hW_at4 a).of_le (by norm_num)) b c d]
  have hev : (fun w ↦ partial2 (partial1 W a) c d w) =ᶠ[𝓝 z] fun w ↦ (1 / 2 : ℝ) *
      (paramG3 W w a c d + paramG2 W w c a * paramG1 W w d + paramG1 W w c * paramG2 W w d a) := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    have h1 := partial2_paramG1_eq_of_schwinger hU_open hW3 hSch hw a c d
    rwa [paramG1_fun_eq] at h1
  rw [partial1_congr_of_eventuallyEq hev, partial1_const_mul]
  have hG3_diff : DifferentiableAt ℝ (fun w ↦ paramG3 W w a c d) z :=
    ((contDiffOn_paramG3 hU_open (m := 1) hW a c d).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
  have hG2_diff (i j : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG2 W w i j) z :=
    ((contDiffOn_paramG2 hU_open (m := 2) hW i j).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hG1_diff (i : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG1 W w i) z :=
    ((contDiffOn_paramG1 hU_open (m := 3) hW i).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  rw [partial1_add (F := fun w ↦ paramG3 W w a c d + paramG2 W w c a * paramG1 W w d)
      (G := fun w ↦ paramG1 W w c * paramG2 W w d a)
      (hG3_diff.add ((hG2_diff c a).mul (hG1_diff d))) ((hG1_diff c).mul (hG2_diff d a)),
    partial1_add (F := fun w ↦ paramG3 W w a c d)
      (G := fun w ↦ paramG2 W w c a * paramG1 W w d) hG3_diff ((hG2_diff c a).mul (hG1_diff d)),
    partial1_mul (hG2_diff c a) (hG1_diff d), partial1_mul (hG1_diff c) (hG2_diff d a)]
  have hpG3 : partial1 (fun w ↦ paramG3 W w a c d) b z = paramG4 W z a b c d := by
    rw [← paramG4_def, paramG4_swap₃₄ hW_at4 a c d b, paramG4_swap₂₃ hW_at4 a c b d]
  have hpG1 (i : Fin p) : partial1 (fun w ↦ paramG1 W w i) b z = paramG2 W z i b := by
    rw [paramG1_fun_eq, ← paramG2_def]
  rw [hpG3, hpG1 d, hpG1 c, hg1 c, hg1 d, paramG2_symm hW_at2 c a, paramG2_symm hW_at2 d b,
    paramG2_symm hW_at2 c b, paramG2_symm hW_at2 d a]; ring

end ParamGreenAndSchwinger

/-! ### 3. Change of Variables `(G₁, G₂) ↔ (G₁, \widetilde{G}₂)` -/

section AlphaBetaSubst

variable {p : ℕ}

/-- Symmetric rank-one outer product `v v^T` in `SymMat p`. -/
def outerSym (v : FieldSpace p) : SymMat p :=
  ∑ a : Fin p, ∑ b : Fin p, (v a * v b) • symBasisMat a b
theorem outerSym_def (v : FieldSpace p) :
    outerSym v = ∑ a : Fin p, ∑ b : Fin p, (v a * v b) • symBasisMat a b := by rfl
@[simp]
theorem outerSym_apply (v : FieldSpace p) (a b : Fin p) :
    ((outerSym v : SymMat p) : Matrix (Fin p) (Fin p) ℝ) a b = v a * v b := by
  rw [outerSym_def, sum_smul_symBasisMat_apply (fun c d ↦ v c * v d) a b]; ring
theorem contDiff_outerSym {r : ℕ∞ω} : ContDiff ℝ r (outerSym (p := p)) := by
  have heq : (outerSym (p := p)) =
      fun v ↦ ∑ a : Fin p, ∑ b : Fin p, (v a * v b) • symBasisMat a b := funext outerSym_def
  rw [heq]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ?_
  have hproj (i : Fin p) : ContDiff ℝ r (fun v : FieldSpace p ↦ v i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin p) i : FieldSpace p →L[ℝ] ℝ).contDiff
  exact ((hproj a).mul (hproj b)).smul_const (symBasisMat a b)

/-- Coordinate map `(G₁, G₂) ↦ (G₁, (1/2) (G₂ + G₁ G₁^T))`. -/
def alphaOfBeta (y : ParamSpace p) : ParamSpace p :=
  (y.1, (1 / 2 : ℝ) • (y.2 + outerSym y.1))
theorem alphaOfBeta_def (y : ParamSpace p) :
    alphaOfBeta y = (y.1, (1 / 2 : ℝ) • (y.2 + outerSym y.1)) := by rfl
@[simp]
theorem alphaOfBeta_fst (y : ParamSpace p) : (alphaOfBeta y).1 = y.1 := by rfl
@[simp]
theorem alphaOfBeta_snd_apply (y : ParamSpace p) (a b : Fin p) :
    ((alphaOfBeta y).2 : Matrix (Fin p) (Fin p) ℝ) a b =
      (1 / 2 : ℝ) * ((y.2 : Matrix (Fin p) (Fin p) ℝ) a b + y.1 a * y.1 b) := by
  rw [alphaOfBeta_def]
  simp only [SetLike.val_smul, Submodule.coe_add, Matrix.smul_apply, Matrix.add_apply,
    outerSym_apply, smul_eq_mul]

/-- Inverse coordinate map `(G₁, \widetilde{G}₂) ↦ (G₁, 2 \widetilde{G}₂ - G₁ G₁^T)`. -/
def betaOfAlpha (x : ParamSpace p) : ParamSpace p :=
  (x.1, (2 : ℝ) • x.2 - outerSym x.1)
theorem betaOfAlpha_def (x : ParamSpace p) :
    betaOfAlpha x = (x.1, (2 : ℝ) • x.2 - outerSym x.1) := by rfl
@[simp]
theorem betaOfAlpha_fst (x : ParamSpace p) : (betaOfAlpha x).1 = x.1 := by rfl
@[simp]
theorem betaOfAlpha_snd_apply (x : ParamSpace p) (a b : Fin p) :
    ((betaOfAlpha x).2 : Matrix (Fin p) (Fin p) ℝ) a b =
      2 * (x.2 : Matrix (Fin p) (Fin p) ℝ) a b - x.1 a * x.1 b := by
  rw [betaOfAlpha_def]
  simp only [Submodule.coe_sub, SetLike.val_smul, Matrix.sub_apply, Matrix.smul_apply,
    outerSym_apply, smul_eq_mul]

@[simp]
theorem betaOfAlpha_alphaOfBeta (y : ParamSpace p) : betaOfAlpha (alphaOfBeta y) = y := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  ext a b; simp only [betaOfAlpha_snd_apply, alphaOfBeta_fst, alphaOfBeta_snd_apply]; ring

@[simp]
theorem alphaOfBeta_betaOfAlpha (x : ParamSpace p) : alphaOfBeta (betaOfAlpha x) = x := by
  refine Prod.ext (by simp) (Subtype.ext ?_)
  ext a b; simp only [alphaOfBeta_snd_apply, betaOfAlpha_fst, betaOfAlpha_snd_apply]; ring

theorem contDiff_alphaOfBeta {r : ℕ∞ω} : ContDiff ℝ r (alphaOfBeta (p := p)) := by
  rw [show (alphaOfBeta (p := p)) = fun y ↦ (y.1, (1 / 2 : ℝ) • (y.2 + outerSym y.1)) from
    funext alphaOfBeta_def]
  exact contDiff_fst.prodMk
    ((contDiff_snd.add (contDiff_outerSym.comp contDiff_fst)).const_smul (1 / 2 : ℝ))

theorem contDiff_betaOfAlpha {r : ℕ∞ω} : ContDiff ℝ r (betaOfAlpha (p := p)) := by
  rw [show (betaOfAlpha (p := p)) = fun x ↦ (x.1, (2 : ℝ) • x.2 - outerSym x.1) from
    funext betaOfAlpha_def]
  exact contDiff_fst.prodMk
    ((contDiff_snd.const_smul (2 : ℝ)).sub (contDiff_outerSym.comp contDiff_fst))

/-- Connected gradient `(G₁, G₂)` in `ParamSpace p`. -/
def paramHatGrad (W : ParamSpace p → ℝ) (z : ParamSpace p) : ParamSpace p :=
  ((paramGrad W z).1, paramG2Sym W z)
theorem paramHatGrad_def (W : ParamSpace p → ℝ) (z : ParamSpace p) :
    paramHatGrad W z = ((paramGrad W z).1, paramG2Sym W z) := by rfl
@[simp]
theorem paramHatGrad_fst_apply (W : ParamSpace p → ℝ) (z : ParamSpace p) (a : Fin p) :
    (paramHatGrad W z).1 a = paramG1 W z a := by
  rw [paramHatGrad_def, paramGrad_fst_apply, paramG1_def]
theorem paramHatGrad_snd_apply {W : ParamSpace p → ℝ} {z : ParamSpace p}
    (hW : ContDiffAt ℝ 2 W z) (a b : Fin p) :
    ((paramHatGrad W z).2 : Matrix (Fin p) (Fin p) ℝ) a b = paramG2 W z a b := by
  rw [paramHatGrad_def]; exact paramG2Sym_apply_of_contDiffAt hW a b
theorem paramHatGrad_snd_coe {W : ParamSpace p → ℝ} {z : ParamSpace p}
    (hW : ContDiffAt ℝ 2 W z) :
    ((paramHatGrad W z).2 : Matrix (Fin p) (Fin p) ℝ) = paramG2Matrix W z := by
  ext a b; exact paramHatGrad_snd_apply hW a b

theorem alphaOfBeta_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (hW : ContDiffAt ℝ 2 W z) :
    alphaOfBeta (paramHatGrad W z) = paramGrad W z := by
  refine Prod.ext (by ext a; simp [paramHatGrad_fst_apply, paramG1_def, paramGrad_fst_apply])
    (Subtype.ext ?_)
  ext a b; rw [alphaOfBeta_snd_apply, paramHatGrad_snd_apply hW]
  simp_rw [paramHatGrad_fst_apply]; rw [paramGrad_snd_apply]
  exact ((HasSchwinger2Rel_iff W U).mp hSch z hz a b).symm

theorem betaOfAlpha_paramGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (hW : ContDiffAt ℝ 2 W z) :
    betaOfAlpha (paramGrad W z) = paramHatGrad W z := by
  rw [← alphaOfBeta_paramHatGrad hSch hz hW, betaOfAlpha_alphaOfBeta]

theorem paramHatGrad_image_eq_preimage {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 2 W U) (hSch : HasSchwinger2Rel W U) :
    paramHatGrad W '' U = alphaOfBeta ⁻¹' (paramGrad W '' U) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (alphaOfBeta_paramHatGrad hSch hz (hW.contDiffAt (hU_open.mem_nhds hz))).symm⟩
  · rintro ⟨z, hz, hxz⟩; refine ⟨z, hz, ?_⟩
    simpa only [betaOfAlpha_alphaOfBeta,
      betaOfAlpha_paramGrad hSch hz (hW.contDiffAt (hU_open.mem_nhds hz))] using
      congrArg betaOfAlpha hxz

theorem contDiffOn_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) {n : ℕ} (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hn : 1 ≤ n) (hSch : HasSchwinger2Rel W U) :
    ContDiffOn ℝ (n : ℕ) (paramHatGrad W) U := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  exact ((contDiff_betaOfAlpha (r := (n : ℕ))).comp_contDiffOn
    (contDiffOn_paramGrad hU_open hW)).congr fun z hz ↦
      (betaOfAlpha_paramGrad hSch hz (hW2.contDiffAt (hU_open.mem_nhds hz))).symm

/-- Inverse coordinate map `(G₁, G₂) ↦ (V₁, V₂)` defined as `invParamGrad W U ∘ alphaOfBeta`. -/
def invHatGrad (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    ParamSpace p → ParamSpace p :=
  invParamGrad W U ∘ alphaOfBeta
theorem invHatGrad_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    invHatGrad W U = invParamGrad W U ∘ alphaOfBeta := by rfl
theorem invHatGrad_apply (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    invHatGrad W U y = invParamGrad W U (alphaOfBeta y) := by rfl

/-- Diffeomorphism package for `paramHatGrad W : U ↔ paramHatGrad W '' U` under
`HasSchwinger2Rel`. -/
theorem paramHatGrad_diffeo {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) :
    Set.InjOn (paramHatGrad W) U ∧
    IsOpen (paramHatGrad W '' U) ∧
    ContDiffOn ℝ (n : ℕ) (invHatGrad W U) (paramHatGrad W '' U) ∧
    (∀ y ∈ paramHatGrad W '' U,
      invHatGrad W U y ∈ U ∧ paramHatGrad W (invHatGrad W U y) = y) ∧
    (∀ z ∈ U, invHatGrad W U (paramHatGrad W z) = z) ∧
    (∀ z ∈ U, DifferentiableAt ℝ (invHatGrad W U) (paramHatGrad W z) ∧
      (fderiv ℝ (paramHatGrad W) z).comp (fderiv ℝ (invHatGrad W U) (paramHatGrad W z)) =
        ContinuousLinearMap.id ℝ (ParamSpace p) ∧
      (fderiv ℝ (invHatGrad W U) (paramHatGrad W z)).comp (fderiv ℝ (paramHatGrad W) z) =
        ContinuousLinearMap.id ℝ (ParamSpace p)) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  obtain ⟨hinj, himg_open, hinv_sm, hinv_mem, hinv_grad, _⟩ :=
    paramGrad_diffeo hU_open hU_conv hn hW hhess
  have hpre : paramHatGrad W '' U = alphaOfBeta ⁻¹' (paramGrad W '' U) :=
    paramHatGrad_image_eq_preimage hU_open hW2 hSch
  have hinj_hat : Set.InjOn (paramHatGrad W) U := fun z₁ hz₁ z₂ hz₂ hEq ↦
    hinj hz₁ hz₂ ((alphaOfBeta_paramHatGrad hSch hz₁ (hW2.contDiffAt
      (hU_open.mem_nhds hz₁))).symm.trans ((congrArg alphaOfBeta hEq).trans
      (alphaOfBeta_paramHatGrad hSch hz₂ (hW2.contDiffAt (hU_open.mem_nhds hz₂)))))
  have himg_hat_open : IsOpen (paramHatGrad W '' U) := by
    rw [hpre]; exact himg_open.preimage (contDiff_alphaOfBeta (r := 0)).continuous
  have hinv_hat_sm : ContDiffOn ℝ (n : ℕ) (invHatGrad W U) (paramHatGrad W '' U) := by
    rw [hpre, invHatGrad_def]
    exact hinv_sm.comp (contDiff_alphaOfBeta (r := (n : ℕ))).contDiffOn (Set.mapsTo_preimage _ _)
  have hinv_hat_mem : ∀ y ∈ paramHatGrad W '' U,
      invHatGrad W U y ∈ U ∧ paramHatGrad W (invHatGrad W U y) = y := fun y hy ↦ by
    obtain ⟨hzU, hgrad⟩ := hinv_mem (alphaOfBeta y) (by rwa [hpre] at hy)
    have hat := betaOfAlpha_paramGrad hSch hzU (hW2.contDiffAt (hU_open.mem_nhds hzU))
    exact ⟨hzU, by rw [invHatGrad_apply, ← hat, hgrad, betaOfAlpha_alphaOfBeta]⟩
  have hinv_hat_grad : ∀ z ∈ U, invHatGrad W U (paramHatGrad W z) = z := fun z hz ↦ by
    rw [invHatGrad_apply, alphaOfBeta_paramHatGrad hSch hz (hW2.contDiffAt (hU_open.mem_nhds hz))]
    exact hinv_grad z hz
  have hhat_sm := contDiffOn_paramHatGrad hU_open hW hn hSch
  refine ⟨hinj_hat, himg_hat_open, hinv_hat_sm, hinv_hat_mem, hinv_hat_grad, fun z hz ↦ ?_⟩
  have hn0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn).ne'
  have hdiff_hat : DifferentiableAt ℝ (paramHatGrad W) z :=
    (hhat_sm.contDiffAt (hU_open.mem_nhds hz)).differentiableAt hn0
  have hdiff_inv : DifferentiableAt ℝ (invHatGrad W U) (paramHatGrad W z) :=
    (hinv_hat_sm.contDiffAt (himg_hat_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt hn0
  have hcomp1 : (paramHatGrad W) ∘ (invHatGrad W U) =ᶠ[𝓝 (paramHatGrad W z)] id := by
    filter_upwards [himg_hat_open.mem_nhds ⟨z, hz, rfl⟩] with y hy; exact (hinv_hat_mem y hy).2
  have hcomp2 : (invHatGrad W U) ∘ (paramHatGrad W) =ᶠ[𝓝 z] id := by
    filter_upwards [hU_open.mem_nhds hz] with w hw; exact hinv_hat_grad w hw
  have hfd1 : (fderiv ℝ (paramHatGrad W) z).comp (fderiv ℝ (invHatGrad W U) (paramHatGrad W z)) =
      ContinuousLinearMap.id ℝ (ParamSpace p) := by
    rw [← (hcomp1.hasFDerivAt_iff.mpr (hasFDerivAt_id (paramHatGrad W z))).fderiv]
    have hc := (by rwa [hinv_hat_grad z hz] : DifferentiableAt ℝ (paramHatGrad W)
      (invHatGrad W U (paramHatGrad W z))).hasFDerivAt.comp (paramHatGrad W z)
      hdiff_inv.hasFDerivAt
    rw [hinv_hat_grad z hz] at hc; exact hc.fderiv.symm
  have hfd2 : (fderiv ℝ (invHatGrad W U) (paramHatGrad W z)).comp (fderiv ℝ (paramHatGrad W) z) =
      ContinuousLinearMap.id ℝ (ParamSpace p) := by
    rw [← (hcomp2.hasFDerivAt_iff.mpr (hasFDerivAt_id z)).fderiv]
    exact (hdiff_inv.hasFDerivAt.comp z hdiff_hat.hasFDerivAt).fderiv.symm
  exact ⟨hdiff_inv, hfd1, hfd2⟩

end AlphaBetaSubst

/-! ### 4. Second Legendre Transform `Λ₂`, `hatLambda2`, and `Λ₂^{int}` -/

section SecondLegendreTransform

variable {p : ℕ}

/-- Second Legendre transform `Λ₂(x) = W(V(x)) - ⟨V(x), x⟩` on `ParamSpace p`. -/
def Lambda2 (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (x : ParamSpace p) : ℝ :=
  W (invParamGrad W U x) - paramInnerCLM p (invParamGrad W U x) x
theorem Lambda2_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (x : ParamSpace p) :
    Lambda2 W U x = W (invParamGrad W U x) - paramInnerCLM p (invParamGrad W U x) x := by rfl

/-- Substituted second Legendre transform `\hat{Λ}₂(G₁, G₂) = Λ₂(G₁, \widetilde{G}₂(G₁, G₂))`. -/
def hatLambda2 (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) : ℝ :=
  Lambda2 W U (alphaOfBeta y)
theorem hatLambda2_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    hatLambda2 W U y = Lambda2 W U (alphaOfBeta y) := by rfl

/-- Luttinger-Ward functional `Λ₂^{int}(G₁, G₂) = \hat{Λ}₂(G₁, G₂) - (1/2) ln det G₂`. -/
def Lambda2Int (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) : ℝ :=
  hatLambda2 W U y - halfLogDet y
theorem Lambda2Int_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    Lambda2Int W U y = hatLambda2 W U y - halfLogDet y := by rfl

/-- Exact Fréchet derivative of `Lambda2 W U` on `paramGrad W '' U`. -/
theorem hasFDerivAt_Lambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {x : ParamSpace p} (hx : x ∈ paramGrad W '' U) :
    HasFDerivAt (Lambda2 W U) (-(paramInnerCLM p (invParamGrad W U x))) x := by
  have hW' : ContDiffOn ℝ (1 + 1 : ℕ) W U := by simpa using hW
  obtain ⟨_, _, _, hinv_mem, _, hinv_deriv⟩ :=
    paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl hW' hhess
  obtain ⟨hz_mem, hgrad_eq⟩ := hinv_mem x hx
  have hdiff_inv : DifferentiableAt ℝ (invParamGrad W U) x := by
    have h := (hinv_deriv (invParamGrad W U x) hz_mem).1; rwa [hgrad_eq] at h
  have hdiff_W : DifferentiableAt ℝ W (invParamGrad W U x) :=
    (hW.contDiffAt (hU_open.mem_nhds hz_mem)).differentiableAt (by norm_num)
  have hcomp_W := hdiff_W.hasFDerivAt.comp x hdiff_inv.hasFDerivAt
  have hpair_left := (paramInnerCLM p).hasFDerivAt.comp x hdiff_inv.hasFDerivAt
  have hpair : HasFDerivAt (fun w ↦ paramInnerCLM p (invParamGrad W U w) w)
      ((paramInnerCLM p (invParamGrad W U x)).comp (ContinuousLinearMap.id ℝ (ParamSpace p)) +
        ((paramInnerCLM p).comp (fderiv ℝ (invParamGrad W U) x)).flip x) x :=
    hpair_left.clm_apply (hasFDerivAt_id x)
  have hsub := (hcomp_W.sub hpair).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ (Lambda2_def W U w).symm)
  refine hsub.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.flip_apply, neg_apply]
  have hW_grad : fderiv ℝ W (invParamGrad W U x) (fderiv ℝ (invParamGrad W U) x h) =
      paramInnerCLM p x (fderiv ℝ (invParamGrad W U) x h) := by
    rw [← paramInnerCLM_paramGrad_eq_fderiv, hgrad_eq]
  rw [hW_grad, paramInnerCLM_symm p x (fderiv ℝ (invParamGrad W U) x h)]; ring

theorem partial1_Lambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {x : ParamSpace p} (hx : x ∈ paramGrad W '' U) (a : Fin p) :
    partial1 (Lambda2 W U) a x = -((invParamGrad W U x).1 a) := by
  rw [partial1_def, (hasFDerivAt_Lambda2 hU_open hU_conv hW hhess hx).fderiv]
  simp only [neg_apply, paramInnerCLM_apply, inner_zero_right, add_zero, inner_eVec_right]

theorem partial2_Lambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {x : ParamSpace p} (hx : x ∈ paramGrad W '' U) (a b : Fin p) :
    partial2 (Lambda2 W U) a b x =
      -(((invParamGrad W U x).2 : Matrix (Fin p) (Fin p) ℝ) a b) := by
  rw [partial2_def, (hasFDerivAt_Lambda2 hU_open hU_conv hW hhess hx).fderiv]
  simp only [neg_apply, paramInnerCLM_apply, inner_zero_right, zero_add, inner_symBasisMat_right]

/-- `Lambda2 W U` retains full `C^(n+1)` regularity on `paramGrad W '' U` when `W` is
`C^(n+1)`. -/
theorem contDiffOn_Lambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    ContDiffOn ℝ (n + 1 : ℕ) (Lambda2 W U) (paramGrad W '' U) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by exact_mod_cast Nat.succ_le_succ hn)
  obtain ⟨_, himg_open, hinv_sm, _, _, _⟩ := paramGrad_diffeo hU_open hU_conv hn hW hhess
  have hdiff : DifferentiableOn ℝ (Lambda2 W U) (paramGrad W '' U) := fun x hx ↦
    (hasFDerivAt_Lambda2 hU_open hU_conv hW2 hhess hx).differentiableAt.differentiableWithinAt
  have hfd_sm : ContDiffOn ℝ (n : ℕ) (fderiv ℝ (Lambda2 W U)) (paramGrad W '' U) :=
    ((-(paramInnerCLM p)).contDiff.comp_contDiffOn hinv_sm).congr fun x hx ↦
      (hasFDerivAt_Lambda2 hU_open hU_conv hW2 hhess hx).fderiv
  have hcast : ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen himg_open]
  exact ⟨hdiff, fun h ↦ by simp at h, hfd_sm⟩

theorem contDiffOn_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    ContDiffOn ℝ (n + 1 : ℕ) (hatLambda2 W U) (alphaOfBeta ⁻¹' (paramGrad W '' U)) := by
  rw [show hatLambda2 W U = Lambda2 W U ∘ alphaOfBeta from funext (hatLambda2_def W U)]
  exact (contDiffOn_Lambda2 hU_open hU_conv hn hW hhess).comp
    (contDiff_alphaOfBeta (r := (n + 1 : ℕ))).contDiffOn (Set.mapsTo_preimage _ _)

theorem contDiffOn_hatLambda2_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) :
    ContDiffOn ℝ (n + 1 : ℕ) (hatLambda2 W U) (paramHatGrad W '' U) := by
  rw [paramHatGrad_image_eq_preimage hU_open (hW.of_le (by exact_mod_cast Nat.succ_le_succ hn))
    hSch]
  exact contDiffOn_hatLambda2 hU_open hU_conv hn hW hhess

private lemma hasFDerivAt_alphaOfBeta (y : ParamSpace p) :
    HasFDerivAt (alphaOfBeta (p := p)) (fderiv ℝ (alphaOfBeta (p := p)) y) y :=
  ((contDiff_alphaOfBeta (r := 1)).differentiable one_ne_zero y).hasFDerivAt

private lemma fderiv_alphaOfBeta_fst (y h : ParamSpace p) :
    (fderiv ℝ (alphaOfBeta (p := p)) y h).1 = h.1 := by
  have hp := (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).hasFDerivAt.comp y
    (hasFDerivAt_alphaOfBeta y)
  have hcomp : ((ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p) : ParamSpace p → _) ∘
      alphaOfBeta (p := p)) =
      (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p) : ParamSpace p → _) := rfl
  have hfd : fderiv ℝ (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p) ∘
      alphaOfBeta (p := p)) y = ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p) := by
    rw [hcomp]; exact ContinuousLinearMap.fderiv _
  simpa using DFunLike.congr_fun (hp.fderiv.symm.trans hfd) h

private lemma fderiv_alphaOfBeta_snd_apply (y h : ParamSpace p) (e f : Fin p) :
    ((fderiv ℝ (alphaOfBeta (p := p)) y h).2 : Matrix (Fin p) (Fin p) ℝ) e f =
      (1 / 2 : ℝ) * (((h.2 : Matrix (Fin p) (Fin p) ℝ) e f) +
        h.1 e * y.1 f + y.1 e * h.1 f) := by
  let L : ParamSpace p →L[ℝ] ℝ :=
    { toFun := fun w ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) e f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (selfAdjoint.continuous_coe_apply e f).comp continuous_snd }
  let Le : ParamSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj e).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p))
  let Lf : ParamSpace p →L[ℝ] ℝ :=
    (EuclideanSpace.proj f).comp (ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p))
  have hp := L.hasFDerivAt.comp y (hasFDerivAt_alphaOfBeta y)
  have heq : (fun w : ParamSpace p ↦ L (alphaOfBeta w)) =
      fun w ↦ (1 / 2 : ℝ) * ((w.2 : Matrix (Fin p) (Fin p) ℝ) e f + w.1 e * w.1 f) :=
    funext fun w ↦ alphaOfBeta_snd_apply w e f
  have hmul : HasFDerivAt (fun w ↦ Le w * Lf w) (Le y • Lf + Lf y • Le) y :=
    Le.hasFDerivAt.mul Lf.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (L w + Le w * Lf w))
      ((1 / 2 : ℝ) • (L + (Le y • Lf + Lf y • Le))) y :=
    (L.hasFDerivAt.add hmul).const_mul (1 / 2 : ℝ)
  have hfd_eq : fderiv ℝ (fun w ↦ L (alphaOfBeta w)) y =
      (1 / 2 : ℝ) • (L + (Le y • Lf + Lf y • Le)) := by rw [heq]; exact h2.fderiv
  have hL (w : ParamSpace p) : L w = (w.2 : Matrix (Fin p) (Fin p) ℝ) e f := rfl
  have hLe (w : ParamSpace p) : Le w = w.1 e := rfl
  have hLf (w : ParamSpace p) : Lf w = w.1 f := rfl
  have hval := DFunLike.congr_fun (hp.fderiv.symm.trans hfd_eq) h
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, smul_eq_mul] at hval
  rw [hL, hL, hLe, hLe, hLf, hLf] at hval; rw [hval]; ring

private lemma hasFDerivAt_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) :
    HasFDerivAt (hatLambda2 W U)
      ((-(paramInnerCLM p (invHatGrad W U y))).comp (fderiv ℝ (alphaOfBeta (p := p)) y)) y := by
  have heq_hat : hatLambda2 W U = Lambda2 W U ∘ alphaOfBeta := funext (hatLambda2_def W U)
  rw [heq_hat, invHatGrad_apply]
  exact (hasFDerivAt_Lambda2 hU_open hU_conv hW hhess hy).comp y (hasFDerivAt_alphaOfBeta y)

theorem partial1_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) (a : Fin p) :
    partial1 (hatLambda2 W U) a y =
      -((invHatGrad W U y).1 a) -
        ∑ f : Fin p, ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a f * y.1 f := by
  rw [partial1_def, (hasFDerivAt_hatLambda2 hU_open hU_conv hW hhess hy).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, paramInnerCLM_apply,
    fderiv_alphaOfBeta_fst, inner_eVec_right, selfAdjoint.inner_eq_trace_mul, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, fderiv_alphaOfBeta_snd_apply, eVec_apply,
    ZeroMemClass.coe_zero, Matrix.zero_apply, zero_add]
  have hs1 : (∑ i : Fin p, ∑ x : Fin p, ((1 / 2 : ℝ) * ((if i = a then 1 else 0) * y.1 x)) *
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) x i) =
      (1 / 2 : ℝ) * ∑ f : Fin p,
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a f * y.1 f := by
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun x _ ↦ by simp [hi])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simp only [↓reduceIte, one_mul]
    rw [selfAdjoint.coe_apply_comm (invHatGrad W U y).2 f a]; ring
  have hs2 : (∑ i : Fin p, ∑ x : Fin p, ((1 / 2 : ℝ) * (y.1 i * (if x = a then 1 else 0))) *
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) x i) =
      (1 / 2 : ℝ) * ∑ f : Fin p,
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a f * y.1 f := by
    rw [Finset.sum_comm, Finset.sum_eq_single a
      (fun x _ hx ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hx])
      (fun ha ↦ absurd (Finset.mem_univ a) ha), Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by simp only [↓reduceIte, mul_one]; ring
  have htr : (∑ i : Fin p, ∑ x : Fin p,
      ((1 / 2 : ℝ) * ((if i = a then 1 else 0) * y.1 x + y.1 i * (if x = a then 1 else 0))) *
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) x i) =
      ∑ f : Fin p, ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a f * y.1 f := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]; rw [hs1, hs2]; ring
  change -((invHatGrad W U y).1 a + _) = _
  rw [htr]; ring

theorem partial2_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) (a b : Fin p) :
    partial2 (hatLambda2 W U) a b y =
      -(1 / 2 : ℝ) * ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a b := by
  rw [partial2_def, (hasFDerivAt_hatLambda2 hU_open hU_conv hW hhess hy).fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, paramInnerCLM_apply,
    fderiv_alphaOfBeta_fst, inner_zero_right, zero_add]
  have hsnd : (fderiv ℝ (alphaOfBeta (p := p)) y (0, symBasisMat a b)).2 =
      (1 / 2 : ℝ) • symBasisMat a b := by
    apply Subtype.ext; ext e f; rw [fderiv_alphaOfBeta_snd_apply]
    simp only [PiLp.zero_apply, zero_mul, mul_zero, add_zero, SetLike.val_smul, Matrix.smul_apply,
      smul_eq_mul]
  rw [hsnd, inner_smul_right, inner_symBasisMat_right]; ring

private lemma isOpen_preimage_paramGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    IsOpen (alphaOfBeta ⁻¹' (paramGrad W '' U)) :=
  (paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess).2.1.preimage
    (contDiff_alphaOfBeta (r := 0)).continuous

private lemma differentiableAt_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) :
    DifferentiableAt ℝ (hatLambda2 W U) y :=
  ((contDiffOn_hatLambda2 hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess).contDiffAt
    ((isOpen_preimage_paramGrad hU_open hU_conv hW hhess).mem_nhds hy)).differentiableAt
    (by norm_num)

theorem contDiffOn_Lambda2Int {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {n : ℕ} (hn : 1 ≤ n)
    (hW : ContDiffOn ℝ (n + 1 : ℕ) W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    ContDiffOn ℝ (n + 1 : ℕ) (Lambda2Int W U)
      {y : ParamSpace p | alphaOfBeta y ∈ paramGrad W '' U ∧
        (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
  let S : Set (ParamSpace p) :=
    {y : ParamSpace p | alphaOfBeta y ∈ paramGrad W '' U ∧
      (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef}
  have hhat : ContDiffOn ℝ (n + 1 : ℕ) (hatLambda2 W U) S :=
    (contDiffOn_hatLambda2 hU_open hU_conv hn hW hhess).mono fun _ hy ↦ hy.1
  have hlog : ContDiffOn ℝ (n + 1 : ℕ) (halfLogDet (p := p)) S :=
    contDiffOn_halfLogDet.mono fun _ hy ↦ hy.2
  have heq : Lambda2Int W U = fun y ↦ hatLambda2 W U y - halfLogDet y :=
    funext (Lambda2Int_def W U)
  rw [heq]; exact hhat.sub hlog

theorem partial1_Lambda2Int {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U)
    (hy_pd : (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a : Fin p) :
    partial1 (Lambda2Int W U) a y = partial1 (hatLambda2 W U) a y := by
  rw [show Lambda2Int W U = fun w ↦ hatLambda2 W U w - halfLogDet w from
      funext (Lambda2Int_def W U),
    partial1_sub (differentiableAt_hatLambda2 hU_open hU_conv hW hhess hy)
      ((contDiffAt_halfLogDet (r := 1) hy_pd).differentiableAt one_ne_zero),
    partial1_halfLogDet hy_pd, sub_zero]

theorem partial2_Lambda2Int {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U)
    (hy_pd : (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b : Fin p) :
    partial2 (Lambda2Int W U) a b y =
      -(1 / 2 : ℝ) * ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) a b -
        (1 / 2 : ℝ) * (y.2 : Matrix (Fin p) (Fin p) ℝ)⁻¹ a b := by
  rw [show Lambda2Int W U = fun w ↦ hatLambda2 W U w - halfLogDet w from
      funext (Lambda2Int_def W U),
    partial2_sub (differentiableAt_hatLambda2 hU_open hU_conv hW hhess hy)
      ((contDiffAt_halfLogDet (r := 1) hy_pd).differentiableAt one_ne_zero),
    partial2_hatLambda2 hU_open hU_conv hW hhess hy a b, partial2_halfLogDet hy_pd a b]

theorem partial2_Lambda2Int_symm (W : ParamSpace p → ℝ) (U : Set (ParamSpace p))
    (y : ParamSpace p) (a b : Fin p) :
    partial2 (Lambda2Int W U) a b y = partial2 (Lambda2Int W U) b a y :=
  partial2_symm (Lambda2Int W U) a b y

end SecondLegendreTransform

/-! ### 5. Repaired Inverse Second-Derivative Identities -/

section RepairedInverseSecondDerivs

variable {p : ℕ}

/-- Repaired effective `(1, 1)`-block second derivative `∂₁ᵉ ∂₁ᶜ \hat{Λ}₂ + V₂^{ec}` of
`\hat{Λ}₂` in the `(G₁, G₂)` coordinates. -/
def effMass2 (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p)
    (e c : Fin p) : ℝ :=
  partial1 (partial1 (hatLambda2 W U) c) e y +
    ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) e c
theorem effMass2_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p)
    (e c : Fin p) : effMass2 W U y e c =
      partial1 (partial1 (hatLambda2 W U) c) e y +
        ((invHatGrad W U y).2 : Matrix (Fin p) (Fin p) ℝ) e c := by rfl

/-- Matrix representation of `effMass2 W U y`. -/
def effMass2Matrix (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun e c ↦ effMass2 W U y e c
theorem effMass2Matrix_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    effMass2Matrix W U y = Matrix.of fun e c ↦ effMass2 W U y e c := by rfl
@[simp]
theorem effMass2Matrix_apply (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p)
    (e c : Fin p) : effMass2Matrix W U y e c = effMass2 W U y e c := by rfl

theorem effMass2_symm {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) (e c : Fin p) :
    effMass2 W U y e c = effMass2 W U y c e := by
  have hop := isOpen_preimage_paramGrad hU_open hU_conv hW hhess
  have hhat_at : ContDiffAt ℝ 2 (hatLambda2 W U) y :=
    (contDiffOn_hatLambda2 hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess).contDiffAt
      (hop.mem_nhds hy)
  simp only [effMass2_def]
  rw [partial1_partial1_comm hhat_at c e, selfAdjoint.coe_apply_comm (invHatGrad W U y).2 e c]

theorem effMass2Matrix_isSymm {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) :
    (effMass2Matrix W U y).IsSymm := by
  ext e c; exact effMass2_symm hU_open hU_conv hW hhess hy c e

/-- Repaired first inverse-second-derivative identity:
`δ^{ac} = - ∑ e, G₂^{ae} (∂₁ᵉ ∂₁ᶜ \hat{Λ}₂ + V₂^{ec}) - ∑ e f, G₃^{aef} ∂₂^{ef} ∂₁ᶜ \hat{Λ}₂`. -/
theorem second_inverse_derivative_11_repaired {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (a c : Fin p) :
    (if a = c then (1 : ℝ) else 0) =
      -∑ e : Fin p, paramG2 W z a e * effMass2 W U (paramHatGrad W z) e c -
        ∑ e : Fin p, ∑ f : Fin p, paramG3 W z a e f *
          partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at3 : ContDiffAt ℝ 3 W z := hW.contDiffAt (hU_open.mem_nhds hz)
  have hW_at2 : ContDiffAt ℝ 2 W z := hW_at3.of_le (by norm_num)
  obtain ⟨_, himg_open, _, _, hinv_grad, _⟩ :=
    paramHatGrad_diffeo hU_open hU_conv (n := 2) (by norm_num) hW hhess hSch
  have hev : (fun w ↦ partial1 (hatLambda2 W U) c (paramHatGrad W w)) =ᶠ[𝓝 z]
      fun w ↦ -(w.1 c) - ∑ f : Fin p, (w.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG1 W w f := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    have haw : alphaOfBeta (paramHatGrad W w) ∈ paramGrad W '' U := by
      rw [alphaOfBeta_paramHatGrad hSch hw (hW2.contDiffAt (hU_open.mem_nhds hw))]
      exact ⟨w, hw, rfl⟩
    rw [partial1_hatLambda2 hU_open hU_conv hW2 hhess haw c, hinv_grad w hw]
    simp_rw [paramHatGrad_fst_apply]
  have hp1_rhs : partial1 (fun w ↦
      -(w.1 c) - ∑ f : Fin p, (w.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG1 W w f) a z =
      -(if c = a then (1 : ℝ) else 0) -
        ∑ f : Fin p, (z.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG2 W z f a := by
    have hG1_diff (f : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG1 W w f) z :=
      ((contDiffOn_paramG1 hU_open (m := 2) hW f).contDiffAt
        (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hterm_diff (f : Fin p) : DifferentiableAt ℝ
        (fun w : ParamSpace p ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG1 W w f) z :=
      (differentiable_coord2 c f z).mul (hG1_diff f)
    rw [partial1_sub (F := fun w : ParamSpace p ↦ -(w.1 c))
        (G := fun w : ParamSpace p ↦ ∑ f : Fin p, (w.2 : Matrix (Fin p) (Fin p) ℝ) c f *
          paramG1 W w f) (differentiable_coord1 c z).fun_neg
        (DifferentiableAt.fun_sum fun f _ ↦ hterm_diff f),
      partial1_neg, partial1_coord1,
      partial1_sum Finset.univ (fun f w ↦
        (w.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG1 W w f) (fun f _ ↦ hterm_diff f)]
    congr 1; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [partial1_mul (differentiable_coord2 c f z) (hG1_diff f), partial1_coord2, zero_mul,
      zero_add, paramG1_fun_eq, ← paramG2_def]
  have hp1_hat : DifferentiableAt ℝ (partial1 (hatLambda2 W U) c) (paramHatGrad W z) :=
    ((contDiffOn_partial1 himg_open (contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 2)
      (by norm_num) hW hhess hSch) c).contDiffAt
      (himg_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt (by norm_num)
  have hhat_diff : DifferentiableAt ℝ (paramHatGrad W) z :=
    ((contDiffOn_paramHatGrad hU_open hW (by norm_num) hSch).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hcomp := partial1_comp hp1_hat hhat_diff a
  have h1 (e : Fin p) : partial1 (fun w ↦ (paramHatGrad W w).1 e) a z = paramG2 W z a e := by
    rw [show (fun w ↦ (paramHatGrad W w).1 e) = partial1 W e from
      funext fun w ↦ by rw [paramHatGrad_fst_apply, paramG1_def], ← paramG2_def]
    exact paramG2_symm hW_at2 e a
  have h2 (e f : Fin p) :
      partial1 (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) a z =
        paramG3 W z a e f := by
    have hev_g2 : (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) =ᶠ[𝓝 z]
        fun w ↦ paramG2 W w e f := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact paramHatGrad_snd_apply (hW2.contDiffAt (hU_open.mem_nhds hw)) e f
    rw [partial1_congr_of_eventuallyEq hev_g2, ← paramG3_def]
    exact (paramG3_swap₁₃ hW_at3 e f a).trans (paramG3_swap₂₃ hW_at3 a f e)
  simp_rw [h1, h2] at hcomp
  have hmain := (partial1_congr_of_eventuallyEq hev a).symm.trans hcomp
  rw [hp1_rhs, show (if c = a then (1 : ℝ) else 0) = if a = c then 1 else 0 from by
    by_cases h : a = c <;> simp [h, eq_comm]] at hmain
  have hV2 : (∑ f : Fin p, (z.2 : Matrix (Fin p) (Fin p) ℝ) c f * paramG2 W z f a) =
      ∑ e : Fin p, paramG2 W z a e *
        ((invHatGrad W U (paramHatGrad W z)).2 : Matrix (Fin p) (Fin p) ℝ) e c :=
    Finset.sum_congr rfl fun e _ ↦ by
      rw [hinv_grad z hz, selfAdjoint.coe_apply_comm z.2 c e, paramG2_symm hW_at2 e a, mul_comm]
  have heff : (∑ e : Fin p, paramG2 W z a e * effMass2 W U (paramHatGrad W z) e c) =
      (∑ e : Fin p, paramG2 W z a e *
        partial1 (partial1 (hatLambda2 W U) c) e (paramHatGrad W z)) +
      (∑ e : Fin p, paramG2 W z a e *
        ((invHatGrad W U (paramHatGrad W z)).2 : Matrix (Fin p) (Fin p) ℝ) e c) := by
    simp only [effMass2_def, mul_add, Finset.sum_add_distrib]
  linarith

/-- Matrix form of the repaired inverse-second-derivative identity. -/
theorem paramG2Matrix_mul_effMass2Matrix_add_repaired {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) :
    paramG2Matrix W z * effMass2Matrix W U (paramHatGrad W z) +
      Matrix.of (fun a c ↦ ∑ e : Fin p, ∑ f : Fin p,
        paramG3 W z a e f *
          partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z)) = -1 := by
  ext a c
  simp only [Matrix.add_apply, Matrix.mul_apply, paramG2Matrix_apply, effMass2Matrix_apply,
    Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
  linarith [second_inverse_derivative_11_repaired hU_open hU_conv hW hhess hSch hz a c]

/-- Repaired relation solving for `paramG2` in terms of `(effMass2Matrix)⁻¹` and `G₃`. -/
theorem paramG2_eq_neg_inv_effMass2Matrix_sub_repaired {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hdet : (effMass2Matrix W U (paramHatGrad W z)).det ≠ 0) (a b : Fin p) :
    paramG2 W z a b =
      -(effMass2Matrix W U (paramHatGrad W z))⁻¹ a b -
        ∑ e : Fin p, ∑ f : Fin p, ∑ c : Fin p,
          paramG3 W z a e f *
            partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z) *
            (effMass2Matrix W U (paramHatGrad W z))⁻¹ c b := by
  let M := effMass2Matrix W U (paramHatGrad W z)
  let R : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i c ↦ ∑ e : Fin p, ∑ f : Fin p,
    paramG3 W z i e f * partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z)
  have hid := paramG2Matrix_mul_effMass2Matrix_add_repaired hU_open hU_conv hW hhess hSch hz
  have hmul : paramG2Matrix W z * M = -(1 + R) := by
    rw [neg_add', ← (hid : paramG2Matrix W z * M + R = -1)]; abel
  have hmat : paramG2Matrix W z = -M⁻¹ - R * M⁻¹ := by
    rw [← Matrix.mul_one (paramG2Matrix W z),
      ← Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), ← Matrix.mul_assoc, hmul,
      Matrix.neg_mul, Matrix.add_mul, Matrix.one_mul]; abel
  have hentry := congrFun (congrFun hmat a) b
  simp only [paramG2Matrix_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.of_apply, R, Finset.sum_mul] at hentry
  rw [hentry]; congr 1
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma paramG2Matrix_mul_effMass2Matrix_of_g3_zero {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) :
    paramG2Matrix W z * effMass2Matrix W U (paramHatGrad W z) = -1 := by
  have hid := paramG2Matrix_mul_effMass2Matrix_add_repaired hU_open hU_conv hW hhess hSch hz
  have hR0 : Matrix.of (fun a c ↦ ∑ e : Fin p, ∑ f : Fin p,
      paramG3 W z a e f *
        partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z)) = 0 := by
    ext a c; simp [hg3]
  rwa [hR0, add_zero] at hid

/-- At `G₃ = 0`, `effMass2Matrix` is `- (G₂⁻¹)` (without needing an extra invertibility
assumption). -/
theorem effMass2Matrix_eq_neg_inv_paramG2Matrix {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) :
    effMass2Matrix W U (paramHatGrad W z) = -(paramG2Matrix W z)⁻¹ := by
  have hW_at2 : ContDiffAt ℝ 2 W z := (hW.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds hz)
  have hG2_pd : (paramG2Matrix W z).PosDef := paramG2Matrix_posDef hW_at2 (hhess z hz)
  have hid := paramG2Matrix_mul_effMass2Matrix_of_g3_zero hU_open hU_conv hW hhess hSch hz hg3
  rw [← Matrix.one_mul (effMass2Matrix W U (paramHatGrad W z)),
    ← Matrix.nonsing_inv_mul (paramG2Matrix W z) (isUnit_iff_ne_zero.mpr hG2_pd.det_pos.ne'),
    Matrix.mul_assoc, hid, Matrix.mul_neg, Matrix.mul_one]

theorem inv_effMass2Matrix_eq_neg_paramG2Matrix_of_g3_zero {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) :
    (effMass2Matrix W U (paramHatGrad W z))⁻¹ = -paramG2Matrix W z := by
  have hid := paramG2Matrix_mul_effMass2Matrix_of_g3_zero hU_open hU_conv hW hhess hSch hz hg3
  exact Matrix.inv_eq_left_inv (by rw [Matrix.neg_mul, hid, neg_neg])

end RepairedInverseSecondDerivs

/-! ### 6. Bethe-Salpeter Equation (Appendix A) -/

section BetheSalpeter

variable {p : ℕ}

private lemma sum_mul_inv_pair {A : Matrix (Fin p) (Fin p) ℝ}
    (hdelta : ∀ x y : Fin p, (∑ k : Fin p, A x k * A⁻¹ k y) = if x = y then 1 else 0)
    (a b c d : Fin p) :
    (∑ e : Fin p, ∑ f : Fin p, (A a e * A b f) * (A⁻¹ e c * A⁻¹ f d)) =
      if a = c ∧ b = d then 1 else 0 := by
  have hsep : (∑ e : Fin p, ∑ f : Fin p, (A a e * A b f) * (A⁻¹ e c * A⁻¹ f d)) =
      (∑ e : Fin p, A a e * A⁻¹ e c) * (∑ f : Fin p, A b f * A⁻¹ f d) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  rw [hsep, hdelta a c, hdelta b d]
  by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]

private lemma bse_inv_contraction {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (a b c d : Fin p) :
    (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p,
      (A a e * A b f + A a f * A b e) * (A⁻¹ e c * A⁻¹ f d + A⁻¹ e d * A⁻¹ f c) =
      (1 / 2 : ℝ) * ((if a = c ∧ b = d then (1 : ℝ) else 0) +
        (if a = d ∧ b = c then (1 : ℝ) else 0)) := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hdelta (x y : Fin p) : (∑ k : Fin p, A x k * A⁻¹ k y) = if x = y then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hmul x) y
  have hsw (x y : Fin p) :
      (∑ e : Fin p, ∑ f : Fin p, A a f * A b e * (A⁻¹ e x * A⁻¹ f y)) =
        ∑ e : Fin p, ∑ f : Fin p, A b e * A a f * (A⁻¹ e x * A⁻¹ f y) :=
    Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
  have hexp : (∑ e : Fin p, ∑ f : Fin p,
      (A a e * A b f + A a f * A b e) * (A⁻¹ e c * A⁻¹ f d + A⁻¹ e d * A⁻¹ f c)) =
      (∑ e : Fin p, ∑ f : Fin p, (A a e * A b f) * (A⁻¹ e c * A⁻¹ f d)) +
      (∑ e : Fin p, ∑ f : Fin p, (A a e * A b f) * (A⁻¹ e d * A⁻¹ f c)) +
      (∑ e : Fin p, ∑ f : Fin p, (A b e * A a f) * (A⁻¹ e c * A⁻¹ f d)) +
      (∑ e : Fin p, ∑ f : Fin p, (A b e * A a f) * (A⁻¹ e d * A⁻¹ f c)) := by
    simp only [add_mul, mul_add, Finset.sum_add_distrib]; rw [hsw c d, hsw d c]; ring
  rw [hexp, sum_mul_inv_pair hdelta a b c d, sum_mul_inv_pair hdelta a b d c,
    sum_mul_inv_pair hdelta b a c d, sum_mul_inv_pair hdelta b a d c]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : a = d <;>
    by_cases h4 : b = c <;> simp [h1, h2, h3, h4, eq_comm] <;> ring

private lemma bse_g4_contraction {W : ParamSpace p → ℝ} {z : ParamSpace p}
    (hW : ContDiffAt ℝ 4 W z) (a b c d : Fin p) :
    (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p,
      paramG4 W z a b e f * ((paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d +
        (paramG2Matrix W z)⁻¹ e d * (paramG2Matrix W z)⁻¹ f c) =
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d := by
  have h2 : (∑ e : Fin p, ∑ f : Fin p,
      paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e d * (paramG2Matrix W z)⁻¹ f c) =
      ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun e _ ↦ by
      rw [paramG4_swap₃₄ hW a b e f]; ring
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, h2]; ring

private lemma bse_sum_split (G4 G22 H I : Fin p → Fin p → ℝ) :
    (-2 * ∑ e : Fin p, ∑ f : Fin p,
        (1 / 2 : ℝ) * (G4 e f + G22 e f) * (H e f - (1 / 4 : ℝ) * I e f)) =
      -(∑ e : Fin p, ∑ f : Fin p, (G4 e f + G22 e f) * H e f) +
        (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, G4 e f * I e f +
        (1 / 4 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, G22 e f * I e f := by
  have hstep (e f : Fin p) :
      -2 * ((1 / 2 : ℝ) * (G4 e f + G22 e f) * (H e f - (1 / 4 : ℝ) * I e f)) =
        -((G4 e f + G22 e f) * H e f) + (1 / 4 : ℝ) * (G4 e f * I e f) +
          (1 / 4 : ℝ) * (G22 e f * I e f) := by ring
  simp only [Finset.mul_sum, hstep, Finset.sum_add_distrib, ← Finset.sum_neg_distrib]

private lemma partial2_partial2_hatLambda2_split {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (c d e f : Fin p) :
    partial2 (partial2 (hatLambda2 W U) c d) e f (paramHatGrad W z) =
      partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) -
        (1 / 4 : ℝ) *
          ((paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d +
           (paramG2Matrix W z)⁻¹ e d * (paramG2Matrix W z)⁻¹ f c) := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at2 : ContDiffAt ℝ 2 W z := hW2.contDiffAt (hU_open.mem_nhds hz)
  have hy_pd : ((paramHatGrad W z).2 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    rw [paramHatGrad_snd_coe hW_at2]; exact paramG2Matrix_posDef hW_at2 (hhess z hz)
  have hy_pre : alphaOfBeta (paramHatGrad W z) ∈ paramGrad W '' U := by
    rw [alphaOfBeta_paramHatGrad hSch hz hW_at2]; exact ⟨z, hz, rfl⟩
  have hop_pd : IsOpen {y : ParamSpace p | alphaOfBeta y ∈ paramGrad W '' U ∧
      (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
    (isOpen_preimage_paramGrad hU_open hU_conv hW2 hhess).inter
      ((TauCeti.isOpen_posDefMatrix p).preimage continuous_snd)
  have hev_p2 : partial2 (hatLambda2 W U) c d =ᶠ[𝓝 (paramHatGrad W z)]
      fun y ↦ partial2 (Lambda2Int W U) c d y + partial2 halfLogDet c d y := by
    filter_upwards [hop_pd.mem_nhds ⟨hy_pre, hy_pd⟩] with y hy
    have hInt_diff : DifferentiableAt ℝ (Lambda2Int W U) y := by
      rw [show Lambda2Int W U = fun w ↦ hatLambda2 W U w - halfLogDet w from
        funext (Lambda2Int_def W U)]
      exact (differentiableAt_hatLambda2 hU_open hU_conv hW2 hhess hy.1).sub
        ((contDiffAt_halfLogDet (r := 1) hy.2).differentiableAt one_ne_zero)
    rw [show hatLambda2 W U = fun w ↦ Lambda2Int W U w + halfLogDet w from
        funext fun w ↦ by rw [Lambda2Int_def]; ring,
      partial2_add hInt_diff ((contDiffAt_halfLogDet (r := 1) hy.2).differentiableAt one_ne_zero)]
  have hInt_p2_diff : DifferentiableAt ℝ (partial2 (Lambda2Int W U) c d) (paramHatGrad W z) :=
    ((contDiffOn_partial2 hop_pd (contDiffOn_Lambda2Int hU_open hU_conv (n := 2) (by norm_num)
      (by simpa using hW3) hhess) c d).contDiffAt
      (hop_pd.mem_nhds ⟨hy_pre, hy_pd⟩)).differentiableAt (by norm_num)
  have hlog_p2_diff : DifferentiableAt ℝ (partial2 halfLogDet c d) (paramHatGrad W z) :=
    (contDiffAt_partial2_top (contDiffAt_halfLogDet (r := ∞) hy_pd) c d).differentiableAt (by simp)
  rw [partial2_congr_of_eventuallyEq hev_p2, partial2_add hInt_p2_diff hlog_p2_diff,
    partial2_partial2_halfLogDet hy_pd e f c d, paramHatGrad_snd_coe hW_at2]; ring

private lemma bse_core_identity {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg1 : ∀ i : Fin p, paramG1 W z i = 0)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) (a b c d : Fin p) :
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d =
      2 * ∑ e : Fin p, ∑ f : Fin p,
        (paramG4 W z a b e f + (paramG2 W z a e * paramG2 W z b f +
          paramG2 W z a f * paramG2 W z b e)) *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at4 : ContDiffAt ℝ 4 W z := hW.contDiffAt (hU_open.mem_nhds hz)
  have hW_at2 : ContDiffAt ℝ 2 W z := hW_at4.of_le (by norm_num)
  have hG2_pd : (paramG2Matrix W z).PosDef := paramG2Matrix_posDef hW_at2 (hhess z hz)
  obtain ⟨_, himg_open, _, _, hinv_grad, _⟩ :=
    paramHatGrad_diffeo hU_open hU_conv (n := 3) (by norm_num) hW hhess hSch
  have hev : (fun w ↦ -2 * partial2 (hatLambda2 W U) c d (paramHatGrad W w)) =ᶠ[𝓝 z]
      fun w ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) c d := by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    have haw : alphaOfBeta (paramHatGrad W w) ∈ paramGrad W '' U := by
      rw [alphaOfBeta_paramHatGrad hSch hw (hW2.contDiffAt (hU_open.mem_nhds hw))]
      exact ⟨w, hw, rfl⟩
    rw [partial2_hatLambda2 hU_open hU_conv hW2 hhess haw c d, hinv_grad w hw]; ring
  have hlhs_cd : partial2 (fun w ↦ -2 * partial2 (hatLambda2 W U) c d (paramHatGrad W w)) a b z =
      (1 / 2 : ℝ) * ((if a = c ∧ b = d then (1 : ℝ) else 0) +
        (if a = d ∧ b = c then (1 : ℝ) else 0)) := by
    rw [partial2_congr_of_eventuallyEq hev, partial2_coord2]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : a = d <;>
      by_cases h4 : b = c <;> simp [h1, h2, h3, h4, eq_comm]
  have hp2_hat : DifferentiableAt ℝ (partial2 (hatLambda2 W U) c d) (paramHatGrad W z) :=
    ((contDiffOn_partial2 himg_open (contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 3)
      (by norm_num) hW hhess hSch) c d).contDiffAt
      (himg_open.mem_nhds ⟨z, hz, rfl⟩)).differentiableAt (by norm_num)
  have hhat_diff : DifferentiableAt ℝ (paramHatGrad W) z :=
    ((contDiffOn_paramHatGrad hU_open hW (by norm_num) hSch).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hcomp := partial2_comp hp2_hat hhat_diff a b
  have h1_zero (e : Fin p) : partial2 (fun w ↦ (paramHatGrad W w).1 e) a b z = 0 := by
    rw [show (fun w ↦ (paramHatGrad W w).1 e) = fun w ↦ paramG1 W w e from
        funext fun w ↦ paramHatGrad_fst_apply W w e,
      partial2_paramG1_eq_of_schwinger hU_open hW3 hSch hz e a b, hg3 e a b, hg1 a, hg1 b]; ring
  have h2_eq (e f : Fin p) :
      partial2 (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) a b z =
        (1 / 2 : ℝ) * (paramG4 W z a b e f + (paramG2 W z a e * paramG2 W z b f +
          paramG2 W z a f * paramG2 W z b e)) := by
    have hev_g2 : (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) =ᶠ[𝓝 z]
        fun w ↦ paramG2 W w e f := by
      filter_upwards [hU_open.mem_nhds hz] with w hw
      exact paramHatGrad_snd_apply (hW2.contDiffAt (hU_open.mem_nhds hw)) e f
    rw [partial2_congr_of_eventuallyEq hev_g2,
      partial2_paramG2_eq_of_v1_zero hU_open hW hSch hz hg1 e f a b,
      paramG4_symm_pair hW_at4 a b e f, paramG2_symm hW_at2 e a, paramG2_symm hW_at2 f b,
      paramG2_symm hW_at2 e b, paramG2_symm hW_at2 f a]; ring
  rw [partial2_const_mul, hcomp] at hlhs_cd
  simp_rw [h1_zero, zero_mul, Finset.sum_const_zero, zero_add, h2_eq,
    partial2_partial2_hatLambda2_split hU_open hU_conv hW hhess hSch hz c d] at hlhs_cd
  have hinv := bse_inv_contraction hG2_pd a b c d
  simp only [paramG2Matrix_apply] at hinv
  rw [bse_sum_split (fun e f ↦ paramG4 W z a b e f)
      (fun e f ↦ paramG2 W z a e * paramG2 W z b f + paramG2 W z a f * paramG2 W z b e)
      (fun e f ↦ partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z))
      (fun e f ↦ (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d +
        (paramG2Matrix W z)⁻¹ e d * (paramG2Matrix W z)⁻¹ f c),
    bse_g4_contraction hW_at4 a b c d, hinv] at hlhs_cd
  linarith

private lemma partial2_partial2_Lambda2Int_swap_cd (W : ParamSpace p → ℝ) (U : Set (ParamSpace p))
    (y : ParamSpace p) (c d e f : Fin p) :
    partial2 (partial2 (Lambda2Int W U) d c) e f y =
      partial2 (partial2 (Lambda2Int W U) c d) e f y := by
  rw [show partial2 (Lambda2Int W U) d c = partial2 (Lambda2Int W U) c d from
    funext fun w ↦ partial2_Lambda2Int_symm W U w d c]

/-- Expanded Bethe-Salpeter equation at `G₁ = 0` and `G₃ = 0`. -/
theorem bse_expanded {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg1 : ∀ i : Fin p, paramG1 W z i = 0)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) (a b c d : Fin p) :
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d =
      ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a e * paramG2 W z b f *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a f * paramG2 W z b e *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a e * paramG2 W z b f *
          partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a f * paramG2 W z b e *
          partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG4 W z a b e f *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG4 W z a b e f *
          partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W z) := by
  have hcore := bse_core_identity hU_open hU_conv hW hhess hSch hz hg1 hg3 a b c d
  simp_rw [partial2_partial2_Lambda2Int_swap_cd]; rw [hcore]
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- Simplified Bethe-Salpeter equation at `G₁ = 0` and `G₃ = 0`:
`G₄^{abef} (G₂⁻¹)^{ec} (G₂⁻¹)^{fd} = 4 G₂^{ae} G₂^{bf} ∂₂^{ef} ∂₂^{cd} Λ₂^{int} +
2 G₄^{abef} ∂₂^{ef} ∂₂^{dc} Λ₂^{int}`. -/
theorem betheSalpeter {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hg1 : ∀ i : Fin p, paramG1 W z i = 0)
    (hg3 : ∀ i j k : Fin p, paramG3 W z i j k = 0) (a b c d : Fin p) :
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W z a b e f * (paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d =
      4 * ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a e * paramG2 W z b f *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) +
        2 * ∑ e : Fin p, ∑ f : Fin p, paramG4 W z a b e f *
          partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W z) := by
  have hbse := bse_expanded hU_open hU_conv hW hhess hSch hz hg1 hg3 a b c d
  have hswap : (∑ e : Fin p, ∑ f : Fin p, paramG2 W z a f * paramG2 W z b e *
        partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z)) =
      ∑ e : Fin p, ∑ f : Fin p, paramG2 W z a e * paramG2 W z b f *
        partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by
      rw [partial2_symm (partial2 (Lambda2Int W U) c d) f e (paramHatGrad W z)]
  simp_rw [partial2_partial2_Lambda2Int_swap_cd] at hbse ⊢
  rw [hbse, hswap]; ring

end BetheSalpeter

/-! ### 7. Even Theories at Zero Source Field -/

section EvenParamTheory

variable {p : ℕ}

private lemma v1_neg_partial1 {F : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (σ : ℝ)
    (hF_sym : ∀ z ∈ U, F (-z.1, z.2) = σ * F z)
    (hF_diff : ∀ z ∈ U, DifferentiableAt ℝ F z) {z : ParamSpace p} (hz : z ∈ U) (a : Fin p) :
    partial1 F a (-z.1, z.2) = -σ * partial1 F a z := by
  let S : ParamSpace p →L[ℝ] ParamSpace p :=
    (-ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).prod
      (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))
  have hev : (fun w ↦ F (S w)) =ᶠ[𝓝 z] fun w ↦ σ * F w := by
    filter_upwards [hU_open.mem_nhds hz] with w hw; exact hF_sym w hw
  have hcomp := (hF_diff (-z.1, z.2) (hU_neg z hz)).hasFDerivAt.comp z S.hasFDerivAt
  have hsmul := (hF_diff z hz).hasFDerivAt.const_smul σ
  have hfd : σ • fderiv ℝ F z = (fderiv ℝ F (-z.1, z.2)).comp S :=
    hsmul.fderiv.symm.trans (hev.fderiv_eq.symm.trans hcomp.fderiv)
  have hval := DFunLike.congr_fun hfd (eVec a, 0)
  have hSe : S (eVec a, (0 : SymMat p)) = -(eVec a, (0 : SymMat p)) := by ext <;> simp [S]
  rw [partial1_def, partial1_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hSe, map_neg, smul_eq_mul] at hval
  linarith

theorem paramG1_zero_of_even_v1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : ∀ z ∈ U, W (-z.1, z.2) = W z) (hW : ContDiffOn ℝ 1 W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U) (a : Fin p) :
    paramG1 W (0, v₂) a = 0 := by
  have h := v1_neg_partial1 hU_open hU_neg 1 (fun z hz ↦ by simpa using hW_even z hz)
    (fun _ hz ↦ (hW.contDiffAt (hU_open.mem_nhds hz)).differentiableAt one_ne_zero) hv₂ a
  simp only [neg_zero] at h; rw [paramG1_def]; linarith

theorem paramG3_zero_of_even_v1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : ∀ z ∈ U, W (-z.1, z.2) = W z) (hW : ContDiffOn ℝ 3 W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U) (a b c : Fin p) :
    paramG3 W (0, v₂) a b c = 0 := by
  have hW_diff (z : ParamSpace p) (hz : z ∈ U) : DifferentiableAt ℝ W z :=
    (hW.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  have h1_odd (z : ParamSpace p) (hz : z ∈ U) :
      partial1 W a (-z.1, z.2) = (-1 : ℝ) * partial1 W a z := by
    simpa using v1_neg_partial1 hU_open hU_neg 1 (fun w hw ↦ by simpa using hW_even w hw)
      hW_diff hz a
  have h1_diff (z : ParamSpace p) (hz : z ∈ U) : DifferentiableAt ℝ (partial1 W a) z :=
    ((contDiffOn_partial1 hU_open (m := 2) hW a).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt (by norm_num)
  have h2_even (z : ParamSpace p) (hz : z ∈ U) :
      paramG2 W (-z.1, z.2) a b = (1 : ℝ) * paramG2 W z a b := by
    simpa [paramG2_def] using v1_neg_partial1 hU_open hU_neg (-1) h1_odd h1_diff hz b
  have h2_diff (z : ParamSpace p) (hz : z ∈ U) : DifferentiableAt ℝ (fun w ↦ paramG2 W w a b) z :=
    ((contDiffOn_paramG2 hU_open (m := 1) hW a b).contDiffAt
      (hU_open.mem_nhds hz)).differentiableAt one_ne_zero
  have h := v1_neg_partial1 hU_open hU_neg 1 h2_even h2_diff hv₂ c
  simp only [neg_zero] at h; rw [paramG3_def, paramG2_fun_eq]; linarith

theorem betheSalpeter_of_even {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : ∀ z ∈ U, W (-z.1, z.2) = W z) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    ∑ e : Fin p, ∑ f : Fin p,
        paramG4 W (0, v₂) a b e f * (paramG2Matrix W (0, v₂))⁻¹ e c *
          (paramG2Matrix W (0, v₂))⁻¹ f d =
      4 * ∑ e : Fin p, ∑ f : Fin p, paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
          partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W (0, v₂)) +
        2 * ∑ e : Fin p, ∑ f : Fin p, paramG4 W (0, v₂) a b e f *
          partial2 (partial2 (Lambda2Int W U) d c) e f (paramHatGrad W (0, v₂)) :=
  betheSalpeter hU_open hU_conv hW hhess hSch hv₂
    (paramG1_zero_of_even_v1 hU_open hU_neg hW_even (hW.of_le (by norm_num)) hv₂)
    (paramG3_zero_of_even_v1 hU_open hU_neg hW_even (hW.of_le (by norm_num)) hv₂)
    a b c d

end EvenParamTheory

end Papers.arxiv_2305_16050
