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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Legendre
public import Papers.arxiv_2305_16050.SecondLegendre
public import Papers.arxiv_2305_16050.Parquet
public import Papers.arxiv_2305_16050.Phi4Integral
public import Papers.arxiv_2305_16050.GaussianModel
public import Papers.arxiv_2305_16050.Phi4Parquet
public import Papers.arxiv_2305_16050.PerturbativeW
public import Papers.arxiv_2305_16050.PerturbativeGreens
public import Papers.arxiv_2305_16050.PerturbativeDressedG4

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Case-1 Errata Counterexamples and Non-Vacuity Witnesses

Genuine-carrier counterexamples and non-vacuity witnesses for all Case-1 errata in
`Paper.tex` (`arXiv:2305.16050v1`):

* Spin-1 model (`p = 1`, `W_spin1`): satisfies `ContDiff ℝ ∞`, `IsEvenInV1`, `HasSchwinger2Rel`,
  and strict convexity everywhere, instantiates `parquetEquation` and Eq. (32) at `(0, 0)`
  (`W_spin1_nonvacuity_and_eq32_at_zero`), yet violates Eq. (32) at `V₁ = Real.log 2 ≠ 0`
  (`eq32_false_at_nonzero_v1`).
* Eq. (2) (`Paper.tex:242`): `exp(-S)` diverges on `posDefNegDomain 1` (`eq2_exp_neg_diverges`)
  and violates Eq. (5) (`eq2_exp_neg_violates_eq5`).
* Prose L510 (`prose_l510_alpha2_discrepancy`), Eqs. (25)–(30) (`eqs25_30_missing_v2_discrepancy`),
  and Eq. (47) (`eq47_repeated_index_typo_discrepancy`, `eq47_g4_rhs_typo_discrepancy`).
* Diagrams: `Fig. 1` row 2 (`fig1_row2_tadpole_coeff_discrepancy`), `Fig. 2`
  (`fig2_gaussian_sign_discrepancy`), and `Fig. 5` (`fig5_spurious_gaussian_term_discrepancy`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace ContDiff Pointwise

namespace Papers.arxiv_2305_16050

/-! ### 0. Auxiliary Calculus Helpers on `ParamSpace 1` -/

section Helpers

private lemma partial_eq_of_hasDerivAt {F : ParamSpace 1 → ℝ} {z d : ParamSpace 1} {v : ℝ}
    (hF : DifferentiableAt ℝ F z) (hD : HasDerivAt (fun t : ℝ ↦ F (z + t • d)) v 0) :
    fderiv ℝ F z d = v := by
  have hγ : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + (0 : ℝ) • d) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt 0 hγ).unique hD

private lemma partial2_partial1_partial1_comm' {p : ℕ} {F : ParamSpace p → ℝ}
    {S : Set (ParamSpace p)} (hS_open : IsOpen S) (hF : ContDiffOn ℝ 3 F S)
    {y : ParamSpace p} (hy : y ∈ S) (a b c d : Fin p) :
    partial2 (partial1 (partial1 F a) b) c d y =
      partial1 (partial1 (partial2 F c d) a) b y := by
  rw [← partial1_partial2_comm (contDiffAt_partial1 (m := 2)
    (hF.contDiffAt (hS_open.mem_nhds hy)) a) b c d]
  exact partial1_congr_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hy) fun _ hw ↦
    (partial1_partial2_comm ((hF.contDiffAt (hS_open.mem_nhds hw)).of_le (by norm_num))
      a c d).symm) b

private lemma add_smul_eVec_fst (z : ParamSpace 1) (t : ℝ) :
    (z + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 = z.1 0 + t := by simp

private lemma add_smul_eVec_snd (z : ParamSpace 1) (t : ℝ) :
    ((z + t • (eVec (0 : Fin 1), (0 : SymMat 1))).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by simp

private lemma add_smul_symBasis_fst (z : ParamSpace 1) (t : ℝ) :
    (z + t • ((0 : FieldSpace 1), symBasisMat (0 : Fin 1) 0)).1 0 = z.1 0 := by simp

private lemma add_smul_symBasis_snd (z : ParamSpace 1) (t : ℝ) :
    ((z + t • ((0 : FieldSpace 1), symBasisMat (0 : Fin 1) 0)).2 :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0 =
      (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + t := by
  simp [coe_symBasisMat_apply]; ring

private lemma symMat1_posDef_of_pos {M : SymMat 1} (hM : 0 < (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0) :
    (M : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (selfAdjoint.isHermitian_coe M) fun x hx ↦ ?_
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  have hdot : star x ⬝ᵥ ((M : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) =
      (M : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (x 0) ^ 2 := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hdot]; positivity

private lemma matrix1_inv_apply {M : Matrix (Fin 1) (Fin 1) ℝ} (hM : M 0 0 ≠ 0) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hdet : IsUnit M.det := by simpa [Matrix.det_fin_one] using hM
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

private lemma diffAt_div_param {f g : ParamSpace 1 → ℝ} {z : ParamSpace 1}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hz : g z ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) z := by
  rw [show (fun u ↦ f u / g u) = fun u ↦ f u * (g u)⁻¹ from funext fun u ↦ div_eq_mul_inv _ _]
  exact hf.fun_mul (hg.fun_inv hz)

end Helpers

/-! ### 1. Spin-1 Model (`p = 1`) and Counterexample to Eq. (32) at `V₁ ≠ 0` -/

section Spin1Model

/-- Free-energy functional `W(v₁, v₂) = ln(1 + 2 exp(v₂ / 2) cosh v₁)` of the `1`-site spin-1
model (`s ∈ {-1, 0, +1}`). -/
def W_spin1 (z : ParamSpace 1) : ℝ :=
  Real.log (1 + 2 * Real.exp ((z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 / 2) * Real.cosh (z.1 0))

theorem W_spin1_def (z : ParamSpace 1) :
    W_spin1 z =
      Real.log (1 + 2 * Real.exp ((z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 / 2) *
        Real.cosh (z.1 0)) := by
  rfl

@[simp]
theorem W_spin1_neg_v1 (v₁ : FieldSpace 1) (v₂ : SymMat 1) :
    W_spin1 (-v₁, v₂) = W_spin1 (v₁, v₂) := by
  simp [W_spin1_def]

private def spinV1CLM : ParamSpace 1 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ (FieldSpace 1) (SymMat 1))

private def spinV2CLM : ParamSpace 1 →L[ℝ] ℝ :=
  { toFun := fun z ↦ (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (selfAdjoint.continuous_coe_apply (0 : Fin 1) 0).comp continuous_snd }

private def spinL1 : ParamSpace 1 →L[ℝ] ℝ := (1 / 2 : ℝ) • spinV2CLM + spinV1CLM

private def spinL2 : ParamSpace 1 →L[ℝ] ℝ := (1 / 2 : ℝ) • spinV2CLM - spinV1CLM

private lemma spinL1_apply (z : ParamSpace 1) :
    spinL1 z = (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 / 2 + z.1 0 := by
  change (1 / 2 : ℝ) * (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + z.1 0 = _; ring

private lemma spinL2_apply (z : ParamSpace 1) :
    spinL2 z = (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 / 2 - z.1 0 := by
  change (1 / 2 : ℝ) * (z.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - z.1 0 = _; ring

private lemma spinL1_eVec : spinL1 (eVec (0 : Fin 1), (0 : SymMat 1)) = 1 := by
  simp [spinL1_apply]

private lemma spinL2_eVec : spinL2 (eVec (0 : Fin 1), (0 : SymMat 1)) = -1 := by
  simp [spinL2_apply]

private lemma spinL1_symBasis : spinL1 ((0 : FieldSpace 1), symBasisMat 0 0) = 1 / 2 := by
  simp [spinL1_apply, coe_symBasisMat_apply]; norm_num

private lemma spinL2_symBasis : spinL2 ((0 : FieldSpace 1), symBasisMat 0 0) = 1 / 2 := by
  simp [spinL2_apply, coe_symBasisMat_apply]; norm_num

private def spinZ (z : ParamSpace 1) : ℝ := 1 + Real.exp (spinL1 z) + Real.exp (spinL2 z)

private lemma spinZ_pos (z : ParamSpace 1) : 0 < spinZ z := by dsimp only [spinZ]; positivity

private lemma W_spin1_eq_log_spinZ (z : ParamSpace 1) : W_spin1 z = Real.log (spinZ z) := by
  rw [W_spin1_def, spinZ, Real.cosh_eq, spinL1_apply, spinL2_apply]
  congr 1; rw [Real.exp_add, sub_eq_add_neg, Real.exp_add]; ring

/-- Global `C^∞` smoothness of `W_spin1` on `ParamSpace 1`. -/
theorem contDiff_W_spin1 : ContDiff ℝ ∞ W_spin1 := by
  rw [show W_spin1 = fun z ↦ Real.log (spinZ z) from funext W_spin1_eq_log_spinZ]
  exact ((contDiff_const.add spinL1.contDiff.exp).add spinL2.contDiff.exp).log
    (fun z ↦ (spinZ_pos z).ne')

/-- Even parity of `W_spin1` in the source field `V₁` on `Set.univ`. -/
theorem isEvenInV1_W_spin1 : IsEvenInV1 W_spin1 Set.univ :=
  (IsEvenInV1_iff _ _).mpr fun z _ ↦ W_spin1_neg_v1 z.1 z.2

private lemma hasFDerivAt_spinZ (z : ParamSpace 1) :
    HasFDerivAt spinZ (Real.exp (spinL1 z) • spinL1 + Real.exp (spinL2 z) • spinL2) z := by
  have h1 := (Real.hasDerivAt_exp (spinL1 z)).comp_hasFDerivAt z spinL1.hasFDerivAt
  have h2 := (Real.hasDerivAt_exp (spinL2 z)).comp_hasFDerivAt z spinL2.hasFDerivAt
  have hsum : HasFDerivAt (fun w : ParamSpace 1 ↦ 1 + Real.exp (spinL1 w) + Real.exp (spinL2 w))
      (0 + Real.exp (spinL1 z) • spinL1 + Real.exp (spinL2 z) • spinL2) z :=
    ((hasFDerivAt_const (1 : ℝ) z).fun_add h1).fun_add h2
  refine hsum.congr_fderiv ?_
  rw [zero_add]

private lemma fderiv_W_spin1_apply (z h : ParamSpace 1) :
    fderiv ℝ W_spin1 z h =
      (Real.exp (spinL1 z) * spinL1 h + Real.exp (spinL2 z) * spinL2 h) / spinZ z := by
  have hlog := (Real.hasDerivAt_log (spinZ_pos z).ne').comp_hasFDerivAt z (hasFDerivAt_spinZ z)
  have hW : HasFDerivAt W_spin1
      ((spinZ z)⁻¹ • (Real.exp (spinL1 z) • spinL1 + Real.exp (spinL2 z) • spinL2)) z :=
    hlog.congr_of_eventuallyEq (Filter.Eventually.of_forall W_spin1_eq_log_spinZ)
  rw [hW.fderiv]; simp [smul_eq_mul, div_eq_inv_mul]; ring

private lemma partial1_W_spin1 (z : ParamSpace 1) :
    partial1 W_spin1 0 z = (Real.exp (spinL1 z) - Real.exp (spinL2 z)) / spinZ z := by
  rw [partial1_def, fderiv_W_spin1_apply, spinL1_eVec, spinL2_eVec]; ring

private lemma partial2_W_spin1 (z : ParamSpace 1) :
    partial2 W_spin1 0 0 z = (Real.exp (spinL1 z) + Real.exp (spinL2 z)) / (2 * spinZ z) := by
  rw [partial2_def, fderiv_W_spin1_apply, spinL1_symBasis, spinL2_symBasis]; ring

private lemma fderiv_snd_W_spin1_eq (z h : ParamSpace 1) :
    fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h =
      (Real.exp (spinL1 z) * (spinL1 h) ^ 2 + Real.exp (spinL2 z) * (spinL2 h) ^ 2 +
        Real.exp (spinL1 z) * Real.exp (spinL2 z) * (spinL1 h - spinL2 h) ^ 2) /
          (spinZ z) ^ 2 := by
  let u₁ := spinL1 h; let u₂ := spinL2 h
  have ha : HasFDerivAt (fun y ↦ Real.exp (spinL1 y) * u₁)
      ((Real.exp (spinL1 z) * u₁) • spinL1) z := by
    refine (((Real.hasDerivAt_exp (spinL1 z)).comp_hasFDerivAt z
      spinL1.hasFDerivAt).mul_const u₁).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hb : HasFDerivAt (fun y ↦ Real.exp (spinL2 y) * u₂)
      ((Real.exp (spinL2 z) * u₂) • spinL2) z := by
    refine (((Real.hasDerivAt_exp (spinL2 z)).comp_hasFDerivAt z
      spinL2.hasFDerivAt).mul_const u₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [smul_eq_mul]; ring
  have hinvZ := (hasDerivAt_inv (spinZ_pos z).ne').comp_hasFDerivAt z (hasFDerivAt_spinZ z)
  have hq : HasFDerivAt (fun y ↦ fderiv ℝ W_spin1 y h)
      ((Real.exp (spinL1 z) * u₁ + Real.exp (spinL2 z) * u₂) •
          (-(spinZ z ^ 2)⁻¹ • (Real.exp (spinL1 z) • spinL1 + Real.exp (spinL2 z) • spinL2)) +
        (spinZ z)⁻¹ •
          ((Real.exp (spinL1 z) * u₁) • spinL1 + (Real.exp (spinL2 z) * u₂) • spinL2)) z :=
    ((ha.fun_add hb).fun_mul hinvZ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [fderiv_W_spin1_apply y h, div_eq_mul_inv]; rfl)
  rw [hq.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hZne : (1 + Real.exp (spinL1 z) + Real.exp (spinL2 z)) ≠ 0 := (spinZ_pos z).ne'
  dsimp only [spinZ, u₁, u₂] at hZne ⊢
  field_simp [hZne]; ring

private lemma paramG2_W_spin1 (z : ParamSpace 1) :
    paramG2 W_spin1 z 0 0 =
      (Real.exp (spinL1 z) + Real.exp (spinL2 z) +
        4 * Real.exp (spinL1 z) * Real.exp (spinL2 z)) / (spinZ z) ^ 2 := by
  have heq : partial1 W_spin1 0 = fun y ↦ fderiv ℝ W_spin1 y (eVec (0 : Fin 1), (0 : SymMat 1)) :=
    funext fun y ↦ partial1_def W_spin1 0 y
  rw [paramG2_def, partial1_def, heq, fderiv_snd_W_spin1_eq, spinL1_eVec, spinL2_eVec]; ring

/-- Second Schwinger identity `HasSchwinger2Rel W_spin1 Set.univ`. -/
theorem hasSchwinger2Rel_W_spin1 : HasSchwinger2Rel W_spin1 Set.univ := by
  rw [HasSchwinger2Rel_iff]; intro z _ a b
  obtain rfl : a = 0 := Subsingleton.elim _ _; obtain rfl : b = 0 := Subsingleton.elim _ _
  rw [partial2_W_spin1, paramG2_W_spin1, paramG1_def, partial1_W_spin1]
  have hZne : spinZ z ≠ 0 := (spinZ_pos z).ne'
  dsimp only [spinZ] at hZne ⊢; field_simp [hZne]; ring

/-- Strict convexity (`0 < D²W_spin1(z)[h, h]`) everywhere on `ParamSpace 1`. -/
theorem fderiv_snd_W_spin1_pos :
    ∀ z : ParamSpace 1, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h := by
  intro z h hh; rw [fderiv_snd_W_spin1_eq]
  have hne : spinL1 h ≠ 0 ∨ spinL2 h ≠ 0 := by
    by_contra hboth; push Not at hboth
    have h1 := hboth.1; have h2 := hboth.2; rw [spinL1_apply] at h1; rw [spinL2_apply] at h2
    have hv1 : h.1 0 = 0 := by linarith
    have hv2 : (h.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 0 := by linarith
    exact hh (Prod.ext (by ext i; fin_cases i; exact hv1)
      (Subtype.ext (by ext i j; fin_cases i; fin_cases j; exact hv2)))
  have ha : 0 < Real.exp (spinL1 z) := Real.exp_pos _
  have hb : 0 < Real.exp (spinL2 z) := Real.exp_pos _
  have hnum : 0 < Real.exp (spinL1 z) * (spinL1 h) ^ 2 + Real.exp (spinL2 z) * (spinL2 h) ^ 2 +
      Real.exp (spinL1 z) * Real.exp (spinL2 z) * (spinL1 h - spinL2 h) ^ 2 := by
    have h3 : 0 ≤ Real.exp (spinL1 z) * Real.exp (spinL2 z) * (spinL1 h - spinL2 h) ^ 2 := by
      positivity
    rcases hne with h1 | h2
    · have h1' : 0 < Real.exp (spinL1 z) * (spinL1 h) ^ 2 := mul_pos ha (sq_pos_of_ne_zero h1)
      have h2' : 0 ≤ Real.exp (spinL2 z) * (spinL2 h) ^ 2 := by positivity
      linarith
    · have h1' : 0 ≤ Real.exp (spinL1 z) * (spinL1 h) ^ 2 := by positivity
      have h2' : 0 < Real.exp (spinL2 z) * (spinL2 h) ^ 2 := mul_pos hb (sq_pos_of_ne_zero h2)
      linarith
  exact div_pos hnum (sq_pos_of_pos (spinZ_pos z))

/-- Non-vacuity witness at `z = (0, 0)`: `W_spin1` satisfies every hypothesis of `parquetEquation`
and `mixed_third_deriv_eq_two_partial2_lambda2Int`, so both hold at `(0, 0)`. -/
theorem W_spin1_nonvacuity_and_eq32_at_zero :
    let z₀ : ParamSpace 1 := (0, (0 : SymMat 1))
    let y₀ := paramHatGrad W_spin1 z₀
    IsEvenInV1 W_spin1 Set.univ ∧ ContDiffOn ℝ 4 W_spin1 Set.univ ∧
      (∀ z : ParamSpace 1, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h) ∧
      HasSchwinger2Rel W_spin1 Set.univ ∧
      partial2 (partial1 (partial1 (hatLambda2 W_spin1 Set.univ) 0) 0) 0 0 y₀ =
        2 * partial2 (partial2 (Lambda2Int W_spin1 Set.univ) 0 0) 0 0 y₀ ∧
      paramG4 W_spin1 z₀ 0 0 0 0 =
        ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG2 W_spin1 z₀ 0 e * paramG2 W_spin1 z₀ 0 f *
            partial1 (partial1 (partial1 (partial1 (Lambda2Int W_spin1 Set.univ) e) f) g) h y₀ *
            paramG2 W_spin1 z₀ g 0 * paramG2 W_spin1 z₀ h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W_spin1 z₀ 0 0 e f *
            partial2 (partial2 (Lambda2Int W_spin1 Set.univ) g h) e f y₀ *
            paramG2 W_spin1 z₀ g 0 * paramG2 W_spin1 z₀ h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W_spin1 z₀ 0 0 e f *
            partial2 (partial2 (Lambda2Int W_spin1 Set.univ) g h) e f y₀ *
            paramG2 W_spin1 z₀ g 0 * paramG2 W_spin1 z₀ h 0 +
        2 * ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
          paramG4 W_spin1 z₀ 0 0 e f *
            partial2 (partial2 (Lambda2Int W_spin1 Set.univ) g h) e f y₀ *
            paramG2 W_spin1 z₀ g 0 * paramG2 W_spin1 z₀ h 0 := by
  have hW4 : ContDiffOn ℝ 4 W_spin1 Set.univ := contDiff_W_spin1.contDiffOn.of_le (by simp)
  have hhess : ∀ z ∈ (Set.univ : Set (ParamSpace 1)),
      ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h :=
    fun z _ h hh ↦ fderiv_snd_W_spin1_pos z h hh
  exact ⟨isEvenInV1_W_spin1, hW4, fderiv_snd_W_spin1_pos, hasSchwinger2Rel_W_spin1,
    mixed_third_deriv_eq_two_partial2_lambda2Int isOpen_univ convex_univ
      (fun _ _ ↦ Set.mem_univ _) isEvenInV1_W_spin1 hW4 hhess hasSchwinger2Rel_W_spin1
      (Set.mem_univ _) 0 0 0 0,
    parquetEquation isOpen_univ convex_univ (fun _ _ ↦ Set.mem_univ _)
      isEvenInV1_W_spin1 hW4 hhess hasSchwinger2Rel_W_spin1 (Set.mem_univ _) 0 0 0 0⟩

private def spinPPlus (y : ParamSpace 1) : ℝ :=
  ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + (y.1 0) ^ 2 + y.1 0) / 2

private def spinPMinus (y : ParamSpace 1) : ℝ :=
  ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + (y.1 0) ^ 2 - y.1 0) / 2

private def spinPZero (y : ParamSpace 1) : ℝ :=
  1 - (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - (y.1 0) ^ 2

private def spinV2Inv (y : ParamSpace 1) : ℝ :=
  Real.log (spinPPlus y * spinPMinus y / (spinPZero y) ^ 2)

private def spinPhiInv (y : ParamSpace 1) : ParamSpace 1 :=
  (WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ) * Real.log (spinPPlus y / spinPMinus y)),
    spinV2Inv y • (⟨1, IsSelfAdjoint.one _⟩ : SymMat 1))

private def spinInvDomain : Set (ParamSpace 1) :=
  {y | 0 < spinPPlus y ∧ 0 < spinPMinus y ∧ 0 < spinPZero y ∧
    0 < (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0}

private lemma isOpen_spinInvDomain : IsOpen spinInvDomain := by
  have h1 : Continuous (fun y : ParamSpace 1 ↦ y.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  have h2 : Continuous (fun y : ParamSpace 1 ↦ (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) :=
    (selfAdjoint.continuous_coe_apply (0 : Fin 1) 0).comp continuous_snd
  have hp : Continuous spinPPlus := ((h2.add (h1.pow 2)).add h1).div_const 2
  have hm : Continuous spinPMinus := ((h2.add (h1.pow 2)).sub h1).div_const 2
  have hz : Continuous spinPZero := (continuous_const.sub h2).sub (h1.pow 2)
  rw [show spinInvDomain = {y | 0 < spinPPlus y} ∩ {y | 0 < spinPMinus y} ∩
      ({y | 0 < spinPZero y} ∩ {y | 0 < (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0}) from by
    ext y; simp [spinInvDomain, and_assoc]]
  exact ((isOpen_lt continuous_const hp).inter (isOpen_lt continuous_const hm)).inter
    ((isOpen_lt continuous_const hz).inter (isOpen_lt continuous_const h2))

private lemma spinPhiInv_right_inv {y : ParamSpace 1} (hy : y ∈ spinInvDomain) :
    paramHatGrad W_spin1 (spinPhiInv y) = y := by
  rcases hy with ⟨hp, hm, hz, _⟩
  have hl1 : spinL1 (spinPhiInv y) = Real.log (spinPPlus y / spinPZero y) := by
    rw [spinL1_apply]
    simp only [spinPhiInv, SetLike.val_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, spinV2Inv]
    have hmul : spinPPlus y * spinPMinus y / (spinPZero y) ^ 2 * (spinPPlus y / spinPMinus y) =
        (spinPPlus y / spinPZero y) ^ 2 := by field_simp [hm.ne', hz.ne']
    rw [show Real.log (spinPPlus y * spinPMinus y / spinPZero y ^ 2) / 2 +
        1 / 2 * Real.log (spinPPlus y / spinPMinus y) =
        (1 / 2 : ℝ) * (Real.log (spinPPlus y * spinPMinus y / spinPZero y ^ 2) +
          Real.log (spinPPlus y / spinPMinus y)) by ring,
      ← Real.log_mul (by positivity) (by positivity), hmul, Real.log_pow]
    push_cast; ring
  have hl2 : spinL2 (spinPhiInv y) = Real.log (spinPMinus y / spinPZero y) := by
    rw [spinL2_apply]
    simp only [spinPhiInv, SetLike.val_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, spinV2Inv]
    have hdiv : (spinPPlus y * spinPMinus y / (spinPZero y) ^ 2) / (spinPPlus y / spinPMinus y) =
        (spinPMinus y / spinPZero y) ^ 2 := by field_simp [hp.ne', hz.ne']
    rw [show Real.log (spinPPlus y * spinPMinus y / spinPZero y ^ 2) / 2 -
        1 / 2 * Real.log (spinPPlus y / spinPMinus y) =
        (1 / 2 : ℝ) * (Real.log (spinPPlus y * spinPMinus y / spinPZero y ^ 2) -
          Real.log (spinPPlus y / spinPMinus y)) by ring,
      ← Real.log_div (by positivity) (by positivity), hdiv, Real.log_pow]
    push_cast; ring
  have ha : Real.exp (spinL1 (spinPhiInv y)) = spinPPlus y / spinPZero y := by
    rw [hl1, Real.exp_log (div_pos hp hz)]
  have hb : Real.exp (spinL2 (spinPhiInv y)) = spinPMinus y / spinPZero y := by
    rw [hl2, Real.exp_log (div_pos hm hz)]
  have hsum : spinPPlus y + spinPMinus y + spinPZero y = 1 := by
    simp [spinPPlus, spinPMinus, spinPZero]; ring
  have hZ : spinZ (spinPhiInv y) = (spinPZero y)⁻¹ := by
    rw [spinZ, ha, hb]; field_simp [hz.ne']; linarith
  have hW_at2 : ContDiffAt ℝ 2 W_spin1 (spinPhiInv y) :=
    (contDiff_W_spin1.of_le (by simp)).contDiffAt
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext i; obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [paramHatGrad_fst_apply, paramG1_def, partial1_W_spin1, ha, hb, hZ, spinPPlus, spinPMinus]
    field_simp [hz.ne']; ring
  · ext i j; obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [paramHatGrad_snd_apply hW_at2, paramG2_W_spin1, ha, hb, hZ, spinPPlus, spinPMinus,
      spinPZero]
    have hzne : 1 - (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - (y.1 0) ^ 2 ≠ 0 := by
      simpa [spinPZero] using hz.ne'
    field_simp [hzne]; ring

private lemma spinInv_partial2_eventuallyEq {y₀ : ParamSpace 1} (hy₀ : y₀ ∈ spinInvDomain) :
    let logExpr : ParamSpace 1 → ℝ := fun y ↦ -(1 / 2 : ℝ) *
      (Real.log (spinPPlus y) + Real.log (spinPMinus y) - 2 * Real.log (spinPZero y))
    partial2 (hatLambda2 W_spin1 Set.univ) 0 0 =ᶠ[𝓝 y₀] logExpr ∧
      partial2 (Lambda2Int W_spin1 Set.univ) 0 0 =ᶠ[𝓝 y₀]
        fun y ↦ logExpr y - (1 / 2 : ℝ) * ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ := by
  have hW2 : ContDiffOn ℝ 2 W_spin1 Set.univ := contDiff_W_spin1.contDiffOn.of_le (by simp)
  have hhess : ∀ z ∈ (Set.univ : Set (ParamSpace 1)),
      ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h :=
    fun z _ h hh ↦ fderiv_snd_W_spin1_pos z h hh
  obtain ⟨_, _, _, _, hinv_grad, _⟩ :=
    paramHatGrad_diffeo isOpen_univ convex_univ (n := 1) le_rfl hW2 hhess hasSchwinger2Rel_W_spin1
  have hmem := isOpen_spinInvDomain.mem_nhds hy₀
  refine ⟨?_, ?_⟩ <;> filter_upwards [hmem] with y hy
  · have hinv_eq : invHatGrad W_spin1 Set.univ y = spinPhiInv y := by
      conv_lhs => rw [← spinPhiInv_right_inv hy]
      exact hinv_grad (spinPhiInv y) (Set.mem_univ _)
    have hpre : alphaOfBeta y ∈ paramGrad W_spin1 '' Set.univ := by
      rw [← spinPhiInv_right_inv hy, alphaOfBeta_paramHatGrad hasSchwinger2Rel_W_spin1
        (Set.mem_univ _) (contDiff_W_spin1.of_le (by simp)).contDiffAt]
      exact ⟨spinPhiInv y, Set.mem_univ _, rfl⟩
    rw [partial2_hatLambda2 isOpen_univ convex_univ hW2 hhess hpre 0 0, hinv_eq]
    rcases hy with ⟨hp, hm, hz, _⟩
    simp only [spinPhiInv, SetLike.val_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, spinV2Inv, Real.log_div (mul_pos hp hm).ne' (pow_pos hz 2).ne',
      Real.log_mul hp.ne' hm.ne', Real.log_pow]
    push_cast; ring
  · have hinv_eq : invHatGrad W_spin1 Set.univ y = spinPhiInv y := by
      conv_lhs => rw [← spinPhiInv_right_inv hy]
      exact hinv_grad (spinPhiInv y) (Set.mem_univ _)
    have hpre : alphaOfBeta y ∈ paramGrad W_spin1 '' Set.univ := by
      rw [← spinPhiInv_right_inv hy, alphaOfBeta_paramHatGrad hasSchwinger2Rel_W_spin1
        (Set.mem_univ _) (contDiff_W_spin1.of_le (by simp)).contDiffAt]
      exact ⟨spinPhiInv y, Set.mem_univ _, rfl⟩
    rw [partial2_Lambda2Int isOpen_univ convex_univ hW2 hhess hpre
      (symMat1_posDef_of_pos hy.2.2.2) 0 0, hinv_eq, matrix1_inv_apply hy.2.2.2.ne']
    rcases hy with ⟨hp, hm, hz, _⟩
    simp only [spinPhiInv, SetLike.val_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, spinV2Inv, Real.log_div (mul_pos hp hm).ne' (pow_pos hz 2).ne',
      Real.log_mul hp.ne' hm.ne', Real.log_pow]
    push_cast; ring

private lemma spinP_hasDerivAt_v1 (y : ParamSpace 1) :
    HasDerivAt (fun t : ℝ ↦ spinPPlus (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
      (y.1 0 + 1 / 2) 0 ∧
    HasDerivAt (fun t : ℝ ↦ spinPMinus (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
      (y.1 0 - 1 / 2) 0 ∧
    HasDerivAt (fun t : ℝ ↦ spinPZero (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
      (-2 * y.1 0) 0 := by
  have hx : HasDerivAt (fun t : ℝ ↦ y.1 0 + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (y.1 0)
  have hx2 : HasDerivAt (fun t : ℝ ↦ (y.1 0 + t) ^ 2) (2 * y.1 0) 0 := by
    simpa using hx.fun_pow 2
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun t : ℝ ↦ spinPPlus (y + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
        fun t : ℝ ↦ ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 +
          (y.1 0 + t) ^ 2 + (y.1 0 + t)) / 2 :=
      funext fun t ↦ by simp [spinPPlus]
    rw [heq]
    exact ((((hasDerivAt_const 0 ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)).fun_add
      hx2).fun_add hx).div_const 2).congr_deriv (by ring)
  · have heq : (fun t : ℝ ↦ spinPMinus (y + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
        fun t : ℝ ↦ ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 +
          (y.1 0 + t) ^ 2 - (y.1 0 + t)) / 2 :=
      funext fun t ↦ by simp [spinPMinus]
    rw [heq]
    exact ((((hasDerivAt_const 0 ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)).fun_add
      hx2).fun_sub hx).div_const 2).congr_deriv (by ring)
  · have heq : (fun t : ℝ ↦ spinPZero (y + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
        fun t : ℝ ↦ 1 - (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 - (y.1 0 + t) ^ 2 :=
      funext fun t ↦ by simp [spinPZero]
    rw [heq]
    exact (((hasDerivAt_const 0 (1 : ℝ)).fun_sub
      (hasDerivAt_const 0 ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0))).fun_sub
      hx2).congr_deriv (by ring)

/-- **Refutation of Eq. (32) at `V₁ ≠ 0`**: for the genuine smooth, even, strictly convex spin-1
model `W_spin1` satisfying `HasSchwinger2Rel`, Eq. (32) fails at `z₀ = (log 2, 0)`
(`G₁ = 3/7`, `G₂ = 26/49`, `G₃ = -114/343`), where
`∂₂ ∂₁² \hat{\Lambda}₂(y₀) = -2423/128 ≠ -10577/1352 = 2 ∂₂² \Lambda₂^{int}(y₀)`. -/
theorem eq32_false_at_nonzero_v1 :
    let z₀ : ParamSpace 1 := (WithLp.toLp 2 (fun _ ↦ Real.log 2), (0 : SymMat 1))
    let y₀ := paramHatGrad W_spin1 z₀
    paramG1 W_spin1 z₀ 0 = 3 / 7 ∧ paramG2 W_spin1 z₀ 0 0 = 26 / 49 ∧
      paramG3 W_spin1 z₀ 0 0 0 = -114 / 343 ∧
      partial2 (partial1 (partial1 (hatLambda2 W_spin1 Set.univ) 0) 0) 0 0 y₀ = -2423 / 128 ∧
      2 * partial2 (partial2 (Lambda2Int W_spin1 Set.univ) 0 0) 0 0 y₀ = -10577 / 1352 ∧
      partial2 (partial1 (partial1 (hatLambda2 W_spin1 Set.univ) 0) 0) 0 0 y₀ ≠
        2 * partial2 (partial2 (Lambda2Int W_spin1 Set.univ) 0 0) 0 0 y₀ := by
  let z₀ : ParamSpace 1 := (WithLp.toLp 2 (fun _ ↦ Real.log 2), (0 : SymMat 1))
  let y₀ := paramHatGrad W_spin1 z₀
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log two_pos
  have ha0 : Real.exp (spinL1 z₀) = 2 := by simp [spinL1_apply, z₀, hexp2]
  have hb0 : Real.exp (spinL2 z₀) = 1 / 2 := by
    simp [spinL2_apply, z₀, Real.exp_neg, hexp2]
  have hZ0 : spinZ z₀ = 7 / 2 := by rw [spinZ, ha0, hb0]; norm_num
  have hg1 : paramG1 W_spin1 z₀ 0 = 3 / 7 := by
    rw [paramG1_def, partial1_W_spin1, ha0, hb0, hZ0]; norm_num
  have hg2 : paramG2 W_spin1 z₀ 0 0 = 26 / 49 := by
    rw [paramG2_W_spin1, ha0, hb0, hZ0]; norm_num
  have hg3 : paramG3 W_spin1 z₀ 0 0 0 = -114 / 343 := by
    have hW_g2_diff : DifferentiableAt ℝ (fun w ↦ paramG2 W_spin1 w 0 0) z₀ :=
      ((contDiffOn_paramG2 isOpen_univ (m := 1) (contDiff_W_spin1.contDiffOn.of_le (by simp))
        0 0).contDiffAt univ_mem).differentiableAt one_ne_zero
    have ha_t : HasDerivAt (fun t : ℝ ↦ Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), 0))))
        2 0 := by
      have heq : (fun t : ℝ ↦ Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))) =
          fun t ↦ 2 * Real.exp t := by
        funext t; simp [spinL1_apply, z₀, Real.exp_add, hexp2]
      rw [heq]; simpa using (Real.hasDerivAt_exp 0).const_mul 2
    have hb_t : HasDerivAt (fun t : ℝ ↦ Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), 0))))
        (-(1 / 2 : ℝ)) 0 := by
      have heq : (fun t : ℝ ↦ Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))) =
          fun t ↦ (1 / 2 : ℝ) * Real.exp (-t) := by
        funext t
        simp [spinL2_apply, z₀, sub_eq_add_neg, Real.exp_add, Real.exp_neg, hexp2]; ring
      rw [heq]
      simpa using ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0)).const_mul (1 / 2 : ℝ)
    have hZ_t : HasDerivAt (fun t : ℝ ↦ spinZ (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        (3 / 2 : ℝ) 0 := by
      have heq : (fun t : ℝ ↦ spinZ (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
          fun t : ℝ ↦ 1 + Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) +
            Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) := rfl
      rw [heq]
      exact (((hasDerivAt_const 0 (1 : ℝ)).fun_add ha_t).fun_add hb_t).congr_deriv (by norm_num)
    have hnum_t : HasDerivAt (fun t : ℝ ↦
        Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) +
        Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) +
        4 * Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) *
          Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))) (3 / 2 : ℝ) 0 := by
      have hm := (ha_t.const_mul 4).fun_mul hb_t
      exact ((ha_t.fun_add hb_t).fun_add hm).congr_deriv
        (by simp only [zero_smul, add_zero, ha0, hb0]; norm_num)
    have hD := hnum_t.fun_div (hZ_t.fun_pow 2) (by simp only [zero_smul, add_zero, hZ0]; norm_num)
    have hD' : HasDerivAt (fun t : ℝ ↦ paramG2 W_spin1
        (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))) 0 0) (-114 / 343) 0 := by
      have heq : (fun t : ℝ ↦ paramG2 W_spin1
          (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))) 0 0) =
          fun t : ℝ ↦ (Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) +
            Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) +
            4 * Real.exp (spinL1 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) *
              Real.exp (spinL2 (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))) /
            spinZ (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))) ^ 2 :=
        funext fun t ↦ paramG2_W_spin1 _
      rw [heq]
      exact hD.congr_deriv (by simp only [zero_smul, add_zero, ha0, hb0, hZ0]; norm_num)
    rw [paramG3_def, partial1_def]
    exact partial_eq_of_hasDerivAt hW_g2_diff hD'
  have hy₀_fst : y₀.1 0 = 3 / 7 := by rw [← hg1]; exact paramHatGrad_fst_apply W_spin1 z₀ 0
  have hy₀_snd : (y₀.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 26 / 49 := by
    rw [← hg2]; exact paramHatGrad_snd_apply (contDiff_W_spin1.of_le (by simp)).contDiffAt 0 0
  have hy₀_mem : y₀ ∈ spinInvDomain := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [spinPPlus, spinPMinus, spinPZero, hy₀_fst, hy₀_snd] <;>
      norm_num
  have hp0 : spinPPlus y₀ = 4 / 7 := by simp [spinPPlus, hy₀_fst, hy₀_snd]; norm_num
  have hm0 : spinPMinus y₀ = 1 / 7 := by simp [spinPMinus, hy₀_fst, hy₀_snd]; norm_num
  have hz0 : spinPZero y₀ = 2 / 7 := by simp [spinPZero, hy₀_fst, hy₀_snd]; norm_num
  have hW4 : ContDiffOn ℝ 4 W_spin1 Set.univ := contDiff_W_spin1.contDiffOn.of_le (by simp)
  have hhess : ∀ z ∈ (Set.univ : Set (ParamSpace 1)),
      ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W_spin1 y h) z h :=
    fun z _ h hh ↦ fderiv_snd_W_spin1_pos z h hh
  have himg_open : IsOpen (paramHatGrad W_spin1 '' Set.univ) :=
    (paramHatGrad_diffeo isOpen_univ convex_univ (n := 3) (by norm_num) hW4 hhess
      hasSchwinger2Rel_W_spin1).2.1
  have hhat_sm : ContDiffOn ℝ 4 (hatLambda2 W_spin1 Set.univ) (paramHatGrad W_spin1 '' Set.univ) :=
    contDiffOn_hatLambda2_paramHatGrad isOpen_univ convex_univ (n := 3) (by norm_num)
      (by simpa using hW4) hhess hasSchwinger2Rel_W_spin1
  obtain ⟨hev1, hev2⟩ := spinInv_partial2_eventuallyEq hy₀_mem
  let logExpr : ParamSpace 1 → ℝ := fun y ↦ -(1 / 2 : ℝ) *
    (Real.log (spinPPlus y) + Real.log (spinPMinus y) - 2 * Real.log (spinPZero y))
  let d1LogExpr : ParamSpace 1 → ℝ := fun y ↦ -(1 / 2 : ℝ) *
    ((y.1 0 + 1 / 2) / spinPPlus y + (y.1 0 - 1 / 2) / spinPMinus y + 4 * y.1 0 / spinPZero y)
  have hlog_eq : ∀ y ∈ spinInvDomain, partial2 (hatLambda2 W_spin1 Set.univ) 0 0 y = logExpr y :=
    fun y hy ↦ (spinInv_partial2_eventuallyEq hy).1.eq_of_nhds
  have hp1_eq : partial1 (partial2 (hatLambda2 W_spin1 Set.univ) 0 0) 0 =ᶠ[𝓝 y₀] d1LogExpr := by
    filter_upwards [isOpen_spinInvDomain.mem_nhds hy₀_mem] with y hy
    have hev : partial2 (hatLambda2 W_spin1 Set.univ) 0 0 =ᶠ[𝓝 y] logExpr :=
      Filter.eventually_of_mem (isOpen_spinInvDomain.mem_nhds hy) hlog_eq
    have hdiff_log : DifferentiableAt ℝ logExpr y :=
      (((contDiffOn_partial2 himg_open hhat_sm 0 0).contDiffAt (himg_open.mem_nhds
        ⟨spinPhiInv y, Set.mem_univ _, spinPhiInv_right_inv hy⟩)).differentiableAt
        (by norm_num)).congr_of_eventuallyEq hev.symm
    obtain ⟨hp_d, hm_d, hz_d⟩ := spinP_hasDerivAt_v1 y; rcases hy with ⟨hp, hm, hz, _⟩
    have hL : HasDerivAt (fun t : ℝ ↦ logExpr (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        (d1LogExpr y) 0 := by
      have hlp := (Real.hasDerivAt_log (by simpa using hp.ne')).comp 0 hp_d
      have hlm := (Real.hasDerivAt_log (by simpa using hm.ne')).comp 0 hm_d
      have hlz := (Real.hasDerivAt_log (by simpa using hz.ne')).comp 0 hz_d
      refine (((hlp.fun_add hlm).fun_sub (hlz.const_mul 2)).const_mul
        (-(1 / 2 : ℝ))).congr_deriv ?_
      dsimp only [d1LogExpr]
      simp only [zero_smul, add_zero, div_eq_inv_mul]
      ring
    rw [partial1_congr_of_eventuallyEq hev 0, partial1_def]
    exact partial_eq_of_hasDerivAt hdiff_log hL
  have hlhs : partial2 (partial1 (partial1 (hatLambda2 W_spin1 Set.univ) 0) 0) 0 0 y₀ =
      -2423 / 128 := by
    rw [partial2_partial1_partial1_comm' himg_open (hhat_sm.of_le (by norm_num))
      ⟨z₀, Set.mem_univ _, rfl⟩ 0 0 0 0, partial1_congr_of_eventuallyEq hp1_eq 0, partial1_def]
    have hd1_diff : DifferentiableAt ℝ d1LogExpr y₀ :=
      (((contDiffOn_partial1 himg_open (m := 1)
        (contDiffOn_partial2 himg_open (m := 2) (hhat_sm.of_le (by norm_num)) 0 0) 0).contDiffAt
        (himg_open.mem_nhds ⟨z₀, Set.mem_univ _, rfl⟩)).differentiableAt
        one_ne_zero).congr_of_eventuallyEq hp1_eq.symm
    obtain ⟨hp_d, hm_d, hz_d⟩ := spinP_hasDerivAt_v1 y₀
    have hx_t : HasDerivAt (fun t : ℝ ↦ (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y₀.1 0)
    have ht1 := (hx_t.add_const (1 / 2 : ℝ)).fun_div hp_d (by simp [hp0])
    have ht2 := (hx_t.sub_const (1 / 2 : ℝ)).fun_div hm_d (by simp [hm0])
    have ht3 := (hx_t.const_mul 4).fun_div hz_d (by simp [hz0])
    have hd : HasDerivAt (fun t : ℝ ↦ d1LogExpr (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        (-2423 / 128) 0 := by
      have heq : (fun t : ℝ ↦ d1LogExpr (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
          fun t : ℝ ↦ -(1 / 2 : ℝ) *
            (((y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 + 1 / 2) /
                spinPPlus (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))) +
              ((y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 - 1 / 2) /
                spinPMinus (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))) +
              4 * (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 /
                spinPZero (y₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) := rfl
      rw [heq]
      exact (((ht1.fun_add ht2).fun_add ht3).const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by simp only [zero_smul, add_zero, hp0, hm0, hz0, hy₀_fst]; norm_num)
    exact partial_eq_of_hasDerivAt hd1_diff hd
  have hrhs : 2 * partial2 (partial2 (Lambda2Int W_spin1 Set.univ) 0 0) 0 0 y₀ =
      -10577 / 1352 := by
    let expr2 : ParamSpace 1 → ℝ := fun y ↦ logExpr y -
      (1 / 2 : ℝ) * ((y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹
    have hop_int : IsOpen {y : ParamSpace 1 | alphaOfBeta y ∈ paramGrad W_spin1 '' Set.univ ∧
        (y.2 : Matrix (Fin 1) (Fin 1) ℝ).PosDef} :=
      ((paramGrad_diffeo isOpen_univ convex_univ (n := 1) le_rfl
        (contDiff_W_spin1.contDiffOn.of_le (by simp)) hhess).2.1.preimage
        (contDiff_alphaOfBeta (r := 0)).continuous).inter
        ((TauCeti.isOpen_posDefMatrix 1).preimage continuous_snd)
    have hy₀_int : alphaOfBeta y₀ ∈ paramGrad W_spin1 '' Set.univ ∧
        (y₀.2 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
      refine ⟨?_, symMat1_posDef_of_pos hy₀_mem.2.2.2⟩
      rw [alphaOfBeta_paramHatGrad hasSchwinger2Rel_W_spin1 (Set.mem_univ _)
        (contDiff_W_spin1.of_le (by simp)).contDiffAt]
      exact ⟨z₀, Set.mem_univ _, rfl⟩
    have hexpr2_diff : DifferentiableAt ℝ expr2 y₀ :=
      (((contDiffOn_partial2 hop_int (m := 1) (contDiffOn_Lambda2Int isOpen_univ convex_univ
        (n := 1) (by norm_num) (contDiff_W_spin1.contDiffOn.of_le (by norm_num)) hhess) 0
        0).contDiffAt (hop_int.mem_nhds hy₀_int)).differentiableAt
        one_ne_zero).congr_of_eventuallyEq hev2.symm
    have hw_t : HasDerivAt (fun t : ℝ ↦ ((y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0) 1 0 := by
      have heq : (fun t : ℝ ↦ ((y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
          Matrix (Fin 1) (Fin 1) ℝ) 0 0) =
          fun t : ℝ ↦ (y₀.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 + t :=
        funext (add_smul_symBasis_snd y₀)
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add ((y₀.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
    have hp_w : HasDerivAt (fun t : ℝ ↦
        spinPPlus (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) (1 / 2) 0 := by
      have heq : (fun t : ℝ ↦ spinPPlus (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ (((y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
            Matrix (Fin 1) (Fin 1) ℝ) 0 0 + (y₀.1 0) ^ 2 + y₀.1 0) / 2 :=
        funext fun t ↦ by simp [spinPPlus]
      rw [heq]
      exact (((hw_t.add_const ((y₀.1 0) ^ 2)).add_const (y₀.1 0)).div_const 2).congr_deriv
        (by ring)
    have hm_w : HasDerivAt (fun t : ℝ ↦
        spinPMinus (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) (1 / 2) 0 := by
      have heq : (fun t : ℝ ↦ spinPMinus (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ (((y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
            Matrix (Fin 1) (Fin 1) ℝ) 0 0 + (y₀.1 0) ^ 2 - y₀.1 0) / 2 :=
        funext fun t ↦ by simp [spinPMinus]
      rw [heq]
      exact (((hw_t.add_const ((y₀.1 0) ^ 2)).sub_const (y₀.1 0)).div_const 2).congr_deriv
        (by ring)
    have hz_w : HasDerivAt (fun t : ℝ ↦
        spinPZero (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) (-1) 0 := by
      have heq : (fun t : ℝ ↦ spinPZero (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ 1 - ((y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
            Matrix (Fin 1) (Fin 1) ℝ) 0 0 - (y₀.1 0) ^ 2 :=
        funext fun t ↦ by simp [spinPZero]
      rw [heq]
      exact (((hasDerivAt_const 0 (1 : ℝ)).fun_sub hw_t).sub_const ((y₀.1 0) ^ 2)).congr_deriv
        (by ring)
    have hlp_w := (Real.hasDerivAt_log (by simp [hp0] :
      spinPPlus (y₀ + (0 : ℝ) • ((0 : FieldSpace 1), symBasisMat 0 0)) ≠ 0)).comp 0 hp_w
    have hlm_w := (Real.hasDerivAt_log (by simp [hm0] :
      spinPMinus (y₀ + (0 : ℝ) • ((0 : FieldSpace 1), symBasisMat 0 0)) ≠ 0)).comp 0 hm_w
    have hlz_w := (Real.hasDerivAt_log (by simp [hz0] :
      spinPZero (y₀ + (0 : ℝ) • ((0 : FieldSpace 1), symBasisMat 0 0)) ≠ 0)).comp 0 hz_w
    have hlog_w := (((hlp_w.fun_add hlm_w).fun_sub (hlz_w.const_mul 2)).const_mul (-(1 / 2 : ℝ)))
    have hinv_w := (hw_t.fun_inv (by simp [hy₀_snd])).const_mul (1 / 2 : ℝ)
    have hcomb : HasDerivAt (fun t : ℝ ↦ expr2 (y₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)))
        (-10577 / 2704) 0 :=
      (hlog_w.fun_sub hinv_w).congr_deriv
        (by simp only [zero_smul, add_zero, hp0, hm0, hz0, hy₀_snd]; norm_num)
    rw [partial2_congr_of_eventuallyEq hev2 0 0, partial2_def,
      partial_eq_of_hasDerivAt hexpr2_diff hcomb]
    norm_num
  refine ⟨hg1, hg2, hg3, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end Spin1Model

/-! ### 2. Eq. (2) Sign Error (`exp(-S)` Divergence and Eq. (5) Violation) -/

section Eq2SignError

private lemma volume_fieldSpace1_univ_eq_top :
    (volume : Measure (FieldSpace 1)) Set.univ = ⊤ := by
  by_contra hlt
  have hfin : (volume : Measure (FieldSpace 1)) Set.univ < ⊤ := lt_top_iff_ne_top.mpr hlt
  have hpos : 0 < (volume : Measure (FieldSpace 1)) (Metric.ball (0 : FieldSpace 1) 1) :=
    Metric.measure_ball_pos volume 0 one_pos
  have hle : ∀ r : ℝ, 1 ≤ r →
      ENNReal.ofReal r * (volume : Measure (FieldSpace 1)) (Metric.ball (0 : FieldSpace 1) 1) ≤
        (volume : Measure (FieldSpace 1)) Set.univ := fun r hr ↦ by
    have hsm : (volume : Measure (FieldSpace 1)) (r • Metric.ball (0 : FieldSpace 1) 1) =
        ENNReal.ofReal (r ^ Module.finrank ℝ (FieldSpace 1)) *
          (volume : Measure (FieldSpace 1)) (Metric.ball (0 : FieldSpace 1) 1) :=
      Measure.addHaar_smul_of_nonneg volume (by linarith) (Metric.ball (0 : FieldSpace 1) 1)
    rw [finrank_euclideanSpace_fin, pow_one] at hsm
    exact hsm.symm.le.trans (measure_mono (Set.subset_univ _))
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos.ne' hfin.ne
  have hn_le : (n : ENNReal) ≤ ENNReal.ofReal (max (n : ℝ) 1) := by
    rw [← ENNReal.ofReal_natCast n]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmul : (n : ENNReal) * volume (Metric.ball (0 : FieldSpace 1) 1) ≤ volume Set.univ :=
    (mul_le_mul_of_nonneg_right hn_le zero_le).trans
      (hle (max (n : ℝ) 1) (le_max_right _ _))
  exact absurd (hn.trans_le hmul) (lt_irrefl _)

/-- **Eq. (2) divergence (`Paper.tex:242`)**: at `((0, -1)) ∈ posDefNegDomain 1`, replacing
`exp(+S)` by `exp(-S)` makes the partition integral diverge. -/
theorem eq2_exp_neg_diverges :
    let V₂ : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
    ((0 : FieldSpace 1), V₂) ∈ posDefNegDomain 1 ∧
      ¬ Integrable (fun x : FieldSpace 1 ↦ Real.exp (-phi4Action 0 V₂ 0 x)) volume := by
  intro V₂
  refine ⟨?_, fun hint ↦ ?_⟩
  · simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg, V₂]
    exact Matrix.PosDef.one
  · have h1_int : Integrable (fun _ : FieldSpace 1 ↦ (1 : ℝ)) volume := by
      refine hint.mono' aestronglyMeasurable_const (Filter.Eventually.of_forall fun x ↦ ?_)
      have hact : -phi4Action 0 V₂ 0 x = (1 / 2 : ℝ) * (x 0) ^ 2 := by
        simp [phi4Action_def, phi4Quadratic_def, phi4Quartic_def, V₂]; ring
      rw [Real.norm_of_nonneg zero_le_one]
      exact Real.one_le_exp (by rw [hact]; positivity)
    rw [integrable_const_iff] at h1_int
    rcases h1_int with h0 | htop
    · norm_num at h0
    · exact htop.measure_univ_lt_top.ne volume_fieldSpace1_univ_eq_top

/-- **Eq. (2) sign violation of Eq. (5)**: for `Wneg(V₁, V₂) := ln ∫ exp(-S)`, at `V₂ = 1`,
`∂₂ Wneg = -1/2 ≠ +1/2 = (1/2) ∂₁² Wneg`. -/
theorem eq2_exp_neg_violates_eq5 :
    let Wneg : ParamSpace 1 → ℝ :=
      fun z ↦ Real.log (∫ x : FieldSpace 1, Real.exp (-phi4Action z.1 z.2 0 x))
    let V₂ : SymMat 1 := ⟨1, IsSelfAdjoint.one _⟩
    partial2 Wneg 0 0 (0, V₂) = -(1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * partial1 (partial1 Wneg 0) 0 (0, V₂) = (1 / 2 : ℝ) ∧
      partial2 Wneg 0 0 (0, V₂) ≠ (1 / 2 : ℝ) * partial1 (partial1 Wneg 0) 0 (0, V₂) := by
  let Wneg : ParamSpace 1 → ℝ :=
    fun z ↦ Real.log (∫ x : FieldSpace 1, Real.exp (-phi4Action z.1 z.2 0 x))
  let V₂ : SymMat 1 := ⟨1, IsSelfAdjoint.one _⟩
  let z₀ : ParamSpace 1 := (0, V₂)
  let Upos : Set (ParamSpace 1) := {w : ParamSpace 1 | 0 < (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0}
  let Wexpr : ParamSpace 1 → ℝ := fun w ↦
    Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) -
      (1 / 2 : ℝ) * Real.log ((w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) +
      (1 / 2 : ℝ) * ((w.1 0) ^ 2 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
  have hU_open : IsOpen Upos :=
    isOpen_lt continuous_const
      ((selfAdjoint.continuous_coe_apply (0 : Fin 1) 0).comp continuous_snd)
  have hz₀_mem : z₀ ∈ Upos := by simp [Upos, z₀, V₂]
  have hW_eq : ∀ w ∈ Upos, Wneg w = Wexpr w := fun w hw ↦ by
    have hpd : ((-w.1, -w.2) : ParamSpace 1) ∈ posDefNegDomain 1 := by
      simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg]
      exact symMat1_posDef_of_pos hw
    have hact : ∀ x : FieldSpace 1, -phi4Action w.1 w.2 0 x = phi4Action (-w.1) (-w.2) 0 x :=
      fun x ↦ by simp [phi4Action_def, phi4Quadratic_def, phi4Quartic_def]; ring
    have hW_fe : Wneg w = phi4FreeEnergy 1 0 (-w.1, -w.2) := by
      simp only [Wneg, phi4FreeEnergy_def, phi4Partition_def, one_mul]
      congr 1; exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun x ↦ congrArg Real.exp (hact x))
    rw [hW_fe, phi4FreeEnergy_gaussian one_pos hpd]
    have hdet : (-((-w.2 : SymMat 1) : Matrix (Fin 1) (Fin 1) ℝ)).det =
        (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by simp
    have hinv : (-((-w.2 : SymMat 1) : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0 =
        ((w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)⁻¹ := by simp [matrix1_inv_apply hw.ne']
    have hquad : ⟪-w.1, (-((-w.2 : SymMat 1) : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin
        (-w.1)⟫ = (w.1 0) ^ 2 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
      rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, Matrix.toEuclideanCLM_apply_apply,
        PiLp.neg_apply, hinv]
      ring
    rw [hdet, hquad]; simp [Wexpr]
  have hev : Wneg =ᶠ[𝓝 z₀] Wexpr := Filter.eventually_of_mem (hU_open.mem_nhds hz₀_mem) hW_eq
  have hdiff_expr : ∀ w ∈ Upos, DifferentiableAt ℝ Wexpr w := fun w hw ↦ by
    have h1 : DifferentiableAt ℝ (fun u : ParamSpace 1 ↦ u.1 0) w := differentiable_coord1 0 w
    have h2 : DifferentiableAt ℝ (fun u : ParamSpace 1 ↦
        (u.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) w := differentiable_coord2 0 0 w
    have hne : (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := hw.ne'
    exact ((differentiableAt_const _).fun_sub ((h2.log hne).const_mul _)).fun_add
      ((diffAt_div_param (h1.fun_pow 2) h2 hne).const_mul _)
  have hp2 : partial2 Wneg 0 0 z₀ = -(1 / 2 : ℝ) := by
    have hw : HasDerivAt (fun t : ℝ ↦
        ((z₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
        1 0 := by
      have heq : (fun t : ℝ ↦ ((z₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
          Matrix (Fin 1) (Fin 1) ℝ) 0 0) = fun t : ℝ ↦ (1 : ℝ) + t :=
        funext fun t ↦ by rw [add_smul_symBasis_snd]; simp [z₀, V₂]
      rw [heq]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
    have hD : HasDerivAt (fun t : ℝ ↦ Wexpr (z₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)))
        (-(1 / 2 : ℝ)) 0 := by
      have heq : (fun t : ℝ ↦ Wexpr (z₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) -
            (1 / 2 : ℝ) * Real.log (((z₀ + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
              Matrix (Fin 1) (Fin 1) ℝ) 0 0) + (0 : ℝ) :=
        funext fun t ↦ by simp [Wexpr, z₀]
      rw [heq]
      have hlogw : HasDerivAt (fun t : ℝ ↦ Real.log (((z₀ + t • ((0 : FieldSpace 1),
          symBasisMat 0 0)).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)) (1 / 1) 0 := by
        simpa [z₀, V₂] using hw.log (by simp [z₀, V₂])
      exact (((hasDerivAt_const 0 (Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)))).fun_sub
        (hlogw.const_mul (1 / 2 : ℝ))).fun_add (hasDerivAt_const 0 (0 : ℝ))).congr_deriv
        (by norm_num)
    rw [partial2_congr_of_eventuallyEq hev 0 0, partial2_def]
    exact partial_eq_of_hasDerivAt (hdiff_expr z₀ hz₀_mem) hD
  have hp1_eq : partial1 Wneg 0 =ᶠ[𝓝 z₀]
      fun w ↦ w.1 0 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    filter_upwards [hU_open.mem_nhds hz₀_mem] with w hw
    have hx : HasDerivAt (fun t : ℝ ↦ (w + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (w.1 0)
    have hD : HasDerivAt (fun t : ℝ ↦ Wexpr (w + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        (w.1 0 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) 0 := by
      have heq : (fun t : ℝ ↦ Wexpr (w + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
          fun t : ℝ ↦ Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) -
            (1 / 2 : ℝ) * Real.log ((w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) +
            (1 / 2 : ℝ) * ((w + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 ^ 2 /
              (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) :=
        funext fun t ↦ by simp [Wexpr]
      rw [heq]
      exact ((hasDerivAt_const 0 (Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) -
        (1 / 2 : ℝ) * Real.log ((w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0))).fun_add
        (((hx.fun_pow 2).div_const ((w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)).const_mul
          (1 / 2 : ℝ))).congr_deriv (by simp only [zero_smul, add_zero]; ring)
    rw [partial1_congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hw) hW_eq) 0,
      partial1_def]
    exact partial_eq_of_hasDerivAt (hdiff_expr w hw) hD
  have hp11 : (1 / 2 : ℝ) * partial1 (partial1 Wneg 0) 0 z₀ = (1 / 2 : ℝ) := by
    have h1d : DifferentiableAt ℝ (fun w : ParamSpace 1 ↦ w.1 0) z₀ := differentiable_coord1 0 z₀
    have h2d : DifferentiableAt ℝ (fun w : ParamSpace 1 ↦
        (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) z₀ := differentiable_coord2 0 0 z₀
    have hne : (z₀.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by simp [z₀, V₂]
    have hdiff_q : DifferentiableAt ℝ
        (fun w : ParamSpace 1 ↦ w.1 0 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) z₀ :=
      diffAt_div_param h1d h2d hne
    have hD : HasDerivAt (fun t : ℝ ↦
        (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 /
        ((z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) 1 0 := by
      have heq : (fun t : ℝ ↦ (z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 /
          ((z₀ + t • (eVec (0 : Fin 1), (0 : SymMat 1))).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) =
          fun t : ℝ ↦ t := funext fun t ↦ by simp [z₀, V₂]
      rw [heq]; exact hasDerivAt_id 0
    rw [partial1_congr_of_eventuallyEq hp1_eq 0, partial1_def,
      partial_eq_of_hasDerivAt hdiff_q hD]
    norm_num
  refine ⟨hp2, hp11, ?_⟩
  rw [hp2, hp11]; norm_num

end Eq2SignError

/-! ### 3. Algebraic & Index Discrepancies (Prose L510, Eqs. 25–30, Eq. 47) -/

section AlgebraicDiscrepancies

/-- **Prose L510 discrepancy**: in the Gaussian model at `p = 1, z = (1, -1) ∈ posDefNegDomain 1`,
`∂₂ W = (1/2) (G₂ + G₁²) = 1 ≠ 3/2 = (1/2) G₂ + G₁²`. -/
theorem prose_l510_alpha2_discrepancy :
    let W := phi4FreeEnergy 1 (0 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)
    let z : ParamSpace 1 := (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), -(⟨1, IsSelfAdjoint.one _⟩))
    z ∈ posDefNegDomain 1 ∧ partial2 W 0 0 z = 1 ∧
      (1 / 2 : ℝ) * paramG2 W z 0 0 + paramG1 W z 0 * paramG1 W z 0 = (3 / 2 : ℝ) ∧
      partial2 W 0 0 z ≠ (1 / 2 : ℝ) * paramG2 W z 0 0 + paramG1 W z 0 * paramG1 W z 0 := by
  let W := phi4FreeEnergy 1 (0 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)
  let z : ParamSpace 1 := (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), -(⟨1, IsSelfAdjoint.one _⟩))
  have hz : z ∈ posDefNegDomain 1 := by
    simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg, z]
    exact Matrix.PosDef.one
  have hinv : (-(z.2 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp [z]
  have hg1 : paramG1 W z 0 = 1 := by
    rw [paramG1_def, partial1_phi4FreeEnergy_gaussian one_pos hz 0, hinv]; simp [z]
  have hg2 : paramG2 W z 0 0 = 1 := by
    rw [paramG2_def, partial1_partial1_phi4FreeEnergy_gaussian one_pos hz 0 0, hinv]; simp
  have hsch : partial2 W 0 0 z = 1 := by
    rw [(HasSchwinger2Rel_iff W (posDefNegDomain 1)).mp
      (hasSchwinger2Rel_phi4FreeEnergy one_pos isRepulsive4Tensor_zero) z hz 0 0, hg1, hg2]
    norm_num
  have hprose : (1 / 2 : ℝ) * paramG2 W z 0 0 + paramG1 W z 0 * paramG1 W z 0 = (3 / 2 : ℝ) := by
    rw [hg1, hg2]; norm_num
  refine ⟨hz, hsch, hprose, ?_⟩; rw [hsch, hprose]; norm_num

/-- **Eqs. (25)–(30) discrepancy (missing `+ V₂`)**: in the Gaussian model (`p = 1, N = 1, V₄ = 0`)
at `y = (0, 1) ∈ hatDomain W U`, `∂₁² \hat{\Lambda}₂ = 0 ≠ -1 = effMass2`. -/
theorem eqs25_30_missing_v2_discrepancy :
    let W := phi4FreeEnergy 1 (0 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ)
    let U := posDefNegDomain 1
    let y : ParamSpace 1 := (0, ⟨1, IsSelfAdjoint.one _⟩)
    y ∈ hatDomain W U ∧ partial1 (partial1 (hatLambda2 W U) 0) 0 y = 0 ∧
      effMass2 W U y 0 0 = -1 ∧
      partial1 (partial1 (hatLambda2 W U) 0) 0 y ≠ effMass2 W U y 0 0 := by
  let G₂ : SymMat 1 := ⟨1, IsSelfAdjoint.one _⟩
  have hpd : (G₂ : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by simpa [G₂] using Matrix.PosDef.one
  have hp11 : partial1 (partial1 (hatLambda2 (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0) 0
      (0, G₂) = 0 := partial1_partial1_hatLambda2_gaussian one_pos 0 G₂ hpd 0 0
  have heff : effMass2 (phi4FreeEnergy 1 0) (posDefNegDomain 1) (0, G₂) 0 0 = -1 := by
    rw [effMass2_gaussian one_pos 0 G₂ hpd 0 0]; simp [G₂]
  refine ⟨?_, hp11, heff, ?_⟩
  · rw [hatDomain_def]; exact (paramHatGrad_gaussian_surj one_pos 0 G₂ hpd).1
  · rw [hp11, heff]; norm_num

/-- **Eq. (47) repeated-index typo (`Paper.tex:967`)**: with printed repeated indices
`G₂^{ef} G₂^{ef}` instead of `G₂^{ef} G₂^{gh}`, at `p = 2` and `V₄ = -1`,
`(1/8) ∂₂^{00} ∂₂^{00} (∑ V₄^{efgh} G₂^{ef} G₂^{ef}) = -1 ≠ -1/4 = (1/4) V₄^{0000}`. -/
theorem eq47_repeated_index_typo_discrepancy :
    let V₄ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ -1
    let y : ParamSpace 2 := (0, ⟨1, IsSelfAdjoint.one _⟩)
    let F : ParamSpace 2 → ℝ := fun w ↦ ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
      V₄ e f g h * (w.2 : Matrix (Fin 2) (Fin 2) ℝ) e f *
        (w.2 : Matrix (Fin 2) (Fin 2) ℝ) e f
    IsSymm4Tensor V₄ ∧ IsRepulsive4Tensor V₄ ∧
      (1 / 8 : ℝ) * partial2 (partial2 F 0 0) 0 0 y = -1 ∧
      (1 / 4 : ℝ) * V₄ 0 0 0 0 = -(1 / 4 : ℝ) ∧
      (1 / 8 : ℝ) * partial2 (partial2 F 0 0) 0 0 y ≠ (1 / 4 : ℝ) * V₄ 0 0 0 0 := by
  let V₄ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ _ ↦ -1
  let y : ParamSpace 2 := (0, ⟨1, IsSelfAdjoint.one _⟩)
  let F : ParamSpace 2 → ℝ := fun w ↦ ∑ e : Fin 2, ∑ f : Fin 2, ∑ g : Fin 2, ∑ h : Fin 2,
    V₄ e f g h * (w.2 : Matrix (Fin 2) (Fin 2) ℝ) e f * (w.2 : Matrix (Fin 2) (Fin 2) ℝ) e f
  have hsymm : IsSymm4Tensor V₄ := by rw [IsSymm4Tensor_def]; intro _ _; rfl
  have hrep : IsRepulsive4Tensor V₄ := by
    rw [IsRepulsive4Tensor_def]; intro x
    have hsum : (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        V₄ a b c d * x a * x b * x c * x d) = -(x 0 + x 1) ^ 4 := by
      simp [V₄, Fin.sum_univ_two]; ring
    rw [hsum]
    nlinarith [sq_nonneg ((x 0 + x 1) ^ 2),
      show (x 0 + x 1) ^ 4 = ((x 0 + x 1) ^ 2) ^ 2 by ring]
  have hp2_F : partial2 F 0 0 =
      fun w ↦ (-8 : ℝ) * (w.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    ext w
    have hF_eq : F = fun u ↦ (-4 : ℝ) *
        ((u.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
         (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 +
         (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 +
         (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (u.2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) := by
      ext u; simp [F, V₄, Fin.sum_univ_two]; ring
    have hd (e f : Fin 2) : DifferentiableAt ℝ
        (fun u : ParamSpace 2 ↦ (u.2 : Matrix (Fin 2) (Fin 2) ℝ) e f) w :=
      differentiable_coord2 e f w
    have hd_sq (e f : Fin 2) : DifferentiableAt ℝ (fun u : ParamSpace 2 ↦
        (u.2 : Matrix (Fin 2) (Fin 2) ℝ) e f * (u.2 : Matrix (Fin 2) (Fin 2) ℝ) e f) w :=
      (hd e f).fun_mul (hd e f)
    rw [hF_eq, partial2_const_mul,
      partial2_add (((hd_sq 0 0).fun_add (hd_sq 0 1)).fun_add (hd_sq 1 0)) (hd_sq 1 1),
      partial2_add ((hd_sq 0 0).fun_add (hd_sq 0 1)) (hd_sq 1 0),
      partial2_add (hd_sq 0 0) (hd_sq 0 1),
      partial2_mul (hd 0 0) (hd 0 0), partial2_mul (hd 0 1) (hd 0 1),
      partial2_mul (hd 1 0) (hd 1 0), partial2_mul (hd 1 1) (hd 1 1)]
    simp [partial2_coord2]; ring
  have hlhs : (1 / 8 : ℝ) * partial2 (partial2 F 0 0) 0 0 y = -1 := by
    rw [hp2_F, partial2_const_mul, partial2_coord2]; norm_num
  have hrhs : (1 / 4 : ℝ) * V₄ 0 0 0 0 = -(1 / 4 : ℝ) := by norm_num [V₄]
  refine ⟨hsymm, hrep, hlhs, hrhs, ?_⟩; rw [hlhs, hrhs]; norm_num

/-- **Eq. (47) RHS symbol typo (`Paper.tex:968`)**: for `Ftrue(w) := ∑ V₄^{efgh} G₂^{ef} G₂^{gh}`
at `p = 1, V₄ = -1`, `(1/8) ∂₂² Ftrue = (1/4) V₄ = -1/4`, whereas the printed `(1/4) G₄` equals
`-4 ≠ -1/4` at `O(V₄)` (`G₀ = 2`) and `(3/8) ≠ 0` in the dressed `O(V₄²)` term (`G₀ = 1`). -/
theorem eq47_g4_rhs_typo_discrepancy :
    let V₄ : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ -1
    let y : ParamSpace 1 := (0, ⟨1, IsSelfAdjoint.one _⟩)
    let Ftrue : ParamSpace 1 → ℝ := fun w ↦ ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
      V₄ e f g h * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) e f *
        (w.2 : Matrix (Fin 1) (Fin 1) ℝ) g h
    let V₂Half : SymMat 1 := -(1 / 2 : ℝ) • ⟨1, IsSelfAdjoint.one _⟩
    let V₂One : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
    IsSymm4Tensor V₄ ∧ IsRepulsive4Tensor V₄ ∧
      ((0 : FieldSpace 1), V₂Half) ∈ posDefNegDomain 1 ∧
      (1 / 8 : ℝ) * partial2 (partial2 Ftrue 0 0) 0 0 y = (1 / 4 : ℝ) * V₄ 0 0 0 0 ∧
      (1 / 4 : ℝ) * deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy 5 1 V₄ (ε, w)) (0, V₂Half) 0 0 0 0) 0 = -4 ∧
      (1 / 4 : ℝ) * deriv (fun ε : ℝ ↦
          paramG4 (fun w ↦ phi4CoupledFreeEnergy 5 1 V₄ (ε, w)) (0, V₂Half) 0 0 0 0) 0 ≠
        (1 / 4 : ℝ) * V₄ 0 0 0 0 ∧
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        paramG4 (fun w ↦ phi4CoupledFreeEnergy 6 1 V₄ (ε, w)) (0, V₂One) 0 0 0 0 -
          dressedFirstOrderG4 6 1 V₄ V₂One ε 0 0 0 0) s) 0) = 3 / 8 := by
  let V₄ : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ -1
  let y : ParamSpace 1 := (0, ⟨1, IsSelfAdjoint.one _⟩)
  let Ftrue : ParamSpace 1 → ℝ := fun w ↦ ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
    V₄ e f g h * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) e f * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) g h
  let V₂Half : SymMat 1 := -(1 / 2 : ℝ) • ⟨1, IsSelfAdjoint.one _⟩
  let V₂One : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
  have hsymm : IsSymm4Tensor V₄ := by rw [IsSymm4Tensor_def]; intro _ _; rfl
  have hrep : IsRepulsive4Tensor V₄ := by
    rw [IsRepulsive4Tensor_def]; intro x
    simp only [V₄, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    nlinarith [sq_nonneg ((x 0) ^ 2), show (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 by ring]
  have hzHalf : ((0 : FieldSpace 1), V₂Half) ∈ posDefNegDomain 1 := by
    rw [mem_posDefNegDomain_iff]
    exact symMat1_posDef_of_pos (M := -V₂Half) (by simp [V₂Half])
  have hzOne : ((0 : FieldSpace 1), V₂One) ∈ posDefNegDomain 1 := by
    simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg, V₂One]
    exact Matrix.PosDef.one
  have hFtrue : Ftrue = fun w ↦
      -(w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    ext w
    simp [Ftrue, V₄]
  have hp2_true : partial2 Ftrue 0 0 = fun w ↦ (-2 : ℝ) * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    ext w
    rw [hFtrue, partial2_mul (differentiable_coord2 0 0 w).fun_neg (differentiable_coord2 0 0 w),
      partial2_neg, partial2_coord2]
    simp; ring
  have hlhs : (1 / 8 : ℝ) * partial2 (partial2 Ftrue 0 0) 0 0 y = (1 / 4 : ℝ) * V₄ 0 0 0 0 := by
    rw [hp2_true, partial2_const_mul, partial2_coord2]; norm_num [V₄]
  have hg4_1 : (1 / 4 : ℝ) * deriv (fun ε : ℝ ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy 5 1 V₄ (ε, w)) (0, V₂Half) 0 0 0 0) 0 = -4 := by
    rw [deriv_coupling_paramG4_zero (le_refl 5) one_pos hsymm hzHalf 0 0 0 0]
    have hinv : (-(V₂Half : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ 0 0 = 2 := by
      rw [matrix1_inv_apply (by simp [V₂Half])]
      simp [V₂Half]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    change (1 / 4 : ℝ) * (V₄ 0 0 0 0 * _ * _ * _ * _) = -4
    rw [hinv]; norm_num [V₄]
  have hg4_2 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
      paramG4 (fun w ↦ phi4CoupledFreeEnergy 6 1 V₄ (ε, w)) (0, V₂One) 0 0 0 0 -
        dressedFirstOrderG4 6 1 V₄ V₂One ε 0 0 0 0) s) 0) = 3 / 8 := by
    rw [half_deriv2_coupling_paramG4_dressed_eq (le_refl 6) one_pos hsymm hzOne 0 0 0 0]
    have hinv : (-(V₂One : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp [V₂One]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    change (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (_ + _ + _)) = 3 / 8
    rw [hinv, Matrix.one_apply_eq]; norm_num [V₄]
  refine ⟨hsymm, hrep, hzHalf, hlhs, hg4_1, ?_, hg4_2⟩
  rw [hg4_1]; norm_num [V₄]

end AlgebraicDiscrepancies

/-! ### 4. Diagram Discrepancies (`Fig. 1`, `Fig. 2`, `Fig. 5`) -/

section DiagramDiscrepancies

/-- **Fig. 1 row 2 tadpole coefficient discrepancy**: at `p = 1, k = 2, N = 1`, `V₄ = -1`,
`V₂ = -1`, `V₁ = 1`, `(1/2) d²/dε²|_{ε=0} W_k = 83/144` (coefficient `1/12`), whereas the `Fig. 1`
row 2 printed formula (coefficient `1/16`) equals `5/9`, differing by `1/48`. -/
theorem fig1_row2_tadpole_coeff_discrepancy :
    let V₄ : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ -1
    let z : ParamSpace 1 := (WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), -(⟨1, IsSelfAdjoint.one _⟩))
    let G₀ := (-(z.2 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹
    let μ := G₀.toEuclideanLin z.1
    let fig1Printed : ℝ :=
      (1 / 72 : ℝ) * ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
          ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * μ f * μ g * G₀ d h +
        (1 / 16 : ℝ) * ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
          ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ e * μ f * G₀ c g * G₀ d h +
        (1 / 16 : ℝ) * ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
          ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
            V₄ a b c d * V₄ e f g h * μ a * μ b * μ c * μ e * G₀ d f * G₀ g h +
        ((1 / 8 : ℝ) * ∑ a : Fin 1, ∑ e : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
            ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
              V₄ a b c d * V₄ e f g h * G₀ b c * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 8 : ℝ) * ∑ a : Fin 1, ∑ e : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
            ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
              V₄ a e c d * V₄ b f g h * G₀ c b * G₀ d f * G₀ g h * μ a * μ e +
          (1 / 12 : ℝ) * ∑ a : Fin 1, ∑ e : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
            ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
              V₄ a b c d * V₄ e f g h * G₀ b f * G₀ c g * G₀ d h * μ a * μ e) +
        ((1 / 16 : ℝ) * ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
            ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
              V₄ a b e f * G₀ e f * G₀ a c * G₀ b d * V₄ c d g h * G₀ g h +
          (1 / 48 : ℝ) * ∑ a : Fin 1, ∑ b : Fin 1, ∑ c : Fin 1, ∑ d : Fin 1,
            ∑ e : Fin 1, ∑ f : Fin 1, ∑ g : Fin 1, ∑ h : Fin 1,
              V₄ a b c d * G₀ a e * G₀ b f * G₀ c g * G₀ d h * V₄ e f g h)
    IsSymm4Tensor V₄ ∧ IsRepulsive4Tensor V₄ ∧ z ∈ posDefNegDomain 1 ∧
      (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        phi4CoupledFreeEnergy 2 1 V₄ (ε, z)) s) 0 = 83 / 144 ∧
      fig1Printed = 5 / 9 ∧
      (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        phi4CoupledFreeEnergy 2 1 V₄ (ε, z)) s) 0 - fig1Printed = 1 / 48 ∧
      (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
        phi4CoupledFreeEnergy 2 1 V₄ (ε, z)) s) 0 ≠ fig1Printed := by
  intro V₄ z G₀ μ fig1Printed
  have hsymm : IsSymm4Tensor V₄ := by rw [IsSymm4Tensor_def]; intro _ _; rfl
  have hrep : IsRepulsive4Tensor V₄ := by
    rw [IsRepulsive4Tensor_def]; intro x
    simp only [V₄, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    nlinarith [sq_nonneg ((x 0) ^ 2), show (x 0) ^ 4 = ((x 0) ^ 2) ^ 2 by ring]
  have hz : z ∈ posDefNegDomain 1 := by
    simp only [mem_posDefNegDomain_iff, NegMemClass.coe_neg, neg_neg, z]; exact Matrix.PosDef.one
  have hG₀ : G₀ = 1 := by simp [G₀, z]
  have hμ : μ 0 = 1 := by simp [μ, hG₀, z]
  have htrue_val : (1 / 2 : ℝ) * deriv (fun s : ℝ ↦ deriv (fun ε : ℝ ↦
      phi4CoupledFreeEnergy 2 1 V₄ (ε, z)) s) 0 = 83 / 144 := by
    rw [half_deriv2_coupling_phi4CoupledFreeEnergy_zero (p := 1) (k := 2) (le_refl 2)
      one_pos hsymm hz]
    have hG₀' : (-(z.2 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp [z]
    have hμ' : ((-(z.2 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹.toEuclideanLin z.1) 0 = 1 := by
      simp [z]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hμ', hG₀', Matrix.one_apply_eq]; norm_num [V₄]
  have hfig1_val : fig1Printed = 5 / 9 := by
    dsimp only [fig1Printed]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hG₀, Matrix.one_apply_eq, hμ]; norm_num [V₄]
  refine ⟨hsymm, hrep, hz, htrue_val, hfig1_val, ?_, ?_⟩
  · rw [htrue_val, hfig1_val]; norm_num
  · rw [htrue_val, hfig1_val]; norm_num

/-- **Fig. 2 Gaussian sign discrepancy**: at `p = 1, N = 1, V₂ = -1, g₁ = 1`,
`Λ₁(g₁) - (1/2 ln(2π) - 1/2 ln det(-V₂)) = -(1/2) ⟨g₁, G₀⁻¹ g₁⟩ = -1/2 ≠ +1/2`. -/
theorem fig2_gaussian_sign_discrepancy :
    let V₂ : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
    let g₁ : FieldSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let trivialTerm : ℝ := Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) -
      (1 / 2 : ℝ) * Real.log (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).det
    Lambda1 (phi4FieldFreeEnergy 1 V₂ 0) Set.univ g₁ - trivialTerm = -(1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * ⟪g₁, (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin g₁⟫ = (1 / 2 : ℝ) ∧
      Lambda1 (phi4FieldFreeEnergy 1 V₂ 0) Set.univ g₁ - trivialTerm ≠
        (1 / 2 : ℝ) * ⟪g₁, (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin g₁⟫ := by
  let V₂ : SymMat 1 := -(⟨1, IsSelfAdjoint.one _⟩ : SymMat 1)
  let g₁ : FieldSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hV₂ : (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by simpa [V₂] using Matrix.PosDef.one
  have hdet : (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).det = 1 := by simp [V₂]
  have hL1 := Lambda1_phi4FieldFreeEnergy_gaussian (p := 1) one_pos hV₂ g₁
  have hinner : ⟪g₁, (-(V₂ : Matrix (Fin 1) (Fin 1) ℝ)).toEuclideanLin g₁⟫ = 1 := by
    rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
    simp [V₂, g₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [hL1, hinner, hdet]; norm_num
  · rw [hinner]; norm_num
  · rw [hL1, hinner, hdet]; norm_num

/-- **Fig. 5 spurious `O(V₄⁰)` term discrepancy**: in the Gaussian model (`p = 1, N = 1, V₄ = 0`)
at `(G₁, G₂) = (1, 1)`, `Λ₂^{int}` is constant (`∂₁ Λ₂^{int} = 0`, `∂₂ Λ₂^{int} = 0`), refuting
the spurious `O(V₄⁰)` diagram `(1/2) ■—■` under all candidate readings `(1/2) G₁ G₂⁻¹ G₁`,
`(1/2) G₁ G₂ G₁`, and `(1/2) G₂`. -/
theorem fig5_spurious_gaussian_term_discrepancy :
    let g₁ : FieldSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let G₂ : SymMat 1 := ⟨1, IsSelfAdjoint.one _⟩
    let y : ParamSpace 1 := (g₁, G₂)
    let fInv : ParamSpace 1 → ℝ := fun w ↦
      (1 / 2 : ℝ) * ⟪w.1, (w.2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin w.1⟫
    let fPos : ParamSpace 1 → ℝ := fun w ↦
      (1 / 2 : ℝ) * ⟪w.1, (w.2 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w.1⟫
    let fG2 : ParamSpace 1 → ℝ := fun w ↦ (1 / 2 : ℝ) * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    (G₂ : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      partial1 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 y = 0 ∧
      partial2 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 0 y = 0 ∧
      partial1 fInv 0 y = 1 ∧ partial2 fInv 0 0 y = -(1 / 2 : ℝ) ∧
      partial1 fPos 0 y = 1 ∧ partial2 fPos 0 0 y = (1 / 2 : ℝ) ∧
      partial2 fG2 0 0 y = (1 / 2 : ℝ) ∧
      partial1 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 y ≠ partial1 fInv 0 y ∧
      partial2 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 0 y ≠ partial2 fInv 0 0 y ∧
      partial1 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 y ≠ partial1 fPos 0 y ∧
      partial2 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 0 y ≠
        partial2 fG2 0 0 y := by
  let g₁ : FieldSpace 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let G₂ : SymMat 1 := ⟨1, IsSelfAdjoint.one _⟩
  let y : ParamSpace 1 := (g₁, G₂)
  let Upos : Set (ParamSpace 1) := {w : ParamSpace 1 | 0 < (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0}
  let fInv : ParamSpace 1 → ℝ := fun w ↦
    (1 / 2 : ℝ) * ⟪w.1, (w.2 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin w.1⟫
  let fInvExpr : ParamSpace 1 → ℝ := fun w ↦
    (1 / 2 : ℝ) * ((w.1 0) ^ 2 / (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
  let fPos : ParamSpace 1 → ℝ := fun w ↦
    (1 / 2 : ℝ) * ⟪w.1, (w.2 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w.1⟫
  let fPosExpr : ParamSpace 1 → ℝ := fun w ↦
    (1 / 2 : ℝ) * ((w.1 0) ^ 2 * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
  let fG2 : ParamSpace 1 → ℝ := fun w ↦ (1 / 2 : ℝ) * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  have hpd : (G₂ : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by simpa [G₂] using Matrix.PosDef.one
  have hev : Lambda2Int (phi4FreeEnergy 1 (0 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ))
      (posDefNegDomain 1) =ᶠ[𝓝 y]
      fun _ ↦ Real.log (1 * (2 * Real.pi) ^ ((1 : ℝ) / 2)) + (1 : ℝ) / 2 := by
    filter_upwards [((TauCeti.isOpen_posDefMatrix 1).preimage continuous_snd).mem_nhds hpd]
      with w hw
    simpa using Lambda2Int_gaussian (p := 1) one_pos w.1 w.2 hw
  have hp1_0 : partial1 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 y = 0 := by
    rw [partial1_congr_of_eventuallyEq hev, partial1_const]
  have hp2_0 : partial2 (Lambda2Int (phi4FreeEnergy 1 0) (posDefNegDomain 1)) 0 0 y = 0 := by
    rw [partial2_congr_of_eventuallyEq hev, partial2_const]
  have hU_open : IsOpen Upos :=
    isOpen_lt continuous_const
      ((selfAdjoint.continuous_coe_apply (0 : Fin 1) 0).comp continuous_snd)
  have hy_U : y ∈ Upos := by simp [Upos, y, G₂]
  have hev_inv : fInv =ᶠ[𝓝 y] fInvExpr := by
    filter_upwards [hU_open.mem_nhds hy_U] with w hw
    dsimp only [fInv, fInvExpr]
    rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      matrix1_inv_apply hw.ne']
    ring
  have h1d : DifferentiableAt ℝ (fun w : ParamSpace 1 ↦ w.1 0) y := differentiable_coord1 0 y
  have h2d : DifferentiableAt ℝ (fun w : ParamSpace 1 ↦
      (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) y := differentiable_coord2 0 0 y
  have hy_ne : (y.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ≠ 0 := by simp [y, G₂]
  have hdiff_inv : DifferentiableAt ℝ fInvExpr y :=
    (diffAt_div_param (h1d.fun_pow 2) h2d hy_ne).const_mul _
  have hx_t : HasDerivAt (fun t : ℝ ↦ (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0) 1 0 := by
    simpa [y, g₁] using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hw_t : HasDerivAt (fun t : ℝ ↦
      ((y + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) 1 0 := by
    have heq : (fun t : ℝ ↦ ((y + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
        Matrix (Fin 1) (Fin 1) ℝ) 0 0) = fun t : ℝ ↦ (1 : ℝ) + t := funext fun t ↦ by
      rw [add_smul_symBasis_snd]; simp [y, G₂]
    rw [heq]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hp1_inv : partial1 fInv 0 y = 1 := by
    have hD : HasDerivAt (fun t : ℝ ↦ fInvExpr (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        1 0 := by
      have heq : (fun t : ℝ ↦ fInvExpr (y + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) *
            ((y + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 ^ 2 / (1 : ℝ)) :=
        funext fun t ↦ by simp [fInvExpr, y, G₂]
      rw [heq]
      exact (((hx_t.fun_pow 2).div_const (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp [y, g₁])
    rw [partial1_congr_of_eventuallyEq hev_inv 0, partial1_def,
      partial_eq_of_hasDerivAt hdiff_inv hD]
  have hp2_inv : partial2 fInv 0 0 y = -(1 / 2 : ℝ) := by
    have hD : HasDerivAt (fun t : ℝ ↦
        fInvExpr (y + t • ((0 : FieldSpace 1), symBasisMat 0 0))) (-(1 / 2 : ℝ)) 0 := by
      have heq : (fun t : ℝ ↦ fInvExpr (y + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * ((1 : ℝ) /
            ((y + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
              Matrix (Fin 1) (Fin 1) ℝ) 0 0) :=
        funext fun t ↦ by simp [fInvExpr, y, g₁]
      rw [heq]
      exact (((hasDerivAt_const 0 (1 : ℝ)).fun_div hw_t (by simp [y, G₂])).const_mul
        (1 / 2 : ℝ)).congr_deriv (by simp [y, G₂])
    rw [partial2_congr_of_eventuallyEq hev_inv 0 0, partial2_def,
      partial_eq_of_hasDerivAt hdiff_inv hD]
  have heq_pos : fPos = fPosExpr := by
    ext w
    dsimp only [fPos, fPosExpr]
    rw [← Matrix.toEuclideanCLM_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    ring
  have hdiff_pos : DifferentiableAt ℝ fPosExpr y :=
    (((differentiable_coord1 0 y).fun_pow 2).fun_mul (differentiable_coord2 0 0 y)).const_mul _
  have hp1_pos : partial1 fPos 0 y = 1 := by
    have hD : HasDerivAt (fun t : ℝ ↦ fPosExpr (y + t • (eVec (0 : Fin 1), (0 : SymMat 1))))
        1 0 := by
      have heq : (fun t : ℝ ↦ fPosExpr (y + t • (eVec (0 : Fin 1), (0 : SymMat 1)))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) *
            ((y + t • (eVec (0 : Fin 1), (0 : SymMat 1))).1 0 ^ 2 * (1 : ℝ)) :=
        funext fun t ↦ by simp [fPosExpr, y, G₂]
      rw [heq]
      exact (((hx_t.fun_pow 2).mul_const (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp [y, g₁])
    rw [heq_pos, partial1_def, partial_eq_of_hasDerivAt hdiff_pos hD]
  have hp2_pos : partial2 fPos 0 0 y = (1 / 2 : ℝ) := by
    have hD : HasDerivAt (fun t : ℝ ↦
        fPosExpr (y + t • ((0 : FieldSpace 1), symBasisMat 0 0))) (1 / 2 : ℝ) 0 := by
      have heq : (fun t : ℝ ↦ fPosExpr (y + t • ((0 : FieldSpace 1), symBasisMat 0 0))) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * (((y + t • ((0 : FieldSpace 1), symBasisMat 0 0)).2 :
            Matrix (Fin 1) (Fin 1) ℝ) 0 0 * (1 : ℝ)) :=
        funext fun t ↦ by simp [fPosExpr, y, g₁]
      rw [heq]
      exact ((hw_t.mul_const (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
    rw [heq_pos, partial2_def, partial_eq_of_hasDerivAt hdiff_pos hD]
  have hp2_g2 : partial2 fG2 0 0 y = (1 / 2 : ℝ) := by
    rw [show fG2 = fun w : ParamSpace 1 ↦ (1 / 2 : ℝ) * (w.2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
      from rfl, partial2_const_mul, partial2_coord2]
    norm_num
  refine ⟨hpd, hp1_0, hp2_0, hp1_inv, hp2_inv, hp1_pos, hp2_pos, hp2_g2, ?_, ?_, ?_, ?_⟩
  · change partial1 _ 0 y ≠ partial1 fInv 0 y; rw [hp1_0, hp1_inv]; norm_num
  · change partial2 _ 0 0 y ≠ partial2 fInv 0 0 y; rw [hp2_0, hp2_inv]; norm_num
  · change partial1 _ 0 y ≠ partial1 fPos 0 y; rw [hp1_0, hp1_pos]; norm_num
  · change partial2 _ 0 0 y ≠ partial2 fG2 0 0 y; rw [hp2_0, hp2_g2]; norm_num

end DiagramDiscrepancies

end Papers.arxiv_2305_16050
