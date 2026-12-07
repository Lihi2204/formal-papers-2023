module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian J. Eckhardt, Patrick Kappl, Anna
   Kauch, Karsten Held, "A functional-analysis derivation of the parquet equation",
   arXiv:2305.16050 (v2), https://arxiv.org/abs/2305.16050, DOI:
   https://doi.org/10.21468/SciPostPhys.15.5.203. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_16050.Defs
public import Papers.arxiv_2305_16050.Legendre
public import Papers.arxiv_2305_16050.SecondLegendre

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Derivation of the Parquet Equation

Formalization of Section 4 (`eq:first-derivative-mybeta-2`–`eq:parquet-equation`) and Appendix B
(`sec:off-diagonal-equation`, Eqs. 42–46) of `Paper.tex`
(`arXiv:2305.16050v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

In `namespace Papers.arxiv_2305_16050`: `IsEvenInV1`, `hatDomain`, `Lambda2_even_v1`,
`hatLambda2_even_v1`, `partial1_hatLambda2_eq_zero_of_even`,
`partial1_partial2_hatLambda2_eq_zero_of_even`,
`partial1_partial1_partial1_hatLambda2_eq_zero_of_even`, `first_deriv_second_inverse_11_repaired`,
`first_deriv_paramG2_repaired`, `connectedGreen4_via_hatLambda2`, `second_deriv_paramG2_repaired`,
`off_diagonal_first_deriv`, `off_diagonal_second_deriv`,
`mixed_third_deriv_eq_two_partial2_lambda2Int`, `partial1_four_hatLambda2_eq_Lambda2Int`, and
`parquetEquation`. See `README.md#formalization-notes` for the source-discrepancy repairs.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2305_16050

/-! ### 1. Even-Theory Parity and Vanishing for `Lambda2` and `hatLambda2` -/

section EvenSecondLegendre

variable {p : ℕ}

/-- A free-energy functional `W : ParamSpace p → ℝ` is even in the source field `V₁` on `U`. -/
def IsEvenInV1 (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) : Prop :=
  ∀ z ∈ U, W (-z.1, z.2) = W z

theorem IsEvenInV1_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    IsEvenInV1 W U = ∀ z ∈ U, W (-z.1, z.2) = W z := by rfl

theorem IsEvenInV1_iff (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    IsEvenInV1 W U ↔ ∀ z ∈ U, W (-z.1, z.2) = W z := Iff.rfl

/-- The image domain `paramHatGrad W '' U` in `(G₁, G₂)`-coordinates. -/
def hatDomain (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) : Set (ParamSpace p) :=
  paramHatGrad W '' U

theorem hatDomain_def (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) :
    hatDomain W U = paramHatGrad W '' U := by rfl

theorem mem_hatDomain_iff (W : ParamSpace p → ℝ) (U : Set (ParamSpace p)) (y : ParamSpace p) :
    y ∈ hatDomain W U ↔ ∃ z ∈ U, paramHatGrad W z = y := Iff.rfl

private lemma mem_hatDomain_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    {z : ParamSpace p} (hz : z ∈ U) : paramHatGrad W z ∈ hatDomain W U := ⟨z, hz, rfl⟩

theorem hatDomain_eq_preimage {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 2 W U) (hSch : HasSchwinger2Rel W U) :
    hatDomain W U = alphaOfBeta ⁻¹' (paramGrad W '' U) := by
  rw [hatDomain_def]; exact paramHatGrad_image_eq_preimage hU_open hW hSch

theorem isOpen_hatDomain {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) : IsOpen (hatDomain W U) := by
  rw [hatDomain_def]
  exact (paramHatGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess hSch).2.1

private lemma isOpen_preimage_paramGrad' {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    IsOpen (alphaOfBeta ⁻¹' (paramGrad W '' U)) :=
  (paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess).2.1.preimage
    (contDiff_alphaOfBeta (r := 0)).continuous

private lemma isOpen_lambda2IntDomain {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h) :
    IsOpen {y : ParamSpace p | alphaOfBeta y ∈ paramGrad W '' U ∧
      (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef} :=
  (isOpen_preimage_paramGrad' hU_open hU_conv hW hhess).inter
    ((TauCeti.isOpen_posDefMatrix p).preimage continuous_snd)

private def v1FlipCLM (p : ℕ) : ParamSpace p →L[ℝ] ParamSpace p :=
  (-ContinuousLinearMap.fst ℝ (FieldSpace p) (SymMat p)).prod
    (ContinuousLinearMap.snd ℝ (FieldSpace p) (SymMat p))

private lemma v1FlipCLM_eVec (a : Fin p) :
    v1FlipCLM p (eVec a, (0 : SymMat p)) = -(eVec a, (0 : SymMat p)) := by
  ext <;> simp [v1FlipCLM]

private lemma v1FlipCLM_symBasisMat (a b : Fin p) :
    v1FlipCLM p ((0 : FieldSpace p), symBasisMat a b) =
      ((0 : FieldSpace p), symBasisMat a b) := by
  ext <;> simp [v1FlipCLM]

private lemma diffAt_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ParamSpace p)} (hS : IsOpen S) {F : ParamSpace p → E} {n : ℕ∞ω}
    (hn : n ≠ 0) (hF : ContDiffOn ℝ n F S) {x : ParamSpace p} (hx : x ∈ S) :
    DifferentiableAt ℝ F x :=
  (hF.contDiffAt (hS.mem_nhds hx)).differentiableAt hn

private lemma diffOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ParamSpace p)} (hS : IsOpen S) {F : ParamSpace p → E} {n : ℕ∞ω}
    (hn : n ≠ 0) (hF : ContDiffOn ℝ n F S) : ∀ x ∈ S, DifferentiableAt ℝ F x :=
  fun _ hx ↦ diffAt_of_contDiffOn hS hn hF hx

private lemma v1Flip_fderiv {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S) (σ : ℝ)
    (hF_sym : ∀ w ∈ S, F (-w.1, w.2) = σ * F w) (hF_diff : ∀ w ∈ S, DifferentiableAt ℝ F w)
    {w : ParamSpace p} (hw : w ∈ S) :
    σ • fderiv ℝ F w = (fderiv ℝ F (-w.1, w.2)).comp (v1FlipCLM p) := by
  have hev : (fun u ↦ F (v1FlipCLM p u)) =ᶠ[𝓝 w] fun u ↦ σ * F u :=
    Filter.eventually_of_mem (hS_open.mem_nhds hw) hF_sym
  exact ((hF_diff w hw).hasFDerivAt.const_smul σ).fderiv.symm.trans (hev.fderiv_eq.symm.trans
    ((hF_diff (-w.1, w.2) (hS_neg w hw)).hasFDerivAt.comp w (v1FlipCLM p).hasFDerivAt).fderiv)

private lemma v1Flip_partial1 {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S) (σ : ℝ)
    (hF_sym : ∀ w ∈ S, F (-w.1, w.2) = σ * F w) (hF_diff : ∀ w ∈ S, DifferentiableAt ℝ F w)
    {w : ParamSpace p} (hw : w ∈ S) (a : Fin p) :
    partial1 F a (-w.1, w.2) = -σ * partial1 F a w := by
  have hv := DFunLike.congr_fun (v1Flip_fderiv hS_open hS_neg σ hF_sym hF_diff hw) (eVec a, 0)
  rw [partial1_def, partial1_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, v1FlipCLM_eVec, map_neg,
    smul_eq_mul] at hv; linarith

private lemma v1Flip_partial2 {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S) (σ : ℝ)
    (hF_sym : ∀ w ∈ S, F (-w.1, w.2) = σ * F w) (hF_diff : ∀ w ∈ S, DifferentiableAt ℝ F w)
    {w : ParamSpace p} (hw : w ∈ S) (c d : Fin p) :
    partial2 F c d (-w.1, w.2) = σ * partial2 F c d w := by
  have hv := DFunLike.congr_fun (v1Flip_fderiv hS_open hS_neg σ hF_sym hF_diff hw)
    (0, symBasisMat c d)
  rw [partial2_def, partial2_def]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, v1FlipCLM_symBasisMat,
    smul_eq_mul] at hv; linarith

private lemma v1_even_partial1_zero {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S)
    (hF_even : ∀ w ∈ S, F (-w.1, w.2) = F w) (hF_diff : ∀ w ∈ S, DifferentiableAt ℝ F w)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ S) (a : Fin p) : partial1 F a (0, M) = 0 := by
  have h := v1Flip_partial1 hS_open hS_neg 1
    (fun w hw ↦ by simpa using hF_even w hw) hF_diff hM a
  simp only [neg_zero] at h; linarith

private lemma v1_even_partial1_partial2_zero {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S)
    (hF_even : ∀ w ∈ S, F (-w.1, w.2) = F w) (hF : ContDiffOn ℝ 2 F S)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ S) (a c d : Fin p) :
    partial1 (partial2 F c d) a (0, M) = 0 :=
  v1_even_partial1_zero hS_open hS_neg (fun _ hw ↦ by
    simpa using v1Flip_partial2 hS_open hS_neg 1 (fun u hu ↦ by simpa using hF_even u hu)
      (diffOn_of_contDiffOn hS_open (by norm_num) hF) hw c d)
    (diffOn_of_contDiffOn hS_open one_ne_zero (contDiffOn_partial2 hS_open (m := 1) hF c d)) hM a

private lemma v1_even_partial1_three_zero {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hS_neg : ∀ w ∈ S, (-w.1, w.2) ∈ S)
    (hF_even : ∀ w ∈ S, F (-w.1, w.2) = F w) (hF : ContDiffOn ℝ 3 F S)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ S) (a b c : Fin p) :
    partial1 (partial1 (partial1 F a) b) c (0, M) = 0 := by
  have h1_odd : ∀ w ∈ S, partial1 F a (-w.1, w.2) = (-1 : ℝ) * partial1 F a w := fun _ hw ↦ by
    simpa using v1Flip_partial1 hS_open hS_neg 1 (fun u hu ↦ by simpa using hF_even u hu)
      (diffOn_of_contDiffOn hS_open (by norm_num) hF) hw a
  have h1_sm := contDiffOn_partial1 hS_open (m := 2) hF a
  exact v1_even_partial1_zero hS_open hS_neg (fun _ hw ↦ by
    simpa using v1Flip_partial1 hS_open hS_neg (-1) h1_odd
      (diffOn_of_contDiffOn hS_open (by norm_num) h1_sm) hw b)
    (diffOn_of_contDiffOn hS_open one_ne_zero (contDiffOn_partial1 hS_open (m := 1) h1_sm b)) hM c

theorem paramG1_zero_of_isEvenInV1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 1 W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U) (a : Fin p) :
    paramG1 W (0, v₂) a = 0 :=
  paramG1_zero_of_even_v1 hU_open hU_neg ((IsEvenInV1_iff W U).mp hW_even) hW hv₂ a

theorem paramG3_zero_of_isEvenInV1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 3 W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U) (a b c : Fin p) :
    paramG3 W (0, v₂) a b c = 0 :=
  paramG3_zero_of_even_v1 hU_open hU_neg ((IsEvenInV1_iff W U).mp hW_even) hW hv₂ a b c

theorem paramGrad_v1_neg {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 1 W U) {z : ParamSpace p} (hz : z ∈ U) :
    paramGrad W (-z.1, z.2) = (-(paramGrad W z).1, (paramGrad W z).2) := by
  have hdiff := diffOn_of_contDiffOn hU_open one_ne_zero hW
  have hev : ∀ w ∈ U, W (-w.1, w.2) = 1 * W w := fun w hw ↦ by
    simpa using (IsEvenInV1_iff W U).mp hW_even w hw
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext a; simpa [paramGrad_fst_apply] using v1Flip_partial1 hU_open hU_neg 1 hev hdiff hz a
  · ext a b; simpa [paramGrad_snd_apply] using v1Flip_partial2 hU_open hU_neg 1 hev hdiff hz a b

theorem paramHatGrad_v1_neg {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U) {z : ParamSpace p} (hz : z ∈ U) :
    paramHatGrad W (-z.1, z.2) = (-(paramHatGrad W z).1, (paramHatGrad W z).2) := by
  have hW1 : ContDiffOn ℝ 1 W U := hW.of_le (by norm_num)
  have h1_odd (a : Fin p) : ∀ w ∈ U, partial1 W a (-w.1, w.2) = (-1 : ℝ) * partial1 W a w :=
    fun w hw ↦ by
      simpa using v1Flip_partial1 hU_open hU_neg 1
        (fun u hu ↦ by simpa using (IsEvenInV1_iff W U).mp hW_even u hu)
        (diffOn_of_contDiffOn hU_open one_ne_zero hW1) hw a
  have hgrad := paramGrad_v1_neg hU_open hU_neg hW_even hW1 hz
  refine Prod.ext ?_ (Subtype.ext ?_)
  · ext a; simpa [paramHatGrad_fst_apply, paramG1_def, paramGrad_fst_apply] using
      congrArg (fun x : FieldSpace p ↦ x a) (congrArg Prod.fst hgrad)
  · ext a b
    rw [paramHatGrad_snd_apply (hW.contDiffAt (hU_open.mem_nhds (hU_neg z hz))) a b,
      paramHatGrad_snd_apply (hW.contDiffAt (hU_open.mem_nhds hz)) a b]
    simpa [paramG2_def] using v1Flip_partial1 hU_open hU_neg (-1) (h1_odd a)
      (diffOn_of_contDiffOn hU_open one_ne_zero (contDiffOn_partial1 hU_open (m := 1) hW a))
      hz b

theorem paramHatGrad_at_v1_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 1 W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U) :
    paramHatGrad W (0, v₂) = (0, paramG2Sym W (0, v₂)) :=
  Prod.ext (by ext a; simp [paramHatGrad_fst_apply,
    paramG1_zero_of_isEvenInV1 hU_open hU_neg hW_even hW hv₂ a]) (by rw [paramHatGrad_def])

theorem hatDomain_neg_mem {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    {y : ParamSpace p} (hy : y ∈ hatDomain W U) : (-y.1, y.2) ∈ hatDomain W U := by
  rcases (mem_hatDomain_iff W U y).mp hy with ⟨z, hz, rfl⟩
  exact (mem_hatDomain_iff W U _).mpr
    ⟨(-z.1, z.2), hU_neg z hz, paramHatGrad_v1_neg hU_open hU_neg hW_even hW hz⟩

private lemma alphaOfBeta_v1_neg (y : ParamSpace p) :
    alphaOfBeta (-y.1, y.2) = (-(alphaOfBeta y).1, (alphaOfBeta y).2) := by
  refine Prod.ext (by simp) (Subtype.ext ?_); ext a b; simp

theorem Lambda2_even_v1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {x : ParamSpace p} (hx : x ∈ paramGrad W '' U) :
    (-x.1, x.2) ∈ paramGrad W '' U ∧ Lambda2 W U (-x.1, x.2) = Lambda2 W U x := by
  obtain ⟨_, _, _, hinv_mem, hinv_grad, _⟩ :=
    paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess
  obtain ⟨hz_mem, hgrad_eq⟩ := hinv_mem x hx
  let z := invParamGrad W U x
  have hgrad_neg : paramGrad W (-z.1, z.2) = (-x.1, x.2) := by
    rw [paramGrad_v1_neg hU_open hU_neg hW_even (hW.of_le (by norm_num)) hz_mem]
    change (-(paramGrad W z).1, (paramGrad W z).2) = _; rw [hgrad_eq]
  refine ⟨⟨(-z.1, z.2), hU_neg z hz_mem, hgrad_neg⟩, ?_⟩
  rw [Lambda2_def, Lambda2_def, ← hgrad_neg, hinv_grad (-z.1, z.2) (hU_neg z hz_mem), hgrad_neg]
  change W (-z.1, z.2) - paramInnerCLM p (-z.1, z.2) (-x.1, x.2) = W z - paramInnerCLM p z x
  rw [(IsEvenInV1_iff W U).mp hW_even z hz_mem]; simp [paramInnerCLM_apply]

theorem hatLambda2_even_v1_of_preimage {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U) :
    alphaOfBeta (-y.1, y.2) ∈ paramGrad W '' U ∧
      hatLambda2 W U (-y.1, y.2) = hatLambda2 W U y := by
  rw [hatLambda2_def, hatLambda2_def, alphaOfBeta_v1_neg]
  exact Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW hhess hy

theorem hatLambda2_even_v1 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {y : ParamSpace p} (hy : y ∈ hatDomain W U) :
    (-y.1, y.2) ∈ hatDomain W U ∧ hatLambda2 W U (-y.1, y.2) = hatLambda2 W U y := by
  have h := hatLambda2_even_v1_of_preimage hU_open hU_conv hU_neg hW_even hW hhess
    ((hatDomain_eq_preimage hU_open hW hSch) ▸ hy)
  exact ⟨(hatDomain_eq_preimage hU_open hW hSch).symm ▸ h.1, h.2⟩

theorem invHatGrad_at_v1_zero_fst {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {G₂ : SymMat p}
    (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain W U) :
    (invHatGrad W U (0, G₂)).1 = 0 := by
  obtain ⟨_, _, _, hinv_mem, hinv_grad, _⟩ :=
    paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess
  obtain ⟨hzU, hgrad_eq⟩ := hinv_mem _ ((hatDomain_eq_preimage hU_open hW hSch) ▸ hG₂)
  let z := invParamGrad W U (alphaOfBeta (0, G₂))
  have hgrad_neg : paramGrad W (-z.1, z.2) = alphaOfBeta (0, G₂) := by
    rw [paramGrad_v1_neg hU_open hU_neg hW_even (hW.of_le (by norm_num)) hzU]
    change (-(paramGrad W z).1, (paramGrad W z).2) = _
    rw [hgrad_eq]; exact Prod.ext (by simp) rfl
  have hz_neg : z = (-z.1, z.2) := by
    have h1 := hinv_grad (-z.1, z.2) (hU_neg z hzU); rwa [hgrad_neg] at h1
  rw [invHatGrad_apply]; ext a
  have ha := congrArg (fun v : FieldSpace p ↦ v a) (congrArg Prod.fst hz_neg)
  simp only [PiLp.neg_apply, PiLp.zero_apply] at ha ⊢; linarith

theorem partial1_Lambda2_eq_zero_of_even {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ paramGrad W '' U) (a : Fin p) :
    partial1 (Lambda2 W U) a (0, M) = 0 :=
  have himg := (paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess).2.1
  v1_even_partial1_zero himg
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW hhess hx).1)
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW hhess hx).2)
    (diffOn_of_contDiffOn himg (by norm_num)
      (contDiffOn_Lambda2 hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess)) hM a

theorem partial1_partial2_Lambda2_eq_zero_of_even {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ paramGrad W '' U) (a c d : Fin p) :
    partial1 (partial2 (Lambda2 W U) c d) a (0, M) = 0 :=
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  v1_even_partial1_partial2_zero
    (paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW2) hhess).2.1
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hx).1)
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hx).2)
    ((contDiffOn_Lambda2 hU_open hU_conv (n := 2) (by norm_num) (by simpa using hW) hhess).of_le
      (by norm_num)) hM a c d

theorem partial1_partial1_partial1_Lambda2_eq_zero_of_even {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {M : SymMat p} (hM : ((0 : FieldSpace p), M) ∈ paramGrad W '' U) (a b c : Fin p) :
    partial1 (partial1 (partial1 (Lambda2 W U) a) b) c (0, M) = 0 :=
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  v1_even_partial1_three_zero
    (paramGrad_diffeo hU_open hU_conv (n := 1) le_rfl (by simpa using hW2) hhess).2.1
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hx).1)
    (fun _ hx ↦ (Lambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hx).2)
    ((contDiffOn_Lambda2 hU_open hU_conv (n := 3) (by norm_num) (by simpa using hW) hhess).of_le
      (by norm_num)) hM a b c

theorem partial1_hatLambda2_eq_zero_of_even {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {G₂ : SymMat p} (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain W U)
    (a : Fin p) :
    partial1 (hatLambda2 W U) a (0, G₂) = 0 :=
  have hdom := isOpen_hatDomain hU_open hU_conv hW hhess hSch
  v1_even_partial1_zero hdom (fun _ hy ↦ hatDomain_neg_mem hU_open hU_neg hW_even hW hy)
    (fun _ hy ↦ (hatLambda2_even_v1 hU_open hU_conv hU_neg hW_even hW hhess hSch hy).2)
    (diffOn_of_contDiffOn hdom (by norm_num) ((hatDomain_def W U) ▸
      contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 1) le_rfl (by simpa using hW) hhess
        hSch)) hG₂ a

theorem partial1_partial2_hatLambda2_eq_zero_of_even {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {G₂ : SymMat p} (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain W U)
    (a c d : Fin p) :
    partial1 (partial2 (hatLambda2 W U) c d) a (0, G₂) = 0 :=
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  v1_even_partial1_partial2_zero (isOpen_hatDomain hU_open hU_conv hW2 hhess hSch)
    (fun _ hy ↦ hatDomain_neg_mem hU_open hU_neg hW_even hW2 hy)
    (fun _ hy ↦ (hatLambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hSch hy).2)
    (((hatDomain_def W U) ▸ contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 2)
      (by norm_num) (by simpa using hW) hhess hSch).of_le (by norm_num)) hG₂ a c d

theorem partial1_partial1_partial1_hatLambda2_eq_zero_of_even {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {G₂ : SymMat p} (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain W U)
    (a b c : Fin p) :
    partial1 (partial1 (partial1 (hatLambda2 W U) a) b) c (0, G₂) = 0 :=
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  v1_even_partial1_three_zero (isOpen_hatDomain hU_open hU_conv hW2 hhess hSch)
    (fun _ hy ↦ hatDomain_neg_mem hU_open hU_neg hW_even hW2 hy)
    (fun _ hy ↦ (hatLambda2_even_v1 hU_open hU_conv hU_neg hW_even hW2 hhess hSch hy).2)
    (((hatDomain_def W U) ▸ contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 3)
      (by norm_num) (by simpa using hW) hhess hSch).of_le (by norm_num)) hG₂ a b c

end EvenSecondLegendre

/-! ### 2. Higher Derivatives of the Repaired Second Legendre Relation and Eq. (31) -/

section RepairedDerivativesEq30

variable {p : ℕ}

private lemma partial1_four_swap₁₂ {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hF : ContDiffOn ℝ 4 F S) {y : ParamSpace p} (hy : y ∈ S)
    (a b c d : Fin p) :
    partial1 (partial1 (partial1 (partial1 F a) b) c) d y =
      partial1 (partial1 (partial1 (partial1 F b) a) c) d y := by
  have h1 : partial1 (partial1 F a) b =ᶠ[𝓝 y] partial1 (partial1 F b) a :=
    Filter.eventually_of_mem (hS_open.mem_nhds hy) fun _ hw ↦
      partial1_partial1_comm ((hF.contDiffAt (hS_open.mem_nhds hw)).of_le (by norm_num)) a b
  exact partial1_congr_of_eventuallyEq
    (h1.eventuallyEq_nhds.mono fun _ hw ↦ partial1_congr_of_eventuallyEq hw c) d

private lemma partial1_four_swap₂₃ {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hF : ContDiffOn ℝ 4 F S) {y : ParamSpace p} (hy : y ∈ S)
    (a b c d : Fin p) :
    partial1 (partial1 (partial1 (partial1 F a) b) c) d y =
      partial1 (partial1 (partial1 (partial1 F a) c) b) d y :=
  partial1_congr_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hy) fun _ hw ↦
    partial1_partial1_comm (contDiffAt_partial1 (m := 2)
      ((hF.contDiffAt (hS_open.mem_nhds hw)).of_le (by norm_num)) a) b c) d

private lemma partial2_partial1_partial1_comm {F : ParamSpace p → ℝ} {S : Set (ParamSpace p)}
    (hS_open : IsOpen S) (hF : ContDiffOn ℝ 3 F S) {y : ParamSpace p} (hy : y ∈ S)
    (a b c d : Fin p) :
    partial2 (partial1 (partial1 F a) b) c d y = partial1 (partial1 (partial2 F c d) a) b y := by
  rw [← partial1_partial2_comm (contDiffAt_partial1 (m := 2)
    (hF.contDiffAt (hS_open.mem_nhds hy)) a) b c d]
  exact partial1_congr_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hy) fun _ hw ↦
    (partial1_partial2_comm ((hF.contDiffAt (hS_open.mem_nhds hw)).of_le (by norm_num))
      a c d).symm) b

private lemma hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {z : E} {g' : E →L[ℝ] ℝ}
    (hf : ContinuousAt f z) (hg : HasFDerivAt g g' z) (hgz : g z = 0) :
    HasFDerivAt (fun w ↦ f w * g w) (f z • g') z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h ↦ (f (z + h) - f z) * g (z + h)) =o[𝓝 (0 : E)] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hpos : 0 < 1 + ‖g'‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg g')
    have ht : Tendsto (fun h : E ↦ z + h) (𝓝 0) (𝓝 z) := by
      simpa using ((continuous_const_add z).continuousAt (x := (0 : E))).tendsto
    have hf_bd := (Metric.tendsto_nhds.mp (by simpa using (hf.tendsto.comp ht).sub_const (f z)) _
      (div_pos hc hpos)).mono fun _ hh ↦ by simpa [Real.dist_eq] using hh.le
    have hg_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg) one_pos
    filter_upwards [hf_bd, hg_o] with h hfh hgh
    have hg_bd : ‖g (z + h)‖ ≤ (1 + ‖g'‖) * ‖h‖ := by
      have htri := norm_add_le (g (z + h) - g' h) (g' h); rw [sub_add_cancel] at htri
      linarith [show ‖g (z + h) - g' h‖ ≤ ‖h‖ from by simpa [hgz] using hgh, g'.le_opNorm h]
    rw [norm_mul]; exact (mul_le_mul hfh hg_bd (norm_nonneg _)
      (div_nonneg hc.le hpos.le)).trans_eq (by field_simp [hpos.ne'])
  refine (h1.add ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).const_mul_left (f z))).congr_left
    fun h ↦ by simp only [smul_apply, smul_eq_mul, hgz, mul_zero, sub_zero]; ring

private lemma diff_comp {g : ParamSpace p → ℝ} {f : ParamSpace p → ParamSpace p}
    {z : ParamSpace p} (hg : DifferentiableAt ℝ g (f z)) (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun w ↦ g (f w)) z := hg.comp z hf

private lemma diff_mul_left_zero {f g : ParamSpace p → ℝ} {z : ParamSpace p}
    (hf : DifferentiableAt ℝ f z) (hg : ContinuousAt g z) (hfz : f z = 0) :
    DifferentiableAt ℝ (fun w ↦ f w * g w) z := by
  rw [show (fun w ↦ f w * g w) = fun w ↦ g w * f w from funext fun w ↦ mul_comm _ _]
  exact (hasFDerivAt_mul_of_eq_zero hg hf.hasFDerivAt hfz).differentiableAt

private lemma partial1_mul_of_eq_zero {f g : ParamSpace p → ℝ} {z : ParamSpace p}
    (hf : ContinuousAt f z) (hg : DifferentiableAt ℝ g z) (hgz : g z = 0) (a : Fin p) :
    partial1 (fun w ↦ f w * g w) a z = f z * partial1 g a z := by
  rw [partial1_def, (hasFDerivAt_mul_of_eq_zero hf hg.hasFDerivAt hgz).fderiv, partial1_def]; simp

private lemma partial1_mul3 {f g h : ParamSpace p → ℝ} {z : ParamSpace p}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z)
    (b : Fin p) :
    partial1 (fun w ↦ f w * g w * h w) b z =
      partial1 f b z * g z * h z + f z * partial1 g b z * h z + f z * g z * partial1 h b z := by
  rw [partial1_mul (hf.fun_mul hg) hh, partial1_mul hf hg]; ring

private lemma partial1_sub4 {F₁ F₂ F₃ F₄ : ParamSpace p → ℝ} {z : ParamSpace p}
    (h1 : DifferentiableAt ℝ F₁ z) (h2 : DifferentiableAt ℝ F₂ z)
    (h3 : DifferentiableAt ℝ F₃ z) (h4 : DifferentiableAt ℝ F₄ z) (d : Fin p) :
    partial1 (fun w ↦ -F₁ w - F₂ w - F₃ w - F₄ w) d z =
      -partial1 F₁ d z - partial1 F₂ d z - partial1 F₃ d z - partial1 F₄ d z := by
  rw [partial1_sub ((h1.fun_neg.fun_sub h2).fun_sub h3) h4,
    partial1_sub (h1.fun_neg.fun_sub h2) h3, partial1_sub h1.fun_neg h2, partial1_neg]

private lemma partial1_sum2 (F : Fin p → Fin p → ParamSpace p → ℝ) {z : ParamSpace p}
    (hF : ∀ e f, DifferentiableAt ℝ (F e f) z) (b : Fin p) :
    partial1 (fun w ↦ ∑ e : Fin p, ∑ f : Fin p, F e f w) b z =
      ∑ e : Fin p, ∑ f : Fin p, partial1 (F e f) b z := by
  rw [partial1_sum Finset.univ _ fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦ hF e f]
  exact Finset.sum_congr rfl fun e _ ↦ partial1_sum Finset.univ (F e) (fun f _ ↦ hF e f) b

private lemma partial1_sum_mul_right_zero (F G : Fin p → ParamSpace p → ℝ) {z : ParamSpace p}
    (hF : ∀ e, ContinuousAt (F e) z) (hG : ∀ e, DifferentiableAt ℝ (G e) z)
    (hGz : ∀ e, G e z = 0) (b : Fin p) :
    partial1 (fun w ↦ ∑ e : Fin p, F e w * G e w) b z =
      ∑ e : Fin p, F e z * partial1 (G e) b z := by
  rw [partial1_sum Finset.univ _ fun e _ ↦
    (hasFDerivAt_mul_of_eq_zero (hF e) (hG e).hasFDerivAt (hGz e)).differentiableAt]
  exact Finset.sum_congr rfl fun e _ ↦ partial1_mul_of_eq_zero (hF e) (hG e) (hGz e) b

private lemma partial1_sum_mul_left_zero (F G : Fin p → ParamSpace p → ℝ) {z : ParamSpace p}
    (hF : ∀ e, DifferentiableAt ℝ (F e) z) (hG : ∀ e, ContinuousAt (G e) z)
    (hFz : ∀ e, F e z = 0) (b : Fin p) :
    partial1 (fun w ↦ ∑ e : Fin p, F e w * G e w) b z =
      ∑ e : Fin p, partial1 (F e) b z * G e z := by
  simp_rw [mul_comm (F _ _) (G _ _), mul_comm (partial1 (F _) b z) (G _ z)]
  exact partial1_sum_mul_right_zero G F hG hF hFz b

private lemma partial1_sum2_mul_left_zero (F G : Fin p → Fin p → ParamSpace p → ℝ)
    {z : ParamSpace p} (hF : ∀ e f, DifferentiableAt ℝ (F e f) z)
    (hG : ∀ e f, ContinuousAt (G e f) z) (hFz : ∀ e f, F e f z = 0) (b : Fin p) :
    partial1 (fun w ↦ ∑ e : Fin p, ∑ f : Fin p, F e f w * G e f w) b z =
      ∑ e : Fin p, ∑ f : Fin p, partial1 (F e f) b z * G e f z := by
  rw [partial1_sum Finset.univ _ fun e _ ↦
    DifferentiableAt.fun_sum fun f _ ↦ diff_mul_left_zero (hF e f) (hG e f) (hFz e f)]
  exact Finset.sum_congr rfl fun e _ ↦
    partial1_sum_mul_left_zero (F e) (G e) (hF e) (hG e) (hFz e) b

private lemma partial1_sum2_mul_right_zero (F G : Fin p → Fin p → ParamSpace p → ℝ)
    {z : ParamSpace p} (hF : ∀ e f, ContinuousAt (F e f) z)
    (hG : ∀ e f, DifferentiableAt ℝ (G e f) z) (hGz : ∀ e f, G e f z = 0) (b : Fin p) :
    partial1 (fun w ↦ ∑ e : Fin p, ∑ f : Fin p, F e f w * G e f w) b z =
      ∑ e : Fin p, ∑ f : Fin p, F e f z * partial1 (G e f) b z := by
  simp_rw [mul_comm (F _ _ _) (G _ _ _), mul_comm (F _ _ z) (partial1 (G _ _) b z)]
  exact partial1_sum2_mul_left_zero _ _ hG hF hGz b

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ParamSpace p → ℝ)
    {z : ParamSpace p} (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  have h := Finset.sum_induction f (fun g ↦ ContinuousAt g z)
    (fun _ _ ha hb ↦ ha.add hb) continuousAt_const hf
  rwa [show (∑ x ∈ s, f x) = fun w ↦ ∑ i ∈ s, f i w from
    funext fun _ ↦ Finset.sum_apply _ _ _] at h

private lemma diff_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 3 W U) (hSch : HasSchwinger2Rel W U)
    {z : ParamSpace p} (hz : z ∈ U) : DifferentiableAt ℝ (paramHatGrad W) z :=
  diffAt_of_contDiffOn hU_open (by norm_num)
    (contDiffOn_paramHatGrad hU_open (n := 2) hW (by norm_num) hSch) hz

private lemma diff_paramG2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 4 W U) {z : ParamSpace p} (hz : z ∈ U)
    (a b : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG2 W w a b) z :=
  diffAt_of_contDiffOn hU_open (by norm_num) (contDiffOn_paramG2 hU_open (m := 2) hW a b) hz

private lemma diff_paramG3 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 4 W U) {z : ParamSpace p} (hz : z ∈ U)
    (a b c : Fin p) : DifferentiableAt ℝ (fun w ↦ paramG3 W w a b c) z :=
  diffAt_of_contDiffOn hU_open one_ne_zero (contDiffOn_paramG3 hU_open (m := 1) hW a b c) hz

private lemma contDiffOn_paramG4_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hW : ContDiffOn ℝ 4 W U) (a b c d : Fin p) :
    ContDiffOn ℝ (0 : ℕ) (fun w ↦ paramG4 W w a b c d) U := by
  rw [show (fun w ↦ paramG4 W w a b c d) = partial1 (fun w ↦ paramG3 W w a b c) d from
    funext fun w ↦ paramG4_def W w a b c d]
  exact contDiffOn_partial1 hU_open (m := 0) (contDiffOn_paramG3 hU_open (m := 1) hW a b c) d

private lemma hatImg_isOpen_and_sm {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) :
    IsOpen (paramHatGrad W '' U) ∧ ContDiffOn ℝ 4 (hatLambda2 W U) (paramHatGrad W '' U) :=
  ⟨(paramHatGrad_diffeo hU_open hU_conv (n := 3) (by norm_num) hW hhess hSch).2.1,
    by simpa using
      contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 3) (by norm_num) hW hhess hSch⟩

private lemma effMass2_comp_eventuallyEq {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (e c : Fin p) :
    (fun w ↦ effMass2 W U (paramHatGrad W w) e c) =ᶠ[𝓝 z]
      fun w ↦ partial1 (partial1 (hatLambda2 W U) c) e (paramHatGrad W w) +
        (w.2 : Matrix (Fin p) (Fin p) ℝ) e c :=
  Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦ by
    dsimp only
    rw [effMass2_def, (paramHatGrad_diffeo hU_open hU_conv (n := 3) (by norm_num) hW hhess
      hSch).2.2.2.2.1 w hw]

private lemma diff_effMass2_comp {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (e c : Fin p) :
    DifferentiableAt ℝ (fun w ↦ effMass2 W U (paramHatGrad W w) e c) z := by
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hp2 := diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial1 himg (m := 2) (contDiffOn_partial1 himg (m := 3) hhat c) e) ⟨z, hz, rfl⟩
  exact ((diff_comp hp2 (diff_paramHatGrad hU_open (hW.of_le (by norm_num)) hSch hz)).add
    (differentiable_coord2 e c z)).congr_of_eventuallyEq
    (effMass2_comp_eventuallyEq hU_open hU_conv hW hhess hSch hz e c)

private lemma hatLambda2_p12_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (e c d : Fin p) :
    partial1 (partial2 (hatLambda2 W U) c d) e (paramHatGrad W (0, v₂)) = 0 := by
  have heq := paramHatGrad_at_v1_zero hU_open hU_neg hW_even (hW.of_le (by norm_num)) hv₂
  rw [heq]; exact partial1_partial2_hatLambda2_eq_zero_of_even hU_open hU_conv hU_neg hW_even
    (hW.of_le (by norm_num)) hhess hSch (heq ▸ mem_hatDomain_paramHatGrad hv₂) e c d

private lemma hatLambda2_p21_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (r i j : Fin p) :
    partial2 (partial1 (hatLambda2 W U) r) i j (paramHatGrad W (0, v₂)) = 0 := by
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  rw [← partial1_partial2_comm ((hhat.contDiffAt (himg.mem_nhds ⟨(0, v₂), hv₂, rfl⟩)).of_le
    (by norm_num)) r i j]
  exact hatLambda2_p12_zero hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ r i j

private lemma hatLambda2_p111_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (i j k : Fin p) :
    partial1 (partial1 (partial1 (hatLambda2 W U) i) j) k (paramHatGrad W (0, v₂)) = 0 := by
  have heq := paramHatGrad_at_v1_zero hU_open hU_neg hW_even (hW.of_le (by norm_num)) hv₂
  rw [heq]; exact partial1_partial1_partial1_hatLambda2_eq_zero_of_even hU_open hU_conv hU_neg
    hW_even hW hhess hSch (heq ▸ mem_hatDomain_paramHatGrad hv₂) i j k

private lemma partial1_comp_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    {F : ParamSpace p → ℝ} (hU_open : IsOpen U) (hW : ContDiffOn ℝ 3 W U)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hF : DifferentiableAt ℝ F (paramHatGrad W z)) (a : Fin p) :
    partial1 (fun w ↦ F (paramHatGrad W w)) a z =
      ∑ e : Fin p, paramG2 W z a e * partial1 F e (paramHatGrad W z) +
        ∑ e : Fin p, ∑ f : Fin p, paramG3 W z a e f * partial2 F e f (paramHatGrad W z) := by
  have hW_at3 : ContDiffAt ℝ 3 W z := hW.contDiffAt (hU_open.mem_nhds hz)
  have h1 (e : Fin p) : partial1 (fun w ↦ (paramHatGrad W w).1 e) a z = paramG2 W z a e := by
    rw [show (fun w ↦ (paramHatGrad W w).1 e) = partial1 W e from
      funext fun w ↦ by rw [paramHatGrad_fst_apply, paramG1_def], ← paramG2_def]
    exact paramG2_symm (hW_at3.of_le (by norm_num)) e a
  have h2 (e f : Fin p) :
      partial1 (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) a z =
        paramG3 W z a e f := by
    have hev : (fun w ↦ ((paramHatGrad W w).2 : Matrix (Fin p) (Fin p) ℝ) e f) =ᶠ[𝓝 z]
        fun w ↦ paramG2 W w e f := Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦
      paramHatGrad_snd_apply ((hW.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds hw)) e f
    rw [partial1_congr_of_eventuallyEq hev, ← paramG3_def]
    exact (paramG3_swap₁₃ hW_at3 e f a).trans (paramG3_swap₂₃ hW_at3 a f e)
  simpa only [h1, h2] using partial1_comp hF (diff_paramHatGrad hU_open hW hSch hz) a

private lemma partial1_comp_at_v1_zero {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    {F : ParamSpace p → ℝ} (hU_open : IsOpen U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 3 W U) (hSch : HasSchwinger2Rel W U)
    {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (hF : DifferentiableAt ℝ F (paramHatGrad W (0, v₂))) (a : Fin p) :
    partial1 (fun w ↦ F (paramHatGrad W w)) a (0, v₂) =
      ∑ e : Fin p, paramG2 W (0, v₂) a e * partial1 F e (paramHatGrad W (0, v₂)) := by
  rw [partial1_comp_paramHatGrad hU_open hW hSch hv₂ hF a]
  simp [paramG3_zero_of_isEvenInV1 hU_open hU_neg hW_even hW hv₂]

private lemma continuousAt_partial1_comp_paramHatGrad {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} {F : ParamSpace p → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) (hF : ContDiffOn ℝ (2 : ℕ) F (paramHatGrad W '' U))
    {z : ParamSpace p} (hz : z ∈ U) (b : Fin p) :
    ContinuousAt (fun w ↦ partial1 (fun u ↦ F (paramHatGrad W u)) b w) z := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  obtain ⟨himg, _⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hhat_c := (diff_paramHatGrad hU_open hW3 hSch hz).continuousAt
  have hev : (fun w ↦ partial1 (fun u ↦ F (paramHatGrad W u)) b w) =ᶠ[𝓝 z]
      fun w ↦ ∑ e : Fin p, paramG2 W w b e * partial1 F e (paramHatGrad W w) +
        ∑ e : Fin p, ∑ f : Fin p, paramG3 W w b e f * partial2 F e f (paramHatGrad W w) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦ partial1_comp_paramHatGrad hU_open
      hW3 hSch hw (diffAt_of_contDiffOn himg (by norm_num) hF ⟨w, hw, rfl⟩) b
  exact ((continuousAt_sum Finset.univ _ fun e _ ↦
      (diff_paramG2 hU_open hW hz b e).continuousAt.mul
        (((contDiffOn_partial1 himg (m := 1) hF e).contDiffAt
          (himg.mem_nhds ⟨z, hz, rfl⟩)).continuousAt.comp hhat_c)).add
    (continuousAt_sum Finset.univ _ fun e _ ↦ continuousAt_sum Finset.univ _ fun f _ ↦
      (diff_paramG3 hU_open hW hz b e f).continuousAt.mul
        (((contDiffOn_partial2 himg (m := 1) hF e f).contDiffAt
          (himg.mem_nhds ⟨z, hz, rfl⟩)).continuousAt.comp hhat_c))).congr hev.symm

private lemma partial1_effMass2_comp_paramHatGrad {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (b e c : Fin p) :
    partial1 (fun w ↦ effMass2 W U (paramHatGrad W w) e c) b z =
      ∑ g : Fin p, paramG2 W z b g *
          partial1 (partial1 (partial1 (hatLambda2 W U) c) e) g (paramHatGrad W z) +
        ∑ g : Fin p, ∑ h : Fin p, paramG3 W z b g h *
          partial2 (partial1 (partial1 (hatLambda2 W U) c) e) g h (paramHatGrad W z) := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hp2_diff := diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial1 himg (m := 2) (contDiffOn_partial1 himg (m := 3) hhat c) e) ⟨z, hz, rfl⟩
  rw [partial1_congr_of_eventuallyEq (effMass2_comp_eventuallyEq hU_open hU_conv hW hhess hSch hz
      e c), partial1_add (diff_comp hp2_diff (diff_paramHatGrad hU_open hW3 hSch hz))
      (differentiable_coord2 e c z), partial1_coord2, add_zero]
  exact partial1_comp_paramHatGrad hU_open hW3 hSch hz hp2_diff b

private lemma partial1_effMass2_comp_paramHatGrad_at_v1_zero {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (b e c : Fin p) :
    partial1 (fun w ↦ effMass2 W U (paramHatGrad W w) e c) b (0, v₂) = 0 := by
  rw [partial1_effMass2_comp_paramHatGrad hU_open hU_conv hW hhess hSch hv₂ b e c]
  simp [paramG3_zero_of_isEvenInV1 hU_open hU_neg hW_even (hW.of_le (by norm_num)) hv₂,
    hatLambda2_p111_zero hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂]

/-- General-point first derivative of the repaired identity `eq:second-inverse-derivative-11`
with respect to `V₁^b`. -/
theorem first_deriv_second_inverse_11_repaired {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (a b c : Fin p) :
    0 = -∑ e : Fin p, paramG3 W z a e b * effMass2 W U (paramHatGrad W z) e c -
      ∑ e : Fin p, paramG2 W z a e *
        partial1 (fun w ↦ effMass2 W U (paramHatGrad W w) e c) b z -
      ∑ e : Fin p, ∑ f : Fin p, paramG4 W z a e f b *
        partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W z) -
      ∑ e : Fin p, ∑ f : Fin p, paramG3 W z a e f *
        partial1 (fun w ↦ partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W w)) b z := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hp21_diff (e f : Fin p) := diff_comp (diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial2 himg (m := 2) (contDiffOn_partial1 himg (m := 3) hhat c) e f)
    ⟨z, hz, rfl⟩) (diff_paramHatGrad hU_open hW3 hSch hz)
  have heff_diff (e : Fin p) := diff_effMass2_comp hU_open hU_conv hW hhess hSch hz e c
  have hG2 := diff_paramG2 hU_open hW hz a
  have hG3 := diff_paramG3 hU_open hW hz a
  have hev : (fun _ : ParamSpace p ↦ if a = c then (1 : ℝ) else 0) =ᶠ[𝓝 z]
      fun w ↦ -∑ e : Fin p, paramG2 W w a e * effMass2 W U (paramHatGrad W w) e c -
        ∑ e : Fin p, ∑ f : Fin p, paramG3 W w a e f *
          partial2 (partial1 (hatLambda2 W U) c) e f (paramHatGrad W w) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦
      second_inverse_derivative_11_repaired hU_open hU_conv hW3 hhess hSch hw a c
  have h0 := partial1_congr_of_eventuallyEq hev b
  rw [partial1_const, partial1_sub
      (DifferentiableAt.fun_sum fun e _ ↦ (hG2 e).fun_mul (heff_diff e)).fun_neg
      (DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
        (hG3 e f).fun_mul (hp21_diff e f)), partial1_neg,
    partial1_sum Finset.univ _ (fun e _ ↦ (hG2 e).fun_mul (heff_diff e)),
    partial1_sum2 _ (fun e f ↦ (hG3 e f).fun_mul (hp21_diff e f))] at h0
  simp_rw [partial1_mul (hG2 _) (heff_diff _), partial1_mul (hG3 _ _) (hp21_diff _ _),
    ← paramG3_def, ← paramG4_def, Finset.sum_add_distrib] at h0
  linarith

private noncomputable def effMass2Sym (W : ParamSpace p → ℝ) (U : Set (ParamSpace p))
    (w : ParamSpace p) : SymMat p :=
  ∑ e : Fin p, ∑ f : Fin p, effMass2 W U (paramHatGrad W w) e f • symBasisMat e f

private noncomputable def symMatEntryCLM (p : ℕ) (c d : Fin p) : SymMat p →L[ℝ] ℝ :=
  { toFun := fun M ↦ (M : Matrix (Fin p) (Fin p) ℝ) c d
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := selfAdjoint.continuous_coe_apply c d }

private lemma effMass2Sym_coe_eq {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {w : ParamSpace p} (hw : w ∈ U) :
    ((effMass2Sym W U w : SymMat p) : Matrix (Fin p) (Fin p) ℝ) =
      effMass2Matrix W U (paramHatGrad W w) := by
  ext e f
  simp only [effMass2Sym, Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, coe_symBasisMat_apply, effMass2Matrix_apply, mul_add,
    Finset.sum_add_distrib]
  have hhaw : alphaOfBeta (paramHatGrad W w) ∈ paramGrad W '' U := by
    rw [alphaOfBeta_paramHatGrad hSch hw (hW.contDiffAt (hU_open.mem_nhds hw))]
    exact ⟨w, hw, rfl⟩
  have ht (M : Fin p → Fin p → ℝ) (r s : Fin p) : (∑ i : Fin p, ∑ j : Fin p, M i j *
      ((1 / 2 : ℝ) * (if r = i ∧ s = j then 1 else 0))) = (1 / 2 : ℝ) * M r s := by
    rw [Finset.sum_eq_single r (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi.symm])
        (by simp), Finset.sum_eq_single s (fun _ _ hj ↦ by simp [hj.symm]) (by simp)]
    simp [mul_comm]
  rw [ht _ e f, Finset.sum_comm, ht (fun j i ↦ effMass2 W U (paramHatGrad W w) i j) e f,
    effMass2_symm hU_open hU_conv hW hhess hhaw f e]; ring

private lemma differentiableAt_effMass2Sym {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) :
    DifferentiableAt ℝ (effMass2Sym W U) z :=
  DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
    (diff_effMass2_comp hU_open hU_conv hW hhess hSch hz e f).smul_const (symBasisMat e f)

/-- General-point first derivative of the repaired `paramG2` equation
(`eq:first-derivative-mybeta-2`) when `effMass2Matrix` is invertible at `paramHatGrad W z`. -/
theorem first_deriv_paramG2_repaired {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U)
    (hdet : (effMass2Matrix W U (paramHatGrad W z)).det ≠ 0) (a b c : Fin p) :
    paramG3 W z a c b =
      ∑ e : Fin p, ∑ f : Fin p,
        (effMass2Matrix W U (paramHatGrad W z))⁻¹ a e *
          partial1 (fun w ↦ effMass2 W U (paramHatGrad W w) e f) b z *
          (effMass2Matrix W U (paramHatGrad W z))⁻¹ f c -
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
          paramG4 W z a e f b *
            partial2 (partial1 (hatLambda2 W U) g) e f (paramHatGrad W z) *
            (effMass2Matrix W U (paramHatGrad W z))⁻¹ g c -
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
          paramG3 W z a e f *
            partial1 (fun w ↦ partial2 (partial1 (hatLambda2 W U) g) e f (paramHatGrad W w)) b z *
            (effMass2Matrix W U (paramHatGrad W z))⁻¹ g c -
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
          paramG3 W z a e f *
            partial2 (partial1 (hatLambda2 W U) g) e f (paramHatGrad W z) *
            partial1 (fun w ↦ (effMass2Matrix W U (paramHatGrad W w))⁻¹ g c) b z := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hhat_diff := diff_paramHatGrad hU_open hW3 hSch hz
  have heff_sym_diff := differentiableAt_effMass2Sym hU_open hU_conv hW hhess hSch hz
  have heff_eq {w} (hw : w ∈ U) := effMass2Sym_coe_eq hU_open hU_conv hW2 hhess hSch hw
  have hdet_sym : ((effMass2Sym W U z : SymMat p) : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 := by
    rwa [heff_eq hz]
  have hdet_nhds : ∀ᶠ w in 𝓝 z, (effMass2Matrix W U (paramHatGrad W w)).det ≠ 0 :=
    (((symMat_det_contDiff (r := 0)).continuous.continuousAt.comp
        heff_sym_diff.continuousAt).congr (Filter.eventually_of_mem (hU_open.mem_nhds hz)
      fun w hw ↦ by simp only [Function.comp_apply, heff_eq hw])).eventually_ne hdet
  have hev_g2 : (fun w ↦ paramG2 W w a c) =ᶠ[𝓝 z]
      fun w ↦ -(effMass2Matrix W U (paramHatGrad W w))⁻¹ a c -
        ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p,
          paramG3 W w a e f * partial2 (partial1 (hatLambda2 W U) g) e f (paramHatGrad W w) *
            (effMass2Matrix W U (paramHatGrad W w))⁻¹ g c := by
    filter_upwards [hU_open.mem_nhds hz, hdet_nhds] with w hw hdw
    exact paramG2_eq_neg_inv_effMass2Matrix_sub_repaired hU_open hU_conv hW3 hhess hSch hw hdw a c
  have hev_inv (r s : Fin p) : (fun w ↦ (effMass2Matrix W U (paramHatGrad W w))⁻¹ r s) =ᶠ[𝓝 z]
      fun w ↦ ((TauCeti.symmetricInv (effMass2Sym W U w) : SymMat p) :
        Matrix (Fin p) (Fin p) ℝ) r s :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦ by
      dsimp only; rw [TauCeti.coe_symmetricInv, heff_eq hw]
  have hinv_diff (r s : Fin p) := ((symMatEntryCLM p r s).differentiableAt.comp z
    (((contDiffAt_symmetricInv (r := 1) hdet_sym).differentiableAt one_ne_zero).comp z
      heff_sym_diff)).congr_of_eventuallyEq (hev_inv r s)
  have hG3 := diff_paramG3 hU_open hW hz a
  have hp21_diff (e f g : Fin p) := diff_comp (diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial2 himg (m := 2) (contDiffOn_partial1 himg (m := 3) hhat g) e f)
    ⟨z, hz, rfl⟩) hhat_diff
  have hterm (e f g : Fin p) := ((hG3 e f).fun_mul (hp21_diff e f g)).fun_mul (hinv_diff g c)
  have h0 := partial1_congr_of_eventuallyEq hev_g2 b
  rw [← paramG3_def, partial1_sub (hinv_diff a c).fun_neg (DifferentiableAt.fun_sum fun e _ ↦
    DifferentiableAt.fun_sum fun f _ ↦ DifferentiableAt.fun_sum fun g _ ↦ hterm e f g),
    partial1_neg] at h0
  have hinv_ac : partial1 (fun w ↦ (effMass2Matrix W U (paramHatGrad W w))⁻¹ a c) b z =
      -∑ e : Fin p, ∑ f : Fin p, (effMass2Matrix W U (paramHatGrad W z))⁻¹ a e *
        partial1 (fun w ↦ effMass2 W U (paramHatGrad W w) e f) b z *
        (effMass2Matrix W U (paramHatGrad W z))⁻¹ f c := by
    rw [partial1_congr_of_eventuallyEq (hev_inv a c) b,
      partial1_symMatInv_entry heff_sym_diff hdet_sym b a c]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [heff_eq hz, partial1_congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hz)
      fun w hw ↦ (congrFun (congrFun (heff_eq hw) e) f).trans
        (effMass2Matrix_apply W U (paramHatGrad W w) e f)) b]
  rw [hinv_ac, neg_neg, partial1_sum2 _ (fun e f ↦ DifferentiableAt.fun_sum fun g _ ↦
    hterm e f g)] at h0
  simp_rw [partial1_sum Finset.univ _ (fun g _ ↦ hterm _ _ g),
    partial1_mul3 (hG3 _ _) (hp21_diff _ _ _) (hinv_diff _ c), ← paramG4_def,
    Finset.sum_add_distrib] at h0; linarith

private lemma second_deriv_inv11_step {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b d r : Fin p) :
    ∑ e : Fin p, paramG4 W (0, v₂) a e b d * (paramG2Matrix W (0, v₂))⁻¹ e r =
      ∑ e : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b g * paramG2 W (0, v₂) d h *
          partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) r) e) g) h
            (paramHatGrad W (0, v₂)) +
      ∑ e : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, v₂) a e * paramG4 W (0, v₂) b g h d *
          partial2 (partial1 (partial1 (hatLambda2 W U) r) e) g h (paramHatGrad W (0, v₂)) +
      ∑ e : Fin p, ∑ f : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a e f b * paramG2 W (0, v₂) d h *
          partial1 (partial2 (partial1 (hatLambda2 W U) r) e f) h (paramHatGrad W (0, v₂)) +
      ∑ e : Fin p, ∑ f : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a e f d * paramG2 W (0, v₂) b h *
          partial1 (partial2 (partial1 (hatLambda2 W U) r) e f) h (paramHatGrad W (0, v₂)) := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  obtain ⟨himg, hhat_sm⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hhat_p1 := contDiffOn_partial1 himg (m := 3) hhat_sm r
  have hg3 := paramG3_zero_of_isEvenInV1 hU_open hU_neg hW_even hW3 hv₂
  have hhat_mem : paramHatGrad W (0, v₂) ∈ paramHatGrad W '' U := ⟨(0, v₂), hv₂, rfl⟩
  have hp12_zero := hatLambda2_p21_zero hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ r
  have hp111_zero := hatLambda2_p111_zero hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ r
  have hhat_diff := diff_paramHatGrad hU_open hW3 hSch hv₂
  have hG2 := diff_paramG2 hU_open hW hv₂
  have hG3 := diff_paramG3 hU_open hW hv₂
  have heff_d (e : Fin p) := diff_effMass2_comp hU_open hU_conv hW hhess hSch hv₂ e r
  have hp111_at (e g : Fin p) := diffAt_of_contDiffOn himg one_ne_zero
    (contDiffOn_partial1 himg (m := 1) (contDiffOn_partial1 himg (m := 2) hhat_p1 e) g) hhat_mem
  have hp211_at (e g h : Fin p) := diffAt_of_contDiffOn himg one_ne_zero
    (contDiffOn_partial2 himg (m := 1) (contDiffOn_partial1 himg (m := 2) hhat_p1 e) g h) hhat_mem
  have hev_k (e : Fin p) : (fun w ↦ partial1 (fun u ↦ effMass2 W U (paramHatGrad W u) e r) b w)
      =ᶠ[𝓝 ((0 : FieldSpace p), v₂)] fun w ↦ ∑ g : Fin p, paramG2 W w b g *
        partial1 (partial1 (partial1 (hatLambda2 W U) r) e) g (paramHatGrad W w) +
      ∑ g : Fin p, ∑ h : Fin p, paramG3 W w b g h *
        partial2 (partial1 (partial1 (hatLambda2 W U) r) e) g h (paramHatGrad W w) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hv₂) fun w hw ↦
      partial1_effMass2_comp_paramHatGrad hU_open hU_conv hW hhess hSch hw b e r
  have hk_diff (e : Fin p) := ((DifferentiableAt.fun_sum fun g _ ↦ (hG2 b g).fun_mul
    (diff_comp (hp111_at e g) hhat_diff)).add (DifferentiableAt.fun_sum fun g _ ↦
      DifferentiableAt.fun_sum fun h _ ↦ (hG3 b g h).fun_mul
        (diff_comp (hp211_at e g h) hhat_diff))).congr_of_eventuallyEq (hev_k e)
  have hp21_sm (e f : Fin p) := contDiffOn_partial2 himg (m := 2) hhat_p1 e f
  have hp21_at (e f : Fin p) := diffAt_of_contDiffOn himg (by norm_num) (hp21_sm e f) hhat_mem
  have hg4_cont (e f : Fin p) :=
    ((contDiffOn_paramG4_zero hU_open hW a e f b).contDiffAt (hU_open.mem_nhds hv₂)).continuousAt
  have hl_cont (e f : Fin p) :=
    continuousAt_partial1_comp_paramHatGrad hU_open hU_conv hW hhess hSch (hp21_sm e f) hv₂ b
  have hs3_term (e f : Fin p) := (hasFDerivAt_mul_of_eq_zero (hg4_cont e f)
    (diff_comp (hp21_at e f) hhat_diff).hasFDerivAt (hp12_zero e f)).differentiableAt
  have hev : (fun _ : ParamSpace p ↦ (0 : ℝ)) =ᶠ[𝓝 ((0 : FieldSpace p), v₂)] fun w ↦
      -∑ e : Fin p, paramG3 W w a e b * effMass2 W U (paramHatGrad W w) e r -
      ∑ e : Fin p, paramG2 W w a e * partial1 (fun u ↦ effMass2 W U (paramHatGrad W u) e r) b w -
      ∑ e : Fin p, ∑ f : Fin p, paramG4 W w a e f b *
        partial2 (partial1 (hatLambda2 W U) r) e f (paramHatGrad W w) -
      ∑ e : Fin p, ∑ f : Fin p, paramG3 W w a e f *
        partial1 (fun u ↦ partial2 (partial1 (hatLambda2 W U) r) e f (paramHatGrad W u)) b w :=
    Filter.eventually_of_mem (hU_open.mem_nhds hv₂) fun w hw ↦
      first_deriv_second_inverse_11_repaired hU_open hU_conv hW hhess hSch hw a b r
  have h0 := partial1_congr_of_eventuallyEq hev d
  rw [partial1_const, partial1_sub4 (DifferentiableAt.fun_sum fun e _ ↦ (hG3 a e b).fun_mul
        (heff_d e)) (DifferentiableAt.fun_sum fun e _ ↦ (hG2 a e).fun_mul (hk_diff e))
      (DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦ hs3_term e f)
      (DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
        diff_mul_left_zero (hG3 a e f) (hl_cont e f) (hg3 a e f)),
    partial1_sum_mul_left_zero _ _ (fun e ↦ hG3 a e b) (fun e ↦ (heff_d e).continuousAt)
      (fun e ↦ hg3 a e b), partial1_sum_mul_right_zero _ _ (fun e ↦ (hG2 a e).continuousAt)
      hk_diff (fun e ↦ partial1_effMass2_comp_paramHatGrad_at_v1_zero hU_open hU_conv hU_neg
        hW_even hW hhess hSch hv₂ b e r), partial1_sum2_mul_right_zero _ _ hg4_cont
      (fun e f ↦ diff_comp (hp21_at e f) hhat_diff) hp12_zero,
    partial1_sum2_mul_left_zero _ _ (fun e f ↦ hG3 a e f) hl_cont (fun e f ↦ hg3 a e f)] at h0
  have ht2_k (e : Fin p) :
      partial1 (fun w ↦ partial1 (fun u ↦ effMass2 W U (paramHatGrad W u) e r) b w) d (0, v₂) =
      ∑ g : Fin p, ∑ h : Fin p, paramG2 W (0, v₂) b g * paramG2 W (0, v₂) d h *
        partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) r) e) g) h
          (paramHatGrad W (0, v₂)) + ∑ g : Fin p, ∑ h : Fin p, paramG4 W (0, v₂) b g h d *
        partial2 (partial1 (partial1 (hatLambda2 W U) r) e) g h (paramHatGrad W (0, v₂)) := by
    rw [partial1_congr_of_eventuallyEq (hev_k e) d, partial1_add
        (DifferentiableAt.fun_sum fun g _ ↦ (hG2 b g).fun_mul (diff_comp (hp111_at e g)
          hhat_diff)) (DifferentiableAt.fun_sum fun g _ ↦ DifferentiableAt.fun_sum fun h _ ↦
          (hG3 b g h).fun_mul (diff_comp (hp211_at e g h) hhat_diff)),
      partial1_sum_mul_right_zero _ _ (fun g ↦ (hG2 b g).continuousAt)
        (fun g ↦ diff_comp (hp111_at e g) hhat_diff) (fun g ↦ hp111_zero e g),
      partial1_sum2_mul_left_zero _ _ (fun g h ↦ hG3 b g h)
        (fun g h ↦ (diff_comp (hp211_at e g h) hhat_diff).continuousAt) (fun g h ↦ hg3 b g h)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ ↦ ?_) (by simp only [paramG4_def])
    rw [partial1_comp_at_v1_zero hU_open hU_neg hW_even hW3 hSch hv₂ (hp111_at e g) d,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hp21_p1 (e f x : Fin p) : partial1 (fun w ↦ partial2 (partial1 (hatLambda2 W U) r) e f
      (paramHatGrad W w)) x (0, v₂) = ∑ h : Fin p, paramG2 W (0, v₂) x h *
      partial1 (partial2 (partial1 (hatLambda2 W U) r) e f) h (paramHatGrad W (0, v₂)) :=
    partial1_comp_at_v1_zero hU_open hU_neg hW_even hW3 hSch hv₂ (hp21_at e f) x
  have heff_entry (e : Fin p) : effMass2 W U (paramHatGrad W (0, v₂)) e r =
      -(paramG2Matrix W (0, v₂))⁻¹ e r := by
    simpa [effMass2Matrix_apply] using congrFun (congrFun
      (effMass2Matrix_eq_neg_inv_paramG2Matrix hU_open hU_conv hW3 hhess hSch hv₂ hg3) e) r
  simp_rw [← paramG4_def, ht2_k, hp21_p1 _ _ d, hp21_p1 _ _ b, heff_entry, mul_neg, mul_add,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, ← mul_assoc, neg_neg] at h0
  linarith

private lemma sum4_swap_r_to_3 {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ r : Fin p, ∑ e : Fin p, ∑ f : Fin p, ∑ h : Fin p, F e f r h) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p, F e f g h := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_swap_front2 {α : Type*} [AddCommMonoid α]
    (F : Fin p → Fin p → Fin p → Fin p → α) :
    (∑ i : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ f : Fin p, F i j e f) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ i : Fin p, ∑ j : Fin p, F i j e f := by
  simp_rw [show ∀ i : Fin p, (∑ j : Fin p, ∑ e : Fin p, ∑ f : Fin p, F i j e f) =
    ∑ e : Fin p, ∑ f : Fin p, ∑ j : Fin p, F i j e f from
    fun i ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma connectedGreen4_ht34_aux {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a x y c : Fin p) :
    (∑ r : Fin p, (∑ e : Fin p, ∑ f : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a e f x * paramG2 W (0, v₂) y h *
          partial1 (partial2 (partial1 (hatLambda2 W U) r) e f) h (paramHatGrad W (0, v₂))) *
        paramG2 W (0, v₂) r c) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a x e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h y := by
  have hW_at4 : ContDiffAt ℝ 4 W (0, v₂) := hW.contDiffAt (hU_open.mem_nhds hv₂)
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  simp_rw [Finset.sum_mul]
  rw [sum4_swap_r_to_3 (fun e f g h ↦ paramG4 W (0, v₂) a e f x * paramG2 W (0, v₂) y h *
    partial1 (partial2 (partial1 (hatLambda2 W U) g) e f) h (paramHatGrad W (0, v₂)) *
    paramG2 W (0, v₂) g c)]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
    Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [partial1_partial2_comm (contDiffAt_partial1 (m := 2)
      ((hhat.contDiffAt (himg.mem_nhds ⟨(0, v₂), hv₂, rfl⟩)).of_le (by norm_num)) g) h e f,
    paramG4_swap₃₄ hW_at4 a e f x, paramG4_swap₂₃ hW_at4 a e x f,
    paramG2_symm (hW_at4.of_le (by norm_num)) y h]; ring

/-- Eq. (31) (`eq:mybeta-4`): expresses `G₄^{abcd}` at `z = (0, v₂)` in an even theory
in terms of `G₂`, `G₄`, and derivatives of `hatLambda2`. -/
theorem connectedGreen4_via_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    paramG4 W (0, v₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
          partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) e) f) g) h
            (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) b d e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g a * paramG2 W (0, v₂) h c +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a b e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a d e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h b := by
  have hW_at4 : ContDiffAt ℝ 4 W (0, v₂) := hW.contDiffAt (hU_open.mem_nhds hv₂)
  have hW_at2 : ContDiffAt ℝ 2 W (0, v₂) := hW_at4.of_le (by norm_num)
  have hdelta (e c' : Fin p) : (∑ r : Fin p,
      (paramG2Matrix W (0, v₂))⁻¹ e r * paramG2 W (0, v₂) r c') = if e = c' then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, paramG2Matrix_apply] using congrFun (congrFun
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
        (paramG2Matrix_posDef hW_at2 (hhess (0, v₂) hv₂)).det_pos.ne')) e) c'
  obtain ⟨himg, hhat_sm⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hhat_mem : paramHatGrad W (0, v₂) ∈ paramHatGrad W '' U := ⟨(0, v₂), hv₂, rfl⟩
  have hsum := congrArg (Finset.sum Finset.univ) (funext fun r ↦ congrArg
    (· * paramG2 W (0, v₂) r c)
    (second_deriv_inv11_step hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ a b d r))
  have hlhs : (∑ r : Fin p, (∑ e : Fin p, paramG4 W (0, v₂) a e b d *
      (paramG2Matrix W (0, v₂))⁻¹ e r) * paramG2 W (0, v₂) r c) = paramG4 W (0, v₂) a b c d := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hdelta _ c, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    simp [(paramG4_swap₂₃ hW_at4 a b c d).symm]
  have ht1 : (∑ r : Fin p, (∑ e : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b g * paramG2 W (0, v₂) d h *
        partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) r) e) g) h
          (paramHatGrad W (0, v₂))) * paramG2 W (0, v₂) r c) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
          partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) e) f) g) h
            (paramHatGrad W (0, v₂)) * paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h d := by
    simp_rw [Finset.sum_mul]
    rw [sum4_swap_r_to_3 (fun e f g h ↦ paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
      paramG2 W (0, v₂) d h * partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) g) e) f) h
        (paramHatGrad W (0, v₂)) * paramG2 W (0, v₂) g c)]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        rw [partial1_four_swap₁₂ himg hhat_sm hhat_mem g e f h,
          partial1_four_swap₂₃ himg hhat_sm hhat_mem e g f h, paramG2_symm hW_at2 d h]; ring
  have ht2 : (∑ r : Fin p, (∑ e : Fin p, ∑ g : Fin p, ∑ h : Fin p,
      paramG2 W (0, v₂) a e * paramG4 W (0, v₂) b g h d *
        partial2 (partial1 (partial1 (hatLambda2 W U) r) e) g h (paramHatGrad W (0, v₂))) *
        paramG2 W (0, v₂) r c) =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) b d e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g a * paramG2 W (0, v₂) h c := by
    simp_rw [Finset.sum_mul]
    rw [sum4_swap_front2 (fun r g e f ↦ paramG2 W (0, v₂) a g * paramG4 W (0, v₂) b e f d *
      partial2 (partial1 (partial1 (hatLambda2 W U) r) g) e f (paramHatGrad W (0, v₂)) *
      paramG2 W (0, v₂) r c)]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [partial2_congr_of_eventuallyEq (Filter.eventually_of_mem (himg.mem_nhds hhat_mem)
        fun w hw ↦ partial1_partial1_comm
          ((hhat_sm.contDiffAt (himg.mem_nhds hw)).of_le (by norm_num)) h g) e f,
      paramG4_swap₃₄ hW_at4 b e f d, paramG4_swap₂₃ hW_at4 b e d f, paramG2_symm hW_at2 a g]
    ring
  simp only [add_mul, Finset.sum_add_distrib] at hsum
  rwa [hlhs, ht1, ht2, connectedGreen4_ht34_aux hU_open hU_conv hW hhess hSch hv₂ a b d c,
    connectedGreen4_ht34_aux hU_open hU_conv hW hhess hSch hv₂ a d b c] at hsum

/-- Repaired Eq. (29) (`eq:second-derivative-mybeta-2`) expressed via `B := -(effMass2Matrix)⁻¹`
at `z = (0, v₂)` for an even theory. -/
theorem second_deriv_paramG2_repaired {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    let B := -(effMass2Matrix W U (paramHatGrad W (0, v₂)))⁻¹
    paramG4 W (0, v₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        B a e * paramG2 W (0, v₂) b f *
          partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) e) f) g) h
            (paramHatGrad W (0, v₂)) *
          B g c * paramG2 W (0, v₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) b d e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          B g a * B h c +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a b e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          B g c * paramG2 W (0, v₂) h d +
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a d e f *
          partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) *
          B g c * paramG2 W (0, v₂) h b := by
  intro B
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hB : B = paramG2Matrix W (0, v₂) := by
    rw [show B = -(effMass2Matrix W U (paramHatGrad W (0, v₂)))⁻¹ from rfl,
      inv_effMass2Matrix_eq_neg_paramG2Matrix_of_g3_zero hU_open hU_conv hW3 hhess hSch hv₂
        (paramG3_zero_of_isEvenInV1 hU_open hU_neg hW_even hW3 hv₂), neg_neg]
  simp_rw [show ∀ i j, B i j = paramG2 W (0, v₂) i j from
    fun i j ↦ by rw [hB, paramG2Matrix_apply]]
  exact connectedGreen4_via_hatLambda2 hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ a b c d

end RepairedDerivativesEq30

/-! ### 3. Appendix B: Off-Diagonal Inverse Relation and Mixed Third Derivative (Eq. 32) -/

section OffDiagonalAndEq32

variable {p : ℕ}

/-- Eq. (43) (`eq:offDiagonalIntermediateStep`): first derivative of the off-diagonal inverse
identity `0 = ∂₁ᵃ V₂^{cd} = ∂₁ᵃ (-2 ∂₂^{cd} \hat{Λ}₂)` at a general point `z ∈ U`. -/
theorem off_diagonal_first_deriv {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 3 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (a c d : Fin p) :
    0 = -2 * ∑ e : Fin p, paramG2 W z a e *
        partial1 (partial2 (hatLambda2 W U) c d) e (paramHatGrad W z) -
      2 * ∑ e : Fin p, ∑ f : Fin p, paramG3 W z a e f *
        partial2 (partial2 (hatLambda2 W U) c d) e f (paramHatGrad W z) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  obtain ⟨_, himg, _, _, hinv_grad, _⟩ :=
    paramHatGrad_diffeo hU_open hU_conv (n := 2) (by norm_num) hW hhess hSch
  have hev : (fun w ↦ -2 * partial2 (hatLambda2 W U) c d (paramHatGrad W w)) =ᶠ[𝓝 z]
      fun w ↦ (w.2 : Matrix (Fin p) (Fin p) ℝ) c d :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz) fun w hw ↦ by
      have haw : alphaOfBeta (paramHatGrad W w) ∈ paramGrad W '' U := by
        rw [alphaOfBeta_paramHatGrad hSch hw (hW2.contDiffAt (hU_open.mem_nhds hw))]
        exact ⟨w, hw, rfl⟩
      dsimp only; rw [partial2_hatLambda2 hU_open hU_conv hW2 hhess haw c d, hinv_grad w hw]; ring
  have hp2_diff := diffAt_of_contDiffOn himg (by norm_num) (contDiffOn_partial2 himg (m := 2)
    (contDiffOn_hatLambda2_paramHatGrad hU_open hU_conv (n := 2) (by norm_num) hW hhess hSch) c d)
    ⟨z, hz, rfl⟩
  have h0 := partial1_congr_of_eventuallyEq hev a
  rw [partial1_coord2, partial1_const_mul,
    partial1_comp_paramHatGrad hU_open hW hSch hz hp2_diff a] at h0; linarith

/-- Appendix B (`Paper.tex` L862–868): second derivative of the off-diagonal inverse identity at
`z = (0, v₂)` for an even theory. -/
theorem off_diagonal_second_deriv_hatLambda2 {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    0 = 2 * ∑ e : Fin p, ∑ f : Fin p, paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
        partial1 (partial1 (partial2 (hatLambda2 W U) c d) e) f (paramHatGrad W (0, v₂)) +
      2 * ∑ e : Fin p, ∑ f : Fin p, paramG4 W (0, v₂) a b e f *
        partial2 (partial2 (hatLambda2 W U) c d) e f (paramHatGrad W (0, v₂)) := by
  have hW3 : ContDiffOn ℝ 3 W U := hW.of_le (by norm_num)
  have hW_at4 : ContDiffAt ℝ 4 W (0, v₂) := hW.contDiffAt (hU_open.mem_nhds hv₂)
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  have hhat_mem : paramHatGrad W (0, v₂) ∈ paramHatGrad W '' U := ⟨(0, v₂), hv₂, rfl⟩
  have hg3 := paramG3_zero_of_isEvenInV1 hU_open hU_neg hW_even hW3 hv₂
  have hhat_diff := diff_paramHatGrad hU_open hW3 hSch hv₂
  have hp12_at (e : Fin p) := diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial1 himg (m := 2) (contDiffOn_partial2 himg (m := 3) hhat c d) e) hhat_mem
  have hp22_at (e f : Fin p) := diffAt_of_contDiffOn himg (by norm_num)
    (contDiffOn_partial2 himg (m := 2) (contDiffOn_partial2 himg (m := 3) hhat c d) e f) hhat_mem
  have hev : (fun _ : ParamSpace p ↦ (0 : ℝ)) =ᶠ[𝓝 ((0 : FieldSpace p), v₂)]
      fun w ↦ -2 * ∑ e : Fin p, paramG2 W w a e *
          partial1 (partial2 (hatLambda2 W U) c d) e (paramHatGrad W w) -
        2 * ∑ e : Fin p, ∑ f : Fin p, paramG3 W w a e f *
          partial2 (partial2 (hatLambda2 W U) c d) e f (paramHatGrad W w) :=
    Filter.eventually_of_mem (hU_open.mem_nhds hv₂) fun w hw ↦
      off_diagonal_first_deriv hU_open hU_conv hW3 hhess hSch hw a c d
  have h0 := partial1_congr_of_eventuallyEq hev b
  rw [partial1_const, partial1_sub ((DifferentiableAt.fun_sum fun e _ ↦
        (diff_paramG2 hU_open hW hv₂ a e).fun_mul (diff_comp (hp12_at e) hhat_diff)).const_mul
        (-2)) ((DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
        (diff_paramG3 hU_open hW hv₂ a e f).fun_mul (diff_comp (hp22_at e f) hhat_diff)).const_mul
        2), partial1_const_mul, partial1_const_mul,
    partial1_sum_mul_right_zero _ _ (fun e ↦ (diff_paramG2 hU_open hW hv₂ a e).continuousAt)
      (fun e ↦ diff_comp (hp12_at e) hhat_diff)
      (fun e ↦ hatLambda2_p12_zero hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ e c d),
    partial1_sum2_mul_left_zero _ _ (diff_paramG3 hU_open hW hv₂ a)
      (fun e f ↦ (diff_comp (hp22_at e f) hhat_diff).continuousAt) (fun e f ↦ hg3 a e f)] at h0
  have ht1_e (e : Fin p) : paramG2 W (0, v₂) a e * partial1 (fun w ↦
      partial1 (partial2 (hatLambda2 W U) c d) e (paramHatGrad W w)) b (0, v₂) =
      ∑ f : Fin p, paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
        partial1 (partial1 (partial2 (hatLambda2 W U) c d) e) f (paramHatGrad W (0, v₂)) := by
    rw [partial1_comp_at_v1_zero hU_open hU_neg hW_even hW3 hSch hv₂ (hp12_at e) b,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring
  have hg4 (e f : Fin p) : partial1 (fun w ↦ paramG3 W w a e f) b (0, v₂) =
      paramG4 W (0, v₂) a b e f := by
    rw [← paramG4_def, paramG4_swap₃₄ hW_at4 a e f b, paramG4_swap₂₃ hW_at4 a e b f]
  simp_rw [ht1_e, hg4] at h0; linarith

private lemma partial2_partial2_hatLambda2_eq_sub {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {z : ParamSpace p} (hz : z ∈ U) (c d e f : Fin p) :
    partial2 (partial2 (hatLambda2 W U) c d) e f (paramHatGrad W z) =
      partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W z) - (1 / 4 : ℝ) *
        ((paramG2Matrix W z)⁻¹ e c * (paramG2Matrix W z)⁻¹ f d +
         (paramG2Matrix W z)⁻¹ e d * (paramG2Matrix W z)⁻¹ f c) := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at2 : ContDiffAt ℝ 2 W z := hW2.contDiffAt (hU_open.mem_nhds hz)
  have hy_pd : ((paramHatGrad W z).2 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    rw [paramHatGrad_snd_coe hW_at2]; exact paramG2Matrix_posDef hW_at2 (hhess z hz)
  have hy_pre : alphaOfBeta (paramHatGrad W z) ∈ paramGrad W '' U := by
    rw [alphaOfBeta_paramHatGrad hSch hz hW_at2]; exact ⟨z, hz, rfl⟩
  have hop_pd := isOpen_lambda2IntDomain hU_open hU_conv hW2 hhess
  have hev_p2 : partial2 (hatLambda2 W U) c d =ᶠ[𝓝 (paramHatGrad W z)]
      fun y ↦ partial2 (Lambda2Int W U) c d y + partial2 halfLogDet c d y :=
    Filter.eventually_of_mem (hop_pd.mem_nhds ⟨hy_pre, hy_pd⟩) fun y hy ↦ by
      have hlog := (contDiffAt_halfLogDet (r := 1) hy.2).differentiableAt one_ne_zero
      have hhat := diffAt_of_contDiffOn (isOpen_preimage_paramGrad' hU_open hU_conv hW2 hhess)
        (by norm_num) (contDiffOn_hatLambda2 hU_open hU_conv (n := 1) le_rfl (by simpa using hW2)
          hhess) hy.1
      have hInt : DifferentiableAt ℝ (Lambda2Int W U) y := by
        rw [show Lambda2Int W U = fun w ↦ hatLambda2 W U w - halfLogDet w from
          funext (Lambda2Int_def W U)]; exact hhat.sub hlog
      rw [show hatLambda2 W U = fun w ↦ Lambda2Int W U w + halfLogDet w from
        funext fun w ↦ by rw [Lambda2Int_def]; ring, partial2_add hInt hlog]
  have hInt_p2 := diffAt_of_contDiffOn hop_pd (by norm_num) (contDiffOn_partial2 hop_pd
    (contDiffOn_Lambda2Int hU_open hU_conv (n := 2) (by norm_num)
      (by simpa using hW.of_le (by norm_num)) hhess) c d) ⟨hy_pre, hy_pd⟩
  have hlog_p2 := (contDiffAt_partial2_top (contDiffAt_halfLogDet (r := ∞) hy_pd) c
    d).differentiableAt (by simp)
  rw [partial2_congr_of_eventuallyEq hev_p2, partial2_add hInt_p2 hlog_p2,
    partial2_partial2_halfLogDet hy_pd e f c d, paramHatGrad_snd_coe hW_at2]; ring

private lemma g4_inv_contraction {W : ParamSpace p → ℝ} {z : ParamSpace p}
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
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [paramG4_swap₃₄ hW a b]; ring
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, h2]; ring

/-- Appendix B (`Paper.tex` L870–886, repaired `1/2` factor): off-diagonal second derivative split
into `Lambda2Int` and `halfLogDet` inverse propagators. -/
theorem off_diagonal_second_deriv {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    0 = ∑ e : Fin p, ∑ f : Fin p, paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
        partial1 (partial1 (partial2 (hatLambda2 W U) c d) e) f (paramHatGrad W (0, v₂)) -
      (1 / 2 : ℝ) * ∑ e : Fin p, ∑ f : Fin p, paramG4 W (0, v₂) a b e f *
        (paramG2Matrix W (0, v₂))⁻¹ e c * (paramG2Matrix W (0, v₂))⁻¹ f d +
      ∑ e : Fin p, ∑ f : Fin p, paramG4 W (0, v₂) a b e f *
        partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W (0, v₂)) := by
  have h2 :=
    off_diagonal_second_deriv_hatLambda2 hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ a b c d
  simp_rw [partial2_partial2_hatLambda2_eq_sub hU_open hU_conv hW hhess hSch hv₂ c d, mul_sub,
    Finset.sum_sub_distrib, mul_left_comm _ (1 / 4 : ℝ), ← Finset.mul_sum] at h2
  rw [g4_inv_contraction (hW.contDiffAt (hU_open.mem_nhds hv₂)) a b c d] at h2
  linarith

private lemma matrix_bilin_eq_zero_of_posDef {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef)
    (H : Fin p → Fin p → ℝ)
    (hpair : ∀ i j : Fin p, (∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) = 0)
    (a b : Fin p) : H a b = 0 := by
  have hdelta (x y : Fin p) : (∑ k : Fin p, A⁻¹ x k * A k y) = if x = y then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
      (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')) x) y
  have h0 : (∑ e : Fin p, ∑ f : Fin p,
      (∑ i : Fin p, A⁻¹ a i * A i e) * (∑ j : Fin p, A⁻¹ b j * A j f) * H e f) = 0 := by
    have hp : (∑ i : Fin p, ∑ j : Fin p,
        A⁻¹ a i * A⁻¹ b j * ∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hpair i j, mul_zero]
    have h1 : (∑ i : Fin p, ∑ j : Fin p, A⁻¹ a i * A⁻¹ b j *
          ∑ e : Fin p, ∑ f : Fin p, A i e * A j f * H e f) =
        ∑ i : Fin p, ∑ j : Fin p, ∑ e : Fin p, ∑ f : Fin p,
          A⁻¹ a i * A i e * (A⁻¹ b j * A j f) * H e f :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hp, h1, sum4_swap_front2]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [hdelta] at h0
  rw [Finset.sum_eq_single a (fun _ _ he ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [he.symm])
      (by simp), Finset.sum_eq_single b (fun _ _ hf ↦ by simp [hf.symm]) (by simp)] at h0
  simpa using h0

/-- Swapped-order form of Eq. (32) / Eq. (46) (`eq:irreducible-vertex-12`):
`∂₁ᵃ ∂₁ᵇ ∂₂^{cd} \hat{Λ}₂ = 2 ∂₂^{ab} ∂₂^{cd} Λ₂^{int}` at `paramHatGrad W (0, v₂)`. -/
theorem mixed_third_deriv_eq_two_partial2_lambda2Int_swapped {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    partial1 (partial1 (partial2 (hatLambda2 W U) c d) a) b (paramHatGrad W (0, v₂)) =
      2 * partial2 (partial2 (Lambda2Int W U) c d) a b (paramHatGrad W (0, v₂)) := by
  let H : Fin p → Fin p → ℝ := fun e f ↦
    partial1 (partial1 (partial2 (hatLambda2 W U) c d) e) f (paramHatGrad W (0, v₂)) -
      2 * partial2 (partial2 (Lambda2Int W U) c d) e f (paramHatGrad W (0, v₂))
  have hpair (i j : Fin p) : (∑ e : Fin p, ∑ f : Fin p,
      paramG2Matrix W (0, v₂) i e * paramG2Matrix W (0, v₂) j f * H e f) = 0 := by
    have hoff :=
      off_diagonal_second_deriv hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ i j c d
    have hbse := betheSalpeter_of_even hU_open hU_conv hU_neg
      ((IsEvenInV1_iff W U).mp hW_even) hW hhess hSch hv₂ i j c d
    have hdc : partial2 (Lambda2Int W U) d c = partial2 (Lambda2Int W U) c d :=
      funext fun w ↦ partial2_Lambda2Int_symm W U w d c
    rw [hdc] at hbse; rw [hbse] at hoff
    simp only [H, paramG2Matrix_apply, mul_sub, Finset.sum_sub_distrib, mul_left_comm,
      ← Finset.mul_sum]; linarith
  exact sub_eq_zero.mp (matrix_bilin_eq_zero_of_posDef
    (paramG2Matrix_posDef ((hW.of_le (by norm_num)).contDiffAt (hU_open.mem_nhds hv₂))
      (hhess (0, v₂) hv₂)) H hpair a b)

/-- Eq. (32) / Eq. (46) (`eq:irreducible-vertex-12`): mixed third derivative of `hatLambda2`
equals twice the second `partial2` derivative of `Lambda2Int` at `z = (0, v₂)` in an even
theory. -/
theorem mixed_third_deriv_eq_two_partial2_lambda2Int {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    partial2 (partial1 (partial1 (hatLambda2 W U) a) b) c d (paramHatGrad W (0, v₂)) =
      2 * partial2 (partial2 (Lambda2Int W U) c d) a b (paramHatGrad W (0, v₂)) := by
  obtain ⟨himg, hhat⟩ := hatImg_isOpen_and_sm hU_open hU_conv hW hhess hSch
  rw [partial2_partial1_partial1_comm himg (hhat.of_le (by norm_num)) ⟨(0, v₂), hv₂, rfl⟩ a b c d]
  exact mixed_third_deriv_eq_two_partial2_lambda2Int_swapped hU_open hU_conv hU_neg hW_even hW
    hhess hSch hv₂ a b c d

/-- Eq. (32) evaluated directly at any `(0, G₂) ∈ hatDomain W U` in an even theory. -/
theorem mixed_third_deriv_eq_two_partial2_lambda2Int_of_hatDomain {W : ParamSpace p → ℝ}
    {U : Set (ParamSpace p)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U) (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {G₂ : SymMat p} (hG₂ : ((0 : FieldSpace p), G₂) ∈ hatDomain W U)
    (a b c d : Fin p) :
    partial2 (partial1 (partial1 (hatLambda2 W U) a) b) c d (0, G₂) =
      2 * partial2 (partial2 (Lambda2Int W U) c d) a b (0, G₂) := by
  obtain ⟨_, _, _, hinv_mem, _, _⟩ :=
    paramHatGrad_diffeo hU_open hU_conv (n := 3) (by norm_num) hW hhess hSch
  obtain ⟨hinv_u, hhat_eq⟩ := hinv_mem ((0 : FieldSpace p), G₂) (by rwa [← hatDomain_def])
  have hz_eq : ((0 : FieldSpace p), (invHatGrad W U (0, G₂)).2) = invHatGrad W U (0, G₂) :=
    Prod.ext (invHatGrad_at_v1_zero_fst hU_open hU_conv hU_neg hW_even (hW.of_le (by norm_num))
      hhess hSch hG₂).symm rfl
  rw [← (by rw [hz_eq, hhat_eq] : paramHatGrad W (0, (invHatGrad W U (0, G₂)).2) = (0, G₂))]
  exact mixed_third_deriv_eq_two_partial2_lambda2Int hU_open hU_conv hU_neg hW_even hW hhess hSch
    (hz_eq ▸ hinv_u) a b c d

end OffDiagonalAndEq32

/-! ### 4. Main Theorem: The Parquet Equation (Eq. 33) -/

section ParquetEquation

variable {p : ℕ}

/-- All fourth-order `partial1` derivatives of `hatLambda2` and `Lambda2Int` coincide on the
positive-definite `Lambda2Int` domain because `partial1 halfLogDet = 0`. -/
theorem partial1_four_hatLambda2_eq_Lambda2Int {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U)
    (hy_pd : (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (e f g h : Fin p) :
    partial1 (partial1 (partial1 (partial1 (hatLambda2 W U) e) f) g) h y =
      partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h y := by
  have hev1 : partial1 (hatLambda2 W U) e =ᶠ[𝓝 y] partial1 (Lambda2Int W U) e :=
    Filter.eventually_of_mem ((isOpen_lambda2IntDomain hU_open hU_conv hW hhess).mem_nhds
      ⟨hy, hy_pd⟩) fun _ hw ↦ (partial1_Lambda2Int hU_open hU_conv hW hhess hw.1 hw.2 e).symm
  have hev2 : partial1 (partial1 (hatLambda2 W U) e) f =ᶠ[𝓝 y]
      partial1 (partial1 (Lambda2Int W U) e) f :=
    hev1.eventuallyEq_nhds.mono fun _ hw ↦ partial1_congr_of_eventuallyEq hw f
  exact partial1_congr_of_eventuallyEq
    (hev2.eventuallyEq_nhds.mono fun _ hw ↦ partial1_congr_of_eventuallyEq hw g) h

/-- Symmetry of second-order `partial2` derivatives of `Lambda2Int` on its domain. -/
theorem partial2_partial2_Lambda2Int_comm {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hW : ContDiffOn ℝ 2 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    {y : ParamSpace p} (hy : alphaOfBeta y ∈ paramGrad W '' U)
    (hy_pd : (y.2 : Matrix (Fin p) (Fin p) ℝ).PosDef) (a b c d : Fin p) :
    partial2 (partial2 (Lambda2Int W U) a b) c d y =
      partial2 (partial2 (Lambda2Int W U) c d) a b y :=
  partial2_partial2_comm
    ((contDiffOn_Lambda2Int hU_open hU_conv (n := 1) le_rfl (by simpa using hW)
      hhess).contDiffAt ((isOpen_lambda2IntDomain hU_open hU_conv hW hhess).mem_nhds ⟨hy, hy_pd⟩))
    a b c d

/-- **Main Theorem — The Parquet Equation (`eq:parquet-equation`, Eq. 33)**:
for an even theory at zero source field `z = (0, v₂) ∈ U`, the connected 4-point Green's
function `G₄^{abcd}` decomposes into the fully 2PI vertex `∂₁⁴ Λ₂^{int}` dressed by four
propagators `G₂`, plus the three two-particle reducible channels with factor `2`. -/
theorem parquetEquation {W : ParamSpace p → ℝ} {U : Set (ParamSpace p)}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_neg : ∀ z ∈ U, (-z.1, z.2) ∈ U)
    (hW_even : IsEvenInV1 W U) (hW : ContDiffOn ℝ 4 W U)
    (hhess : ∀ z ∈ U, ∀ h ≠ 0, 0 < fderiv ℝ (fun y ↦ fderiv ℝ W y h) z h)
    (hSch : HasSchwinger2Rel W U) {v₂ : SymMat p} (hv₂ : ((0 : FieldSpace p), v₂) ∈ U)
    (a b c d : Fin p) :
    paramG4 W (0, v₂) a b c d =
      ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG2 W (0, v₂) a e * paramG2 W (0, v₂) b f *
          partial1 (partial1 (partial1 (partial1 (Lambda2Int W U) e) f) g) h
            (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) b d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g a * paramG2 W (0, v₂) h c +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a b e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h d +
      2 * ∑ e : Fin p, ∑ f : Fin p, ∑ g : Fin p, ∑ h : Fin p,
        paramG4 W (0, v₂) a d e f *
          partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, v₂)) *
          paramG2 W (0, v₂) g c * paramG2 W (0, v₂) h b := by
  have hW2 : ContDiffOn ℝ 2 W U := hW.of_le (by norm_num)
  have hW_at2 : ContDiffAt ℝ 2 W (0, v₂) := hW2.contDiffAt (hU_open.mem_nhds hv₂)
  have hy_pre : alphaOfBeta (paramHatGrad W (0, v₂)) ∈ paramGrad W '' U := by
    rw [alphaOfBeta_paramHatGrad hSch hv₂ hW_at2]; exact ⟨(0, v₂), hv₂, rfl⟩
  have hy_pd : ((paramHatGrad W (0, v₂)).2 : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    rw [paramHatGrad_snd_coe hW_at2]; exact paramG2Matrix_posDef hW_at2 (hhess (0, v₂) hv₂)
  have h4 :=
    connectedGreen4_via_hatLambda2 hU_open hU_conv hU_neg hW_even hW hhess hSch hv₂ a b c d
  have hp3 (g h e f : Fin p) :
      partial2 (partial1 (partial1 (hatLambda2 W U) g) h) e f (paramHatGrad W (0, v₂)) =
      2 * partial2 (partial2 (Lambda2Int W U) g h) e f (paramHatGrad W (0, v₂)) := by
    rw [mixed_third_deriv_eq_two_partial2_lambda2Int hU_open hU_conv hU_neg hW_even hW hhess hSch
        hv₂ g h e f,
      partial2_partial2_Lambda2Int_comm hU_open hU_conv hW2 hhess hy_pre hy_pd e f g h]
  simp_rw [partial1_four_hatLambda2_eq_Lambda2Int hU_open hU_conv hW2 hhess hy_pre hy_pd, hp3]
    at h4
  rw [h4]; simp only [Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_ <;>
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦
      Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by ring

end ParquetEquation

end Papers.arxiv_2305_16050
