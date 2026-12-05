module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Papers.arxiv_2303_08164.BoxConstraints

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Online Feedback Optimization Controller and Persistent Excitation Modifications

Formalization of Section V (`\label{sec:feedbackOptimization}`, lines 330–405) of Domínguez-García,
Zholbaryssov, Amuda, and Ajala, *An Online Feedback Optimization Approach to Voltage Regulation in
Inverter-Based Power Distribution Networks* (`arXiv:2303.08164v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Basic online feedback controller**: `Papers.arxiv_2303_08164.onlineFeedbackBasicStep`, box
   feasibility `Papers.arxiv_2303_08164.onlineFeedbackBasicStep_mem_box`, and the incremental
   reformulation `Papers.arxiv_2303_08164.onlineFeedbackBasicStep_eq_add`.
2. **Modifications M1 and M2**: `Papers.arxiv_2303_08164.m1Disturbance`,
   `Papers.arxiv_2303_08164.modifiedStepTilde`, shifted projection identity
   `Papers.arxiv_2303_08164.modifiedStepTilde_eq_sub`, shrunk incremental box bounds
   `Papers.arxiv_2303_08164.shrunkIncrement_mem_nonpos_nonneg`, box inclusion
   `Papers.arxiv_2303_08164.shrunkBox_subset_incrementBox`, and feasibility
   `Papers.arxiv_2303_08164.modifiedStepTilde_mem_incrementBox`.
3. **Modification M3 persistent-excitation controller**:
   `Papers.arxiv_2303_08164.onlineFeedbackNext` with branch evaluations
   `Papers.arxiv_2303_08164.onlineFeedbackNext_true` and
   `Papers.arxiv_2303_08164.onlineFeedbackNext_false`, feasibility guarantees
   `Papers.arxiv_2303_08164.onlineFeedbackNext_true_mem_box`,
   `Papers.arxiv_2303_08164.onlineFeedbackNext_false_mem_box`, and
   `Papers.arxiv_2303_08164.onlineFeedbackNext_mem_box`, plus headroom existence
   `Papers.arxiv_2303_08164.exists_pos_nullSpace_bound_of_shrunk`.
4. **Row-space and null-space orthogonal decomposition**: `Papers.arxiv_2303_08164.rowSpace`,
   `Papers.arxiv_2303_08164.nullSpace`, orthogonal complement dualities
   `Papers.arxiv_2303_08164.rowSpace_orthogonal_eq_nullSpace` and
   `Papers.arxiv_2303_08164.nullSpace_orthogonal_eq_rowSpace`, orthogonality
   `Papers.arxiv_2303_08164.inner_eq_zero_of_mem_rowSpace_of_mem_nullSpace`, subspace span
   `Papers.arxiv_2303_08164.rowSpace_sup_nullSpace_eq_top`, unique decomposition
   `Papers.arxiv_2303_08164.existsUnique_rowSpace_add_nullSpace`, row-space membership
   `Papers.arxiv_2303_08164.m1_step_mem_rowSpace`, and null-space nontriviality
   `Papers.arxiv_2303_08164.exists_nonzero_mem_nullSpace_of_lt`.

## Main declarations

- `Papers.arxiv_2303_08164.onlineFeedbackBasicStep`, `onlineFeedbackBasicStep_def`,
  `onlineFeedbackBasicStep_apply`, `onlineFeedbackBasicStep_mem_box`,
  `onlineFeedbackBasicStep_eq_add`.
- `Papers.arxiv_2303_08164.m1Disturbance`, `m1Disturbance_def`, `m1Disturbance_true`,
  `m1Disturbance_false`, `dvStar_add_smul_m1Disturbance`.
- `Papers.arxiv_2303_08164.modifiedStepTilde`, `modifiedStepTilde_def`, `modifiedStepTilde_apply`,
  `modifiedStepTilde_eq_sub`, `shrunkIncrement_mem_nonpos_nonneg`,
  `shrunkIncrement_le_increment`, `shrunkBox_subset_incrementBox`,
  `modifiedStepTilde_mem_shrunkBox`, `modifiedStepTilde_mem_incrementBox`,
  `add_modifiedStepTilde_mem_box`.
- `Papers.arxiv_2303_08164.onlineFeedbackNext`, `onlineFeedbackNext_def`,
  `onlineFeedbackNext_true`, `onlineFeedbackNext_false`, `onlineFeedbackNext_true_mem_box`,
  `onlineFeedbackNext_false_mem_box`, `onlineFeedbackNext_mem_box`,
  `exists_pos_nullSpace_bound_of_shrunk`.
- `Papers.arxiv_2303_08164.rowSpace`, `Papers.arxiv_2303_08164.nullSpace`, `rowSpace_def`,
  `nullSpace_def`, `mem_rowSpace_iff`, `mem_nullSpace_iff`,
  `rowSpace_orthogonal_eq_nullSpace`, `nullSpace_orthogonal_eq_rowSpace`,
  `inner_eq_zero_of_mem_rowSpace_of_mem_nullSpace`, `rowSpace_sup_nullSpace_eq_top`,
  `existsUnique_rowSpace_add_nullSpace`, `smul_transpose_mulVec_mem_rowSpace`,
  `m1_step_mem_rowSpace`, `rowSpace_finrank_lt_implies_nullSpace_nontrivial`,
  `exists_nonzero_mem_nullSpace_of_lt`.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`,
Section V `\label{sec:feedbackOptimization}`, lines 330–405):

- `\label{online_based_controller}` (eq (24)): `onlineFeedbackBasicStep`,
  `onlineFeedbackBasicStep_def`, `onlineFeedbackBasicStep_apply`,
  `onlineFeedbackBasicStep_mem_box`.
- `\label{modified_online_based_controller_1}` (eq (25)): `onlineFeedbackBasicStep_eq_add`.
- Modification M1 (`\label{w_def}`, eq (27)): `m1Disturbance`, `m1Disturbance_def`,
  `m1Disturbance_true`, `m1Disturbance_false`, `dvStar_add_smul_m1Disturbance`.
- Modification M2 (`\label{incremental_limits_modified}`, eq (28)) and `\label{updated_limits}`
  (eq (29)): `modifiedStepTilde`, `modifiedStepTilde_def`, `modifiedStepTilde_apply`,
  `modifiedStepTilde_eq_sub`, `shrunkIncrement_mem_nonpos_nonneg`,
  `shrunkIncrement_le_increment`, `shrunkBox_subset_incrementBox`,
  `modifiedStepTilde_mem_shrunkBox`, `modifiedStepTilde_mem_incrementBox`,
  `add_modifiedStepTilde_mem_box`.
- Modification M3 (`\label{q_update_final_1}`–`\label{sens_null_space_perturb2_aux}`,
  eqs (30)–(33)): `onlineFeedbackNext`, `onlineFeedbackNext_def`, `onlineFeedbackNext_true`,
  `onlineFeedbackNext_false`, `onlineFeedbackNext_true_mem_box`,
  `onlineFeedbackNext_false_mem_box`, `onlineFeedbackNext_mem_box`,
  `exists_pos_nullSpace_bound_of_shrunk`.
- Orthogonal decomposition and excitation rationale (lines 388–391): `rowSpace`, `nullSpace`,
  `rowSpace_def`, `nullSpace_def`, `mem_rowSpace_iff`, `mem_nullSpace_iff`,
  `rowSpace_orthogonal_eq_nullSpace`, `nullSpace_orthogonal_eq_rowSpace`,
  `inner_eq_zero_of_mem_rowSpace_of_mem_nullSpace`, `rowSpace_sup_nullSpace_eq_top`,
  `existsUnique_rowSpace_add_nullSpace`, `smul_transpose_mulVec_mem_rowSpace`,
  `m1_step_mem_rowSpace`, `rowSpace_finrank_lt_implies_nullSpace_nontrivial`,
  `exists_nonzero_mem_nullSpace_of_lt`.

## Formalization notes

- **Box membership in eq (25)**: The source introduces eq (25) under the assumption
  $q_{k-1} \in [\underline{q}_{k-1}, \overline{q}_{k-1}]$, whereas `onlineFeedbackBasicStep_eq_add`
  holds unconditionally for all `qPrev`, `l`, `u`.
- **Incremental vs. absolute bounds in eq (28)**: Text surrounding
  `\label{incremental_limits_modified}` refers to $\underline{q}_k + \underline{\eta}_k$ and
  $\overline{q}_k - \overline{\eta}_k$ as incremental capacity limits, whereas the incremental
  bounds in eq (29) are $\underline{\Delta q}_k + \underline{\eta}_k$ and
  $\overline{\Delta q}_k - \overline{\eta}_k$, and adding `qPrev` produces the shifted absolute
  box bounds in `modifiedStepTilde_eq_sub`.
- **Time-varying bounds in Modification M2**: When $\underline{q}_k, \overline{q}_k$ vary with
  $k$, assuming only $q_{k-1} \in [\underline{q}_{k-1}, \overline{q}_{k-1}]$ does not ensure
  $q_{k-1} \in [\underline{q}_k, \overline{q}_k]$; `shrunkIncrement_mem_nonpos_nonneg` and
  `modifiedStepTilde_mem_incrementBox` make `qPrev ∈ reactivePowerBox l u` explicit (holding when
  bounds are constant or contain `qPrev`).
- **Sign/parameter typo in eq (33)**: The compiled source prints
  $\underline{\Delta q}_k \leq \widetilde{\Delta q}_k - \gamma_k \alpha_k \nu_k \leq
  \overline{\Delta q}_k$ with $\alpha_k$ in place of $b_k$ (compare eq (32) with $+b_k$). Under
  only $\alpha_k$, negative samples $\alpha_k < 0$ leave
  $\widetilde{\Delta q}_k + \gamma_k \alpha_k \nu_k$ unconstrained on one side. Theorems
  `onlineFeedbackNext_false_mem_box` and `onlineFeedbackNext_mem_box` use the symmetric
  $b$-bound condition `modifiedStepTilde ... ± (γ * b) • ν ∈ reactivePowerBox (l - qPrev)
  (u - qPrev)` for all `|α| ≤ b`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_08164

/-! ### 1. Basic Online Feedback Controller -/

section BasicController

variable {n m : ℕ}

/-- One step of the basic online feedback optimization controller (eq (24)), replacing the true
sensitivity matrix with the online estimate `Shat`. -/
@[expose] noncomputable def onlineFeedbackBasicStep (γ : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  boxClamp l u (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev))

/-- Definitional unfolding of `onlineFeedbackBasicStep`. -/
theorem onlineFeedbackBasicStep_def (γ : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    onlineFeedbackBasicStep γ Shat vStar vPrev qPrev l u =
      boxClamp l u (qPrev + γ • Shatᵀ.toEuclideanLin (vStar - vPrev)) :=
  rfl

/-- Coordinatewise evaluation of `onlineFeedbackBasicStep`. -/
@[simp, grind =]
theorem onlineFeedbackBasicStep_apply (γ : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    onlineFeedbackBasicStep γ Shat vStar vPrev qPrev l u i =
      max (min (qPrev i + γ * (Shatᵀ.toEuclideanLin (vStar - vPrev)) i) (u i)) (l i) := by
  simp only [onlineFeedbackBasicStep_def, boxClamp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]

/-- Under box feasibility `∀ i, l i ≤ u i`, `onlineFeedbackBasicStep` lies in
`reactivePowerBox l u`. -/
theorem onlineFeedbackBasicStep_mem_box (γ : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) {qPrev l u : EuclideanSpace ℝ (Fin m)}
    (hlu : ∀ i, l i ≤ u i) :
    onlineFeedbackBasicStep γ Shat vStar vPrev qPrev l u ∈ reactivePowerBox l u :=
  boxClamp_mem hlu _

/-- Unconditional incremental reformulation of `onlineFeedbackBasicStep` (eq (25)). -/
theorem onlineFeedbackBasicStep_eq_add (γ : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (vStar vPrev : EuclideanSpace ℝ (Fin n)) (qPrev l u : EuclideanSpace ℝ (Fin m)) :
    onlineFeedbackBasicStep γ Shat vStar vPrev qPrev l u =
      qPrev + boxClamp (l - qPrev) (u - qPrev) (γ • Shatᵀ.toEuclideanLin (vStar - vPrev)) :=
  boxClamp_add_eq_add_boxClamp l u qPrev _

end BasicController

/-! ### 2. Modifications M1 and M2 and Shrunk-Box Feasibility -/

section ModificationsM1M2

variable {n m : ℕ}

/-- Output perturbation `z_k` in Modification M1 (eq (27)): equals `0` when the reference-error
history `{Δv^*_l}_{l=1}^k` is persistently exciting (`peDv = true`), and `u • (-dvStar)` with
scalar sample `u` otherwise (`peDv = false`). -/
@[expose] noncomputable def m1Disturbance {n : ℕ} (peDv : Bool) (u : ℝ)
    (dvStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if peDv then 0 else u • (-dvStar)

/-- Definitional unfolding of `m1Disturbance`. -/
theorem m1Disturbance_def (peDv : Bool) (u : ℝ) (dvStar : EuclideanSpace ℝ (Fin n)) :
    m1Disturbance peDv u dvStar = if peDv then 0 else u • (-dvStar) :=
  rfl

/-- Evaluation of `m1Disturbance` on the persistently-exciting branch (`peDv = true`). -/
@[simp, grind =]
theorem m1Disturbance_true (u : ℝ) (dvStar : EuclideanSpace ℝ (Fin n)) :
    m1Disturbance true u dvStar = 0 :=
  rfl

/-- Evaluation of `m1Disturbance` on the non-persistently-exciting branch (`peDv = false`). -/
@[simp, grind =]
theorem m1Disturbance_false (u : ℝ) (dvStar : EuclideanSpace ℝ (Fin n)) :
    m1Disturbance false u dvStar = u • (-dvStar) :=
  rfl

/-- Collinear scaling identity `dvStar + c • m1Disturbance false u dvStar = (1 - c * u) • dvStar`
on the non-persistently-exciting branch of Modification M1. -/
theorem dvStar_add_smul_m1Disturbance (c u : ℝ) (dvStar : EuclideanSpace ℝ (Fin n)) :
    dvStar + c • m1Disturbance false u dvStar = (1 - c * u) • dvStar := by
  rw [m1Disturbance_false, smul_neg, smul_neg, smul_smul, sub_smul, one_smul, sub_eq_add_neg]

/-- When the random sample `u` lies in `(0, a₁)` (`0 < a₁`) and `dvStar ≠ 0`, the Modification M1
disturbance `m1Disturbance false u dvStar = u • (-dvStar)` has strictly bounded norm
`‖m1Disturbance false u dvStar‖ < a₁ * ‖dvStar‖`. -/
theorem m1Disturbance_false_norm_lt {u a₁ : ℝ} (hu : u ∈ Set.Ioo 0 a₁)
    {dvStar : EuclideanSpace ℝ (Fin n)} (hdv : dvStar ≠ 0) :
    ‖m1Disturbance false u dvStar‖ < a₁ * ‖dvStar‖ := by
  rw [m1Disturbance_false, norm_smul, norm_neg, Real.norm_of_nonneg hu.1.le]
  exact mul_lt_mul_of_pos_right hu.2 (norm_pos_iff.mpr hdv)

/-- Modified incremental reactive-power step `modifiedStepTilde` incorporating the output
perturbation `c • z` (Modification M1) and shrunk incremental limits `(l - qPrev) + ηLo` and
`(u - qPrev) - ηHi` (Modification M2, eq (29)). -/
@[expose] noncomputable def modifiedStepTilde (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  boxClamp ((l - qPrev) + ηLo) ((u - qPrev) - ηHi) (γ • Shatᵀ.toEuclideanLin (dvStar + c • z))

/-- Definitional unfolding of `modifiedStepTilde`. -/
theorem modifiedStepTilde_def (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)) :
    modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi =
      boxClamp ((l - qPrev) + ηLo) ((u - qPrev) - ηHi)
        (γ • Shatᵀ.toEuclideanLin (dvStar + c • z)) :=
  rfl

/-- Coordinatewise evaluation of `modifiedStepTilde`. -/
@[simp, grind =]
theorem modifiedStepTilde_apply (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi i =
      max (min (γ * (Shatᵀ.toEuclideanLin (dvStar + c • z)) i) (u i - qPrev i - ηHi i))
        (l i - qPrev i + ηLo i) := by
  simp only [modifiedStepTilde_def, boxClamp_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]

/-- Shifted absolute-box identity for `modifiedStepTilde`: adding `qPrev` equals projecting
`qPrev + γ • Shatᵀ (dvStar + c • z)` onto `reactivePowerBox (l + ηLo) (u - ηHi)`. -/
theorem modifiedStepTilde_eq_sub (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)) :
    qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi =
      boxClamp (l + ηLo) (u - ηHi) (qPrev + γ • Shatᵀ.toEuclideanLin (dvStar + c • z)) := by
  rw [modifiedStepTilde_def, boxClamp_add_eq_add_boxClamp (l + ηLo) (u - ηHi) qPrev]
  have hl : l + ηLo - qPrev = l - qPrev + ηLo := by abel
  have hu : u - ηHi - qPrev = u - qPrev - ηHi := by abel
  rw [hl, hu]

/-- Under `qPrev ∈ reactivePowerBox l u` and Modification M2 bounds with `a₂ < 1`, the shrunk
incremental bounds bracket `0` in every coordinate:
`(l - qPrev + ηLo) i ≤ 0 ≤ (u - qPrev - ηHi) i`. -/
theorem shrunkIncrement_mem_nonpos_nonneg {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)} {a₂ : ℝ}
    (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) :
    ∀ i, (l - qPrev + ηLo) i ≤ 0 ∧ 0 ≤ (u - qPrev - ηHi) i := by
  intro i
  rw [mem_reactivePowerBox_iff] at hqPrev
  have hlo_le : l i ≤ qPrev i := (hqPrev i).1
  have hhi_le : qPrev i ≤ u i := (hqPrev i).2
  have habs_lo : |l i - qPrev i| = qPrev i - l i := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlo_le)]
    ring
  have habs_hi : |u i - qPrev i| = u i - qPrev i := abs_of_nonneg (sub_nonneg.mpr hhi_le)
  have hηLo_le : ηLo i ≤ qPrev i - l i := by
    have h1 := (hηLo i).2
    rw [habs_lo] at h1
    have h2 : a₂ * (qPrev i - l i) ≤ 1 * (qPrev i - l i) :=
      mul_le_mul_of_nonneg_right ha₂.le (sub_nonneg.mpr hlo_le)
    linarith
  have hηHi_le : ηHi i ≤ u i - qPrev i := by
    have h1 := (hηHi i).2
    rw [habs_hi] at h1
    have h2 : a₂ * (u i - qPrev i) ≤ 1 * (u i - qPrev i) :=
      mul_le_mul_of_nonneg_right ha₂.le (sub_nonneg.mpr hhi_le)
    linarith
  simp only [PiLp.add_apply, PiLp.sub_apply]
  exact ⟨by linarith, by linarith⟩

/-- Coordinatewise monotonicity of the shrunk incremental box endpoints when `0 ≤ ηLo i` and
`0 ≤ ηHi i`. -/
theorem shrunkIncrement_le_increment (qPrev l u : EuclideanSpace ℝ (Fin m))
    {ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i) :
    ∀ i, (l - qPrev) i ≤ (l - qPrev + ηLo) i ∧ (u - qPrev - ηHi) i ≤ (u - qPrev) i := by
  intro i
  simp only [PiLp.add_apply, PiLp.sub_apply]
  exact ⟨by linarith [hηLo i], by linarith [hηHi i]⟩

/-- When `0 ≤ ηLo i` and `0 ≤ ηHi i` for all `i`, the shrunk incremental box is contained in the
original incremental box `reactivePowerBox (l - qPrev) (u - qPrev)`. -/
theorem shrunkBox_subset_incrementBox {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    (hηLo : ∀ i, 0 ≤ ηLo i) (hηHi : ∀ i, 0 ≤ ηHi i) :
    reactivePowerBox ((l - qPrev) + ηLo) ((u - qPrev) - ηHi) ⊆
      reactivePowerBox (l - qPrev) (u - qPrev) := by
  intro x hx
  rw [mem_reactivePowerBox_iff] at hx ⊢
  intro i
  have hb := shrunkIncrement_le_increment qPrev l u hηLo hηHi i
  exact ⟨hb.1.trans (hx i).1, (hx i).2.trans hb.2⟩

/-- Under `qPrev ∈ reactivePowerBox l u` and Modification M2 bounds (`a₂ < 1`),
`modifiedStepTilde` lies in the shrunk incremental box. -/
theorem modifiedStepTilde_mem_shrunkBox (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {a₂ : ℝ} (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) :
    modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi ∈
      reactivePowerBox ((l - qPrev) + ηLo) ((u - qPrev) - ηHi) := by
  have h0 := shrunkIncrement_mem_nonpos_nonneg hqPrev ha₂ hηLo hηHi
  exact boxClamp_mem (fun i ↦ (h0 i).1.trans (h0 i).2) _

/-- Under `qPrev ∈ reactivePowerBox l u` and Modification M2 bounds (`a₂ < 1`),
`modifiedStepTilde` lies in the incremental box `reactivePowerBox (l - qPrev) (u - qPrev)`. -/
theorem modifiedStepTilde_mem_incrementBox (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {a₂ : ℝ} (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) :
    modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi ∈
      reactivePowerBox (l - qPrev) (u - qPrev) :=
  shrunkBox_subset_incrementBox (fun i ↦ (hηLo i).1) (fun i ↦ (hηHi i).1)
    (modifiedStepTilde_mem_shrunkBox γ c Shat dvStar z hqPrev ha₂ hηLo hηHi)

/-- Under `qPrev ∈ reactivePowerBox l u` and Modification M2 bounds (`a₂ < 1`), the updated
iterate `qPrev + modifiedStepTilde` lies in `reactivePowerBox l u`. -/
theorem add_modifiedStepTilde_mem_box (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {a₂ : ℝ} (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) :
    qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi ∈ reactivePowerBox l u :=
  (add_mem_reactivePowerBox_iff_mem_sub qPrev _ l u).mpr
    (modifiedStepTilde_mem_incrementBox γ c Shat dvStar z hqPrev ha₂ hηLo hηHi)

end ModificationsM1M2

/-! ### 3. Modification M3 Persistent-Excitation Controller -/

section ModificationM3

variable {n m : ℕ}

/-- Next reactive-power setpoint under Modification M3 (eqs (30)–(31)): when `pe = true`, sets
`qPrev + modifiedStepTilde`; when `pe = false`, adds the null-space excitation `(γ * α) • ν`. -/
@[expose] noncomputable def onlineFeedbackNext (pe : Bool) (γ c : ℝ)
  (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi + if pe then 0 else (γ * α) • ν

/-- Definitional unfolding of `onlineFeedbackNext`. -/
theorem onlineFeedbackNext_def (pe : Bool) (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) :
    onlineFeedbackNext pe γ c Shat dvStar z qPrev l u ηLo ηHi α ν =
      qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi +
        if pe then 0 else (γ * α) • ν := by
  rfl

/-- Evaluation of `onlineFeedbackNext` on the persistently-exciting branch (`pe = true`,
eq (30)). -/
@[simp, grind =]
theorem onlineFeedbackNext_true (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) :
    onlineFeedbackNext true γ c Shat dvStar z qPrev l u ηLo ηHi α ν =
      qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi := by
  simp [onlineFeedbackNext_def]

/-- Evaluation of `onlineFeedbackNext` on the non-persistently-exciting branch (`pe = false`,
eq (31)). -/
@[simp, grind =]
theorem onlineFeedbackNext_false (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) (qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m))
    (α : ℝ) (ν : EuclideanSpace ℝ (Fin m)) :
    onlineFeedbackNext false γ c Shat dvStar z qPrev l u ηLo ηHi α ν =
      qPrev + modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi + (γ * α) • ν := by
  rfl

/-- Box feasibility of `onlineFeedbackNext` on the `pe = true` branch under `qPrev ∈ [l, u]` and
Modification M2 bounds with `a₂ < 1`. -/
theorem onlineFeedbackNext_true_mem_box (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {a₂ : ℝ} (α : ℝ) (ν : EuclideanSpace ℝ (Fin m))
    (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|) :
    onlineFeedbackNext true γ c Shat dvStar z qPrev l u ηLo ηHi α ν ∈ reactivePowerBox l u := by
  rw [onlineFeedbackNext_true]
  exact add_modifiedStepTilde_mem_box γ c Shat dvStar z hqPrev ha₂ hηLo hηHi

/-- Box feasibility of `onlineFeedbackNext` on the `pe = false` branch when `0 ≤ b`, `|α| ≤ b`,
and `modifiedStepTilde ± (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev)`. -/
theorem onlineFeedbackNext_false_mem_box (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {α b : ℝ} {ν : EuclideanSpace ℝ (Fin m)} (hb : 0 ≤ b) (hα : |α| ≤ b)
    (hpos : modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi + (γ * b) • ν ∈
      reactivePowerBox (l - qPrev) (u - qPrev))
    (hneg : modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi - (γ * b) • ν ∈
      reactivePowerBox (l - qPrev) (u - qPrev)) :
    onlineFeedbackNext false γ c Shat dvStar z qPrev l u ηLo ηHi α ν ∈ reactivePowerBox l u := by
  rw [onlineFeedbackNext_false, add_assoc, add_mem_reactivePowerBox_iff_mem_sub]
  set w := modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi
  rcases lt_or_eq_of_le hb with hb_pos | rfl
  · have hα_bounds : -b ≤ α ∧ α ≤ b := abs_le.mp hα
    let t₁ : ℝ := (b - α) / (2 * b)
    let t₂ : ℝ := (b + α) / (2 * b)
    have ht₁ : 0 ≤ t₁ := div_nonneg (by linarith) (by positivity)
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) (by positivity)
    have hsum : t₁ + t₂ = 1 := by
      simp only [t₁, t₂]
      field_simp
      ring
    have hcomb : t₁ • (w - (γ * b) • ν) + t₂ • (w + (γ * b) • ν) = w + (γ * α) • ν := by
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, t₁, t₂]
      field_simp
      ring
    rw [← hcomb]
    exact convex_reactivePowerBox (l - qPrev) (u - qPrev) hneg hpos ht₁ ht₂ hsum
  · have hα0 : α = 0 := abs_nonpos_iff.mp hα
    simpa [hα0] using hpos

/-- Unified box feasibility of `onlineFeedbackNext` for arbitrary `pe : Bool`. -/
theorem onlineFeedbackNext_mem_box (pe : Bool) (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) {qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    {a₂ α b : ℝ} {ν : EuclideanSpace ℝ (Fin m)}
    (hqPrev : qPrev ∈ reactivePowerBox l u) (ha₂ : a₂ < 1)
    (hηLo : ∀ i, 0 ≤ ηLo i ∧ ηLo i ≤ a₂ * |l i - qPrev i|)
    (hηHi : ∀ i, 0 ≤ ηHi i ∧ ηHi i ≤ a₂ * |u i - qPrev i|)
    (hpe : pe = false → 0 ≤ b ∧ |α| ≤ b ∧
      modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi + (γ * b) • ν ∈
        reactivePowerBox (l - qPrev) (u - qPrev) ∧
      modifiedStepTilde γ c Shat dvStar z qPrev l u ηLo ηHi - (γ * b) • ν ∈
        reactivePowerBox (l - qPrev) (u - qPrev)) :
    onlineFeedbackNext pe γ c Shat dvStar z qPrev l u ηLo ηHi α ν ∈ reactivePowerBox l u := by
  cases pe with
  | true =>
    exact onlineFeedbackNext_true_mem_box γ c Shat dvStar z α ν hqPrev ha₂ hηLo hηHi
  | false =>
    obtain ⟨hb, hα, hpos, hneg⟩ := hpe rfl
    exact onlineFeedbackNext_false_mem_box γ c Shat dvStar z hb hα hpos hneg

/-- Strictly positive Modification M2 perturbations (`0 < ηLo i`, `0 < ηHi i`) guarantee headroom
to choose a strictly positive bound `b > 0` satisfying both symmetric incremental box constraints
for any `γ` and `ν`. -/
theorem exists_pos_nullSpace_bound_of_shrunk {w qPrev l u ηLo ηHi : EuclideanSpace ℝ (Fin m)}
    (γ : ℝ) (ν : EuclideanSpace ℝ (Fin m)) (hη : ∀ i, 0 < ηLo i ∧ 0 < ηHi i)
    (hw : w ∈ reactivePowerBox ((l - qPrev) + ηLo) ((u - qPrev) - ηHi)) :
    ∃ b > 0, w + (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) ∧
      w - (γ * b) • ν ∈ reactivePowerBox (l - qPrev) (u - qPrev) := by
  by_cases hm : Nonempty (Fin m)
  · have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := Finset.univ_nonempty
    let gap : Fin m → ℝ := fun i ↦ min (ηLo i) (ηHi i) / (|γ * ν i| + 1)
    let b : ℝ := Finset.univ.inf' hm_ne gap
    have hb_pos : 0 < b := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact div_pos (lt_min (hη i).1 (hη i).2) (by positivity)
    refine ⟨b, hb_pos, ?_, ?_⟩ <;>
    · rw [mem_reactivePowerBox_iff] at hw ⊢
      intro i
      have hbi : b ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
      have hden : 0 < |γ * ν i| + 1 := by positivity
      have hmul : b * (|γ * ν i| + 1) ≤ min (ηLo i) (ηHi i) := by
        simpa [gap] using (le_div_iff₀ hden).mp hbi
      have habs : |γ * b * ν i| ≤ min (ηLo i) (ηHi i) := by
        have h1 : |γ * b * ν i| = b * |γ * ν i| := by
          rw [mul_comm γ b, mul_assoc, abs_mul, abs_of_pos hb_pos]
        have h2 : b * |γ * ν i| ≤ b * (|γ * ν i| + 1) := by nlinarith [hb_pos.le]
        exact h1.symm ▸ h2.trans hmul
      have hwi := hw i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hwi ⊢
      have h_le : -(min (ηLo i) (ηHi i)) ≤ γ * b * ν i ∧
          γ * b * ν i ≤ min (ηLo i) (ηHi i) := abs_le.mp habs
      have hmin1 : min (ηLo i) (ηHi i) ≤ ηLo i := min_le_left _ _
      have hmin2 : min (ηLo i) (ηHi i) ≤ ηHi i := min_le_right _ _
      constructor <;> linarith [hwi.1, hwi.2, h_le.1, h_le.2]
  · refine ⟨1, zero_lt_one, ?_, ?_⟩ <;>
    · rw [mem_reactivePowerBox_iff]
      intro i
      exact (hm ⟨i⟩).elim

end ModificationM3

/-! ### 4. Row-Space and Null-Space Orthogonal Decomposition -/

section OrthogonalDecomposition

variable {n m : ℕ}

/-- Row space of `S : Matrix (Fin n) (Fin m) ℝ`, defined as the range of `Sᵀ.toEuclideanLin`
in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def rowSpace (S : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.range Sᵀ.toEuclideanLin

/-- Null space of `S : Matrix (Fin n) (Fin m) ℝ`, defined as the kernel of `S.toEuclideanLin`
in `EuclideanSpace ℝ (Fin m)`. -/
@[expose] noncomputable def nullSpace (S : Matrix (Fin n) (Fin m) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.ker S.toEuclideanLin

/-- Definitional unfolding of `rowSpace`. -/
theorem rowSpace_def (S : Matrix (Fin n) (Fin m) ℝ) :
    rowSpace S = LinearMap.range Sᵀ.toEuclideanLin := by
  rfl

/-- Definitional unfolding of `nullSpace`. -/
theorem nullSpace_def (S : Matrix (Fin n) (Fin m) ℝ) :
    nullSpace S = LinearMap.ker S.toEuclideanLin := by
  rfl

/-- Membership characterization for `rowSpace S`. -/
@[simp, grind =]
theorem mem_rowSpace_iff {S : Matrix (Fin n) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ rowSpace S ↔ ∃ y : EuclideanSpace ℝ (Fin n), Sᵀ.toEuclideanLin y = x := by
  rw [rowSpace_def, LinearMap.mem_range]

/-- Membership characterization for `nullSpace S`. -/
@[simp, grind =]
theorem mem_nullSpace_iff {S : Matrix (Fin n) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ nullSpace S ↔ S.toEuclideanLin x = 0 := by
  rw [nullSpace_def, LinearMap.mem_ker]

/-- The orthogonal complement of `rowSpace S` equals `nullSpace S`. -/
theorem rowSpace_orthogonal_eq_nullSpace (S : Matrix (Fin n) (Fin m) ℝ) :
    (rowSpace S)ᗮ = nullSpace S := by
  rw [rowSpace_def, nullSpace_def, LinearMap.orthogonal_range]
  have hct : Sᵀ = Sᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hadj : LinearMap.adjoint Sᵀ.toEuclideanLin = S.toEuclideanLin := by
    rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]
  rw [hadj]

/-- The orthogonal complement of `nullSpace S` equals `rowSpace S`. -/
theorem nullSpace_orthogonal_eq_rowSpace (S : Matrix (Fin n) (Fin m) ℝ) :
    (nullSpace S)ᗮ = rowSpace S := by
  rw [← rowSpace_orthogonal_eq_nullSpace S, Submodule.orthogonal_orthogonal]

/-- Every vector in `rowSpace S` is orthogonal to every vector in `nullSpace S`. -/
theorem inner_eq_zero_of_mem_rowSpace_of_mem_nullSpace {S : Matrix (Fin n) (Fin m) ℝ}
    {u v : EuclideanSpace ℝ (Fin m)} (hu : u ∈ rowSpace S) (hv : v ∈ nullSpace S) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [← rowSpace_orthogonal_eq_nullSpace S] at hv
  exact Submodule.inner_right_of_mem_orthogonal hu hv

/-- Orthogonal sum decomposition `rowSpace S ⊔ nullSpace S = ⊤` in `EuclideanSpace ℝ (Fin m)`. -/
theorem rowSpace_sup_nullSpace_eq_top (S : Matrix (Fin n) (Fin m) ℝ) :
    rowSpace S ⊔ nullSpace S = ⊤ := by
  rw [← rowSpace_orthogonal_eq_nullSpace S]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Every `x : EuclideanSpace ℝ (Fin m)` decomposes uniquely as `u + v` with `u ∈ rowSpace S` and
`v ∈ nullSpace S` (hence orthogonal). -/
theorem existsUnique_rowSpace_add_nullSpace (S : Matrix (Fin n) (Fin m) ℝ) :
    ∀ x : EuclideanSpace ℝ (Fin m),
      ∃! uv : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m),
        uv.1 ∈ rowSpace S ∧ uv.2 ∈ nullSpace S ∧ x = uv.1 + uv.2 := by
  intro x
  obtain ⟨u, hu, v, hv, hsum⟩ := Submodule.exists_add_mem_mem_orthogonal (K := rowSpace S) x
  rw [rowSpace_orthogonal_eq_nullSpace S] at hv
  refine ⟨(u, v), ⟨hu, hv, hsum⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hu', hv', hsum'⟩
  have hdiff : u - u' = v' - v := by
    have h1 : u + v = u' + v' := by rw [← hsum, ← hsum']
    rw [eq_sub_iff_add_eq]
    calc u - u' + v = (u + v) - u' := by abel
      _ = (u' + v') - u' := by rw [h1]
      _ = v' := by abel
  have hmem1 : u - u' ∈ rowSpace S := Submodule.sub_mem _ hu hu'
  have hmem2 : u - u' ∈ (rowSpace S)ᗮ := by
    rw [hdiff, rowSpace_orthogonal_eq_nullSpace S]
    exact Submodule.sub_mem _ hv' hv
  have h0 : u - u' = 0 := Submodule.disjoint_def.mp (Submodule.orthogonal_disjoint _) _ hmem1 hmem2
  have hu_eq : u' = u := (sub_eq_zero.mp h0).symm
  have hv_eq : v' = v := sub_eq_zero.mp (by rw [← hdiff, h0])
  exact Prod.ext hu_eq hv_eq

/-- Any scaled transpose action `γ • Sᵀ.toEuclideanLin y` lies in `rowSpace S`. -/
theorem smul_transpose_mulVec_mem_rowSpace (γ : ℝ) (S : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    γ • Sᵀ.toEuclideanLin y ∈ rowSpace S := by
  rw [mem_rowSpace_iff]
  exact ⟨γ • y, map_smul Sᵀ.toEuclideanLin γ y⟩

/-- The unprojected Modification M1 controller step `γ • Shatᵀ.toEuclideanLin (dvStar + c • z)`
lies in `rowSpace Shat`. -/
theorem m1_step_mem_rowSpace (γ c : ℝ) (Shat : Matrix (Fin n) (Fin m) ℝ)
    (dvStar z : EuclideanSpace ℝ (Fin n)) :
    γ • Shatᵀ.toEuclideanLin (dvStar + c • z) ∈ rowSpace Shat :=
  smul_transpose_mulVec_mem_rowSpace γ Shat (dvStar + c • z)

/-- Whenever `Module.finrank ℝ (rowSpace S) < m`, `nullSpace S` contains a nonzero vector. -/
theorem rowSpace_finrank_lt_implies_nullSpace_nontrivial {S : Matrix (Fin n) (Fin m) ℝ}
    (h : Module.finrank ℝ (rowSpace S) < m) :
    ∃ ν ∈ nullSpace S, ν ≠ 0 := by
  have horth := Submodule.finrank_add_finrank_orthogonal (rowSpace S)
  rw [rowSpace_orthogonal_eq_nullSpace, finrank_euclideanSpace_fin] at horth
  have hpos : 0 < Module.finrank ℝ (nullSpace S) := by omega
  obtain ⟨⟨ν, hν⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  exact ⟨ν, hν, fun h0 ↦ hne (Subtype.ext h0)⟩

/-- Whenever `n < m`, `nullSpace S` contains a nonzero vector (rank-nullity upper bound on
`rowSpace S`). -/
theorem exists_nonzero_mem_nullSpace_of_lt {S : Matrix (Fin n) (Fin m) ℝ} (h : n < m) :
    ∃ ν ∈ nullSpace S, ν ≠ 0 := by
  have hle : Module.finrank ℝ (rowSpace S) ≤ n := by
    rw [rowSpace_def]
    exact (LinearMap.finrank_range_le Sᵀ.toEuclideanLin).trans_eq finrank_euclideanSpace_fin
  exact rowSpace_finrank_lt_implies_nullSpace_nontrivial (hle.trans_lt h)

end OrthogonalDecomposition

end Papers.arxiv_2303_08164

end
