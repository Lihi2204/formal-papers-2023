module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naqi Fan, Lijun Zhang, "Realization of the
   transient dynamics of dimension-varying control systems", arXiv:2303.00432,
   https://arxiv.org/abs/2303.00432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00432.TransientRealization

import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transient Dynamics Modeling, Refutation & Repair of Proposition 1, and Numerical Example

Formalizes Section 5 (Corollary 2, lifted systems, Cheng's convex transient model,
refutation/non-vacuity/repair of Proposition 1, Remark 1, and Example 1) of Naqi Fan and
Lijun Zhang, *Realization of the transient dynamics of dimension-varying control systems*
(`arXiv:2303.00432`).

## Main declarations

* Horizontal concatenation & **Corollary 2** (`\label{C2}`, `\eqref{equa_trans_dyna}`,
  `Manuscript.tex:546-558`):
  `Papers.«arxiv-2303.00432».hcatMat`,
  `Papers.«arxiv-2303.00432».controllabilitySubspace_hcatMat`,
  `Papers.«arxiv-2303.00432».corollary2_necessary_condition`,
  `Papers.«arxiv-2303.00432».corollary2_sufficient_for_C1_C2_steering`.
* Lifted systems (`\eqref{lsystem}`, `Manuscript.tex:565-580`) and linear transient models
  (`\eqref{csystem}`, `\eqref{zsystem}`, `\eqref{last}`, `Manuscript.tex:581-627`):
  `Papers.«arxiv-2303.00432».liftedA1`,
  `Papers.«arxiv-2303.00432».liftedB1`,
  `Papers.«arxiv-2303.00432».liftedA2`,
  `Papers.«arxiv-2303.00432».liftedB2`,
  `Papers.«arxiv-2303.00432».transientA`,
  `Papers.«arxiv-2303.00432».transientB`,
  `Papers.«arxiv-2303.00432».projectedControllabilitySubspace_transient_eq_sup`.
* **Proposition 1** (`\label{z-theo}`, `Manuscript.tex:596-620` — refuted under all standing and
  local hypotheses, with non-vacuity witness and sharp cross-invariance repair):
  `Papers.«arxiv-2303.00432».Proposition1Statement`,
  `Papers.«arxiv-2303.00432».proposition1_hypotheses_nonvacuous`,
  `Papers.«arxiv-2303.00432».proposition1_false`,
  `Papers.«arxiv-2303.00432».proposition1_repaired`.
* **Remark 1** (`\label{R3}`, `Manuscript.tex:621-627`):
  `Papers.«arxiv-2303.00432».remark1_generalized_transient_steering`.
* **Example 1** (`\label{E1}`, `Manuscript.tex:630-719`):
  `Papers.«arxiv-2303.00432».exA1`, `Papers.«arxiv-2303.00432».exB1`,
  `Papers.«arxiv-2303.00432».exA2`, `Papers.«arxiv-2303.00432».exB2`,
  `Papers.«arxiv-2303.00432».exAz1`, `Papers.«arxiv-2303.00432».exBz1`,
  `Papers.«arxiv-2303.00432».ex_controllabilitySubspace_1`,
  `Papers.«arxiv-2303.00432».ex_controllabilitySubspace_2`,
  `Papers.«arxiv-2303.00432».ex_transientA_eq`,
  `Papers.«arxiv-2303.00432».ex_controllabilitySubspace_z1`,
  `Papers.«arxiv-2303.00432».ex_Cz1_erratum_entry_2_1`,
  `Papers.«arxiv-2303.00432».ex_Cz1_erratum_entry_4_2`,
  `Papers.«arxiv-2303.00432».ex_corollary2_condition`,
  `Papers.«arxiv-2303.00432».ex_direct_sum_R3`,
  `Papers.«arxiv-2303.00432».ex_transient_realizable`.
-/

public section

namespace Papers.arxiv_2303_00432

open Matrix CrossDimensional MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Horizontal matrix concatenation and Corollary 2 -/

/-- Horizontal concatenation $[B_1 \mid B_2] \in \mathbb{R}^{n \times (r + s)}$ of two input
matrices with common row dimension $n$. -/
@[expose]
def hcatMat {n r s : ℕ+} (B₁ : Matrix (Fin n) (Fin r) ℝ) (B₂ : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin n) (Fin (r + s : ℕ+)) ℝ :=
  Matrix.of fun i j ↦
    if hj : (j : ℕ) < r then B₁ i ⟨j, hj⟩ else B₂ i ⟨(j : ℕ) - r, by
      have hjlt : (j : ℕ) < (r : ℕ) + (s : ℕ) := j.isLt
      omega⟩

/-- Entrywise evaluation of `hcatMat`. -/
@[simp, grind =]
theorem hcatMat_apply {n r s : ℕ+} (B₁ : Matrix (Fin n) (Fin r) ℝ) (B₂ : Matrix (Fin n) (Fin s) ℝ)
    (i : Fin n) (j : Fin (r + s : ℕ+)) :
    hcatMat B₁ B₂ i j =
      if hj : (j : ℕ) < r then B₁ i ⟨j, hj⟩ else B₂ i ⟨(j : ℕ) - r, by
        have hjlt : (j : ℕ) < (r : ℕ) + (s : ℕ) := j.isLt
        omega⟩ := by rfl

private lemma hcatMat_mulVec_decompose {n r s : ℕ+} (B₁ : Matrix (Fin n) (Fin r) ℝ)
    (B₂ : Matrix (Fin n) (Fin s) ℝ) (w : Fin (r + s : ℕ+) → ℝ) :
    hcatMat B₁ B₂ *ᵥ w =
      B₁ *ᵥ (fun j : Fin r ↦ w (Fin.castAdd (s : ℕ) j)) +
        B₂ *ᵥ (fun j : Fin s ↦ w (Fin.natAdd (r : ℕ) j)) := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Matrix.mulVec,
    dotProduct]
  change (∑ j : Fin ((r : ℕ) + (s : ℕ)), hcatMat B₁ B₂ i j * w j) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if hj : (j : ℕ) < (r : ℕ) then B₁ i ⟨j, hj⟩ else _) * _ = _
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
    rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (r : ℕ) + (j : ℕ) < (r : ℕ) := by omega
    change (if hj : (r : ℕ) + (j : ℕ) < (r : ℕ) then _ else B₂ i ⟨(r : ℕ) + (j : ℕ) - r, _⟩) * _ =
      _
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
    rfl

private lemma hcatMat_mulVec_left {n r s : ℕ+} (B₁ : Matrix (Fin n) (Fin r) ℝ)
    (B₂ : Matrix (Fin n) (Fin s) ℝ) (u : Fin r → ℝ) :
    ∃ w : Fin (r + s : ℕ+) → ℝ, hcatMat B₁ B₂ *ᵥ w = B₁ *ᵥ u := by
  let w : Fin (r + s : ℕ+) → ℝ := fun j ↦ if hj : (j : ℕ) < r then u ⟨j, hj⟩ else 0
  refine ⟨w, ?_⟩
  rw [hcatMat_mulVec_decompose]
  have h1 : (fun j : Fin r ↦ w (Fin.castAdd (s : ℕ) j)) = u := by
    ext j
    change (if hj : (j : ℕ) < (r : ℕ) then u ⟨(j : ℕ), hj⟩ else 0) = u j
    simp only [j.isLt, ↓reduceDIte, Fin.eta]
  have h2 : (fun j : Fin s ↦ w (Fin.natAdd (r : ℕ) j)) = 0 := by
    ext j
    have hnot : ¬ (r : ℕ) + (j : ℕ) < (r : ℕ) := by omega
    change (if hj : (r : ℕ) + (j : ℕ) < (r : ℕ) then u ⟨_, hj⟩ else 0) = 0
    simp only [hnot, ↓reduceDIte]
  rw [h1, h2, mulVec_zero, add_zero]

private lemma hcatMat_mulVec_right {n r s : ℕ+} (B₁ : Matrix (Fin n) (Fin r) ℝ)
    (B₂ : Matrix (Fin n) (Fin s) ℝ) (v : Fin s → ℝ) :
    ∃ w : Fin (r + s : ℕ+) → ℝ, hcatMat B₁ B₂ *ᵥ w = B₂ *ᵥ v := by
  let w : Fin (r + s : ℕ+) → ℝ := fun j ↦
    if hj : (j : ℕ) < r then 0 else v ⟨(j : ℕ) - r, by
      have hjlt : (j : ℕ) < (r : ℕ) + (s : ℕ) := j.isLt; omega⟩
  refine ⟨w, ?_⟩
  rw [hcatMat_mulVec_decompose]
  have h1 : (fun j : Fin r ↦ w (Fin.castAdd (s : ℕ) j)) = 0 := by
    ext j
    change (if hj : (j : ℕ) < (r : ℕ) then 0 else _) = 0
    simp only [j.isLt, ↓reduceDIte]
  have h2 : (fun j : Fin s ↦ w (Fin.natAdd (r : ℕ) j)) = v := by
    ext j
    have hnot : ¬ (r : ℕ) + (j : ℕ) < (r : ℕ) := by omega
    change (if hj : (r : ℕ) + (j : ℕ) < (r : ℕ) then 0 else v ⟨(r : ℕ) + (j : ℕ) - r, _⟩) = v j
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  rw [h1, h2, mulVec_zero, zero_add]

/-- The controllable subspace of $(A, [B_1 \mid B_2])$ splits as the sum of the controllable
subspaces of $(A, B_1)$ and $(A, B_2)$ (`Manuscript.tex:607-615`). -/
theorem controllabilitySubspace_hcatMat {n r s : ℕ+}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B₁ : Matrix (Fin n) (Fin r) ℝ) (B₂ : Matrix (Fin n) (Fin s) ℝ) :
    controllabilitySubspace A (hcatMat B₁ B₂) =
      controllabilitySubspace A B₁ ⊔ controllabilitySubspace A B₂ := by
  rw [controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule,
    controllabilitySubspace_eq_reachableSubmodule,
    reachableSubmodule_def, reachableSubmodule_def, reachableSubmodule_def]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rintro _ ⟨w, rfl⟩
    change (A ^ k * hcatMat B₁ B₂) *ᵥ w ∈ _
    rw [← mulVec_mulVec, hcatMat_mulVec_decompose, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left
        (le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B₁).mulVecLin)) k ⟨_, rfl⟩))
      (Submodule.mem_sup_right
        (le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B₂).mulVecLin)) k ⟨_, rfl⟩))
  · refine sup_le (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)
    · rintro _ ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := hcatMat_mulVec_left B₁ B₂ u
      change (A ^ k * B₁) *ᵥ u ∈ _
      rw [← mulVec_mulVec, ← hw, mulVec_mulVec]
      exact le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * hcatMat B₁ B₂).mulVecLin)) k ⟨w, rfl⟩
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := hcatMat_mulVec_right B₁ B₂ v
      change (A ^ k * B₂) *ᵥ v ∈ _
      rw [← mulVec_mulVec, ← hw, mulVec_mulVec]
      exact le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * hcatMat B₁ B₂).mulVecLin)) k ⟨w, rfl⟩

private lemma exp_smul_mul_exp_neg_smul_mod {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
  have hcomm : Commute (s • A) ((-s) • A) :=
    ((Commute.refl A).smul_left s).smul_right (-s)
  rw [← Matrix.exp_add_of_commute (s • A) ((-s) • A) hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- **Corollary 2 (necessary condition)** (`\label{C2}`, `\eqref{equa_trans_dyna}`,
`Manuscript.tex:552-558`):
If a linear transient dynamics model `(A_z, B_z)` on $\bar{\mathbb{R}}^n$ ($n = \mathrm{lcm}(p, q)$)
can steer every state $\bar{x}_0 \in \bar{\mathcal{C}}_1$ to $0$ and steer $0$ to every state
$\bar{y}_e \in \bar{\mathcal{C}}_2$ over some transient interval $[t_0, t_e]$ ($t_0 < t_e$), then
necessarily $\bar{\mathcal{C}}_1 + \bar{\mathcal{C}}_2 \le \bar{\mathcal{C}}_z$. -/
theorem corollary2_necessary_condition {p q r s k : ℕ+}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (Az : Matrix (Fin (pnatLcm p q)) (Fin (pnatLcm p q)) ℝ)
    (Bz : Matrix (Fin (pnatLcm p q)) (Fin k) ℝ)
    (hsteer : ∀ x₀ ∈ controllabilitySubspace A₁ B₁, ∀ yₑ ∈ controllabilitySubspace A₂ B₂,
      ∃ t₀ tₑ : ℝ, t₀ < tₑ ∧
        IsQuotientSteerable Az Bz t₀ tₑ (liftVecToLcmLeft p q x₀) (liftVecToLcmRight p q yₑ)) :
    projectedControllabilitySubspace A₁ B₁ ⊔ projectedControllabilitySubspace A₂ B₂ ≤
      projectedControllabilitySubspace Az Bz := by
  refine sup_le ?_ ?_
  · intro z hz
    rw [mem_projectedControllabilitySubspace_iff] at hz ⊢
    rcases hz with ⟨x₀, hx₀, rfl⟩
    obtain ⟨t₀, tₑ, ht, hst⟩ := hsteer x₀ hx₀ 0 (Submodule.zero_mem _)
    rw [isQuotientSteerable_iff _ _ ht, map_zero, zero_sub] at hst
    have hpos : NormedSpace.exp ((tₑ - t₀) • Az) *ᵥ liftVecToLcmLeft p q x₀ ∈
        controllabilitySubspace Az Bz := by
      simpa using Submodule.neg_mem _ hst
    have hmem : liftVecToLcmLeft p q x₀ ∈ controllabilitySubspace Az Bz := by
      have h := exp_smul_mulVec_mem_controllabilitySubspace Az Bz (-(tₑ - t₀)) hpos
      have h1 := exp_smul_mul_exp_neg_smul_mod Az (-(tₑ - t₀))
      rw [neg_neg] at h1
      rw [mulVec_mulVec, h1, one_mulVec] at h
      exact h
    rw [← embed_liftVecToLcmLeft p q x₀]
    exact ⟨liftVecToLcmLeft p q x₀, hmem, rfl⟩
  · intro z hz
    rw [mem_projectedControllabilitySubspace_iff] at hz ⊢
    rcases hz with ⟨yₑ, hyₑ, rfl⟩
    obtain ⟨t₀, tₑ, ht, hst⟩ := hsteer 0 (Submodule.zero_mem _) yₑ hyₑ
    rw [isQuotientSteerable_iff _ _ ht, map_zero, mulVec_zero, sub_zero] at hst
    rw [← embed_liftVecToLcmRight p q yₑ]
    exact ⟨liftVecToLcmRight p q yₑ, hst, rfl⟩

/-- **Corollary 2 (converse / sufficiency for $\bar{\mathcal{C}}_1$-to-$\bar{\mathcal{C}}_2$
steering)**:
Whenever $\bar{\mathcal{C}}_1 + \bar{\mathcal{C}}_2 \le \bar{\mathcal{C}}_z$, the transient
dynamics model `(A_z, B_z)` steers every $\bar{x}_0 \in \bar{\mathcal{C}}_1$ to every
$\bar{y}_e \in \bar{\mathcal{C}}_2$ over any interval $[t_0, t_e]$ with $t_0 < t_e$. -/
theorem corollary2_sufficient_for_C1_C2_steering {p q r s k : ℕ+}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (Az : Matrix (Fin (pnatLcm p q)) (Fin (pnatLcm p q)) ℝ)
    (Bz : Matrix (Fin (pnatLcm p q)) (Fin k) ℝ)
    (hcond : projectedControllabilitySubspace A₁ B₁ ⊔ projectedControllabilitySubspace A₂ B₂ ≤
      projectedControllabilitySubspace Az Bz)
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ)
    {x₀ : Fin p → ℝ} (hx₀ : x₀ ∈ controllabilitySubspace A₁ B₁)
    {yₑ : Fin q → ℝ} (hyₑ : yₑ ∈ controllabilitySubspace A₂ B₂) :
    IsQuotientSteerable Az Bz t₀ tₑ (liftVecToLcmLeft p q x₀) (liftVecToLcmRight p q yₑ) := by
  have hx_mem : liftVecToLcmLeft p q x₀ ∈ controllabilitySubspace Az Bz := by
    have hz : embed (pnatLcm p q) (liftVecToLcmLeft p q x₀) ∈
        projectedControllabilitySubspace Az Bz := by
      rw [embed_liftVecToLcmLeft]
      exact hcond (Submodule.mem_sup_left
        ((mem_projectedControllabilitySubspace_iff A₁ B₁ _).mpr ⟨x₀, hx₀, rfl⟩))
    exact (embed_mem_projectedControllabilitySubspace_iff Az Bz _).mp hz
  have hy_mem : liftVecToLcmRight p q yₑ ∈ controllabilitySubspace Az Bz := by
    have hz : embed (pnatLcm p q) (liftVecToLcmRight p q yₑ) ∈
        projectedControllabilitySubspace Az Bz := by
      rw [embed_liftVecToLcmRight]
      exact hcond (Submodule.mem_sup_right
        ((mem_projectedControllabilitySubspace_iff A₂ B₂ _).mpr ⟨yₑ, hyₑ, rfl⟩))
    exact (embed_mem_projectedControllabilitySubspace_iff Az Bz _).mp hz
  rw [isQuotientSteerable_iff _ _ ht]
  exact Submodule.sub_mem _ hy_mem
    (exp_smul_mulVec_mem_controllabilitySubspace Az Bz (tₑ - t₀) hx_mem)

/-! ### 2. Lifted systems (`\eqref{lsystem}`) and linear transient models -/

private lemma pnatLcm_eq_mul_left' (p q : ℕ+) :
    (pnatLcm p q : ℕ) = (p : ℕ) * (pnatLcmDivLeft p q : ℕ) :=
  (Nat.mul_div_cancel' (Nat.dvd_lcm_left (p : ℕ) (q : ℕ))).symm

private lemma pnatLcm_eq_mul_right' (p q : ℕ+) :
    (pnatLcm p q : ℕ) = (q : ℕ) * (pnatLcmDivRight p q : ℕ) :=
  (Nat.mul_div_cancel' (Nat.dvd_lcm_right (p : ℕ) (q : ℕ))).symm

/-- Lifted state matrix $\mathbf{A}_1 = A_1 \otimes \mathbf{J}_{n/p} \in \mathbb{R}^{n \times n}$
(`n = lcm(p, q)`, `\eqref{lsystem}`, `Manuscript.tex:576`). -/
@[expose]
noncomputable def liftedA1 (p q : ℕ+) (A₁ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin (pnatLcm p q)) ℝ :=
  (matLiftJ A₁ (pnatLcmDivLeft p q)).submatrix
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left (p : ℕ) (q : ℕ))).symm)
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left (p : ℕ) (q : ℕ))).symm)

/-- Lifted input matrix $\mathbf{B}_1 = B_1 \otimes \mathbf{1}_{n/p} \in \mathbb{R}^{n \times r}$
(`n = lcm(p, q)`, `\eqref{lsystem}`, `Manuscript.tex:577`). -/
@[expose]
noncomputable def liftedB1 (p q r : ℕ+) (B₁ : Matrix (Fin p) (Fin r) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin r) ℝ :=
  (matLiftOnes B₁ (pnatLcmDivLeft p q)).submatrix
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_left (p : ℕ) (q : ℕ))).symm) id

/-- Lifted state matrix $\mathbf{A}_2 = A_2 \otimes \mathbf{J}_{n/q} \in \mathbb{R}^{n \times n}$
(`n = lcm(p, q)`, `\eqref{lsystem}`, `Manuscript.tex:578`). -/
@[expose]
noncomputable def liftedA2 (p q : ℕ+) (A₂ : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin (pnatLcm p q)) ℝ :=
  (matLiftJ A₂ (pnatLcmDivRight p q)).submatrix
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right (p : ℕ) (q : ℕ))).symm)
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right (p : ℕ) (q : ℕ))).symm)

/-- Lifted input matrix $\mathbf{B}_2 = B_2 \otimes \mathbf{1}_{n/q} \in \mathbb{R}^{n \times s}$
(`n = lcm(p, q)`, `\eqref{lsystem}`, `Manuscript.tex:578`). -/
@[expose]
noncomputable def liftedB2 (p q s : ℕ+) (B₂ : Matrix (Fin q) (Fin s) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin s) ℝ :=
  (matLiftOnes B₂ (pnatLcmDivRight p q)).submatrix
    (finCongr (Nat.mul_div_cancel' (Nat.dvd_lcm_right (p : ℕ) (q : ℕ))).symm) id

private lemma matLiftJ_mulVec_vecKronecker_ones {r : ℕ+} (k : ℕ+)
    (A : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) :
    matLiftJ A k *ᵥ vecKronecker x (onesVec k) = vecKronecker (A *ᵥ x) (onesVec k) := by
  change kroneckerReindex A (avgMatrix k) *ᵥ vecKronecker x (onesVec k) = _
  rw [kroneckerReindex_mulVec_vecKronecker, avgMatrix_mulVec_onesVec k.pos]

private lemma liftedA1_apply {p q : ℕ+} (A₁ : Matrix (Fin p) (Fin p) ℝ)
    (i j : Fin (pnatLcm p q)) :
    liftedA1 p q A₁ i j =
      A₁ ⟨(i : ℕ) / (pnatLcmDivLeft p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivLeft p q).pos).mpr
            ((pnatLcm_eq_mul_left' p q) ▸ i.isLt)⟩
        ⟨(j : ℕ) / (pnatLcmDivLeft p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivLeft p q).pos).mpr
            ((pnatLcm_eq_mul_left' p q) ▸ j.isLt)⟩ *
        (1 / ((pnatLcmDivLeft p q : ℕ) : ℝ)) := by
  change kroneckerReindex A₁ (avgMatrix (pnatLcmDivLeft p q))
    (Fin.cast (pnatLcm_eq_mul_left' p q) i) (Fin.cast (pnatLcm_eq_mul_left' p q) j) = _
  rw [kroneckerReindex_apply, avgMatrix_apply]
  rfl

private lemma liftedA2_apply {p q : ℕ+} (A₂ : Matrix (Fin q) (Fin q) ℝ)
    (i j : Fin (pnatLcm p q)) :
    liftedA2 p q A₂ i j =
      A₂ ⟨(i : ℕ) / (pnatLcmDivRight p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivRight p q).pos).mpr
            ((pnatLcm_eq_mul_right' p q) ▸ i.isLt)⟩
        ⟨(j : ℕ) / (pnatLcmDivRight p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivRight p q).pos).mpr
            ((pnatLcm_eq_mul_right' p q) ▸ j.isLt)⟩ *
        (1 / ((pnatLcmDivRight p q : ℕ) : ℝ)) := by
  change kroneckerReindex A₂ (avgMatrix (pnatLcmDivRight p q))
    (Fin.cast (pnatLcm_eq_mul_right' p q) i) (Fin.cast (pnatLcm_eq_mul_right' p q) j) = _
  rw [kroneckerReindex_apply, avgMatrix_apply]
  rfl

private lemma liftedB1_apply {p q r : ℕ+} (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (i : Fin (pnatLcm p q)) (j : Fin r) :
    liftedB1 p q r B₁ i j =
      B₁ ⟨(i : ℕ) / (pnatLcmDivLeft p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivLeft p q).pos).mpr
            ((pnatLcm_eq_mul_left' p q) ▸ i.isLt)⟩ j := rfl

private lemma liftedB2_apply {p q s : ℕ+} (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (i : Fin (pnatLcm p q)) (j : Fin s) :
    liftedB2 p q s B₂ i j =
      B₂ ⟨(i : ℕ) / (pnatLcmDivRight p q : ℕ),
          (Nat.div_lt_iff_lt_mul (pnatLcmDivRight p q).pos).mpr
            ((pnatLcm_eq_mul_right' p q) ▸ i.isLt)⟩ j := rfl

private lemma liftVecToLcmLeft_val {p q : ℕ+} (x : Fin p → ℝ) (i : Fin (pnatLcm p q)) :
    liftVecToLcmLeft p q x i =
      x ⟨(i : ℕ) / (pnatLcmDivLeft p q : ℕ),
        (Nat.div_lt_iff_lt_mul (pnatLcmDivLeft p q).pos).mpr
          ((pnatLcm_eq_mul_left' p q) ▸ i.isLt)⟩ := by
  rw [liftVecToLcmLeft_apply, vecKronecker_apply, onesVec_apply, mul_one]
  rfl

private lemma liftVecToLcmRight_val {p q : ℕ+} (y : Fin q → ℝ) (i : Fin (pnatLcm p q)) :
    liftVecToLcmRight p q y i =
      y ⟨(i : ℕ) / (pnatLcmDivRight p q : ℕ),
        (Nat.div_lt_iff_lt_mul (pnatLcmDivRight p q).pos).mpr
          ((pnatLcm_eq_mul_right' p q) ▸ i.isLt)⟩ := by
  rw [liftVecToLcmRight_apply, vecKronecker_apply, onesVec_apply, mul_one]
  rfl

/-- Action of $\mathbf{A}_1$ on a left-lifted vector:
$\mathbf{A}_1 (x \otimes \mathbf{1}_{n/p}) = (A_1 x) \otimes \mathbf{1}_{n/p}$. -/
theorem liftedA1_mulVec_liftVecToLcmLeft {p q : ℕ+}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) :
    liftedA1 p q A₁ *ᵥ liftVecToLcmLeft p q x = liftVecToLcmLeft p q (A₁ *ᵥ x) := by
  ext i
  have h := congrFun (matLiftJ_mulVec_vecKronecker_ones (pnatLcmDivLeft p q) A₁ x)
    (Fin.cast (pnatLcm_eq_mul_left' p q) i)
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  rw [liftVecToLcmLeft_apply]
  refine (Fintype.sum_equiv (finCongr (pnatLcm_eq_mul_left' p q)) _ _ fun j ↦ ?_).trans h
  rw [liftVecToLcmLeft_apply]
  rfl

/-- Action of $\mathbf{B}_1$ on an input vector:
$\mathbf{B}_1 u = (B_1 u) \otimes \mathbf{1}_{n/p}$. -/
theorem liftedB1_mulVec {p q r : ℕ+}
    (B₁ : Matrix (Fin p) (Fin r) ℝ) (u : Fin r → ℝ) :
    liftedB1 p q r B₁ *ᵥ u = liftVecToLcmLeft p q (B₁ *ᵥ u) := by
  ext i
  rw [liftVecToLcmLeft_apply]
  exact congrFun (matLiftOnes_mulVec B₁ (pnatLcmDivLeft p q) u)
    (Fin.cast (pnatLcm_eq_mul_left' p q) i)

/-- Action of $\mathbf{A}_2$ on a right-lifted vector:
$\mathbf{A}_2 (y \otimes \mathbf{1}_{n/q}) = (A_2 y) \otimes \mathbf{1}_{n/q}$. -/
theorem liftedA2_mulVec_liftVecToLcmRight {p q : ℕ+}
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (y : Fin q → ℝ) :
    liftedA2 p q A₂ *ᵥ liftVecToLcmRight p q y = liftVecToLcmRight p q (A₂ *ᵥ y) := by
  ext i
  have h := congrFun (matLiftJ_mulVec_vecKronecker_ones (pnatLcmDivRight p q) A₂ y)
    (Fin.cast (pnatLcm_eq_mul_right' p q) i)
  simp only [Matrix.mulVec, dotProduct] at h ⊢
  rw [liftVecToLcmRight_apply]
  refine (Fintype.sum_equiv (finCongr (pnatLcm_eq_mul_right' p q)) _ _ fun j ↦ ?_).trans h
  rw [liftVecToLcmRight_apply]
  rfl

/-- Action of $\mathbf{B}_2$ on an input vector:
$\mathbf{B}_2 u = (B_2 u) \otimes \mathbf{1}_{n/q}$. -/
theorem liftedB2_mulVec {p q s : ℕ+}
    (B₂ : Matrix (Fin q) (Fin s) ℝ) (u : Fin s → ℝ) :
    liftedB2 p q s B₂ *ᵥ u = liftVecToLcmRight p q (B₂ *ᵥ u) := by
  ext i
  rw [liftVecToLcmRight_apply]
  exact congrFun (matLiftOnes_mulVec B₂ (pnatLcmDivRight p q) u)
    (Fin.cast (pnatLcm_eq_mul_right' p q) i)

/-- Generalized linear transient state matrix $\mathbf{A}(\alpha, \beta) =
\alpha \mathbf{A}_1 + \beta \mathbf{A}_2 \in \mathbb{R}^{n \times n}$
(`\eqref{csystem}`, `\eqref{last}`, `Manuscript.tex:583, 624`). -/
@[expose]
noncomputable def transientA {p q : ℕ+} (α β : ℝ)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (A₂ : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin (pnatLcm p q)) ℝ :=
  α • liftedA1 p q A₁ + β • liftedA2 p q A₂

/-- Generalized linear transient combined input matrix
$\mathbf{B}(\alpha, \beta) = [\alpha \mathbf{B}_1 \mid \beta \mathbf{B}_2] \in
\mathbb{R}^{n \times (r + s)}$ (`\eqref{csystem}`, `\eqref{last}`, `Manuscript.tex:583, 624`). -/
@[expose]
noncomputable def transientB {p q r s : ℕ+} (α β : ℝ)
    (B₁ : Matrix (Fin p) (Fin r) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ) :
    Matrix (Fin (pnatLcm p q)) (Fin (r + s : ℕ+)) ℝ :=
  hcatMat (α • liftedB1 p q r B₁) (β • liftedB2 p q s B₂)

/-- Controllable subspace splitting of the linear transient model (`Manuscript.tex:607-615`):
$\bar{\mathcal{C}}_z = \mathrm{span}\{\bar{\mathbf{C}}_1^*\} +
\mathrm{span}\{\bar{\mathbf{C}}_2^*\}$. -/
theorem projectedControllabilitySubspace_transient_eq_sup {p q r s : ℕ+} (α β : ℝ)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ) :
    projectedControllabilitySubspace (transientA α β A₁ A₂) (transientB α β B₁ B₂) =
      projectedControllabilitySubspace (transientA α β A₁ A₂) (α • liftedB1 p q r B₁) ⊔
        projectedControllabilitySubspace (transientA α β A₁ A₂) (β • liftedB2 p q s B₂) := by
  rw [projectedControllabilitySubspace_eq_projectedSubspace,
    projectedControllabilitySubspace_eq_projectedSubspace,
    projectedControllabilitySubspace_eq_projectedSubspace,
    transientB, controllabilitySubspace_hcatMat, projectedSubspace_sup]

/-! ### 3. Proposition 1 (`\label{z-theo}`): Counterexample, non-vacuity, and sharp repair -/

/-- Exact formal statement of **Proposition 1** (`\label{z-theo}`, `Manuscript.tex:596-599`)
under all standing and local hypotheses from Theorem 1 (`p < q`,
$\exists \mathcal{C}_{2^*} \le \mathcal{C}_2$ with
$\bar{\mathcal{C}}_1 \vec{\oplus} \bar{\mathcal{C}}_{2^*} = \bar{\mathbb{R}}^q$) and Cheng's
convex weight $\mu = m_1 / (m_1 + m_2)$ with $m_1, m_2 > 0$ (`Manuscript.tex:585`). -/
def Proposition1Statement : Prop :=
  ∀ (p q r s : ℕ+) (hpq : (p : ℕ) < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ),
    (∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsProjectedEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star) →
    ∀ (m₁ m₂ : ℝ), 0 < m₁ → 0 < m₂ →
      let μ : ℝ := m₁ / (m₁ + m₂)
      projectedControllabilitySubspace A₁ B₁ ⊔ projectedControllabilitySubspace A₂ B₂ ≤
        projectedControllabilitySubspace
          (transientA μ (1 - μ) A₁ A₂) (transientB μ (1 - μ) B₁ B₂)

private lemma sum_fin_eq {d k : ℕ} (h : d = k) (f : Fin d → ℝ) :
    (∑ i : Fin d, f i) = ∑ i : Fin k, f (Fin.cast h.symm i) := by
  subst h
  rfl

private def ceA1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
private def ceB1 : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
private noncomputable def ceA2 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0; 1, 0, 0, 0; -(1/2 : ℝ), -(1/2 : ℝ), 0, 0; -(1/2 : ℝ), -(1/2 : ℝ), 0, 0]
private def ceB2 : Matrix (Fin 4) (Fin 1) ℝ := !![0; 0; 1; -1]

private lemma ceA1_controllable : controllabilitySubspace ceA1 ceB1 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hb0 : ceB1 *ᵥ ![1] ∈ controllabilitySubspace ceA1 ceB1 :=
    mulVec_B_mem_controllabilitySubspace ceA1 ceB1 ![1]
  have hb1 : ceA1 *ᵥ (ceB1 *ᵥ ![1]) ∈ controllabilitySubspace ceA1 ceB1 :=
    mulVec_mem_controllabilitySubspace ceA1 ceB1 hb0
  have hx : x = x 0 • (ceB1 *ᵥ ![1]) + x 1 • (ceA1 *ᵥ (ceB1 *ᵥ ![1])) := by
    ext i
    fin_cases i <;>
      simp [ceA1, ceB1, dotProduct, Fin.sum_univ_two]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)

private lemma ceA2_controllable : controllabilitySubspace ceA2 ceB2 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  let v₀ : Fin 4 → ℝ := ceB2 *ᵥ ![1]
  let v₁ : Fin 4 → ℝ := ceA2 *ᵥ v₀
  let v₂ : Fin 4 → ℝ := ceA2 *ᵥ v₁
  let v₃ : Fin 4 → ℝ := ceA2 *ᵥ v₂
  have hv₀ : v₀ ∈ controllabilitySubspace ceA2 ceB2 :=
    mulVec_B_mem_controllabilitySubspace ceA2 ceB2 ![1]
  have hv₁ : v₁ ∈ controllabilitySubspace ceA2 ceB2 :=
    mulVec_mem_controllabilitySubspace ceA2 ceB2 hv₀
  have hv₂ : v₂ ∈ controllabilitySubspace ceA2 ceB2 :=
    mulVec_mem_controllabilitySubspace ceA2 ceB2 hv₁
  have hv₃ : v₃ ∈ controllabilitySubspace ceA2 ceB2 :=
    mulVec_mem_controllabilitySubspace ceA2 ceB2 hv₂
  have hv₀_eq : v₀ = ![0, 0, 1, -1] := by
    ext i; fin_cases i <;> simp [v₀, ceB2]
  have hv₁_eq : v₁ = ![1, 0, 0, 0] := by
    ext i; rw [show v₁ = ceA2 *ᵥ ![0, 0, 1, -1] by rw [← hv₀_eq]]
    fin_cases i <;> simp [ceA2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv₂_eq : v₂ = ![0, 1, -(1/2 : ℝ), -(1/2 : ℝ)] := by
    ext i; rw [show v₂ = ceA2 *ᵥ ![1, 0, 0, 0] by rw [← hv₁_eq]]
    fin_cases i <;> simp [ceA2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hv₃_eq : v₃ = ![-(1/2 : ℝ), 0, -(1/2 : ℝ), -(1/2 : ℝ)] := by
    ext i; rw [show v₃ = ceA2 *ᵥ ![0, 1, -(1/2 : ℝ), -(1/2 : ℝ)] by rw [← hv₂_eq]]
    fin_cases i <;> simp [ceA2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx : x = ((x 2 - x 3) / 2) • v₀ + (x 0 - (x 1 + x 2 + x 3) / 2) • v₁ +
      (x 1) • v₂ + (-(x 1 + x 2 + x 3)) • v₃ := by
    ext i
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, hv₀_eq, hv₁_eq, hv₂_eq, hv₃_eq]
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hv₀) (Submodule.smul_mem _ _ hv₁))
    (Submodule.smul_mem _ _ hv₂)) (Submodule.smul_mem _ _ hv₃)

private def ceC2star : Submodule ℝ (Fin 4 → ℝ) where
  carrier := {y : Fin 4 → ℝ | y 0 = 0 ∧ y 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by rw [Pi.add_apply, hx.1, hy.1, add_zero],
    by rw [Pi.add_apply, hx.2, hy.2, add_zero]⟩
  smul_mem' c x hx := ⟨by rw [Pi.smul_apply, smul_eq_mul, hx.1, mul_zero],
    by rw [Pi.smul_apply, smul_eq_mul, hx.2, mul_zero]⟩

private lemma ce_two_le_four : ((2 : ℕ+) : ℕ) ≤ (4 : ℕ+) := by decide

private lemma ce_direct_sum :
    IsProjectedEmbeddedDirectSum (m := (2 : ℕ+)) (n := (4 : ℕ+))
      ce_two_le_four
      (controllabilitySubspace (ceA1 : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℝ)
        (ceB1 : Matrix (Fin (2 : ℕ+)) (Fin (1 : ℕ+)) ℝ))
      ceC2star := by
  refine (isProjectedEmbeddedDirectSum_iff ce_two_le_four _ _).mpr
    ((isEmbeddedDirectSum_iff ce_two_le_four _ _).mpr ?_)
  change IsCompl (embeddedSubspace (by decide : (2 : ℕ) ≤ 4) (controllabilitySubspace ceA1 ceB1))
    ceC2star
  rw [ceA1_controllable, isCompl_iff, codisjoint_iff, Submodule.disjoint_def]
  constructor
  · intro y hy1 hy2
    rcases (mem_embeddedSubspace_iff (by decide : (2 : ℕ) ≤ 4) ⊤ y).mp hy1 with ⟨x, _, rfl⟩
    have h0 : x 0 = 0 := by simpa [zeroPadMap_apply] using hy2.1
    have h1 : x 1 = 0 := by simpa [zeroPadMap_apply] using hy2.2
    ext i
    fin_cases i <;> simp [zeroPadMap_apply, h0, h1]
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    rw [Submodule.mem_sup]
    let x : Fin 2 → ℝ := ![y 0, y 1]
    let w : Fin 4 → ℝ := ![0, 0, y 2, y 3]
    refine ⟨zeroPadMap (by decide : (2 : ℕ) ≤ 4) x,
      (mem_embeddedSubspace_iff (by decide : (2 : ℕ) ≤ 4) ⊤ _).mpr ⟨x, trivial, rfl⟩,
      w, ⟨rfl, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [x, w, zeroPadMap_apply]

/-- **Non-vacuity of Proposition 1's hypotheses**: All standing and local hypotheses of
Proposition 1 (`p < q`, $\exists \mathcal{C}_{2^*} \le \mathcal{C}_2$ with
$\bar{\mathcal{C}}_1 \vec{\oplus} \bar{\mathcal{C}}_{2^*} = \bar{\mathbb{R}}^q$, and
$m_1, m_2 > 0$) are jointly satisfied by a concrete controllable pair $(A_1, B_1)$ on
$\mathbb{R}^2$ and $(A_2, B_2)$ on $\mathbb{R}^4$. -/
theorem proposition1_hypotheses_nonvacuous :
    ∃ (p q r s : ℕ+) (hpq : (p : ℕ) < q)
      (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
      (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
      (C₂star : Submodule ℝ (Fin q → ℝ)) (m₁ m₂ : ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsProjectedEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star ∧
      0 < m₁ ∧ 0 < m₂ :=
  ⟨2, 4, 1, 1, by decide, ceA1, ceB1, ceA2, ceB2, ceC2star, 1, 1,
    by change ceC2star ≤ controllabilitySubspace ceA2 ceB2; rw [ceA2_controllable]; exact le_top,
    ce_direct_sum, one_pos, one_pos⟩

private lemma pnatLcm_ce_val : (pnatLcm (2 : ℕ+) (4 : ℕ+) : ℕ) = 4 := by
  change Nat.lcm 2 4 = 4; decide

private lemma pnatLcmDivLeft_ce_val : (pnatLcmDivLeft (2 : ℕ+) (4 : ℕ+) : ℕ) = 2 := by
  change Nat.lcm 2 4 / 2 = 2; decide

private lemma pnatLcmDivRight_ce_val : (pnatLcmDivRight (2 : ℕ+) (4 : ℕ+) : ℕ) = 1 := by
  change Nat.lcm 2 4 / 4 = 1; decide

/-- **Disproof of Proposition 1** (`\label{z-theo}`, `Manuscript.tex:596-620`):
Proposition 1 is false even when both subsystems $(A_1, B_1)$ on $\mathbb{R}^2$ and
$(A_2, B_2)$ on $\mathbb{R}^4$ are completely controllable (so Theorem 1's direct-sum condition
holds) and $\mu = 1/2$ ($m_1 = m_2 = 1$). Because $\mathbf{A}^* = \frac{1}{2}(\mathbf{A}_1 +
\mathbf{A}_2)$ cancels the bottom two rows of $\mathbf{A}_1$ against those of $\mathbf{A}_2$,
the controllable subspace $\mathcal{C}_z^*$ lies inside the proper hyperplane
$\{z \in \mathbb{R}^4 \mid z_3 + z_4 = 0\}$, failing to contain $\mathcal{C}_2 = \mathbb{R}^4$. -/
theorem proposition1_false : ¬ Proposition1Statement := by
  intro hProp
  have hle := hProp 2 4 1 1 (by decide) ceA1 ceB1 ceA2 ceB2
    ⟨ceC2star, by
      change ceC2star ≤ controllabilitySubspace ceA2 ceB2
      rw [ceA2_controllable]; exact le_top, ce_direct_sum⟩ 1 1 one_pos one_pos
  set Az := transientA (p := (2 : ℕ+)) (q := (4 : ℕ+))
    ((1 : ℝ) / (1 + 1)) (1 - (1 : ℝ) / (1 + 1)) ceA1 ceA2
  set Bz := transientB (p := (2 : ℕ+)) (q := (4 : ℕ+)) (r := (1 : ℕ+)) (s := (1 : ℕ+))
    ((1 : ℝ) / (1 + 1)) (1 - (1 : ℝ) / (1 + 1)) ceB1 ceB2
  have h2lt : 2 < (pnatLcm (2 : ℕ+) (4 : ℕ+) : ℕ) := by rw [pnatLcm_ce_val]; decide
  have h3lt : 3 < (pnatLcm (2 : ℕ+) (4 : ℕ+) : ℕ) := by rw [pnatLcm_ce_val]; decide
  let W : Submodule ℝ (Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)) → ℝ) :=
    { carrier := {z | z ⟨2, h2lt⟩ + z ⟨3, h3lt⟩ = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy ↦ by
        change _ + _ = 0 at hx hy ⊢
        simp only [Pi.add_apply]
        linarith
      smul_mem' := fun c x hx ↦ by
        change _ + _ = 0 at hx ⊢
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination c * hx }
  have hAz_row2 : ∀ j : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)), Az ⟨2, h2lt⟩ j = 0 := by
    intro j
    have hjlt : (j : ℕ) < 4 := pnatLcm_ce_val ▸ j.isLt
    have hj_eq : j = Fin.cast pnatLcm_ce_val.symm ⟨(j : ℕ), hjlt⟩ := Fin.ext rfl
    rw [hj_eq]
    generalize (⟨(j : ℕ), hjlt⟩ : Fin 4) = k
    have h1 := liftedA1_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) ceA1 ⟨2, h2lt⟩
      (Fin.cast pnatLcm_ce_val.symm k)
    have h2 := liftedA2_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) ceA2 ⟨2, h2lt⟩
      (Fin.cast pnatLcm_ce_val.symm k)
    simp only [Az, transientA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, h2]
    simp only [pnatLcmDivLeft_ce_val, pnatLcmDivRight_ce_val]
    fin_cases k <;> simp [ceA1, ceA2] <;> norm_num
  have hAz_row3 : ∀ j : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)), Az ⟨3, h3lt⟩ j = 0 := by
    intro j
    have hjlt : (j : ℕ) < 4 := pnatLcm_ce_val ▸ j.isLt
    have hj_eq : j = Fin.cast pnatLcm_ce_val.symm ⟨(j : ℕ), hjlt⟩ := Fin.ext rfl
    rw [hj_eq]
    generalize (⟨(j : ℕ), hjlt⟩ : Fin 4) = k
    have h1 := liftedA1_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) ceA1 ⟨3, h3lt⟩
      (Fin.cast pnatLcm_ce_val.symm k)
    have h2 := liftedA2_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) ceA2 ⟨3, h3lt⟩
      (Fin.cast pnatLcm_ce_val.symm k)
    simp only [Az, transientA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, h2]
    simp only [pnatLcmDivLeft_ce_val, pnatLcmDivRight_ce_val]
    fin_cases k <;> simp [ceA1, ceA2] <;> norm_num
  have hAz_W : ∀ v : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)) → ℝ, Az *ᵥ v ∈ W := by
    intro v
    change (Az *ᵥ v) ⟨2, h2lt⟩ + (Az *ᵥ v) ⟨3, h3lt⟩ = 0
    simp only [Matrix.mulVec, dotProduct]
    have h2 : ∑ j : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)), Az ⟨2, h2lt⟩ j * v j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hAz_row2 j, zero_mul]
    have h3 : ∑ j : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+)), Az ⟨3, h3lt⟩ j * v j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hAz_row3 j, zero_mul]
    rw [h2, h3, add_zero]
  have hBz_W : ∀ u : Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+) → ℝ, Bz *ᵥ u ∈ W := by
    intro u
    change (Bz *ᵥ u) ⟨2, h2lt⟩ + (Bz *ᵥ u) ⟨3, h3lt⟩ = 0
    have hB1 : ∀ (k : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+))) (c : Fin (1 : ℕ+)),
        (((1 : ℝ) / (1 + 1)) • liftedB1 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB1) k c =
          ((1 : ℝ) / (1 + 1)) * ceB1 ⟨(k : ℕ) / 2, by
            have hk : (k : ℕ) < 4 := pnatLcm_ce_val ▸ k.isLt; omega⟩ c := by
      intro k c
      rw [Matrix.smul_apply, smul_eq_mul,
        liftedB1_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) (r := (1 : ℕ+)) ceB1 k c]
      congr 2
    have hB2 : ∀ (k : Fin (pnatLcm (2 : ℕ+) (4 : ℕ+))) (c : Fin (1 : ℕ+)),
        ((1 - (1 : ℝ) / (1 + 1)) • liftedB2 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB2) k c =
          (1 - (1 : ℝ) / (1 + 1)) * ceB2 ⟨(k : ℕ) / 1, by
            have hk : (k : ℕ) < 4 := pnatLcm_ce_val ▸ k.isLt; omega⟩ c := by
      intro k c
      rw [Matrix.smul_apply, smul_eq_mul,
        liftedB2_apply (p := (2 : ℕ+)) (q := (4 : ℕ+)) (s := (1 : ℕ+)) ceB2 k c]
      congr 2
    have hsum : ∀ j : Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+), Bz ⟨2, h2lt⟩ j + Bz ⟨3, h3lt⟩ j = 0 := by
      intro j
      have h2eq : (((1 : ℕ+) + (1 : ℕ+) : ℕ+) : ℕ) = 2 := rfl
      have hjlt : (j : ℕ) < 2 := j.isLt
      have hj_eq : j = Fin.cast h2eq.symm ⟨(j : ℕ), hjlt⟩ := Fin.ext rfl
      rw [hj_eq]
      generalize (⟨(j : ℕ), hjlt⟩ : Fin 2) = j'
      simp only [Bz, transientB, hcatMat_apply]
      fin_cases j'
      · change (if hj : (0 : ℕ) < 1 then
            (((1 : ℝ) / (1 + 1)) • liftedB1 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB1) ⟨2, h2lt⟩ ⟨0, hj⟩
          else _) + (if hj : (0 : ℕ) < 1 then
            (((1 : ℝ) / (1 + 1)) • liftedB1 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB1) ⟨3, h3lt⟩ ⟨0, hj⟩
          else _) = 0
        simp only [Nat.zero_lt_one, ↓reduceDIte]
        rw [hB1, hB1]
        simp [ceB1]
      · change (if hj : (1 : ℕ) < 1 then _ else
            ((1 - (1 : ℝ) / (1 + 1)) • liftedB2 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB2)
              ⟨2, h2lt⟩ ⟨1 - 1, by decide⟩) +
          (if hj : (1 : ℕ) < 1 then _ else
            ((1 - (1 : ℝ) / (1 + 1)) • liftedB2 (2 : ℕ+) (4 : ℕ+) (1 : ℕ+) ceB2)
              ⟨3, h3lt⟩ ⟨1 - 1, by decide⟩) = 0
        simp only [lt_irrefl, ↓reduceDIte]
        rw [hB2, hB2]
        simp [ceB2]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← add_mul, hsum j, zero_mul]
  have hCz_le_W : controllabilitySubspace Az Bz ≤ W := by
    rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    change (Az ^ k * Bz) *ᵥ u ∈ W
    cases k with
    | zero =>
      simp only [pow_zero, Matrix.one_mul]
      exact hBz_W u
    | succ k =>
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
      exact hAz_W _
  let e₂ : Fin 4 → ℝ := ![0, 0, 1, 0]
  have he₂_mem : embed (4 : ℕ+) e₂ ∈ projectedControllabilitySubspace Az Bz := by
    refine hle (Submodule.mem_sup_right
      ((mem_projectedControllabilitySubspace_iff (r := (4 : ℕ+)) (m := (1 : ℕ+)) ceA2 ceB2 _).mpr
        ⟨e₂, ?_, rfl⟩))
    change e₂ ∈ controllabilitySubspace ceA2 ceB2
    rw [ceA2_controllable]
    trivial
  have he₂_lift : liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂ ∈ controllabilitySubspace Az Bz := by
    rw [← embed_liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂] at he₂_mem
    exact (embed_mem_projectedControllabilitySubspace_iff Az Bz _).mp he₂_mem
  have hW_e₂ : liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂ ∈ W := hCz_le_W he₂_lift
  have hval : (liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂) ⟨2, h2lt⟩ +
      (liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂) ⟨3, h3lt⟩ = 1 := by
    rw [liftVecToLcmRight_val (p := (2 : ℕ+)) (q := (4 : ℕ+)) (y := e₂) ⟨2, h2lt⟩,
      liftVecToLcmRight_val (p := (2 : ℕ+)) (q := (4 : ℕ+)) (y := e₂) ⟨3, h3lt⟩]
    simp only [pnatLcmDivRight_ce_val]
    change e₂ 2 + e₂ 3 = 1
    simp [e₂]
  have hzero : (liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂) ⟨2, h2lt⟩ +
      (liftVecToLcmRight (2 : ℕ+) (4 : ℕ+) e₂) ⟨3, h3lt⟩ = 0 := hW_e₂
  linarith

/-- **Sharp repair of Proposition 1** (`\label{z-theo}`, covering both Cheng's $\mu \in (0, 1)$
and Remark 1's $\alpha, \beta \neq 0$):
If $\alpha \neq 0$, $\beta \neq 0$, and the cross-action images
$\mathbf{A}_2(\mathcal{C}_1^{\mathrm{lift}})$ and
$\mathbf{A}_1(\mathcal{C}_2^{\mathrm{lift}})$ lie inside $\mathcal{C}_z$ (for instance when
$\mathbf{A}_2$ preserves $\mathcal{C}_1^{\mathrm{lift}}$ and $\mathbf{A}_1$ preserves
$\mathcal{C}_2^{\mathrm{lift}}$), then $\bar{\mathcal{C}}_1 + \bar{\mathcal{C}}_2 \le
\bar{\mathcal{C}}_z$. -/
theorem proposition1_repaired {p q r s : ℕ+} {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hcross₁ : ∀ x ∈ controllabilitySubspace A₁ B₁,
      liftedA2 p q A₂ *ᵥ liftVecToLcmLeft p q x ∈
        controllabilitySubspace (transientA α β A₁ A₂) (transientB α β B₁ B₂))
    (hcross₂ : ∀ y ∈ controllabilitySubspace A₂ B₂,
      liftedA1 p q A₁ *ᵥ liftVecToLcmRight p q y ∈
        controllabilitySubspace (transientA α β A₁ A₂) (transientB α β B₁ B₂)) :
    projectedControllabilitySubspace A₁ B₁ ⊔ projectedControllabilitySubspace A₂ B₂ ≤
      projectedControllabilitySubspace (transientA α β A₁ A₂) (transientB α β B₁ B₂) := by
  set Az := transientA α β A₁ A₂
  set Bz := transientB α β B₁ B₂
  have h1_ind : ∀ k : ℕ, ∀ u : Fin r → ℝ,
      liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) ∈ controllabilitySubspace Az Bz := by
    intro k
    induction k with
    | zero =>
      intro u
      obtain ⟨w, hw⟩ := hcatMat_mulVec_left (α • liftedB1 p q r B₁) (β • liftedB2 p q s B₂) u
      have hmem : Bz *ᵥ w ∈ controllabilitySubspace Az Bz :=
        mulVec_B_mem_controllabilitySubspace Az Bz w
      have heq : Bz *ᵥ w = α • liftVecToLcmLeft p q (B₁ *ᵥ u) := by
        change hcatMat (α • liftedB1 p q r B₁) (β • liftedB2 p q s B₂) *ᵥ w = _
        rw [hw, smul_mulVec, liftedB1_mulVec]
      rw [heq] at hmem
      have hscaled := Submodule.smul_mem _ α⁻¹ hmem
      simpa [smul_smul, inv_mul_cancel₀ hα] using hscaled
    | succ k ih =>
      intro u
      have hv_orig : (A₁ ^ k * B₁) *ᵥ u ∈ controllabilitySubspace A₁ B₁ := by
        rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
        exact le_iSup (fun j : ℕ ↦ LinearMap.range ((A₁ ^ j * B₁).mulVecLin)) k ⟨u, rfl⟩
      have hv_Cz : liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) ∈ controllabilitySubspace Az Bz :=
        ih u
      have hAz_v : Az *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) ∈
          controllabilitySubspace Az Bz :=
        mulVec_mem_controllabilitySubspace Az Bz hv_Cz
      have hA2_v : liftedA2 p q A₂ *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) ∈
          controllabilitySubspace Az Bz :=
        hcross₁ _ hv_orig
      have hdiff : Az *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) -
          β • (liftedA2 p q A₂ *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u)) ∈
          controllabilitySubspace Az Bz :=
        Submodule.sub_mem _ hAz_v (Submodule.smul_mem _ β hA2_v)
      have hrew : Az *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u) -
          β • (liftedA2 p q A₂ *ᵥ liftVecToLcmLeft p q ((A₁ ^ k * B₁) *ᵥ u)) =
          α • liftVecToLcmLeft p q ((A₁ ^ (k + 1) * B₁) *ᵥ u) := by
        simp only [Az, transientA, add_mulVec, smul_mulVec, add_sub_cancel_right]
        rw [liftedA1_mulVec_liftVecToLcmLeft, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rw [hrew] at hdiff
      have hscaled := Submodule.smul_mem _ α⁻¹ hdiff
      simpa [smul_smul, inv_mul_cancel₀ hα] using hscaled
  have h2_ind : ∀ k : ℕ, ∀ v : Fin s → ℝ,
      liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) ∈ controllabilitySubspace Az Bz := by
    intro k
    induction k with
    | zero =>
      intro v
      obtain ⟨w, hw⟩ := hcatMat_mulVec_right (α • liftedB1 p q r B₁) (β • liftedB2 p q s B₂) v
      have hmem : Bz *ᵥ w ∈ controllabilitySubspace Az Bz :=
        mulVec_B_mem_controllabilitySubspace Az Bz w
      have heq : Bz *ᵥ w = β • liftVecToLcmRight p q (B₂ *ᵥ v) := by
        change hcatMat (α • liftedB1 p q r B₁) (β • liftedB2 p q s B₂) *ᵥ w = _
        rw [hw, smul_mulVec, liftedB2_mulVec]
      rw [heq] at hmem
      have hscaled := Submodule.smul_mem _ β⁻¹ hmem
      simpa [smul_smul, inv_mul_cancel₀ hβ] using hscaled
    | succ k ih =>
      intro v
      have hv_orig : (A₂ ^ k * B₂) *ᵥ v ∈ controllabilitySubspace A₂ B₂ := by
        rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
        exact le_iSup (fun j : ℕ ↦ LinearMap.range ((A₂ ^ j * B₂).mulVecLin)) k ⟨v, rfl⟩
      have hv_Cz : liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) ∈ controllabilitySubspace Az Bz :=
        ih v
      have hAz_v : Az *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) ∈
          controllabilitySubspace Az Bz :=
        mulVec_mem_controllabilitySubspace Az Bz hv_Cz
      have hA1_v : liftedA1 p q A₁ *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) ∈
          controllabilitySubspace Az Bz :=
        hcross₂ _ hv_orig
      have hdiff : Az *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) -
          α • (liftedA1 p q A₁ *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v)) ∈
          controllabilitySubspace Az Bz :=
        Submodule.sub_mem _ hAz_v (Submodule.smul_mem _ α hA1_v)
      have hrew : Az *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v) -
          α • (liftedA1 p q A₁ *ᵥ liftVecToLcmRight p q ((A₂ ^ k * B₂) *ᵥ v)) =
          β • liftVecToLcmRight p q ((A₂ ^ (k + 1) * B₂) *ᵥ v) := by
        simp only [Az, transientA, add_mulVec, smul_mulVec, add_sub_cancel_left]
        rw [liftedA2_mulVec_liftVecToLcmRight, mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rw [hrew] at hdiff
      have hscaled := Submodule.smul_mem _ β⁻¹ hdiff
      simpa [smul_smul, inv_mul_cancel₀ hβ] using hscaled
  refine sup_le ?_ ?_
  · intro z hz
    rw [mem_projectedControllabilitySubspace_iff] at hz ⊢
    rcases hz with ⟨x, hx, rfl⟩
    rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def] at hx
    have hmap : liftVecToLcmLeft p q x ∈ controllabilitySubspace Az Bz := by
      have hle : (⨆ k : ℕ, LinearMap.range ((A₁ ^ k * B₁).mulVecLin)) ≤
          Submodule.comap (liftVecToLcmLeft p q) (controllabilitySubspace Az Bz) := by
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨u, rfl⟩
        exact h1_ind k u
      exact hle hx
    rw [← embed_liftVecToLcmLeft p q x]
    exact ⟨liftVecToLcmLeft p q x, hmap, rfl⟩
  · intro z hz
    rw [mem_projectedControllabilitySubspace_iff] at hz ⊢
    rcases hz with ⟨y, hy, rfl⟩
    rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def] at hy
    have hmap : liftVecToLcmRight p q y ∈ controllabilitySubspace Az Bz := by
      have hle : (⨆ k : ℕ, LinearMap.range ((A₂ ^ k * B₂).mulVecLin)) ≤
          Submodule.comap (liftVecToLcmRight p q) (controllabilitySubspace Az Bz) := by
        refine iSup_le fun k ↦ ?_
        rintro _ ⟨v, rfl⟩
        exact h2_ind k v
      exact hle hy
    rw [← embed_liftVecToLcmRight p q y]
    exact ⟨liftVecToLcmRight p q y, hmap, rfl⟩

/-! ### 4. Remark 1 (`\label{R3}`): Generalized transient model with parameters $\alpha, \beta$ -/

/-- **Remark 1** (`\label{R3}`, `\eqref{last}`, `Manuscript.tex:621-627`):
Relaxing Cheng's convex combination constraint $\mu \in (0, 1)$ to arbitrary parameters
$\alpha, \beta \in \mathbb{R}$ (in particular $\alpha, \beta > 0$ without requiring
$\alpha + \beta = 1$) whose generalized transient dynamics `\eqref{last}` satisfies
`\eqref{equa_trans_dyna}` ($\bar{\mathcal{C}}_1 + \bar{\mathcal{C}}_2 \le \bar{\mathcal{C}}_z$)
suffices to steer $\bar{x}_0 \in \bar{\mathcal{C}}_1$ to $\bar{y}_e \in \bar{\mathcal{C}}_2$
on any transient interval $[t_0, t_e]$ ($t_0 < t_e$). -/
theorem remark1_generalized_transient_steering {p q r s : ℕ+} {α β : ℝ}
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hcond : projectedControllabilitySubspace A₁ B₁ ⊔ projectedControllabilitySubspace A₂ B₂ ≤
      projectedControllabilitySubspace (transientA α β A₁ A₂) (transientB α β B₁ B₂))
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ)
    {x₀ : Fin p → ℝ} (hx₀ : x₀ ∈ controllabilitySubspace A₁ B₁)
    {yₑ : Fin q → ℝ} (hyₑ : yₑ ∈ controllabilitySubspace A₂ B₂) :
    IsQuotientSteerable (transientA α β A₁ A₂) (transientB α β B₁ B₂) t₀ tₑ
      (liftVecToLcmLeft p q x₀) (liftVecToLcmRight p q yₑ) :=
  corollary2_sufficient_for_C1_C2_steering A₁ B₁ A₂ B₂
    (transientA α β A₁ A₂) (transientB α β B₁ B₂) hcond ht hx₀ hyₑ

/-! ### 5. Example 1 (`\label{E1}`, `Manuscript.tex:630-719`) -/

private lemma pnatLcm_ex_val : (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) = 6 := by
  change Nat.lcm 2 3 = 6; decide

private lemma pnatLcmDivLeft_ex_val : (pnatLcmDivLeft (2 : ℕ+) (3 : ℕ+) : ℕ) = 3 := by
  change Nat.lcm 2 3 / 2 = 3; decide

private lemma pnatLcmDivRight_ex_val : (pnatLcmDivRight (2 : ℕ+) (3 : ℕ+) : ℕ) = 2 := by
  change Nat.lcm 2 3 / 3 = 2; decide

/-- Matrix $A_1 \in \mathbb{R}^{2 \times 2}$ of Example 1 (`Manuscript.tex:643-646`). -/
def exA1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Matrix $B_1 \in \mathbb{R}^{2 \times 1}$ of Example 1 (`Manuscript.tex:646-649`). -/
def exB1 : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Matrix $A_2 \in \mathbb{R}^{3 \times 3}$ of Example 1 (`Manuscript.tex:650-654`). -/
def exA2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 1, 0]

/-- Matrix $B_2 \in \mathbb{R}^{3 \times 1}$ of Example 1 (`Manuscript.tex:654-658`). -/
def exB2 : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

private noncomputable def exAz1Raw : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 1/2, 3/4, 3/4;
     0, 0, 0, 1/2, 3/4, 3/4;
     0, 0, 0, 1/2, 1/2, 1/2;
     0, 0, 0, 0,   0,   0;
     0, 0, 1/4, 1/4, 0, 0;
     0, 0, 1/4, 1/4, 0, 0]

private noncomputable def exBz1Raw : Matrix (Fin 6) (Fin 2) ℝ :=
  !![0, 0; 0, 0; 0, 1/2; 3/2, 1/2; 3/2, 0; 3/2, 0]

/-- Explicit $6 \times 6$ transient state matrix of Example 1 for $\alpha = 3/2, \beta = 1/2$
(`Manuscript.tex:667-674`). -/
noncomputable def exAz1 : Matrix (Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)))
    (Fin (pnatLcm (2 : ℕ+) (3 : ℕ+))) ℝ :=
  exAz1Raw.submatrix (finCongr pnatLcm_ex_val) (finCongr pnatLcm_ex_val)

/-- Explicit $6 \times 2$ transient input matrix $[B_{z_1, 1} \mid B_{z_1, 2}]$ of Example 1
for $\alpha = 3/2, \beta = 1/2$ (`Manuscript.tex:674-688`). -/
noncomputable def exBz1 : Matrix (Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)))
    (Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+)) ℝ :=
  exBz1Raw.submatrix (finCongr pnatLcm_ex_val) id

/-- Verification that `transientA (3/2) (1/2) exA1 exA2 = exAz1` (`Manuscript.tex:665-674`). -/
theorem ex_transientA_eq :
    transientA (p := (2 : ℕ+)) (q := (3 : ℕ+)) (3 / 2 : ℝ) (1 / 2 : ℝ) exA1 exA2 = exAz1 := by
  ext i j
  have hilt : (i : ℕ) < 6 := pnatLcm_ex_val ▸ i.isLt
  have hjlt : (j : ℕ) < 6 := pnatLcm_ex_val ▸ j.isLt
  have hi_eq : i = Fin.cast pnatLcm_ex_val.symm ⟨(i : ℕ), hilt⟩ := Fin.ext rfl
  have hj_eq : j = Fin.cast pnatLcm_ex_val.symm ⟨(j : ℕ), hjlt⟩ := Fin.ext rfl
  rw [hi_eq, hj_eq]
  generalize (⟨(i : ℕ), hilt⟩ : Fin 6) = i'
  generalize (⟨(j : ℕ), hjlt⟩ : Fin 6) = j'
  have h1 := liftedA1_apply (p := (2 : ℕ+)) (q := (3 : ℕ+)) exA1
    (Fin.cast pnatLcm_ex_val.symm i') (Fin.cast pnatLcm_ex_val.symm j')
  have h2 := liftedA2_apply (p := (2 : ℕ+)) (q := (3 : ℕ+)) exA2
    (Fin.cast pnatLcm_ex_val.symm i') (Fin.cast pnatLcm_ex_val.symm j')
  simp only [transientA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h1, h2]
  simp only [pnatLcmDivLeft_ex_val, pnatLcmDivRight_ex_val]
  change _ = exAz1Raw i' j'
  fin_cases i' <;> fin_cases j' <;> simp [exA1, exA2, exAz1Raw] <;> norm_num

/-- Verification that `transientB (3/2) (1/2) exB1 exB2 = exBz1` (`Manuscript.tex:674-688`). -/
theorem ex_transientB_eq :
    transientB (p := (2 : ℕ+)) (q := (3 : ℕ+)) (r := (1 : ℕ+)) (s := (1 : ℕ+))
      (3 / 2 : ℝ) (1 / 2 : ℝ) exB1 exB2 = exBz1 := by
  ext i j
  have hilt : (i : ℕ) < 6 := pnatLcm_ex_val ▸ i.isLt
  have hi_eq : i = Fin.cast pnatLcm_ex_val.symm ⟨(i : ℕ), hilt⟩ := Fin.ext rfl
  have h2eq : (((1 : ℕ+) + (1 : ℕ+) : ℕ+) : ℕ) = 2 := rfl
  have hjlt : (j : ℕ) < 2 := j.isLt
  have hj_eq : j = Fin.cast h2eq.symm ⟨(j : ℕ), hjlt⟩ := Fin.ext rfl
  rw [hi_eq, hj_eq]
  generalize (⟨(i : ℕ), hilt⟩ : Fin 6) = i'
  generalize (⟨(j : ℕ), hjlt⟩ : Fin 2) = j'
  change hcatMat ((3 / 2 : ℝ) • liftedB1 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB1)
      ((1 / 2 : ℝ) • liftedB2 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB2)
      (Fin.cast pnatLcm_ex_val.symm i') (Fin.cast h2eq.symm j') = exBz1Raw i' j'
  have hB1 : ∀ (k : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+))) (c : Fin (1 : ℕ+)),
      ((3 / 2 : ℝ) • liftedB1 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB1) k c =
        (3 / 2 : ℝ) * exB1 ⟨(k : ℕ) / 3, by
          have hk : (k : ℕ) < 6 := pnatLcm_ex_val ▸ k.isLt; omega⟩ c := by
    intro k c
    rw [Matrix.smul_apply, smul_eq_mul,
      liftedB1_apply (p := (2 : ℕ+)) (q := (3 : ℕ+)) (r := (1 : ℕ+)) exB1 k c]
    congr 2
  have hB2 : ∀ (k : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+))) (c : Fin (1 : ℕ+)),
      ((1 / 2 : ℝ) • liftedB2 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB2) k c =
        (1 / 2 : ℝ) * exB2 ⟨(k : ℕ) / 2, by
          have hk : (k : ℕ) < 6 := pnatLcm_ex_val ▸ k.isLt; omega⟩ c := by
    intro k c
    rw [Matrix.smul_apply, smul_eq_mul,
      liftedB2_apply (p := (2 : ℕ+)) (q := (3 : ℕ+)) (s := (1 : ℕ+)) exB2 k c]
    congr 2
  rw [hcatMat_apply]
  fin_cases j'
  · change (if hj : (0 : ℕ) < 1 then
        ((3 / 2 : ℝ) • liftedB1 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB1)
          (Fin.cast pnatLcm_ex_val.symm i') ⟨0, hj⟩
      else _) = exBz1Raw i' 0
    simp only [Nat.zero_lt_one, ↓reduceDIte]
    rw [hB1]
    fin_cases i' <;> simp [exB1, exBz1Raw]
  · change (if hj : (1 : ℕ) < 1 then _ else
        ((1 / 2 : ℝ) • liftedB2 (2 : ℕ+) (3 : ℕ+) (1 : ℕ+) exB2)
          (Fin.cast pnatLcm_ex_val.symm i') ⟨1 - 1, by decide⟩) = exBz1Raw i' 1
    simp only [lt_irrefl, ↓reduceDIte]
    rw [hB2]
    fin_cases i' <;> simp [exB2, exBz1Raw]

/-- Verification of $\mathcal{C}_1 = \mathbb{R}^2$ in Example 1 (`Manuscript.tex:664`). -/
theorem ex_controllabilitySubspace_1 : controllabilitySubspace exA1 exB1 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hb0 : exB1 *ᵥ ![1] ∈ controllabilitySubspace exA1 exB1 :=
    mulVec_B_mem_controllabilitySubspace exA1 exB1 ![1]
  have hb1 : exA1 *ᵥ (exB1 *ᵥ ![1]) ∈ controllabilitySubspace exA1 exB1 :=
    mulVec_mem_controllabilitySubspace exA1 exB1 hb0
  have hx : x = x 1 • (exB1 *ᵥ ![1]) + x 0 • (exA1 *ᵥ (exB1 *ᵥ ![1])) := by
    ext i
    fin_cases i <;> simp [exA1, exB1, dotProduct, Fin.sum_univ_two]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)

/-- Verification of $\mathcal{C}_2 = \mathbb{R}^3$ in Example 1 (`Manuscript.tex:664`). -/
theorem ex_controllabilitySubspace_2 : controllabilitySubspace exA2 exB2 = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hb0 : exB2 *ᵥ ![1] ∈ controllabilitySubspace exA2 exB2 :=
    mulVec_B_mem_controllabilitySubspace exA2 exB2 ![1]
  have hb1 : exA2 *ᵥ (exB2 *ᵥ ![1]) ∈ controllabilitySubspace exA2 exB2 :=
    mulVec_mem_controllabilitySubspace exA2 exB2 hb0
  have hb2 : exA2 *ᵥ (exA2 *ᵥ (exB2 *ᵥ ![1])) ∈ controllabilitySubspace exA2 exB2 :=
    mulVec_mem_controllabilitySubspace exA2 exB2 hb1
  have hv0 : exB2 *ᵥ ![1] = ![(0 : ℝ), 1, 0] := by
    ext i; fin_cases i <;> simp [exB2]
  have hv1 : exA2 *ᵥ (exB2 *ᵥ ![1]) = ![(0 : ℝ), 0, 1] := by
    rw [hv0]; ext i; fin_cases i <;> simp [exA2]
  have hv2 : exA2 *ᵥ (exA2 *ᵥ (exB2 *ᵥ ![1])) = ![(1 : ℝ), 0, 0] := by
    rw [hv1]; ext i; fin_cases i <;> simp [exA2]
  have hy : y = y 1 • (exB2 *ᵥ ![1]) + y 2 • (exA2 *ᵥ (exB2 *ᵥ ![1])) +
      y 0 • (exA2 *ᵥ (exA2 *ᵥ (exB2 *ᵥ ![1]))) := by
    rw [hv2, hv1, hv0]
    ext i
    fin_cases i <;> simp
  rw [hy]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hb0) (Submodule.smul_mem _ _ hb1)) (Submodule.smul_mem _ _ hb2)

private lemma ex0lt : 0 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide
private lemma ex1lt : 1 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide
private lemma ex2lt : 2 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide
private lemma ex3lt : 3 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide
private lemma ex4lt : 4 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide
private lemma ex5lt : 5 < (pnatLcm (2 : ℕ+) (3 : ℕ+) : ℕ) := by rw [pnatLcm_ex_val]; decide

/-- The 4-dimensional invariant subspace $\{v \in \mathbb{R}^6 \mid v_1 = v_2 \land v_5 = v_6\}$
equal to $\mathcal{C}_{z_1}$ in Example 1 (`Manuscript.tex:702`). -/
def exCz1Subspace : Submodule ℝ (Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ) where
  carrier := {v | v ⟨0, ex0lt⟩ = v ⟨1, ex1lt⟩ ∧ v ⟨4, ex4lt⟩ = v ⟨5, ex5lt⟩}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by rw [Pi.add_apply, Pi.add_apply, hx.1, hy.1],
    by rw [Pi.add_apply, Pi.add_apply, hx.2, hy.2]⟩
  smul_mem' c x hx := ⟨by rw [Pi.smul_apply, Pi.smul_apply, hx.1],
    by rw [Pi.smul_apply, Pi.smul_apply, hx.2]⟩

private lemma exBz1_mulVec_apply (u : Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+) → ℝ) (i : Fin 6) :
    (exBz1 *ᵥ u) (Fin.cast pnatLcm_ex_val.symm i) = (exBz1Raw *ᵥ u) i := rfl

private lemma exAz1_mulVec_apply (v : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ) (i : Fin 6) :
    (exAz1 *ᵥ v) (Fin.cast pnatLcm_ex_val.symm i) =
      (exAz1Raw *ᵥ fun j : Fin 6 ↦ v (Fin.cast pnatLcm_ex_val.symm j)) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_eq pnatLcm_ex_val]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Verification of $\mathcal{C}_{z_1}$ in Example 1 (`Manuscript.tex:701-702`):
the controllable subspace of `(exAz1, exBz1)` is precisely `exCz1Subspace`, spanned by the four
vectors $(0,0,0,3/2,3/2,3/2)^T$, $(3,3,9/4,0,3/8,3/8)^T$, $(0,0,1/2,1/2,0,0)^T$, and
$(1/4,1/4,1/4,0,1/4,1/4)^T$. -/
theorem ex_controllabilitySubspace_z1 :
    controllabilitySubspace exAz1 exBz1 = exCz1Subspace := by
  let u₁ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let u₂ : Fin 2 → ℝ := ![(0 : ℝ), 1]
  let g₁ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ := exBz1 *ᵥ u₁
  let g₂ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ := exAz1 *ᵥ g₁
  let g₃ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ := exBz1 *ᵥ u₂
  let g₄ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) → ℝ := exAz1 *ᵥ g₃
  have hg₁ : g₁ ∈ controllabilitySubspace exAz1 exBz1 :=
    mulVec_B_mem_controllabilitySubspace exAz1 exBz1 u₁
  have hg₂ : g₂ ∈ controllabilitySubspace exAz1 exBz1 :=
    mulVec_mem_controllabilitySubspace exAz1 exBz1 hg₁
  have hg₃ : g₃ ∈ controllabilitySubspace exAz1 exBz1 :=
    mulVec_B_mem_controllabilitySubspace exAz1 exBz1 u₂
  have hg₄ : g₄ ∈ controllabilitySubspace exAz1 exBz1 :=
    mulVec_mem_controllabilitySubspace exAz1 exBz1 hg₃
  have hg₁_val : ∀ i : Fin 6, g₁ (Fin.cast pnatLcm_ex_val.symm i) =
      (![(0 : ℝ), 0, 0, 3/2, 3/2, 3/2] : Fin 6 → ℝ) i := by
    intro i
    rw [show g₁ (Fin.cast pnatLcm_ex_val.symm i) = (exBz1Raw *ᵥ u₁) i from exBz1_mulVec_apply u₁ i]
    fin_cases i <;> simp [exBz1Raw, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg₂_val : ∀ i : Fin 6, g₂ (Fin.cast pnatLcm_ex_val.symm i) =
      (![(3 : ℝ), 3, 9/4, 0, 3/8, 3/8] : Fin 6 → ℝ) i := by
    intro i
    rw [show g₂ (Fin.cast pnatLcm_ex_val.symm i) =
      (exAz1Raw *ᵥ fun j : Fin 6 ↦ g₁ (Fin.cast pnatLcm_ex_val.symm j)) i from
      exAz1_mulVec_apply g₁ i]
    have hfun : (fun j : Fin 6 ↦ g₁ (Fin.cast pnatLcm_ex_val.symm j)) =
        ![(0 : ℝ), 0, 0, 3/2, 3/2, 3/2] := funext hg₁_val
    rw [hfun]
    fin_cases i <;> simp [exAz1Raw, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  have hg₃_val : ∀ i : Fin 6, g₃ (Fin.cast pnatLcm_ex_val.symm i) =
      (![(0 : ℝ), 0, 1/2, 1/2, 0, 0] : Fin 6 → ℝ) i := by
    intro i
    rw [show g₃ (Fin.cast pnatLcm_ex_val.symm i) = (exBz1Raw *ᵥ u₂) i from exBz1_mulVec_apply u₂ i]
    fin_cases i <;> simp [exBz1Raw, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg₄_val : ∀ i : Fin 6, g₄ (Fin.cast pnatLcm_ex_val.symm i) =
      (![(1/4 : ℝ), 1/4, 1/4, 0, 1/4, 1/4] : Fin 6 → ℝ) i := by
    intro i
    rw [show g₄ (Fin.cast pnatLcm_ex_val.symm i) =
      (exAz1Raw *ᵥ fun j : Fin 6 ↦ g₃ (Fin.cast pnatLcm_ex_val.symm j)) i from
      exAz1_mulVec_apply g₃ i]
    have hfun : (fun j : Fin 6 ↦ g₃ (Fin.cast pnatLcm_ex_val.symm j)) =
        ![(0 : ℝ), 0, 1/2, 1/2, 0, 0] := funext hg₃_val
    rw [hfun]
    fin_cases i <;> simp [exAz1Raw, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> norm_num
  apply le_antisymm
  · rw [controllabilitySubspace_eq_reachableSubmodule, reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    change (exAz1 ^ k * exBz1) *ᵥ u ∈ exCz1Subspace
    cases k with
    | zero =>
      simp only [pow_zero, Matrix.one_mul]
      change (exBz1 *ᵥ u) (Fin.cast pnatLcm_ex_val.symm 0) =
          (exBz1 *ᵥ u) (Fin.cast pnatLcm_ex_val.symm 1) ∧
        (exBz1 *ᵥ u) (Fin.cast pnatLcm_ex_val.symm 4) =
          (exBz1 *ᵥ u) (Fin.cast pnatLcm_ex_val.symm 5)
      rw [exBz1_mulVec_apply, exBz1_mulVec_apply, exBz1_mulVec_apply, exBz1_mulVec_apply]
      constructor <;> simp [exBz1Raw, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | succ k =>
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
      set w := (exAz1 ^ k * exBz1) *ᵥ u
      change (exAz1 *ᵥ w) (Fin.cast pnatLcm_ex_val.symm 0) =
          (exAz1 *ᵥ w) (Fin.cast pnatLcm_ex_val.symm 1) ∧
        (exAz1 *ᵥ w) (Fin.cast pnatLcm_ex_val.symm 4) =
          (exAz1 *ᵥ w) (Fin.cast pnatLcm_ex_val.symm 5)
      rw [exAz1_mulVec_apply, exAz1_mulVec_apply, exAz1_mulVec_apply, exAz1_mulVec_apply]
      constructor <;> simp [exAz1Raw, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · intro v hv
    rcases hv with ⟨h01, h45⟩
    let a := v ⟨0, ex0lt⟩
    let b := v ⟨2, ex2lt⟩
    let c := v ⟨3, ex3lt⟩
    let d := v ⟨4, ex4lt⟩
    let c₁ : ℝ := 2 / 27 * (5 * a - 7 * b + 7 * c + 2 * d)
    let c₂ : ℝ := 8 / 27 * (2 * a - b + c - d)
    let c₃ : ℝ := 2 / 9 * (-5 * a + 7 * b + 2 * c - 2 * d)
    let c₄ : ℝ := 4 / 9 * (-7 * a + 8 * b - 8 * c + 8 * d)
    have hv_eq : v = c₁ • g₁ + c₂ • g₂ + c₃ • g₃ + c₄ • g₄ := by
      ext i
      have hilt : (i : ℕ) < 6 := pnatLcm_ex_val ▸ i.isLt
      have hi_eq : i = Fin.cast pnatLcm_ex_val.symm ⟨(i : ℕ), hilt⟩ := Fin.ext rfl
      rw [hi_eq]
      generalize (⟨(i : ℕ), hilt⟩ : Fin 6) = i'
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg₁_val, hg₂_val, hg₃_val, hg₄_val]
      fin_cases i'
      · change a = _; simp [c₁, c₂, c₃, c₄]; ring
      · change v ⟨1, ex1lt⟩ = _; rw [← h01]; change a = _; simp [c₁, c₂, c₃, c₄]; ring
      · change b = _; simp [c₁, c₂, c₃, c₄]; ring
      · change c = _; simp [c₁, c₂, c₃, c₄]; ring
      · change d = _; simp [c₁, c₂, c₃, c₄]; ring
      · change v ⟨5, ex5lt⟩ = _; rw [← h45]; change d = _; simp [c₁, c₂, c₃, c₄]; ring
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hg₁) (Submodule.smul_mem _ _ hg₂))
      (Submodule.smul_mem _ _ hg₃)) (Submodule.smul_mem _ _ hg₄)

/-- Verification of the printed matrix typo in $C_{z_1}$ (`Manuscript.tex:695`):
the 3rd coordinate of $\mathbf{A}_{z_1} \mathbf{B}_{z_1, 1}$ is $9/4$ (matching
`Manuscript.tex:702`), not the printed $4/9$ in `Manuscript.tex:695`. -/
theorem ex_Cz1_erratum_entry_2_1 :
    let u₁ : Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+) → ℝ := ![(1 : ℝ), 0]
    let i₂ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) := ⟨2, by change 2 < Nat.lcm 2 3; decide⟩
    (exAz1 *ᵥ (exBz1 *ᵥ u₁)) i₂ = (9 / 4 : ℝ) ∧
      (exAz1 *ᵥ (exBz1 *ᵥ u₁)) i₂ ≠ (4 / 9 : ℝ) := by
  intro u₁ i₂
  have h : (exAz1 *ᵥ (exBz1 *ᵥ u₁)) i₂ = (9 / 4 : ℝ) := by
    change (exAz1 *ᵥ (exBz1 *ᵥ u₁)) (Fin.cast pnatLcm_ex_val.symm 2) = (9 / 4 : ℝ)
    rw [exAz1_mulVec_apply]
    have hb : (fun j : Fin 6 ↦ (exBz1 *ᵥ u₁) (Fin.cast pnatLcm_ex_val.symm j)) =
        exBz1Raw *ᵥ u₁ := funext (exBz1_mulVec_apply u₁)
    rw [hb]
    simp [exAz1Raw, exBz1Raw, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- Verification of the printed matrix typo in $C_{z_1}$ (`Manuscript.tex:697-698`):
the 5th coordinate of $\mathbf{A}_{z_1}^2 \mathbf{B}_{z_1, 2}$ is $1/16$, not the printed
$3/8$ in `Manuscript.tex:697`. -/
theorem ex_Cz1_erratum_entry_4_2 :
    let u₂ : Fin ((1 : ℕ+) + (1 : ℕ+) : ℕ+) → ℝ := ![(0 : ℝ), 1]
    let i₄ : Fin (pnatLcm (2 : ℕ+) (3 : ℕ+)) := ⟨4, by change 4 < Nat.lcm 2 3; decide⟩
    (exAz1 *ᵥ (exAz1 *ᵥ (exBz1 *ᵥ u₂))) i₄ = (1 / 16 : ℝ) ∧
      (exAz1 *ᵥ (exAz1 *ᵥ (exBz1 *ᵥ u₂))) i₄ ≠ (3 / 8 : ℝ) := by
  intro u₂ i₄
  have h : (exAz1 *ᵥ (exAz1 *ᵥ (exBz1 *ᵥ u₂))) i₄ = (1 / 16 : ℝ) := by
    change (exAz1 *ᵥ (exAz1 *ᵥ (exBz1 *ᵥ u₂))) (Fin.cast pnatLcm_ex_val.symm 4) = (1 / 16 : ℝ)
    rw [exAz1_mulVec_apply]
    have h1 : (fun j : Fin 6 ↦ (exAz1 *ᵥ (exBz1 *ᵥ u₂)) (Fin.cast pnatLcm_ex_val.symm j)) =
        exAz1Raw *ᵥ (exBz1Raw *ᵥ u₂) := by
      ext j
      rw [exAz1_mulVec_apply]
      have hb : (fun k : Fin 6 ↦ (exBz1 *ᵥ u₂) (Fin.cast pnatLcm_ex_val.symm k)) =
          exBz1Raw *ᵥ u₂ := funext (exBz1_mulVec_apply u₂)
      rw [hb]
    rw [h1]
    simp [exAz1Raw, exBz1Raw, u₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_six]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- Verification of Corollary 2's condition $\bar{\mathcal{C}}_1 + \bar{\mathcal{C}}_2 \le
\bar{\mathcal{C}}_{z_1}$ in Example 1 (`Manuscript.tex:703-711`). -/
theorem ex_corollary2_condition :
    projectedControllabilitySubspace (r := (2 : ℕ+)) (m := (1 : ℕ+)) exA1 exB1 ⊔
        projectedControllabilitySubspace (r := (3 : ℕ+)) (m := (1 : ℕ+)) exA2 exB2 ≤
      projectedControllabilitySubspace
        (transientA (p := (2 : ℕ+)) (q := (3 : ℕ+)) (3 / 2 : ℝ) (1 / 2 : ℝ) exA1 exA2)
        (transientB (p := (2 : ℕ+)) (q := (3 : ℕ+)) (r := (1 : ℕ+)) (s := (1 : ℕ+))
          (3 / 2 : ℝ) (1 / 2 : ℝ) exB1 exB2) := by
  rw [ex_transientA_eq, ex_transientB_eq]
  refine sup_le ?_ ?_
  · intro z hz
    rcases (mem_projectedControllabilitySubspace_iff
      (r := (2 : ℕ+)) (m := (1 : ℕ+)) exA1 exB1 z).mp hz with ⟨x, _, rfl⟩
    rw [mem_projectedControllabilitySubspace_iff, ← embed_liftVecToLcmLeft (2 : ℕ+) (3 : ℕ+) x]
    refine ⟨liftVecToLcmLeft (2 : ℕ+) (3 : ℕ+) x, ?_, rfl⟩
    rw [ex_controllabilitySubspace_z1]
    constructor <;> simp only [liftVecToLcmLeft_val, pnatLcmDivLeft_ex_val]
  · intro z hz
    rcases (mem_projectedControllabilitySubspace_iff
      (r := (3 : ℕ+)) (m := (1 : ℕ+)) exA2 exB2 z).mp hz with ⟨y, _, rfl⟩
    rw [mem_projectedControllabilitySubspace_iff, ← embed_liftVecToLcmRight (2 : ℕ+) (3 : ℕ+) y]
    refine ⟨liftVecToLcmRight (2 : ℕ+) (3 : ℕ+) y, ?_, rfl⟩
    rw [ex_controllabilitySubspace_z1]
    constructor <;> simp only [liftVecToLcmRight_val, pnatLcmDivRight_ex_val]

/-- Complementary subspace $\mathcal{C}_{2^*} = \mathrm{span}\{(0, 0, 1)^T\} \le \mathcal{C}_2$
of Example 1 (`Manuscript.tex:713`). -/
def exC2star : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {y : Fin 3 → ℝ | y 0 = 0 ∧ y 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by rw [Pi.add_apply, hx.1, hy.1, add_zero],
    by rw [Pi.add_apply, hx.2, hy.2, add_zero]⟩
  smul_mem' c x hx := ⟨by rw [Pi.smul_apply, smul_eq_mul, hx.1, mul_zero],
    by rw [Pi.smul_apply, smul_eq_mul, hx.2, mul_zero]⟩

/-- Verification of $\mathcal{C}_1 \vec{\oplus} \mathcal{C}_{2^*} = \mathbb{R}^3$ in Example 1
(`Manuscript.tex:713-717`). -/
theorem ex_direct_sum_R3 :
    exC2star ≤ controllabilitySubspace exA2 exB2 ∧
      IsEmbeddedDirectSum (by decide : (2 : ℕ) ≤ 3)
        (controllabilitySubspace exA1 exB1) exC2star := by
  refine ⟨by rw [ex_controllabilitySubspace_2]; exact le_top, ?_⟩
  rw [isEmbeddedDirectSum_iff, ex_controllabilitySubspace_1, isCompl_iff, codisjoint_iff,
    Submodule.disjoint_def]
  constructor
  · intro y hy1 hy2
    rcases (mem_embeddedSubspace_iff (by decide : (2 : ℕ) ≤ 3) ⊤ y).mp hy1 with ⟨x, _, rfl⟩
    have h0 : x 0 = 0 := by simpa [zeroPadMap_apply] using hy2.1
    have h1 : x 1 = 0 := by simpa [zeroPadMap_apply] using hy2.2
    ext i
    fin_cases i <;> simp [zeroPadMap_apply, h0, h1]
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    rw [Submodule.mem_sup]
    let x : Fin 2 → ℝ := ![y 0, y 1]
    let w : Fin 3 → ℝ := ![0, 0, y 2]
    refine ⟨zeroPadMap (by decide : (2 : ℕ) ≤ 3) x,
      (mem_embeddedSubspace_iff (by decide : (2 : ℕ) ≤ 3) ⊤ _).mpr ⟨x, trivial, rfl⟩,
      w, ⟨rfl, rfl⟩, ?_⟩
    ext i
    fin_cases i <;> simp [x, w, zeroPadMap_apply]

/-- **Example 1 transient realizability** (`Manuscript.tex:718`):
By Corollary 1, the dimension-varying control system of Example 1 properly realizes its
transient dynamics between any states on any interval $[t_0, t_e]$ ($t_0 < t_e$). -/
theorem ex_transient_realizable {t₀ tₑ : ℝ} (ht : t₀ < tₑ)
    (w₀ yₑ : Fin 3 → ℝ) :
    IsTransientRealizableEuclidean (q := (3 : ℕ+)) (r := (1 : ℕ+)) (s := (1 : ℕ+))
      (paddedA (by decide : (2 : ℕ) ≤ 3) exA1)
      (paddedB (by decide : (2 : ℕ) ≤ 3) exB1)
      exA2 exB2 t₀ tₑ w₀ yₑ :=
  corollary1_euclidean_realization (p := (2 : ℕ+)) (q := (3 : ℕ+)) (r := (1 : ℕ+)) (s := (1 : ℕ+))
    (by decide) exA1 exB1 exA2 exB2 ⟨exC2star, ex_direct_sum_R3⟩ ht w₀ yₑ

end Papers.arxiv_2303_00432
