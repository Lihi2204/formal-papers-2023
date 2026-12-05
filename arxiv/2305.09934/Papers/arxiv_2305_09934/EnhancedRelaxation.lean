module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.LiftedRelaxation

import Mathlib.Analysis.Matrix.Order

/-!
# Positive-Semidefinite Modulus-Product Enhancement `(ECSDP)`

This module formalizes the enhanced semidefinite relaxation `(ECSDP)` obtained by imposing the
global real positive-semidefinite constraint $R \succeq 0$ on the lifted modulus-product matrix,
proves its position in the semidefinite relaxation hierarchy
`(CSDP) ≤ (ECSDP1) ≤ (ECSDP) ≤ (CQP)`, establishes the generic McCormick-dropping simplification
under origin-in-hull phase conditions, and provides a non-degenerate `Fin 2` joint-feasibility
witness.

## Main declarations

- **Enhanced relaxation `(ECSDP)` and dominance hierarchy**:
  `Papers.arxiv_2305_09934.IsECSDPFeasible`, `Papers.arxiv_2305_09934.isECSDPFeasible_def`,
  `Papers.arxiv_2305_09934.isECSDPFeasible_iff`,
  `Papers.arxiv_2305_09934.ecsdpFeasibleSet`,
  `Papers.arxiv_2305_09934.ecsdpFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpObjValues`, `Papers.arxiv_2305_09934.ecsdpObjValues_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpObjValues_iff`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_of_isECSDPFeasible`,
  `Papers.arxiv_2305_09934.nonneg_entry_of_isECSDPFeasible`,
  `Papers.arxiv_2305_09934.isECSDPFeasible_of_isCQPFeasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_subset_ecsdpObjValues`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_subset_ecsdp1ObjValues`,
  `Papers.arxiv_2305_09934.bddBelow_csdpObjValues`,
  `Papers.arxiv_2305_09934.sInf_csdp_le_ecsdp1_le_ecsdp_le_cqp`.
- **Generic McCormick-dropping simplification**:
  `Papers.arxiv_2305_09934.image_frobInner_fst_eq`,
  `Papers.arxiv_2305_09934.diagSqrtOuter`, `Papers.arxiv_2305_09934.diagSqrtOuter_def`,
  `Papers.arxiv_2305_09934.diagSqrtOuter_apply`,
  `Papers.arxiv_2305_09934.diagSqrtOuter_properties`,
  `Papers.arxiv_2305_09934.IsECSDPDropMcCormickFeasible`,
  `Papers.arxiv_2305_09934.isECSDPDropMcCormickFeasible_def`,
  `Papers.arxiv_2305_09934.isECSDPDropMcCormickFeasible_iff`,
  `Papers.arxiv_2305_09934.ecsdpDropMcCormickFeasibleSet`,
  `Papers.arxiv_2305_09934.ecsdpDropMcCormickFeasibleSet_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpDropMcCormickFeasibleSet_iff`,
  `Papers.arxiv_2305_09934.ecsdpDropMcCormickObjValues`,
  `Papers.arxiv_2305_09934.ecsdpDropMcCormickObjValues_def`,
  `Papers.arxiv_2305_09934.mem_ecsdpDropMcCormickObjValues_iff`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_iff_exists_dropMcCormick`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_eq_ecsdpDropMcCormickObjValues`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_eq_sInf_ecsdpDropMcCormickObjValues`.
- **Non-vacuity witness**:
  `Papers.arxiv_2305_09934.enhancedRelaxation_nonempty_witness`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- `\label{ECSDP2}` (Section 4, lines 610–621): `Papers.arxiv_2305_09934.IsECSDPFeasible`,
  `Papers.arxiv_2305_09934.ecsdpFeasibleSet`, `Papers.arxiv_2305_09934.ecsdpObjValues`,
  `Papers.arxiv_2305_09934.isECSDP1Feasible_of_isECSDPFeasible`,
  `Papers.arxiv_2305_09934.isECSDPFeasible_of_isCQPFeasible`,
  `Papers.arxiv_2305_09934.cqpObjValues_subset_ecsdpObjValues`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_subset_ecsdp1ObjValues`,
  `Papers.arxiv_2305_09934.sInf_csdp_le_ecsdp1_le_ecsdp_le_cqp`.
- Section 4 generic constraint-dropping discussion following `\label{thm5}` (lines 687–689):
  `Papers.arxiv_2305_09934.IsECSDPDropMcCormickFeasible`,
  `Papers.arxiv_2305_09934.exists_isECSDPFeasible_iff_exists_dropMcCormick`,
  `Papers.arxiv_2305_09934.ecsdpObjValues_eq_ecsdpDropMcCormickObjValues`,
  `Papers.arxiv_2305_09934.sInf_ecsdpObjValues_eq_sInf_ecsdpDropMcCormickObjValues`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Part A: Enhanced relaxation `(ECSDP)` and dominance hierarchy -/

section EnhancedRelaxation

/-- Feasibility predicate for the enhanced semidefinite relaxation `(ECSDP)` strengthening
`(ECSDP1)` with the global real positive-semidefinite constraint `R.PosSemidef` and dropping the
pairwise rotated-cone constraints made redundant by `R.PosSemidef`. -/
def IsECSDPFeasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
    (∀ p ∈ E,
      mccormickLowerIneq (l p.1) (u p.1) (l p.2) (u p.2) (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) ∧
        mccormickUpperIneq (l p.1) (u p.1) (l p.2) (u p.2) (R p.1 p.1) (R p.2 p.2) (R p.1 p.2)) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDPFeasible`. -/
lemma isECSDPFeasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsECSDPFeasible Q b l u E A X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        (∀ p ∈ E,
          mccormickLowerIneq (l p.1) (u p.1) (l p.2) (u p.2)
            (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) ∧
          mccormickUpperIneq (l p.1) (u p.1) (l p.2) (u p.2)
            (R p.1 p.1) (R p.2 p.2) (R p.1 p.2)) ∧
        X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsECSDPFeasible`. -/
@[simp, grind =]
lemma isECSDPFeasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDPFeasible Q b l u E A X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        (∀ p ∈ E,
          mccormickLowerIneq (l p.1) (u p.1) (l p.2) (u p.2)
            (R p.1 p.1) (R p.2 p.2) (R p.1 p.2) ∧
          mccormickUpperIneq (l p.1) (u p.1) (l p.2) (u p.2)
            (R p.1 p.1) (R p.2 p.2) (R p.1 p.2)) ∧
        X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Feasible set of the enhanced semidefinite relaxation `(ECSDP)`. -/
def ecsdpFeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsECSDPFeasible Q b l u E A XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpFeasibleSet`. -/
lemma ecsdpFeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdpFeasibleSet Q b l u E A = {XR | IsECSDPFeasible Q b l u E A XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpFeasibleSet`. -/
@[simp, grind =]
lemma mem_ecsdpFeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ}
    {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ ecsdpFeasibleSet Q b l u E A ↔ IsECSDPFeasible Q b l u E A XR.1 XR.2 := by rfl

/-- Set of objective values of `(ECSDP)` with objective matrix `Q₀`. -/
noncomputable def ecsdpObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) : Set ℝ :=
  (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpFeasibleSet Q b l u E A

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpObjValues`. -/
lemma ecsdpObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdpObjValues Q₀ Q b l u E A =
      (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpFeasibleSet Q b l u E A := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpObjValues`. -/
@[simp, grind =]
lemma mem_ecsdpObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {v : ℝ} :
    v ∈ ecsdpObjValues Q₀ Q b l u E A ↔
      ∃ XR ∈ ecsdpFeasibleSet Q b l u E A, frobInner Q₀ XR.1 = v := by rfl

/-- Under nonnegative bounds `0 ≤ l i ≤ u i`, every feasible pair `(X, R)` of `(ECSDP)` is also
feasible for `(ECSDP1)` because `R.PosSemidef` implies `(R i j) ^ 2 ≤ R i i * R j j`. -/
theorem isECSDP1Feasible_of_isECSDPFeasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h : IsECSDPFeasible Q b l u E A X R) :
    IsECSDP1Feasible Q b l u E A X R := by
  rw [isECSDPFeasible_iff] at h
  rcases h with ⟨hquad, hdiag, hg, hmc, hX, hR⟩
  rw [isECSDP1Feasible_iff]
  refine ⟨hquad, hdiag, hg, ?_, hX⟩
  intro p hp
  rw [convexHull_hSet_eq (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2, mem_hHullDesc_iff]
  obtain ⟨hli1, heq1, hui1⟩ := hdiag p.1
  obtain ⟨hli2, heq2, hui2⟩ := hdiag p.2
  obtain ⟨hmc1, hmc2⟩ := hmc p hp
  exact ⟨hli1, heq1.trans_le hui1, hli2, heq2.trans_le hui2,
    sq_apply_le_diag_mul_of_posSemidef_real hR p.1 p.2, hmc1, hmc2⟩

/-- Under nonnegative bounds `0 ≤ l i ≤ u i`, every feasible pair `(X, R)` of `(ECSDP)` satisfies
`0 ≤ R p.1 p.2` on all constrained edges `p ∈ E`. -/
theorem nonneg_entry_of_isECSDPFeasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h : IsECSDPFeasible Q b l u E A X R) {p : Fin n × Fin n} (hp : p ∈ E) :
    0 ≤ R p.1 p.2 := by
  have h1 := isECSDP1Feasible_of_isECSDPFeasible hl h
  rw [isECSDP1Feasible_iff] at h1
  have hmem := h1.2.2.2.1 p hp
  rw [convexHull_hSet_eq (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2] at hmem
  exact nonneg_of_mem_hHullDesc (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2 hmem

/-- Lifting any feasible vector `x` of `(CQP)` to `X = x xᴴ` and `R = r rᵀ` with `r i = ‖x i‖`
produces a feasible pair `(X, R)` for `(ECSDP)` whenever all `Q k` are Hermitian and
`0 ≤ l i ≤ u i`. -/
theorem isECSDPFeasible_of_isCQPFeasible {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {x : Fin n → ℂ}
    (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hx : IsCQPFeasible Q b l u E A x) :
    IsECSDPFeasible Q b l u E A
      (Matrix.vecMulVec x (star x)) (Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)) := by
  have h1 := isECSDP1Feasible_of_isCQP3Feasible
    (isCQP3Feasible_of_isCQPFeasible hQ (fun i ↦ (hl i).1) hx)
  rw [isECSDP1Feasible_iff] at h1
  rcases h1 with ⟨hquad, hdiag, hg, hh, hX⟩
  rw [isECSDPFeasible_iff]
  refine ⟨hquad, hdiag, hg, ?_, hX, posSemidef_vecMulVec_self_real (fun i ↦ ‖x i‖)⟩
  intro p hp
  have hmem := hh p hp
  rw [convexHull_hSet_eq (hl p.1).1 (hl p.1).2 (hl p.2).1 (hl p.2).2, mem_hHullDesc_iff] at hmem
  exact ⟨hmem.2.2.2.2.2.1, hmem.2.2.2.2.2.2⟩

/-- When `Q₀` and all `Q k` are Hermitian and `0 ≤ l i ≤ u i`, the objective values of `(CQP)` are
contained in the objective values of `(ECSDP)`. -/
theorem cqpObjValues_subset_ecsdpObjValues {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hQ₀ : Q₀.IsHermitian) (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    cqpObjValues Q₀ Q b l u E A ⊆ ecsdpObjValues Q₀ Q b l u E A := by
  intro v hv
  rw [mem_cqpObjValues_iff] at hv
  rcases hv with ⟨x, hx, rfl⟩
  rw [mem_cqpFeasibleSet_iff] at hx
  rw [mem_ecsdpObjValues_iff]
  exact ⟨(Matrix.vecMulVec x (star x), Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)),
    mem_ecsdpFeasibleSet_iff.mpr (isECSDPFeasible_of_isCQPFeasible hQ hl hx),
    frobInner_vecMulVec_star hQ₀ x⟩

/-- Under nonnegative bounds `0 ≤ l i ≤ u i`, the objective values of `(ECSDP)` are contained in
the objective values of `(ECSDP1)`. -/
theorem ecsdpObjValues_subset_ecsdp1ObjValues {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    ecsdpObjValues Q₀ Q b l u E A ⊆ ecsdp1ObjValues Q₀ Q b l u E A := by
  intro v hv
  rw [mem_ecsdpObjValues_iff] at hv
  rcases hv with ⟨⟨X, R⟩, hXR, rfl⟩
  rw [mem_ecsdpFeasibleSet_iff] at hXR
  rw [mem_ecsdp1ObjValues_iff]
  exact ⟨(X, R), mem_ecsdp1FeasibleSet_iff.mpr (isECSDP1Feasible_of_isECSDPFeasible hl hXR), rfl⟩

/-- Under nonnegative modulus bounds `0 ≤ l i ≤ u i`, the objective value set of `(CSDP)` is
bounded below because `X.PosSemidef` and `(X i i).re ≤ (u i) ^ 2` bound every entry `‖X i j‖`. -/
theorem bddBelow_csdpObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) (Q : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m → ℝ) (l u : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i) :
    BddBelow (csdpObjValues Q₀ Q b l u) := by
  refine ⟨-(∑ i : Fin n, ∑ j : Fin n, ‖Q₀ j i‖ * (u j * u i)), ?_⟩
  intro v hv
  rw [mem_csdpObjValues_iff] at hv
  rcases hv with ⟨X, hX, rfl⟩
  rw [mem_csdpFeasibleSet_iff, isCSDPFeasible_iff] at hX
  rcases hX with ⟨_, hdiag, hpsd⟩
  rw [frobInner_def]
  have hre : -‖(Q₀ᴴ * X).trace‖ ≤ ((Q₀ᴴ * X).trace).re :=
    neg_le_of_abs_le (Complex.abs_re_le_norm _)
  have htr : ‖(Q₀ᴴ * X).trace‖ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Q₀ j i‖ * (u j * u i) := by
    calc
      ‖(Q₀ᴴ * X).trace‖ = ‖∑ i : Fin n, ∑ j : Fin n, star (Q₀ j i) * X j i‖ := by
        simp [Matrix.trace, Matrix.mul_apply]
      _ ≤ ∑ i : Fin n, ‖∑ j : Fin n, star (Q₀ j i) * X j i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖star (Q₀ j i) * X j i‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Q₀ j i‖ * (u j * u i) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have huj0 : 0 ≤ u j := (hl j).1.trans (hl j).2
        have hui0 : 0 ≤ u i := (hl i).1.trans (hl i).2
        have hminor := norm_apply_le_sqrt_re_diag_mul_of_posSemidef hpsd j i
        have hprod : (X j j).re * (X i i).re ≤ (u j * u i) ^ 2 := by
          have h1 : (X j j).re * (X i i).re ≤ (u j) ^ 2 * (u i) ^ 2 :=
            mul_le_mul (hdiag j).2 (hdiag i).2 (re_diag_nonneg_of_posSemidef hpsd i) (sq_nonneg _)
          linarith [show (u j) ^ 2 * (u i) ^ 2 = (u j * u i) ^ 2 by ring]
        exact hminor.trans ((Real.sqrt_le_left (mul_nonneg huj0 hui0)).mpr hprod)
  linarith

/-- Relaxation bound hierarchy `sInf (CSDP) ≤ sInf (ECSDP1) ≤ sInf (ECSDP) ≤ sInf (CQP)` when
`Q₀` and all `Q k` are Hermitian, `0 ≤ l i ≤ u i`, and `(CQP)` is feasible. -/
theorem sInf_csdp_le_ecsdp1_le_ecsdp_le_cqp {n m : ℕ}
    {Q₀ : Matrix (Fin n) (Fin n) ℂ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hQ₀ : Q₀.IsHermitian) (hQ : ∀ k, (Q k).IsHermitian) (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hne : (cqpObjValues Q₀ Q b l u E A).Nonempty) :
    sInf (csdpObjValues Q₀ Q b l u) ≤ sInf (ecsdp1ObjValues Q₀ Q b l u E A) ∧
      sInf (ecsdp1ObjValues Q₀ Q b l u E A) ≤ sInf (ecsdpObjValues Q₀ Q b l u E A) ∧
      sInf (ecsdpObjValues Q₀ Q b l u E A) ≤ sInf (cqpObjValues Q₀ Q b l u E A) := by
  have hbdd : BddBelow (csdpObjValues Q₀ Q b l u) := bddBelow_csdpObjValues Q₀ Q b l u hl
  have hsub1 := cqpObjValues_subset_ecsdpObjValues (b := b) (E := E) (A := A) hQ₀ hQ hl
  have hsub2 := ecsdpObjValues_subset_ecsdp1ObjValues (Q₀ := Q₀) (Q := Q) (b := b) (E := E)
    (A := A) hl
  have hsub3 := ecsdp1ObjValues_subset_csdpObjValues Q₀ Q b l u E A
  have hne_ecsdp : (ecsdpObjValues Q₀ Q b l u E A).Nonempty := hne.mono hsub1
  have hne_ecsdp1 : (ecsdp1ObjValues Q₀ Q b l u E A).Nonempty := hne_ecsdp.mono hsub2
  have hbdd_ecsdp1 : BddBelow (ecsdp1ObjValues Q₀ Q b l u E A) := hbdd.mono hsub3
  have hbdd_ecsdp : BddBelow (ecsdpObjValues Q₀ Q b l u E A) := hbdd_ecsdp1.mono hsub2
  exact ⟨csInf_le_csInf hbdd hne_ecsdp1 hsub3,
    csInf_le_csInf hbdd_ecsdp1 hne_ecsdp hsub2,
    csInf_le_csInf hbdd_ecsdp hne hsub1⟩

end EnhancedRelaxation

/-! ### Part B: Generic McCormick-dropping simplification under origin containment -/

section Simplifications

/-- Equality of objective-value sets for two coupled predicates `P₁, P₂` having the same
`X`-projection `∃ R, P X R`. -/
lemma image_frobInner_fst_eq {n : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℝ → Prop}
    (hiff : ∀ X, (∃ R, P₁ X R) ↔ (∃ R, P₂ X R)) :
    (fun XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ ↦ frobInner Q₀ XR.1) ''
        {XR | P₁ XR.1 XR.2} =
      (fun XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ ↦ frobInner Q₀ XR.1) ''
        {XR | P₂ XR.1 XR.2} := by
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  exact ⟨fun ⟨X, R, h, hv⟩ ↦ let ⟨R', h'⟩ := (hiff X).mp ⟨R, h⟩; ⟨X, R', h', hv⟩,
    fun ⟨X, R, h, hv⟩ ↦ let ⟨R', h'⟩ := (hiff X).mpr ⟨R, h⟩; ⟨X, R', h', hv⟩⟩

/-- Rank-one modulus-product reconstruction `R'_{ij} = √(X_{ii}.re) * √(X_{jj}.re)` from the
diagonal of a positive-semidefinite matrix `X`. -/
noncomputable def diagSqrtOuter {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i ↦ Real.sqrt (X i i).re) (fun i ↦ Real.sqrt (X i i).re)

/-- Definitional equality for `Papers.arxiv_2305_09934.diagSqrtOuter`. -/
lemma diagSqrtOuter_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    diagSqrtOuter X =
      Matrix.vecMulVec (fun i ↦ Real.sqrt (X i i).re) (fun i ↦ Real.sqrt (X i i).re) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2305_09934.diagSqrtOuter`. -/
@[simp, grind =]
lemma diagSqrtOuter_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    diagSqrtOuter X i j = Real.sqrt (X i i).re * Real.sqrt (X j j).re := by
  rfl

/-- Structural, entry-domination, McCormick, and positive-semidefiniteness properties of
`Papers.arxiv_2305_09934.diagSqrtOuter` whenever `X.PosSemidef`, `R.PosSemidef`, and `X, R`
share diagonal bounds `[l i ^ 2, u i ^ 2]` for `0 ≤ l i ≤ u i`. -/
lemma diagSqrtOuter_properties {n : ℕ} {l u : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (hdiag : ∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2)
    (hX : X.PosSemidef) (hR : R.PosSemidef) :
    (∀ i, (l i) ^ 2 ≤ diagSqrtOuter X i i ∧ diagSqrtOuter X i i = (X i i).re ∧
      (X i i).re ≤ (u i) ^ 2) ∧
    (∀ i j, 0 ≤ diagSqrtOuter X i j) ∧
    (∀ i j, R i j ≤ diagSqrtOuter X i j) ∧
    (∀ i j, ‖X i j‖ ≤ diagSqrtOuter X i j) ∧
    (∀ i j,
      mccormickLowerIneq (l i) (u i) (l j) (u j)
        (diagSqrtOuter X i i) (diagSqrtOuter X j j) (diagSqrtOuter X i j) ∧
      mccormickUpperIneq (l i) (u i) (l j) (u j)
        (diagSqrtOuter X i i) (diagSqrtOuter X j j) (diagSqrtOuter X i j)) ∧
    (diagSqrtOuter X).PosSemidef := by
  have hre0 : ∀ i, 0 ≤ (X i i).re := fun i ↦ re_diag_nonneg_of_posSemidef hX i
  have hdiag' : ∀ i, diagSqrtOuter X i i = (X i i).re := fun i ↦ by
    rw [diagSqrtOuter_apply]
    exact Real.mul_self_sqrt (hre0 i)
  have hsqrt_mul : ∀ i j, Real.sqrt ((X i i).re * (X j j).re) = diagSqrtOuter X i j := fun i j ↦ by
    rw [diagSqrtOuter_apply]
    exact Real.sqrt_mul (hre0 i) (X j j).re
  refine ⟨?_, ?_, ?_, ?_, ?_, posSemidef_vecMulVec_self_real _⟩
  · intro i
    obtain ⟨hli, heq, hui⟩ := hdiag i
    rw [hdiag' i]
    exact ⟨heq ▸ hli, rfl, hui⟩
  · intro i j
    rw [diagSqrtOuter_apply]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · intro i j
    have habs := abs_apply_le_sqrt_diag_mul_of_posSemidef_real hR i j
    rw [(hdiag i).2.1, (hdiag j).2.1, hsqrt_mul i j] at habs
    exact (le_abs_self (R i j)).trans habs
  · intro i j
    rw [← hsqrt_mul i j]
    exact norm_apply_le_sqrt_re_diag_mul_of_posSemidef hX i j
  · intro i j
    have hmem : (diagSqrtOuter X i i, diagSqrtOuter X j j, diagSqrtOuter X i j) ∈
        hSet (l i) (u i) (l j) (u j) := by
      rw [mem_hSet_iff_exists_radii (hl i).1 (hl i).2 (hl j).1 (hl j).2]
      refine ⟨Real.sqrt (X i i).re, Real.sqrt (X j j).re, ?_, ?_, ?_, ?_, ?_⟩
      · exact Real.le_sqrt_of_sq_le ((hdiag i).2.1 ▸ (hdiag i).1)
      · exact (Real.sqrt_le_left ((hl i).1.trans (hl i).2)).mpr (hdiag i).2.2
      · exact Real.le_sqrt_of_sq_le ((hdiag j).2.1 ▸ (hdiag j).1)
      · exact (Real.sqrt_le_left ((hl j).1.trans (hl j).2)).mpr (hdiag j).2.2
      · refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · rw [hdiag' i, Real.sq_sqrt (hre0 i)]
        · rw [hdiag' j, Real.sq_sqrt (hre0 j)]
    exact ⟨mccormickLowerIneq_of_mem_hSet (hl i).1 (hl i).2 (hl j).1 (hl j).2 hmem,
      mccormickUpperIneq_of_mem_hSet (hl i).1 (hl i).2 (hl j).1 (hl j).2 hmem⟩

/-- Simplified feasibility predicate obtained from `Papers.arxiv_2305_09934.IsECSDPFeasible` by
dropping the McCormick linear inequalities while retaining `0 ≤ R p.1 p.2` on `p ∈ E`. -/
def IsECSDPDropMcCormickFeasible {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ k, frobInner (Q k) X ≤ b k) ∧
    (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
    (∀ p ∈ E, 0 ≤ R p.1 p.2 ∧ X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
    X.PosSemidef ∧ R.PosSemidef

/-- Definitional equality for `Papers.arxiv_2305_09934.IsECSDPDropMcCormickFeasible`. -/
lemma isECSDPDropMcCormickFeasible_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m → ℝ) (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ)
    (X : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℝ) :
    IsECSDPDropMcCormickFeasible Q b l u E A X R =
      ((∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, 0 ≤ R p.1 p.2 ∧ X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        X.PosSemidef ∧ R.PosSemidef) := by rfl

/-- Characterization of `Papers.arxiv_2305_09934.IsECSDPDropMcCormickFeasible`. -/
@[simp, grind =]
lemma isECSDPDropMcCormickFeasible_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {X : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin n) (Fin n) ℝ} :
    IsECSDPDropMcCormickFeasible Q b l u E A X R ↔
      (∀ k, frobInner (Q k) X ≤ b k) ∧
        (∀ i, (l i) ^ 2 ≤ R i i ∧ R i i = (X i i).re ∧ (X i i).re ≤ (u i) ^ 2) ∧
        (∀ p ∈ E, 0 ≤ R p.1 p.2 ∧ X p.1 p.2 ∈ convexHull ℝ (gSet (A p.1 p.2) (R p.1 p.2))) ∧
        X.PosSemidef ∧ R.PosSemidef := by rfl

/-- Feasible set of the McCormick-dropped `(ECSDP)` relaxation. -/
def ecsdpDropMcCormickFeasibleSet {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m → ℝ) (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    Set (Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ) :=
  {XR | IsECSDPDropMcCormickFeasible Q b l u E A XR.1 XR.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpDropMcCormickFeasibleSet`. -/
lemma ecsdpDropMcCormickFeasibleSet_def {n m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin m → ℝ) (l u : Fin n → ℝ) (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdpDropMcCormickFeasibleSet Q b l u E A =
      {XR | IsECSDPDropMcCormickFeasible Q b l u E A XR.1 XR.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpDropMcCormickFeasibleSet`. -/
@[simp, grind =]
lemma mem_ecsdpDropMcCormickFeasibleSet_iff {n m : ℕ} {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    {XR : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℝ} :
    XR ∈ ecsdpDropMcCormickFeasibleSet Q b l u E A ↔
      IsECSDPDropMcCormickFeasible Q b l u E A XR.1 XR.2 := by rfl

/-- Set of objective values of the McCormick-dropped `(ECSDP)` relaxation. -/
noncomputable def ecsdpDropMcCormickObjValues {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) : Set ℝ :=
  (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpDropMcCormickFeasibleSet Q b l u E A

/-- Definitional equality for `Papers.arxiv_2305_09934.ecsdpDropMcCormickObjValues`. -/
lemma ecsdpDropMcCormickObjValues_def {n m : ℕ} (Q₀ : Matrix (Fin n) (Fin n) ℂ)
    (Q : Fin m → Matrix (Fin n) (Fin n) ℂ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (E : Set (Fin n × Fin n)) (A : Fin n → Fin n → Set ℝ) :
    ecsdpDropMcCormickObjValues Q₀ Q b l u E A =
      (fun XR ↦ frobInner Q₀ XR.1) '' ecsdpDropMcCormickFeasibleSet Q b l u E A := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.ecsdpDropMcCormickObjValues`. -/
@[simp, grind =]
lemma mem_ecsdpDropMcCormickObjValues_iff {n m : ℕ} {Q₀ : Matrix (Fin n) (Fin n) ℂ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {v : ℝ} :
    v ∈ ecsdpDropMcCormickObjValues Q₀ Q b l u E A ↔
      ∃ XR ∈ ecsdpDropMcCormickFeasibleSet Q b l u E A, frobInner Q₀ XR.1 = v := by rfl

/-- When `0 ≤ l i ≤ u i` and `0` belongs to `convexHull ℝ (gSet (A p.1 p.2) r)` for all `p ∈ E` and
`0 ≤ r`, dropping the McCormick inequalities leaves the projection onto `X` of the `(ECSDP)`
feasible region unchanged. -/
theorem exists_isECSDPFeasible_iff_exists_dropMcCormick {n m : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℂ} {b : Fin m → ℝ} {l u : Fin n → ℝ}
    {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ p ∈ E, ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A p.1 p.2) r)) :
    (∃ R, IsECSDPFeasible Q b l u E A X R) ↔
      (∃ R, IsECSDPDropMcCormickFeasible Q b l u E A X R) := by
  constructor
  · rintro ⟨R, h⟩
    have hnonneg : ∀ p ∈ E, 0 ≤ R p.1 p.2 := fun p hp ↦ nonneg_entry_of_isECSDPFeasible hl h hp
    rw [isECSDPFeasible_iff] at h
    rcases h with ⟨hquad, hdiag, hg, _, hX, hR⟩
    exact ⟨R, isECSDPDropMcCormickFeasible_iff.mpr
      ⟨hquad, hdiag, fun p hp ↦ ⟨hnonneg p hp, hg p hp⟩, hX, hR⟩⟩
  · rintro ⟨R, h⟩
    rw [isECSDPDropMcCormickFeasible_iff] at h
    rcases h with ⟨hquad, hdiag, hg, hX, hR⟩
    obtain ⟨hdiag', _, hle, _, hmc', hpsd'⟩ := diagSqrtOuter_properties hl hdiag hX hR
    refine ⟨diagSqrtOuter X, isECSDPFeasible_iff.mpr
      ⟨hquad, hdiag', ?_, fun p _ ↦ hmc' p.1 p.2, hX, hpsd'⟩⟩
    intro p hp
    obtain ⟨hr0, hmem⟩ := hg p hp
    exact convexHull_gSet_mono (h0 p hp) hr0 (hle p.1 p.2) hmem

/-- When `0 ≤ l i ≤ u i` and `0` belongs to `convexHull ℝ (gSet (A p.1 p.2) r)` for all `p ∈ E` and
`0 ≤ r`, `(ECSDP)` and its McCormick-dropped simplification achieve identical sets of objective
values. -/
theorem ecsdpObjValues_eq_ecsdpDropMcCormickObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ p ∈ E, ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A p.1 p.2) r)) :
    ecsdpObjValues Q₀ Q b l u E A = ecsdpDropMcCormickObjValues Q₀ Q b l u E A :=
  image_frobInner_fst_eq Q₀ fun _ ↦ exists_isECSDPFeasible_iff_exists_dropMcCormick hl h0

/-- When `0 ≤ l i ≤ u i` and `0` belongs to `convexHull ℝ (gSet (A p.1 p.2) r)` for all `p ∈ E` and
`0 ≤ r`, `(ECSDP)` and its McCormick-dropped simplification achieve identical optimal values
(`sInf`). -/
theorem sInf_ecsdpObjValues_eq_sInf_ecsdpDropMcCormickObjValues {n m : ℕ}
    (Q₀ : Matrix (Fin n) (Fin n) ℂ) {Q : Fin m → Matrix (Fin n) (Fin n) ℂ}
    {b : Fin m → ℝ} {l u : Fin n → ℝ} {E : Set (Fin n × Fin n)} {A : Fin n → Fin n → Set ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ u i)
    (h0 : ∀ p ∈ E, ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A p.1 p.2) r)) :
    sInf (ecsdpObjValues Q₀ Q b l u E A) =
      sInf (ecsdpDropMcCormickObjValues Q₀ Q b l u E A) := by
  rw [ecsdpObjValues_eq_ecsdpDropMcCormickObjValues Q₀ hl h0]

end Simplifications

/-! ### Non-degenerate joint feasibility witness -/

section NonVacuity

/-- Non-degenerate joint feasibility witness on `Fin 2` with non-diagonal complex Hermitian
matrices `Q₀` and `Q 0`, strictly positive modulus bounds `0 < l i < u i`, non-real off-diagonal
`X 0 1 ≠ 0`, strictly positive `R 0 1`, wide phase interval `[0, π]` containing `0` in the convex
hull of `gSet (A p.1 p.2) r`, and simultaneous feasibility for `(ECSDP)` and its McCormick-dropped
simplification. -/
theorem enhancedRelaxation_nonempty_witness :
    ∃ (Q₀ : Matrix (Fin 2) (Fin 2) ℂ) (Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (b : Fin 1 → ℝ) (l u : Fin 2 → ℝ) (E : Set (Fin 2 × Fin 2))
      (A : Fin 2 → Fin 2 → Set ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      Q₀.IsHermitian ∧ Q₀ 0 1 ≠ 0 ∧ (Q₀ 0 1).im ≠ 0 ∧
      (∀ k, (Q k).IsHermitian) ∧ Q 0 0 1 ≠ 0 ∧ (Q 0 0 1).im ≠ 0 ∧
      (∀ i, 0 < l i ∧ l i < u i) ∧
      E.Nonempty ∧ (∀ p ∈ E, (A p.1 p.2).Nonempty) ∧
      (∀ p ∈ E, ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A p.1 p.2) r)) ∧
      (X 0 1).im ≠ 0 ∧ X 0 1 ≠ 0 ∧ 0 < R 0 1 ∧
      IsECSDPFeasible Q b l u E A X R ∧
      IsECSDPDropMcCormickFeasible Q b l u E A X R ∧
      (cqpObjValues Q₀ Q b l u E A).Nonempty ∧
      (ecsdpObjValues Q₀ Q b l u E A).Nonempty ∧
      (ecsdpDropMcCormickObjValues Q₀ Q b l u E A).Nonempty := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := !![2, Complex.I; -Complex.I, 2]
  let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![1, -Complex.I; Complex.I, 1]
  let b : Fin 1 → ℝ := fun _ ↦ 10
  let l : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let E : Set (Fin 2 × Fin 2) := {(0, 1)}
  let A : Fin 2 → Fin 2 → Set ℝ := fun _ _ ↦ Set.Icc 0 Real.pi
  let x : Fin 2 → ℂ := ![Complex.I, 1]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec x (star x)
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (fun i ↦ ‖x i‖) (fun i ↦ ‖x i‖)
  have hQ₀_herm : Q₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q₀]
  have hQ_herm : ∀ k, (Q k).IsHermitian := by
    intro _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q]
  have hl_bounds : ∀ i, 0 ≤ l i ∧ l i ≤ u i := fun _ ↦ by norm_num [l, u]
  have hquad_x : ∀ k, quadForm (Q k) x ≤ b k := fun _ ↦ by
    rw [quadForm_def]
    simp only [Q, x, b, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, Complex.conj_I]
    norm_num [Complex.I_mul_I]
  have hx_cqp : IsCQPFeasible Q b l u E A x := by
    rw [isCQPFeasible_iff]
    refine ⟨hquad_x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [l, u, x] <;> norm_num
    · intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rw [phaseMem_def, argMem_iff]
      right
      refine ⟨0, ?_⟩
      have hprod : x 0 * star (x 1) = Complex.I := by simp [x]
      rw [hprod, Complex.arg_I]
      simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, A, Set.mem_Icc]
      exact ⟨by positivity, half_le_self Real.pi_pos.le⟩
  have hXR_ecsdp : IsECSDPFeasible Q b l u E A X R :=
    isECSDPFeasible_of_isCQPFeasible hQ_herm hl_bounds hx_cqp
  have h0_hull : ∀ p ∈ E, ∀ r : ℝ, 0 ≤ r → (0 : ℂ) ∈ convexHull ℝ (gSet (A p.1 p.2) r) :=
    fun _ _ _ hr ↦ zero_mem_convexHull_gSet_wide_Icc (θ₁ := 0) (θ₂ := Real.pi)
      (by linarith) (by linarith [Real.pi_pos]) hr
  have hXR_drop : IsECSDPDropMcCormickFeasible Q b l u E A X R := by
    have hnonneg : ∀ p ∈ E, 0 ≤ R p.1 p.2 := fun p hp ↦
      nonneg_entry_of_isECSDPFeasible hl_bounds hXR_ecsdp hp
    have h1 := isECSDPFeasible_iff.mp hXR_ecsdp
    exact isECSDPDropMcCormickFeasible_iff.mpr
      ⟨h1.1, h1.2.1, fun p hp ↦ ⟨hnonneg p hp, h1.2.2.1 p hp⟩, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  have hne_cqp : (cqpObjValues Q₀ Q b l u E A).Nonempty :=
    ⟨quadForm Q₀ x, mem_cqpObjValues_iff.mpr ⟨x, mem_cqpFeasibleSet_iff.mpr hx_cqp, rfl⟩⟩
  refine ⟨Q₀, Q, b, l, u, E, A, X, R, hQ₀_herm, by simp [Q₀], by simp [Q₀], hQ_herm,
    by simp [Q], by simp [Q], fun _ ↦ by norm_num [l, u], ⟨(0, 1), rfl⟩,
    fun _ _ ↦ ⟨0, by simp [A, Real.pi_pos.le]⟩, h0_hull,
    by simp [X, x], by simp [X, x],
    by simp [R, x, Matrix.vecMulVec_apply], hXR_ecsdp, hXR_drop, hne_cqp,
    hne_cqp.mono (cqpObjValues_subset_ecsdpObjValues hQ₀_herm hQ_herm hl_bounds),
    ⟨frobInner Q₀ X, mem_ecsdpDropMcCormickObjValues_iff.mpr
      ⟨(X, R), mem_ecsdpDropMcCormickFeasibleSet_iff.mpr hXR_drop, rfl⟩⟩⟩

end NonVacuity

end Papers.arxiv_2305_09934
