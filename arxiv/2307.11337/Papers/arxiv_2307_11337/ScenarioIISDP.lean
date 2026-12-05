module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixiang Ren, Yunfei Peng, Xianxin Song,
   Yuan Fang, Ling Qiu, Liang Liu, Derrick Wing Kwan Ng, Jie Xu, "Fundamental CRB-Rate Tradeoff
   in Multi-Antenna ISAC Systems with Information Multicasting and Multi-Target Sensing",
   arXiv:2307.11337 (v1), https://arxiv.org/abs/2307.11337. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11337.SystemModel
public import PaperLib.Analysis.Matrix.Loewner.Basic

import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix

/-!
# Scenario II Semidefinite Programming Reformulation and Subspace Reduction

This module formalizes Section IV (`arXiv:2307.11337v1`, `MulticastISACDraftarxiv.tex`) of Ren et
al., *Fundamental CRB-Rate Tradeoff in Multi-Antenna ISAC Systems with Information Multicasting and
Multi-Target Sensing*. It bridges `(P2)` and `(P2.1)` to the epigraph and Schur-complement linear
matrix inequality (LMI) reformulations `(P2.2)` and `(P2.3)`, proves affine linearity, convexity,
and primal/SDP minimizer attainment for `(P2.1)` and `(P2.3)`, constructs the truncated unitary
subspace basis spanning `[A_t, \dot{A}_t, h_1, ..., h_K]` for Remark 3 together with the
reduced-versus-full optimization equivalence, documents the conjugation-order discrepancy in
Remark 3, and provides a concrete rank-deficient Scenario II witness.

## Main declarations

- `Papers.arxiv_2307_11337.fimSchurBlock`,
  `Papers.arxiv_2307_11337.fimSchurBlock_posSemidef_iff`,
  `Papers.arxiv_2307_11337.forall_fimSchurBlock_posSemidef_iff`:
  Schur-complement LMI block `[[F_ξ, e_i], [e_iᵀ, t_i]]` and its equivalence with
  `F_ξ⁻¹ i i ≤ t_i` and automatic positive definiteness of `F_ξ`.
- `Papers.arxiv_2307_11337.p21Feasible`, `Papers.arxiv_2307_11337.p22Feasible`,
  `Papers.arxiv_2307_11337.p23Feasible`,
  `Papers.arxiv_2307_11337.crbMinRefFeasible_p21Domain_eq_p21Feasible`,
  `Papers.arxiv_2307_11337.isMinOn_p2_iff_isMinOn_p23`: feasible sets and end-to-end equivalence
  `(P2) ↔ (P2.1) ↔ (P2.2) ↔ (P2.3)`.
- `Papers.arxiv_2307_11337.isMinOn_p21_iff_isMinOn_p22`,
  `Papers.arxiv_2307_11337.isMinOn_p21_iff_isMinOn_p23`,
  `Papers.arxiv_2307_11337.sInf_p21_eq_sInf_p23`,
  `Papers.arxiv_2307_11337.convex_p23Feasible`,
  `Papers.arxiv_2307_11337.exists_optimal_p23`,
  `Papers.arxiv_2307_11337.exists_primalOptimal_p21`: SDP convexity and optimal attainment.
- `Papers.arxiv_2307_11337.exists_unitary_colSpace_basis`,
  `Papers.arxiv_2307_11337.sensingCommCols`,
  `Papers.arxiv_2307_11337.exists_subspaceBasis_sensingCommCols`,
  `Papers.arxiv_2307_11337.subspace_conj_mem_p21Feasible_iff`,
  `Papers.arxiv_2307_11337.subspace_proj_mem_p21Feasible`,
  `Papers.arxiv_2307_11337.remark3_isMinOn_p21_iff`,
  `Papers.arxiv_2307_11337.remark3_sInf_p21_eq`:
  truncated unitary column-space basis and reduced-dimension optimization equivalence.
- `Papers.arxiv_2307_11337.remark3_conj_erratum_fin_two`,
  `Papers.arxiv_2307_11337.scenarioII_nonvacuity_witness`:
  Remark 3 conjugation-order counterexample and concrete rank-deficient Scenario II witness.

## Source correspondence

- `MulticastISACDraftarxiv.tex` (`arXiv:2307.11337v1`):
  - Section IV, `(P2.2)` Eq. `(31a)` (`\label{eq:Auxiliary variables}`), Schur LMI Eq. `(32)`
    (`\label{eq:Auxiliary variables 2}`), and `(P2.3)` Eq. `(33a)` (L1178–1218): `fimSchurBlock`,
    `fimSchurBlock_posSemidef_iff`, `p22Feasible`, `p23Feasible`, `isMinOn_p2_iff_isMinOn_p23`,
    `isMinOn_p21_iff_isMinOn_p22`, `isMinOn_p21_iff_isMinOn_p23`, `convex_p23Feasible`,
    `exists_optimal_p23`, `exists_primalOptimal_p21`.
  - Section IV, Remark 3, Eq. `(34)` (L1219–1247): `exists_unitary_colSpace_basis`,
    `sensingCommCols`, `exists_subspaceBasis_sensingCommCols`, `subspace_proj_posSemidef`,
    `subspace_proj_trace_re_le`, `subspace_proj_chanQuad_eq`, `subspace_conj_mem_p21Feasible_iff`,
    `subspace_proj_mem_p21Feasible`, `remark3_isMinOn_p21_iff`, `remark3_sInf_p21_eq`.

## Formalization notes

- Section IV, Remark 3, `MulticastISACDraftarxiv.tex` L1237 (`arXiv:2307.11337v1`): for the
  truncated SVD `[A_t, \dot{A}_t, h_1, ..., h_K] = U Λ V^H` (Eq. `(34)`) with `U ∈ ℂ^{N_t × J}` and
  reduced covariance `\bar{S}_x ∈ ℂ^{J × J}`, the paper writes `S_x = U^H \bar{S}_x U` instead of
  `S_x = U \bar{S}_x U^H`. When `J ≠ N_t` (the dimension-reduction regime `J < N_t`),
  `U^H \bar{S}_x U` is not conformable; even in the square case `J = N_t` with non-symmetric
  unitary `U`, `U^H \bar{S}_x U` acts on the conjugate-transpose subspace rather than the column
  subspace (`remark3_conj_erratum_fin_two`).
-/

public section

noncomputable section

open Complex Matrix
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2307_11337

/-! ### Section IV: Schur Complement LMI and `(P2.1) ↔ (P2.2) ↔ (P2.3)` -/

section SchurLMI

/-- Schur-complement LMI block `[[F_ξ(S_x), e_i], [e_iᵀ, t_i]]` for coordinate `i` of the
Scenario II Fisher information matrix. -/
def fimSchurBlock {Nt Nr M : Type*} [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) (i : M ⊕ M ⊕ M) (ti : ℝ) :
    Matrix ((M ⊕ M ⊕ M) ⊕ Unit) ((M ⊕ M ⊕ M) ⊕ Unit) ℝ :=
  let ei : Matrix (M ⊕ M ⊕ M) Unit ℝ := Matrix.replicateCol Unit (Pi.single i 1)
  Matrix.fromBlocks (scenarioIIFIM σrSq L Ar dAr At dAt β Sx) ei eiᵀ (Matrix.of fun _ _ ↦ ti)

/-- Definitional expansion of `fimSchurBlock`. -/
lemma fimSchurBlock_def {Nt Nr M : Type*} [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]
    (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (Sx : Matrix Nt Nt ℂ) (i : M ⊕ M ⊕ M) (ti : ℝ) :
    fimSchurBlock σrSq L Ar dAr At dAt β Sx i ti =
      let ei : Matrix (M ⊕ M ⊕ M) Unit ℝ := Matrix.replicateCol Unit (Pi.single i 1)
      Matrix.fromBlocks (scenarioIIFIM σrSq L Ar dAr At dAt β Sx) ei eiᵀ
        (Matrix.of fun _ _ ↦ ti) := by rfl

private theorem replicateCol_single_quadForm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (i : α) :
    (Matrix.replicateCol Unit (Pi.single i (1 : ℝ)))ᵀ * A *
        Matrix.replicateCol Unit (Pi.single i (1 : ℝ)) =
      Matrix.of fun _ _ : Unit ↦ A i i := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Pi.single_apply]

private theorem quadOverLin_replicateCol_single {α : Type*} [Fintype α] [DecidableEq α]
    (F : Matrix α α ℝ) (i : α) :
    Matrix.quadOverLin (Matrix.replicateCol Unit (Pi.single i (1 : ℝ))) F =
      Matrix.of fun _ _ : Unit ↦ F⁻¹ i i := by
  rw [Matrix.quadOverLin_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    replicateCol_single_quadForm]

private lemma unit_matrix_le_iff (a b : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ a) ≤ (Matrix.of fun _ _ : Unit ↦ b) ↔ a ≤ b := by
  rw [Matrix.le_iff]
  constructor
  · intro h
    have h0 := h.dotProduct_mulVec_nonneg (fun _ ↦ 1)
    simpa [dotProduct, Matrix.mulVec] using h0
  · intro hab
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext ⟨⟩ ⟨⟩; simp
    · simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, star_trivial]
      nlinarith [sq_nonneg (x ()), hab]

private theorem fromBlocks_replicateCol_single_posSemidef_iff {α : Type*} [Fintype α]
    [DecidableEq α] {F : Matrix α α ℝ} (hF : F.PosDef) (i : α) (ti : ℝ) :
    let ei : Matrix α Unit ℝ := Matrix.replicateCol Unit (Pi.single i 1)
    (Matrix.fromBlocks F ei eiᵀ (Matrix.of fun _ _ ↦ ti)).PosSemidef ↔ F⁻¹ i i ≤ ti := by
  intro ei
  have hconj : eiᴴ = eiᵀ := Matrix.conjTranspose_eq_transpose_of_trivial ei
  rw [← hconj, hF.posSemidef_fromBlocks_iff_quadOverLin_le, quadOverLin_replicateCol_single,
    unit_matrix_le_iff]

/-- Schur-complement LMI equivalence for `fimSchurBlock`: when `F_ξ(S_x) ≻ 0`,
`fimSchurBlock ... S_x i t_i ⪰ 0 ↔ F_ξ(S_x)⁻¹ i i ≤ t_i`. -/
theorem fimSchurBlock_posSemidef_iff {Nt Nr M : Type*} [Fintype Nt] [Fintype Nr] [Fintype M]
    [DecidableEq M] (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) {Sx : Matrix Nt Nt ℂ}
    (hF : (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef) (i : M ⊕ M ⊕ M) (ti : ℝ) :
    (fimSchurBlock σrSq L Ar dAr At dAt β Sx i ti).PosSemidef ↔
      (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i ≤ ti := by
  rw [fimSchurBlock_def]
  exact fromBlocks_replicateCol_single_posSemidef_iff hF i ti

private theorem posDef_of_forall_fromBlocks_replicateCol_single {α : Type*} [Finite α]
    [DecidableEq α] {F : Matrix α α ℝ} {t : α → ℝ}
    (hB : ∀ i : α, (Matrix.fromBlocks F (Matrix.replicateCol Unit (Pi.single i 1))
      (Matrix.replicateCol Unit (Pi.single i 1))ᵀ (Matrix.of fun _ _ ↦ t i)).PosSemidef) :
    F.PosDef := by
  have := Fintype.ofFinite α
  by_cases hne : Nonempty α
  · obtain ⟨i₀⟩ := hne
    have hBi₀ := hB i₀
    have hFherm : F.IsHermitian := by
      ext r c
      have h := congrArg (fun M : Matrix (α ⊕ Unit) (α ⊕ Unit) ℝ ↦ M (Sum.inl r) (Sum.inl c))
        hBi₀.isHermitian.eq
      simpa using h
    have hFpsd : F.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hFherm fun v ↦ ?_
      have hnonneg := hBi₀.dotProduct_mulVec_nonneg (Sum.elim v 0)
      simpa [dotProduct, Matrix.mulVec, Matrix.fromBlocks] using hnonneg
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hFherm fun v hv ↦ ?_
    by_contra hle
    push Not at hle
    have hzero : v ⬝ᵥ F *ᵥ v = 0 := le_antisymm hle (hFpsd.dotProduct_mulVec_nonneg v)
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
    let c : ℝ := -(t i + 1) / (2 * v i)
    let u : α ⊕ Unit → ℝ := Sum.elim (c • v) (fun _ ↦ 1)
    have hnonneg := (hB i).dotProduct_mulVec_nonneg u
    have hquad : u ⬝ᵥ (Matrix.fromBlocks F (Matrix.replicateCol Unit (Pi.single i 1))
        (Matrix.replicateCol Unit (Pi.single i 1))ᵀ (Matrix.of fun _ _ ↦ t i)) *ᵥ u = -1 := by
      have hdot1 : (c • v) ⬝ᵥ (F *ᵥ (c • v)) = 0 := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hzero, smul_zero, smul_zero]
      have hdot2 : (c • v) ⬝ᵥ
          (Matrix.replicateCol Unit (Pi.single i (1 : ℝ)) *ᵥ (fun _ : Unit ↦ (1 : ℝ))) =
          c * v i := by
        simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, Pi.single_apply]
      have hdot3 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ
          ((Matrix.replicateCol Unit (Pi.single i (1 : ℝ)))ᵀ *ᵥ (c • v)) = c * v i := by
        simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, Pi.single_apply, mul_comm]
      have hquad_u : u ⬝ᵥ (Matrix.fromBlocks F (Matrix.replicateCol Unit (Pi.single i 1))
          (Matrix.replicateCol Unit (Pi.single i 1))ᵀ (Matrix.of fun _ _ ↦ t i)) *ᵥ u =
          (c • v) ⬝ᵥ (F *ᵥ (c • v)) +
            (c • v) ⬝ᵥ (Matrix.replicateCol Unit (Pi.single i 1) *ᵥ (fun _ ↦ 1)) +
            (fun _ ↦ 1) ⬝ᵥ ((Matrix.replicateCol Unit (Pi.single i 1))ᵀ *ᵥ (c • v)) + t i := by
        simp only [u, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, mul_add, Finset.sum_add_distrib,
          Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.mulVec, mul_one,
          one_mul]
        ring
      rw [hquad_u, hdot1, hdot2, hdot3]
      have hmul : 2 * c * v i = -(t i + 1) := by
        dsimp only [c]
        have h2v : (2 * v i) ≠ 0 := mul_ne_zero two_ne_zero hvi
        calc 2 * (-(t i + 1) / (2 * v i)) * v i
            = -(t i + 1) * ((2 * v i) / (2 * v i)) := by ring
          _ = -(t i + 1) := by rw [div_self h2v, mul_one]
      linarith
    simp only [star_trivial] at hnonneg
    linarith
  · rw [not_nonempty_iff] at hne
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i; exact isEmptyElim i
    · exfalso; apply hv; ext i; exact isEmptyElim i

/-- Combined LMI equivalence without assuming `F_ξ.PosDef`: `∀ i, fimSchurBlock ... S_x i (t i) ⪰ 0`
holds if and only if `F_ξ(S_x) ≻ 0` and `∀ i, F_ξ(S_x)⁻¹ i i ≤ t i`. -/
theorem forall_fimSchurBlock_posSemidef_iff {Nt Nr M : Type*} [Fintype Nt] [Fintype Nr] [Fintype M]
    [DecidableEq M] (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) (t : (M ⊕ M ⊕ M) → ℝ) :
    (∀ i, (fimSchurBlock σrSq L Ar dAr At dAt β Sx i (t i)).PosSemidef) ↔
      (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef ∧
        ∀ i, (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i ≤ t i := by
  constructor
  · intro h
    have hpd : (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef := by
      refine posDef_of_forall_fromBlocks_replicateCol_single (t := t) (fun i ↦ ?_)
      simpa only [fimSchurBlock_def] using h i
    exact ⟨hpd, fun i ↦ (fimSchurBlock_posSemidef_iff σrSq L Ar dAr At dAt β hpd i (t i)).mp (h i)⟩
  · rintro ⟨hpd, hle⟩ i
    exact (fimSchurBlock_posSemidef_iff σrSq L Ar dAr At dAt β hpd i (t i)).mpr (hle i)

end SchurLMI

section ProblemEquivalences

variable {Nt Nr M K : Type*} [Fintype Nt] [Fintype Nr] [Fintype M] [DecidableEq M]

/-- Positive-definite FIM domain `{S_x | F_ξ(S_x) ≻ 0}` for Scenario II CRB minimization. -/
def p21Domain (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) : Set (Matrix Nt Nt ℂ) :=
  {Sx | (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef}

/-- Definitional expansion of `p21Domain`. -/
lemma p21Domain_def (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) :
    p21Domain σrSq L Ar dAr At dAt β =
      {Sx : Matrix Nt Nt ℂ | (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef} := by rfl

@[simp, grind =]
theorem mem_p21Domain_iff {σrSq : ℝ} {L : ℕ} {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ}
    {β : M → ℂ} {Sx : Matrix Nt Nt ℂ} :
    Sx ∈ p21Domain σrSq L Ar dAr At dAt β ↔
      (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef := by rfl

/-- Primal Scenario II CRB minimization feasible set: `S_x ∈ powBudgetSet Nt P`, `F_ξ(S_x) ≻ 0`,
and `∀ k, Γ ≤ h_k^H S_x h_k`. -/
def p21Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) : Set (Matrix Nt Nt ℂ) :=
  {Sx | Sx ∈ powBudgetSet Nt P ∧ Sx ∈ p21Domain σrSq L Ar dAr At dAt β ∧
    ∀ k : K, Γ ≤ chanQuad h Sx k}

/-- Definitional expansion of `p21Feasible`. -/
lemma p21Feasible_def (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    p21Feasible h P Γ σrSq L Ar dAr At dAt β =
      {Sx : Matrix Nt Nt ℂ | Sx ∈ powBudgetSet Nt P ∧
        Sx ∈ p21Domain σrSq L Ar dAr At dAt β ∧ ∀ k : K, Γ ≤ chanQuad h Sx k} := by rfl

@[simp, grind =]
theorem mem_p21Feasible_iff {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ} {Sx : Matrix Nt Nt ℂ} :
    Sx ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      Sx ∈ powBudgetSet Nt P ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx).PosDef ∧
        ∀ k : K, Γ ≤ chanQuad h Sx k := by rfl

/-- Exact equality between `crbMinRefFeasible` on `p21Domain` and `p21Feasible`. -/
theorem crbMinRefFeasible_p21Domain_eq_p21Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    crbMinRefFeasible h P Γ (p21Domain σrSq L Ar dAr At dAt β) =
      p21Feasible h P Γ σrSq L Ar dAr At dAt β := by
  ext Sx
  simp only [mem_crbMinRefFeasible_iff, mem_p21Feasible_iff, mem_p21Domain_iff]
  tauto

/-- Exact equality between `crbMinRefFeasible` on `{S | S.PosSemidef ∧ F_ξ(S).PosDef}` and
`p21Feasible`. -/
theorem crbMinRefFeasible_posSemidef_eq_p21Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    crbMinRefFeasible h P Γ
        {S | S.PosSemidef ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β S).PosDef} =
      p21Feasible h P Γ σrSq L Ar dAr At dAt β := by
  ext Sx
  simp only [mem_crbMinRefFeasible_iff, mem_p21Feasible_iff, mem_powBudgetSet_iff,
    Set.mem_ofPred_eq]
  tauto

/-- Epigraph Scenario II feasible set in variables `(S_x, t)` with `F_ξ(S_x)⁻¹ i i ≤ t_i`. -/
def p22Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Set (Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)) :=
  {p | p.1 ∈ powBudgetSet Nt P ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β p.1).PosDef ∧
    (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
    ∀ i : M ⊕ M ⊕ M, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i ≤ p.2 i}

/-- Definitional expansion of `p22Feasible`. -/
lemma p22Feasible_def (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    p22Feasible h P Γ σrSq L Ar dAr At dAt β =
      {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ) |
        p.1 ∈ powBudgetSet Nt P ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β p.1).PosDef ∧
        (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
        ∀ i : M ⊕ M ⊕ M, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i ≤ p.2 i} := by rfl

@[simp, grind =]
theorem mem_p22Feasible_iff {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)} :
    p ∈ p22Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      p.1 ∈ powBudgetSet Nt P ∧ (scenarioIIFIM σrSq L Ar dAr At dAt β p.1).PosDef ∧
        (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
        ∀ i : M ⊕ M ⊕ M, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i ≤ p.2 i := by rfl

/-- Semidefinite programming feasible set defined by the Schur-complement LMIs `fimSchurBlock`. -/
def p23Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Set (Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)) :=
  {p | p.1 ∈ powBudgetSet Nt P ∧ (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
    ∀ i : M ⊕ M ⊕ M, (fimSchurBlock σrSq L Ar dAr At dAt β p.1 i (p.2 i)).PosSemidef}

/-- Definitional expansion of `p23Feasible`. -/
lemma p23Feasible_def (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    p23Feasible h P Γ σrSq L Ar dAr At dAt β =
      {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ) |
        p.1 ∈ powBudgetSet Nt P ∧ (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
        ∀ i : M ⊕ M ⊕ M, (fimSchurBlock σrSq L Ar dAr At dAt β p.1 i (p.2 i)).PosSemidef} := by
  rfl

@[simp, grind =]
theorem mem_p23Feasible_iff {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)} :
    p ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      p.1 ∈ powBudgetSet Nt P ∧ (∀ k : K, Γ ≤ chanQuad h p.1 k) ∧
        ∀ i : M ⊕ M ⊕ M, (fimSchurBlock σrSq L Ar dAr At dAt β p.1 i (p.2 i)).PosSemidef := by
  rfl

/-- Exact equality between the epigraph feasible set `p22Feasible` and the Schur-complement LMI
feasible set `p23Feasible`. -/
theorem p22Feasible_eq_p23Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    p22Feasible h P Γ σrSq L Ar dAr At dAt β = p23Feasible h P Γ σrSq L Ar dAr At dAt β := by
  ext p
  simp only [mem_p22Feasible_iff, mem_p23Feasible_iff, forall_fimSchurBlock_posSemidef_iff]
  tauto

/-- Global optimality equivalence between `p22Feasible` and `p23Feasible`. -/
theorem isMinOn_p22_iff_isMinOn_p23 (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)) :
    IsMinOn (fun q ↦ ∑ i, q.2 i) (p22Feasible h P Γ σrSq L Ar dAr At dAt β) p ↔
      IsMinOn (fun q ↦ ∑ i, q.2 i) (p23Feasible h P Γ σrSq L Ar dAr At dAt β) p := by
  rw [p22Feasible_eq_p23Feasible]

/-- Projection equivalence on feasibility between `p21Feasible` and `p22Feasible`. -/
theorem mem_p21Feasible_iff_exists_p22Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    Sx ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      ∃ t : (M ⊕ M ⊕ M) → ℝ, (Sx, t) ∈ p22Feasible h P Γ σrSq L Ar dAr At dAt β := by
  constructor
  · rintro ⟨hpow, hpd, hrate⟩
    exact ⟨fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i,
      mem_p22Feasible_iff.mpr ⟨hpow, hpd, hrate, fun _ ↦ le_rfl⟩⟩
  · rintro ⟨t, hpow, hpd, hrate, -⟩
    exact ⟨hpow, hpd, hrate⟩

/-- Projection equivalence on feasibility between `p21Feasible` and `p23Feasible`. -/
theorem mem_p21Feasible_iff_exists_p23Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    Sx ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      ∃ t : (M ⊕ M ⊕ M) → ℝ, (Sx, t) ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β := by
  rw [← p22Feasible_eq_p23Feasible]
  exact mem_p21Feasible_iff_exists_p22Feasible h P Γ σrSq L Ar dAr At dAt β Sx

/-- Global optimality equivalence between `p21Feasible` and `p22Feasible` via canonical epigraph
variables `t_i = F_ξ(S_x)⁻¹ i i`. -/
theorem isMinOn_p21_iff_isMinOn_p22 (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (p21Feasible h P Γ σrSq L Ar dAr At dAt β) Sx ↔
      IsMinOn (fun q ↦ ∑ i, q.2 i) (p22Feasible h P Γ σrSq L Ar dAr At dAt β)
        (Sx, fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i) := by
  constructor
  · intro hmin q hq
    obtain ⟨hpow', hpd', hrate', ht'⟩ := mem_p22Feasible_iff.mp hq
    have hmem21 : q.1 ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β := ⟨hpow', hpd', hrate'⟩
    have hle1 : scenarioIICRB σrSq L Ar dAr At dAt β Sx ≤
        scenarioIICRB σrSq L Ar dAr At dAt β q.1 := hmin hmem21
    rw [scenarioIICRB_def, scenarioIICRB_def] at hle1
    exact hle1.trans (Finset.sum_le_sum fun i _ ↦ ht' i)
  · intro hmin S' hS'
    obtain ⟨hpow', hpd', hrate'⟩ := mem_p21Feasible_iff.mp hS'
    have hmem22 : (S', fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β S')⁻¹ i i) ∈
        p22Feasible h P Γ σrSq L Ar dAr At dAt β :=
      mem_p22Feasible_iff.mpr ⟨hpow', hpd', hrate', fun _ ↦ le_rfl⟩
    have hle1 := hmin hmem22
    change scenarioIICRB σrSq L Ar dAr At dAt β Sx ≤ scenarioIICRB σrSq L Ar dAr At dAt β S'
    rw [scenarioIICRB_def, scenarioIICRB_def]
    exact hle1

/-- Global optimality equivalence between `p21Feasible` and `p23Feasible` via canonical epigraph
variables `t_i = F_ξ(S_x)⁻¹ i i`. -/
theorem isMinOn_p21_iff_isMinOn_p23 (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (p21Feasible h P Γ σrSq L Ar dAr At dAt β) Sx ↔
      IsMinOn (fun q ↦ ∑ i, q.2 i) (p23Feasible h P Γ σrSq L Ar dAr At dAt β)
        (Sx, fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i) := by
  rw [← p22Feasible_eq_p23Feasible]
  exact isMinOn_p21_iff_isMinOn_p22 h P Γ σrSq L Ar dAr At dAt β Sx

/-- End-to-end global optimality equivalence between multicast-rate-constrained Scenario II CRB
minimization on `crbMinFeasible ... (p21Domain ...)` and the Schur-complement SDP `p23Feasible`
when `0 < σSq`. -/
theorem isMinOn_p2_iff_isMinOn_p23 [Finite K] [Nonempty K] (h : K → Nt → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (P Rbar σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) :
    IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (crbMinFeasible h σSq P Rbar (p21Domain σrSq L Ar dAr At dAt β)) Sx ↔
      IsMinOn (fun q ↦ ∑ i, q.2 i)
        (p23Feasible h P (rateToSNRThreshold σSq Rbar) σrSq L Ar dAr At dAt β)
        (Sx, fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i) := by
  rw [crbMinFeasible_eq_crbMinRefFeasible h hσ P Rbar,
    crbMinRefFeasible_p21Domain_eq_p21Feasible, isMinOn_p21_iff_isMinOn_p23]

/-- Any feasible minimizer `(S_x, t)` of `∑ i, t_i` on `p23Feasible` has tight epigraph variables
`t_i = F_ξ(S_x)⁻¹ i i` and yields a global minimizer `S_x` of `scenarioIICRB` on `p21Feasible`
with equal objective value. -/
theorem isMinOn_p23_implies_p21 (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)}
    (hp : p ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β)
    (hmin : IsMinOn (fun q ↦ ∑ i, q.2 i) (p23Feasible h P Γ σrSq L Ar dAr At dAt β) p) :
    (∀ i, p.2 i = (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i) ∧
      ∑ i, p.2 i = scenarioIICRB σrSq L Ar dAr At dAt β p.1 ∧
      IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (p21Feasible h P Γ σrSq L Ar dAr At dAt β) p.1 := by
  rw [← p22Feasible_eq_p23Feasible] at hp hmin
  obtain ⟨hpow, hpd, hrate, ht⟩ := mem_p22Feasible_iff.mp hp
  have hmem22 : (p.1, fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i) ∈
      p22Feasible h P Γ σrSq L Ar dAr At dAt β :=
    mem_p22Feasible_iff.mpr ⟨hpow, hpd, hrate, fun _ ↦ le_rfl⟩
  have htight_sum : ∑ i, p.2 i ≤ ∑ i, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i :=
    hmin hmem22
  have htight : ∀ i, p.2 i = (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i := by
    have heq_sum : ∑ i, p.2 i = ∑ i, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i :=
      le_antisymm htight_sum (Finset.sum_le_sum fun i _ ↦ ht i)
    intro i
    by_contra hne
    have hlt : (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i < p.2 i :=
      lt_of_le_of_ne (ht i) (Ne.symm hne)
    have hstrict := Finset.sum_lt_sum (fun j _ ↦ ht j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have hobj : ∑ i, p.2 i = scenarioIICRB σrSq L Ar dAr At dAt β p.1 := by
    rw [scenarioIICRB_def]
    exact Finset.sum_congr rfl fun i _ ↦ htight i
  have hmin21 : IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
      (p21Feasible h P Γ σrSq L Ar dAr At dAt β) p.1 := by
    rw [isMinOn_p21_iff_isMinOn_p22]
    intro q hq
    change ∑ i, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i ≤ ∑ i, q.2 i
    have heq : ∑ i, (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i = ∑ i, p.2 i :=
      Finset.sum_congr rfl fun i _ ↦ (htight i).symm
    rw [heq]
    exact hmin hq
  exact ⟨htight, hobj, hmin21⟩

/-- Optimal value equality between `scenarioIICRB` on `p21Feasible` and `∑ i, t_i` on
`p23Feasible` whenever `p21Feasible` is nonempty. -/
theorem sInf_p21_eq_sInf_p23 (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (hne : (p21Feasible h P Γ σrSq L Ar dAr At dAt β).Nonempty) :
    sInf (scenarioIICRB σrSq L Ar dAr At dAt β ''
        p21Feasible h P Γ σrSq L Ar dAr At dAt β) =
      sInf ((fun q : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ) ↦ ∑ i, q.2 i) ''
        p23Feasible h P Γ σrSq L Ar dAr At dAt β) := by
  have hbdd21 : BddBelow (scenarioIICRB σrSq L Ar dAr At dAt β ''
      p21Feasible h P Γ σrSq L Ar dAr At dAt β) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Sx, ⟨-, hpd, -⟩, rfl⟩
    rw [scenarioIICRB_def, hpd.inv.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hpd.inv.posSemidef.eigenvalues_nonneg i
  have hbdd23 : BddBelow ((fun q : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ) ↦ ∑ i, q.2 i) ''
      p23Feasible h P Γ σrSq L Ar dAr At dAt β) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    rw [← p22Feasible_eq_p23Feasible] at hq
    obtain ⟨-, hpd, -, ht⟩ := mem_p22Feasible_iff.mp hq
    have hnonneg : 0 ≤ ∑ i, (scenarioIIFIM σrSq L Ar dAr At dAt β q.1)⁻¹ i i := by
      have htr_nonneg : 0 ≤ (scenarioIIFIM σrSq L Ar dAr At dAt β q.1)⁻¹.trace := by
        rw [hpd.inv.isHermitian.trace_eq_sum_eigenvalues]
        exact Finset.sum_nonneg fun i _ ↦ by
          simpa only [RCLike.ofReal_real_eq_id, id_eq] using hpd.inv.posSemidef.eigenvalues_nonneg i
      simpa only [Matrix.trace, Matrix.diag_apply] using htr_nonneg
    exact hnonneg.trans (Finset.sum_le_sum fun i _ ↦ ht i)
  have hne23 : ((fun q : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ) ↦ ∑ i, q.2 i) ''
      p23Feasible h P Γ σrSq L Ar dAr At dAt β).Nonempty := by
    obtain ⟨Sx, hSx⟩ := hne
    obtain ⟨t, ht⟩ := (mem_p21Feasible_iff_exists_p23Feasible h P Γ σrSq L Ar dAr At dAt β Sx).mp
      hSx
    exact ⟨_, ⟨(Sx, t), ht, rfl⟩⟩
  apply le_antisymm
  · refine le_csInf hne23 ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [← p22Feasible_eq_p23Feasible] at hq
    obtain ⟨hpow, hpd, hrate, ht⟩ := mem_p22Feasible_iff.mp hq
    have hmem21 : q.1 ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β := ⟨hpow, hpd, hrate⟩
    have hle := csInf_le hbdd21 ⟨q.1, hmem21, rfl⟩
    rw [scenarioIICRB_def] at hle
    exact hle.trans (Finset.sum_le_sum fun i _ ↦ ht i)
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨Sx, ⟨hpow, hpd, hrate⟩, rfl⟩
    have hmem22 : (Sx, fun i ↦ (scenarioIIFIM σrSq L Ar dAr At dAt β Sx)⁻¹ i i) ∈
        p22Feasible h P Γ σrSq L Ar dAr At dAt β :=
      mem_p22Feasible_iff.mpr ⟨hpow, hpd, hrate, fun _ ↦ le_rfl⟩
    rw [p22Feasible_eq_p23Feasible] at hmem22
    have hle := csInf_le hbdd23 ⟨_, hmem22, rfl⟩
    simpa only [scenarioIICRB_def, Matrix.trace, Matrix.diag_apply] using hle

/-- Constant matrix part `[[0, e_i], [e_iᵀ, 0]]` of the LMI `fimSchurBlock`. -/
def fimSchurConst (i : M ⊕ M ⊕ M) : Matrix ((M ⊕ M ⊕ M) ⊕ Unit) ((M ⊕ M ⊕ M) ⊕ Unit) ℝ :=
  let ei : Matrix (M ⊕ M ⊕ M) Unit ℝ := Matrix.replicateCol Unit (Pi.single i 1)
  Matrix.fromBlocks 0 ei eiᵀ 0

/-- Linear matrix part `[[F_ξ(S_x), 0], [0, t_i]]` of the LMI `fimSchurBlock`. -/
def fimSchurLin (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) (ti : ℝ) :
    Matrix ((M ⊕ M ⊕ M) ⊕ Unit) ((M ⊕ M ⊕ M) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (scenarioIIFIM σrSq L Ar dAr At dAt β Sx) 0 0 (Matrix.of fun _ _ ↦ ti)

/-- Affine decomposition `fimSchurBlock = fimSchurConst + fimSchurLin`. -/
theorem fimSchurBlock_eq_const_add_lin (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ)
    (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (Sx : Matrix Nt Nt ℂ) (i : M ⊕ M ⊕ M) (ti : ℝ) :
    fimSchurBlock σrSq L Ar dAr At dAt β Sx i ti =
      fimSchurConst i + fimSchurLin σrSq L Ar dAr At dAt β Sx ti := by
  rw [fimSchurBlock_def, fimSchurConst, fimSchurLin, Matrix.fromBlocks_add]
  simp

/-- `ℝ`-linearity of `fimSchurLin` in `(S_x, t_i)`. -/
theorem fimSchurLin_add_smul (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (S₁ S₂ : Matrix Nt Nt ℂ) (t₁ t₂ a b : ℝ) :
    fimSchurLin σrSq L Ar dAr At dAt β (a • S₁ + b • S₂) (a * t₁ + b * t₂) =
      a • fimSchurLin σrSq L Ar dAr At dAt β S₁ t₁ +
        b • fimSchurLin σrSq L Ar dAr At dAt β S₂ t₂ := by
  ext (r | _) (c | _) <;>
    simp [fimSchurLin, scenarioIIFIM_add_smul, smul_eq_mul]

/-- Affine linearity of `fimSchurBlock` on convex combinations `a + b = 1`. -/
theorem fimSchurBlock_affine (σrSq : ℝ) (L : ℕ) (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ)
    (β : M → ℂ) (i : M ⊕ M ⊕ M) (S₁ S₂ : Matrix Nt Nt ℂ) (t₁ t₂ : ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    fimSchurBlock σrSq L Ar dAr At dAt β (a • S₁ + b • S₂) i (a * t₁ + b * t₂) =
      a • fimSchurBlock σrSq L Ar dAr At dAt β S₁ i t₁ +
        b • fimSchurBlock σrSq L Ar dAr At dAt β S₂ i t₂ := by
  rw [fimSchurBlock_eq_const_add_lin, fimSchurBlock_eq_const_add_lin,
    fimSchurBlock_eq_const_add_lin, fimSchurLin_add_smul]
  have hconst : a • fimSchurConst i + b • fimSchurConst i = fimSchurConst i := by
    rw [← add_smul, hab, one_smul]
  rw [smul_add, smul_add]
  calc fimSchurConst i + (a • fimSchurLin σrSq L Ar dAr At dAt β S₁ t₁ +
          b • fimSchurLin σrSq L Ar dAr At dAt β S₂ t₂)
      = (a • fimSchurConst i + b • fimSchurConst i) +
          (a • fimSchurLin σrSq L Ar dAr At dAt β S₁ t₁ +
            b • fimSchurLin σrSq L Ar dAr At dAt β S₂ t₂) := by rw [hconst]
    _ = (a • fimSchurConst i + a • fimSchurLin σrSq L Ar dAr At dAt β S₁ t₁) +
          (b • fimSchurConst i + b • fimSchurLin σrSq L Ar dAr At dAt β S₂ t₂) := by abel

/-- Convexity of the Schur-complement SDP feasible set `p23Feasible`. -/
theorem convex_p23Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    Convex ℝ (p23Feasible h P Γ σrSq L Ar dAr At dAt β) := by
  rintro ⟨S₁, t₁⟩ h₁ ⟨S₂, t₂⟩ h₂ a b ha hb hab
  obtain ⟨hpow₁, hrate₁, hlmi₁⟩ := mem_p23Feasible_iff.mp h₁
  obtain ⟨hpow₂, hrate₂, hlmi₂⟩ := mem_p23Feasible_iff.mp h₂
  dsimp only at hpow₁ hrate₁ hlmi₁ hpow₂ hrate₂ hlmi₂
  refine mem_p23Feasible_iff.mpr ⟨convex_powBudgetSet Nt P hpow₁ hpow₂ ha hb hab, ?_, ?_⟩
  · intro k
    change Γ ≤ chanQuad h (a • S₁ + b • S₂) k
    rw [chanQuad_add_smul]
    have hΓ : Γ = a * Γ + b * Γ := by linear_combination Γ * hab.symm
    linarith [mul_le_mul_of_nonneg_left (hrate₁ k) ha, mul_le_mul_of_nonneg_left (hrate₂ k) hb]
  · intro i
    change (fimSchurBlock σrSq L Ar dAr At dAt β (a • S₁ + b • S₂) i
      (a * t₁ i + b * t₂ i)).PosSemidef
    rw [fimSchurBlock_affine σrSq L Ar dAr At dAt β i S₁ S₂ (t₁ i) (t₂ i) hab]
    exact ((hlmi₁ i).smul ha).add ((hlmi₂ i).smul hb)

/-- Convexity of the linear SDP objective `(S_x, t) ↦ ∑ i, t_i` on `p23Feasible`. -/
theorem convexOn_sum_p23Feasible (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) :
    ConvexOn ℝ (p23Feasible h P Γ σrSq L Ar dAr At dAt β) (fun q ↦ ∑ i, q.2 i) := by
  refine ⟨convex_p23Feasible h P Γ σrSq L Ar dAr At dAt β, ?_⟩
  rintro ⟨S₁, t₁⟩ _ ⟨S₂, t₂⟩ _ a b _ _ _
  change ∑ i, (a * t₁ i + b * t₂ i) ≤ a * ∑ i, t₁ i + b * ∑ i, t₂ i
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private lemma norm_le_trace_re_of_posSemidef {X : Matrix.HermFrobenius Nt}
    (hX : X.toMatrix.PosSemidef) : ‖X‖ ≤ X.toMatrix.trace.re := by
  classical
  let U : unitaryGroup Nt ℂ := hX.isHermitian.eigenvectorUnitary
  let lam := hX.isHermitian.eigenvalues
  have hU : (U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ) = 1 := by
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp U.prop).1
  have hevd : X.toMatrix = (U : Matrix Nt Nt ℂ) *
      Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (U : Matrix Nt Nt ℂ)ᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hX.isHermitian.spectral_theorem
  have hsq : X.toMatrix * X.toMatrix =
      (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
        (U : Matrix Nt Nt ℂ)ᴴ := by
    conv_lhs => rw [hevd]
    calc ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ) *
          ((U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ)
        = (U : Matrix Nt Nt ℂ) * (Matrix.diagonal (fun i ↦ (lam i : ℂ)) *
            ((U : Matrix Nt Nt ℂ)ᴴ * (U : Matrix Nt Nt ℂ)) *
            Matrix.diagonal (fun i ↦ (lam i : ℂ))) * (U : Matrix Nt Nt ℂ)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (U : Matrix Nt Nt ℂ) * Matrix.diagonal (fun i ↦ ((lam i ^ 2 : ℝ) : ℂ)) *
            (U : Matrix Nt Nt ℂ)ᴴ := by
            rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; ext i; simp [sq]
  have hnorm_sq : ‖X‖ ^ 2 = ∑ i : Nt, lam i ^ 2 := by
    rw [Matrix.HermFrobenius.norm_sq_eq_re_trace_sq, hsq, Matrix.trace_mul_cycle,
      hU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have htr : X.toMatrix.trace.re = ∑ i : Nt, lam i := by
    rw [hX.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Complex.ofReal_re _
  have hlam_nn : ∀ i, 0 ≤ lam i := hX.eigenvalues_nonneg
  have hsum_mul : ∑ i : Nt, lam i * (∑ j : Nt, lam j) = (∑ i : Nt, lam i) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hsq_le : ∑ i : Nt, lam i ^ 2 ≤ (∑ i : Nt, lam i) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ hlam_nn j) (Finset.mem_univ i)) (hlam_nn i)).trans_eq
      hsum_mul
  have htr_nn : 0 ≤ X.toMatrix.trace.re := htr ▸ Finset.sum_nonneg fun i _ ↦ hlam_nn i
  rw [← Real.sqrt_sq (norm_nonneg X), ← Real.sqrt_sq htr_nn]
  exact Real.sqrt_le_sqrt (by rw [hnorm_sq, htr]; exact hsq_le)

private lemma p23Feasible_epigraph_nonneg {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    {p : Matrix Nt Nt ℂ × ((M ⊕ M ⊕ M) → ℝ)}
    (hp : p ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β) (i : M ⊕ M ⊕ M) :
    0 ≤ p.2 i := by
  rw [← p22Feasible_eq_p23Feasible] at hp
  obtain ⟨-, hpd, -, ht⟩ := mem_p22Feasible_iff.mp hp
  have hdiag : 0 ≤ (scenarioIIFIM σrSq L Ar dAr At dAt β p.1)⁻¹ i i := by
    have hnn := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hnn
  exact hdiag.trans (ht i)

/-- Existence of a globally optimal SDP solution `pOpt ∈ p23Feasible` whenever `p23Feasible` is
nonempty. -/
theorem exists_optimal_p23 {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    (hne : (p23Feasible h P Γ σrSq L Ar dAr At dAt β).Nonempty) :
    ∃ pOpt ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β,
      IsMinOn (fun q ↦ ∑ i, q.2 i) (p23Feasible h P Γ σrSq L Ar dAr At dAt β) pOpt := by
  obtain ⟨⟨S₀, t₀⟩, hp₀⟩ := hne
  obtain ⟨hS₀_pow, hS₀_rate, hS₀_lmi⟩ := mem_p23Feasible_iff.mp hp₀
  obtain ⟨hS₀_psd, hS₀_tr⟩ := mem_powBudgetSet_iff.mp hS₀_pow
  let B : ℝ := ∑ i : M ⊕ M ⊕ M, t₀ i
  let C_sub : Set (Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ)) :=
    {q | q.1 ∈ ProperCone.hermPsdCone Nt ∧ q.1.toMatrix.trace.re ≤ P ∧
      (∀ k : K, Γ ≤ chanQuad h q.1.toMatrix k) ∧
      (∀ i : M ⊕ M ⊕ M, 0 ≤ q.2 i ∧ q.2 i ≤ B) ∧
      ∀ i : M ⊕ M ⊕ M, (fimSchurBlock σrSq L Ar dAr At dAt β q.1.toMatrix i (q.2 i)).PosSemidef}
  let linMap (i : M ⊕ M ⊕ M) :
      (Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ)) →ₗ[ℝ]
        Matrix ((M ⊕ M ⊕ M) ⊕ Unit) ((M ⊕ M ⊕ M) ⊕ Unit) ℝ :=
    { toFun := fun q ↦ fimSchurLin σrSq L Ar dAr At dAt β q.1.toMatrix (q.2 i)
      map_add' := fun q₁ q₂ ↦ by
        simpa [one_smul, one_mul] using
          fimSchurLin_add_smul σrSq L Ar dAr At dAt β
            q₁.1.toMatrix q₂.1.toMatrix (q₁.2 i) (q₂.2 i) 1 1
      map_smul' := fun c q ↦ by
        simpa [zero_smul, zero_mul, add_zero] using
          fimSchurLin_add_smul σrSq L Ar dAr At dAt β
            q.1.toMatrix 0 (q.2 i) 0 c 0 }
  have hC_closed : IsClosed C_sub := by
    have h1 : IsClosed {q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) |
        q.1 ∈ ProperCone.hermPsdCone Nt} :=
      (ProperCone.hermPsdCone Nt).isClosed.preimage continuous_fst
    have h2 : IsClosed {q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) |
        q.1.toMatrix.trace.re ≤ P} :=
      isClosed_le (Complex.continuous_re.comp
        ((Matrix.HermFrobenius.continuous_toMatrix.comp continuous_fst).matrix_trace))
        continuous_const
    have h3 : IsClosed {q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) |
        ∀ k : K, Γ ≤ chanQuad h q.1.toMatrix k} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ isClosed_le continuous_const ?_
      simp_rw [chanQuad_def]
      exact Complex.continuous_re.comp (continuous_const.dotProduct
        ((Matrix.HermFrobenius.continuous_toMatrix.comp continuous_fst).matrix_mulVec
          continuous_const))
    have h4 : IsClosed {q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) |
        ∀ i : M ⊕ M ⊕ M, 0 ≤ q.2 i ∧ q.2 i ≤ B} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦
        (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).inter
          (isClosed_le ((continuous_apply i).comp continuous_snd) continuous_const)
    have h5 : IsClosed {q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) |
        ∀ i : M ⊕ M ⊕ M,
          (fimSchurBlock σrSq L Ar dAr At dAt β q.1.toMatrix i (q.2 i)).PosSemidef} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ ?_
      have hcont_i : Continuous (fun q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) ↦
          fimSchurBlock σrSq L Ar dAr At dAt β q.1.toMatrix i (q.2 i)) := by
        have heq : (fun q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) ↦
            fimSchurBlock σrSq L Ar dAr At dAt β q.1.toMatrix i (q.2 i)) =
          fun q ↦ fimSchurConst i + linMap i q := by
          ext q r c; rw [fimSchurBlock_eq_const_add_lin]; rfl
        rw [heq]
        exact continuous_const.add (linMap i).continuous_of_finiteDimensional
      exact isClosed_setOfPred_posSemidef.preimage hcont_i
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hC_compact : IsCompact C_sub := by
    have hbox : IsCompact (Metric.closedBall (0 : Matrix.HermFrobenius Nt) P ×ˢ
        Set.pi Set.univ (fun _ : M ⊕ M ⊕ M ↦ Set.Icc 0 B)) :=
      (isCompact_closedBall 0 P).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    refine hbox.of_isClosed_subset hC_closed fun q hq ↦ ⟨?_, fun i _ ↦ hq.2.2.2.1 i⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_trace_re_of_posSemidef (ProperCone.mem_hermPsdCone_iff.mp hq.1)).trans hq.2.1
  let X₀ : Matrix.HermFrobenius Nt := Matrix.HermFrobenius.ofIsHermitian S₀ hS₀_psd.isHermitian
  have hq₀_mem : (X₀, t₀) ∈ C_sub := by
    refine ⟨ProperCone.mem_hermPsdCone_iff.mpr hS₀_psd, hS₀_tr, hS₀_rate, fun i ↦ ?_, hS₀_lmi⟩
    have hnn : ∀ j, 0 ≤ t₀ j := p23Feasible_epigraph_nonneg hp₀
    exact ⟨hnn i, Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)⟩
  have hcont_obj : ContinuousOn
      (fun q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) ↦ ∑ i, q.2 i) C_sub := by
    have heq : (fun q : Matrix.HermFrobenius Nt × ((M ⊕ M ⊕ M) → ℝ) ↦ ∑ i, q.2 i) =
        fun q ↦ (1 : M ⊕ M ⊕ M → ℝ) ⬝ᵥ q.2 := by ext q; simp [dotProduct]
    exact heq ▸ (continuous_const.dotProduct continuous_snd).continuousOn
  obtain ⟨qOpt, hqOpt_mem, hqOpt_min⟩ := hC_compact.exists_isMinOn ⟨(X₀, t₀), hq₀_mem⟩ hcont_obj
  have hpOpt_feas : (qOpt.1.toMatrix, qOpt.2) ∈ p23Feasible h P Γ σrSq L Ar dAr At dAt β :=
    mem_p23Feasible_iff.mpr ⟨mem_powBudgetSet_iff.mpr
      ⟨ProperCone.mem_hermPsdCone_iff.mp hqOpt_mem.1, hqOpt_mem.2.1⟩,
      hqOpt_mem.2.2.1, hqOpt_mem.2.2.2.2⟩
  refine ⟨(qOpt.1.toMatrix, qOpt.2), hpOpt_feas, fun p hp ↦ ?_⟩
  change ∑ i, qOpt.2 i ≤ ∑ i, p.2 i
  by_cases hBle : ∑ i, p.2 i ≤ B
  · obtain ⟨hp_pow, hp_rate, hp_lmi⟩ := mem_p23Feasible_iff.mp hp
    obtain ⟨hp_psd, hp_tr⟩ := mem_powBudgetSet_iff.mp hp_pow
    let Xp : Matrix.HermFrobenius Nt := Matrix.HermFrobenius.ofIsHermitian p.1 hp_psd.isHermitian
    have hXp_mem : (Xp, p.2) ∈ C_sub := by
      refine ⟨ProperCone.mem_hermPsdCone_iff.mpr hp_psd, hp_tr, hp_rate, fun i ↦ ?_, hp_lmi⟩
      have hnn : ∀ j, 0 ≤ p.2 j := p23Feasible_epigraph_nonneg hp
      exact ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)).trans hBle⟩
    exact hqOpt_min hXp_mem
  · push Not at hBle
    exact (hqOpt_min hq₀_mem).trans hBle.le

/-- Existence of a globally optimal primal transmit covariance `SxOpt ∈ p21Feasible` whenever
`p21Feasible` is nonempty. -/
theorem exists_primalOptimal_p21 {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    (hne : (p21Feasible h P Γ σrSq L Ar dAr At dAt β).Nonempty) :
    ∃ SxOpt ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β,
      IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
        (p21Feasible h P Γ σrSq L Ar dAr At dAt β) SxOpt := by
  obtain ⟨S₀, hS₀⟩ := hne
  obtain ⟨t₀, ht₀⟩ :=
    (mem_p21Feasible_iff_exists_p23Feasible h P Γ σrSq L Ar dAr At dAt β S₀).mp hS₀
  obtain ⟨pOpt, hpOpt, hminOpt⟩ := exists_optimal_p23 ⟨(S₀, t₀), ht₀⟩
  have hp21 : pOpt.1 ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β :=
    (mem_p21Feasible_iff_exists_p23Feasible h P Γ σrSq L Ar dAr At dAt β pOpt.1).mpr
      ⟨pOpt.2, hpOpt⟩
  exact ⟨pOpt.1, hp21,
    (isMinOn_p23_implies_p21 h P Γ σrSq L Ar dAr At dAt β hpOpt hminOpt).2.2⟩

end ProblemEquivalences

/-! ### Section IV, Remark 3: Truncated Unitary Subspace Basis and Projection -/

section SubspaceReduction

private lemma rank_mul_fin_le {n : Type*} [Fintype n] (J : ℕ) (A : Matrix (Fin J) n ℂ) :
    A.rank ≤ J := by
  have hle : Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ Module.finrank ℂ (Fin J → ℂ) :=
    Submodule.finrank_le _
  simpa [Matrix.rank] using hle

/-- Existence of an orthonormal column-space basis `U : Matrix Nt (Fin J) ℂ` of rank
`J = C.rank ≤ card Nt` spanning the column space of any matrix `C : Matrix Nt p ℂ`, constructed
from the spectral decomposition of `C * Cᴴ`. -/
theorem exists_unitary_colSpace_basis {Nt p : Type*} [Fintype Nt] [Fintype p]
    (C : Matrix Nt p ℂ) :
    ∃ (J : ℕ) (U : Matrix Nt (Fin J) ℂ),
      J ≤ Fintype.card Nt ∧ J = C.rank ∧ Uᴴ * U = 1 ∧ U * (Uᴴ * C) = C := by
  classical
  let G : Matrix Nt Nt ℂ := C * Cᴴ
  have hG_psd : G.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j
      simp only [G, Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · have hprod : star x ⬝ᵥ (C * Cᴴ) *ᵥ x =
          ∑ k : p, star ((Cᴴ *ᵥ x) k) * (Cᴴ *ᵥ x) k := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        calc ∑ i : Nt, ∑ j : Nt, ∑ k : p, star (x i) * (C i k * star (C j k) * x j)
            = ∑ i : Nt, ∑ k : p, ∑ j : Nt, star (x i) * (C i k * star (C j k) * x j) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : p, ∑ i : Nt, ∑ j : Nt, star (x i) * (C i k * star (C j k) * x j) :=
              Finset.sum_comm
          _ = ∑ k : p, ∑ i : Nt, ∑ j : Nt,
                (C j k * star (x j)) * (star (C i k) * x i) := by
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
              ring
      rw [hprod]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
      exact Complex.zero_le_real.mpr (Complex.normSq_nonneg _)
  let hG := hG_psd.isHermitian
  let s : Finset Nt := Finset.univ.filter fun i ↦ hG.eigenvalues i ≠ 0
  generalize hJ_eq : s.card = J
  obtain ⟨e⟩ : Nonempty (Fin J ≃ {i : Nt // i ∈ s}) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [← hJ_eq])).symm⟩
  generalize hV_eq : (hG.eigenvectorUnitary : Matrix Nt Nt ℂ) = V
  generalize hU_eq : Matrix.of (fun r (j : Fin J) ↦ V r (e j).1) = U
  have hJ_le : J ≤ Fintype.card Nt := hJ_eq ▸ Finset.card_le_univ s
  have hV_unit₁ : Vᴴ * V = 1 := by
    rw [← hV_eq]
    simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hG.eigenvectorUnitary.prop).1
  have hU_ortho : Uᴴ * U = 1 := by
    ext j₁ j₂
    have hval := congrArg (fun M : Matrix Nt Nt ℂ ↦ M (e j₁).1 (e j₂).1) hV_unit₁
    have hinj : (e j₁).1 = (e j₂).1 ↔ j₁ = j₂ :=
      ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
    simpa [← hU_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hinj] using hval
  have hV_spec : G = V * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) * Vᴴ := by
    rw [← hV_eq]
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hG.spectral_theorem
  have hUHV : ∀ j i, (Uᴴ * V) j i = if (e j).1 = i then 1 else 0 := by
    intro j i
    have hval := congrArg (fun M : Matrix Nt Nt ℂ ↦ M (e j).1 i) hV_unit₁
    simpa [← hU_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hval
  have hUV : ∀ r i, (U * Uᴴ * V) r i = if i ∈ s then V r i else 0 := by
    intro r i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hUHV]
    by_cases hi : i ∈ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim), Finset.sum_eq_single (e.symm ⟨i, hi⟩)]
      · simp [← hU_eq]
      · intro j _ hj
        have hne : (e j).1 ≠ i := by
          intro heq
          apply hj
          exact e.symm_apply_eq.mpr (Subtype.ext heq.symm) |>.symm
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : (e j).1 ≠ i := fun heq ↦ hi (heq ▸ (e j).2)
      simp [hne]
  have hP_G : U * Uᴴ * G = G := by
    have h1 : U * Uᴴ * G =
        (U * Uᴴ * V) * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) * Vᴴ := by
      conv_lhs => rw [hV_spec]
      simp only [Matrix.mul_assoc]
    have h2 : (U * Uᴴ * V) * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) =
        V * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) := by
      ext r i
      simp only [Matrix.mul_diagonal, hUV]
      split_ifs with hi
      · rfl
      · have heig : hG.eigenvalues i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [heig]
    rw [h1, h2, ← hV_spec]
  have hP_C : U * (Uᴴ * C) = C := by
    let R : Matrix Nt p ℂ := (1 - U * Uᴴ) * C
    have hRR : R * Rᴴ = 0 := by
      have h1P : (1 - U * Uᴴ) * G = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hP_G, sub_self]
      calc R * Rᴴ
          = (1 - U * Uᴴ) * (C * Cᴴ) * (1 - U * Uᴴ)ᴴ := by
            simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = ((1 - U * Uᴴ) * G) * (1 - U * Uᴴ)ᴴ := by rfl
        _ = 0 := by rw [h1P, Matrix.zero_mul]
    have hR0 : R = 0 := by
      ext i k
      have hdiag : (R * Rᴴ) i i = 0 := congrArg (fun M : Matrix Nt Nt ℂ ↦ M i i) hRR
      have hsum : ∑ j : p, Complex.normSq (R i j) = 0 := by
        have hre := congrArg Complex.re hdiag
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
          Complex.re_sum] using hre
      have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (R i j))
        |>.mp hsum k (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp hterm
    have hsub : C - U * (Uᴴ * C) = 0 := by
      simpa [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] using hR0
    exact (sub_eq_zero.mp hsub).symm
  have hJ_eq_rank : J = C.rank := by
    have hC_le_J : C.rank ≤ J := by
      have h1 : (U * (Uᴴ * C)).rank ≤ (Uᴴ * C).rank := Matrix.rank_mul_le_right U (Uᴴ * C)
      rw [hP_C] at h1
      exact h1.trans (rank_mul_fin_le J (Uᴴ * C))
    have hUHG : Uᴴ * G * U = Matrix.diagonal fun j : Fin J ↦ (hG.eigenvalues (e j).1 : ℂ) := by
      have hUVD : (Uᴴ * V) * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ)) =
          Matrix.of fun j i ↦ if (e j).1 = i then (hG.eigenvalues i : ℂ) else 0 := by
        ext j i
        simp only [Matrix.mul_diagonal, Matrix.of_apply, hUHV, ite_mul, one_mul, zero_mul]
      have hVU : ∀ i j, (Vᴴ * U) i j = if (e j).1 = i then 1 else 0 := by
        intro i j
        have h := congrArg star (hUHV j i)
        have hconj : (Vᴴ * U) i j = star ((Uᴴ * V) j i) := by
          simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
        rw [hconj]
        simpa using h
      calc Uᴴ * G * U
          = ((Uᴴ * V) * Matrix.diagonal (fun i ↦ (hG.eigenvalues i : ℂ))) * (Vᴴ * U) := by
            conv_lhs => rw [hV_spec]
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal fun j : Fin J ↦ (hG.eigenvalues (e j).1 : ℂ) := by
            ext j₁ j₂
            rw [hUVD, Matrix.mul_apply]
            simp_rw [hVU]
            simp only [Matrix.of_apply, Matrix.diagonal_apply]
            rw [Finset.sum_eq_single (e j₂).1]
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
              by_cases h12 : j₁ = j₂
              · subst h12; simp
              · have hne : (e j₁).1 ≠ (e j₂).1 := fun h ↦ h12 (e.injective (Subtype.ext h))
                simp [h12, hne]
            · intro i _ hi
              simp [hi.symm]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hJ_le_C : J ≤ C.rank := by
      have hdiag_rank :
          (Matrix.diagonal fun j : Fin J ↦ (hG.eigenvalues (e j).1 : ℂ)).rank = J := by
        rw [Matrix.rank_diagonal]
        have hnz : ∀ j : Fin J, (hG.eigenvalues (e j).1 : ℂ) ≠ 0 := fun j ↦
          Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp (e j).2).2
        simp [hnz]
      have h1 : (Uᴴ * G * U).rank ≤ (Uᴴ * G).rank := Matrix.rank_mul_le_left (Uᴴ * G) U
      have h2 : (Uᴴ * G).rank ≤ G.rank := Matrix.rank_mul_le_right Uᴴ G
      have h3 : (C * Cᴴ).rank ≤ C.rank := Matrix.rank_mul_le_left C Cᴴ
      rw [hUHG, hdiag_rank] at h1
      exact h1.trans (h2.trans h3)
    exact le_antisymm hJ_le_C hC_le_J
  exact ⟨J, U, hJ_le, hJ_eq_rank, hU_ortho, hP_C⟩

/-- Accumulated column matrix `[A_t, \dot{A}_t, h_1, ..., h_K] : Matrix Nt ((M ⊕ M) ⊕ K) ℂ`
collecting the sensing steering columns, their derivatives, and communication channels. -/
def sensingCommCols {Nt M K : Type*} (At dAt : Matrix Nt M ℂ) (h : K → Nt → ℂ) :
    Matrix Nt ((M ⊕ M) ⊕ K) ℂ :=
  Matrix.fromCols (Matrix.fromCols At dAt) (Matrix.of fun r k ↦ h k r)

/-- Definitional expansion of `sensingCommCols`. -/
lemma sensingCommCols_def {Nt M K : Type*} (At dAt : Matrix Nt M ℂ) (h : K → Nt → ℂ) :
    sensingCommCols At dAt h =
      Matrix.fromCols (Matrix.fromCols At dAt) (Matrix.of fun r k ↦ h k r) := by rfl

/-- Existence of a truncated orthonormal basis `U : Matrix Nt (Fin J) ℂ` (`Uᴴ * U = 1`,
`J = rank [A_t, \dot{A}_t, h_1, ..., h_K] ≤ N_t`) projecting `A_t`, `\dot{A}_t`, and every `h_k`
onto its column space. -/
theorem exists_subspaceBasis_sensingCommCols {Nt M K : Type*} [Fintype Nt]
    [Fintype M] [Fintype K] (At dAt : Matrix Nt M ℂ) (h : K → Nt → ℂ) :
    ∃ (J : ℕ) (U : Matrix Nt (Fin J) ℂ),
      J ≤ Fintype.card Nt ∧ J = (sensingCommCols At dAt h).rank ∧
        Uᴴ * U = 1 ∧ U * (Uᴴ * At) = At ∧ U * (Uᴴ * dAt) = dAt ∧
        ∀ k : K, U *ᵥ (Uᴴ *ᵥ h k) = h k := by
  obtain ⟨J, U, hJ_le, hJ_rank, hU_ortho, hP_C⟩ :=
    exists_unitary_colSpace_basis (sensingCommCols At dAt h)
  have hAt : U * (Uᴴ * At) = At := by
    ext r m
    have hval := congrArg (fun C : Matrix Nt ((M ⊕ M) ⊕ K) ℂ ↦ C r (Sum.inl (Sum.inl m))) hP_C
    simpa [sensingCommCols_def, Matrix.mul_apply] using hval
  have hdAt : U * (Uᴴ * dAt) = dAt := by
    ext r m
    have hval := congrArg (fun C : Matrix Nt ((M ⊕ M) ⊕ K) ℂ ↦ C r (Sum.inl (Sum.inr m))) hP_C
    simpa [sensingCommCols_def, Matrix.mul_apply] using hval
  have hh : ∀ k : K, U *ᵥ (Uᴴ *ᵥ h k) = h k := by
    intro k
    ext r
    have hval := congrArg (fun C : Matrix Nt ((M ⊕ M) ⊕ K) ℂ ↦ C r (Sum.inr k)) hP_C
    simpa [sensingCommCols_def, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hval
  exact ⟨J, U, hJ_le, hJ_rank, hU_ortho, hAt, hdAt, hh⟩

/-- Subspace projection `U * (Uᴴ * S_x * U) * Uᴴ` preserves positive semidefiniteness. -/
theorem subspace_proj_posSemidef {Nt J : Type*} [Fintype Nt] [Fintype J]
    (U : Matrix Nt J ℂ) {Sx : Matrix Nt Nt ℂ} (hSx : Sx.PosSemidef) :
    (U * (Uᴴ * Sx * U) * Uᴴ).PosSemidef := by
  have heq : U * (Uᴴ * Sx * U) * Uᴴ = (U * Uᴴ)ᴴ * Sx * (U * Uᴴ) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [heq]
  exact hSx.conjTranspose_mul_mul_same (U * Uᴴ)

private lemma subspace_conj_trace_re_eq {Nt J : Type*} [Fintype Nt] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) (S_bar : Matrix J J ℂ) :
    (U * S_bar * Uᴴ).trace.re = S_bar.trace.re := by
  rw [Matrix.trace_mul_comm (U * S_bar) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Subspace projection never increases transmit power:
`Re(tr(U (Uᴴ S_x U) Uᴴ)) ≤ Re(tr(S_x))` when `Uᴴ * U = 1` and `S_x ⪰ 0`. -/
theorem subspace_proj_trace_re_le {Nt J : Type*} [Fintype Nt] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) {Sx : Matrix Nt Nt ℂ}
    (hSx : Sx.PosSemidef) :
    (U * (Uᴴ * Sx * U) * Uᴴ).trace.re ≤ Sx.trace.re := by
  classical
  have hP_herm : (U * Uᴴ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hP_idem : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
    calc (U * Uᴴ) * (U * Uᴴ) = U * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hU, Matrix.mul_one]
  generalize hP_eq : U * Uᴴ = P at hP_herm hP_idem ⊢
  have hQP_idem : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self, sub_zero]
  have hQP_herm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP_herm
  have hdiff_psd : ((1 - P) * Sx * (1 - P)).PosSemidef := by
    have heq : (1 - P) * Sx * (1 - P) = (1 - P)ᴴ * Sx * (1 - P) := by rw [hQP_herm.eq]
    rw [heq]
    exact hSx.conjTranspose_mul_mul_same (1 - P)
  have htr_sub : Sx.trace - (U * (Uᴴ * Sx * U) * Uᴴ).trace =
      ((1 - P) * Sx * (1 - P)).trace := by
    have htr1 : (U * (Uᴴ * Sx * U) * Uᴴ).trace = (P * Sx).trace := by
      calc (U * (Uᴴ * Sx * U) * Uᴴ).trace
          = (Uᴴ * (U * (Uᴴ * Sx * U))).trace := Matrix.trace_mul_comm (U * (Uᴴ * Sx * U)) Uᴴ
        _ = ((Uᴴ * U) * (Uᴴ * Sx * U)).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * Sx * U).trace := by rw [hU, Matrix.one_mul]
        _ = (U * (Uᴴ * Sx)).trace := Matrix.trace_mul_comm (Uᴴ * Sx) U
        _ = (P * Sx).trace := by simp only [← hP_eq, Matrix.mul_assoc]
    have htr2 : ((1 - P) * Sx * (1 - P)).trace = ((1 - P) * Sx).trace := by
      rw [Matrix.trace_mul_comm ((1 - P) * Sx) (1 - P), ← Matrix.mul_assoc, hQP_idem]
    rw [htr1, htr2, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  have hnonneg : 0 ≤ ((1 - P) * Sx * (1 - P)).trace.re := by
    have h := hdiff_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [h, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ ↦ by
      simp [hdiff_psd.eigenvalues_nonneg i]
  have hre : Sx.trace.re - (U * (Uᴴ * Sx * U) * Uᴴ).trace.re =
      ((1 - P) * Sx * (1 - P)).trace.re := by
    rw [← Complex.sub_re, htr_sub]
  linarith

/-- Exact preservation of multicast quadratic channel gains under subspace projection:
`h_k^H (U (Uᴴ S_x U) Uᴴ) h_k = h_k^H S_x h_k` whenever `U (Uᴴ h_k) = h_k`. -/
theorem subspace_proj_chanQuad_eq {Nt J K : Type*} [Fintype Nt] [Fintype J]
    (U : Matrix Nt J ℂ) (h : K → Nt → ℂ) (Sx : Matrix Nt Nt ℂ)
    {k : K} (hk : U *ᵥ (Uᴴ *ᵥ h k) = h k) :
    chanQuad h (U * (Uᴴ * Sx * U) * Uᴴ) k = chanQuad h Sx k := by
  rw [chanQuad_def, chanQuad_def]
  have h1 : (U * (Uᴴ * Sx * U) * Uᴴ) *ᵥ h k = (U * (Uᴴ * Sx * U)) *ᵥ (Uᴴ *ᵥ h k) :=
    (Matrix.mulVec_mulVec (h k) (U * (Uᴴ * Sx * U)) Uᴴ).symm
  have h2 : (U * (Uᴴ * Sx * U)) *ᵥ (Uᴴ *ᵥ h k) = (U * (Uᴴ * Sx)) *ᵥ (U *ᵥ (Uᴴ *ᵥ h k)) := by
    rw [← Matrix.mul_assoc U (Uᴴ * Sx) U]
    exact (Matrix.mulVec_mulVec (Uᴴ *ᵥ h k) (U * (Uᴴ * Sx)) U).symm
  have h3 : (U * (Uᴴ * Sx)) *ᵥ h k = (U * Uᴴ) *ᵥ (Sx *ᵥ h k) := by
    rw [← Matrix.mul_assoc]
    exact (Matrix.mulVec_mulVec (h k) (U * Uᴴ) Sx).symm
  have hproj_eq : (U * (Uᴴ * Sx * U) * Uᴴ) *ᵥ h k = (U * Uᴴ) *ᵥ (Sx *ᵥ h k) := by
    rw [h1, h2, hk, h3]
  have hproj_eq2 : (U * Uᴴ) *ᵥ h k = h k :=
    (Matrix.mulVec_mulVec (h k) U Uᴴ).symm.trans hk
  have hUUH : (U * Uᴴ)ᴴ = U * Uᴴ := by simp [Matrix.conjTranspose_mul]
  rw [hproj_eq, dotProduct_mulVec]
  conv_lhs => rw [← hUUH]
  rw [Matrix.vecMul_conjTranspose, star_star, hproj_eq2]

/-- Reduced-dimension channel gain identity `chanQuad (fun k ↦ Uᴴ *ᵥ h k) S_bar k =
chanQuad h (U * S_bar * Uᴴ) k` for any `U` and `S_bar`. -/
theorem subspace_conj_chanQuad_eq {Nt J K : Type*} [Fintype Nt] [Fintype J]
    (U : Matrix Nt J ℂ) (h : K → Nt → ℂ) (S_bar : Matrix J J ℂ) (k : K) :
    chanQuad (fun k ↦ Uᴴ *ᵥ h k) S_bar k = chanQuad h (U * S_bar * Uᴴ) k := by
  rw [chanQuad_def, chanQuad_def, ← Matrix.mulVec_mulVec (h k) (U * S_bar) Uᴴ,
    ← Matrix.mulVec_mulVec (Uᴴ *ᵥ h k) U S_bar,
    dotProduct_mulVec (star (h k)) U (S_bar *ᵥ (Uᴴ *ᵥ h k)),
    Matrix.star_mulVec Uᴴ (h k), Matrix.conjTranspose_conjTranspose]

private lemma sandwich_transpose_conj_eq {Nt J M₁ M₂ : Type*} [Fintype Nt] [Fintype J]
    (U : Matrix Nt J ℂ) (P : Matrix Nt M₁ ℂ) (Q : Matrix Nt M₂ ℂ) (S_bar : Matrix J J ℂ) :
    Pᵀ * (U * S_bar * Uᴴ)ᵀ * matConj Q = (Uᴴ * P)ᵀ * S_barᵀ * matConj (Uᴴ * Q) := by
  have hUHT : Uᴴᵀ = matConj U := by
    ext r j; simp [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have h3 : matConj (Uᴴ * Q) = Uᵀ * matConj Q := by
    ext j m
    simp [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hUHT, h3]
  simp only [Matrix.mul_assoc]

private lemma b_sandwich_eq {M : Type*} [Fintype M] [DecidableEq M] (β : M → ℂ)
    {X Y : Matrix M M ℂ} (h : X = Y) :
    matConj (Matrix.diagonal β) * X * (Matrix.diagonal β)ᵀ =
      matConj (Matrix.diagonal β) * Y * (Matrix.diagonal β)ᵀ := h ▸ rfl

private lemma b_left_eq {M : Type*} [Fintype M] [DecidableEq M] (β : M → ℂ)
    {X Y : Matrix M M ℂ} (h : X = Y) :
    matConj (Matrix.diagonal β) * X = matConj (Matrix.diagonal β) * Y := h ▸ rfl

/-- Reduced-dimension Scenario II FIM identity: evaluating `scenarioIIFIM` at `U * S_bar * Uᴴ`
equals evaluating the `J`-dimensional `scenarioIIFIM` on the projected steering matrices `Uᴴ * At`
and `Uᴴ * dAt` at `S_bar`. -/
theorem subspace_conj_scenarioIIFIM_eq {Nt Nr M J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (U : Matrix Nt J ℂ) (S_bar : Matrix J J ℂ) :
    scenarioIIFIM σrSq L Ar dAr At dAt β (U * S_bar * Uᴴ) =
      scenarioIIFIM σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β S_bar := by
  have hAA := sandwich_transpose_conj_eq U At At S_bar
  have hAdA := sandwich_transpose_conj_eq U At dAt S_bar
  have hdAA := sandwich_transpose_conj_eq U dAt At S_bar
  have hdAdA := sandwich_transpose_conj_eq U dAt dAt S_bar
  have h11 : fimBlock11 L Ar dAr At dAt β (U * S_bar * Uᴴ) =
      fimBlock11 L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β S_bar := by
    rw [fimBlock11_def, fimBlock11_def]
    dsimp only
    have b1 := b_sandwich_eq β hAA
    have b2 := b_sandwich_eq β hAdA
    have b3 := b_sandwich_eq β hdAA
    have b4 := b_sandwich_eq β hdAdA
    simp only [Matrix.mul_assoc] at b1 b2 b3 b4 ⊢
    rw [b1, b2, b3, b4]
  have h12 : fimBlock12 L Ar dAr At dAt β (U * S_bar * Uᴴ) =
      fimBlock12 L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β S_bar := by
    rw [fimBlock12_def, fimBlock12_def]
    dsimp only
    have c1 := b_left_eq β hAA
    have c3 := b_left_eq β hdAA
    simp only [Matrix.mul_assoc] at c1 c3 ⊢
    rw [c1, c3]
  have h22 : fimBlock22 L Ar At (U * S_bar * Uᴴ) =
      fimBlock22 L Ar (Uᴴ * At) S_bar := by
    rw [fimBlock22_def, fimBlock22_def, hAA]
  rw [scenarioIIFIM_def, scenarioIIFIM_def]
  dsimp only
  rw [h11, h12, h22]

/-- Exact preservation of the Scenario II FIM `F_ξ` under subspace projection
`S_x ↦ U * (Uᴴ * S_x * U) * Uᴴ` whenever `U * (Uᴴ * At) = At` and `U * (Uᴴ * dAt) = dAt`. -/
theorem subspace_proj_scenarioIIFIM_eq {Nt Nr M J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (U : Matrix Nt J ℂ) (Sx : Matrix Nt Nt ℂ)
    (hAt : U * (Uᴴ * At) = At) (hdAt : U * (Uᴴ * dAt) = dAt) :
    scenarioIIFIM σrSq L Ar dAr At dAt β (U * (Uᴴ * Sx * U) * Uᴴ) =
      scenarioIIFIM σrSq L Ar dAr At dAt β Sx := by
  have hproj : ∀ (P Q : Matrix Nt M ℂ), U * (Uᴴ * P) = P → U * (Uᴴ * Q) = Q →
      (Uᴴ * P)ᵀ * (Uᴴ * Sx * U)ᵀ * matConj (Uᴴ * Q) = Pᵀ * Sxᵀ * matConj Q := by
    intro P Q hP hQ
    rw [← sandwich_transpose_conj_eq U P Q (Uᴴ * Sx * U)]
    have hmid : U * (Uᴴ * Sx * U) * Uᴴ = (U * Uᴴ) * Sx * (U * Uᴴ) := by
      simp only [Matrix.mul_assoc]
    have hPT : Pᵀ * (U * Uᴴ)ᵀ = Pᵀ := by
      have hP' : (U * Uᴴ) * P = P := by rwa [Matrix.mul_assoc]
      simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hP'
    have hQc : (U * Uᴴ)ᵀ * matConj Q = matConj Q := by
      have hconj : (U * Uᴴ)ᵀ = matConj (U * Uᴴ) := by
        ext r₁ r₂
        simp [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.transpose_apply, mul_comm]
      rw [hconj]
      have hmap : matConj (U * Uᴴ) * matConj Q = matConj ((U * Uᴴ) * Q) := by
        ext r m
        simp [Matrix.map_apply, Matrix.mul_apply]
      rw [hmap, Matrix.mul_assoc, hQ]
    rw [hmid]
    have htr : ((U * Uᴴ) * Sx * (U * Uᴴ))ᵀ = (U * Uᴴ)ᵀ * Sxᵀ * (U * Uᴴ)ᵀ := by
      rw [Matrix.transpose_mul ((U * Uᴴ) * Sx) (U * Uᴴ),
        Matrix.transpose_mul (U * Uᴴ) Sx, Matrix.mul_assoc]
    rw [htr]
    calc Pᵀ * ((U * Uᴴ)ᵀ * Sxᵀ * (U * Uᴴ)ᵀ) * matConj Q
        = (Pᵀ * (U * Uᴴ)ᵀ) * Sxᵀ * ((U * Uᴴ)ᵀ * matConj Q) := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * Sxᵀ * matConj Q := by rw [hPT, hQc]
  rw [subspace_conj_scenarioIIFIM_eq]
  have h11 : fimBlock11 L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β (Uᴴ * Sx * U) =
      fimBlock11 L Ar dAr At dAt β Sx := by
    rw [fimBlock11_def, fimBlock11_def]
    dsimp only
    have e1 := b_sandwich_eq β (hproj At At hAt hAt)
    have e2 := b_sandwich_eq β (hproj At dAt hAt hdAt)
    have e3 := b_sandwich_eq β (hproj dAt At hdAt hAt)
    have e4 := b_sandwich_eq β (hproj dAt dAt hdAt hdAt)
    simp only [Matrix.mul_assoc] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4]
  have h12 : fimBlock12 L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β (Uᴴ * Sx * U) =
      fimBlock12 L Ar dAr At dAt β Sx := by
    rw [fimBlock12_def, fimBlock12_def]
    dsimp only
    have e1 := b_left_eq β (hproj At At hAt hAt)
    have e3 := b_left_eq β (hproj dAt At hdAt hAt)
    simp only [Matrix.mul_assoc] at e1 e3 ⊢
    rw [e1, e3]
  have h22 : fimBlock22 L Ar (Uᴴ * At) (Uᴴ * Sx * U) = fimBlock22 L Ar At Sx := by
    rw [fimBlock22_def, fimBlock22_def, hproj At At hAt hAt]
  rw [scenarioIIFIM_def, scenarioIIFIM_def]
  dsimp only
  rw [h11, h12, h22]

/-- Exact preservation of the Scenario II scalar CRB `CRB₂(S_x)` under subspace projection
`S_x ↦ U * (Uᴴ * S_x * U) * Uᴴ` whenever `U * (Uᴴ * At) = At` and `U * (Uᴴ * dAt) = dAt`. -/
theorem subspace_proj_scenarioIICRB_eq {Nt Nr M J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] (σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ)
    (U : Matrix Nt J ℂ) (Sx : Matrix Nt Nt ℂ)
    (hAt : U * (Uᴴ * At) = At) (hdAt : U * (Uᴴ * dAt) = dAt) :
    scenarioIICRB σrSq L Ar dAr At dAt β (U * (Uᴴ * Sx * U) * Uᴴ) =
      scenarioIICRB σrSq L Ar dAr At dAt β Sx := by
  rw [scenarioIICRB_def, scenarioIICRB_def,
    subspace_proj_scenarioIIFIM_eq σrSq L Ar dAr At dAt β U Sx hAt hdAt]

/-- Reduced-dimension feasibility equivalence: for `U : Matrix Nt J ℂ` with `Uᴴ * U = 1`,
`U * S_bar * Uᴴ` belongs to `p21Feasible` iff `S_bar` belongs to the projected `J × J`
`p21Feasible` set. -/
theorem subspace_conj_mem_p21Feasible_iff {Nt Nr M K J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) (h : K → Nt → ℂ) (P Γ σrSq : ℝ) (L : ℕ)
    (Ar dAr : Matrix Nr M ℂ) (At dAt : Matrix Nt M ℂ) (β : M → ℂ) (S_bar : Matrix J J ℂ) :
    U * S_bar * Uᴴ ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ↔
      S_bar ∈ p21Feasible (fun k ↦ Uᴴ *ᵥ h k) P Γ σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β := by
  have hpsd_iff : (U * S_bar * Uᴴ).PosSemidef ↔ S_bar.PosSemidef := by
    refine ⟨fun hpsd ↦ ?_, fun hpsd ↦ by simpa using hpsd.conjTranspose_mul_mul_same Uᴴ⟩
    have h1 := hpsd.conjTranspose_mul_mul_same U
    rwa [show Uᴴ * (U * S_bar * Uᴴ) * U = (Uᴴ * U) * S_bar * (Uᴴ * U) by
      simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one] at h1
  simp only [mem_p21Feasible_iff, mem_powBudgetSet_iff, hpsd_iff, subspace_conj_trace_re_eq hU,
    subspace_conj_scenarioIIFIM_eq, subspace_conj_chanQuad_eq]

/-- Subspace projection feasibility and CRB preservation: if `U` has orthonormal columns spanning
`At`, `dAt`, and every `h k`, projecting any `Sx ∈ p21Feasible` yields feasible reduced
`Uᴴ * Sx * U` and full `U * (Uᴴ * Sx * U) * Uᴴ` covariances with identical `scenarioIICRB`. -/
theorem subspace_proj_mem_p21Feasible {Nt Nr M K J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    (hAt : U * (Uᴴ * At) = At) (hdAt : U * (Uᴴ * dAt) = dAt)
    (hh : ∀ k : K, U *ᵥ (Uᴴ *ᵥ h k) = h k)
    {Sx : Matrix Nt Nt ℂ} (hSx : Sx ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β) :
    Uᴴ * Sx * U ∈ p21Feasible (fun k ↦ Uᴴ *ᵥ h k) P Γ σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β ∧
      U * (Uᴴ * Sx * U) * Uᴴ ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ∧
      scenarioIICRB σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β (Uᴴ * Sx * U) =
        scenarioIICRB σrSq L Ar dAr At dAt β Sx ∧
      scenarioIICRB σrSq L Ar dAr At dAt β (U * (Uᴴ * Sx * U) * Uᴴ) =
        scenarioIICRB σrSq L Ar dAr At dAt β Sx := by
  obtain ⟨hpow, hfim, hrate⟩ := mem_p21Feasible_iff.mp hSx
  obtain ⟨hpsd, htr⟩ := mem_powBudgetSet_iff.mp hpow
  have hproj_full : U * (Uᴴ * Sx * U) * Uᴴ ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β :=
    mem_p21Feasible_iff.mpr ⟨mem_powBudgetSet_iff.mpr
      ⟨subspace_proj_posSemidef U hpsd, (subspace_proj_trace_re_le hU hpsd).trans htr⟩,
      by rwa [subspace_proj_scenarioIIFIM_eq σrSq L Ar dAr At dAt β U Sx hAt hdAt],
      fun k ↦ by rw [subspace_proj_chanQuad_eq U h Sx (hh k)]; exact hrate k⟩
  have hcrb_full := subspace_proj_scenarioIICRB_eq σrSq L Ar dAr At dAt β U Sx hAt hdAt
  refine ⟨(subspace_conj_mem_p21Feasible_iff hU h P Γ σrSq L Ar dAr At dAt β (Uᴴ * Sx * U)).mp
    hproj_full, hproj_full, ?_, hcrb_full⟩
  rw [scenarioIICRB_def, ← subspace_conj_scenarioIIFIM_eq, ← scenarioIICRB_def, hcrb_full]

/-- Reduced-dimension global optimality equivalence: when `U` has orthonormal columns spanning
`At`, `dAt`, and every `h k`, `S_bar` is feasible and globally minimizes `scenarioIICRB` on the
reduced `J × J` `p21Feasible` set iff `U * S_bar * Uᴴ` is feasible and globally minimizes
`scenarioIICRB` on the full `N_t × N_t` `p21Feasible` set. -/
theorem remark3_isMinOn_p21_iff {Nt Nr M K J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    (hAt : U * (Uᴴ * At) = At) (hdAt : U * (Uᴴ * dAt) = dAt)
    (hh : ∀ k : K, U *ᵥ (Uᴴ *ᵥ h k) = h k) (S_bar : Matrix J J ℂ) :
    (S_bar ∈ p21Feasible (fun k ↦ Uᴴ *ᵥ h k) P Γ σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β ∧
      IsMinOn (scenarioIICRB σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β)
        (p21Feasible (fun k ↦ Uᴴ *ᵥ h k) P Γ σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β) S_bar) ↔
      (U * S_bar * Uᴴ ∈ p21Feasible h P Γ σrSq L Ar dAr At dAt β ∧
        IsMinOn (scenarioIICRB σrSq L Ar dAr At dAt β)
          (p21Feasible h P Γ σrSq L Ar dAr At dAt β) (U * S_bar * Uᴴ)) := by
  have hcrb : ∀ T : Matrix J J ℂ, scenarioIICRB σrSq L Ar dAr At dAt β (U * T * Uᴴ) =
      scenarioIICRB σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β T := fun T ↦ by
    rw [scenarioIICRB_def, scenarioIICRB_def, subspace_conj_scenarioIIFIM_eq]
  rw [subspace_conj_mem_p21Feasible_iff hU]
  refine and_congr_right fun _ ↦ ⟨fun hmin Sx hSx ↦ ?_, fun hmin T hT ↦ ?_⟩
  · obtain ⟨hred, -, hcrb_eq, -⟩ := subspace_proj_mem_p21Feasible hU hAt hdAt hh hSx
    change scenarioIICRB σrSq L Ar dAr At dAt β (U * S_bar * Uᴴ) ≤
      scenarioIICRB σrSq L Ar dAr At dAt β Sx
    rw [hcrb S_bar, ← hcrb_eq]
    exact hmin hred
  · have hT_full :=
      (subspace_conj_mem_p21Feasible_iff hU h P Γ σrSq L Ar dAr At dAt β T).mpr hT
    have hle : scenarioIICRB σrSq L Ar dAr At dAt β (U * S_bar * Uᴴ) ≤
        scenarioIICRB σrSq L Ar dAr At dAt β (U * T * Uᴴ) := hmin hT_full
    rwa [hcrb S_bar, hcrb T] at hle

/-- Optimal value equality between the reduced `J × J` and full `N_t × N_t` `p21Feasible` problems
when `U` has orthonormal columns spanning `At`, `dAt`, and every `h k`. -/
theorem remark3_sInf_p21_eq {Nt Nr M K J : Type*} [Fintype Nt] [Fintype Nr]
    [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]
    {U : Matrix Nt J ℂ} (hU : Uᴴ * U = 1) {h : K → Nt → ℂ} {P Γ σrSq : ℝ} {L : ℕ}
    {Ar dAr : Matrix Nr M ℂ} {At dAt : Matrix Nt M ℂ} {β : M → ℂ}
    (hAt : U * (Uᴴ * At) = At) (hdAt : U * (Uᴴ * dAt) = dAt)
    (hh : ∀ k : K, U *ᵥ (Uᴴ *ᵥ h k) = h k) :
    sInf (scenarioIICRB σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β ''
        p21Feasible (fun k ↦ Uᴴ *ᵥ h k) P Γ σrSq L Ar dAr (Uᴴ * At) (Uᴴ * dAt) β) =
      sInf (scenarioIICRB σrSq L Ar dAr At dAt β ''
        p21Feasible h P Γ σrSq L Ar dAr At dAt β) := by
  congr 1; ext y; constructor
  · rintro ⟨S_bar, hS_bar, rfl⟩
    refine ⟨U * S_bar * Uᴴ,
      (subspace_conj_mem_p21Feasible_iff hU h P Γ σrSq L Ar dAr At dAt β S_bar).mpr hS_bar, ?_⟩
    rw [scenarioIICRB_def, scenarioIICRB_def, subspace_conj_scenarioIIFIM_eq]
  · rintro ⟨Sx, hSx, rfl⟩
    obtain ⟨hred, -, hcrb_eq, -⟩ := subspace_proj_mem_p21Feasible hU hAt hdAt hh hSx
    exact ⟨Uᴴ * Sx * U, hred, hcrb_eq⟩

/-- Concrete `Fin 2` counterexample to the transposed conjugation order `U^H \bar{S}_x U`: even when
`J = N_t = 2` so `U^H \bar{S}_x U` is dimensionally well-typed, with unitary `U` whose first
column spans `h 0`, `U \bar{S}_x U^H` recovers `h_0^H S_x h_0 = 1` whereas `U^H \bar{S}_x U`
produces `0`. -/
theorem remark3_conj_erratum_fin_two :
    let r : ℝ := (Real.sqrt 2)⁻¹
    let c : ℂ := (r : ℂ)
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -c else c
    let h : Fin 1 → Fin 2 → ℂ := fun _ _ ↦ c
    let S_bar : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 0
    Uᴴ * U = 1 ∧ U *ᵥ (Uᴴ *ᵥ h 0) = h 0 ∧
      chanQuad h (U * S_bar * Uᴴ) 0 = 1 ∧ chanQuad h (Uᴴ * S_bar * U) 0 = 0 := by
  intro r c U h S_bar
  have hr_sq : r * r = (1 / 2 : ℝ) := by
    dsimp only [r]; rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcc : (starRingEnd ℂ) c * c = (1 / 2 : ℂ) := by
    dsimp only [c]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, hr_sq]; norm_num
  have hcc' : c * c = (1 / 2 : ℂ) := by
    dsimp only [c]; rw [← Complex.ofReal_mul, hr_sq]; norm_num
  have hU_ortho : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      linear_combination (2 : ℂ) * hcc
  have hUh : Uᴴ *ᵥ h 0 = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by
    ext i; fin_cases i <;>
      simp [U, h, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    linear_combination (2 : ℂ) * hcc
  have hPUh : U *ᵥ (Uᴴ *ᵥ h 0) = h 0 := by
    rw [hUh]; ext i; fin_cases i <;> simp [U, h, Matrix.mulVec, dotProduct]
  have hgood : chanQuad h (U * S_bar * Uᴴ) 0 = 1 := by
    rw [← subspace_conj_chanQuad_eq U h S_bar 0, chanQuad_def, hUh]
    simp [S_bar, Matrix.mulVec, dotProduct]
  have hbad : chanQuad h (Uᴴ * S_bar * U) 0 = 0 := by
    rw [chanQuad_def]
    have hUh_right : U *ᵥ h 0 = fun i : Fin 2 ↦ if i = 0 then 0 else 1 := by
      ext i; fin_cases i <;> simp [U, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      linear_combination (2 : ℂ) * hcc'
    have hdot : star (h 0) ⬝ᵥ (Uᴴ * S_bar * U) *ᵥ h 0 = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUh_right]
      have h2 : S_bar *ᵥ (fun i : Fin 2 ↦ if i = 0 then (0 : ℂ) else 1) = 0 := by
        ext i; fin_cases i <;> simp [S_bar, Matrix.mulVec, dotProduct]
      rw [h2, Matrix.mulVec_zero, dotProduct_zero]
    rw [hdot, Complex.zero_re]
  exact ⟨hU_ortho, hPUh, hgood, hbad⟩

end SubspaceReduction

/-! ### Concrete Rank-Deficient Scenario II Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete intended-domain Scenario II witness (`Nt = Fin 3`, `Nr = Fin 2`, `M = Fin 1`,
`K = Fin 2`) exhibiting a rank-deficient positive-semidefinite transmit covariance `Sx`
(`¬ Sx.PosDef`) whose Fisher information matrix `scenarioIIFIM` is positive definite, inhabiting
`crbMinFeasible`, `p21Feasible`, `p23Feasible`, and `crRegion`, and admitting an optimal primal
solution via `exists_primalOptimal_p21`. -/
theorem scenarioII_nonvacuity_witness :
    ∃ (h : Fin 2 → Fin 3 → ℂ) (Ar dAr : Matrix (Fin 2) (Fin 1) ℂ)
      (At dAt : Matrix (Fin 3) (Fin 1) ℂ) (β : Fin 1 → ℂ) (Sx : Matrix (Fin 3) (Fin 3) ℂ),
      Sx.PosSemidef ∧ ¬ Sx.PosDef ∧
      (scenarioIIFIM 2 1 Ar dAr At dAt β Sx).PosDef ∧
      Sx ∈ crbMinFeasible h 1 3 (1 / 2) (p21Domain 2 1 Ar dAr At dAt β) ∧
      Sx ∈ p21Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β ∧
      (Sx, fun i ↦ (scenarioIIFIM 2 1 Ar dAr At dAt β Sx)⁻¹ i i) ∈
        p23Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β ∧
      (multicastRate h 1 Sx, scenarioIICRB 2 1 Ar dAr At dAt β Sx) ∈
        crRegion h 1 3 (p21Domain 2 1 Ar dAr At dAt β) (scenarioIICRB 2 1 Ar dAr At dAt β) ∧
      ∃ SxOpt ∈ p21Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β,
        IsMinOn (scenarioIICRB 2 1 Ar dAr At dAt β)
          (p21Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β) SxOpt := by
  let h : Fin 2 → Fin 3 → ℂ := fun k t ↦ if t.val = k.val then 1 else 0
  let Ar : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun r _ ↦ if r = 0 then 1 else 0
  let dAr : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun r _ ↦ if r = 1 then 1 else 0
  let At : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun t _ ↦ if t = 0 then 1 else 0
  let dAt : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun t _ ↦ if t = 1 then 1 else 0
  let β : Fin 1 → ℂ := fun _ ↦ 1
  let Sx : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun t : Fin 3 ↦ if t = 2 then 0 else 1
  have hSx_psd : Sx.PosSemidef :=
    Matrix.PosSemidef.diagonal fun t ↦ by fin_cases t <;> simp
  have hSx_not_pd : ¬ Sx.PosDef := fun hpd ↦ by
    let e₂ : Fin 3 → ℂ := fun t ↦ if t = 2 then 1 else 0
    have he₂ : e₂ ≠ 0 := fun h0 ↦ by simpa [e₂] using congrFun h0 (2 : Fin 3)
    have hpos := (RCLike.pos_iff.mp (hpd.dotProduct_mulVec_pos he₂)).1
    simp [Sx, e₂, dotProduct, Matrix.mulVec] at hpos
  have hFIM_eq : scenarioIIFIM 2 1 Ar dAr At dAt β Sx =
      Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (2 : ℝ))
        (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))) := by
    ext (i | i | i) (j | j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [scenarioIIFIM_def, fimBlock11_def, fimBlock12_def, fimBlock22_def, Ar, dAr, At, dAt,
        β, Sx, Matrix.mul_apply, Matrix.hadamard_apply, Matrix.map_apply, Function.swap]
    norm_num
  have hFIM_pd : (scenarioIIFIM 2 1 Ar dAr At dAt β Sx).PosDef := by
    rw [hFIM_eq]
    exact Matrix.PosDef.diagonal fun p ↦ by rcases p with i | i | i <;> simp
  have hSx_pow : Sx ∈ powBudgetSet (Fin 3) 3 :=
    mem_powBudgetSet_iff.mpr ⟨hSx_psd, by simp [Sx, Fin.sum_univ_three]; norm_num⟩
  have hΓ_lt : rateToSNRThreshold 1 (1 / 2) < 1 := by
    rw [rateToSNRThreshold_def]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2 : ℝ)]
  have hquad : ∀ k : Fin 2, rateToSNRThreshold 1 (1 / 2) ≤ chanQuad h Sx k := fun k ↦ by
    have hk1 : chanQuad h Sx k = 1 := by
      fin_cases k <;> simp [chanQuad_def, h, Sx, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    exact hk1 ▸ hΓ_lt.le
  have hp21 : Sx ∈ p21Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β :=
    ⟨hSx_pow, hFIM_pd, hquad⟩
  have hcrb : Sx ∈ crbMinFeasible h 1 3 (1 / 2) (p21Domain 2 1 Ar dAr At dAt β) := by
    rw [crbMinFeasible_eq_crbMinRefFeasible h zero_lt_one 3 (1 / 2),
      crbMinRefFeasible_p21Domain_eq_p21Feasible]
    exact hp21
  have hp23 : (Sx, fun i ↦ (scenarioIIFIM 2 1 Ar dAr At dAt β Sx)⁻¹ i i) ∈
      p23Feasible h 3 (rateToSNRThreshold 1 (1 / 2)) 2 1 Ar dAr At dAt β := by
    rw [← p22Feasible_eq_p23Feasible]
    exact ⟨hSx_pow, hFIM_pd, hquad, fun _ ↦ le_rfl⟩
  have hreg : (multicastRate h 1 Sx, scenarioIICRB 2 1 Ar dAr At dAt β Sx) ∈
      crRegion h 1 3 (p21Domain 2 1 Ar dAr At dAt β) (scenarioIICRB 2 1 Ar dAr At dAt β) :=
    mem_crRegion_iff.mpr ⟨Sx, hFIM_pd, hSx_pow, le_rfl, le_rfl⟩
  exact ⟨h, Ar, dAr, At, dAt, β, Sx, hSx_psd, hSx_not_pd, hFIM_pd, hcrb, hp21, hp23, hreg,
    exists_primalOptimal_p21 ⟨Sx, hp21⟩⟩

end NonVacuityWitness

end Papers.arxiv_2307_11337
