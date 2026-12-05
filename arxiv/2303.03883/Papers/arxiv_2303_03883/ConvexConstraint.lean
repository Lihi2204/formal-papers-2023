module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import Papers.arxiv_2303_03883.Defs
public import Papers.arxiv_2303_03883.SemidefiniteRelaxation

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Incorporating Bures–Wasserstein Distance as a Convex Constraint

This module formalizes Section II Algorithm 3 (`bare_jrnl.tex`,
lines 141–152 and 274–290) of Shravan Mohan, *"A note on the Bures-Wasserstein metric"*
(`arXiv:2303.03883v1`), covering the lifted linear matrix inequality (LMI) representation of
Bures–Wasserstein metric balls, convexity of Bures–Wasserstein balls and squared-distance
functionals, and multi-anchor Bures–Wasserstein constrained convex programs. The minimum Frobenius
norm problem over a Bures–Wasserstein ball (lines 291–295 and Table 1 Row 3) is formalized in
`Papers.arxiv_2303_03883.MinFrobeniusBall`.

## Main declarations

- **Bures–Wasserstein balls and lifted LMI representations**:
  `Papers.arxiv_2303_03883.buresPosDefBall`,
  `Papers.arxiv_2303_03883.buresPosDefBall_def`,
  `Papers.arxiv_2303_03883.mem_buresPosDefBall_iff`,
  `Papers.arxiv_2303_03883.buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.buresPosSemidefBall_def`,
  `Papers.arxiv_2303_03883.mem_buresPosSemidefBall_iff`,
  `Papers.arxiv_2303_03883.buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresLiftedConstraintSet_def`,
  `Papers.arxiv_2303_03883.mem_buresLiftedConstraintSet_iff`,
  `Papers.arxiv_2303_03883.buresPosSemidefLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresPosSemidefLiftedConstraintSet_def`,
  `Papers.arxiv_2303_03883.mem_buresPosSemidefLiftedConstraintSet_iff`,
  `Papers.arxiv_2303_03883.convex_buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.convex_buresPosSemidefLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_le_sq_of_mem_buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_le_sq_of_mem_buresPosSemidefLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.mem_buresPosDefBall_iff_exists_lifted`,
  `Papers.arxiv_2303_03883.mem_buresPosSemidefBall_iff_exists_lifted`,
  `Papers.arxiv_2303_03883.fst_image_buresLiftedConstraintSet_eq`,
  `Papers.arxiv_2303_03883.fst_image_buresPosSemidefLiftedConstraintSet_eq`,
  `Papers.arxiv_2303_03883.convex_buresPosDefBall`,
  `Papers.arxiv_2303_03883.convex_buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.convexOn_buresWassersteinSq_right`.
- **Multi-anchor Algorithm 3 convex program and shared-`K` discrepancy**:
  `Papers.arxiv_2303_03883.buresMultiAnchorSet`,
  `Papers.arxiv_2303_03883.buresMultiAnchorSet_def`,
  `Papers.arxiv_2303_03883.mem_buresMultiAnchorSet_iff`,
  `Papers.arxiv_2303_03883.buresMultiLiftedSet`,
  `Papers.arxiv_2303_03883.buresMultiLiftedSet_def`,
  `Papers.arxiv_2303_03883.mem_buresMultiLiftedSet_iff`,
  `Papers.arxiv_2303_03883.buresSharedAuxLiftedSet`,
  `Papers.arxiv_2303_03883.buresSharedAuxLiftedSet_def`,
  `Papers.arxiv_2303_03883.mem_buresSharedAuxLiftedSet_iff`,
  `Papers.arxiv_2303_03883.convex_buresMultiLiftedSet`,
  `Papers.arxiv_2303_03883.convex_buresMultiAnchorSet`,
  `Papers.arxiv_2303_03883.fst_image_buresMultiLiftedSet_eq`,
  `Papers.arxiv_2303_03883.fst_image_buresSharedAuxLiftedSet_subset`,
  `Papers.arxiv_2303_03883.isMinOn_multi_buresConstraint_iff_lifted`,
  `Papers.arxiv_2303_03883.shared_aux_multi_bures_strict_subset_fin_two`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`), lines 274–290,
  eqs. (276)–(289) (Bures–Wasserstein ball and lifted LMI constraint equivalence):
  `Papers.arxiv_2303_03883.buresPosDefBall`,
  `Papers.arxiv_2303_03883.buresPosSemidefBall`,
  `Papers.arxiv_2303_03883.buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresPosSemidefLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.convex_buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_le_sq_of_mem_buresLiftedConstraintSet`,
  `Papers.arxiv_2303_03883.fst_image_buresLiftedConstraintSet_eq`,
  `Papers.arxiv_2303_03883.convex_buresPosDefBall`,
  `Papers.arxiv_2303_03883.convexOn_buresWassersteinSq_right`.
- `bare_jrnl.tex` (`arXiv:2303.03883v1`), lines 141–152,
  Figure 1 Item 3 (multi-anchor convex program with Bures–Wasserstein distance constraints):
  `Papers.arxiv_2303_03883.buresMultiAnchorSet`,
  `Papers.arxiv_2303_03883.buresMultiLiftedSet`,
  `Papers.arxiv_2303_03883.fst_image_buresMultiLiftedSet_eq`,
  `Papers.arxiv_2303_03883.isMinOn_multi_buresConstraint_iff_lifted`.

## Formalization Notes

- **Figure 1, Item 3 (`arXiv:2303.03883v1`, lines 146–150)**: In the multi-anchor convex program,
  line 150 omits the index subscript on $\mathrm{Tr}(A)$ (intended $\mathrm{Tr}(A_i)$, with
  $d_{A_i}$ denoting the squared-distance budget matching $\rho^2(A, X) \le 10$ in Table 1 row 3),
  and lines 147–150 use a single auxiliary matrix $K$ across all constraints $i$ rather than an
  indexed family $(K_i)_i$ (cf. Figure 1 Item 2, lines 134–138). Sharing a single $K$ across two
  non-commuting positive-definite anchors is strictly more restrictive than imposing the individual
  Bures–Wasserstein constraints
  (`Papers.arxiv_2303_03883.shared_aux_multi_bures_strict_subset_fin_two`); the exact
  indexed-family formulation is established in
  `Papers.arxiv_2303_03883.fst_image_buresMultiLiftedSet_eq` and
  `Papers.arxiv_2303_03883.isMinOn_multi_buresConstraint_iff_lifted`.
- **Minor notation typo in eq. (289) (`arXiv:2303.03883v1`, line 289)**: The intermediate display
  writes $\min_{X, K \in O(n)} (\mathrm{Tr}(A) + \mathrm{Tr}(X) - 2\,\mathrm{Tr}(\sqrt{A} K))$ in
  place of minimizing over $K$ satisfying the block LMI $\bigl[\begin{smallmatrix} X & K^\top \\
  K & I \end{smallmatrix}\bigr] \succeq 0$ for fixed $X$ (from eqs. (96)–(100)); the intended lower
  bound is formalized in
  `Papers.arxiv_2303_03883.buresWassersteinSq_le_sq_of_mem_buresLiftedConstraintSet`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix
open scoped InnerProductSpace MatrixOrder

/-! ### Private Matrix Square-Root and Norm Helpers -/

section Helpers

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma smul_add_smul_mem_scaledContractionBlockSet {X Y KX KY : Matrix n n ℝ} {a b : ℝ}
    (hKX : KX ∈ scaledContractionBlockSet X) (hKY : KY ∈ scaledContractionBlockSet Y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • KX + b • KY ∈ scaledContractionBlockSet (a • X + b • Y) := by
  rw [mem_scaledContractionBlockSet_iff] at hKX hKY ⊢
  have hcomb :
      fromBlocks (a • X + b • Y) (a • KX + b • KY)ᵀ (a • KX + b • KY) (1 : Matrix n n ℝ) =
        a • fromBlocks X KXᵀ KX (1 : Matrix n n ℝ) +
          b • fromBlocks Y KYᵀ KY (1 : Matrix n n ℝ) := by
    rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, transpose_add, transpose_smul,
      transpose_smul, ← add_smul, hab, one_smul]
  rw [hcomb]; exact (hKX.smul ha).add (hKY.smul hb)

private lemma cfc_sqrt_conj_orthogonal {X Q : Matrix n n ℝ} (hX : X.PosSemidef)
    (hQ : Qᵀ * Q = 1) : CFC.sqrt (Q * X * Qᵀ) = Q * CFC.sqrt X * Qᵀ := by
  have hS_psd : (Q * CFC.sqrt X * Qᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).mul_mul_conjTranspose_same Q
  refine CFC.sqrt_unique ?_ hS_psd.nonneg
  calc (Q * CFC.sqrt X * Qᵀ) * (Q * CFC.sqrt X * Qᵀ)
      = Q * (CFC.sqrt X * (Qᵀ * Q) * CFC.sqrt X) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * X * Qᵀ := by rw [hQ, Matrix.mul_one, CFC.sqrt_mul_sqrt_self X hX.nonneg]

private lemma posDef_conj_orthogonal_of_posDef {X Q : Matrix n n ℝ} (hX : X.PosDef)
    (hQ : Qᵀ * Q = 1) : (Q * X * Qᵀ).PosDef := by
  have hinj : Function.Injective Q.vecMul := fun u v huv ↦ by
    have h1 := congrArg (fun w ↦ w ᵥ* Qᵀ) huv; dsimp only at h1
    simpa only [vecMul_vecMul, mul_eq_one_comm.mp hQ, vecMul_one] using h1
  simpa only [conjTranspose_eq_transpose_of_trivial] using hX.mul_mul_conjTranspose_same hinj

private lemma sqrt_diagonal_fin_two_aux {a b r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hra : r * r = a) (hsb : s * s = b) :
    CFC.sqrt (diagonal (![a, b] : Fin 2 → ℝ)) = diagonal (![r, s] : Fin 2 → ℝ) := by
  have hpsd_ab : (diagonal (![a, b] : Fin 2 → ℝ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [← hra, ← hsb, mul_self_nonneg]
  have hpsd_rs : (diagonal (![r, s] : Fin 2 → ℝ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [hr, hs]
  rw [CFC.sqrt_eq_iff _ _ hpsd_ab.nonneg hpsd_rs.nonneg, diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hra, hsb]

end Helpers

/-! ### 1. Bures–Wasserstein Balls and Lifted LMI Constraint Representations -/

section BuresBallAndLiftedSet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive-definite Bures–Wasserstein ball `{X | X.PosDef ∧ buresWassersteinDist A X ≤ d}`
centered at `A` with radius `d`. -/
def buresPosDefBall (A : Matrix n n ℝ) (d : ℝ) : Set (Matrix n n ℝ) :=
  {X | X.PosDef ∧ buresWassersteinDist A X ≤ d}

/-- Definitional expansion of `buresPosDefBall`. -/
theorem buresPosDefBall_def (A : Matrix n n ℝ) (d : ℝ) :
    buresPosDefBall A d = {X | X.PosDef ∧ buresWassersteinDist A X ≤ d} := rfl

@[simp, grind =]
theorem mem_buresPosDefBall_iff {A X : Matrix n n ℝ} {d : ℝ} :
    X ∈ buresPosDefBall A d ↔ X.PosDef ∧ buresWassersteinDist A X ≤ d := Iff.rfl

/-- The positive-semidefinite Bures–Wasserstein ball
`{X | X.PosSemidef ∧ buresWassersteinDist A X ≤ d}` centered at `A` with radius `d`. -/
def buresPosSemidefBall (A : Matrix n n ℝ) (d : ℝ) : Set (Matrix n n ℝ) :=
  {X | X.PosSemidef ∧ buresWassersteinDist A X ≤ d}

/-- Definitional expansion of `buresPosSemidefBall`. -/
theorem buresPosSemidefBall_def (A : Matrix n n ℝ) (d : ℝ) :
    buresPosSemidefBall A d = {X | X.PosSemidef ∧ buresWassersteinDist A X ≤ d} := rfl

@[simp, grind =]
theorem mem_buresPosSemidefBall_iff {A X : Matrix n n ℝ} {d : ℝ} :
    X ∈ buresPosSemidefBall A d ↔ X.PosSemidef ∧ buresWassersteinDist A X ≤ d := Iff.rfl

/-- The positive-definite lifted LMI constraint set consisting of pairs `(X, K)` with `X.PosDef`,
`K ∈ scaledContractionBlockSet X`, and `A.trace + X.trace - 2 * (CFC.sqrt A * K).trace ≤ d ^ 2`. -/
def buresLiftedConstraintSet (A : Matrix n n ℝ) (d : ℝ) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  {p | p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
    A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2}

/-- Definitional expansion of `buresLiftedConstraintSet`. -/
theorem buresLiftedConstraintSet_def (A : Matrix n n ℝ) (d : ℝ) :
    buresLiftedConstraintSet A d =
      {p | p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2} := rfl

@[simp, grind =]
theorem mem_buresLiftedConstraintSet_iff {A : Matrix n n ℝ} {d : ℝ}
    {p : Matrix n n ℝ × Matrix n n ℝ} :
    p ∈ buresLiftedConstraintSet A d ↔
      p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2 := Iff.rfl

/-- The positive-semidefinite lifted LMI constraint set consisting of pairs `(X, K)` with
`X.PosSemidef`, `K ∈ scaledContractionBlockSet X`, and
`A.trace + X.trace - 2 * (CFC.sqrt A * K).trace ≤ d ^ 2`. -/
def buresPosSemidefLiftedConstraintSet (A : Matrix n n ℝ) (d : ℝ) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  {p | p.1.PosSemidef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
    A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2}

/-- Definitional expansion of `buresPosSemidefLiftedConstraintSet`. -/
theorem buresPosSemidefLiftedConstraintSet_def (A : Matrix n n ℝ) (d : ℝ) :
    buresPosSemidefLiftedConstraintSet A d =
      {p | p.1.PosSemidef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2} := rfl

@[simp, grind =]
theorem mem_buresPosSemidefLiftedConstraintSet_iff {A : Matrix n n ℝ} {d : ℝ}
    {p : Matrix n n ℝ × Matrix n n ℝ} :
    p ∈ buresPosSemidefLiftedConstraintSet A d ↔
      p.1.PosSemidef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace ≤ d ^ 2 := Iff.rfl

/-- **Convexity of the positive-semidefinite lifted Bures–Wasserstein constraint set**. -/
theorem convex_buresPosSemidefLiftedConstraintSet (A : Matrix n n ℝ) (d : ℝ) :
    Convex ℝ (buresPosSemidefLiftedConstraintSet A d) := by
  intro p hp q hq a b ha hb hab
  rw [mem_buresPosSemidefLiftedConstraintSet_iff] at hp hq ⊢
  rcases hp with ⟨_, hp_blk, hp_tr⟩; rcases hq with ⟨_, hq_blk, hq_tr⟩
  have hblk : a • p.2 + b • q.2 ∈ scaledContractionBlockSet (a • p.1 + b • q.1) :=
    smul_add_smul_mem_scaledContractionBlockSet hp_blk hq_blk ha hb hab
  refine ⟨posSemidef_of_mem_scaledContractionBlockSet hblk, hblk, ?_⟩
  set u : ℝ := A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace
  set v : ℝ := A.trace + q.1.trace - 2 * (CFC.sqrt A * q.2).trace
  have hlin :
      A.trace + (a • p.1 + b • q.1).trace - 2 * (CFC.sqrt A * (a • p.2 + b • q.2)).trace =
        a * u + b * v := by
    rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
    have hA_comb : (a + b) * A.trace = A.trace := by rw [hab, one_mul]
    dsimp only [u, v]; linarith
  change A.trace + (a • p.1 + b • q.1).trace - 2 * (CFC.sqrt A * (a • p.2 + b • q.2)).trace ≤
    d ^ 2
  rw [hlin]
  calc a * u + b * v ≤ a * d ^ 2 + b * d ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp_tr ha) (mul_le_mul_of_nonneg_left hq_tr hb)
    _ = d ^ 2 := by rw [← add_mul, hab, one_mul]

/-- **Convexity of the positive-definite lifted Bures–Wasserstein constraint set**. -/
theorem convex_buresLiftedConstraintSet (A : Matrix n n ℝ) (d : ℝ) :
    Convex ℝ (buresLiftedConstraintSet A d) := by
  rw [convex_iff_forall_pos]; intro p hp q hq a b ha hb hab
  have hpsd := convex_buresPosSemidefLiftedConstraintSet A d
    ⟨hp.1.posSemidef, hp.2.1, hp.2.2⟩ ⟨hq.1.posSemidef, hq.2.1, hq.2.2⟩ ha.le hb.le hab
  exact ⟨(hp.1.smul ha).add (hq.1.smul hb), hpsd.2.1, hpsd.2.2⟩

/-- **Lifted SDP lower bound (PSD version)**: if `A` is positive semidefinite and
`(X, K) ∈ buresPosSemidefLiftedConstraintSet A d`, then
`buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace` and
`buresWassersteinSq A X ≤ d ^ 2`. -/
theorem buresWassersteinSq_le_sq_of_mem_buresPosSemidefLiftedConstraintSet
    {A X K : Matrix n n ℝ} {d : ℝ} (hA : A.PosSemidef)
    (hmem : (X, K) ∈ buresPosSemidefLiftedConstraintSet A d) :
    buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace ∧
      buresWassersteinSq A X ≤ d ^ 2 := by
  have hlb : buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace := by
    rw [buresWassersteinSq_eq_gaussianWassersteinSq]; exact bures_sdp_lower_bound hA hmem.2.1
  exact ⟨hlb, hlb.trans hmem.2.2⟩

/-- **Lifted SDP lower bound (`PosDef` version)**: if `A` is positive semidefinite and
`(X, K) ∈ buresLiftedConstraintSet A d`, then
`buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace` and
`buresWassersteinSq A X ≤ d ^ 2`. -/
theorem buresWassersteinSq_le_sq_of_mem_buresLiftedConstraintSet
    {A X K : Matrix n n ℝ} {d : ℝ} (hA : A.PosSemidef)
    (hmem : (X, K) ∈ buresLiftedConstraintSet A d) :
    buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace ∧
      buresWassersteinSq A X ≤ d ^ 2 :=
  buresWassersteinSq_le_sq_of_mem_buresPosSemidefLiftedConstraintSet hA
    ⟨hmem.1.posSemidef, hmem.2.1, hmem.2.2⟩

/-- **Exact lifted-set characterization of `buresPosSemidefBall`**: for positive-semidefinite `A`
and `0 ≤ d`, `X ∈ buresPosSemidefBall A d` if and only if there exists `K` with
`(X, K) ∈ buresPosSemidefLiftedConstraintSet A d`. -/
theorem mem_buresPosSemidefBall_iff_exists_lifted {A X : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    X ∈ buresPosSemidefBall A d ↔ ∃ K, (X, K) ∈ buresPosSemidefLiftedConstraintSet A d := by
  rw [mem_buresPosSemidefBall_iff]; constructor
  · rintro ⟨hX, hdist⟩
    have hsq : buresWassersteinSq A X ≤ d ^ 2 := by
      rw [← sq_buresWassersteinDist hA hX]
      exact pow_le_pow_left₀ (buresWassersteinDist_nonneg A X) hdist 2
    obtain ⟨K, hK, hK_eq⟩ := (isLeast_bures_sdp_gaussianWassersteinSq hA hX).1
    dsimp only at hK_eq; rw [← buresWassersteinSq_eq_gaussianWassersteinSq] at hK_eq
    exact ⟨K, hX, hK, hK_eq.le.trans hsq⟩
  · rintro ⟨K, hmem⟩
    refine ⟨hmem.1, ?_⟩
    rw [buresWassersteinDist_def]
    exact Real.sqrt_le_iff.mpr
      ⟨hd, (buresWassersteinSq_le_sq_of_mem_buresPosSemidefLiftedConstraintSet hA hmem).2⟩

/-- **Exact lifted-set characterization of `buresPosDefBall`**: for positive-semidefinite `A` and
`0 ≤ d`, `X ∈ buresPosDefBall A d` if and only if there exists `K` with
`(X, K) ∈ buresLiftedConstraintSet A d`. -/
theorem mem_buresPosDefBall_iff_exists_lifted {A X : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    X ∈ buresPosDefBall A d ↔ ∃ K, (X, K) ∈ buresLiftedConstraintSet A d := by
  rw [mem_buresPosDefBall_iff]; constructor
  · rintro ⟨hX, hdist⟩
    obtain ⟨K, _, hK, htr⟩ :=
      (mem_buresPosSemidefBall_iff_exists_lifted hA hd).mp ⟨hX.posSemidef, hdist⟩
    exact ⟨K, hX, hK, htr⟩
  · rintro ⟨K, hX, hK, htr⟩
    exact ⟨hX, ((mem_buresPosSemidefBall_iff_exists_lifted hA hd).mpr
      ⟨K, hX.posSemidef, hK, htr⟩).2⟩

/-- **First-coordinate projection of `buresPosDefBall`**: for positive-semidefinite `A` and
`0 ≤ d`, projecting `buresLiftedConstraintSet A d` onto the first coordinate recovers
`buresPosDefBall A d`. -/
theorem fst_image_buresLiftedConstraintSet_eq {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    Prod.fst '' buresLiftedConstraintSet A d = buresPosDefBall A d := by
  ext X; rw [mem_buresPosDefBall_iff_exists_lifted hA hd]
  exact ⟨fun ⟨⟨_, K⟩, h, rfl⟩ ↦ ⟨K, h⟩, fun ⟨K, h⟩ ↦ ⟨(X, K), h, rfl⟩⟩

/-- **First-coordinate projection of `buresPosSemidefBall`**: for positive-semidefinite `A` and
`0 ≤ d`, projecting `buresPosSemidefLiftedConstraintSet A d` onto the first coordinate recovers
`buresPosSemidefBall A d`. -/
theorem fst_image_buresPosSemidefLiftedConstraintSet_eq {A : Matrix n n ℝ} {d : ℝ}
    (hA : A.PosSemidef) (hd : 0 ≤ d) :
    Prod.fst '' buresPosSemidefLiftedConstraintSet A d = buresPosSemidefBall A d := by
  ext X; rw [mem_buresPosSemidefBall_iff_exists_lifted hA hd]
  exact ⟨fun ⟨⟨_, K⟩, h, rfl⟩ ↦ ⟨K, h⟩, fun ⟨K, h⟩ ↦ ⟨(X, K), h, rfl⟩⟩

/-- **Convexity of `buresPosDefBall`**: for positive-semidefinite `A` and any `d : ℝ`, the
positive-definite Bures–Wasserstein ball `buresPosDefBall A d` is convex. -/
theorem convex_buresPosDefBall {A : Matrix n n ℝ} (hA : A.PosSemidef) (d : ℝ) :
    Convex ℝ (buresPosDefBall A d) := by
  rcases lt_or_ge d 0 with hd | hd
  · convert convex_empty (𝕜 := ℝ) (E := Matrix n n ℝ); ext X
    simp only [mem_buresPosDefBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hle ↦ not_lt_of_ge ((buresWassersteinDist_nonneg A X).trans hle) hd
  · rw [← fst_image_buresLiftedConstraintSet_eq hA hd]
    exact (convex_buresLiftedConstraintSet A d).linear_image (LinearMap.fst ℝ _ _)

/-- **Convexity of `buresPosSemidefBall`**: for positive-semidefinite `A` and any `d : ℝ`, the
positive-semidefinite Bures–Wasserstein ball `buresPosSemidefBall A d` is convex. -/
theorem convex_buresPosSemidefBall {A : Matrix n n ℝ} (hA : A.PosSemidef) (d : ℝ) :
    Convex ℝ (buresPosSemidefBall A d) := by
  rcases lt_or_ge d 0 with hd | hd
  · convert convex_empty (𝕜 := ℝ) (E := Matrix n n ℝ); ext X
    simp only [mem_buresPosSemidefBall_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hle ↦ not_lt_of_ge ((buresWassersteinDist_nonneg A X).trans hle) hd
  · rw [← fst_image_buresPosSemidefLiftedConstraintSet_eq hA hd]
    exact (convex_buresPosSemidefLiftedConstraintSet A d).linear_image (LinearMap.fst ℝ _ _)

/-- **Convexity of `X ↦ buresWassersteinSq A X` on the positive-semidefinite cone**: for any
positive-semidefinite `A`, `buresWassersteinSq A` is convex on `{X : Matrix n n ℝ | X.PosSemidef}`.
-/
theorem convexOn_buresWassersteinSq_right {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    ConvexOn ℝ {X : Matrix n n ℝ | X.PosSemidef} (buresWassersteinSq A) := by
  refine ⟨fun X hX Y hY a b ha hb _ ↦ (hX.smul ha).add (hY.smul hb),
    fun X hX Y hY a b ha hb hab ↦ ?_⟩
  obtain ⟨KX, hKX, hKX_eq⟩ := (isLeast_bures_sdp_gaussianWassersteinSq hA hX).1
  obtain ⟨KY, hKY, hKY_eq⟩ := (isLeast_bures_sdp_gaussianWassersteinSq hA hY).1
  dsimp only at hKX_eq hKY_eq; rw [← buresWassersteinSq_eq_gaussianWassersteinSq] at hKX_eq hKY_eq
  have hcomb : a • KX + b • KY ∈ scaledContractionBlockSet (a • X + b • Y) :=
    smul_add_smul_mem_scaledContractionBlockSet hKX hKY ha hb hab
  have hlb : buresWassersteinSq A (a • X + b • Y) ≤
      A.trace + (a • X + b • Y).trace - 2 * (CFC.sqrt A * (a • KX + b • KY)).trace := by
    rw [buresWassersteinSq_eq_gaussianWassersteinSq]; exact bures_sdp_lower_bound hA hcomb
  have hlin :
      A.trace + (a • X + b • Y).trace - 2 * (CFC.sqrt A * (a • KX + b • KY)).trace =
        a * (A.trace + X.trace - 2 * (CFC.sqrt A * KX).trace) +
          b * (A.trace + Y.trace - 2 * (CFC.sqrt A * KY).trace) := by
    rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
    have hA_comb : (a + b) * A.trace = A.trace := by rw [hab, one_mul]
    linarith
  calc buresWassersteinSq A (a • X + b • Y)
      ≤ A.trace + (a • X + b • Y).trace - 2 * (CFC.sqrt A * (a • KX + b • KY)).trace := hlb
    _ = a * buresWassersteinSq A X + b * buresWassersteinSq A Y := by rw [hlin, ← hKX_eq, ← hKY_eq]
    _ = a • buresWassersteinSq A X + b • buresWassersteinSq A Y := rfl

end BuresBallAndLiftedSet

/-! ### 2. Multi-Anchor Algorithm 3 Convex Program and Shared-`K` Discrepancy -/

section MultiAnchorProgram

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Multi-anchor positive-definite Bures–Wasserstein feasible set
`{X ∈ C | X.PosDef ∧ ∀ i, buresWassersteinDist (A i) X ≤ d i}`. -/
def buresMultiAnchorSet (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) : Set (Matrix n n ℝ) :=
  {X | X ∈ C ∧ X.PosDef ∧ ∀ i, buresWassersteinDist (A i) X ≤ d i}

/-- Definitional expansion of `buresMultiAnchorSet`. -/
theorem buresMultiAnchorSet_def (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    buresMultiAnchorSet C A d =
      {X | X ∈ C ∧ X.PosDef ∧ ∀ i, buresWassersteinDist (A i) X ≤ d i} := rfl

@[simp, grind =]
theorem mem_buresMultiAnchorSet_iff {C : Set (Matrix n n ℝ)} {ι : Type*}
    {A : ι → Matrix n n ℝ} {d : ι → ℝ} {X : Matrix n n ℝ} :
    X ∈ buresMultiAnchorSet C A d ↔
      X ∈ C ∧ X.PosDef ∧ ∀ i, buresWassersteinDist (A i) X ≤ d i := Iff.rfl

/-- Indexed-family lifted LMI feasible set for multi-anchor Bures–Wasserstein constraints, using an
auxiliary matrix `K i ∈ scaledContractionBlockSet X` for each anchor `i : ι`. -/
def buresMultiLiftedSet (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    Set (Matrix n n ℝ × (ι → Matrix n n ℝ)) :=
  {p | p.1 ∈ C ∧ p.1.PosDef ∧
    ∀ i, p.2 i ∈ scaledContractionBlockSet p.1 ∧
      (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace ≤ d i ^ 2}

/-- Definitional expansion of `buresMultiLiftedSet`. -/
theorem buresMultiLiftedSet_def (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    buresMultiLiftedSet C A d =
      {p | p.1 ∈ C ∧ p.1.PosDef ∧
        ∀ i, p.2 i ∈ scaledContractionBlockSet p.1 ∧
          (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace ≤ d i ^ 2} := rfl

@[simp, grind =]
theorem mem_buresMultiLiftedSet_iff {C : Set (Matrix n n ℝ)} {ι : Type*}
    {A : ι → Matrix n n ℝ} {d : ι → ℝ} {p : Matrix n n ℝ × (ι → Matrix n n ℝ)} :
    p ∈ buresMultiLiftedSet C A d ↔
      p.1 ∈ C ∧ p.1.PosDef ∧
        ∀ i, p.2 i ∈ scaledContractionBlockSet p.1 ∧
          (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace ≤ d i ^ 2 := Iff.rfl

/-- Shared-auxiliary-matrix lifted LMI set using a single matrix `K ∈ scaledContractionBlockSet X`
simultaneously across all anchors `i : ι`. -/
def buresSharedAuxLiftedSet (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  {p | p.1 ∈ C ∧ p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
    ∀ i, (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2).trace ≤ d i ^ 2}

/-- Definitional expansion of `buresSharedAuxLiftedSet`. -/
theorem buresSharedAuxLiftedSet_def (C : Set (Matrix n n ℝ)) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    buresSharedAuxLiftedSet C A d =
      {p | p.1 ∈ C ∧ p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        ∀ i, (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2).trace ≤ d i ^ 2} := rfl

@[simp, grind =]
theorem mem_buresSharedAuxLiftedSet_iff {C : Set (Matrix n n ℝ)} {ι : Type*}
    {A : ι → Matrix n n ℝ} {d : ι → ℝ} {p : Matrix n n ℝ × Matrix n n ℝ} :
    p ∈ buresSharedAuxLiftedSet C A d ↔
      p.1 ∈ C ∧ p.1.PosDef ∧ p.2 ∈ scaledContractionBlockSet p.1 ∧
        ∀ i, (A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2).trace ≤ d i ^ 2 := Iff.rfl

/-- **Convexity of `buresMultiLiftedSet`**: when `C` is convex, the indexed multi-anchor lifted LMI
feasible set `buresMultiLiftedSet C A d` is convex. -/
theorem convex_buresMultiLiftedSet {C : Set (Matrix n n ℝ)} (hC : Convex ℝ C) {ι : Type*}
    (A : ι → Matrix n n ℝ) (d : ι → ℝ) :
    Convex ℝ (buresMultiLiftedSet C A d) := by
  rw [convex_iff_forall_pos]; intro p hp q hq a b ha hb hab
  rcases hp with ⟨hpC, hp_pd, hp_i⟩; rcases hq with ⟨hqC, hq_pd, hq_i⟩
  refine ⟨hC hpC hqC ha.le hb.le hab, (hp_pd.smul ha).add (hq_pd.smul hb), fun i ↦ ?_⟩
  have hpi : (p.1, p.2 i) ∈ buresLiftedConstraintSet (A i) (d i) :=
    ⟨hp_pd, (hp_i i).1, (hp_i i).2⟩
  have hqi : (q.1, q.2 i) ∈ buresLiftedConstraintSet (A i) (d i) :=
    ⟨hq_pd, (hq_i i).1, (hq_i i).2⟩
  have hcomb := convex_buresLiftedConstraintSet (A i) (d i) hpi hqi ha.le hb.le hab
  exact ⟨hcomb.2.1, hcomb.2.2⟩

/-- **Convexity of `buresMultiAnchorSet`**: when `C` is convex and each `A i` is positive
semidefinite, `buresMultiAnchorSet C A d` is convex. -/
theorem convex_buresMultiAnchorSet {C : Set (Matrix n n ℝ)} (hC : Convex ℝ C) {ι : Type*}
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef) (d : ι → ℝ) :
    Convex ℝ (buresMultiAnchorSet C A d) := by
  rw [convex_iff_forall_pos]; intro X hX Y hY a b ha hb hab
  rcases hX with ⟨hXC, hX_pd, hX_i⟩; rcases hY with ⟨hYC, hY_pd, hY_i⟩
  refine ⟨hC hXC hYC ha.le hb.le hab, (hX_pd.smul ha).add (hY_pd.smul hb), fun i ↦ ?_⟩
  exact (convex_buresPosDefBall (hA i) (d i) ⟨hX_pd, hX_i i⟩ ⟨hY_pd, hY_i i⟩ ha.le hb.le hab).2

/-- **Exact projection equivalence for `buresMultiLiftedSet`**: when each `A i` is positive
semidefinite and `0 ≤ d i`, projecting `buresMultiLiftedSet C A d` onto `X` recovers
`buresMultiAnchorSet C A d`. -/
theorem fst_image_buresMultiLiftedSet_eq (C : Set (Matrix n n ℝ)) {ι : Type*}
    {A : ι → Matrix n n ℝ} {d : ι → ℝ} (hA : ∀ i, (A i).PosSemidef) (hd : ∀ i, 0 ≤ d i) :
    Prod.fst '' buresMultiLiftedSet C A d = buresMultiAnchorSet C A d := by
  ext X; constructor
  · rintro ⟨⟨Y, K⟩, ⟨hYC, hY_pd, hK⟩, rfl⟩
    exact ⟨hYC, hY_pd, fun i ↦
      ((mem_buresPosDefBall_iff_exists_lifted (hA i) (hd i)).mpr
        ⟨K i, hY_pd, (hK i).1, (hK i).2⟩).2⟩
  · rintro ⟨hXC, hX_pd, hdist⟩
    have hex : ∀ i, ∃ Ki, Ki ∈ scaledContractionBlockSet X ∧
        (A i).trace + X.trace - 2 * (CFC.sqrt (A i) * Ki).trace ≤ d i ^ 2 := fun i ↦ by
      obtain ⟨Ki, _, h1, h2⟩ :=
        (mem_buresPosDefBall_iff_exists_lifted (hA i) (hd i)).mp ⟨hX_pd, hdist i⟩
      exact ⟨Ki, h1, h2⟩
    choose K hK using hex; exact ⟨(X, K), ⟨hXC, hX_pd, hK⟩, rfl⟩

/-- Any point in the projection of the shared-`K` set `buresSharedAuxLiftedSet C A d` lies in
`buresMultiAnchorSet C A d` when `0 ≤ d i` and `(A i).PosSemidef`. -/
theorem fst_image_buresSharedAuxLiftedSet_subset (C : Set (Matrix n n ℝ)) {ι : Type*}
    {A : ι → Matrix n n ℝ} {d : ι → ℝ} (hA : ∀ i, (A i).PosSemidef) (hd : ∀ i, 0 ≤ d i) :
    Prod.fst '' buresSharedAuxLiftedSet C A d ⊆ buresMultiAnchorSet C A d := by
  rintro X ⟨⟨Y, K⟩, ⟨hYC, hY_pd, hK_blk, hK_tr⟩, rfl⟩
  exact ⟨hYC, hY_pd, fun i ↦
    ((mem_buresPosDefBall_iff_exists_lifted (hA i) (hd i)).mpr ⟨K, hY_pd, hK_blk, hK_tr i⟩).2⟩

/-- **Algorithm 3 multi-anchor optimization equivalence**: for positive-semidefinite anchors `A i`
and nonnegative radii `d i`, `X` is feasible and minimizes `f` on `buresMultiAnchorSet C A d` if and
only if there exists an indexed family `K : ι → Matrix n n ℝ` such that `(X, K)` is feasible and
minimizes `p ↦ f p.1` on `buresMultiLiftedSet C A d`. -/
theorem isMinOn_multi_buresConstraint_iff_lifted (C : Set (Matrix n n ℝ)) (f : Matrix n n ℝ → ℝ)
    {ι : Type*} {A : ι → Matrix n n ℝ} {d : ι → ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hd : ∀ i, 0 ≤ d i) {X : Matrix n n ℝ} :
    (X ∈ buresMultiAnchorSet C A d ∧ IsMinOn f (buresMultiAnchorSet C A d) X) ↔
      ∃ K : ι → Matrix n n ℝ,
        (X, K) ∈ buresMultiLiftedSet C A d ∧
          IsMinOn (fun p ↦ f p.1) (buresMultiLiftedSet C A d) (X, K) := by
  have hproj := fst_image_buresMultiLiftedSet_eq C hA hd; constructor
  · rintro ⟨hX, hmin⟩; rw [← hproj] at hX; obtain ⟨⟨Y, K⟩, hYK, rfl⟩ := hX
    exact ⟨K, hYK, fun p hp ↦ hmin (hproj ▸ ⟨p, hp, rfl⟩)⟩
  · rintro ⟨K, hXK, hmin⟩
    refine ⟨hproj ▸ ⟨(X, K), hXK, rfl⟩, fun Y hY ↦ ?_⟩
    rw [← hproj] at hY; obtain ⟨⟨Z, KZ⟩, hZK, rfl⟩ := hY; exact hmin hZK

/-- **Shared-`K` strict-subset counterexample on `Fin 2` (`arXiv:2303.03883v1`, lines 146–150)**:
there exist two positive-definite `2 × 2` anchors `A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`,
nonnegative radii `d : Fin 2 → ℝ`, and a positive-definite matrix `X` such that
`X ∈ buresMultiAnchorSet Set.univ A d`, yet `X ∉ Prod.fst '' buresSharedAuxLiftedSet Set.univ A d`:
no single `K ∈ scaledContractionBlockSet X` simultaneously satisfies both trace constraints. -/
theorem shared_aux_multi_bures_strict_subset_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (A i).PosDef) ∧
      (∀ i, 0 ≤ d i) ∧
      X ∈ buresMultiAnchorSet Set.univ A d ∧
      X ∉ Prod.fst '' buresSharedAuxLiftedSet Set.univ A d := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let SX : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![X, Q * X * Qᵀ]
  let d : Fin 2 → ℝ := fun i ↦ buresWassersteinDist (A i) X
  have hX : X.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Qᵀ * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA : ∀ i, (A i).PosDef := fun i ↦ by
    fin_cases i
    · exact hX
    · exact posDef_conj_orthogonal_of_posDef hX hQ
  have hd : ∀ i, 0 ≤ d i := fun i ↦ buresWassersteinDist_nonneg (A i) X
  refine ⟨A, d, X, hA, hd, ⟨trivial, hX, fun _ ↦ le_rfl⟩, ?_⟩
  rintro ⟨⟨Y, K⟩, ⟨-, -, hK_blk, hK_tr⟩, rfl⟩
  have hsqrtX : CFC.sqrt X = SX :=
    sqrt_diagonal_fin_two_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSX_blk : SX ∈ scaledContractionBlockSet X := by
    rw [mem_scaledContractionBlockSet_iff_posSemidef_sub]
    have hsq : SXᵀ * SX = X := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [SX, X]
    rw [hsq, sub_self]; exact PosSemidef.zero
  have hgw0 : TauCeti.gaussianWassersteinSq 0 0 X X = 0 := by
    rw [← buresWassersteinSq_eq_gaussianWassersteinSq, buresWassersteinSq_self hX.posSemidef]
  have hSX_eq0 : X.trace + X.trace - 2 * (CFC.sqrt X * SX).trace =
      TauCeti.gaussianWassersteinSq 0 0 X X := by
    rw [hgw0, hsqrtX]
    have hmul : SX * SX = X := by
      rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num [SX, X]
    rw [hmul]; ring
  have hK_le0 : X.trace + X.trace - 2 * (CFC.sqrt X * K).trace ≤ 0 := by
    have h0 := hK_tr 0; have hd0 : d 0 = 0 := buresWassersteinDist_self hX.posSemidef
    simpa only [A, Matrix.cons_val_zero, hd0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using h0
  have hK_ge0 : 0 ≤ X.trace + X.trace - 2 * (CFC.sqrt X * K).trace := by
    rw [← hgw0]; exact bures_sdp_lower_bound hX.posSemidef hK_blk
  have hK_eq_SX : K = SX := by
    obtain ⟨⟨U₀, -, hU₀_uniq⟩, _⟩ := existsUnique_bures_sdp_minimizer_of_posDef hX hX
    exact (hU₀_uniq K ⟨hK_blk, (le_antisymm hK_le0 hK_ge0).trans hgw0.symm⟩).trans
      (hU₀_uniq SX ⟨hSX_blk, hSX_eq0⟩).symm
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![99 / 101, -20 / 101], ![20 / 101, 99 / 101]]
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hVSX_blk : V * SX ∈ scaledContractionBlockSet X := by
    rw [mem_scaledContractionBlockSet_iff_posSemidef_sub]
    have hsq : (V * SX)ᵀ * (V * SX) = X := by
      calc (V * SX)ᵀ * (V * SX)
          = SXᵀ * (Vᵀ * V) * SX := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = SXᵀ * SX := by rw [hV, Matrix.mul_one]
        _ = X := by
            rw [diagonal_transpose, diagonal_mul_diagonal]
            ext i j; fin_cases i <;> fin_cases j <;> norm_num [SX, X]
    rw [hsq, sub_self]; exact PosSemidef.zero
  have hsqrtA1 : CFC.sqrt (A 1) = Matrix.of ![![34 / 25, 12 / 25], ![12 / 25, 41 / 25]] := by
    change CFC.sqrt (Q * X * Qᵀ) = _
    rw [cfc_sqrt_conj_orthogonal hX.posSemidef hQ, hsqrtX]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, SX, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hlb1 : buresWassersteinSq (A 1) X ≤
      (A 1).trace + X.trace - 2 * (CFC.sqrt (A 1) * (V * SX)).trace := by
    rw [buresWassersteinSq_eq_gaussianWassersteinSq]
    exact bures_sdp_lower_bound (hA 1).posSemidef hVSX_blk
  have hub1 : (A 1).trace + X.trace - 2 * (CFC.sqrt (A 1) * SX).trace ≤
      buresWassersteinSq (A 1) X := by
    have h1 := hK_tr 1; rw [hK_eq_SX] at h1
    rwa [sq_buresWassersteinDist (hA 1).posSemidef hX.posSemidef] at h1
  have htr_SX : (CFC.sqrt (A 1) * SX).trace = 109 / 25 := by
    rw [hsqrtA1, trace]; simp [SX, vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have htr_VSX : (CFC.sqrt (A 1) * (V * SX)).trace = 11031 / 2525 := by
    rw [hsqrtA1, trace]; simp [V, SX, vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  linarith

end MultiAnchorProgram

end Papers.arxiv_2303_03883

end

end
