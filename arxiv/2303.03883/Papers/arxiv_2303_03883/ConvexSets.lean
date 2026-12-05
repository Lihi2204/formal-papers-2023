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

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Bures–Wasserstein Distance Between Convex Sets and Alternating Projections

This module formalizes the point-to-set and joint set-to-set Bures–Wasserstein semidefinite
programs, joint convexity on $\mathrm{PSD}(n) \times \mathrm{PSD}(n)$, and monotonic descent and
distance convergence of alternating Bures–Wasserstein projections corresponding to Section II
(Figure 1, item 1 and "BW distance between convex sets") of Shravan Mohan, *"A note on the
Bures-Wasserstein metric"* (`arXiv:2303.03883v1`). Constant-trace positive-definite slice
characterizations, the `Fin 5` Use Case 1 benchmark, and analysis of the repeated constraint in
eq. (259) are formalized in `Papers.arxiv_2303_03883.TraceSlices`.

## Main declarations

- **Point-to-set lifted SDP equivalence**:
  `Papers.arxiv_2303_03883.buresSetLiftedFeasible`,
  `Papers.arxiv_2303_03883.buresSetLiftedFeasible_def`,
  `Papers.arxiv_2303_03883.mem_buresSetLiftedFeasible_iff`,
  `Papers.arxiv_2303_03883.convex_buresSetLiftedFeasible`,
  `Papers.arxiv_2303_03883.buresSetLiftedFeasible_nonempty_iff`,
  `Papers.arxiv_2303_03883.isLeast_bures_sdp_buresWassersteinSq`,
  `Papers.arxiv_2303_03883.isMinOn_buresSetLiftedFeasible_iff`,
  `Papers.arxiv_2303_03883.isLeast_bures_point_to_set_sdp_iff`,
  `Papers.arxiv_2303_03883.isMinOn_bures_alg1_step_iff`,
  `Papers.arxiv_2303_03883.isMinOn_buresWassersteinDist_iff_sq`,
  `Papers.arxiv_2303_03883.bddBelow_image_buresSetLiftedFeasible`,
  `Papers.arxiv_2303_03883.bddBelow_image_buresWassersteinSq`,
  `Papers.arxiv_2303_03883.sInf_bures_point_to_set_sdp_eq`,
  `Papers.arxiv_2303_03883.sInf_buresWassersteinDist_eq_sqrt_sInf_sq`.
- **Joint set-to-set SDP, joint convexity, and alternating projections**:
  `Papers.arxiv_2303_03883.isMinOn_buresWassersteinDist_prod_iff_sq`,
  `Papers.arxiv_2303_03883.isLeast_joint_bures_sdp`,
  `Papers.arxiv_2303_03883.convexOn_buresWassersteinSq_prod`,
  `Papers.arxiv_2303_03883.isLeast_bures_set_to_set_joint_sdp_iff`,
  `Papers.arxiv_2303_03883.IsAlternatingBuresSeq`,
  `Papers.arxiv_2303_03883.isAlternatingBuresSeq_def`,
  `Papers.arxiv_2303_03883.isAlternatingBuresSeq_iff`,
  `Papers.arxiv_2303_03883.isAlternatingBuresSeq_iff_sdp`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_step_le_of_isAlternatingBuresSeq`,
  `Papers.arxiv_2303_03883.buresWassersteinSq_antitone_of_isAlternatingBuresSeq`,
  `Papers.arxiv_2303_03883.buresWassersteinDist_antitone_of_isAlternatingBuresSeq`,
  `Papers.arxiv_2303_03883.tendsto_buresWassersteinDist_of_isAlternatingBuresSeq`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`), Section II, lines 106–130
  (Figure 1, item 1) and lines 245–260 ("BW distance between convex sets"):
  - Point-to-set lifted semidefinite subproblems (lines 111–127, eqs. (112)–(116), (121)–(125),
    and eqs. (247)–(252)):
    `Papers.arxiv_2303_03883.buresSetLiftedFeasible`,
    `Papers.arxiv_2303_03883.convex_buresSetLiftedFeasible`,
    `Papers.arxiv_2303_03883.isLeast_bures_point_to_set_sdp_iff`,
    `Papers.arxiv_2303_03883.isMinOn_bures_alg1_step_iff`,
    `Papers.arxiv_2303_03883.sInf_bures_point_to_set_sdp_eq`.
  - Set-to-set minimization, joint convexity, and alternating-projection descent (lines 109–128,
    245–260):
    `Papers.arxiv_2303_03883.isMinOn_buresWassersteinDist_prod_iff_sq`,
    `Papers.arxiv_2303_03883.convexOn_buresWassersteinSq_prod`,
    `Papers.arxiv_2303_03883.IsAlternatingBuresSeq`,
    `Papers.arxiv_2303_03883.isAlternatingBuresSeq_iff_sdp`,
    `Papers.arxiv_2303_03883.buresWassersteinSq_antitone_of_isAlternatingBuresSeq`,
    `Papers.arxiv_2303_03883.tendsto_buresWassersteinDist_of_isAlternatingBuresSeq`.

## Formalization Notes

- See `Papers.arxiv_2303_03883.TraceSlices` and `README.md#formalization-notes` §1 for the
  repeated constraint $A \in \mathcal{A}$ in eq. (259) (`bare_jrnl.tex`, line 259).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix
open scoped MatrixOrder

/-! ### Private Helpers -/

section PrivateHelpers

attribute [local instance] Classical.decEq

private lemma cfc_sqrt_transpose_self {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    (CFC.sqrt X)ᵀ = CFC.sqrt X := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).isHermitian.eq

private lemma cfc_sqrt_mem_scaledContractionBlockSet {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    CFC.sqrt X ∈ scaledContractionBlockSet X := by
  rw [mem_scaledContractionBlockSet_iff_posSemidef_sub, cfc_sqrt_transpose_self,
    CFC.sqrt_mul_sqrt_self X hX.nonneg, sub_self]
  exact PosSemidef.zero

end PrivateHelpers

/-! ### 1. Lifted Block-LMI Feasible Set and Point-to-Set SDP Equivalence -/

section LiftedFeasibleSet

variable {n : Type*} [DecidableEq n]

/-- The lifted block-LMI feasible set
`{(X, K) | X ∈ S ∧ K ∈ scaledContractionBlockSet X}` associated with a matrix subset
`S : Set (Matrix n n ℝ)`. -/
def buresSetLiftedFeasible (S : Set (Matrix n n ℝ)) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  {p | p.1 ∈ S ∧ p.2 ∈ scaledContractionBlockSet p.1}

/-- Definitional expansion of `buresSetLiftedFeasible`. -/
theorem buresSetLiftedFeasible_def (S : Set (Matrix n n ℝ)) :
    buresSetLiftedFeasible S = {p | p.1 ∈ S ∧ p.2 ∈ scaledContractionBlockSet p.1} := rfl

/-- Membership characterization of `buresSetLiftedFeasible`. -/
@[simp, grind =]
theorem mem_buresSetLiftedFeasible_iff {S : Set (Matrix n n ℝ)}
    {p : Matrix n n ℝ × Matrix n n ℝ} :
    p ∈ buresSetLiftedFeasible S ↔ p.1 ∈ S ∧ p.2 ∈ scaledContractionBlockSet p.1 := Iff.rfl

/-- If `S : Set (Matrix n n ℝ)` is convex, then its lifted block-LMI feasible set
`buresSetLiftedFeasible S` is jointly convex in `(X, K)`. -/
theorem convex_buresSetLiftedFeasible {S : Set (Matrix n n ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (buresSetLiftedFeasible S) := by
  intro p hp q hq a b ha hb hab
  rw [mem_buresSetLiftedFeasible_iff] at hp hq ⊢
  refine ⟨hS hp.1 hq.1 ha hb hab, ?_⟩
  rw [mem_scaledContractionBlockSet_iff]
  exact convex_fromBlocks_posSemidef_pair
    (mem_scaledContractionBlockSet_iff.mp hp.2)
    (mem_scaledContractionBlockSet_iff.mp hq.2) ha hb hab

end LiftedFeasibleSet

section LiftedFeasibleNonempty

variable {n : Type*} [Finite n] [DecidableEq n]

/-- When every matrix in `S` is positive semidefinite, `buresSetLiftedFeasible S` is nonempty if
and only if `S` is nonempty. -/
theorem buresSetLiftedFeasible_nonempty_iff {S : Set (Matrix n n ℝ)}
    (hS : ∀ X ∈ S, X.PosSemidef) :
    (buresSetLiftedFeasible S).Nonempty ↔ S.Nonempty := by
  have := Fintype.ofFinite n
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1, (mem_buresSetLiftedFeasible_iff.mp hp).1⟩
  · rintro ⟨X, hX⟩
    exact ⟨(X, CFC.sqrt X), mem_buresSetLiftedFeasible_iff.mpr
      ⟨hX, cfc_sqrt_mem_scaledContractionBlockSet (hS X hX)⟩⟩

end LiftedFeasibleNonempty

section PointToSetSDP

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Semidefinite programming formulation of `buresWassersteinSq`**: for positive-semidefinite
`A` and `B`, `buresWassersteinSq A B` is the least value of
`A.trace + B.trace - 2 * (CFC.sqrt A * K).trace` over `K ∈ scaledContractionBlockSet B`. -/
theorem isLeast_bures_sdp_buresWassersteinSq {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast
      ((fun K : Matrix n n ℝ ↦ A.trace + B.trace - 2 * (CFC.sqrt A * K).trace) ''
        scaledContractionBlockSet B)
      (buresWassersteinSq A B) := by
  rw [buresWassersteinSq_def]
  exact isLeast_bures_sdp hA hB

private lemma buresWassersteinSq_le_sdp_obj {A X K : Matrix n n ℝ} (hA : A.PosSemidef)
    (hK : K ∈ scaledContractionBlockSet X) :
    buresWassersteinSq A X ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace :=
  (isLeast_bures_sdp_buresWassersteinSq hA
    (posSemidef_of_mem_scaledContractionBlockSet hK)).2 ⟨K, hK, rfl⟩

/-- **Optimality characterization on `buresSetLiftedFeasible`**: for `A` positive semidefinite, a
subset `S` of positive-semidefinite matrices, and `(X₀, K₀) ∈ buresSetLiftedFeasible S`, `(X₀, K₀)`
minimizes `(X, K) ↦ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace` on `buresSetLiftedFeasible S`
if and only if `(X₀, K₀)` attains `buresWassersteinSq A X₀` and `X₀` minimizes
`X ↦ buresWassersteinSq A X` on `S`. -/
theorem isMinOn_buresSetLiftedFeasible_iff {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) {X₀ K₀ : Matrix n n ℝ}
    (hmem : (X₀, K₀) ∈ buresSetLiftedFeasible S) :
    IsMinOn
      (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace)
      (buresSetLiftedFeasible S) (X₀, K₀) ↔
      A.trace + X₀.trace - 2 * (CFC.sqrt A * K₀).trace = buresWassersteinSq A X₀ ∧
        IsMinOn (fun X ↦ buresWassersteinSq A X) S X₀ := by
  obtain ⟨hX₀, hK₀⟩ := mem_buresSetLiftedFeasible_iff.mp hmem
  rw [isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨K₁, hK₁, hK₁_eq⟩ := (isLeast_bures_sdp_buresWassersteinSq hA (hS X₀ hX₀)).1
    dsimp only at hK₁_eq
    have hle₁ : A.trace + X₀.trace - 2 * (CFC.sqrt A * K₀).trace ≤ buresWassersteinSq A X₀ := by
      rw [← hK₁_eq]
      exact hmin (X₀, K₁) (mem_buresSetLiftedFeasible_iff.mpr ⟨hX₀, hK₁⟩)
    have heq : A.trace + X₀.trace - 2 * (CFC.sqrt A * K₀).trace = buresWassersteinSq A X₀ :=
      le_antisymm hle₁ (buresWassersteinSq_le_sdp_obj hA hK₀)
    refine ⟨heq, fun X hX ↦ ?_⟩
    obtain ⟨K, hK, hK_eq⟩ := (isLeast_bures_sdp_buresWassersteinSq hA (hS X hX)).1
    dsimp only at hK_eq ⊢
    calc buresWassersteinSq A X₀
        = A.trace + X₀.trace - 2 * (CFC.sqrt A * K₀).trace := heq.symm
      _ ≤ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace :=
          hmin (X, K) (mem_buresSetLiftedFeasible_iff.mpr ⟨hX, hK⟩)
      _ = buresWassersteinSq A X := hK_eq
  · rintro ⟨heq, hminX⟩ p hp
    obtain ⟨hXp, hKp⟩ := mem_buresSetLiftedFeasible_iff.mp hp
    dsimp only
    calc A.trace + X₀.trace - 2 * (CFC.sqrt A * K₀).trace
        = buresWassersteinSq A X₀ := heq
      _ ≤ buresWassersteinSq A p.1 := hminX p.1 hXp
      _ ≤ A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace :=
          buresWassersteinSq_le_sdp_obj hA hKp

/-- **Point-to-set Bures–Wasserstein SDP equivalence**: for `A` positive semidefinite and a subset
`S` of positive-semidefinite matrices, `X₀` is the first component of a minimizer of
`(X, K) ↦ A.trace + X.trace - 2 * (CFC.sqrt A * K).trace` on `buresSetLiftedFeasible S` if and only
if `X₀ ∈ S` and `X₀` minimizes `X ↦ buresWassersteinSq A X` on `S`. -/
theorem isLeast_bures_point_to_set_sdp_iff {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) {X₀ : Matrix n n ℝ} :
    (∃ K₀ : Matrix n n ℝ,
      (X₀, K₀) ∈ buresSetLiftedFeasible S ∧
        IsMinOn
          (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
            A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace)
          (buresSetLiftedFeasible S) (X₀, K₀)) ↔
      X₀ ∈ S ∧ IsMinOn (fun X ↦ buresWassersteinSq A X) S X₀ := by
  constructor
  · rintro ⟨K₀, hmem, hmin⟩
    exact ⟨(mem_buresSetLiftedFeasible_iff.mp hmem).1,
      ((isMinOn_buresSetLiftedFeasible_iff hA hS hmem).mp hmin).2⟩
  · rintro ⟨hX₀, hminX⟩
    obtain ⟨K₀, hK₀, hK₀_eq⟩ := (isLeast_bures_sdp_buresWassersteinSq hA (hS X₀ hX₀)).1
    have hmem : (X₀, K₀) ∈ buresSetLiftedFeasible S :=
      mem_buresSetLiftedFeasible_iff.mpr ⟨hX₀, hK₀⟩
    exact ⟨K₀, hmem, (isMinOn_buresSetLiftedFeasible_iff hA hS hmem).mpr ⟨hK₀_eq, hminX⟩⟩

/-- **Constant-dropped point-to-set SDP equivalence**: for `A` positive semidefinite and a subset
`S` of positive-semidefinite matrices, `X₀` is the first component of a minimizer of
`(X, K) ↦ X.trace - 2 * (CFC.sqrt A * K).trace` on `buresSetLiftedFeasible S` if and only if
`X₀ ∈ S` and `X₀` minimizes `X ↦ buresWassersteinSq A X` on `S`. -/
theorem isMinOn_bures_alg1_step_iff {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) {X₀ : Matrix n n ℝ} :
    (∃ K₀ : Matrix n n ℝ,
      (X₀, K₀) ∈ buresSetLiftedFeasible S ∧
        IsMinOn
          (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
            p.1.trace - 2 * (CFC.sqrt A * p.2).trace)
          (buresSetLiftedFeasible S) (X₀, K₀)) ↔
      X₀ ∈ S ∧ IsMinOn (fun X ↦ buresWassersteinSq A X) S X₀ := by
  rw [← isLeast_bures_point_to_set_sdp_iff hA hS]
  refine exists_congr fun K₀ ↦ and_congr_right fun _ ↦ ?_
  rw [isMinOn_iff, isMinOn_iff]
  constructor <;> intro hmin p hp
  · have h := hmin p hp
    dsimp only at h ⊢
    linarith
  · have h := hmin p hp
    dsimp only at h ⊢
    linarith

/-- **Equivalence of unsquared and squared point-to-set Bures–Wasserstein minimization**: when `A`
and all elements of `S` are positive semidefinite, `X₀` minimizes `X ↦ buresWassersteinDist A X`
on `S` if and only if `X₀` minimizes `X ↦ buresWassersteinSq A X` on `S`. -/
theorem isMinOn_buresWassersteinDist_iff_sq {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) {X₀ : Matrix n n ℝ} :
    IsMinOn (fun X ↦ buresWassersteinDist A X) S X₀ ↔
      IsMinOn (fun X ↦ buresWassersteinSq A X) S X₀ := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor <;> intro hmin X hX
  · have h := hmin X hX
    simp_rw [buresWassersteinDist_def] at h
    exact (Real.sqrt_le_sqrt_iff (buresWassersteinSq_nonneg hA (hS X hX))).mp h
  · simp_rw [buresWassersteinDist_def]
    exact Real.sqrt_le_sqrt (hmin X hX)

/-- The image of `buresSetLiftedFeasible S` under `(X, K) ↦ A.trace + X.trace - 2 * (CFC.sqrt A *
K).trace` is bounded below by `0` whenever `A` is positive semidefinite. -/
theorem bddBelow_image_buresSetLiftedFeasible {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (S : Set (Matrix n n ℝ)) :
    0 ∈ lowerBounds
        ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
          A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) '' buresSetLiftedFeasible S) ∧
      BddBelow
        ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
          A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) '' buresSetLiftedFeasible S) := by
  have hlb : 0 ∈ lowerBounds
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) '' buresSetLiftedFeasible S) := by
    rintro _ ⟨p, hp, rfl⟩
    have hKp := (mem_buresSetLiftedFeasible_iff.mp hp).2
    exact (buresWassersteinSq_nonneg hA (posSemidef_of_mem_scaledContractionBlockSet hKp)).trans
      (buresWassersteinSq_le_sdp_obj hA hKp)
  exact ⟨hlb, ⟨0, hlb⟩⟩

/-- The image of `S` under `X ↦ buresWassersteinSq A X` is bounded below by `0` whenever `A` and
every element of `S` are positive semidefinite. -/
theorem bddBelow_image_buresWassersteinSq {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) :
    0 ∈ lowerBounds ((fun X ↦ buresWassersteinSq A X) '' S) ∧
      BddBelow ((fun X ↦ buresWassersteinSq A X) '' S) := by
  have hlb : 0 ∈ lowerBounds ((fun X ↦ buresWassersteinSq A X) '' S) := by
    rintro _ ⟨X, hX, rfl⟩
    exact buresWassersteinSq_nonneg hA (hS X hX)
  exact ⟨hlb, ⟨0, hlb⟩⟩

/-- **Point-to-set Bures–Wasserstein SDP infimum identity**: for `A` positive semidefinite and any
nonempty subset `S` of positive-semidefinite matrices, the infimum of
`A.trace + X.trace - 2 * (CFC.sqrt A * K).trace` over `buresSetLiftedFeasible S` equals the infimum
of `buresWassersteinSq A X` over `X ∈ S`. -/
theorem sInf_bures_point_to_set_sdp_eq {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) (hne : S.Nonempty) :
    sInf
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦
        A.trace + p.1.trace - 2 * (CFC.sqrt A * p.2).trace) '' buresSetLiftedFeasible S) =
      sInf ((fun X ↦ buresWassersteinSq A X) '' S) := by
  have hne_lift : (buresSetLiftedFeasible S).Nonempty :=
    (buresSetLiftedFeasible_nonempty_iff hS).mpr hne
  have hbdd_lift := (bddBelow_image_buresSetLiftedFeasible hA S).2
  have hbdd_sq := (bddBelow_image_buresWassersteinSq hA hS).2
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨X, hX, rfl⟩
    obtain ⟨K, hK, hK_eq⟩ := (isLeast_bures_sdp_buresWassersteinSq hA (hS X hX)).1
    exact (csInf_le hbdd_lift ⟨(X, K), mem_buresSetLiftedFeasible_iff.mpr ⟨hX, hK⟩, rfl⟩).trans_eq
      hK_eq
  · refine le_csInf (hne_lift.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hXp, hKp⟩ := mem_buresSetLiftedFeasible_iff.mp hp
    exact (csInf_le hbdd_sq ⟨p.1, hXp, rfl⟩).trans (buresWassersteinSq_le_sdp_obj hA hKp)

/-- **Unsquared point-to-set Bures–Wasserstein infimum formula**: for `A` positive semidefinite and
any nonempty subset `S` of positive-semidefinite matrices,
`sInf ((fun X ↦ buresWassersteinDist A X) '' S) = Real.sqrt (sInf ((fun X ↦ buresWassersteinSq A X)
'' S))`. -/
theorem sInf_buresWassersteinDist_eq_sqrt_sInf_sq {A : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hA : A.PosSemidef) (hS : ∀ X ∈ S, X.PosSemidef) (hne : S.Nonempty) :
    sInf ((fun X ↦ buresWassersteinDist A X) '' S) =
      Real.sqrt (sInf ((fun X ↦ buresWassersteinSq A X) '' S)) := by
  obtain ⟨hlb_sq, hbdd_sq⟩ := bddBelow_image_buresWassersteinSq hA hS
  have hbdd_dist : BddBelow ((fun X ↦ buresWassersteinDist A X) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨X, _, rfl⟩
    exact buresWassersteinDist_nonneg A X
  have hsInf_nonneg : 0 ≤ sInf ((fun X ↦ buresWassersteinSq A X) '' S) :=
    le_csInf (hne.image _) hlb_sq
  refine le_antisymm ?_ ?_
  · have hdist_nonneg : 0 ≤ sInf ((fun X ↦ buresWassersteinDist A X) '' S) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨X, _, rfl⟩
      exact buresWassersteinDist_nonneg A X
    refine (Real.le_sqrt hdist_nonneg hsInf_nonneg).mpr ?_
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨X, hX, rfl⟩
    dsimp only
    rw [← sq_buresWassersteinDist hA (hS X hX)]
    exact pow_le_pow_left₀ hdist_nonneg (csInf_le hbdd_dist ⟨X, hX, rfl⟩) 2
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨X, hX, rfl⟩
    dsimp only
    rw [buresWassersteinDist_def]
    exact Real.sqrt_le_sqrt (csInf_le hbdd_sq ⟨X, hX, rfl⟩)

end PointToSetSDP

/-! ### 2. Joint Set-to-Set SDP, Joint Convexity, and Alternating Projections -/

section JointAndAlternating

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Equivalence of unsquared and squared set-to-set Bures–Wasserstein minimization**: when all
matrices in `𝒜` and `ℬ` are positive semidefinite, `(A₀, B₀)` minimizes
`(A, B) ↦ buresWassersteinDist A B` on `𝒜 ×ˢ ℬ` if and only if `(A₀, B₀)` minimizes
`(A, B) ↦ buresWassersteinSq A B` on `𝒜 ×ˢ ℬ`. -/
theorem isMinOn_buresWassersteinDist_prod_iff_sq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ A ∈ 𝒜, A.PosSemidef) (hℬ : ∀ B ∈ ℬ, B.PosSemidef) {A₀ B₀ : Matrix n n ℝ} :
    IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2)
      (𝒜 ×ˢ ℬ) (A₀, B₀) ↔
      IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
        (𝒜 ×ˢ ℬ) (A₀, B₀) := by
  rw [isMinOn_iff, isMinOn_iff]
  constructor <;> intro hmin p hp
  · have h := hmin p hp
    simp_rw [buresWassersteinDist_def] at h
    exact (Real.sqrt_le_sqrt_iff (buresWassersteinSq_nonneg (h𝒜 p.1 hp.1) (hℬ p.2 hp.2))).mp h
  · simp_rw [buresWassersteinDist_def]
    exact Real.sqrt_le_sqrt (hmin p hp)

/-- **Symmetric joint block-LMI formulation of `buresWassersteinSq`**: for positive-semidefinite
`A` and `B`, `buresWassersteinSq A B` is the minimum of `A.trace + B.trace - 2 * C.trace` over
matrices `C : Matrix n n ℝ` satisfying `(fromBlocks A C Cᵀ B).PosSemidef`. -/
theorem isLeast_joint_bures_sdp {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsLeast
      ((fun C : Matrix n n ℝ ↦ A.trace + B.trace - 2 * C.trace) ''
        {C | (fromBlocks A C Cᵀ B).PosSemidef})
      (buresWassersteinSq A B) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Q, hQ_orth, hQ_max⟩ :=
      exists_orthogonal_mem_traceMaximizerSet (CFC.sqrt B * CFC.sqrt A)
    have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
    let C : Matrix n n ℝ := CFC.sqrt A * Q * CFC.sqrt B
    let M : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
      fromBlocks (CFC.sqrt A * Q) 0 (CFC.sqrt B) 0
    have hblk_eq : M * Mᴴ = fromBlocks A C Cᵀ B := by
      rw [conjTranspose_eq_transpose_of_trivial]
      dsimp only [M, C]
      have h11 : (CFC.sqrt A * Q) * (CFC.sqrt A * Q)ᵀ = A := by
        calc (CFC.sqrt A * Q) * (CFC.sqrt A * Q)ᵀ
            = CFC.sqrt A * (Q * Qᵀ) * (CFC.sqrt A)ᵀ := by
              rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = A := by rw [hQQt, Matrix.mul_one, hA.sqrt_mul_transpose_sqrt]
      have h12 : (CFC.sqrt A * Q) * (CFC.sqrt B)ᵀ = CFC.sqrt A * Q * CFC.sqrt B := by
        rw [cfc_sqrt_transpose_self]
      have h21 : CFC.sqrt B * (CFC.sqrt A * Q)ᵀ = (CFC.sqrt A * Q * CFC.sqrt B)ᵀ := by
        rw [transpose_mul (CFC.sqrt A * Q) (CFC.sqrt B), cfc_sqrt_transpose_self B]
      have h22 : CFC.sqrt B * (CFC.sqrt B)ᵀ = B := hB.sqrt_mul_transpose_sqrt
      simp only [fromBlocks_transpose, transpose_zero, fromBlocks_multiply, Matrix.mul_zero,
        add_zero, h11, h12, h21, h22]
    have hC_psd : (fromBlocks A C Cᵀ B).PosSemidef := by
      rw [← hblk_eq]
      exact posSemidef_self_mul_conjTranspose M
    have htr_C : C.trace = nuclearNorm (CFC.sqrt A * CFC.sqrt B) := by
      have htr_max := (mem_traceMaximizerSet_iff.mp hQ_max).2
      have hnuc_symm : nuclearNorm (CFC.sqrt B * CFC.sqrt A) =
          nuclearNorm (CFC.sqrt A * CFC.sqrt B) := by
        rw [← nuclearNorm_transpose (CFC.sqrt B * CFC.sqrt A), transpose_mul,
          cfc_sqrt_transpose_self, cfc_sqrt_transpose_self]
      calc C.trace
          = ((CFC.sqrt A * Q) * CFC.sqrt B).trace := rfl
        _ = (CFC.sqrt B * (CFC.sqrt A * Q)).trace := trace_mul_comm _ _
        _ = (CFC.sqrt B * CFC.sqrt A * Q).trace := by simp only [Matrix.mul_assoc]
        _ = nuclearNorm (CFC.sqrt B * CFC.sqrt A) := htr_max
        _ = nuclearNorm (CFC.sqrt A * CFC.sqrt B) := hnuc_symm
    refine ⟨C, hC_psd, ?_⟩
    dsimp only
    rw [htr_C, buresWassersteinSq_eq_nuclearNorm hA hB]
  · rintro _ ⟨C, hC_psd, rfl⟩
    dsimp only
    rw [buresWassersteinSq_def]
    have hle : C.trace ≤ (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace :=
      (le_abs_self _).trans (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC_psd)
    linarith

/-- **Joint convexity of `buresWassersteinSq`** on the product cone of positive-semidefinite
matrices `{(A, B) | A.PosSemidef ∧ B.PosSemidef}`. -/
theorem convexOn_buresWassersteinSq_prod :
    ConvexOn ℝ {p : Matrix n n ℝ × Matrix n n ℝ | p.1.PosSemidef ∧ p.2.PosSemidef}
      (fun p ↦ buresWassersteinSq p.1 p.2) := by
  refine ⟨?_, fun p hp q hq a b ha hb hab ↦ ?_⟩
  · intro p hp q hq a b ha hb _
    exact ⟨(hp.1.smul ha).add (hq.1.smul hb), (hp.2.smul ha).add (hq.2.smul hb)⟩
  · obtain ⟨C₁, hC₁_psd, hC₁_eq⟩ := (isLeast_joint_bures_sdp hp.1 hp.2).1
    obtain ⟨C₂, hC₂_psd, hC₂_eq⟩ := (isLeast_joint_bures_sdp hq.1 hq.2).1
    dsimp only at hC₁_eq hC₂_eq ⊢
    have hcomb_psd : (fromBlocks (a • p.1 + b • q.1) (a • C₁ + b • C₂)
        (a • C₁ + b • C₂)ᵀ (a • p.2 + b • q.2)).PosSemidef := by
      have heq : fromBlocks (a • p.1 + b • q.1) (a • C₁ + b • C₂)
          (a • C₁ + b • C₂)ᵀ (a • p.2 + b • q.2) =
          a • fromBlocks p.1 C₁ C₁ᵀ p.2 + b • fromBlocks q.1 C₂ C₂ᵀ q.2 := by
        rw [fromBlocks_smul, fromBlocks_smul, fromBlocks_add, transpose_add,
          transpose_smul, transpose_smul]
      rw [heq]
      exact (hC₁_psd.smul ha).add (hC₂_psd.smul hb)
    have hle := (isLeast_joint_bures_sdp ((hp.1.smul ha).add (hq.1.smul hb))
      ((hp.2.smul ha).add (hq.2.smul hb))).2 ⟨a • C₁ + b • C₂, hcomb_psd, rfl⟩
    dsimp only at hle
    simp only [trace_add, trace_smul, smul_eq_mul] at hle
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← hC₁_eq, ← hC₂_eq]
    linarith

/-- **Joint set-to-set Bures–Wasserstein SDP equivalence**: for subsets `𝒜, ℬ` of
positive-semidefinite matrices, `(A₀, B₀)` belongs to `𝒜 ×ˢ ℬ` and minimizes
`(A, B) ↦ buresWassersteinSq A B` on `𝒜 ×ˢ ℬ` if and only if there exists `C₀` such that
`(A₀, B₀, C₀)` minimizes `(A, B, C) ↦ A.trace + B.trace - 2 * C.trace` over
`{(A, B, C) | A ∈ 𝒜 ∧ B ∈ ℬ ∧ (fromBlocks A C Cᵀ B).PosSemidef}`. -/
theorem isLeast_bures_set_to_set_joint_sdp_iff {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ A ∈ 𝒜, A.PosSemidef) (hℬ : ∀ B ∈ ℬ, B.PosSemidef)
    {A₀ B₀ : Matrix n n ℝ} :
    (∃ C₀ : Matrix n n ℝ,
      (A₀, B₀, C₀) ∈
          {t : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ |
            t.1 ∈ 𝒜 ∧ t.2.1 ∈ ℬ ∧ (fromBlocks t.1 t.2.2 t.2.2ᵀ t.2.1).PosSemidef} ∧
        IsMinOn
          (fun t : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ ↦
            t.1.trace + t.2.1.trace - 2 * t.2.2.trace)
          {t | t.1 ∈ 𝒜 ∧ t.2.1 ∈ ℬ ∧ (fromBlocks t.1 t.2.2 t.2.2ᵀ t.2.1).PosSemidef}
          (A₀, B₀, C₀)) ↔
      (A₀, B₀) ∈ 𝒜 ×ˢ ℬ ∧
        IsMinOn (fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinSq p.1 p.2)
          (𝒜 ×ˢ ℬ) (A₀, B₀) := by
  constructor
  · rintro ⟨C₀, ⟨hA₀, hB₀, hC₀_psd⟩, hmin⟩
    rw [isMinOn_iff] at hmin
    refine ⟨⟨hA₀, hB₀⟩, isMinOn_iff.mpr fun p hp ↦ ?_⟩
    obtain ⟨C, hC_psd, hC_eq⟩ := (isLeast_joint_bures_sdp (h𝒜 p.1 hp.1) (hℬ p.2 hp.2)).1
    have hlow := (isLeast_joint_bures_sdp (h𝒜 A₀ hA₀) (hℬ B₀ hB₀)).2 ⟨C₀, hC₀_psd, rfl⟩
    have hstep := hmin (p.1, p.2, C) ⟨hp.1, hp.2, hC_psd⟩
    dsimp only at hC_eq hlow hstep ⊢
    linarith
  · rintro ⟨⟨hA₀, hB₀⟩, hmin⟩
    rw [isMinOn_iff] at hmin
    obtain ⟨C₀, hC₀_psd, hC₀_eq⟩ := (isLeast_joint_bures_sdp (h𝒜 A₀ hA₀) (hℬ B₀ hB₀)).1
    refine ⟨C₀, ⟨hA₀, hB₀, hC₀_psd⟩, isMinOn_iff.mpr fun t ⟨hAt, hBt, hCt_psd⟩ ↦ ?_⟩
    have hlow := (isLeast_joint_bures_sdp (h𝒜 t.1 hAt) (hℬ t.2.1 hBt)).2 ⟨t.2.2, hCt_psd, rfl⟩
    have hstep : buresWassersteinSq A₀ B₀ ≤ buresWassersteinSq t.1 t.2.1 :=
      hmin (t.1, t.2.1) ⟨hAt, hBt⟩
    dsimp only at hC₀_eq hlow ⊢
    linarith

/-- Predicate asserting that `(A, B) : (ℕ → Matrix n n ℝ) × (ℕ → Matrix n n ℝ)` is an alternating
Bures–Wasserstein projection sequence between matrix sets `𝒜` and `ℬ`: `A 0 ∈ 𝒜`, each `B k ∈ ℬ`
minimizes `X ↦ buresWassersteinSq (A k) X` on `ℬ`, and each `A (k + 1) ∈ 𝒜` minimizes
`X ↦ buresWassersteinSq (B k) X` on `𝒜`. -/
def IsAlternatingBuresSeq (𝒜 ℬ : Set (Matrix n n ℝ)) (A B : ℕ → Matrix n n ℝ) : Prop :=
  A 0 ∈ 𝒜 ∧
    (∀ k, B k ∈ ℬ ∧ IsMinOn (fun X ↦ buresWassersteinSq (A k) X) ℬ (B k)) ∧
    (∀ k, A (k + 1) ∈ 𝒜 ∧ IsMinOn (fun X ↦ buresWassersteinSq (B k) X) 𝒜 (A (k + 1)))

/-- Definitional expansion of `IsAlternatingBuresSeq`. -/
theorem isAlternatingBuresSeq_def (𝒜 ℬ : Set (Matrix n n ℝ)) (A B : ℕ → Matrix n n ℝ) :
    IsAlternatingBuresSeq 𝒜 ℬ A B =
      (A 0 ∈ 𝒜 ∧
        (∀ k, B k ∈ ℬ ∧ IsMinOn (fun X ↦ buresWassersteinSq (A k) X) ℬ (B k)) ∧
        (∀ k, A (k + 1) ∈ 𝒜 ∧ IsMinOn (fun X ↦ buresWassersteinSq (B k) X) 𝒜 (A (k + 1)))) :=
  rfl

/-- Logical characterization of `IsAlternatingBuresSeq`. -/
@[simp, grind =]
theorem isAlternatingBuresSeq_iff {𝒜 ℬ : Set (Matrix n n ℝ)} {A B : ℕ → Matrix n n ℝ} :
    IsAlternatingBuresSeq 𝒜 ℬ A B ↔
      A 0 ∈ 𝒜 ∧
        (∀ k, B k ∈ ℬ ∧ IsMinOn (fun X ↦ buresWassersteinSq (A k) X) ℬ (B k)) ∧
        (∀ k, A (k + 1) ∈ 𝒜 ∧ IsMinOn (fun X ↦ buresWassersteinSq (B k) X) 𝒜 (A (k + 1))) :=
  Iff.rfl

private lemma mem_left_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) (k : ℕ) :
    A k ∈ 𝒜 := by
  obtain ⟨hA0, _, hAstep⟩ := isAlternatingBuresSeq_iff.mp hseq
  cases k with
  | zero => exact hA0
  | succ m => exact (hAstep m).1

/-- **SDP characterization of alternating Bures–Wasserstein projection sequences**: when all
matrices in `𝒜` and `ℬ` are positive semidefinite, `(A, B)` satisfies
`IsAlternatingBuresSeq 𝒜 ℬ A B` if and only if `A 0 ∈ 𝒜` and at every step `k`, `B k` and
`A (k + 1)` are first components of minimizers of the lifted linear semidefinite subproblems over
`buresSetLiftedFeasible ℬ` and `buresSetLiftedFeasible 𝒜`. -/
theorem isAlternatingBuresSeq_iff_sdp {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} :
    IsAlternatingBuresSeq 𝒜 ℬ A B ↔
      A 0 ∈ 𝒜 ∧
        (∀ k, ∃ K₁ : Matrix n n ℝ,
          (B k, K₁) ∈ buresSetLiftedFeasible ℬ ∧
            IsMinOn
              (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
                p.1.trace - 2 * (CFC.sqrt (A k) * p.2).trace)
              (buresSetLiftedFeasible ℬ) (B k, K₁)) ∧
        (∀ k, ∃ K₂ : Matrix n n ℝ,
          (A (k + 1), K₂) ∈ buresSetLiftedFeasible 𝒜 ∧
            IsMinOn
              (fun p : Matrix n n ℝ × Matrix n n ℝ ↦
                p.1.trace - 2 * (CFC.sqrt (B k) * p.2).trace)
              (buresSetLiftedFeasible 𝒜) (A (k + 1), K₂)) := by
  constructor
  · intro hseq
    have hAmem := mem_left_of_isAlternatingBuresSeq hseq
    obtain ⟨hA0, hBstep, hAstep⟩ := isAlternatingBuresSeq_iff.mp hseq
    refine ⟨hA0, fun k ↦ ?_, fun k ↦ ?_⟩
    · exact (isMinOn_bures_alg1_step_iff (h𝒜 (A k) (hAmem k)) hℬ).mpr (hBstep k)
    · exact (isMinOn_bures_alg1_step_iff (hℬ (B k) (hBstep k).1) h𝒜).mpr (hAstep k)
  · rintro ⟨hA0, hB_sdp, hA_sdp⟩
    have hAmem : ∀ k, A k ∈ 𝒜 := by
      intro k
      cases k with
      | zero => exact hA0
      | succ m =>
        obtain ⟨K₂, hmem₂, _⟩ := hA_sdp m
        exact (mem_buresSetLiftedFeasible_iff.mp hmem₂).1
    have hBmem : ∀ k, B k ∈ ℬ := by
      intro k
      obtain ⟨K₁, hmem₁, _⟩ := hB_sdp k
      exact (mem_buresSetLiftedFeasible_iff.mp hmem₁).1
    rw [isAlternatingBuresSeq_iff]
    refine ⟨hA0, fun k ↦ ?_, fun k ↦ ?_⟩
    · exact (isMinOn_bures_alg1_step_iff (h𝒜 (A k) (hAmem k)) hℬ).mp (hB_sdp k)
    · exact (isMinOn_bures_alg1_step_iff (hℬ (B k) (hBmem k)) h𝒜).mp (hA_sdp k)

/-- **Two-half-step monotonic descent of alternating Bures–Wasserstein projections**: for any
alternating projection sequence `(A, B)` between positive-semidefinite matrix sets `𝒜` and `ℬ`
and every index `k`,
`buresWassersteinSq (A (k + 1)) (B (k + 1)) ≤ buresWassersteinSq (A (k + 1)) (B k)` and
`buresWassersteinSq (A (k + 1)) (B k) ≤ buresWassersteinSq (A k) (B k)`. -/
theorem buresWassersteinSq_step_le_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) (k : ℕ) :
    buresWassersteinSq (A (k + 1)) (B (k + 1)) ≤ buresWassersteinSq (A (k + 1)) (B k) ∧
      buresWassersteinSq (A (k + 1)) (B k) ≤ buresWassersteinSq (A k) (B k) := by
  have hAmem := mem_left_of_isAlternatingBuresSeq hseq
  obtain ⟨_, hBstep, hAstep⟩ := isAlternatingBuresSeq_iff.mp hseq
  have hle_B : buresWassersteinSq (A (k + 1)) (B (k + 1)) ≤
      buresWassersteinSq (A (k + 1)) (B k) :=
    (hBstep (k + 1)).2 (hBstep k).1
  have hle_A_symm : buresWassersteinSq (B k) (A (k + 1)) ≤ buresWassersteinSq (B k) (A k) :=
    (hAstep k).2 (hAmem k)
  have hle_A : buresWassersteinSq (A (k + 1)) (B k) ≤ buresWassersteinSq (A k) (B k) := by
    rw [buresWassersteinSq_comm (h𝒜 (A (k + 1)) (hAmem (k + 1))) (hℬ (B k) (hBstep k).1),
      buresWassersteinSq_comm (h𝒜 (A k) (hAmem k)) (hℬ (B k) (hBstep k).1)]
    exact hle_A_symm
  exact ⟨hle_B, hle_A⟩

/-- **Antitonicity of squared distances along alternating Bures–Wasserstein projections**: the
sequence `k ↦ buresWassersteinSq (A k) (B k)` is antitone (`Antitone`) whenever `(A, B)` satisfies
`IsAlternatingBuresSeq 𝒜 ℬ A B` on subsets `𝒜, ℬ` of positive-semidefinite matrices. -/
theorem buresWassersteinSq_antitone_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) :
    Antitone (fun k ↦ buresWassersteinSq (A k) (B k)) :=
  antitone_nat_of_succ_le fun k ↦
    (buresWassersteinSq_step_le_of_isAlternatingBuresSeq h𝒜 hℬ hseq k).1.trans
      (buresWassersteinSq_step_le_of_isAlternatingBuresSeq h𝒜 hℬ hseq k).2

/-- **Antitonicity of distances along alternating Bures–Wasserstein projections**: the sequence
`k ↦ buresWassersteinDist (A k) (B k)` is antitone (`Antitone`) whenever `(A, B)` satisfies
`IsAlternatingBuresSeq 𝒜 ℬ A B` on subsets `𝒜, ℬ` of positive-semidefinite matrices. -/
theorem buresWassersteinDist_antitone_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) :
    Antitone (fun k ↦ buresWassersteinDist (A k) (B k)) := by
  intro i j hij
  dsimp only
  rw [buresWassersteinDist_def, buresWassersteinDist_def]
  exact Real.sqrt_le_sqrt (buresWassersteinSq_antitone_of_isAlternatingBuresSeq h𝒜 hℬ hseq hij)

/-- **Distance convergence of alternating Bures–Wasserstein projections**: for any alternating
projection sequence `(A, B)` between subsets `𝒜, ℬ` of positive-semidefinite matrices, the
nonnegative distance sequence `k ↦ buresWassersteinDist (A k) (B k)` converges as `k → ∞` to a
limit `L ≥ 0` bounded below by the set-to-set Bures–Wasserstein distance infimum. -/
theorem tendsto_buresWassersteinDist_of_isAlternatingBuresSeq {𝒜 ℬ : Set (Matrix n n ℝ)}
    (h𝒜 : ∀ X ∈ 𝒜, X.PosSemidef) (hℬ : ∀ X ∈ ℬ, X.PosSemidef)
    {A B : ℕ → Matrix n n ℝ} (hseq : IsAlternatingBuresSeq 𝒜 ℬ A B) :
    ∃ L : ℝ, 0 ≤ L ∧
      sInf ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ)) ≤
        L ∧
      Filter.Tendsto (fun k ↦ buresWassersteinDist (A k) (B k)) Filter.atTop (nhds L) := by
  have hAmem := mem_left_of_isAlternatingBuresSeq hseq
  obtain ⟨_, hBstep, _⟩ := isAlternatingBuresSeq_iff.mp hseq
  have hanti := buresWassersteinDist_antitone_of_isAlternatingBuresSeq h𝒜 hℬ hseq
  have hbdd_prod : BddBelow
      ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact buresWassersteinDist_nonneg p.1 p.2
  have hlb_zero : 0 ∈ lowerBounds (Set.range fun k ↦ buresWassersteinDist (A k) (B k)) := by
    rintro _ ⟨k, rfl⟩
    exact buresWassersteinDist_nonneg (A k) (B k)
  have hbdd_range : BddBelow (Set.range fun k ↦ buresWassersteinDist (A k) (B k)) :=
    ⟨0, hlb_zero⟩
  let L : ℝ := ⨅ k, buresWassersteinDist (A k) (B k)
  have hne_range : (Set.range fun k ↦ buresWassersteinDist (A k) (B k)).Nonempty :=
    Set.range_nonempty _
  have hL_eq : L = sInf (Set.range fun k ↦ buresWassersteinDist (A k) (B k)) := rfl
  have hL_nonneg : 0 ≤ L := by
    rw [hL_eq]
    exact le_csInf hne_range hlb_zero
  have hsInf_le :
      sInf ((fun p : Matrix n n ℝ × Matrix n n ℝ ↦ buresWassersteinDist p.1 p.2) '' (𝒜 ×ˢ ℬ)) ≤
        L := by
    rw [hL_eq]
    refine le_csInf hne_range ?_
    rintro _ ⟨k, rfl⟩
    exact csInf_le hbdd_prod ⟨(A k, B k), ⟨hAmem k, (hBstep k).1⟩, rfl⟩
  exact ⟨L, hL_nonneg, hsInf_le, tendsto_atTop_ciInf hanti hbdd_range⟩

end JointAndAlternating

end Papers.arxiv_2303_03883

end

end
