module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MixedOperatorNorm
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2304_03234.MainOdd

import PaperLib.Probability.Concentration.HypergraphPolynomial.Basic
import PaperLib.Probability.Concentration.HypergraphPolynomial.UniformSubset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Row-Grouped Pair Matrices and Hypergraph Pruning for Odd Progressions

Formalizes Sections 3.5–3.6 (hypergraph pruning step) of Briët–Castro-Silva
(`arXiv:2304.03234v2`) for odd progression lengths `k = 2 * r + 1` (`r ≥ 1`, `k ≥ 3`):

1. **Row-grouped symmetric matrices and unsigned row weight** (`pairRowMatrix`, `oddRowWeight`):
   groups `pairMatrix D r s i j` over `j ∈ R` with fixed signs `τ : R → Bool`, defines the
   unsigned row-weight random variable `oddRowWeight` (`X_i(U)` in `lem:prune`), proves symmetry,
   and dominates `rowL1Norm` by `oddRowWeight` and `pairHypergraph`.
2. **Hypergraph pruning tail bound** (`pairHypergraph`, `oddRowWeight_prune_tail`,
   `pairHypergraph_prune_tail`): applies uniform-subset hypergraph concentration
   (`ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos`) using the `24 r log |G|`
   nonzero-difference multiplicity bound and `r + 1`-vertex pigeonhole degree bound to bound the
   upper tail of `oddRowWeight` (and hence `rowL1Norm`).

## Main declarations

* `pairRowMatrix`, `pairRowMatrix_def`, `pairRowMatrix_apply`, `pairRowMatrix_isSymm`
* `oddRowWeight`, `oddRowWeight_def`, `rowL1Norm_pairRowMatrix_le_oddRowWeight`,
  `rowL1Norm_pairRowMatrix_le_sum`, `rowL1Norm_pairRowMatrix_le_mul_card`
* `pairHypergraph`, `pairHypergraph_verts`, `pairHypergraph_edges`, `pairHypergraph_inc`,
  `card_pairHypergraph_inc`, `oddRowWeight_prune_tail`, `pairHypergraph_prune_tail`

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Sections 3.5–3.6 (pp. 13–15,
  lines 755–888).

## Formalization Notes

* Lemma `lem:prune` (`random_szemeredi.tex:814–818`) wrote constant `1` on
  `(log N)^k m / N^{1 - 2/k}` and `1 / N^4` by applying `cor:kimvu` with `(log n)^{2r - 1/2}` at
  degree `2r = k - 1` and absorbing the `O_k(1)` factor into the spare `(log N)^{1/2}` slack.
  Once `cor:kimvu` is repaired to `(log n)^{2r}` (`README.md#formalization-notes` §2) and
  `prop:set_bern` to factor `2`
  (`README.md#formalization-notes` §3), `(log N)^{2r} * O_k(log N) = O_k((log N)^k)` introduces
  explicit `r`-dependent
  constants `C_odd, C'_tail > 0` in `oddRowWeight_prune_tail` and `pairHypergraph_prune_tail`
  without affecting Theorem `thm:main`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2304_03234

/-! ### 1. Row-Grouped Pair Matrices and Row `ℓ¹` Bounds -/

/-- The grouped symmetric matrix `M_i^τ = ∑ j : R, τ j • pairMatrix D r s i j.1` indexed by
`s`-element subsets of `G`. -/
noncomputable def pairRowMatrix {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    Matrix ↥((Finset.univ : Finset G).powersetCard s)
      ↥((Finset.univ : Finset G).powersetCard s) ℝ :=
  ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i j.1

/-- Definitional unfolding of `pairRowMatrix`. -/
theorem pairRowMatrix_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    pairRowMatrix D r s R τ i =
      ∑ j : R, (if τ j then (1 : ℝ) else -1) • pairMatrix D r s i j.1 :=
  rfl

/-- Entrywise evaluation of `pairRowMatrix`. -/
@[simp, grind =]
theorem pairRowMatrix_apply {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (S T : ↥((Finset.univ : Finset G).powersetCard s)) :
    pairRowMatrix D r s R τ i S T =
      ∑ j : R, (if τ j then (1 : ℝ) else -1) * pairMatrix D r s i j.1 S T := by
  rw [pairRowMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Every `pairRowMatrix D r s R τ i` is symmetric. -/
theorem pairRowMatrix_isSymm {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m) :
    (pairRowMatrix D r s R τ i).IsSymm := by
  ext S T
  rw [Matrix.transpose_apply, pairRowMatrix_apply, pairRowMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : pairMatrix D r s i j.1 T S = pairMatrix D r s i j.1 S T :=
    congr_fun (congr_fun (pairMatrix_isSymm D r s i j.1) S) T
  rw [hsym]

private lemma card_filter_symmDiff_eq_le_one {G : Type*} [Fintype G] [DecidableEq G]
    {s : ℕ} (S : ↥((Finset.univ : Finset G).powersetCard s)) (P : Finset G) :
    #((Finset.univ : Finset ↥((Finset.univ : Finset G).powersetCard s)).filter
      (fun T ↦ symmDiff S.1 T.1 = P)) ≤ 1 := by
  refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ ↦ ?_
  have h1 := (Finset.mem_filter.mp hT₁).2
  have h2 := (Finset.mem_filter.mp hT₂).2
  apply Subtype.ext
  have hsd : symmDiff S.1 T₁.1 = symmDiff S.1 T₂.1 := h1.trans h2.symm
  have h1' := congrArg (symmDiff S.1) hsd
  simpa only [symmDiff_symmDiff_cancel_left] using h1'

private lemma sum_pairMatrix_row_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (i j : Fin m)
    (S : ↥((Finset.univ : Finset G).powersetCard s)) :
    (∑ T : ↥((Finset.univ : Finset G).powersetCard s), pairMatrix D r s i j S T) ≤
      if #(oddPairProg D i j r 0) = 4 * r then
        ∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
          then (1 : ℝ) else 0
      else 0 := by
  by_cases hpair : #(oddPairProg D i j r 0) = 4 * r
  · rw [ite_eq_left hpair]
    simp_rw [pairMatrix_def, ite_eq_left hpair]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hcond : #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
    · rw [ite_eq_left hcond]
      let p : ↥((Finset.univ : Finset G).powersetCard s) → Prop :=
        fun T ↦ symmDiff S.1 T.1 = oddPairProg D i j r x
      have hrew :
          (∑ T : ↥((Finset.univ : Finset G).powersetCard s),
              if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r ∧
                  symmDiff S.1 T.1 = oddPairProg D i j r x then (1 : ℝ) else 0) =
            ∑ T : ↥((Finset.univ : Finset G).powersetCard s), if p T then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [p, hcond, true_and]
      rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_filter_symmDiff_eq_le_one S (oddPairProg D i j r x)
    · rw [ite_eq_right hcond]
      exact (Finset.sum_eq_zero fun T _ ↦ ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩).le
  · rw [ite_eq_right hpair]
    exact (Finset.sum_eq_zero fun T _ ↦ by simp [pairMatrix_def, hpair]).le

/-- The unsigned row-weight random variable `X_i(U)` (`lem:prune`), counting pairs `(j, x)` with
`j ∈ R`, `#(oddPairProg D i j r 0) = 4 * r`, `#(U ∩ oddProg D i r x) = r`, and
`#(U ∩ oddProg D j r x) = r`. -/
noncomputable def oddRowWeight {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (R : Finset (Fin m)) (i : Fin m) (U : Finset G) : ℝ :=
  ∑ j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), ∑ x : G,
    if #(U ∩ oddProg D i r x) = r ∧ #(U ∩ oddProg D j r x) = r then (1 : ℝ) else 0

/-- Definitional unfolding of `oddRowWeight`. -/
theorem oddRowWeight_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (R : Finset (Fin m)) (i : Fin m) (U : Finset G) :
    oddRowWeight D r R i U =
      ∑ j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), ∑ x : G,
        if #(U ∩ oddProg D i r x) = r ∧ #(U ∩ oddProg D j r x) = r then (1 : ℝ) else 0 :=
  rfl

/-- Row `ℓ¹` upper bound for `pairRowMatrix`: `rowL1Norm (pairRowMatrix D r s R τ i) S` is at most
the unsigned row weight `oddRowWeight D r R i S.1`, uniformly in `τ : R → Bool`. -/
theorem rowL1Norm_pairRowMatrix_le_oddRowWeight
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (S : ↥((Finset.univ : Finset G).powersetCard s)) :
    Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S ≤ oddRowWeight D r R i S.1 := by
  rw [Matrix.rowL1Norm_def, oddRowWeight_def]
  have hpt : ∀ T : ↥((Finset.univ : Finset G).powersetCard s),
      ‖pairRowMatrix D r s R τ i S T‖ ≤ ∑ j : R, pairMatrix D r s i j.1 S T := fun T ↦ by
    rw [pairRowMatrix_apply, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (pairMatrix_nonneg D r s i j.1 S T)]
    have hτ : |if τ j then (1 : ℝ) else -1| = 1 := by cases τ j <;> simp
    rw [hτ, one_mul]
  calc
    (∑ T : ↥((Finset.univ : Finset G).powersetCard s), ‖pairRowMatrix D r s R τ i S T‖)
      ≤ ∑ T : ↥((Finset.univ : Finset G).powersetCard s),
          ∑ j : R, pairMatrix D r s i j.1 S T :=
        Finset.sum_le_sum fun T _ ↦ hpt T
    _ = ∑ j : R, ∑ T : ↥((Finset.univ : Finset G).powersetCard s), pairMatrix D r s i j.1 S T :=
        Finset.sum_comm
    _ ≤ ∑ j : R,
          if #(oddPairProg D i j.1 r 0) = 4 * r then
            ∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j.1 r x) = r
              then (1 : ℝ) else 0
          else 0 :=
        Finset.sum_le_sum fun j _ ↦ sum_pairMatrix_row_le D r s i j.1 S
    _ = ∑ j ∈ R,
          if #(oddPairProg D i j r 0) = 4 * r then
            ∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
              then (1 : ℝ) else 0
          else 0 :=
        Finset.sum_coe_sort R (fun j ↦
          if #(oddPairProg D i j r 0) = 4 * r then
            ∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
              then (1 : ℝ) else 0
          else 0)
    _ = ∑ j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), ∑ x : G,
          if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0 :=
        (Finset.sum_filter _ _).symm

/-- Explicit sum form of `rowL1Norm_pairRowMatrix_le_oddRowWeight`. -/
theorem rowL1Norm_pairRowMatrix_le_sum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (S : ↥((Finset.univ : Finset G).powersetCard s)) :
    Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S ≤
      ∑ j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), ∑ x : G,
        if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0 :=
  rowL1Norm_pairRowMatrix_le_oddRowWeight D r s R τ i S

/-- Unconditional row `ℓ¹` norm bound `rowL1Norm (pairRowMatrix D r s R τ i) S ≤ m * |G|`. -/
theorem rowL1Norm_pairRowMatrix_le_mul_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r s : ℕ) (R : Finset (Fin m)) (τ : R → Bool) (i : Fin m)
    (S : ↥((Finset.univ : Finset G).powersetCard s)) :
    Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S ≤ (m : ℝ) * (Fintype.card G : ℝ) := by
  have h1 := rowL1Norm_pairRowMatrix_le_sum D r s R τ i S
  have h2 :
      (∑ j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), ∑ x : G,
          if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r then (1 : ℝ) else 0) ≤
        ∑ _j ∈ R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r), (Fintype.card G : ℝ) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      (∑ x : G, if #(S.1 ∩ oddProg D i r x) = r ∧ #(S.1 ∩ oddProg D j r x) = r
          then (1 : ℝ) else 0)
        ≤ ∑ _x : G, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by split_ifs <;> norm_num
      _ = (Fintype.card G : ℝ) := by simp
  have hcardR : (#(R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r)) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast ((Finset.card_le_card (Finset.filter_subset _ R)).trans
      (Finset.card_le_univ R)).trans_eq (Fintype.card_fin m)
  calc
    Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S
      ≤ (#(R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r)) : ℝ) *
          (Fintype.card G : ℝ) :=
        h1.trans (h2.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    _ ≤ (m : ℝ) * (Fintype.card G : ℝ) := by gcongr

/-! ### 2. Paired Progression Multi-Hypergraph and Concentration Tail Bound -/

/-- The `2 * r`-uniform multi-hypergraph `H_i` on `G` encoding pairs `(j, x, I, J)` where
`j ∈ R` satisfies `#(oddPairProg D i j r 0) = 4 * r`, `x : G`, and `I, J` are `r`-element subsets
of `Finset.Icc 1 (2 * r)`, with hyperedge `{x + ℓ • D i | ℓ ∈ I} ∪ {x + ℓ • D j | ℓ ∈ J}`. -/
def pairHypergraph {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (R : Finset (Fin m)) :
    MultiHypergraph G (Fin m × G × Finset ℕ × Finset ℕ) where
  verts := Finset.univ
  edges :=
    (R.filter fun j ↦ #(oddPairProg D i j r 0) = 4 * r) ×ˢ
      (Finset.univ : Finset G) ×ˢ
      ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ
      ((Finset.Icc 1 (2 * r)).powersetCard r)
  inc e :=
    if e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
        e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
        e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r then
      (e.2.2.1.image fun ℓ ↦ e.2.1 + ℓ • D i) ∪ (e.2.2.2.image fun ℓ ↦ e.2.1 + ℓ • D e.1)
    else ∅
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem _ he := ite_eq_right fun ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩ ↦
    he (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hjR, hpair⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨hIsub, hIc⟩,
          Finset.mem_powersetCard.mpr ⟨hJsub, hJc⟩⟩⟩⟩)

/-- The vertex set of `pairHypergraph D r i R` is `Finset.univ`. -/
@[simp, grind =]
theorem pairHypergraph_verts {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (R : Finset (Fin m)) :
    (pairHypergraph D r i R).verts = Finset.univ :=
  rfl

/-- The edge-index set of `pairHypergraph D r i R`. -/
theorem pairHypergraph_edges {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (R : Finset (Fin m)) :
    (pairHypergraph D r i R).edges =
      (R.filter fun j ↦ #(oddPairProg D i j r 0) = 4 * r) ×ˢ
        (Finset.univ : Finset G) ×ˢ
        ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ
        ((Finset.Icc 1 (2 * r)).powersetCard r) :=
  rfl

/-- Incidence map of `pairHypergraph D r i R`. -/
@[simp, grind =]
theorem pairHypergraph_inc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (R : Finset (Fin m))
    (e : Fin m × G × Finset ℕ × Finset ℕ) :
    (pairHypergraph D r i R).inc e =
      if e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
          e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
          e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r then
        (e.2.2.1.image fun ℓ ↦ e.2.1 + ℓ • D i) ∪ (e.2.2.2.image fun ℓ ↦ e.2.1 + ℓ • D e.1)
      else ∅ :=
  rfl

private lemma mem_pairHypergraph_edges_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} {D : Fin m → G} {r : ℕ} {i : Fin m} {R : Finset (Fin m)}
    {e : Fin m × G × Finset ℕ × Finset ℕ} :
    e ∈ (pairHypergraph D r i R).edges ↔
      e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
        e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
        e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r := by
  rw [pairHypergraph_edges]
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, Finset.mem_powersetCard,
    true_and]
  tauto

/-- Every hyperedge of `pairHypergraph D r i R` has cardinality `2 * r`. -/
theorem card_pairHypergraph_inc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (i : Fin m) (R : Finset (Fin m))
    {e : Fin m × G × Finset ℕ × Finset ℕ} (he : e ∈ (pairHypergraph D r i R).edges) :
    #((pairHypergraph D r i R).inc e) = 2 * r := by
  rcases mem_pairHypergraph_edges_iff.mp he with ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
  have hcond' : e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
      e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
      e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r :=
    ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
  rw [pairHypergraph_inc, ite_eq_left hcond']
  obtain ⟨_, _, hdisj, hinj1, hinj2⟩ := oddProg_props_of_card hpair e.2.1
  have hI_sub_P : e.2.2.1.image (fun ℓ ↦ e.2.1 + ℓ • D i) ⊆ oddProg D i r e.2.1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, rfl⟩
    rw [oddProg_def]
    exact Finset.mem_image_of_mem _ (hIsub hℓ)
  have hJ_sub_P : e.2.2.2.image (fun ℓ ↦ e.2.1 + ℓ • D e.1) ⊆ oddProg D e.1 r e.2.1 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, rfl⟩
    rw [oddProg_def]
    exact Finset.mem_image_of_mem _ (hJsub hℓ)
  have hd_IJ : Disjoint (e.2.2.1.image fun ℓ ↦ e.2.1 + ℓ • D i)
      (e.2.2.2.image fun ℓ ↦ e.2.1 + ℓ • D e.1) :=
    hdisj.mono hI_sub_P hJ_sub_P
  have hc1 : #(e.2.2.1.image fun ℓ ↦ e.2.1 + ℓ • D i) = r := by
    rw [Finset.card_image_of_injOn (hinj1.mono hIsub), hIc]
  have hc2 : #(e.2.2.2.image fun ℓ ↦ e.2.1 + ℓ • D e.1) = r := by
    rw [Finset.card_image_of_injOn (hinj2.mono hJsub), hJc]
  rw [Finset.card_union_of_disjoint hd_IJ, hc1, hc2]
  omega

private lemma oddRowWeight_le_hypergraphPoly
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (r : ℕ) (R : Finset (Fin m)) (i : Fin m) (U : Finset G) :
    oddRowWeight D r R i U ≤
      ProbabilityTheory.hypergraphPoly (pairHypergraph D r i R) (fun _ ↦ 1)
        (fun v ↦ if v ∈ U then 1 else 0) := by
  rw [oddRowWeight_def, ProbabilityTheory.hypergraphPoly_def, pairHypergraph_edges,
    Finset.sum_product]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  rw [Finset.sum_product]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hcond : #(U ∩ oddProg D i r x) = r ∧ #(U ∩ oddProg D j r x) = r
  · rw [ite_eq_left hcond]
    obtain ⟨_, _, _, hinj1, hinj2⟩ := oddProg_props_of_card hj_mem.2 x
    let I₀ : Finset ℕ := (Finset.Icc 1 (2 * r)).filter (fun ℓ ↦ x + ℓ • D i ∈ U)
    let J₀ : Finset ℕ := (Finset.Icc 1 (2 * r)).filter (fun ℓ ↦ x + ℓ • D j ∈ U)
    have hI₀_img : I₀.image (fun ℓ ↦ x + ℓ • D i) = U ∩ oddProg D i r x := by
      ext y
      simp only [I₀, oddProg_def, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      exact ⟨by rintro ⟨ℓ, ⟨hℓ, hy⟩, rfl⟩; exact ⟨hy, ℓ, hℓ, rfl⟩,
        by rintro ⟨hy, ℓ, hℓ, rfl⟩; exact ⟨ℓ, ⟨hℓ, hy⟩, rfl⟩⟩
    have hJ₀_img : J₀.image (fun ℓ ↦ x + ℓ • D j) = U ∩ oddProg D j r x := by
      ext y
      simp only [J₀, oddProg_def, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      exact ⟨by rintro ⟨ℓ, ⟨hℓ, hy⟩, rfl⟩; exact ⟨hy, ℓ, hℓ, rfl⟩,
        by rintro ⟨hy, ℓ, hℓ, rfl⟩; exact ⟨ℓ, ⟨hℓ, hy⟩, rfl⟩⟩
    have hI₀_sub : I₀ ⊆ Finset.Icc 1 (2 * r) := Finset.filter_subset _ _
    have hJ₀_sub : J₀ ⊆ Finset.Icc 1 (2 * r) := Finset.filter_subset _ _
    have hI₀_card : #I₀ = r := by
      rw [← Finset.card_image_of_injOn (hinj1.mono hI₀_sub), hI₀_img, hcond.1]
    have hJ₀_card : #J₀ = r := by
      rw [← Finset.card_image_of_injOn (hinj2.mono hJ₀_sub), hJ₀_img, hcond.2]
    have hIJ_mem : (I₀, J₀) ∈
        ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ ((Finset.Icc 1 (2 * r)).powersetCard r) :=
      Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hI₀_sub, hI₀_card⟩,
         Finset.mem_powersetCard.mpr ⟨hJ₀_sub, hJ₀_card⟩⟩
    have hinc_sub : (pairHypergraph D r i R).inc (j, x, I₀, J₀) ⊆ U := by
      have hc : j ∈ R ∧ #(oddPairProg D i j r 0) = 4 * r ∧
          I₀ ⊆ Finset.Icc 1 (2 * r) ∧ #I₀ = r ∧
          J₀ ⊆ Finset.Icc 1 (2 * r) ∧ #J₀ = r :=
        ⟨hj_mem.1, hj_mem.2, hI₀_sub, hI₀_card, hJ₀_sub, hJ₀_card⟩
      rw [pairHypergraph_inc, ite_eq_left hc, hI₀_img, hJ₀_img]
      exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hterm_one :
        (1 : ℝ) * ∏ v ∈ (pairHypergraph D r i R).inc (j, x, I₀, J₀),
          (if v ∈ U then (1 : ℝ) else 0) = 1 := by
      rw [one_mul]
      exact Finset.prod_eq_one fun v hv ↦ ite_eq_left (hinc_sub hv)
    calc
      (1 : ℝ) = (1 : ℝ) * ∏ v ∈ (pairHypergraph D r i R).inc (j, x, I₀, J₀),
          (if v ∈ U then (1 : ℝ) else 0) := hterm_one.symm
      _ ≤ ∑ p ∈ ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ
              ((Finset.Icc 1 (2 * r)).powersetCard r),
            (1 : ℝ) * ∏ v ∈ (pairHypergraph D r i R).inc (j, x, p.1, p.2),
              (if v ∈ U then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun p : Finset ℕ × Finset ℕ ↦ (1 : ℝ) *
              ∏ v ∈ (pairHypergraph D r i R).inc (j, x, p.1, p.2),
                if v ∈ U then (1 : ℝ) else 0)
            (fun _ _ ↦ mul_nonneg zero_le_one
              (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
            hIJ_mem
  · rw [ite_eq_right hcond]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

private lemma one_le_log_of_eight_le {N : ℕ} (hN8 : 8 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h1 : Real.exp 1 ≤ (N : ℝ) := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) h1

private lemma maxPolyExp_pairHypergraph_bounds
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (D : Fin m → G) (i : Fin m) (R : Finset (Fin m)) {r s : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime (Fintype.card G) (2 * r).factorial)
    (hN8 : 8 ≤ Fintype.card G) (h3s : 3 * s ≤ Fintype.card G)
    (hs_le : (s : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))
    (hm_ge : (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (m : ℝ))
    (hmult : ∀ x : G, x ≠ 0 →
      ∑ j : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
        (if ℓ • D j = x then (1 : ℝ) else 0) ≤ 24 * (r : ℝ) * Real.log (Fintype.card G : ℝ))
    (hne_edges : (pairHypergraph D r i R).edges.Nonempty) :
    let p : Set.Icc (0 : ℝ) 1 := ⟨2 * (s : ℝ) / (Fintype.card G : ℝ), by positivity, by
      rw [div_le_one (by exact_mod_cast (by omega : 0 < Fintype.card G))]
      exact_mod_cast (by omega : 2 * s ≤ Fintype.card G)⟩
    0 < ProbabilityTheory.maxPolyExp (pairHypergraph D r i R) (fun _ ↦ 1) p ∧
      ProbabilityTheory.maxPolyExp (pairHypergraph D r i R) (fun _ ↦ 1) p ≤
        192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
          ((m : ℝ) / (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) *
          Real.log (Fintype.card G : ℝ) := by
  intro p
  let N : ℕ := Fintype.card G
  let H := pairHypergraph D r i R
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hp_pos : 0 ≤ (p : ℝ) := p.2.1
  have hp_le1 : (p : ℝ) ≤ 1 := p.2.2
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_eight_le hN8
  have hk_r : ((2 * r + 1 : ℕ) : ℝ) = 2 * (r : ℝ) + 1 := by push_cast; ring
  have hk_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  have hNrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hm_div_ge1 : 1 ≤ (m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
    (one_le_div hNrpow_pos).mpr hm_ge
  have hch_pos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  have hM_nn : (0 : ℝ) ≤ 192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) *
      (Nat.choose (2 * r) r : ℝ) ^ 2 := by positivity
  let M : ℝ := 192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2
  let bound : ℝ :=
    M * ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * Real.log (N : ℝ)
  have hbound_nn : 0 ≤ bound := by dsimp only [bound]; positivity
  have hpos : 0 < ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p := by
    obtain ⟨e₀, he₀⟩ := hne_edges
    let A₀ : Finset G := H.inc e₀
    have hA₀_exp : (1 : ℝ) ≤ ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p A₀ := by
      rw [ProbabilityTheory.hypergraphPolyPartialExp_def]
      calc
        (1 : ℝ) = (1 : ℝ) * (p : ℝ) ^ #(H.inc e₀ \ A₀) := by simp [A₀]
        _ ≤ ∑ e ∈ H.edges.filter (fun e ↦ A₀ ⊆ H.inc e),
              (1 : ℝ) * (p : ℝ) ^ #(H.inc e \ A₀) :=
            Finset.single_le_sum (f := fun e ↦ (1 : ℝ) * (p : ℝ) ^ #(H.inc e \ A₀))
              (fun _ _ ↦ by positivity) (Finset.mem_filter.mpr ⟨he₀, Subset.rfl⟩)
    exact (zero_lt_one.trans_le hA₀_exp).trans_le
      (ProbabilityTheory.hypergraphPolyPartialExp_le_maxPolyExp p A₀ (fun _ _ ↦ zero_le_one))
  have hsN_div_le : (s : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(2 / ((2 * r + 1 : ℕ) : ℝ))) := by
    have h1 : (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) / (N : ℝ) =
        (N : ℝ) ^ (-(2 / ((2 * r + 1 : ℕ) : ℝ))) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_sub hN_pos]
      congr 1; ring
    exact h1 ▸ div_le_div_of_nonneg_right hs_le hN_pos.le
  have hmax_le : ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p ≤ bound := by
    rw [ProbabilityTheory.maxPolyExp_def]
    refine Finset.sup'_le _ _ fun q _ ↦ ?_
    rw [ProbabilityTheory.maxPartialExp_def]
    split_ifs with hne
    · refine Finset.sup'_le _ _ fun A hA ↦ ?_
      have hA_card : #A = q := (Finset.mem_powersetCard.mp hA).2
      rcases Nat.eq_zero_or_pos #A with h0 | hposA
      · have hAe : A = ∅ := Finset.card_eq_zero.mp h0
        subst hAe
        rw [ProbabilityTheory.hypergraphPolyPartialExp_def,
          Finset.filter_true_of_mem (fun _ _ ↦ Finset.empty_subset _)]
        have hterm : ∀ e ∈ H.edges, (1 : ℝ) * (p : ℝ) ^ #(H.inc e \ ∅) = (p : ℝ) ^ (2 * r) :=
          fun e he ↦ by rw [Finset.sdiff_empty, one_mul, card_pairHypergraph_inc D r i R he]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have hcardR : #(R.filter fun j ↦ #(oddPairProg D i j r 0) = 4 * r) ≤ m :=
          ((Finset.card_le_card (Finset.filter_subset _ R)).trans
            (Finset.card_le_univ R)).trans_eq (Fintype.card_fin m)
        have hcardE : #H.edges ≤ m * N * (Nat.choose (2 * r) r) ^ 2 := by
          dsimp only [H, N]
          rw [pairHypergraph_edges, Finset.card_product, Finset.card_product, Finset.card_product,
            Finset.card_univ, Finset.card_powersetCard, Nat.card_Icc]
          have hcc : 2 * r + 1 - 1 = 2 * r := by omega
          rw [hcc, ← sq, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcardR)
        have hN_pow : (N : ℝ) * ((s : ℝ) / (N : ℝ)) ^ (2 * r) ≤
            ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := by
          have hpow := pow_le_pow_left₀ (by positivity) hsN_div_le (2 * r)
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at hpow
          have hmul : (N : ℝ) * (N : ℝ) ^ (-(2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ)) =
              ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := by
            conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos, ← Real.rpow_neg hN_pos.le]
            congr 1
            have hden : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            rw [Nat.cast_mul, Nat.cast_ofNat, hk_r]
            field_simp [show 2 * (r : ℝ) + 1 ≠ 0 by positivity]
            ring
          calc
            (N : ℝ) * ((s : ℝ) / (N : ℝ)) ^ (2 * r)
              ≤ (N : ℝ) * (N : ℝ) ^ (-(2 / ((2 * r + 1 : ℕ) : ℝ)) * ((2 * r : ℕ) : ℝ)) := by
                gcongr
            _ = ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := hmul
        have hp_eq : (p : ℝ) ^ (2 * r) = (2 : ℝ) ^ (2 * r) * ((s : ℝ) / (N : ℝ)) ^ (2 * r) := by
          change (2 * (s : ℝ) / (N : ℝ)) ^ (2 * r) = _
          rw [mul_div_assoc, mul_pow]
        have hr4_ge : (1 : ℝ) ≤ 192 * (r : ℝ) ^ 4 := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have hr4 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ hr1
          linarith
        calc
          (#H.edges : ℝ) * (p : ℝ) ^ (2 * r)
            ≤ ((m : ℝ) * (N : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2) * (p : ℝ) ^ (2 * r) := by
              gcongr; exact_mod_cast hcardE
          _ = (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 * (m : ℝ) *
                ((N : ℝ) * ((s : ℝ) / (N : ℝ)) ^ (2 * r)) := by
              rw [hp_eq]; ring
          _ ≤ (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 * (m : ℝ) *
                ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := by gcongr
          _ = 1 * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
                ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * 1 := by
              rw [div_eq_mul_inv]; ring
          _ ≤ (192 * (r : ℝ) ^ 4) * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
                ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * Real.log (N : ℝ) := by
              gcongr
          _ = bound := by dsimp only [bound, M]
      · by_cases hAr : #A ≤ r
        · obtain ⟨v, hvA⟩ := Finset.card_pos.mp hposA
          let X1 : Finset (Fin m × G) :=
            R ×ˢ ((Finset.Icc 1 (2 * r)).image fun ℓ ↦ v - ℓ • D i)
          let X2 : Finset (Fin m × G) :=
            (R ×ˢ Finset.Icc 1 (2 * r)).image fun p' ↦ (p'.1, v - p'.2 • D p'.1)
          let φ : Fin m × G × Finset ℕ × Finset ℕ → (Fin m × G) × Finset ℕ × Finset ℕ :=
            fun e ↦ ((e.1, e.2.1), e.2.2.1, e.2.2.2)
          have hφ_inj : Set.InjOn φ (H.edges.filter (fun e ↦ A ⊆ H.inc e) : Set _) := by
            rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
            simp only [φ, Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            rfl
          let tgt1 : Finset ((Fin m × G) × Finset ℕ × Finset ℕ) :=
            (X1 ∪ X2) ×ˢ ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ
              ((Finset.Icc 1 (2 * r)).powersetCard r)
          have hsub : Set.MapsTo φ (H.edges.filter (fun e ↦ A ⊆ H.inc e) : Set _)
              (tgt1 : Set _) := by
            intro e he
            rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heE, hAe⟩
            rcases mem_pairHypergraph_edges_iff.mp heE with ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
            have hc_e : e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
                e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
                e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r :=
              ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
            have hv_inc := hAe hvA
            rw [pairHypergraph_inc, ite_eq_left hc_e, Finset.mem_union] at hv_inc
            refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨hIsub, hIc⟩,
               Finset.mem_powersetCard.mpr ⟨hJsub, hJc⟩⟩⟩)
            rcases hv_inc with hv1 | hv2
            · rcases Finset.mem_image.mp hv1 with ⟨ℓ, hℓI, hℓeq⟩
              refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hjR,
                Finset.mem_image.mpr ⟨ℓ, hIsub hℓI, (eq_sub_of_add_eq hℓeq).symm⟩⟩)
            · rcases Finset.mem_image.mp hv2 with ⟨ℓ, hℓJ, hℓeq⟩
              refine Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨(e.1, ℓ), Finset.mem_product.mpr ⟨hjR, hJsub hℓJ⟩, ?_⟩)
              exact Prod.ext rfl (eq_sub_of_add_eq hℓeq).symm
          have hX1_card : #X1 ≤ m * (2 * r) := by
            have hR : #R ≤ m := (Finset.card_le_univ R).trans_eq (Fintype.card_fin m)
            have hI : #((Finset.Icc 1 (2 * r)).image fun ℓ ↦ v - ℓ • D i) ≤ 2 * r :=
              Finset.card_image_le.trans (by simp [Nat.card_Icc])
            rw [Finset.card_product]; exact Nat.mul_le_mul hR hI
          have hX2_card : #X2 ≤ m * (2 * r) := by
            have hR : #R ≤ m := (Finset.card_le_univ R).trans_eq (Fintype.card_fin m)
            refine Finset.card_image_le.trans ?_
            rw [Finset.card_product, Nat.card_Icc]
            exact Nat.mul_le_mul hR (by omega)
          have hfilt_card : #(H.edges.filter (fun e ↦ A ⊆ H.inc e)) ≤
              4 * r * m * (Nat.choose (2 * r) r) ^ 2 := by
            refine (Finset.card_le_card_of_injOn φ hsub hφ_inj).trans ?_
            dsimp only [tgt1]
            rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
              Nat.card_Icc, show 2 * r + 1 - 1 = 2 * r by omega]
            have hu : #(X1 ∪ X2) ≤ 4 * r * m := by
              refine (Finset.card_union_le X1 X2).trans ?_
              linarith [hX1_card, hX2_card]
            rw [← sq]
            exact Nat.mul_le_mul_right _ hu
          have hp_pow_le : ∀ e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e),
              (p : ℝ) ^ #(H.inc e \ A) ≤ (p : ℝ) ^ r := fun e he ↦ by
            have heE := (Finset.mem_filter.mp he).1
            have hAe := (Finset.mem_filter.mp he).2
            have hcard_sdiff : r ≤ #(H.inc e \ A) := by
              rw [Finset.card_sdiff_of_subset hAe, card_pairHypergraph_inc D r i R heE]
              omega
            exact pow_le_pow_of_le_one hp_pos hp_le1 hcard_sdiff
          have hpr_le : (p : ℝ) ^ r ≤
              (2 : ℝ) ^ r * ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := by
            have hp_eq : (p : ℝ) ^ r = (2 : ℝ) ^ r * ((s : ℝ) / (N : ℝ)) ^ r := by
              change (2 * (s : ℝ) / (N : ℝ)) ^ r = _; rw [mul_div_assoc, mul_pow]
            have hpow := pow_le_pow_left₀ (by positivity) hsN_div_le r
            rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at hpow
            have hexp_le : -(2 / ((2 * r + 1 : ℕ) : ℝ)) * (r : ℝ) ≤
                -(1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) := by
              rw [hk_r]
              have hden : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
              rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hden]
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              have h1 : (1 - 2 / (2 * (r : ℝ) + 1)) * (2 * (r : ℝ) + 1) = 2 * (r : ℝ) - 1 := by
                field_simp [hden.ne']; ring
              linarith
            have hrpow_mono :
                (N : ℝ) ^ (-(2 / ((2 * r + 1 : ℕ) : ℝ)) * ((r : ℕ) : ℝ)) ≤
                  ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹ := by
              rw [← Real.rpow_neg hN_pos.le]
              exact Real.rpow_le_rpow_of_exponent_le hN1 hexp_le
            rw [hp_eq]
            exact mul_le_mul_of_nonneg_left (hpow.trans hrpow_mono) (by positivity)
          have h4r_le : 4 * (r : ℝ) * (2 : ℝ) ^ r ≤ 192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (2 * r) :=
              pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 2 * r)
            have hr4 : (r : ℝ) ≤ (r : ℝ) ^ 4 := le_self_pow₀ hr1 (by norm_num)
            have h4r4 : 4 * (r : ℝ) ≤ 192 * (r : ℝ) ^ 4 := by linarith
            exact mul_le_mul h4r4 h2pow (by positivity) (by positivity)
          calc
            ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p A
              ≤ ∑ _e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), (p : ℝ) ^ r := by
                rw [ProbabilityTheory.hypergraphPolyPartialExp_def]
                refine Finset.sum_le_sum fun e he ↦ ?_
                rw [one_mul]; exact hp_pow_le e he
            _ = (#(H.edges.filter (fun e ↦ A ⊆ H.inc e)) : ℝ) * (p : ℝ) ^ r := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (4 * (r : ℝ) * (m : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2) *
                  ((2 : ℝ) ^ r * ((N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)))⁻¹) := by
                refine mul_le_mul ?_ hpr_le (by positivity) (by positivity)
                exact_mod_cast hfilt_card
            _ = (4 * (r : ℝ) * (2 : ℝ) ^ r) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
                  ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * 1 := by
                rw [div_eq_mul_inv]; ring
            _ ≤ (192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r)) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
                  ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * Real.log (N : ℝ) := by
                gcongr
            _ = bound := by dsimp only [bound, M]
        · by_cases hA2r : #A ≤ 2 * r
          · have hAr1 : r + 1 ≤ #A := by omega
            let Jof : G → Finset (Fin m) := fun y ↦ @Finset.filter (Fin m)
              (fun j : Fin m ↦ ∃ ℓ₂ ∈ Finset.Icc 1 (2 * r), (ℓ₂ : ℤ) • D j = y)
              (Classical.decPred _) Finset.univ
            have mem_Jof : ∀ y j, j ∈ Jof y ↔
                ∃ ℓ₂ ∈ Finset.Icc 1 (2 * r), (ℓ₂ : ℤ) • D j = y := fun y j ↦ by
              simp [Jof]
            have hJof_le : ∀ {y : G}, y ≠ 0 → (#(Jof y) : ℝ) ≤ 24 * (r : ℝ) * Real.log (N : ℝ) :=
              fun {y} hy0 ↦ by
              have hpt : ∀ j ∈ Jof y, (1 : ℝ) ≤
                  ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
                    if ℓ • D j = y then (1 : ℝ) else 0 := fun j hj ↦ by
                rcases (mem_Jof y j).mp hj with ⟨ℓ₂, hℓ₂, heq⟩
                have hℓ₂_mem : (ℓ₂ : ℤ) ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)) := by
                  rw [Finset.mem_Icc] at hℓ₂ ⊢; omega
                refine le_trans ?_ (Finset.single_le_sum
                  (fun _ _ ↦ by split_ifs <;> norm_num) hℓ₂_mem)
                simp [heq]
              calc
                (#(Jof y) : ℝ) = ∑ _j ∈ Jof y, (1 : ℝ) := by simp
                _ ≤ ∑ j ∈ Jof y, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
                      if ℓ • D j = y then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum fun j hj ↦ hpt j hj
                _ ≤ ∑ j : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
                      if ℓ • D j = y then (1 : ℝ) else 0 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
                      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
                _ ≤ 24 * (r : ℝ) * Real.log (N : ℝ) := hmult y hy0
            let GoodPairs : Finset (Fin m × G) :=
              A.biUnion fun a ↦ A.biUnion fun b ↦ (Finset.Icc 1 (2 * r)).biUnion fun ℓ₁ ↦
                let x := a - ℓ₁ • D i
                if b - x = 0 then ∅ else (Jof (b - x)).image fun j ↦ (j, x)
            have hGoodPairs_card : (#GoodPairs : ℝ) ≤ 192 * (r : ℝ) ^ 4 * Real.log (N : ℝ) := by
              have hstep1 : (#GoodPairs : ℝ) ≤
                  ∑ _a ∈ A, ∑ _b ∈ A, ∑ _ℓ₁ ∈ Finset.Icc 1 (2 * r),
                    (24 * (r : ℝ) * Real.log (N : ℝ)) := by
                have hnat : #GoodPairs ≤ ∑ a ∈ A, ∑ b ∈ A, ∑ ℓ₁ ∈ Finset.Icc 1 (2 * r),
                    #(let x := a - ℓ₁ • D i
                      if b - x = 0 then ∅ else (Jof (b - x)).image fun j ↦ (j, x)) := by
                  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ ↦ ?_)
                  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ ?_)
                  exact Finset.card_biUnion_le
                refine (Nat.cast_le.mpr hnat).trans ?_
                push_cast
                refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
                  Finset.sum_le_sum fun ℓ₁ _ ↦ ?_
                split_ifs with h0
                · rw [Finset.card_empty, Nat.cast_zero]; positivity
                · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hJof_le h0)
              have hA_le : (#A : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hA2r
              have hIcc_card : (#(Finset.Icc 1 (2 * r)) : ℝ) = 2 * (r : ℝ) := by
                rw [Nat.card_Icc, show 2 * r + 1 - 1 = 2 * r by omega]; push_cast; ring
              calc
                (#GoodPairs : ℝ)
                  ≤ (#A : ℝ) * ((#A : ℝ) * (#(Finset.Icc 1 (2 * r)) : ℝ) *
                      (24 * (r : ℝ) * Real.log (N : ℝ))) := by
                    refine hstep1.trans_eq ?_
                    simp only [Finset.sum_const, nsmul_eq_mul]; ring
                _ ≤ (2 * (r : ℝ)) * ((2 * (r : ℝ)) * (2 * (r : ℝ)) *
                      (24 * (r : ℝ) * Real.log (N : ℝ))) := by
                    rw [hIcc_card]; gcongr
                _ = 192 * (r : ℝ) ^ 4 * Real.log (N : ℝ) := by ring
            let φ : Fin m × G × Finset ℕ × Finset ℕ → (Fin m × G) × Finset ℕ × Finset ℕ :=
              fun e ↦ ((e.1, e.2.1), e.2.2.1, e.2.2.2)
            have hφ_inj : Set.InjOn φ (H.edges.filter (fun e ↦ A ⊆ H.inc e) : Set _) := by
              rintro ⟨a, b, c, d⟩ _ ⟨a', b', c', d'⟩ _ h
              simp only [φ, Prod.mk.injEq] at h
              rcases h with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              rfl
            let tgt2 : Finset ((Fin m × G) × Finset ℕ × Finset ℕ) :=
              GoodPairs ×ˢ ((Finset.Icc 1 (2 * r)).powersetCard r) ×ˢ
                ((Finset.Icc 1 (2 * r)).powersetCard r)
            have hsub : Set.MapsTo φ (H.edges.filter (fun e ↦ A ⊆ H.inc e) : Set _)
                (tgt2 : Set _) := by
              intro e he
              rcases Finset.mem_filter.mp (Finset.mem_coe.mp he) with ⟨heE, hAe⟩
              rcases mem_pairHypergraph_edges_iff.mp heE with
                ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
              have hc_e : e.1 ∈ R ∧ #(oddPairProg D i e.1 r 0) = 4 * r ∧
                  e.2.2.1 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.1 = r ∧
                  e.2.2.2 ⊆ Finset.Icc 1 (2 * r) ∧ #e.2.2.2 = r :=
                ⟨hjR, hpair, hIsub, hIc, hJsub, hJc⟩
              have hinc_eq : H.inc e =
                  (e.2.2.1.image fun ℓ ↦ e.2.1 + ℓ • D i) ∪
                    (e.2.2.2.image fun ℓ ↦ e.2.1 + ℓ • D e.1) := by
                rw [pairHypergraph_inc, ite_eq_left hc_e]
              have hAne1 : (A ∩ e.2.2.1.image (fun ℓ ↦ e.2.1 + ℓ • D i)).Nonempty := by
                by_contra hemp1
                rw [Finset.not_nonempty_iff_eq_empty] at hemp1
                have hsubJ : A ⊆ e.2.2.2.image (fun ℓ ↦ e.2.1 + ℓ • D e.1) := fun y hyA ↦ by
                  have hy := hinc_eq ▸ hAe hyA
                  rcases Finset.mem_union.mp hy with h1 | h2
                  · exact absurd (Finset.mem_inter.mpr ⟨hyA, h1⟩)
                      (hemp1 ▸ Finset.notMem_empty y)
                  · exact h2
                have hle := (Finset.card_le_card hsubJ).trans (Finset.card_image_le.trans hJc.le)
                omega
              have hAne2 : (A ∩ e.2.2.2.image (fun ℓ ↦ e.2.1 + ℓ • D e.1)).Nonempty := by
                by_contra hemp2
                rw [Finset.not_nonempty_iff_eq_empty] at hemp2
                have hsubI : A ⊆ e.2.2.1.image (fun ℓ ↦ e.2.1 + ℓ • D i) := fun y hyA ↦ by
                  have hy := hinc_eq ▸ hAe hyA
                  rcases Finset.mem_union.mp hy with h1 | h2
                  · exact h1
                  · exact absurd (Finset.mem_inter.mpr ⟨hyA, h2⟩)
                      (hemp2 ▸ Finset.notMem_empty y)
                have hle := (Finset.card_le_card hsubI).trans (Finset.card_image_le.trans hIc.le)
                omega
              obtain ⟨a, ha⟩ := hAne1
              obtain ⟨b, hb⟩ := hAne2
              rcases Finset.mem_inter.mp ha with ⟨haA, haImg⟩
              rcases Finset.mem_inter.mp hb with ⟨hbA, hbImg⟩
              rcases Finset.mem_image.mp haImg with ⟨ℓ₁, hℓ₁, ha_eq⟩
              rcases Finset.mem_image.mp hbImg with ⟨ℓ₂, hℓ₂, hb_eq⟩
              have hx_eq : e.2.1 = a - ℓ₁ • D i := eq_sub_of_add_eq ha_eq
              have hby_eq : b - e.2.1 = (ℓ₂ : ℤ) • D e.1 := by
                rw [← hb_eq, add_sub_cancel_left, natCast_zsmul]
              have hby_ne : b - e.2.1 ≠ 0 := by
                rw [hby_eq]
                exact ne_zero_of_oddPairProg_card hcop hpair (hJsub hℓ₂)
              have hj_mem : e.1 ∈ Jof (b - e.2.1) := (mem_Jof (b - e.2.1) e.1).mpr
                ⟨ℓ₂, hJsub hℓ₂, hby_eq.symm⟩
              have hgp : (e.1, e.2.1) ∈ GoodPairs := by
                refine Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_biUnion.mpr ⟨b, hbA,
                  Finset.mem_biUnion.mpr ⟨ℓ₁, hIsub hℓ₁, ?_⟩⟩⟩
                dsimp only
                rw [← hx_eq, ite_eq_right hby_ne]
                exact Finset.mem_image.mpr ⟨e.1, hj_mem, rfl⟩
              exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hgp, Finset.mem_product.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨hIsub, hIc⟩,
                 Finset.mem_powersetCard.mpr ⟨hJsub, hJc⟩⟩⟩)
            have hfilt_card : (#(H.edges.filter (fun e ↦ A ⊆ H.inc e)) : ℝ) ≤
                192 * (r : ℝ) ^ 4 * (Nat.choose (2 * r) r : ℝ) ^ 2 * Real.log (N : ℝ) := by
              have hnat : #(H.edges.filter (fun e ↦ A ⊆ H.inc e)) ≤
                  #GoodPairs * (Nat.choose (2 * r) r) ^ 2 := by
                refine (Finset.card_le_card_of_injOn φ hsub hφ_inj).trans ?_
                dsimp only [tgt2]
                rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard,
                  Nat.card_Icc, show 2 * r + 1 - 1 = 2 * r by omega, ← sq]
              calc
                (#(H.edges.filter (fun e ↦ A ⊆ H.inc e)) : ℝ)
                  ≤ (#GoodPairs : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by exact_mod_cast hnat
                _ ≤ (192 * (r : ℝ) ^ 4 * Real.log (N : ℝ)) * (Nat.choose (2 * r) r : ℝ) ^ 2 := by
                    gcongr
                _ = 192 * (r : ℝ) ^ 4 * (Nat.choose (2 * r) r : ℝ) ^ 2 * Real.log (N : ℝ) := by
                    ring
            have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * r) := one_le_pow₀ (by norm_num)
            calc
              ProbabilityTheory.hypergraphPolyPartialExp H (fun _ ↦ 1) p A
                ≤ ∑ _e ∈ H.edges.filter (fun e ↦ A ⊆ H.inc e), (1 : ℝ) := by
                  rw [ProbabilityTheory.hypergraphPolyPartialExp_def]
                  refine Finset.sum_le_sum fun e _ ↦ ?_
                  rw [one_mul]; exact pow_le_one₀ hp_pos hp_le1
              _ = (#(H.edges.filter (fun e ↦ A ⊆ H.inc e)) : ℝ) := by simp
              _ ≤ 192 * (r : ℝ) ^ 4 * (Nat.choose (2 * r) r : ℝ) ^ 2 * Real.log (N : ℝ) :=
                  hfilt_card
              _ = 192 * (r : ℝ) ^ 4 * 1 * (Nat.choose (2 * r) r : ℝ) ^ 2 * 1 *
                    Real.log (N : ℝ) := by ring
              _ ≤ 192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2 *
                    ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) * Real.log (N : ℝ) := by
                  gcongr
          · have hemp : H.edges.filter (fun e ↦ A ⊆ H.inc e) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              have hle := (Finset.mem_filter.mp he).2
              have hc := card_pairHypergraph_inc D r i R (Finset.mem_filter.mp he).1
              have hcard_le := (Finset.card_le_card hle).trans_eq hc
              omega
            rw [ProbabilityTheory.hypergraphPolyPartialExp_def, hemp, Finset.sum_empty]
            exact hbound_nn
    · exact hbound_nn
  exact ⟨hpos, hmax_le⟩

/-- **Unsigned row-weight pruning upper-tail bound (`lem:prune`)**: when
`m ≥ |G| ^ (1 - 2 / (2 * r + 1))` and `D` satisfies the nonzero-difference multiplicity bound
`≤ 24 r log |G|`, the fraction of `s`-element subsets `U ⊆ G` with unsigned row weight
`oddRowWeight D r R i U ≥ C_odd * (log |G|)^(2r+1) * (m / |G|^(1 - 2/(2r+1)))` is at most
`C'_tail / |G|^4`. -/
theorem oddRowWeight_prune_tail (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_odd C'_tail : ℝ, 0 < C_odd ∧ 0 < C'_tail ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
        {m : ℕ} (D : Fin m → G) (i : Fin m) (R : Finset (Fin m)),
        Nat.Coprime (Fintype.card G) (2 * r).factorial →
        ∀ {s : ℕ}, 8 ≤ Fintype.card G → 9 ≤ s → 3 * s ≤ Fintype.card G →
        (s : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) →
        (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (m : ℝ) →
        (∀ x : G, x ≠ 0 →
          ∑ j : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
            (if ℓ • D j = x then (1 : ℝ) else 0) ≤
              24 * (r : ℝ) * Real.log (Fintype.card G : ℝ)) →
        ((Nat.choose (Fintype.card G) s : ℝ)⁻¹ *
          (((Finset.univ : Finset G).powersetCard s).filter
            (fun U ↦ C_odd * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
              ((m : ℝ) / (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
              oddRowWeight D r R i U)).card : ℝ) ≤
          C'_tail / (Fintype.card G : ℝ) ^ 4 := by
  obtain ⟨C, C', hC, hC', htail⟩ :=
    ProbabilityTheory.uniformSubset_hypergraphPoly_tail_of_pos (2 * r)
  let M : ℝ := 192 * (r : ℝ) ^ 4 * (2 : ℝ) ^ (2 * r) * (Nat.choose (2 * r) r : ℝ) ^ 2
  have hch_pos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨C * M, C', mul_pos hC hM_pos, hC', ?_⟩
  intro G _ _ _ m D i R hcop s hN8 hs9 h3s hs_le hm_ge hmult
  let N : ℕ := Fintype.card G
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNrpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos hN_pos _
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hNrpow_pos hm_ge
  let H := pairHypergraph D r i R
  by_cases hne : H.edges.Nonempty
  · let p : Set.Icc (0 : ℝ) 1 := ⟨2 * (s : ℝ) / (N : ℝ), by positivity, by
      rw [div_le_one hN_pos]; exact_mod_cast (by omega : 2 * s ≤ N)⟩
    have hp_low : 16 / (N : ℝ) < (p : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast (by omega : 16 < 2 * s)) hN_pos
    have hp_high : (p : ℝ) < 1 := by
      change 2 * (s : ℝ) / (N : ℝ) < 1
      rw [div_lt_one hN_pos]; exact_mod_cast (by omega : 2 * s < N)
    have ht : (s : ℝ) ≤ (p : ℝ) * (N : ℝ) / 2 := by
      change (s : ℝ) ≤ (2 * (s : ℝ) / (N : ℝ)) * (N : ℝ) / 2
      field_simp [hN_pos.ne']; rfl
    have hpoly_bounds := maxPolyExp_pairHypergraph_bounds D i R hr hcop hN8 h3s hs_le hm_ge
      hmult hne
    have htail_H := htail H (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      (fun e he ↦ (card_pairHypergraph_inc D r i R he).le)
      (pairHypergraph_verts D r i R) (by omega) p hp_low hp_high hpoly_bounds.1 ht
    have hcard_le :
        (((Finset.univ : Finset G).powersetCard s).filter
            (fun U ↦ C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
              ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
              oddRowWeight D r R i U)).card ≤
          ((Finset.univ.powersetCard s).filter fun U ↦
            C * (Real.log (N : ℝ)) ^ (2 * r) *
              ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p ≤
              ProbabilityTheory.hypergraphPoly H (fun _ ↦ 1)
                (fun v ↦ if v ∈ U then 1 else 0)).card := by
      refine Finset.card_le_card fun U hU ↦ ?_
      rcases Finset.mem_filter.mp hU with ⟨hUs, hU_ge⟩
      refine Finset.mem_filter.mpr ⟨hUs, ?_⟩
      have h1 : C * (Real.log (N : ℝ)) ^ (2 * r) *
          ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p ≤
          C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
            ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) := by
        have hrew :
            C * (Real.log (N : ℝ)) ^ (2 * r) *
              (M * ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) *
                Real.log (N : ℝ)) =
              C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
                ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) := by
          rw [pow_succ]; ring
        exact (mul_le_mul_of_nonneg_left hpoly_bounds.2 (by positivity)).trans_eq hrew
      exact h1.trans (hU_ge.trans (oddRowWeight_le_hypergraphPoly D r R i U))
    calc
      ((Nat.choose N s : ℝ)⁻¹ *
          (((Finset.univ : Finset G).powersetCard s).filter
            (fun U ↦ C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
              ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
              oddRowWeight D r R i U)).card : ℝ)
        ≤ (Nat.choose N s : ℝ)⁻¹ *
            (((Finset.univ.powersetCard s).filter fun U ↦
              C * (Real.log (N : ℝ)) ^ (2 * r) *
                ProbabilityTheory.maxPolyExp H (fun _ ↦ 1) p ≤
                ProbabilityTheory.hypergraphPoly H (fun _ ↦ 1)
                  (fun v ↦ if v ∈ U then 1 else 0)).card : ℝ) := by gcongr
      _ ≤ C' / (N : ℝ) ^ 4 := htail_H
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfilt_empty :
        (((Finset.univ : Finset G).powersetCard s).filter
          (fun U ↦ C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
            ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
            oddRowWeight D r R i U)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro U hU
      have hfiltR : R.filter (fun j ↦ #(oddPairProg D i j r 0) = 4 * r) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have hI : (Finset.Icc 1 (2 * r)).powersetCard r |>.Nonempty :=
          Finset.powersetCard_nonempty.mpr (by rw [Nat.card_Icc]; omega)
        obtain ⟨I₀, hI₀⟩ := hI
        have he_mem : (j, (0 : G), I₀, I₀) ∈ H.edges := by
          dsimp only [H]
          rw [pairHypergraph_edges]
          exact Finset.mem_product.mpr ⟨hj, Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_product.mpr ⟨hI₀, hI₀⟩⟩⟩
        rw [hne] at he_mem
        exact Finset.notMem_empty _ he_mem
      have hrow_eq0 : oddRowWeight D r R i U = 0 := by
        rw [oddRowWeight_def, hfiltR, Finset.sum_empty]
      have hle := (Finset.mem_filter.mp hU).2
      have hthr_pos : 0 < C * M * (Real.log (N : ℝ)) ^ (2 * r + 1) *
          ((m : ℝ) / (N : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) := by positivity
      linarith
    rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- **Row `ℓ¹` pruning upper-tail bound (`pairRowMatrix` corollary of `lem:prune`)**: when
`m ≥ |G| ^ (1 - 2 / (2 * r + 1))` and `D` satisfies the nonzero-difference multiplicity bound
`≤ 24 r log |G|`, the fraction of `s`-element subsets `S` with
`rowL1Norm (pairRowMatrix D r s R τ i) S ≥ C_odd * (log |G|)^(2r+1) * (m / |G|^(1 - 2/(2r+1)))`
is at most `C'_tail / |G|^4`. -/
theorem pairHypergraph_prune_tail (r : ℕ) (hr : 1 ≤ r) :
    ∃ C_odd C'_tail : ℝ, 0 < C_odd ∧ 0 < C'_tail ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
        {m : ℕ} (D : Fin m → G) (i : Fin m) (R : Finset (Fin m)) (τ : R → Bool),
        Nat.Coprime (Fintype.card G) (2 * r).factorial →
        ∀ {s : ℕ}, 8 ≤ Fintype.card G → 9 ≤ s → 3 * s ≤ Fintype.card G →
        (s : ℝ) ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) →
        (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ)) ≤ (m : ℝ) →
        (∀ x : G, x ≠ 0 →
          ∑ j : Fin m, ∑ ℓ ∈ Finset.Icc (-(2 * (r : ℤ))) (2 * (r : ℤ)),
            (if ℓ • D j = x then (1 : ℝ) else 0) ≤
              24 * (r : ℝ) * Real.log (Fintype.card G : ℝ)) →
        ((Nat.choose (Fintype.card G) s : ℝ)⁻¹ *
          ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
            (fun S ↦ C_odd * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
              ((m : ℝ) / (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
              Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S)).card : ℝ) ≤
          C'_tail / (Fintype.card G : ℝ) ^ 4 := by
  obtain ⟨C_odd, C'_tail, hC_odd, hC'_tail, htail⟩ := oddRowWeight_prune_tail r hr
  refine ⟨C_odd, C'_tail, hC_odd, hC'_tail, ?_⟩
  intro G _ _ _ m D i R τ hcop s hN8 hs9 h3s hs_le hm_ge hmult
  have hcard_le :
      ((Finset.univ : Finset ((Finset.univ : Finset G).powersetCard s)).filter
          (fun S ↦ C_odd * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
            ((m : ℝ) / (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
            Matrix.rowL1Norm (pairRowMatrix D r s R τ i) S)).card ≤
        (((Finset.univ : Finset G).powersetCard s).filter
          (fun U ↦ C_odd * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
            ((m : ℝ) / (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r + 1 : ℕ) : ℝ))) ≤
            oddRowWeight D r R i U)).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ fun S₁ _ S₂ _ h ↦ Subtype.ext h
    intro S hS
    exact Finset.mem_filter.mpr ⟨S.2,
      (Finset.mem_filter.mp hS).2.trans (rowL1Norm_pairRowMatrix_le_oddRowWeight D r s R τ i S)⟩
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
      (htail D i R hcop hN8 hs9 h3s hs_le hm_ge hmult)

end Papers.arxiv_2304_03234
