module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02250.AltNuShift
import Mathlib.Algebra.BigOperators.Fin

/-!
# $(\delta, \nu)$-Trees, $(\delta, \nu)$-Right Flushing, and Row Vectors

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ and an increment vector
$\delta = (\delta_1, \dots, \delta_n)$ (`w : Fin n → ℕ` with `hw : IsIncrementVec ν w`), let
$\check{\nu} = (\check{\nu}_0, \delta_1, \dots, \delta_n)$ be the shifted path (`checkNu ν w`).
Cutting the Ferrers diagram $F_{\check{\nu}}$ on the left by the boundary path $\hat{\nu}$
determined by the antitone profile $a_y = \sum_{k \ge y} (\nu_{k+1} - \delta_{k+1})$
(`leftProfile`) yields the $(\delta, \nu)$-Ferrers lattice-point set $L_{\delta,\nu}$
(`weightFerrersFinset`), whose maximal pairwise $\check{\nu}$-compatible subsets are the
*$(\delta, \nu)$-trees* (`WeightNuTree`).

This module formalizes Section 4.2 and the row-vector characterization of Section 5.1 from
`arXiv:2305.02250v1` (`alt-nu-tamari.tex`, lines 810–980 and
1003–1026):

- **Left boundary profile & $(\delta, \nu)$-Ferrers shape (`leftProfile`, `IsWeightFerrersPoint`,
  `weightFerrersFinset`)**: proves that `leftProfile` is antitone with top value `0` and satisfies
  $S_{y+1}(\check{\nu}) = S_{y+1}(\nu) + a_y$, recovers $L_{\delta^{\max},\nu} = L_\nu$ at
  $\delta = \delta^{\max}$ (`isWeightFerrersPoint_max`, `weightFerrersFinset_max`), and proves that
  `weightFerrersFinset ν w` is a left-bounded subshape of `ferrersFinset (checkNu ν w)`
  (`weightFerrersFinset_isLeftBoundedShape`) with row cardinality $S_{y+1}(\nu) + 1$.
- **$(\delta, \nu)$-trees as $\check{\nu}$-trees in $L_{\delta,\nu}$ (`WeightNuTree`,
  `WeightNuTree.toNuTree`, `WeightNuTree.equivSubtypeNuTree`)**: proves that $(\delta, \nu)$-trees
  are precisely the $\check{\nu}$-trees contained in $L_{\delta,\nu}$, establishes row/column/height
  APIs, proves closure of $L_{\delta,\nu}$-containment under $\check{\nu}$-rotations
  (`NuTree.mem_weightFerrersFinset_of_rotationStep`), and proves the forward and backward flushing
  inclusions (`NuPath.rightFlush_toCheckNu_subset`,
  `NuTree.exists_leftFlush_of_subset_weightFerrersFinset`).
- **$(\delta, \nu)$-right flushing bijection & row-vector characterization
  (`WeightNuTree.rightFlush`, `WeightNuTree.leftFlush`, `WeightNuTree.rightFlushEquiv`,
  `WeightNuTree.rowCount_injective`, `WeightNuTree.rowCountEquiv`,
  `exists_weightNuTree_rowCount_iff`)**: restricts $\mathrm{flush}_{\check{\nu}}$ to a bijection
  `NuPath ν ≃ WeightNuTree ν w hw` intertwining $\delta$-rotations with $\check{\nu}$-rotations,
  and characterizes $(\delta, \nu)$-trees by their reduced row vectors $r(T) = (r_0, \dots, r_n)$.
- **Rotation lattice of $(\delta, \nu)$-trees (`WeightNuTree.RotationStep`,
  `WeightNuTree.TamariLE`, `WeightNuTreeTamari`, `WeightNuTreeTamari.rightFlushOrderIso`,
  `WeightNuTreeTamari.covBy_iff`)**: defines $\mathrm{Tam}^{\mathrm{tr}}_\nu(\delta)$, proves the
  order isomorphism $\mathrm{Tam}_\nu(\delta) \cong \mathrm{Tam}^{\mathrm{tr}}_\nu(\delta)$ and
  interval realizations in `NuTreeTamari (checkNu ν w)`, transports the bounded lattice structure,
  and characterizes covers as single $\check{\nu}$-rotations.

## Main declarations

- `Papers.arxiv_2305_02250.leftProfile`,
  `Papers.arxiv_2305_02250.prefixSum_checkNu_eq_add_leftProfile`,
  `Papers.arxiv_2305_02250.IsWeightFerrersPoint`, `Papers.arxiv_2305_02250.weightFerrersFinset`,
  `Papers.arxiv_2305_02250.isWeightFerrersPoint_max`,
  `Papers.arxiv_2305_02250.weightFerrersFinset_max`,
  `Papers.arxiv_2305_02250.weightFerrersFinset_isLeftBoundedShape`.
- `Papers.arxiv_2305_02250.WeightNuTree`, `Papers.arxiv_2305_02250.WeightNuTree.toNuTree`,
  `Papers.arxiv_2305_02250.WeightNuTree.equivSubtypeNuTree`,
  `Papers.arxiv_2305_02250.NuTree.mem_weightFerrersFinset_of_rotationStep`,
  `Papers.arxiv_2305_02250.NuPath.rightFlush_toCheckNu_subset`,
  `Papers.arxiv_2305_02250.NuTree.exists_leftFlush_of_subset_weightFerrersFinset`.
- `Papers.arxiv_2305_02250.WeightNuTree.rightFlush`,
  `Papers.arxiv_2305_02250.WeightNuTree.leftFlush`,
  `Papers.arxiv_2305_02250.WeightNuTree.rightFlushEquiv`,
  `Papers.arxiv_2305_02250.WeightNuTree.rowCount_injective`,
  `Papers.arxiv_2305_02250.WeightNuTree.rowCountEquiv`,
  `Papers.arxiv_2305_02250.exists_weightNuTree_rowCount_iff`.
- `Papers.arxiv_2305_02250.WeightNuTree.RotationStep`,
  `Papers.arxiv_2305_02250.WeightNuTree.TamariLE`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari.rightFlushOrderIso`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari.instLattice`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari.orderIsoIciCheckNu`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari.orderIsoIccCheckNu`,
  `Papers.arxiv_2305_02250.WeightNuTreeTamari.covBy_iff`.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
Section 4.2, lines 810–980, and Section 5.1, lines 1003–1026):
- Boundary path $\hat{\nu}$, shape $F_{\delta,\nu}$, lattice points $L_{\delta,\nu}$, and
   (lines 815–895): `leftProfile`, `IsWeightFerrersPoint`,
  `weightFerrersFinset`, `isWeightFerrersPoint_max`, `weightFerrersFinset_max`,
  `weightFerrersFinset_isLeftBoundedShape`, `WeightNuTree`, `WeightNuTree.toNuTree`,
  `WeightNuTree.equivSubtypeNuTree`, `WeightNuTree.card_nodes`.
-  (lines 898–932):
  `NuTree.mem_weightFerrersFinset_of_rotationStep`, `NuPath.rightFlush_bottom_toCheckNu_subset`,
  `NuPath.rightFlush_toCheckNu_subset`, `NuTree.exists_leftFlush_of_subset_weightFerrersFinset`,
  `WeightNuTree.rightFlush`, `WeightNuTree.leftFlush`, `WeightNuTree.rightFlushEquiv`,
  `WeightNuTree.rotationStep_rightFlush_iff`.
- Rotation poset $\mathrm{Tam}^{\mathrm{tr}}_\nu(\delta)$ and isomorphism theorem (lines 960–979):
  `WeightNuTree.RotationStep`, `WeightNuTree.TamariLE`, `WeightNuTreeTamari`,
  `WeightNuTreeTamari.rightFlushOrderIso`, `WeightNuTreeTamari.instLattice`,
  `WeightNuTreeTamari.orderIsoIciCheckNu`, `WeightNuTreeTamari.orderIsoIccCheckNu`,
  `WeightNuTreeTamari.covBy_iff`.
-  items (1)–(3) (lines 1003–1026):
  `WeightNuTree.rowCount`, `WeightNuTree.rowCount_injective`, `WeightNuTree.rowCountEquiv`,
  `exists_weightNuTree_rowCount_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Private Helpers -/

section Helpers

private lemma prefixSum_succ_eq_zero_add_filter {n : ℕ} (v : Fin (n + 1) → ℕ) (y : ℕ) :
    TauCeti.prefixSum (y + 1) v = v 0 + ∑ k : Fin n with k.1 < y, v k.succ := by
  rw [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    ite_eq_left (Nat.zero_lt_succ y), Finset.sum_filter]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.val_succ, Nat.succ_lt_succ_iff]

private lemma sum_fin_split_lt_ge {n : ℕ} (f : Fin n → ℕ) (y : ℕ) :
    ∑ k : Fin n, f k =
      (∑ k : Fin n with k.1 < y, f k) + ∑ k : Fin n with y ≤ k.1, f k := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun k : Fin n ↦ k.1 < y) f]
  congr 2; ext k; simp only [mem_filter, mem_univ, true_and, not_lt]

private lemma prefixSum_last_eq_eastCount {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    TauCeti.prefixSum (n + 1) ν = NuPath.eastCount ν := by
  rw [TauCeti.prefixSum_of_le le_rfl ν, NuPath.eastCount_def]

private lemma card_split_leftmost_nonLeftmost (S SP : Finset (ℕ × ℕ)) :
    SP.card = (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1).card +
        (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1).card := by
  have hunion : SP = (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1) ∪
      (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1) := by
    ext p; simp only [mem_union, mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    by_cases hl : ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1
    · exact Or.inl ⟨hp, hl⟩
    · push Not at hl; exact Or.inr ⟨hp, hl⟩
  have hdisj : Disjoint (SP.filter fun p ↦ ∀ q ∈ S, q.2 = p.2 → p.1 ≤ q.1)
      (SP.filter fun p ↦ ∃ q ∈ S, q.2 = p.2 ∧ q.1 < p.1) :=
    Finset.disjoint_left.mpr fun p hL hR ↦ by
      simp only [mem_filter] at hL hR
      rcases hR.2 with ⟨q, hqS, hqy, hqx⟩; have := hL.2 q hqS hqy; omega
  rw [← card_union_of_disjoint hdisj, ← hunion]

end Helpers

/-! ### Left Boundary Profile and $(\delta, \nu)$-Ferrers Diagram -/

section LeftProfileAndShape

/-- Left boundary profile $a_y = \sum_{k \ge y} (\nu_{k+1} - \delta_{k+1})$ of the
$(\delta, \nu)$-Ferrers diagram at row `y : Fin (n + 1)`. -/
def leftProfile {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (y : Fin (n + 1)) : ℕ :=
  ∑ k : Fin n with y.1 ≤ k.1, (ν k.succ - w k)

/-- Definitional expansion of `leftProfile`. -/
theorem leftProfile_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    leftProfile ν w = fun y ↦ ∑ k : Fin n with y.1 ≤ k.1, (ν k.succ - w k) := rfl

/-- Pointwise evaluation of `leftProfile`. -/
@[grind =] theorem leftProfile_apply {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (y : Fin (n + 1)) :
    leftProfile ν w y = ∑ k : Fin n with y.1 ≤ k.1, (ν k.succ - w k) := rfl

/-- At the top row `Fin.last n`, `leftProfile` vanishes. -/
@[simp, grind =] theorem leftProfile_last {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    leftProfile ν w (Fin.last n) = 0 := by
  rw [leftProfile_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [mem_filter, Fin.val_last] at hk
  exact absurd (lt_of_le_of_lt hk.2 k.isLt) (lt_irrefl n)

/-- Step recursion for `leftProfile` from `r.castSucc` to `r.succ`. -/
theorem leftProfile_castSucc {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (r : Fin n) :
    leftProfile ν w r.castSucc = (ν r.succ - w r) + leftProfile ν w r.succ := by
  rw [leftProfile_apply, leftProfile_apply]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ r.castSucc.1 ≤ k.1) =
      insert r (Finset.univ.filter fun k : Fin n ↦ r.succ.1 ≤ k.1) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_castSucc, Fin.val_succ,
      Fin.ext_iff]; omega
  have hnot : r ∉ Finset.univ.filter fun k : Fin n ↦ r.succ.1 ≤ k.1 := by simp [Fin.val_succ]
  rw [hfilt, Finset.sum_insert hnot]

/-- `leftProfile ν w` is antitone in the row index `y`. -/
theorem antitone_leftProfile {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    Antitone (leftProfile ν w) := by
  intro y₁ y₂ hy
  rw [leftProfile_apply, leftProfile_apply]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  rw [mem_filter] at hk ⊢; exact ⟨hk.1, (Fin.le_def.mp hy).trans hk.2⟩

/-- When `w` is an increment vector for `ν`, the prefix sums of `checkNu ν w` satisfy
`S_{y+1}(\check{\nu}) = S_{y+1}(\nu) + a_y`. -/
theorem prefixSum_checkNu_eq_add_leftProfile {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (y : Fin (n + 1)) :
    TauCeti.prefixSum (y.1 + 1) (checkNu ν w) =
      TauCeti.prefixSum (y.1 + 1) ν + leftProfile ν w y := by
  rw [prefixSum_succ_eq_zero_add_filter (checkNu ν w) y.1,
    prefixSum_succ_eq_zero_add_filter ν y.1, checkNu_zero, leftProfile_apply]
  simp_rw [checkNu_succ]
  have hec : NuPath.eastCount ν =
      ν 0 + ((∑ k : Fin n with k.1 < y.1, ν k.succ) + ∑ k : Fin n with y.1 ≤ k.1, ν k.succ) := by
    rw [NuPath.eastCount_def, Fin.sum_univ_succ, sum_fin_split_lt_ge (fun k ↦ ν k.succ) y.1]
  have hws : ∑ k : Fin n, w k =
      (∑ k : Fin n with k.1 < y.1, w k) + ∑ k : Fin n with y.1 ≤ k.1, w k :=
    sum_fin_split_lt_ge w y.1
  have hsub_sum : (∑ k : Fin n with y.1 ≤ k.1, (ν k.succ - w k)) +
      (∑ k : Fin n with y.1 ≤ k.1, w k) = ∑ k : Fin n with y.1 ≤ k.1, ν k.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hw k)
  have hle_lt : ∑ k : Fin n with k.1 < y.1, w k ≤ ∑ k : Fin n with k.1 < y.1, ν k.succ :=
    Finset.sum_le_sum fun k _ ↦ hw k
  omega

/-- If `hw : IsIncrementVec ν w`, `leftProfile ν w y ≤ TauCeti.prefixSum (y.1 + 1) (checkNu ν w)`.
-/
theorem leftProfile_le_prefixSum_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (y : Fin (n + 1)) :
    leftProfile ν w y ≤ TauCeti.prefixSum (y.1 + 1) (checkNu ν w) := by
  rw [prefixSum_checkNu_eq_add_leftProfile hw y]; exact Nat.le_add_left _ _

/-- For the maximal increment vector `fun i ↦ ν i.succ`, `leftProfile` vanishes identically. -/
@[simp, grind =] theorem leftProfile_max {n : ℕ} (ν : Fin (n + 1) → ℕ) (y : Fin (n + 1)) :
    leftProfile ν (fun i ↦ ν i.succ) y = 0 := by
  rw [leftProfile_apply]; simp

/-- Predicate characterizing lattice points `(x, y)` belonging to the $(\delta, \nu)$-Ferrers set
$L_{\delta,\nu}$: `y ≤ n` and `leftProfile ν w ⟨y, _⟩ ≤ x ≤ S_{y+1}(\check{\nu})`. -/
def IsWeightFerrersPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ h : p.2 ≤ n,
    leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧
      p.1 ≤ TauCeti.prefixSum (p.2 + 1) (checkNu ν w)

/-- Computable decidability of `IsWeightFerrersPoint ν w p`. -/
instance instDecidableIsWeightFerrersPoint {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) : Decidable (IsWeightFerrersPoint ν w p) :=
  inferInstanceAs (Decidable (∃ h : p.2 ≤ n,
    leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧
      p.1 ≤ TauCeti.prefixSum (p.2 + 1) (checkNu ν w)))

/-- Definitional expansion of `IsWeightFerrersPoint`. -/
theorem isWeightFerrersPoint_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    IsWeightFerrersPoint ν w = fun p ↦
      ∃ h : p.2 ≤ n,
        leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧
          p.1 ≤ TauCeti.prefixSum (p.2 + 1) (checkNu ν w) := rfl

/-- Characterization of `IsWeightFerrersPoint ν w p`. -/
@[simp, grind =] theorem isWeightFerrersPoint_iff {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (p : ℕ × ℕ) :
    IsWeightFerrersPoint ν w p ↔
      ∃ h : p.2 ≤ n,
        leftProfile ν w ⟨p.2, Nat.lt_succ_of_le h⟩ ≤ p.1 ∧
          p.1 ≤ TauCeti.prefixSum (p.2 + 1) (checkNu ν w) := Iff.rfl

/-- Every point satisfying `IsWeightFerrersPoint ν w` is a Ferrers point for `checkNu ν w`. -/
theorem IsWeightFerrersPoint.isFerrersPoint {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {p : ℕ × ℕ} (hp : IsWeightFerrersPoint ν w p) :
    IsFerrersPoint (checkNu ν w) p := by
  rcases hp with ⟨h1, _, h2⟩; exact ⟨h1, h2⟩

/-- At the maximal increment vector `fun i ↦ ν i.succ`, `IsWeightFerrersPoint` agrees with
`IsFerrersPoint ν` ($L_{\delta^{\max},\nu} = L_\nu$). -/
theorem isWeightFerrersPoint_max {n : ℕ} (ν : Fin (n + 1) → ℕ) (p : ℕ × ℕ) :
    IsWeightFerrersPoint ν (fun i ↦ ν i.succ) p ↔ IsFerrersPoint ν p := by
  simp [isWeightFerrersPoint_iff, isFerrersPoint_iff]

/-- Finite set $L_{\delta,\nu}$ of all lattice points in the $(\delta, \nu)$-Ferrers shape. -/
def weightFerrersFinset {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) : Finset (ℕ × ℕ) :=
  (ferrersFinset (checkNu ν w)).filter (IsWeightFerrersPoint ν w)

/-- Definitional expansion of `weightFerrersFinset`. -/
theorem weightFerrersFinset_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    weightFerrersFinset ν w =
      (ferrersFinset (checkNu ν w)).filter (IsWeightFerrersPoint ν w) := rfl

/-- Membership in `weightFerrersFinset ν w` is equivalent to `IsWeightFerrersPoint ν w`. -/
@[simp, grind =] theorem mem_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {p : ℕ × ℕ} :
    p ∈ weightFerrersFinset ν w ↔ IsWeightFerrersPoint ν w p := by
  rw [weightFerrersFinset_def, mem_filter, mem_ferrersFinset]
  exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hp.isFerrersPoint, hp⟩⟩

/-- `weightFerrersFinset ν w` is contained in `ferrersFinset (checkNu ν w)`. -/
theorem weightFerrersFinset_subset_ferrersFinset {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (w : Fin n → ℕ) :
    weightFerrersFinset ν w ⊆ ferrersFinset (checkNu ν w) := by
  rw [weightFerrersFinset_def]; exact filter_subset _ _

/-- At the maximal increment vector `fun i ↦ ν i.succ`, `weightFerrersFinset` recovers
`ferrersFinset ν` ($L_{\delta^{\max},\nu} = L_\nu$). -/
@[simp, grind =] theorem weightFerrersFinset_max {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    weightFerrersFinset ν (fun i ↦ ν i.succ) = ferrersFinset ν := by
  ext p; rw [mem_weightFerrersFinset, isWeightFerrersPoint_max, mem_ferrersFinset]

/-- When `w` is an increment vector for `ν`, `weightFerrersFinset ν w` is a left-bounded
subshape of `ferrersFinset (checkNu ν w)` with lower boundary `leftProfile ν w`. -/
theorem weightFerrersFinset_isLeftBoundedShape {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    IsLeftBoundedShape (checkNu ν w) (leftProfile ν w) (weightFerrersFinset ν w) :=
  ⟨antitone_leftProfile ν w, leftProfile_last ν w, leftProfile_le_prefixSum_checkNu hw,
    fun _ ↦ mem_weightFerrersFinset⟩

/-- Row `y` of `weightFerrersFinset ν w` contains exactly `TauCeti.prefixSum (y.1 + 1) ν + 1`
lattice points. -/
theorem card_row_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (y : Fin (n + 1)) :
    ((weightFerrersFinset ν w).filter fun p ↦ p.2 = y.1).card =
      TauCeti.prefixSum (y.1 + 1) ν + 1 := by
  have himg : ((weightFerrersFinset ν w).filter fun p ↦ p.2 = y.1) =
      (Finset.Icc (leftProfile ν w y) (TauCeti.prefixSum (y.1 + 1) (checkNu ν w))).image
        (·, y.1) := by
    ext ⟨x, z⟩
    simp only [mem_filter, mem_weightFerrersFinset, isWeightFerrersPoint_iff, mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨hz, hlo, hhi⟩, rfl⟩; exact ⟨x, ⟨hlo, hhi⟩, rfl⟩
    · rintro ⟨x', ⟨hlo, hhi⟩, hxz⟩
      rcases Prod.mk.injEq .. |>.mp hxz with ⟨rfl, rfl⟩
      exact ⟨⟨Nat.lt_succ_iff.mp y.isLt, hlo, hhi⟩, rfl⟩
  rw [himg, card_image_of_injOn (fun _ _ _ _ h ↦ congrArg Prod.fst h), Nat.card_Icc,
    prefixSum_checkNu_eq_add_leftProfile hw y]; omega

end LeftProfileAndShape

/-! ### $(\delta, \nu)$-Trees, $\check{\nu}$-Tree Embedding, and Flushing Bounds -/

section WeightNuTreeSec

/-- A $(\delta, \nu)$-tree (`WeightNuTree ν w hw`), modeled as a maximal pairwise
$\check{\nu}$-compatible subset of `weightFerrersFinset ν w`. -/
@[ext]
structure WeightNuTree {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) where
  /-- Lattice points belonging to the $(\delta, \nu)$-tree. -/
  nodes : Finset (ℕ × ℕ)
  /-- Maximality and pairwise `checkNu ν w`-compatibility inside `weightFerrersFinset ν w`. -/
  isMaximal : IsMaximalCompatible (checkNu ν w) (weightFerrersFinset ν w) nodes

/-- Every node of `NuTree.topTree (checkNu ν w)` lies in `weightFerrersFinset ν w`. -/
theorem NuTree.topTree_checkNu_subset_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    (NuTree.topTree (checkNu ν w)).nodes ⊆ weightFerrersFinset ν w := by
  intro p hp
  rw [NuTree.mem_topTree_iff] at hp
  rw [mem_weightFerrersFinset, isWeightFerrersPoint_iff]
  rcases hp with ⟨hy, hx⟩ | ⟨hy, hx⟩
  · refine ⟨hy.le, ?_, hx.le⟩
    rw [hx]; exact leftProfile_le_prefixSum_checkNu hw ⟨p.2, Nat.lt_succ_of_le hy.le⟩
  · refine ⟨hy.le, ?_, ?_⟩
    · have hfin : (⟨p.2, Nat.lt_succ_of_le hy.le⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hy
      rw [hfin, leftProfile_last]; exact Nat.zero_le _
    · rw [hy, prefixSum_last_eq_eastCount]; exact hx

/-- Any `NuTree (checkNu ν w)` whose nodes lie in `weightFerrersFinset ν w` is maximal
pairwise `checkNu ν w`-compatible in `weightFerrersFinset ν w`. -/
theorem NuTree.isMaximalCompatible_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {T : NuTree (checkNu ν w)} (hsub : T.nodes ⊆ weightFerrersFinset ν w) :
    IsMaximalCompatible (checkNu ν w) (weightFerrersFinset ν w) T.nodes :=
  ⟨hsub, T.isMaximal.pairwise, fun q hq hins ↦
    T.isMaximal.2.2 q (weightFerrersFinset_subset_ferrersFinset ν w hq) hins⟩

namespace WeightNuTree

/-- Computable decidable equality on `WeightNuTree ν w hw`. -/
instance instDecidableEq {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableEq (WeightNuTree ν w hw) := fun x y ↦
  if h : x.nodes = y.nodes then isTrue (WeightNuTree.ext h)
  else isFalse fun hxy ↦ h (congrArg WeightNuTree.nodes hxy)

/-- Computable `Fintype` instance on `WeightNuTree ν w hw` via subsets of
`weightFerrersFinset ν w`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Fintype (WeightNuTree ν w hw) :=
  Fintype.ofEquiv
    { S : (Papers.arxiv_2305_02250.weightFerrersFinset ν w).powerset //
      IsMaximalCompatible (checkNu ν w) (Papers.arxiv_2305_02250.weightFerrersFinset ν w) S.1 }
    { toFun S := ⟨S.1.1, S.2⟩
      invFun T := ⟨⟨T.nodes, mem_powerset.mpr T.isMaximal.subset⟩, T.isMaximal⟩
      left_inv _ := Subtype.ext (Subtype.ext rfl)
      right_inv _ := WeightNuTree.ext rfl }

/-- Embed a `WeightNuTree ν w hw` as a `NuTree (checkNu ν w)` via left-bounded shape
maximality (`IsLeftBoundedShape.isMaximalCompatible_ferrersFinset`). -/
def toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) : NuTree (checkNu ν w) where
  nodes := T.nodes
  isMaximal :=
    (weightFerrersFinset_isLeftBoundedShape hw).isMaximalCompatible_ferrersFinset T.isMaximal

/-- Definitional expansion of `WeightNuTree.toNuTree`. -/
theorem toNuTree_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) :
    T.toNuTree = ⟨T.nodes,
      (weightFerrersFinset_isLeftBoundedShape hw).isMaximalCompatible_ferrersFinset T.isMaximal⟩ :=
  rfl

/-- Node set of `T.toNuTree` equals `T.nodes`. -/
@[simp, grind =] theorem nodes_toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    T.toNuTree.nodes = T.nodes := rfl

/-- `WeightNuTree.toNuTree` is injective. -/
theorem toNuTree_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    Function.Injective (toNuTree (hw := hw)) :=
  fun _ _ h ↦ WeightNuTree.ext (congrArg NuTree.nodes h)

/-- Every `WeightNuTree ν w hw` has its nodes contained in `weightFerrersFinset ν w`. -/
theorem subset_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    T.nodes ⊆ Papers.arxiv_2305_02250.weightFerrersFinset ν w :=
  T.isMaximal.subset

/-- Every node of a `WeightNuTree ν w hw` belongs to `weightFerrersFinset ν w`. -/
theorem mem_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {p : ℕ × ℕ} (hp : p ∈ T.nodes) :
    p ∈ Papers.arxiv_2305_02250.weightFerrersFinset ν w :=
  T.isMaximal.subset hp

/-- Equivalence identifying `WeightNuTree ν w hw` with $\check{\nu}$-trees contained in
`weightFerrersFinset ν w`. -/
def equivSubtypeNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightNuTree ν w hw ≃
      { T : NuTree (checkNu ν w) //
        T.nodes ⊆ Papers.arxiv_2305_02250.weightFerrersFinset ν w } where
  toFun T := ⟨T.toNuTree, T.subset_weightFerrersFinset⟩
  invFun S := ⟨S.1.nodes, NuTree.isMaximalCompatible_weightFerrersFinset S.2⟩
  left_inv _ := WeightNuTree.ext rfl
  right_inv _ := Subtype.ext (NuTree.ext rfl)

/-- Forward evaluation of `WeightNuTree.equivSubtypeNuTree`. -/
@[simp, grind =] theorem equivSubtypeNuTree_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    (equivSubtypeNuTree hw T).1 = T.toNuTree := rfl

/-- Node set of `(WeightNuTree.equivSubtypeNuTree hw).symm S`. -/
@[simp, grind =] theorem nodes_equivSubtypeNuTree_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (S : { T : NuTree (checkNu ν w) //
      T.nodes ⊆ Papers.arxiv_2305_02250.weightFerrersFinset ν w }) :
    ((equivSubtypeNuTree hw).symm S).nodes = S.1.nodes := rfl

/-- Underlying `NuTree` of `(WeightNuTree.equivSubtypeNuTree hw).symm S`. -/
@[simp, grind =] theorem toNuTree_equivSubtypeNuTree_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (S : { T : NuTree (checkNu ν w) //
      T.nodes ⊆ Papers.arxiv_2305_02250.weightFerrersFinset ν w }) :
    ((equivSubtypeNuTree hw).symm S).toNuTree = S.1 :=
  NuTree.ext rfl

/-- Maximal $(\delta, \nu)$-tree corresponding to `NuTree.topTree (checkNu ν w)`. -/
def topTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    WeightNuTree ν w hw :=
  (equivSubtypeNuTree hw).symm
    ⟨NuTree.topTree (checkNu ν w), NuTree.topTree_checkNu_subset_weightFerrersFinset hw⟩

/-- `toNuTree` maps `WeightNuTree.topTree hw` to `NuTree.topTree (checkNu ν w)`. -/
@[simp, grind =] theorem toNuTree_topTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    (topTree hw).toNuTree = NuTree.topTree (checkNu ν w) :=
  NuTree.ext rfl

/-- `WeightNuTree ν w hw` is canonically inhabited by `WeightNuTree.topTree hw`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Inhabited (WeightNuTree ν w hw) :=
  ⟨topTree hw⟩

/-- Every `WeightNuTree ν w hw` has `NuPath.eastCount ν + n + 1` nodes. -/
theorem card_nodes {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) :
    T.nodes.card = NuPath.eastCount ν + n + 1 := by
  rw [← T.nodes_toNuTree, T.toNuTree.card_nodes, eastCount_checkNu hw]

/-- The top-left corner `(0, n)` belongs to every `WeightNuTree ν w hw`. -/
@[simp] theorem topLeft_mem {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    (0, n) ∈ T.nodes :=
  T.toNuTree.topLeft_mem

/-- Set of nodes of `T` in horizontal row `i : Fin (n + 1)`. -/
def rowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (n + 1)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.2 = i.1

/-- Definitional expansion of `WeightNuTree.rowFinset`. -/
theorem rowFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (n + 1)) :
    T.rowFinset i = T.nodes.filter fun p ↦ p.2 = i.1 := rfl

/-- `T.rowFinset` agrees with `T.toNuTree.rowFinset`. -/
@[simp, grind =] theorem rowFinset_toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (n + 1)) :
    T.toNuTree.rowFinset i = T.rowFinset i := rfl

/-- Reduced row count `r_i = |rowFinset i| - 1` of a $(\delta, \nu)$-tree `T`. -/
def rowCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (n + 1)) : ℕ :=
  (T.rowFinset i).card - 1

/-- Definitional expansion of `WeightNuTree.rowCount`. -/
theorem rowCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (n + 1)) :
    T.rowCount i = (T.rowFinset i).card - 1 := rfl

/-- `T.toNuTree.rowCount` agrees with `T.rowCount`. -/
@[simp, grind =] theorem rowCount_toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (i : Fin (n + 1)) :
    T.toNuTree.rowCount i = T.rowCount i := rfl

/-- Number of nodes of `T` in row `i` equals `T.rowCount i + 1`. -/
theorem card_rowFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (n + 1)) :
    (T.rowFinset i).card = T.rowCount i + 1 :=
  T.toNuTree.card_rowFinset i

/-- Reduced row counts of any `WeightNuTree ν w hw` sum to `NuPath.eastCount ν`. -/
theorem sum_rowCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) :
    ∑ i : Fin (n + 1), T.rowCount i = NuPath.eastCount ν := by
  simpa only [rowCount_toNuTree, eastCount_checkNu hw] using T.toNuTree.sum_rowCount

/-- Set of nodes of `T` in column `NuPath.eastCount ν - i.1` (ordered right-to-left). -/
def colFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) : Finset (ℕ × ℕ) :=
  T.nodes.filter fun p ↦ p.1 = NuPath.eastCount ν - i.1

/-- Definitional expansion of `WeightNuTree.colFinset`. -/
theorem colFinset_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    T.colFinset i = T.nodes.filter fun p ↦ p.1 = NuPath.eastCount ν - i.1 := rfl

/-- Every column of a `WeightNuTree ν w hw` is nonempty. -/
theorem colFinset_nonempty {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw)
    (i : Fin (NuPath.eastCount ν + 1)) : (T.colFinset i).Nonempty := by
  let ic : Fin (NuPath.eastCount (checkNu ν w) + 1) :=
    i.cast (congrArg (· + 1) (eastCount_checkNu hw).symm)
  have hcol : T.colFinset i = T.toNuTree.colFinset ic := by
    ext p; simp only [colFinset_def, NuTree.colFinset_def, nodes_toNuTree, eastCount_checkNu hw,
      Fin.val_cast, ic]
  rw [hcol]; exact T.toNuTree.colFinset_nonempty ic

/-- Reduced column count `|colFinset i| - 1` of a $(\delta, \nu)$-tree `T` in right-to-left
column `i`. -/
def colCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) : ℕ :=
  (T.colFinset i).card - 1

/-- Definitional expansion of `WeightNuTree.colCount`. -/
theorem colCount_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    T.colCount i = (T.colFinset i).card - 1 := rfl

/-- Number of nodes of `T` in column `NuPath.eastCount ν - i.1` equals `T.colCount i + 1`. -/
theorem card_colFinset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (i : Fin (NuPath.eastCount ν + 1)) :
    (T.colFinset i).card = T.colCount i + 1 := by
  have hpos : 0 < (T.colFinset i).card := (T.colFinset_nonempty i).card_pos
  rw [colCount_def]; omega

/-- Reduced column counts of any `WeightNuTree ν w hw` sum to `n`. -/
theorem sum_colCount {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) :
    ∑ i : Fin (NuPath.eastCount ν + 1), T.colCount i = n := by
  let e := Fin.castOrderIso (congrArg (· + 1) (eastCount_checkNu hw).symm)
  have hcc : ∀ i, T.colCount i = T.toNuTree.colCount (e i) := fun i ↦ by
    rw [colCount_def, NuTree.colCount_def]; congr 2; ext p
    simp only [colFinset_def, NuTree.colFinset_def, nodes_toNuTree, eastCount_checkNu hw, e,
      Fin.castOrderIso_apply, Fin.val_cast]
  simp_rw [hcc]
  exact (e.toEquiv.sum_comp T.toNuTree.colCount).trans T.toNuTree.sum_colCount

/-- Column index of the unique row-leftmost node of `T` in row `y : Fin (n + 1)`. -/
def leftmostCol {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (y : Fin (n + 1)) : ℕ :=
  T.toNuTree.leftmostCol y

/-- Definitional expansion of `WeightNuTree.leftmostCol`. -/
theorem leftmostCol_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (y : Fin (n + 1)) :
    T.leftmostCol y = T.toNuTree.leftmostCol y := rfl

/-- Height of the unique non-leftmost node of `T` in column `x.1 + 1`. -/
def heightVec {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) : ℕ :=
  T.toNuTree.heightVec (x.cast (eastCount_checkNu hw).symm)

/-- Definitional expansion of `WeightNuTree.heightVec`. -/
theorem heightVec_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) (x : Fin (NuPath.eastCount ν)) :
    T.heightVec x = T.toNuTree.heightVec (x.cast (eastCount_checkNu hw).symm) := rfl

end WeightNuTree

/-- Containment in `weightFerrersFinset ν w` is preserved under `NuTree.RotationStep` on
`NuTree (checkNu ν w)`. -/
theorem NuTree.mem_weightFerrersFinset_of_rotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {T T' : NuTree (checkNu ν w)}
    (hsub : T.nodes ⊆ weightFerrersFinset ν w) (hstep : NuTree.RotationStep T T') :
    T'.nodes ⊆ weightFerrersFinset ν w := by
  rcases (NuTree.rotationStep_iff_nw T T').mp hstep with
    ⟨p, q, r, hp, _, hr, hpx, hpy, hry, hrx, _, hT'⟩
  rw [hT']
  refine insert_subset_iff.mpr ⟨?_, (erase_subset _ _).trans hsub⟩
  rcases mem_weightFerrersFinset.mp (hsub hp) with ⟨hp2, hplo, _⟩
  rcases mem_weightFerrersFinset.mp (hsub hr) with ⟨_, _, hrhi⟩
  exact mem_weightFerrersFinset.mpr ⟨hp2, hplo.trans (by omega : p.1 < r.1).le,
    hrhi.trans (TauCeti.monotone_prefixSum (fun _ ↦ Nat.zero_le _) (by omega : r.2 + 1 ≤ p.2 + 1))⟩

private lemma rightFlushRow_and_forb_bottom_toCheckNu_aux {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (k : ℕ) (hk : k < n + 1) :
    let μ₀ := NuPath.toCheckNu hw (NuPath.bottom ν)
    let y : Fin (n + 1) := ⟨k, hk⟩
    (∀ x ∈ rightFlushRow μ₀ y,
      leftProfile ν w y ≤ x ∧ x ≤ TauCeti.prefixSum (k + 1) (checkNu ν w)) ∧
    rightFlushForbidden μ₀ (k + 1) =
      Finset.Icc (leftProfile ν w y + 1) (TauCeti.prefixSum (k + 1) (checkNu ν w)) := by
  induction k with
  | zero =>
    intro μ₀ y
    have hy0 : y = 0 := Fin.ext rfl
    let a₀ := leftProfile ν w 0
    let S₁ := TauCeti.prefixSum 1 (checkNu ν w)
    have hS₁ : S₁ = ν 0 + a₀ := by
      have h := prefixSum_checkNu_eq_add_leftProfile hw 0
      have hps0 : TauCeti.prefixSum 1 ν = ν 0 := by
        rw [TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add]; rfl
      simpa [S₁, a₀, hps0] using h
    have hrow_eq : rightFlushRow μ₀ 0 = Finset.Icc a₀ S₁ := by
      rw [rightFlushRow_def]
      simp only [Fin.val_zero, zero_add, rightFlushForbidden_zero, sdiff_empty, μ₀,
        NuPath.rowSteps_toCheckNu, NuPath.rowSteps_bottom]
      refine (eq_topK_of_subset_of_card_of_lt (fun x hx ↦ ?_) (by rw [Nat.card_Icc, hS₁]; omega)
        fun x hx z hz ↦ ?_).symm
      · rw [mem_Icc] at hx ⊢; exact ⟨Nat.zero_le _, hx.2⟩
      · rw [mem_Icc] at hx; rw [mem_sdiff, mem_Icc, mem_Icc] at hz; omega
    rw [hy0]
    refine ⟨fun x hx ↦ by rwa [hrow_eq, mem_Icc] at hx, ?_⟩
    change rightFlushForbidden μ₀ ((0 : Fin (n + 1)).1 + 1) = Finset.Icc (a₀ + 1) S₁
    rw [rightFlushForbidden_succ μ₀ 0]
    simp only [Fin.val_zero, rightFlushForbidden_zero, empty_union]
    let m := (rightFlushRow μ₀ 0).min' (rightFlushRow_nonempty μ₀ 0)
    have hmem : m ∈ rightFlushRow μ₀ 0 := Finset.min'_mem _ _
    have hle : m ≤ a₀ := (rightFlushRow μ₀ 0).min'_le a₀ (by rw [hrow_eq, mem_Icc]; omega)
    rw [hrow_eq, mem_Icc] at hmem
    have hm_eq : m = a₀ := by omega
    change (rightFlushRow μ₀ 0).erase m = Finset.Icc (a₀ + 1) S₁
    rw [hm_eq, hrow_eq]; ext x; simp only [mem_erase, mem_Icc]; omega
  | succ k ih =>
    intro μ₀ y
    let r : Fin n := ⟨k, by omega⟩
    have hyr : y = r.succ := Fin.ext rfl
    have hcast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (n + 1)) = r.castSucc := Fin.ext rfl
    have hforb_r : rightFlushForbidden μ₀ (k + 1) =
        Finset.Icc (leftProfile ν w r.castSucc + 1)
          (TauCeti.prefixSum (k + 1) (checkNu ν w)) := by
      simpa [μ₀, hcast] using (ih (Nat.lt_of_succ_lt hk)).2
    let a₁ := leftProfile ν w r.succ
    let a₀ := leftProfile ν w r.castSucc
    let S₁ := TauCeti.prefixSum (k + 1) (checkNu ν w)
    let S₂ := TauCeti.prefixSum (k + 2) (checkNu ν w)
    have ha_step : a₀ = (ν r.succ - w r) + a₁ := leftProfile_castSucc ν w r
    have hS_step : S₂ = S₁ + w r := by
      rw [show S₂ = TauCeti.prefixSum ((k + 1) + 1) (checkNu ν w) from rfl,
        TauCeti.prefixSum_succ (show k + 1 < n + 1 by omega)]; rfl
    have ha₀_le_S₁ : a₀ ≤ S₁ := leftProfile_le_prefixSum_checkNu hw r.castSucc
    have hw_r : w r ≤ ν r.succ := hw r
    let t := Finset.Icc a₁ a₀ ∪ Finset.Icc (S₁ + 1) S₂
    let avail := Finset.Icc 0 S₂ \ rightFlushForbidden μ₀ (k + 1)
    have ht_sub : t ⊆ avail := fun x hx ↦ by
      rw [mem_sdiff, hforb_r, mem_Icc, mem_Icc]
      rcases mem_union.mp hx with h1 | h2 <;>
        (rw [mem_Icc] at *; exact ⟨⟨Nat.zero_le _, by omega⟩, by omega⟩)
    have ht_disj : Disjoint (Finset.Icc a₁ a₀) (Finset.Icc (S₁ + 1) S₂) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega
    have ht_card : t.card = ν r.succ + 1 := by
      rw [card_union_of_disjoint ht_disj, Nat.card_Icc, Nat.card_Icc]; omega
    have hrow_eq : rightFlushRow μ₀ r.succ = t := by
      rw [rightFlushRow_def]
      simp only [Fin.val_succ, μ₀, NuPath.rowSteps_toCheckNu, NuPath.rowSteps_bottom]
      change topK avail (ν r.succ + 1) = t
      refine (eq_topK_of_subset_of_card_of_lt ht_sub ht_card fun x hx z hz ↦ ?_).symm
      rw [mem_sdiff, mem_sdiff, hforb_r, mem_Icc, mem_Icc, mem_union, mem_Icc, mem_Icc] at hz
      rcases mem_union.mp hx with hx1 | hx2 <;> (rw [mem_Icc] at *; omega)
    rw [hyr]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [hrow_eq, mem_union, mem_Icc, mem_Icc] at hx
      change a₁ ≤ x ∧ x ≤ S₂; rcases hx with hx1 | hx2 <;> omega
    · change rightFlushForbidden μ₀ (r.succ.1 + 1) = Finset.Icc (a₁ + 1) S₂
      rw [rightFlushForbidden_succ μ₀ r.succ]
      let m := (rightFlushRow μ₀ r.succ).min' (rightFlushRow_nonempty μ₀ r.succ)
      have hmem : m ∈ rightFlushRow μ₀ r.succ := Finset.min'_mem _ _
      have ha₁_t : a₁ ∈ rightFlushRow μ₀ r.succ := by
        rw [hrow_eq, mem_union, mem_Icc]; exact Or.inl ⟨le_rfl, by omega⟩
      have hle : m ≤ a₁ := (rightFlushRow μ₀ r.succ).min'_le a₁ ha₁_t
      rw [hrow_eq, mem_union, mem_Icc, mem_Icc] at hmem
      have hm_eq : m = a₁ := by omega
      change rightFlushForbidden μ₀ (k + 1) ∪ (rightFlushRow μ₀ r.succ).erase m =
        Finset.Icc (a₁ + 1) S₂
      rw [hm_eq, hrow_eq, hforb_r]; ext x; simp only [mem_union, mem_Icc, mem_erase, t]; omega

/-- Right flushing the embedded bottom path `NuPath.toCheckNu hw (NuPath.bottom ν)` lands inside
`weightFerrersFinset ν w`. -/
theorem NuPath.rightFlush_bottom_toCheckNu_subset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    (NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush.nodes ⊆ weightFerrersFinset ν w := by
  intro p hp
  rcases (NuPath.mem_rightFlush_iff _ p).mp hp with ⟨hp2, hpx⟩
  have hbd :=
    (rightFlushRow_and_forb_bottom_toCheckNu_aux hw p.2 (Nat.lt_succ_of_le hp2)).1 p.1 hpx
  exact mem_weightFerrersFinset.mpr ⟨hp2, hbd.1, hbd.2⟩

/-- For every `μ : NuPath ν`, the right-flushed $\check{\nu}$-tree
`(NuPath.toCheckNu hw μ).rightFlush` has all its nodes in `weightFerrersFinset ν w`. -/
theorem NuPath.rightFlush_toCheckNu_subset {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    (NuPath.toCheckNu hw μ).rightFlush.nodes ⊆ weightFerrersFinset ν w := by
  have htam : NuPath.NuTamariLE (NuPath.toCheckNu hw (NuPath.bottom ν))
      (NuPath.toCheckNu hw μ) :=
    (weightTamariLE_toCheckNu_iff_nuTamariLE hw).mp (WeightTamariLE.bottom_le ν w hw μ)
  have htree := (NuPath.tamariLE_rightFlush_iff _ _).mpr htam
  rw [NuTree.tamariLE_def] at htree
  have hgen : ∀ T : NuTree (checkNu ν w),
      Relation.ReflTransGen NuTree.RotationStep
        (NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush T →
      T.nodes ⊆ weightFerrersFinset ν w := fun T hrel ↦ by
    induction hrel with
    | refl => exact NuPath.rightFlush_bottom_toCheckNu_subset hw
    | tail _ hstep ih => exact NuTree.mem_weightFerrersFinset_of_rotationStep ih hstep
  exact hgen _ htree

/-- If a $\check{\nu}$-tree `T : NuTree (checkNu ν w)` has `T.nodes ⊆ weightFerrersFinset ν w`,
then its left-flushed path `T.leftFlush` lies weakly above `NuPath.toCheckNu hw (NuPath.bottom ν)`
in `NuDyck (checkNu ν w)`. -/
theorem NuTree.exists_leftFlush_of_subset_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) {T : NuTree (checkNu ν w)}
    (hsub : T.nodes ⊆ weightFerrersFinset ν w) :
    (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨T.leftFlush⟩ := by
  refine NuDyck.le_iff.mpr fun k ↦ ?_
  rw [NuPath.prefixSum_toCheckNu, NuPath.prefixSum_bottom, NuTree.rowSteps_leftFlush]
  let SP := T.nodes.filter fun p ↦ p.2 ≤ k.1
  have hpart : SP =
      (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < k.1 + 1).biUnion T.rowFinset := by
    ext p; simp only [SP, mem_filter, mem_biUnion, mem_univ, true_and, NuTree.rowFinset_def]
    exact ⟨fun ⟨hp, hpk⟩ ↦ ⟨⟨p.2, Nat.lt_succ_of_le (T.snd_le hp)⟩, by dsimp; omega, hp, rfl⟩,
      fun ⟨i, hik, hp, hp2⟩ ↦ ⟨hp, by omega⟩⟩
  have hdisj :
      ((Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < k.1 + 1) :
        Set (Fin (n + 1))).PairwiseDisjoint T.rowFinset := fun a _ b _ hab ↦
    Finset.disjoint_left.mpr fun p ha hb ↦ by
      rw [NuTree.rowFinset_def, mem_filter] at ha hb; exact hab (Fin.ext (ha.2.symm.trans hb.2))
  have hSP_eq : SP.card = TauCeti.prefixSum (k.1 + 1) T.rowCount + (k.1 + 1) := by
    rw [hpart, card_biUnion hdisj]
    have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k.1 + 1),
        (T.rowFinset i).card =
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k.1 + 1), T.rowCount i) +
        (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.1 < k.1 + 1)).card := by
      simp_rw [T.card_rowFinset, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun i : Fin (n + 1) ↦ i.1 < k.1 + 1) =
        (Finset.range (k.1 + 1)).attachFin (fun _ ha ↦
          lt_of_lt_of_le (Finset.mem_range.mp ha) k.isLt) := by ext i; simp
    rw [hsum, ← TauCeti.prefixSum_def, hfilt, Finset.card_attachFin, Finset.card_range]
  let L := SP.filter fun p ↦ ∀ q ∈ T.nodes, q.2 = p.2 → p.1 ≤ q.1
  let R := SP.filter fun p ↦ ∃ q ∈ T.nodes, q.2 = p.2 ∧ q.1 < p.1
  have hsplit : SP.card = L.card + R.card := card_split_leftmost_nonLeftmost T.nodes SP
  have hL_le : L.card ≤ k.1 + 1 := by
    have hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ h2 ↦ by
      simp only [L, SP, mem_coe, mem_filter] at hp₁ hp₂
      exact Prod.ext (le_antisymm (hp₁.2 p₂ hp₂.1.1 h2.symm) (hp₂.2 p₁ hp₁.1.1 h2)) h2
    have himg : L.image Prod.snd ⊆ Finset.Icc 0 k.1 := fun y hy ↦ by
      rcases mem_image.mp hy with ⟨p, hpL, rfl⟩
      simp only [L, SP, mem_filter] at hpL; exact mem_Icc.mpr ⟨Nat.zero_le _, hpL.1.2⟩
    rw [← card_image_of_injOn hinj]; exact (card_le_card himg).trans_eq (by simp)
  have hR_le : R.card ≤ TauCeti.prefixSum (k.1 + 1) ν := by
    obtain ⟨hinj_all, _⟩ :=
      fst_injOn_nonLeftmost_of_pairwise_nuCompatible T.isMaximal.subset T.isMaximal.pairwise
    have hinj : Set.InjOn Prod.fst (R : Set (ℕ × ℕ)) := hinj_all.mono fun p hp ↦ by
      simp only [R, SP, mem_coe, mem_filter] at hp; exact ⟨hp.1.1, hp.2⟩
    have himg : R.image Prod.fst ⊆
        Finset.Icc (leftProfile ν w k + 1) (TauCeti.prefixSum (k.1 + 1) (checkNu ν w)) := by
      intro x hx; rcases mem_image.mp hx with ⟨p, hpR, rfl⟩
      simp only [R, SP, mem_filter] at hpR
      rcases hpR with ⟨⟨hpT, hpk⟩, q, hqT, hqy, hqx⟩
      rcases mem_weightFerrersFinset.mp (hsub hqT) with ⟨hq2, hqlo, _⟩
      rcases mem_weightFerrersFinset.mp (hsub hpT) with ⟨_, _, hphi⟩
      have hanti := antitone_leftProfile ν w (show
        (⟨q.2, Nat.lt_succ_of_le hq2⟩ : Fin (n + 1)) ≤ k from Fin.le_def.mpr (hqy.trans_le hpk))
      have hps_le := TauCeti.monotone_prefixSum (x := checkNu ν w) (fun _ ↦ Nat.zero_le _)
        (Nat.add_le_add_right hpk 1)
      exact mem_Icc.mpr ⟨by omega, hphi.trans hps_le⟩
    rw [← card_image_of_injOn hinj]; refine (card_le_card himg).trans_eq ?_
    rw [Nat.card_Icc, prefixSum_checkNu_eq_add_leftProfile hw k]; omega
  omega

end WeightNuTreeSec

/-! ### $(\delta, \nu)$-Right Flushing Bijection and Row-Vector Characterization -/

section WeightFlushingAndRows

namespace WeightNuTree

/-- $(\delta, \nu)$-right flushing map sending each `μ : NuPath ν` to the $(\delta, \nu)$-tree
`(NuPath.toCheckNu hw μ).rightFlush`. -/
def rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (μ : NuPath ν) : WeightNuTree ν w hw :=
  (equivSubtypeNuTree hw).symm
    ⟨(NuPath.toCheckNu hw μ).rightFlush, NuPath.rightFlush_toCheckNu_subset hw μ⟩

/-- Definitional expansion of `WeightNuTree.rightFlush`. -/
theorem rightFlush_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (μ : NuPath ν) :
    rightFlush hw μ =
      (equivSubtypeNuTree hw).symm
        ⟨(NuPath.toCheckNu hw μ).rightFlush, NuPath.rightFlush_toCheckNu_subset hw μ⟩ := rfl

/-- Node set of `WeightNuTree.rightFlush hw μ`. -/
@[simp, grind =] theorem nodes_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    (rightFlush hw μ).nodes = (NuPath.toCheckNu hw μ).rightFlush.nodes := rfl

/-- `toNuTree` commutes with `rightFlush` and `NuPath.toCheckNu`. -/
@[simp, grind =] theorem toNuTree_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    (rightFlush hw μ).toNuTree = (NuPath.toCheckNu hw μ).rightFlush := NuTree.ext rfl

/-- Reduced row counts of `WeightNuTree.rightFlush hw μ` recover `μ.rowSteps`. -/
@[simp, grind =] theorem rowCount_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (i : Fin (n + 1)) :
    (rightFlush hw μ).rowCount i = μ.rowSteps i := by
  rw [← rowCount_toNuTree, toNuTree_rightFlush, NuTree.rowCount_rightFlush,
    NuPath.rowSteps_toCheckNu]

/-- Left flushing map sending a $(\delta, \nu)$-tree `T` to the $\nu$-path with row steps
`T.rowCount`. -/
def leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) : NuPath ν :=
  NuPath.ofCheckNu hw ⟨T.toNuTree.leftFlush,
    NuTree.exists_leftFlush_of_subset_weightFerrersFinset hw T.subset_weightFerrersFinset⟩

/-- Definitional expansion of `WeightNuTree.leftFlush`. -/
theorem leftFlush_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) :
    T.leftFlush =
      NuPath.ofCheckNu hw ⟨T.toNuTree.leftFlush,
        NuTree.exists_leftFlush_of_subset_weightFerrersFinset hw T.subset_weightFerrersFinset⟩ :=
  rfl

/-- Row steps of `T.leftFlush` equal `T.rowCount`. -/
@[simp, grind =] theorem rowSteps_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    T.leftFlush.rowSteps = T.rowCount := rfl

/-- `NuPath.toCheckNu hw` maps `T.leftFlush` to `T.toNuTree.leftFlush`. -/
@[simp, grind =] theorem toCheckNu_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    NuPath.toCheckNu hw T.leftFlush = T.toNuTree.leftFlush := NuPath.ext rfl

/-- `WeightNuTree.leftFlush` is a left inverse to `WeightNuTree.rightFlush`. -/
@[simp, grind =] theorem leftFlush_rightFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    (rightFlush hw μ).leftFlush = μ := by
  ext i; rw [rowSteps_leftFlush, rowCount_rightFlush]

/-- `WeightNuTree.rightFlush` is a left inverse to `WeightNuTree.leftFlush`. -/
@[simp, grind =] theorem rightFlush_leftFlush {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) :
    rightFlush hw T.leftFlush = T := by
  apply toNuTree_injective hw
  rw [toNuTree_rightFlush, toCheckNu_leftFlush, NuTree.rightFlush_leftFlush]

/-- Canonical $(\delta, \nu)$-right flushing bijection `NuPath ν ≃ WeightNuTree ν w hw`. -/
def rightFlushEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    NuPath ν ≃ WeightNuTree ν w hw where
  toFun := rightFlush hw
  invFun := leftFlush
  left_inv := leftFlush_rightFlush hw
  right_inv := rightFlush_leftFlush

/-- Forward evaluation of `WeightNuTree.rightFlushEquiv`. -/
@[simp, grind =] theorem rightFlushEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) :
    rightFlushEquiv hw μ = rightFlush hw μ := rfl

/-- Inverse evaluation of `WeightNuTree.rightFlushEquiv`. -/
@[simp, grind =] theorem rightFlushEquiv_symm_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    (rightFlushEquiv hw).symm T = T.leftFlush := rfl

/-- Prefix sums of `T.rowCount` are dominated by prefix sums of `ν`. -/
theorem prefixSum_rowCount_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.1 + 1) T.rowCount ≤ TauCeti.prefixSum (j.1 + 1) ν :=
  T.leftFlush.prefixSum_le j

/-- A $(\delta, \nu)$-tree is uniquely determined by its reduced row vector `T.rowCount`. -/
theorem rowCount_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    Function.Injective (rowCount (hw := hw)) := by
  intro T₁ T₂ h
  have hlf : T₁.leftFlush = T₂.leftFlush := NuPath.ext h
  rw [← T₁.rightFlush_leftFlush, ← T₂.rightFlush_leftFlush, hlf]

/-- Equivalence between `WeightNuTree ν w hw` and reduced row vectors satisfying prefix
dominance by `ν` and equal total sum. -/
def rowCountEquiv {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w) :
    WeightNuTree ν w hw ≃
      { r : Fin (n + 1) → ℕ //
        (∀ j : Fin (n + 1),
          TauCeti.prefixSum (j.1 + 1) r ≤ TauCeti.prefixSum (j.1 + 1) ν) ∧
          ∑ i : Fin (n + 1), r i = ∑ i : Fin (n + 1), ν i } where
  toFun T := ⟨T.rowCount, T.prefixSum_rowCount_le, T.leftFlush.sum_eq⟩
  invFun r := rightFlush hw ⟨r.1, r.2.1, r.2.2⟩
  left_inv T := T.rightFlush_leftFlush
  right_inv r := Subtype.ext (funext (rowCount_rightFlush hw ⟨r.1, r.2.1, r.2.2⟩))

/-- Forward evaluation of `WeightNuTree.rowCountEquiv`. -/
@[simp, grind =] theorem rowCountEquiv_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (T : WeightNuTree ν w hw) :
    (rowCountEquiv hw T).1 = T.rowCount := rfl

/-- Inverse evaluation of `WeightNuTree.rowCountEquiv`. -/
@[simp, grind =] theorem rowCountEquiv_symm_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w)
    (r : { r : Fin (n + 1) → ℕ //
      (∀ j : Fin (n + 1),
        TauCeti.prefixSum (j.1 + 1) r ≤ TauCeti.prefixSum (j.1 + 1) ν) ∧
        ∑ i : Fin (n + 1), r i = ∑ i : Fin (n + 1), ν i }) :
    (rowCountEquiv hw).symm r = rightFlush hw ⟨r.1, r.2.1, r.2.2⟩ := rfl

end WeightNuTree

/-- A vector `r : Fin (n + 1) → ℕ` arises as `T.rowCount` for some `T : WeightNuTree ν w hw`
if and only if `∑_{i ≤ j} r i ≤ ∑_{i ≤ j} ν i` for all `j` and `∑ i, r i = ∑ i, ν i`. -/
theorem exists_weightNuTree_rowCount_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (r : Fin (n + 1) → ℕ) :
    (∃ T : WeightNuTree ν w hw, T.rowCount = r) ↔
      (∀ j : Fin (n + 1),
        TauCeti.prefixSum (j.1 + 1) r ≤ TauCeti.prefixSum (j.1 + 1) ν) ∧
        ∑ i : Fin (n + 1), r i = ∑ i : Fin (n + 1), ν i :=
  ⟨fun ⟨T, h⟩ ↦ h ▸ ⟨T.prefixSum_rowCount_le, T.leftFlush.sum_eq⟩,
    fun ⟨hle, hsum⟩ ↦ ⟨WeightNuTree.rightFlush hw ⟨r, hle, hsum⟩,
      funext (WeightNuTree.rowCount_rightFlush hw ⟨r, hle, hsum⟩)⟩⟩

end WeightFlushingAndRows

/-! ### Rotation Poset and Bounded Lattice on $(\delta, \nu)$-Trees -/

section WeightNuTreePoset

namespace WeightNuTree

/-- Single $\check{\nu}$-rotation on $(\delta, \nu)$-trees `T₁, T₂ : WeightNuTree ν w hw`. -/
def RotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T₁ T₂ : WeightNuTree ν w hw) : Prop :=
  NuTree.RotationStep T₁.toNuTree T₂.toNuTree

/-- Definitional expansion of `WeightNuTree.RotationStep`. -/
theorem rotationStep_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T₁ T₂ : WeightNuTree ν w hw) :
    RotationStep T₁ T₂ ↔ NuTree.RotationStep T₁.toNuTree T₂.toNuTree := Iff.rfl

/-- Right flushing sends single $\delta$-rotations on `NuPath ν` identically to
$\check{\nu}$-rotations on `WeightNuTree ν w hw`. -/
theorem rotationStep_rightFlush_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) {μ μ' : NuPath ν} :
    WeightRotationStep ν w hw μ μ' ↔
      RotationStep (rightFlush hw μ) (rightFlush hw μ') := by
  rw [rotationStep_def, toNuTree_rightFlush, toNuTree_rightFlush,
    ← NuPath.rotationStep_rightFlush_iff, ← weightRotationStep_toCheckNu_iff_nuRotationStep hw]

/-- Reflexive transitive closure of $\check{\nu}$-rotations on `WeightNuTree ν w hw`. -/
def TamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w} :
    WeightNuTree ν w hw → WeightNuTree ν w hw → Prop :=
  Relation.ReflTransGen RotationStep

/-- Definitional expansion of `WeightNuTree.TamariLE`. -/
theorem tamariLE_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T₁ T₂ : WeightNuTree ν w hw) :
    TamariLE T₁ T₂ ↔ Relation.ReflTransGen RotationStep T₁ T₂ := Iff.rfl

/-- Reflexivity of `WeightNuTree.TamariLE`. -/
theorem tamariLE_refl {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    (T : WeightNuTree ν w hw) : TamariLE T T :=
  Relation.ReflTransGen.refl

/-- Transitivity of `WeightNuTree.TamariLE`. -/
theorem tamariLE_trans {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {T₁ T₂ T₃ : WeightNuTree ν w hw} (h₁₂ : TamariLE T₁ T₂) (h₂₃ : TamariLE T₂ T₃) :
    TamariLE T₁ T₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

/-- `WeightNuTree.TamariLE` agrees with `NuTree.TamariLE` under `toNuTree`. -/
theorem tamariLE_iff_toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T₁ T₂ : WeightNuTree ν w hw) :
    TamariLE T₁ T₂ ↔ NuTree.TamariLE T₁.toNuTree T₂.toNuTree := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | refl => exact NuTree.tamariLE_refl _
    | tail _ hstep ih => exact NuTree.tamariLE_trans ih (Relation.ReflTransGen.single hstep)
  · have hgen : ∀ S : NuTree (checkNu ν w), NuTree.TamariLE T₁.toNuTree S →
        ∃ T' : WeightNuTree ν w hw, T'.toNuTree = S ∧ TamariLE T₁ T' := fun S hrel ↦ by
      rw [NuTree.tamariLE_def] at hrel
      induction hrel with
      | refl => exact ⟨T₁, rfl, tamariLE_refl T₁⟩
      | @tail U V _ hstep ih =>
        rcases ih with ⟨TU, rfl, hleU⟩
        let TV := (equivSubtypeNuTree hw).symm
          ⟨V, NuTree.mem_weightFerrersFinset_of_rotationStep TU.subset_weightFerrersFinset hstep⟩
        have hTV : TV.toNuTree = V := toNuTree_equivSubtypeNuTree_symm hw _
        exact ⟨TV, hTV, tamariLE_trans hleU
          (Relation.ReflTransGen.single (by rw [rotationStep_def, hTV]; exact hstep))⟩
    rcases hgen T₂.toNuTree h with ⟨T', heq, hle⟩
    rwa [toNuTree_injective hw heq] at hle

/-- Antisymmetry of `WeightNuTree.TamariLE`. -/
theorem tamariLE_antisymm {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T₁ T₂ : WeightNuTree ν w hw}
    (h₁₂ : TamariLE T₁ T₂) (h₂₁ : TamariLE T₂ T₁) : T₁ = T₂ :=
  toNuTree_injective hw (NuTree.tamariLE_antisymm
    ((tamariLE_iff_toNuTree T₁ T₂).mp h₁₂) ((tamariLE_iff_toNuTree T₂ T₁).mp h₂₁))

/-- `WeightNuTree.TamariLE` on right-flushed trees coincides with `WeightTamariLE`. -/
theorem tamariLE_rightFlush_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ μ' : NuPath ν) :
    TamariLE (rightFlush hw μ) (rightFlush hw μ') ↔ WeightTamariLE ν w hw μ μ' := by
  rw [tamariLE_iff_toNuTree, toNuTree_rightFlush, toNuTree_rightFlush,
    NuPath.tamariLE_rightFlush_iff, ← weightTamariLE_toCheckNu_iff_nuTamariLE hw]

/-- Right flushing `NuPath.top ν` yields `WeightNuTree.topTree hw`. -/
@[simp, grind =] theorem rightFlush_top {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    rightFlush hw (NuPath.top ν) = topTree hw := by
  apply toNuTree_injective hw
  rw [toNuTree_rightFlush, NuPath.toCheckNu_top hw, NuPath.rightFlush_top, toNuTree_topTree]

end WeightNuTree

/-- Order wrapper equipping `WeightNuTree ν w hw` with the $(\delta, \nu)$-tree rotation poset
structure $\mathrm{Tam}^{\mathrm{tr}}_\nu(\delta)$. -/
@[ext]
structure WeightNuTreeTamari {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) where
  /-- Underlying $(\delta, \nu)$-tree. -/
  tree : WeightNuTree ν w hw

namespace WeightNuTreeTamari

/-- Computable decidable equality on `WeightNuTreeTamari ν w hw`. -/
instance instDecidableEq {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableEq (WeightNuTreeTamari ν w hw) := fun x y ↦
  if h : x.tree = y.tree then isTrue (WeightNuTreeTamari.ext h)
  else isFalse fun hxy ↦ h (congrArg WeightNuTreeTamari.tree hxy)

/-- Computable `Fintype` instance on `WeightNuTreeTamari ν w hw`. -/
instance instFintype {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Fintype (WeightNuTreeTamari ν w hw) :=
  Fintype.ofEquiv (WeightNuTree ν w hw)
    ⟨WeightNuTreeTamari.mk, WeightNuTreeTamari.tree, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `WeightNuTreeTamari ν w hw` is inhabited by `WeightNuTree.topTree hw`. -/
instance instInhabited {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Inhabited (WeightNuTreeTamari ν w hw) :=
  ⟨⟨WeightNuTree.topTree hw⟩⟩

/-- Order relation on `WeightNuTreeTamari ν w hw` given by `WeightNuTree.TamariLE`. -/
instance instLE {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : LE (WeightNuTreeTamari ν w hw) where
  le x y := WeightNuTree.TamariLE x.tree y.tree

/-- Characterization of `≤` on `WeightNuTreeTamari ν w hw`. -/
theorem le_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {x y : WeightNuTreeTamari ν w hw} :
    x ≤ y ↔ WeightNuTree.TamariLE x.tree y.tree := Iff.rfl

/-- Partial order structure on `WeightNuTreeTamari ν w hw`. -/
instance instPartialOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : PartialOrder (WeightNuTreeTamari ν w hw) where
  le := (· ≤ ·)
  le_refl x := WeightNuTree.tamariLE_refl x.tree
  le_trans _ _ _ h₁₂ h₂₃ := WeightNuTree.tamariLE_trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := WeightNuTreeTamari.ext (WeightNuTree.tamariLE_antisymm h₁₂ h₂₁)

/-- Computable `DecidableLE` on `WeightNuTreeTamari ν w hw` via `toNuTree.heightVec`. -/
instance instDecidableLE {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableLE (WeightNuTreeTamari ν w hw) :=
  fun x y ↦ decidable_of_iff (x.tree.toNuTree.heightVec ≤ y.tree.toNuTree.heightVec)
    (by rw [le_iff, WeightNuTree.tamariLE_iff_toNuTree, NuTree.tamariLE_iff_heightVec_le])

/-- Computable `DecidableLT` on `WeightNuTreeTamari ν w hw`. -/
instance instDecidableLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableLT (WeightNuTreeTamari ν w hw) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Computable `LocallyFiniteOrder` on `WeightNuTreeTamari ν w hw`. -/
instance instLocallyFiniteOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : LocallyFiniteOrder (WeightNuTreeTamari ν w hw) :=
  LocallyFiniteOrder.ofIcc' (WeightNuTreeTamari ν w hw)
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun _ _ _ ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Right flushing order isomorphism `WeightTamari ν w hw ≃o WeightNuTreeTamari ν w hw`
between the alt $\nu$-Tamari lattice and the rotation poset of $(\delta, \nu)$-trees. -/
def rightFlushOrderIso {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightTamari ν w hw ≃o WeightNuTreeTamari ν w hw where
  toFun x := ⟨WeightNuTree.rightFlush hw x.path⟩
  invFun y := ⟨y.tree.leftFlush⟩
  left_inv x := WeightTamari.ext (WeightNuTree.leftFlush_rightFlush hw x.path)
  right_inv y := WeightNuTreeTamari.ext y.tree.rightFlush_leftFlush
  map_rel_iff' {x y} := WeightNuTree.tamariLE_rightFlush_iff hw x.path y.path

/-- Forward evaluation of `WeightNuTreeTamari.rightFlushOrderIso`. -/
@[simp, grind =] theorem rightFlushOrderIso_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (x : WeightTamari ν w hw) :
    rightFlushOrderIso hw x = ⟨WeightNuTree.rightFlush hw x.path⟩ := rfl

/-- Inverse evaluation of `WeightNuTreeTamari.rightFlushOrderIso`. -/
@[simp, grind =] theorem rightFlushOrderIso_symm_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (y : WeightNuTreeTamari ν w hw) :
    (rightFlushOrderIso hw).symm y = ⟨y.tree.leftFlush⟩ := rfl

/-- Bounded order structure on `WeightNuTreeTamari ν w hw` with minimum
`WeightNuTree.rightFlush hw (NuPath.bottom ν)` and maximum `WeightNuTree.topTree hw`. -/
instance instBoundedOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : BoundedOrder (WeightNuTreeTamari ν w hw) where
  bot := ⟨WeightNuTree.rightFlush hw (NuPath.bottom ν)⟩
  bot_le x := by
    change WeightNuTree.TamariLE (WeightNuTree.rightFlush hw (NuPath.bottom ν)) x.tree
    rw [← x.tree.rightFlush_leftFlush, WeightNuTree.tamariLE_rightFlush_iff hw]
    exact WeightTamariLE.bottom_le ν w hw x.tree.leftFlush
  top := ⟨WeightNuTree.topTree hw⟩
  le_top x := by
    change WeightNuTree.TamariLE x.tree (WeightNuTree.topTree hw)
    rw [← WeightNuTree.rightFlush_top hw, ← x.tree.rightFlush_leftFlush,
      WeightNuTree.tamariLE_rightFlush_iff hw]
    exact WeightTamariLE.le_top ν w hw x.tree.leftFlush

/-- Underlying $(\delta, \nu)$-tree of `⊥ : WeightNuTreeTamari ν w hw`. -/
@[simp, grind =] theorem tree_bot {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    (⊥ : WeightNuTreeTamari ν w hw).tree = WeightNuTree.rightFlush hw (NuPath.bottom ν) := rfl

/-- Underlying $(\delta, \nu)$-tree of `⊤ : WeightNuTreeTamari ν w hw`. -/
@[simp, grind =] theorem tree_top {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    (⊤ : WeightNuTreeTamari ν w hw).tree = WeightNuTree.topTree hw := rfl

/-- Transport a `Lattice` structure along an order isomorphism `e : α ≃o β`. -/
@[instance_reducible]
def transportLatticeOfOrderIso {α β : Type*} [Lattice α] [PartialOrder β]
    (e : α ≃o β) : Lattice β where
  __ := ‹PartialOrder β›
  inf x y := e (e.symm x ⊓ e.symm y)
  inf_le_left _ _ := by rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact inf_le_left
  inf_le_right _ _ := by rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact inf_le_right
  le_inf _ _ _ hxy hxz := by
    rw [← e.symm.le_iff_le, e.symm_apply_apply]
    exact le_inf (e.symm.le_iff_le.mpr hxy) (e.symm.le_iff_le.mpr hxz)
  sup x y := e (e.symm x ⊔ e.symm y)
  le_sup_left _ _ := by rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact le_sup_left
  le_sup_right _ _ := by rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact le_sup_right
  sup_le _ _ _ hxz hyz := by
    rw [← e.symm.le_iff_le, e.symm_apply_apply]
    exact sup_le (e.symm.le_iff_le.mpr hxz) (e.symm.le_iff_le.mpr hyz)

/-- Finite lattice structure on `WeightNuTreeTamari ν w hw`, transported along
`rightFlushOrderIso hw`. -/
instance instLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Lattice (WeightNuTreeTamari ν w hw) :=
  transportLatticeOfOrderIso (rightFlushOrderIso hw)

/-- `rightFlushOrderIso hw` preserves meets. -/
theorem rightFlushOrderIso_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x y : WeightTamari ν w hw) :
    rightFlushOrderIso hw (x ⊓ y) = rightFlushOrderIso hw x ⊓ rightFlushOrderIso hw y :=
  OrderIso.map_inf (rightFlushOrderIso hw) x y

/-- `rightFlushOrderIso hw` preserves joins. -/
theorem rightFlushOrderIso_sup {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x y : WeightTamari ν w hw) :
    rightFlushOrderIso hw (x ⊔ y) = rightFlushOrderIso hw x ⊔ rightFlushOrderIso hw y :=
  OrderIso.map_sup (rightFlushOrderIso hw) x y

/-- Order isomorphism identifying `WeightNuTreeTamari ν w hw` with the upper interval
`Set.Ici ⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩` in `NuTreeTamari (checkNu ν w)`. -/
def orderIsoIciCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightNuTreeTamari ν w hw ≃o
      Set.Ici (⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩ :
        NuTreeTamari (checkNu ν w)) where
  toFun x := ⟨⟨x.tree.toNuTree⟩, by
    have hbot : (⊥ : WeightNuTreeTamari ν w hw) ≤ x := bot_le
    rw [le_iff, tree_bot, WeightNuTree.tamariLE_iff_toNuTree,
      WeightNuTree.toNuTree_rightFlush] at hbot
    exact hbot⟩
  invFun y := ⟨(WeightNuTree.equivSubtypeNuTree hw).symm ⟨y.1.tree, by
    have hrel : NuTree.TamariLE (NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush y.1.tree := y.2
    rw [NuTree.tamariLE_def] at hrel
    have hgen : ∀ T : NuTree (checkNu ν w),
        Relation.ReflTransGen NuTree.RotationStep
          (NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush T →
        T.nodes ⊆ weightFerrersFinset ν w := fun T hr ↦ by
      induction hr with
      | refl => exact NuPath.rightFlush_bottom_toCheckNu_subset hw
      | tail _ hstep ih => exact NuTree.mem_weightFerrersFinset_of_rotationStep ih hstep
    exact hgen _ hrel⟩⟩
  left_inv _ := WeightNuTreeTamari.ext (WeightNuTree.ext rfl)
  right_inv _ := Subtype.ext (NuTreeTamari.ext (NuTree.ext rfl))
  map_rel_iff' {x y} := (WeightNuTree.tamariLE_iff_toNuTree x.tree y.tree).symm

/-- Forward evaluation of `WeightNuTreeTamari.orderIsoIciCheckNu`. -/
@[simp, grind =] theorem orderIsoIciCheckNu_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (x : WeightNuTreeTamari ν w hw) :
    (orderIsoIciCheckNu hw x : NuTreeTamari (checkNu ν w)) = ⟨x.tree.toNuTree⟩ := rfl

/-- Inverse evaluation of `WeightNuTreeTamari.orderIsoIciCheckNu` on `.tree.toNuTree`. -/
@[simp, grind =] theorem toNuTree_orderIsoIciCheckNu_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (y : Set.Ici (⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩ :
      NuTreeTamari (checkNu ν w))) :
    ((orderIsoIciCheckNu hw).symm y).tree.toNuTree = y.1.tree := NuTree.ext rfl

/-- Order isomorphism identifying `WeightNuTreeTamari ν w hw` with the closed interval
`[⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩,
  ⟨(NuPath.toCheckNu hw (NuPath.top ν)).rightFlush⟩]` inside `NuTreeTamari (checkNu ν w)`. -/
def orderIsoIccCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightNuTreeTamari ν w hw ≃o
      Set.Icc
        (⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩ : NuTreeTamari (checkNu ν w))
        ⟨(NuPath.toCheckNu hw (NuPath.top ν)).rightFlush⟩ where
  toFun x := ⟨⟨x.tree.toNuTree⟩, ⟨(orderIsoIciCheckNu hw x).2, by
    have htop : x ≤ (⊤ : WeightNuTreeTamari ν w hw) := le_top
    rw [le_iff, tree_top, ← WeightNuTree.rightFlush_top hw, WeightNuTree.tamariLE_iff_toNuTree,
      WeightNuTree.toNuTree_rightFlush] at htop
    exact htop⟩⟩
  invFun y := (orderIsoIciCheckNu hw).symm ⟨y.1, y.2.1⟩
  left_inv _ := WeightNuTreeTamari.ext (WeightNuTree.ext rfl)
  right_inv _ := Subtype.ext (NuTreeTamari.ext (NuTree.ext rfl))
  map_rel_iff' {x y} := (WeightNuTree.tamariLE_iff_toNuTree x.tree y.tree).symm

/-- Forward evaluation of `WeightNuTreeTamari.orderIsoIccCheckNu`. -/
@[simp, grind =] theorem orderIsoIccCheckNu_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (x : WeightNuTreeTamari ν w hw) :
    (orderIsoIccCheckNu hw x : NuTreeTamari (checkNu ν w)) = ⟨x.tree.toNuTree⟩ := rfl

/-- Inverse evaluation of `WeightNuTreeTamari.orderIsoIccCheckNu` on `.tree.toNuTree`. -/
@[simp, grind =] theorem toNuTree_orderIsoIccCheckNu_symm {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (y : Set.Icc
      (⟨(NuPath.toCheckNu hw (NuPath.bottom ν)).rightFlush⟩ : NuTreeTamari (checkNu ν w))
      ⟨(NuPath.toCheckNu hw (NuPath.top ν)).rightFlush⟩) :
    ((orderIsoIccCheckNu hw).symm y).tree.toNuTree = y.1.tree := NuTree.ext rfl

/-- Covering relations `x ⋖ y` in `WeightNuTreeTamari ν w hw` are precisely single
$\check{\nu}$-rotations `WeightNuTree.RotationStep x.tree y.tree`. -/
theorem covBy_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {x y : WeightNuTreeTamari ν w hw} :
    x ⋖ y ↔ WeightNuTree.RotationStep x.tree y.tree := by
  let e := (rightFlushOrderIso hw).symm
  have hcov : x ⋖ y ↔ e x ⋖ e y := by
    simp only [CovBy, e.lt_iff_lt]
    refine and_congr_right fun _ ↦
      ⟨fun h c hac hcb ↦ h (by rwa [← e.lt_iff_lt, e.apply_symm_apply])
          (by rwa [← e.lt_iff_lt, e.apply_symm_apply]),
        fun h c hac hcb ↦ h (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩
  rw [hcov, WeightTamari.covBy_iff]
  dsimp only [e]
  rw [rightFlushOrderIso_symm_apply, rightFlushOrderIso_symm_apply,
    WeightNuTree.rotationStep_rightFlush_iff hw, x.tree.rightFlush_leftFlush,
    y.tree.rightFlush_leftFlush]

end WeightNuTreeTamari

end WeightNuTreePoset

/-! ### Benchmark Witnesses on $\nu = ENEEN = (1, 2, 0)$ -/

section Benchmarks

private lemma prefixSum_checkNu_eneen_w1_1 :
    TauCeti.prefixSum 1 (checkNu ![1, 2, 0] ![1, 0]) = 2 := by
  rw [checkNu_eneen_benchmark, TauCeti.prefixSum_def]; decide

private lemma prefixSum_checkNu_eneen_w1_2 :
    TauCeti.prefixSum 2 (checkNu ![1, 2, 0] ![1, 0]) = 3 := by
  rw [checkNu_eneen_benchmark, TauCeti.prefixSum_def]; decide

private lemma prefixSum_checkNu_eneen_w1_3 :
    TauCeti.prefixSum 3 (checkNu ![1, 2, 0] ![1, 0]) = 3 := by
  rw [checkNu_eneen_benchmark, TauCeti.prefixSum_def]; decide

private lemma rightFlushForbidden_succ_eq_wt {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν)
    (k : ℕ) (hk : k < n + 1) (r : Finset ℕ) (hne : r.Nonempty)
    (hr : rightFlushRow μ ⟨k, hk⟩ = r) :
    rightFlushForbidden μ (k + 1) = rightFlushForbidden μ k ∪ r.erase (r.min' hne) := by
  change rightFlushForbidden μ ((⟨k, hk⟩ : Fin (n + 1)).1 + 1) = _
  rw [rightFlushForbidden_succ]; subst hr; rfl

/-- Benchmark evaluation of `leftProfile` on `ν = ![1, 2, 0]` (`ENEEN`) for `w = ![1, 0]` and
`w = ![0, 0]`. -/
theorem leftProfile_eneen_benchmark :
    leftProfile ![1, 2, 0] ![1, 0] = ![1, 0, 0] ∧
      leftProfile ![1, 2, 0] ![0, 0] = ![2, 0, 0] := by
  constructor <;> (ext y; fin_cases y <;> (rw [leftProfile_apply]; decide))

/-- Positive and negative membership witnesses for `weightFerrersFinset` on `ν = ![1, 2, 0]`
(`ENEEN`) with `w = ![1, 0]` and `w = ![0, 0]`: verifies the exact 10-point diagram for
`w = ![1, 0]`, `(0, 0) ∉ weightFerrersFinset ![1, 2, 0] ![1, 0]`,
`(1, 0) ∈ weightFerrersFinset ![1, 2, 0] ![1, 0]`, and
`(1, 0), (0, 0) ∉ weightFerrersFinset ![1, 2, 0] ![0, 0]`. -/
theorem weightFerrersFinset_eneen_benchmark :
    weightFerrersFinset ![1, 2, 0] ![1, 0] =
      {(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} ∧
      (0, 0) ∉ weightFerrersFinset ![1, 2, 0] ![1, 0] ∧
      (1, 0) ∈ weightFerrersFinset ![1, 2, 0] ![1, 0] ∧
      (1, 0) ∉ weightFerrersFinset ![1, 2, 0] ![0, 0] ∧
      (0, 0) ∉ weightFerrersFinset ![1, 2, 0] ![0, 0] := by
  have hprof := leftProfile_eneen_benchmark
  have hset : weightFerrersFinset ![1, 2, 0] ![1, 0] =
      {(1, 0), (2, 0), (0, 1), (1, 1), (2, 1), (3, 1), (0, 2), (1, 2), (2, 2), (3, 2)} := by
    ext ⟨x, y⟩
    rw [mem_weightFerrersFinset, isWeightFerrersPoint_iff, hprof.1]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hlo, hhi⟩
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
      · rw [prefixSum_checkNu_eneen_w1_1] at hhi; change 1 ≤ x at hlo; omega
      · rw [prefixSum_checkNu_eneen_w1_2] at hhi; omega
      · rw [prefixSum_checkNu_eneen_w1_3] at hhi; omega
    · intro hmem
      have hy : y ≤ 2 := by omega
      refine ⟨hy, ?_, ?_⟩
      · rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
        · change 1 ≤ x; omega
        · change 0 ≤ x; omega
        · change 0 ≤ x; omega
      · rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
        · rw [prefixSum_checkNu_eneen_w1_1]; omega
        · rw [prefixSum_checkNu_eneen_w1_2]; omega
        · rw [prefixSum_checkNu_eneen_w1_3]; omega
  refine ⟨hset, by rw [hset]; decide, by rw [hset]; decide, ?_, ?_⟩
  · rw [mem_weightFerrersFinset, isWeightFerrersPoint_iff, hprof.2]
    rintro ⟨_, hlo, _⟩; change 2 ≤ 1 at hlo; omega
  · rw [mem_weightFerrersFinset, isWeightFerrersPoint_iff, hprof.2]
    rintro ⟨_, hlo, _⟩; change 2 ≤ 0 at hlo; omega

/-- Concrete `WeightNuTree` / `WeightNuTreeTamari` benchmark on `ν = ![1, 2, 0]` (`ENEEN`) with
`w = ![1, 0]`: evaluates the node set of `WeightNuTree.rightFlush hw μ₁` for `μ₁ = (1, 1, 1)`,
verifies lattice meet and join `(TA ⊓ TB = T₁, TA ⊔ TB = ⊤)` for `μ_A = (0, 2, 1)` and
`μ_B = (1, 0, 2)`, and exhibits positive and negative cover witnesses. -/
theorem weightNuTree_eneen_lattice_covBy_witness :
    let ν : Fin 3 → ℕ := ![1, 2, 0]; let w : Fin 2 → ℕ := ![1, 0]
    ∃ (hw : IsIncrementVec ν w) (T₁ TA TB : WeightNuTree ν w hw),
      T₁.rowCount = ![1, 1, 1] ∧ TA.rowCount = ![0, 2, 1] ∧ TB.rowCount = ![1, 0, 2] ∧
      T₁.nodes = {(1, 0), (2, 0), (1, 1), (3, 1), (0, 2), (1, 2)} ∧
      ((⟨TA⟩ : WeightNuTreeTamari ν w hw) ⊓ ⟨TB⟩) = ⟨T₁⟩ ∧
      ((⟨TA⟩ : WeightNuTreeTamari ν w hw) ⊔ ⟨TB⟩) = ⊤ ∧
      (⟨T₁⟩ : WeightNuTreeTamari ν w hw) ⋖ ⟨TA⟩ ∧
      ¬ ((⟨T₁⟩ : WeightNuTreeTamari ν w hw) ⋖ ⊤) := by
  obtain ⟨hw, μ₁, μA, μB, h1, hA, hB, hinf, hsup⟩ := weightTamari_lattice_eneen_benchmark
  let T₁ := WeightNuTree.rightFlush hw μ₁
  let TA := WeightNuTree.rightFlush hw μA
  let TB := WeightNuTree.rightFlush hw μB
  have hT1_rc : T₁.rowCount = ![1, 1, 1] := by ext i; rw [WeightNuTree.rowCount_rightFlush, h1]
  have hTA_rc : TA.rowCount = ![0, 2, 1] := by ext i; rw [WeightNuTree.rowCount_rightFlush, hA]
  have hTB_rc : TB.rowCount = ![1, 0, 2] := by ext i; rw [WeightNuTree.rowCount_rightFlush, hB]
  have hT1_nodes : T₁.nodes = {(1, 0), (2, 0), (1, 1), (3, 1), (0, 2), (1, 2)} := by
    let η₁ := NuPath.toCheckNu hw μ₁
    have hη1 : η₁.rowSteps = ![1, 1, 1] := by ext i; rw [NuPath.rowSteps_toCheckNu, h1]
    have hrow0 : rightFlushRow η₁ 0 = {1, 2} := by
      rw [rightFlushRow_def, Fin.val_zero, zero_add, prefixSum_checkNu_eneen_w1_1, hη1,
        rightFlushForbidden_zero, sdiff_empty]; decide
    have hforb1 : rightFlushForbidden η₁ 1 = {2} := by
      rw [rightFlushForbidden_succ_eq_wt η₁ 0 (by decide) {1, 2} ⟨1, by decide⟩ hrow0,
        rightFlushForbidden_zero, empty_union]; decide
    have hrow1 : rightFlushRow η₁ 1 = {1, 3} := by
      rw [rightFlushRow_def, Fin.val_one, prefixSum_checkNu_eneen_w1_2, hη1, hforb1]; decide
    have hforb2 : rightFlushForbidden η₁ 2 = {2, 3} := by
      rw [rightFlushForbidden_succ_eq_wt η₁ 1 (by decide) {1, 3} ⟨1, by decide⟩ hrow1, hforb1]
      decide
    have hrow2 : rightFlushRow η₁ 2 = {0, 1} := by
      rw [rightFlushRow_def, Fin.val_two, prefixSum_checkNu_eneen_w1_3, hη1, hforb2]; decide
    ext ⟨x, y⟩
    rw [WeightNuTree.nodes_rightFlush, NuPath.mem_rightFlush_iff]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hx⟩
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
      · have hx' : x ∈ ({1, 2} : Finset ℕ) := by simpa [η₁, ← hrow0] using hx
        simp only [mem_insert, mem_singleton] at hx'; omega
      · have hx' : x ∈ ({1, 3} : Finset ℕ) := by simpa [η₁, ← hrow1] using hx
        simp only [mem_insert, mem_singleton] at hx'; omega
      · have hx' : x ∈ ({0, 1} : Finset ℕ) := by simpa [η₁, ← hrow2] using hx
        simp only [mem_insert, mem_singleton] at hx'; omega
    · intro hmem
      refine ⟨by omega, ?_⟩
      rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
      · change x ∈ rightFlushRow η₁ 0; rw [hrow0]; simp only [mem_insert, mem_singleton]; omega
      · change x ∈ rightFlushRow η₁ 1; rw [hrow1]; simp only [mem_insert, mem_singleton]; omega
      · change x ∈ rightFlushRow η₁ 2; rw [hrow2]; simp only [mem_insert, mem_singleton]; omega
  have htree_inf : ((⟨TA⟩ : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw) ⊓ ⟨TB⟩) = ⟨T₁⟩ := by
    change WeightNuTreeTamari.rightFlushOrderIso hw ⟨μA⟩ ⊓
        WeightNuTreeTamari.rightFlushOrderIso hw ⟨μB⟩ =
      WeightNuTreeTamari.rightFlushOrderIso hw ⟨μ₁⟩
    rw [← WeightNuTreeTamari.rightFlushOrderIso_inf hw, hinf]
  have htree_sup : ((⟨TA⟩ : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw) ⊔ ⟨TB⟩) = ⊤ := by
    change WeightNuTreeTamari.rightFlushOrderIso hw ⟨μA⟩ ⊔
        WeightNuTreeTamari.rightFlushOrderIso hw ⟨μB⟩ = ⊤
    rw [← WeightNuTreeTamari.rightFlushOrderIso_sup hw, hsup]
    exact OrderIso.map_top (WeightNuTreeTamari.rightFlushOrderIso hw)
  have hexc0 : excursionEndRow ![1, 0] hw μ₁ 0 = 1 := by
    refine (excursionEndRow_eq_iff ![1, 0] hw μ₁ 0).mpr ⟨by decide, ?_, ?_⟩
    · simp only [weightEndAlt_def, weightAltitude_def, TauCeti.prefixSum_def, h1]; decide
    · intro t ht1 ht2; have ht1' : 0 < t.1 := ht1; have ht2' : t.1 < 1 := ht2; omega
  have hcov_pos : (⟨T₁⟩ : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw) ⋖ ⟨TA⟩ := by
    rw [WeightNuTreeTamari.covBy_iff, ← WeightNuTree.rotationStep_rightFlush_iff hw]
    exact ⟨0, by rw [h1]; decide, by
      ext i; rw [rowSteps_weightRotate, hexc0, h1, hA]; fin_cases i <;> decide⟩
  have hcov_neg : ¬ ((⟨T₁⟩ : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw) ⋖ ⊤) := by
    intro hcov
    have hlt2 : (⟨TA⟩ : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw) < ⊤ := by
      refine lt_of_le_of_ne le_top fun heq ↦ ?_
      have hrc := congrArg (fun u : WeightNuTreeTamari ![1, 2, 0] ![1, 0] hw ↦
        u.tree.rowCount 1) heq
      dsimp only at hrc
      rw [hTA_rc, WeightNuTreeTamari.tree_top, ← WeightNuTree.rightFlush_top hw,
        WeightNuTree.rowCount_rightFlush, NuPath.rowSteps_top] at hrc
      exact absurd hrc (by decide)
    exact hcov.2 hcov_pos.lt hlt2
  exact ⟨hw, T₁, TA, TB, hT1_rc, hTA_rc, hTB_rc, hT1_nodes, htree_inf, htree_sup, hcov_pos,
    hcov_neg⟩

end Benchmarks

end Papers.arxiv_2305_02250
