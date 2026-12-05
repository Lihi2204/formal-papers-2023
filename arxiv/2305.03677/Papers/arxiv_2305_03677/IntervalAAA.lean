module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Barycentric.ArrowheadPencil
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Data.Finset.Sort

import Mathlib.Order.Prod.Lex.Basic

/-!
# Continuum AAA Rational Approximation on `[-1, 1]`

This module formalizes the real-interval (`[-1, 1]`) continuum AAA algorithm (`aaax`),
adaptive sample grid, initial constant early-exit branch, active-support `prz` bad-pole filter and
pole-free fallback invariant, node-guarded `barycentricReval` evaluation, stopping/step
reachability, and a-posteriori `XS(S, 30)` fine-grid check from Driscoll, Nakatsukasa, and
Trefethen (`arXiv:2305.03677`).

## Main declarations

* **Adaptive sample grid `XS(S, p)`, local 3-out / 6-in refinement, and `~6m` schedule**:
  `Papers.arxiv_2305_03677.intervalSampleGrid`,
  `Papers.arxiv_2305_03677.intervalSampleGrid_mem_Ioo_cell`,
  `Papers.arxiv_2305_03677.intervalSampleGrid_mem_Ioo`,
  `Papers.arxiv_2305_03677.intervalSampleGrid_ne_support`,
  `Papers.arxiv_2305_03677.strictMono_intervalSampleGrid_toLex`,
  `Papers.arxiv_2305_03677.intervalSampleGrid_injective`,
  `Papers.arxiv_2305_03677.card_intervalSampleGrid_image`,
  `Papers.arxiv_2305_03677.insertSupport`,
  `Papers.arxiv_2305_03677.isStrictIntervalSubdivision_insertSupport`,
  `Papers.arxiv_2305_03677.range_intervalSampleGrid_insertSupport`,
  `Papers.arxiv_2305_03677.card_insertSupport_removed_and_added`,
  `Papers.arxiv_2305_03677.card_insertSupport_removed_and_added_three`,
  `Papers.arxiv_2305_03677.aaaxSamplePerInterval`, `Papers.arxiv_2305_03677.aaaxGridCard`,
  `Papers.arxiv_2305_03677.aaaxFixedThreeInteriorPoints`,
  `Papers.arxiv_2305_03677.aaaxFixedThreeInteriorPoints_eq`.
* **Active support, pole-free fallback, `prz` bad-pole filter, and `aaax` loop**:
  `Papers.arxiv_2305_03677.activeSupport`, `Papers.arxiv_2305_03677.mem_activeSupport`,
  `Papers.arxiv_2305_03677.activeSupport_zero`,
  `Papers.arxiv_2305_03677.activeSupport_ofReal`,
  `Papers.arxiv_2305_03677.activeSupport_smul`, `Papers.arxiv_2305_03677.activeSupportEmb`,
  `Papers.arxiv_2305_03677.activeSupport_nonempty_of_ne_zero`,
  `Papers.arxiv_2305_03677.activeSupport_nonempty_of_norm_eq_one`,
  `Papers.arxiv_2305_03677.map_univ_activeSupportEmb`,
  `Papers.arxiv_2305_03677.activeSupportEmb_mem`,
  `Papers.arxiv_2305_03677.barycentricDenPoly_map`,
  `Papers.arxiv_2305_03677.barycentricNumPoly_map`,
  `Papers.arxiv_2305_03677.barycentricDenPoly_activeSupport`,
  `Papers.arxiv_2305_03677.barycentricNumPoly_activeSupport`,
  `Papers.arxiv_2305_03677.barycentricDen_activeSupport`,
  `Papers.arxiv_2305_03677.barycentricNum_activeSupport`,
  `Papers.arxiv_2305_03677.barycentricQuot_activeSupport`,
  `Papers.arxiv_2305_03677.barycentricReval_activeSupport_eq_barycentricPolyQuot`,
  `Papers.arxiv_2305_03677.barycentricReval_activeSupport_of_notMem`,
  `Papers.arxiv_2305_03677.barycentricReval_activeSupport_node`,
  `Papers.arxiv_2305_03677.barycentricReval_activeSupport_sampleGrid`,
  `Papers.arxiv_2305_03677.initSupport`, `Papers.arxiv_2305_03677.initWeights`,
  `Papers.arxiv_2305_03677.isStrictIntervalSubdivision_initSupport`,
  `Papers.arxiv_2305_03677.activeSupport_initWeights`,
  `Papers.arxiv_2305_03677.eval_initSupport_initWeights`,
  `Papers.arxiv_2305_03677.HasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.hasBadPoleOnInterval_zero_weights`,
  `Papers.arxiv_2305_03677.w_ne_zero_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.not_hasBadPoleOnInterval_singleton_weight`,
  `Papers.arxiv_2305_03677.not_hasBadPoleOnInterval_init`,
  `Papers.arxiv_2305_03677.hasBadPoleOnInterval_iff_exists_complex_arrowhead_eig`,
  `Papers.arxiv_2305_03677.hasBadPoleOnInterval_iff_exists_complex_arrowhead_eigenvector`,
  `Papers.arxiv_2305_03677.analyticAt_eval_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.continuousOn_eval_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.analyticAt_reval_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.continuousOn_reval_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.active_eval_node_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.denom_ne_zero_on_sampleGrid_of_not_hasBadPoleOnInterval`,
  `Papers.arxiv_2305_03677.aaaxSampleFlat`, `Papers.arxiv_2305_03677.aaaxWeights`,
  `Papers.arxiv_2305_03677.gridMaxError`, `Papers.arxiv_2305_03677.aaaxGreedyIndex`,
  `Papers.arxiv_2305_03677.aaaxInitGrid`, `Papers.arxiv_2305_03677.aaaxInitMean`,
  `Papers.arxiv_2305_03677.aaaxInitStd`, `Papers.arxiv_2305_03677.AaaxEarlyExit`,
  `Papers.arxiv_2305_03677.aaaxEarlyExit_const_approximant`,
  `Papers.arxiv_2305_03677.aaaxFmax`, `Papers.arxiv_2305_03677.AaaxShouldStop`,
  `Papers.arxiv_2305_03677.aaaxShouldStop_witness`, `Papers.arxiv_2305_03677.aaaxStepError`,
  `Papers.arxiv_2305_03677.AaaxReachable`, `Papers.arxiv_2305_03677.AaaxReachable.invariant`,
  `Papers.arxiv_2305_03677.AaaxReachable.step_or_stop`.
* **A-posteriori `XS(S, 30)` fine-grid error check**:
  `Papers.arxiv_2305_03677.aaaxFineGrid`, `Papers.arxiv_2305_03677.aaaxFineGrid_mem_Icc`,
  `Papers.arxiv_2305_03677.aaaxFineGrid_injective`, `Papers.arxiv_2305_03677.aaaxFinalError`,
  `Papers.arxiv_2305_03677.aaaxFinalError_nonneg`,
  `Papers.arxiv_2305_03677.abs_sub_le_aaaxFinalError`,
  `Papers.arxiv_2305_03677.aaaxFinalGrid_denom_ne_zero`,
  `Papers.arxiv_2305_03677.AaaxReachable.finalGrid_invariant`.

## Source correspondence

`p.tex` (Section 2 lines 297--420, Section 7 lines 1114--1124)
and `aaax.m`:
* Section 2 lines 305--382, Section 7 lines 1114--1124, `aaax.m:27, 88-92`: `intervalSampleGrid`,
  `insertSupport`, `range_intervalSampleGrid_insertSupport`, `aaaxSamplePerInterval`,
  `aaaxGridCard`, and `aaaxFixedThreeInteriorPoints_eq`.
* Section 2 lines 326--405, `aaax.m:17-56, 77-78, 94-121`: `activeSupport`, `activeSupportEmb`,
  `initSupport`, `initWeights`, `aaaxInitGrid`, `aaaxInitMean`, `aaaxInitStd`, `AaaxEarlyExit`,
  `HasBadPoleOnInterval`, active-weight arrowhead-pencil equivalence, `aaaxWeights`,
  `aaaxGreedyIndex`, `aaaxFmax`, `AaaxShouldStop`, `AaaxReachable`, `AaaxReachable.invariant`,
  `AaaxReachable.step_or_stop`, `aaaxFineGrid`, `aaaxFinalError`, and
  `AaaxReachable.finalGrid_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2305_03677

open PaperLib.NumericalAnalysis

/-! ### Section 2: Adaptive Sample Grid `XS(S, p)`, 3-out / 6-in Refinement, and `~6m` Schedule -/

section SampleGrid

/-- Adaptive interior sample grid `XS(S, p)` placing `p` equispaced points inside each cell. -/
noncomputable def intervalSampleGrid {N : ℕ} (s : Fin (N + 1) → ℝ) (p : ℕ) :
    Fin N × Fin p → ℝ :=
  fun ik ↦ s ik.1.castSucc + ((ik.2.val + 1 : ℝ) / (p + 1 : ℝ)) * (s ik.1.succ - s ik.1.castSucc)
/-- Definitional expansion of `Papers.arxiv_2305_03677.intervalSampleGrid`. -/
theorem intervalSampleGrid_def {N : ℕ} (s : Fin (N + 1) → ℝ) (p : ℕ) :
    intervalSampleGrid s p =
      fun ik ↦ s ik.1.castSucc +
        ((ik.2.val + 1 : ℝ) / (p + 1 : ℝ)) * (s ik.1.succ - s ik.1.castSucc) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2305_03677.intervalSampleGrid`. -/
@[simp, grind =]
theorem intervalSampleGrid_apply {N : ℕ} (s : Fin (N + 1) → ℝ) (p : ℕ) (i : Fin N) (k : Fin p) :
    intervalSampleGrid s p (i, k) =
      s i.castSucc + ((k.val + 1 : ℝ) / (p + 1 : ℝ)) * (s i.succ - s i.castSucc) := rfl

/-- Every sample node `(i, k)` lies strictly inside its cell `(s i.castSucc, s i.succ)`. -/
theorem intervalSampleGrid_mem_Ioo_cell {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) (i : Fin N) (k : Fin p) :
    intervalSampleGrid s p (i, k) ∈ Set.Ioo (s i.castSucc) (s i.succ) := by
  have hdiff : 0 < s i.succ - s i.castSucc := sub_pos.mpr (hs.apply_castSucc_lt_succ i)
  have hp_pos : (0 : ℝ) < (p + 1 : ℝ) := by positivity
  have hfrac_pos := div_pos (by positivity : (0 : ℝ) < k.val + 1) hp_pos
  have hfrac_lt : ((k.val + 1 : ℝ) / (p + 1 : ℝ)) < 1 :=
    (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.add_lt_add_right k.isLt 1)
  rw [intervalSampleGrid_apply]; exact ⟨by nlinarith, by nlinarith⟩

/-- Every sample node lies strictly inside the ambient interval `(a, b)`. -/
theorem intervalSampleGrid_mem_Ioo {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) (ik : Fin N × Fin p) :
    intervalSampleGrid s p ik ∈ Set.Ioo a b := by
  have hcell := intervalSampleGrid_mem_Ioo_cell hs p ik.1 ik.2
  exact ⟨lt_of_le_of_lt (hs.isIntervalSubdivision.mem_Icc ik.1.castSucc).1 hcell.1,
    lt_of_lt_of_le hcell.2 (hs.isIntervalSubdivision.mem_Icc ik.1.succ).2⟩

/-- Sample nodes are strictly disjoint from all support nodes. -/
theorem intervalSampleGrid_ne_support {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) (ik : Fin N × Fin p)
    (j : Fin (N + 1)) : intervalSampleGrid s p ik ≠ s j := by
  intro heq; have hcell := intervalSampleGrid_mem_Ioo_cell hs p ik.1 ik.2; rw [heq] at hcell
  have h1 : ik.1.castSucc < j := hs.strictMono.lt_iff_lt.mp hcell.1
  have h2 : j < ik.1.succ := hs.strictMono.lt_iff_lt.mp hcell.2
  rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega

/-- `intervalSampleGrid s p` is strictly increasing for the lexicographic order. -/
theorem strictMono_intervalSampleGrid_toLex {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) :
    StrictMono (fun x : Lex (Fin N × Fin p) ↦ intervalSampleGrid s p (ofLex x)) := by
  intro x y hxy; rcases Prod.Lex.lt_iff.mp hxy with hfst | ⟨hfst, hsnd⟩
  · have hle : (ofLex x).1.succ ≤ (ofLex y).1.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; rw [Fin.lt_def] at hfst; omega
    exact lt_trans (lt_of_lt_of_le (intervalSampleGrid_mem_Ioo_cell hs p _ _).2
      (hs.strictMono.monotone hle)) (intervalSampleGrid_mem_Ioo_cell hs p _ _).1
  · rcases hx : ofLex x with ⟨i, k₁⟩; rcases hy : ofLex y with ⟨j, k₂⟩
    rw [hx, hy] at hfst hsnd; dsimp only at hfst hsnd; subst hfst
    have hdiff : 0 < s i.succ - s i.castSucc := sub_pos.mpr (hs.apply_castSucc_lt_succ i)
    have hfrac := div_lt_div_of_pos_right
      (by exact_mod_cast Nat.succ_lt_succ (Fin.lt_def.mp hsnd) : (k₁.val + 1 : ℝ) < k₂.val + 1)
      (by positivity : (0 : ℝ) < (p + 1 : ℝ))
    change intervalSampleGrid s p (ofLex x) < intervalSampleGrid s p (ofLex y)
    rw [hx, hy, intervalSampleGrid_apply, intervalSampleGrid_apply]; nlinarith

/-- `intervalSampleGrid s p` is injective for every strict interval subdivision `s`. -/
theorem intervalSampleGrid_injective {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) :
    Function.Injective (intervalSampleGrid s p) :=
  fun _ _ hxy ↦ congrArg ofLex ((strictMono_intervalSampleGrid_toLex hs p).injective hxy)

/-- Exact cardinality of the finite image of `intervalSampleGrid s p` is `p * N`. -/
theorem card_intervalSampleGrid_image {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (p : ℕ) :
    (Finset.univ.image (intervalSampleGrid s p)).card = p * N := by
  rw [Finset.card_image_of_injective _ (intervalSampleGrid_injective hs p), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Inserting a new support point `sNew` into cell `j` of `s : Fin (N + 1) → ℝ`. -/
def insertSupport {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ) : Fin (N + 2) → ℝ :=
  j.succ.castSucc.insertNth sNew s
/-- Definitional expansion of `Papers.arxiv_2305_03677.insertSupport`. -/
theorem insertSupport_def {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ) :
    insertSupport s j sNew = j.succ.castSucc.insertNth sNew s := rfl

/-- Evaluation of `insertSupport` at the newly inserted index `j.castSucc.succ`. -/
@[simp, grind =]
theorem insertSupport_apply_mid {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ) :
    insertSupport s j sNew j.castSucc.succ = sNew := by
  rw [Fin.succ_castSucc]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) _ _ _

/-- Evaluation of `insertSupport` on indices `i.val ≤ j.val` below the insertion slot. -/
theorem insertSupport_apply_castSucc_of_le {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ)
    {i : Fin (N + 1)} (hi : i.val ≤ j.val) : insertSupport s j sNew i.castSucc = s i := by
  have heq : j.succ.castSucc.succAbove i = i.castSucc := by
    apply Fin.succAbove_of_castSucc_lt
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_succ]; omega
  rw [insertSupport_def, ← heq]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j.succ.castSucc sNew s i

/-- Evaluation of `insertSupport` on indices `j.val < i.val` above the insertion slot. -/
theorem insertSupport_apply_succ_of_gt {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ)
    {i : Fin (N + 1)} (hi : j.val < i.val) : insertSupport s j sNew i.succ = s i := by
  have heq : j.succ.castSucc.succAbove i = i.succ := by
    apply Fin.succAbove_of_le_castSucc
    rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc]; omega
  rw [insertSupport_def, ← heq]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j.succ.castSucc sNew s i

/-- The range of `insertSupport s j sNew` is `insert sNew (Set.range s)`. -/
theorem range_insertSupport {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin N) (sNew : ℝ) :
    Set.range (insertSupport s j sNew) = insert sNew (Set.range s) := by
  ext x; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i = j.succ.castSucc
    · left; rw [hi, Fin.castSucc_succ, insertSupport_apply_mid]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      right; exact ⟨k, (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ _).symm⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨j.castSucc.succ, insertSupport_apply_mid s j _⟩
    · exact ⟨_, Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) j.succ.castSucc sNew s k⟩

/-- Inserting `sNew ∈ (s j.castSucc, s j.succ)` preserves `Order.IsStrictIntervalSubdivision`. -/
theorem isStrictIntervalSubdivision_insertSupport {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (j : Fin N) {sNew : ℝ}
    (hsNew : sNew ∈ Set.Ioo (s j.castSucc) (s j.succ)) :
    Order.IsStrictIntervalSubdivision (insertSupport s j sNew) a b := by
  rw [Order.isStrictIntervalSubdivision_iff]; refine ⟨?_, ?_, ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    by_cases hlt : i.val < j.val
    · rw [show i.castSucc = (⟨i.val, by omega⟩ : Fin (N + 1)).castSucc from Fin.ext rfl,
        show i.succ = (⟨i.val + 1, by omega⟩ : Fin (N + 1)).castSucc from Fin.ext rfl,
        insertSupport_apply_castSucc_of_le s j sNew (by dsimp; omega),
        insertSupport_apply_castSucc_of_le s j sNew (by dsimp; omega)]
      exact hs.strictMono (by rw [Fin.lt_def]; simp)
    · by_cases heq : i.val = j.val
      · rw [show i.castSucc = j.castSucc.castSucc from Fin.ext (by simp [heq]),
          show i.succ = j.castSucc.succ from Fin.ext (by simp [heq]),
          insertSupport_apply_castSucc_of_le s j sNew (by simp), insertSupport_apply_mid]
        exact hsNew.1
      · by_cases hmid : i.val = j.val + 1
        · rw [show i.castSucc = j.castSucc.succ from Fin.ext (by simp [hmid]),
            show i.succ = j.succ.succ from Fin.ext (by simp [hmid]),
            insertSupport_apply_mid, insertSupport_apply_succ_of_gt s j sNew (by simp)]
          exact hsNew.2
        · rw [show i.castSucc = (⟨i.val - 1, by omega⟩ : Fin (N + 1)).succ from
              Fin.ext (by simp; omega),
            show i.succ = (⟨i.val, by omega⟩ : Fin (N + 1)).succ from Fin.ext (by simp),
            insertSupport_apply_succ_of_gt s j sNew (by dsimp; omega),
            insertSupport_apply_succ_of_gt s j sNew (by dsimp; omega)]
          exact hs.strictMono (by rw [Fin.lt_def]; dsimp; omega)
  · rw [show (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc from Fin.ext rfl,
      insertSupport_apply_castSucc_of_le s j sNew (by simp), hs.isIntervalSubdivision.apply_zero]
  · rw [show Fin.last (N + 1) = (Fin.last N).succ from Fin.ext rfl,
      insertSupport_apply_succ_of_gt s j sNew (by simp [j.isLt]),
      hs.isIntervalSubdivision.apply_last]

/-- Local sample-grid refinement identity (`p` removed, `2 * p` added; `3`-out / `6`-in). -/
theorem range_intervalSampleGrid_insertSupport {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (j : Fin N) (sNew : ℝ) (p : ℕ) :
    Set.range (intervalSampleGrid (insertSupport s j sNew) p) =
      (Set.range (intervalSampleGrid s p) \
          Set.range (fun k : Fin p ↦ intervalSampleGrid s p (j, k))) ∪
        (Set.range (fun k : Fin p ↦
            intervalSampleGrid (insertSupport s j sNew) p (j.castSucc, k)) ∪
          Set.range (fun k : Fin p ↦
            intervalSampleGrid (insertSupport s j sNew) p (j.succ, k))) := by
  let s' := insertSupport s j sNew
  have hcell_lt (i : Fin N) (hi : i.val < j.val) (k : Fin p) :
      intervalSampleGrid s' p (i.castSucc, k) = intervalSampleGrid s p (i, k) := by
    simp only [intervalSampleGrid_apply, s']
    rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext (by simp),
      insertSupport_apply_castSucc_of_le s j sNew (by simp; omega),
      insertSupport_apply_castSucc_of_le s j sNew (by simp; omega)]
  have hcell_gt (i : Fin N) (hi : j.val < i.val) (k : Fin p) :
      intervalSampleGrid s' p (i.succ, k) = intervalSampleGrid s p (i, k) := by
    simp only [intervalSampleGrid_apply, s']
    rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext (by simp),
      insertSupport_apply_succ_of_gt s j sNew (by simp; omega),
      insertSupport_apply_succ_of_gt s j sNew (by simp; omega)]
  have hnot_j (i0 : Fin N) (hne : i0 ≠ j) (k k' : Fin p) :
      intervalSampleGrid s p (j, k') ≠ intervalSampleGrid s p (i0, k) :=
    fun hk' ↦ hne (congrArg Prod.fst (intervalSampleGrid_injective hs p hk')).symm
  ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_sdiff, Prod.exists]; constructor
  · rintro ⟨i, k, rfl⟩
    by_cases hlt : i.val < j.val
    · let i0 : Fin N := ⟨i.val, by omega⟩
      have hij : i0 ≠ j := Fin.ne_of_lt (by simpa [Fin.lt_def, i0] using hlt)
      rw [show i = i0.castSucc from Fin.ext rfl, hcell_lt i0 hlt k]
      exact Or.inl ⟨⟨i0, k, rfl⟩, fun ⟨k', hk'⟩ ↦ hnot_j i0 hij k k' hk'⟩
    · by_cases heq : i.val = j.val
      · exact Or.inr (Or.inl ⟨k, by rw [show j.castSucc = i from Fin.ext (by simp [heq])]⟩)
      · by_cases hmid : i.val = j.val + 1
        · exact Or.inr (Or.inr ⟨k, by rw [show j.succ = i from Fin.ext (by simp [hmid])]⟩)
        · let i0 : Fin N := ⟨i.val - 1, by omega⟩
          have hgt : j.val < i0.val := by dsimp [i0]; omega
          have hij : i0 ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr hgt)
          rw [show i = i0.succ from Fin.ext (by simp [i0]; omega), hcell_gt i0 hgt k]
          exact Or.inl ⟨⟨i0, k, rfl⟩, fun ⟨k', hk'⟩ ↦ hnot_j i0 hij k k' hk'⟩
  · rintro (⟨⟨i, k, rfl⟩, hnotj⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne fun h : i = j ↦ hnotj ⟨k, by rw [h]⟩) with
          hlt | hgt
      · exact ⟨i.castSucc, k, hcell_lt i hlt k⟩
      · exact ⟨i.succ, k, hcell_gt i hgt k⟩
    · exact ⟨j.castSucc, k, rfl⟩
    · exact ⟨j.succ, k, rfl⟩

/-- Removed (`p`) and added (`2 * p`) sample point counts under local insertion refinement. -/
theorem card_insertSupport_removed_and_added {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (j : Fin N) {sNew : ℝ}
    (hsNew : sNew ∈ Set.Ioo (s j.castSucc) (s j.succ)) (p : ℕ) :
    (Finset.univ.image (fun k : Fin p ↦ intervalSampleGrid s p (j, k))).card = p ∧
      ((Finset.univ.image (fun k : Fin p ↦
          intervalSampleGrid (insertSupport s j sNew) p (j.castSucc, k))) ∪
        (Finset.univ.image (fun k : Fin p ↦
          intervalSampleGrid (insertSupport s j sNew) p (j.succ, k)))).card = 2 * p := by
  have hs' := isStrictIntervalSubdivision_insertSupport hs j hsNew
  have hinj' (q : Fin (N + 1)) : Function.Injective
      (fun k : Fin p ↦ intervalSampleGrid (insertSupport s j sNew) p (q, k)) :=
    fun _ _ h ↦ congrArg Prod.snd (intervalSampleGrid_injective hs' p h)
  have hdisj : Disjoint
      (Finset.univ.image (fun k : Fin p ↦
        intervalSampleGrid (insertSupport s j sNew) p (j.castSucc, k)))
      (Finset.univ.image (fun k : Fin p ↦
        intervalSampleGrid (insertSupport s j sNew) p (j.succ, k))) := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨k₁, -, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨k₂, -, hEq⟩
    have hval := congrArg (fun q ↦ q.1.val) (intervalSampleGrid_injective hs' p hEq)
    simp at hval
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _
      fun _ _ h ↦ congrArg Prod.snd (intervalSampleGrid_injective hs p h),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (hinj' _),
      Finset.card_image_of_injective _ (hinj' _), Finset.card_univ, Fintype.card_fin]; omega

/-- Specialization to `p = 3`: `3` sample points removed and `6` added across subcells. -/
theorem card_insertSupport_removed_and_added_three {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (j : Fin N) {sNew : ℝ}
    (hsNew : sNew ∈ Set.Ioo (s j.castSucc) (s j.succ)) :
    (Finset.univ.image (fun k : Fin 3 ↦ intervalSampleGrid s 3 (j, k))).card = 3 ∧
      ((Finset.univ.image (fun k : Fin 3 ↦
          intervalSampleGrid (insertSupport s j sNew) 3 (j.castSucc, k))) ∪
        (Finset.univ.image (fun k : Fin 3 ↦
          intervalSampleGrid (insertSupport s j sNew) 3 (j.succ, k)))).card = 6 :=
  card_insertSupport_removed_and_added hs j hsNew 3

/-- Adaptive sample count per subinterval `p(m) = max 3 (16 - m)`. -/
def aaaxSamplePerInterval (m : ℕ) : ℕ := max 3 (16 - m)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxSamplePerInterval`. -/
theorem aaaxSamplePerInterval_def (m : ℕ) : aaaxSamplePerInterval m = max 3 (16 - m) := rfl
/-- `aaaxSamplePerInterval m` is always at least `3`. -/
theorem aaaxSamplePerInterval_ge_three (m : ℕ) : 3 ≤ aaaxSamplePerInterval m := le_max_left _ _
/-- `aaaxSamplePerInterval m` is always strictly positive. -/
theorem aaaxSamplePerInterval_pos (m : ℕ) : 0 < aaaxSamplePerInterval m :=
  lt_of_lt_of_le (by decide : 0 < 3) (aaaxSamplePerInterval_ge_three m)
/-- Initial sample density at `m = 2`: `aaaxSamplePerInterval 2 = 14`. -/
@[simp, grind =] theorem aaaxSamplePerInterval_two : aaaxSamplePerInterval 2 = 14 := by decide
/-- Strictly decreasing transition on `2 ≤ m₁ < m₂ ≤ 13`. -/
theorem aaaxSamplePerInterval_strictAnti_le_thirteen {m₁ m₂ : ℕ} (h12 : m₁ < m₂) (h2 : m₂ ≤ 13) :
    aaaxSamplePerInterval m₂ < aaaxSamplePerInterval m₁ := by
  rw [aaaxSamplePerInterval_def, aaaxSamplePerInterval_def]; omega
/-- Constant `3` regime for `m ≥ 13`. -/
@[simp, grind =] theorem aaaxSamplePerInterval_of_ge_thirteen {m : ℕ} (hm : 13 ≤ m) :
    aaaxSamplePerInterval m = 3 := by rw [aaaxSamplePerInterval_def]; omega

/-- Sample-grid cardinality `p(m) * (m - 1)` (= Loewner row count) at `m` support points. -/
def aaaxGridCard (m : ℕ) : ℕ := aaaxSamplePerInterval m * (m - 1)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxGridCard`. -/
theorem aaaxGridCard_def (m : ℕ) : aaaxGridCard m = aaaxSamplePerInterval m * (m - 1) := rfl
/-- Loewner matrix row count `aaaxGridCard m` equals `3 * (m - 1)` for `m ≥ 13`. -/
theorem aaaxGridCard_of_ge_thirteen {m : ℕ} (hm : 13 ≤ m) : aaaxGridCard m = 3 * (m - 1) := by
  rw [aaaxGridCard_def, aaaxSamplePerInterval_of_ge_thirteen hm]

/-- Cumulative distinct interior sample count across `2 .. m` for fixed `p = 3` (`3` initial
points plus `6` per insertion; adding `2` endpoints gives `6 * m - 7 = 6 * d - 1`). -/
def aaaxFixedThreeInteriorPoints (m : ℕ) : ℕ := 3 + ∑ _k ∈ Finset.Ico 2 m, 6
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxFixedThreeInteriorPoints`. -/
theorem aaaxFixedThreeInteriorPoints_def (m : ℕ) :
    aaaxFixedThreeInteriorPoints m = 3 + ∑ _k ∈ Finset.Ico 2 m, 6 := rfl
/-- Exact cumulative interior point count `6 * m - 9` (`~6m`) for `p = 3` and `m ≥ 2`. -/
@[simp, grind =] theorem aaaxFixedThreeInteriorPoints_eq {m : ℕ} (hm : 2 ≤ m) :
    aaaxFixedThreeInteriorPoints m = 6 * m - 9 := by
  rw [aaaxFixedThreeInteriorPoints_def, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega

end SampleGrid

/-! ### Section 3: Active Support, Pole-Free Fallback, `prz` Bad-Pole Filter, and `aaax` Loop -/

section ActiveSupport

/-- Active nonzero-weight support `{j : ι | w j ≠ 0}`, matching `ii = find(wj~=0)` in `prz`. -/
noncomputable def activeSupport {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] (w : ι → 𝕜) : Finset ι :=
  by classical exact Finset.univ.filter (fun j ↦ w j ≠ 0)
/-- Definitional expansion of `Papers.arxiv_2305_03677.activeSupport`. -/
theorem activeSupport_def {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] (w : ι → 𝕜) :
    activeSupport w = by classical exact Finset.univ.filter (fun j ↦ w j ≠ 0) := rfl
/-- Membership characterization for `Papers.arxiv_2305_03677.activeSupport`. -/
@[simp, grind =] theorem mem_activeSupport {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] {w : ι → 𝕜}
    {j : ι} : j ∈ activeSupport w ↔ w j ≠ 0 := by classical simp [activeSupport_def]

/-- The zero weight function has empty active support. -/
@[simp, grind =] theorem activeSupport_zero {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜] :
    activeSupport (0 : ι → 𝕜) = ∅ := by ext j; simp

/-- Real-to-complex coercion preserves `activeSupport`. -/
theorem activeSupport_ofReal {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    activeSupport (fun j ↦ (w j : ℂ)) = activeSupport w := by ext j; simp [Complex.ofReal_eq_zero]

/-- Scaling weights by a nonzero scalar `c` leaves `activeSupport` invariant. -/
theorem activeSupport_smul {ι 𝕜 : Type*} [Fintype ι] [Semiring 𝕜] [NoZeroDivisors 𝕜]
    {c : 𝕜} (hc : c ≠ 0) (w : ι → 𝕜) : activeSupport (c • w) = activeSupport w := by
  ext j; simp [hc]

/-- Every nonzero weight vector has nonempty active support. -/
theorem activeSupport_nonempty_of_ne_zero {ι 𝕜 : Type*} [Fintype ι] [Zero 𝕜]
    {w : ι → 𝕜} (hw : w ≠ 0) : (activeSupport w).Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply hw; ext j
  have hj : j ∉ activeSupport w := by rw [h]; exact Finset.notMem_empty j
  simpa using hj

/-- Every unit-`ℓ²`-norm weight vector has nonempty active support. -/
theorem activeSupport_nonempty_of_norm_eq_one {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜]
    {w : ι → 𝕜} (hw : ‖WithLp.toLp 2 w‖ = 1) : (activeSupport w).Nonempty := by
  refine activeSupport_nonempty_of_ne_zero fun h0 ↦ ?_
  have hzero : WithLp.toLp 2 w = 0 := by ext j; simp [h0]
  rw [hzero, norm_zero] at hw; exact zero_ne_one hw

/-- Order-preserving embedding `Fin (activeSupport w).card ↪ ι` onto `activeSupport w`. -/
noncomputable def activeSupportEmb {ι 𝕜 : Type*} [LinearOrder ι] [Fintype ι] [Zero 𝕜]
    (w : ι → 𝕜) : Fin (activeSupport w).card ↪ ι :=
  ((activeSupport w).orderEmbOfFin rfl).toEmbedding
/-- Definitional expansion of `Papers.arxiv_2305_03677.activeSupportEmb`. -/
theorem activeSupportEmb_def {ι 𝕜 : Type*} [LinearOrder ι] [Fintype ι] [Zero 𝕜] (w : ι → 𝕜) :
    activeSupportEmb w = ((activeSupport w).orderEmbOfFin rfl).toEmbedding := rfl
/-- The image of `Finset.univ` under `activeSupportEmb w` is `activeSupport w`. -/
@[simp, grind =] theorem map_univ_activeSupportEmb {ι 𝕜 : Type*} [LinearOrder ι] [Fintype ι]
    [Zero 𝕜] (w : ι → 𝕜) : Finset.univ.map (activeSupportEmb w) = activeSupport w := by
  simp [activeSupportEmb_def]

/-- Every index in the range of `activeSupportEmb w` lies in `activeSupport w`. -/
theorem activeSupportEmb_mem {ι 𝕜 : Type*} [LinearOrder ι] [Fintype ι] [Zero 𝕜]
    (w : ι → 𝕜) (i : Fin (activeSupport w).card) : activeSupportEmb w i ∈ activeSupport w :=
  Finset.orderEmbOfFin_mem (activeSupport w) rfl i

/-- Mapping a finite index set along an embedding `e : α ↪ β` preserves `barycentricDenPoly`. -/
theorem barycentricDenPoly_map {α β 𝕜 : Type*} [DecidableEq α] [DecidableEq β] [Field 𝕜]
    (s : Finset α) (e : α ↪ β) (z w : β → 𝕜) :
    barycentricDenPoly (s.map e) z w = barycentricDenPoly s (z ∘ e) (w ∘ e) := by
  rw [barycentricDenPoly_def, barycentricDenPoly_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [← Finset.map_erase, Finset.prod_map]

/-- Mapping a finite index set along an embedding `e : α ↪ β` preserves `barycentricNumPoly`. -/
theorem barycentricNumPoly_map {α β 𝕜 : Type*} [DecidableEq α] [DecidableEq β] [Field 𝕜]
    (s : Finset α) (e : α ↪ β) (z w f : β → 𝕜) :
    barycentricNumPoly (s.map e) z w f = barycentricNumPoly s (z ∘ e) (w ∘ e) (f ∘ e) := by
  rw [barycentricNumPoly_eq_barycentricDenPoly_mul, barycentricNumPoly_eq_barycentricDenPoly_mul]
  exact barycentricDenPoly_map s e z (fun j ↦ w j * f j)

/-- Pullback of `barycentricDenPoly` along `activeSupportEmb w` onto `activeSupport w`. -/
theorem barycentricDenPoly_activeSupport {ι 𝕜 : Type*} [DecidableEq ι] [LinearOrder ι]
    [Fintype ι] [Field 𝕜] (z w : ι → 𝕜) :
    barycentricDenPoly Finset.univ (z ∘ activeSupportEmb w) (w ∘ activeSupportEmb w) =
      barycentricDenPoly (activeSupport w) z w := by
  rw [← barycentricDenPoly_map, map_univ_activeSupportEmb]

/-- Pullback of `barycentricNumPoly` along `activeSupportEmb w` onto `activeSupport w`. -/
theorem barycentricNumPoly_activeSupport {ι 𝕜 : Type*} [DecidableEq ι] [LinearOrder ι]
    [Fintype ι] [Field 𝕜] (z w f : ι → 𝕜) :
    barycentricNumPoly Finset.univ (z ∘ activeSupportEmb w) (w ∘ activeSupportEmb w)
        (f ∘ activeSupportEmb w) =
      barycentricNumPoly (activeSupport w) z w f := by
  rw [← barycentricNumPoly_map, map_univ_activeSupportEmb]

/-- Restricting `barycentricDen` from `Finset.univ` to `activeSupport w` leaves it unchanged. -/
@[simp, grind =] theorem barycentricDen_activeSupport {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    (z w : ι → 𝕜) (x : 𝕜) :
    barycentricDen (activeSupport w) z w x = barycentricDen Finset.univ z w x := by
  rw [barycentricDen_def, barycentricDen_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp [not_ne_iff.mp (mt mem_activeSupport.mpr hj)]

/-- Restricting `barycentricNum` from `Finset.univ` to `activeSupport w` leaves it unchanged. -/
@[simp, grind =] theorem barycentricNum_activeSupport {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricNum (activeSupport w) z w f x = barycentricNum Finset.univ z w f x := by
  rw [barycentricNum_def, barycentricNum_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp [not_ne_iff.mp (mt mem_activeSupport.mpr hj)]

/-- Restricting `barycentricQuot` from `Finset.univ` to `activeSupport w` leaves it unchanged. -/
@[simp, grind =] theorem barycentricQuot_activeSupport {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    (z w f : ι → 𝕜) (x : 𝕜) :
    barycentricQuot (activeSupport w) z w f x = barycentricQuot Finset.univ z w f x := by
  rw [barycentricQuot_def, barycentricNum_activeSupport, barycentricDen_activeSupport,
    ← barycentricQuot_def]

/-- For injective `z` on `activeSupport w`, `barycentricReval` equals `barycentricPolyQuot`. -/
theorem barycentricReval_activeSupport_eq_barycentricPolyQuot {ι 𝕜 : Type*} [DecidableEq ι]
    [Fintype ι] [Field 𝕜] {z w : ι → 𝕜} (hz : Set.InjOn z (activeSupport w)) (f : ι → 𝕜)
    (x : 𝕜) :
    barycentricReval (activeSupport w) z w f x =
      barycentricPolyQuot (activeSupport w) z w f x :=
  (barycentricPolyQuot_eq_barycentricReval hz (fun _ hj ↦ mem_activeSupport.mp hj) f x).symm

/-- Off active nodes `z '' ↑(activeSupport w)`, `barycentricReval` equals `barycentricQuot`. -/
theorem barycentricReval_activeSupport_of_notMem {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    {z : ι → 𝕜} (w f : ι → 𝕜) {x : 𝕜} (hx : x ∉ z '' ↑(activeSupport w)) :
    barycentricReval (activeSupport w) z w f x = barycentricQuot Finset.univ z w f x := by
  rw [barycentricReval_of_notMem w f hx, barycentricQuot_activeSupport]

/-- For `z` injective on `activeSupport w` and `w j ≠ 0`, `barycentricReval` equals `f j`. -/
theorem barycentricReval_activeSupport_node {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]
    {z w : ι → 𝕜} (hz : Set.InjOn z (activeSupport w)) (f : ι → 𝕜) {j : ι} (hw : w j ≠ 0) :
    barycentricReval (activeSupport w) z w f (z j) = f j :=
  barycentricReval_node hz w f (mem_activeSupport.mpr hw)

/-- On `intervalSampleGrid s p ik`, `barycentricReval (activeSupport w)` matches `Finset.univ`. -/
theorem barycentricReval_activeSupport_sampleGrid {N : ℕ} {s : Fin (N + 1) → ℝ} {a b : ℝ}
    (hs : Order.IsStrictIntervalSubdivision s a b) (w f : Fin (N + 1) → ℝ)
    (p : ℕ) (ik : Fin N × Fin p) :
    barycentricReval (activeSupport w) s w f (intervalSampleGrid s p ik) =
      barycentricQuot Finset.univ s w f (intervalSampleGrid s p ik) := by
  refine barycentricReval_activeSupport_of_notMem w f ?_
  rintro ⟨j, -, hj⟩; exact intervalSampleGrid_ne_support hs p ik j hj.symm

end ActiveSupport

section BadPoleAndLoop

/-- Initial two-point support vector `S₀ = ![-1, 1]`. -/
def initSupport : Fin 2 → ℝ := ![-1, 1]
/-- Initial two-point opposite barycentric weights `w₀ = ![1, -1]`. -/
def initWeights : Fin 2 → ℝ := ![1, -1]
/-- Definitional expansion of `Papers.arxiv_2305_03677.initSupport`. -/
theorem initSupport_def : initSupport = ![-1, (1 : ℝ)] := rfl
/-- Definitional expansion of `Papers.arxiv_2305_03677.initWeights`. -/
theorem initWeights_def : initWeights = ![1, (-1 : ℝ)] := rfl

/-- `initSupport` is a strict interval subdivision of `[-1, 1]`. -/
theorem isStrictIntervalSubdivision_initSupport :
    Order.IsStrictIntervalSubdivision initSupport (-1 : ℝ) 1 := by
  have heq : initSupport = fun i : Fin 2 ↦ if i = 0 then (-1 : ℝ) else 1 := by
    ext i; fin_cases i <;> rfl
  rw [heq, Order.isStrictIntervalSubdivision_two_iff]; norm_num

/-- Every weight of `initWeights` is nonzero, so its active support is all of `Fin 2`. -/
theorem activeSupport_initWeights : activeSupport initWeights = Finset.univ := by
  ext j; fin_cases j <;> simp [initWeights_def]

/-- `initSupport` and `initWeights` give the affine interpolant of `f` at `-1` and `1`. -/
theorem eval_initSupport_initWeights (f : ℝ → ℝ) (x : ℝ) :
    barycentricPolyQuot Finset.univ initSupport initWeights (f ∘ initSupport) x =
      (f 1 * (x + 1) - f (-1) * (x - 1)) / 2 := by
  rw [initSupport_def, initWeights_def, barycentricPolyQuot_fin_two_unit_interval]; simp

/-- Active-weight bad-pole predicate on `[-1, 1]` via `activeSupport w` (`prz`). -/
def HasBadPoleOnInterval {m : ℕ} (s w : Fin m → ℝ) : Prop :=
  ∃ x ∈ Set.Icc (-1 : ℝ) 1, (barycentricDenPoly (activeSupport w) s w).eval x = 0
/-- Definitional expansion of `Papers.arxiv_2305_03677.HasBadPoleOnInterval`. -/
theorem hasBadPoleOnInterval_def {m : ℕ} (s w : Fin m → ℝ) :
    HasBadPoleOnInterval s w =
      ∃ x ∈ Set.Icc (-1 : ℝ) 1, (barycentricDenPoly (activeSupport w) s w).eval x = 0 := rfl
/-- Equivalence form of `Papers.arxiv_2305_03677.HasBadPoleOnInterval`. -/
@[simp, grind =] theorem hasBadPoleOnInterval_iff {m : ℕ} {s w : Fin m → ℝ} :
    HasBadPoleOnInterval s w ↔
      ∃ x ∈ Set.Icc (-1 : ℝ) 1, (barycentricDenPoly (activeSupport w) s w).eval x = 0 := Iff.rfl

/-- The zero weight vector always satisfies `HasBadPoleOnInterval`. -/
theorem hasBadPoleOnInterval_zero_weights {m : ℕ} (s : Fin m → ℝ) : HasBadPoleOnInterval s 0 := by
  refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩; simp [activeSupport_zero]

/-- Absence of bad poles forces nonzero weights and nonempty active support. -/
theorem w_ne_zero_of_not_hasBadPoleOnInterval {m : ℕ} {s w : Fin m → ℝ}
    (hgood : ¬ HasBadPoleOnInterval s w) : w ≠ 0 ∧ (activeSupport w).Nonempty :=
  have hw : w ≠ 0 := fun h0 ↦ hgood (h0 ▸ hasBadPoleOnInterval_zero_weights s)
  ⟨hw, activeSupport_nonempty_of_ne_zero hw⟩

/-- A weight vector supported on a single active node `j₀` has no bad poles on `[-1, 1]`. -/
theorem not_hasBadPoleOnInterval_singleton_weight {m : ℕ} (s w : Fin m → ℝ) (j₀ : Fin m)
    (hzero : ∀ j, j ≠ j₀ → w j = 0) (hw0 : w j₀ ≠ 0) : ¬ HasBadPoleOnInterval s w := by
  have hsupp : activeSupport w = {j₀} := by
    ext j; simp only [mem_activeSupport, Finset.mem_singleton]
    exact ⟨fun hj ↦ not_ne_iff.mp fun hne ↦ hj (hzero j hne), fun hj ↦ hj ▸ hw0⟩
  rintro ⟨x, -, hx⟩
  rw [hsupp, barycentricDenPoly_singleton, Polynomial.eval_C] at hx; exact hw0 hx

/-- The initial fallback `(initSupport, initWeights)` has no poles on `ℝ` or `[-1, 1]`. -/
theorem not_hasBadPoleOnInterval_init : ¬ HasBadPoleOnInterval initSupport initWeights := by
  rintro ⟨x, -, hx⟩; rw [activeSupport_initWeights, initSupport_def, initWeights_def] at hx
  exact barycentricDenPoly_eval_fin_two_one_neg_one_ne_zero (by norm_num : (-1 : ℝ) ≠ 1) x hx

private theorem eval_barycentricDenPoly_ofReal {ι : Type*} [DecidableEq ι]
    (idx : Finset ι) (s w : ι → ℝ) (x : ℝ) :
    (barycentricDenPoly idx (fun j ↦ (s j : ℂ)) (fun j ↦ (w j : ℂ))).eval (x : ℂ) =
      (((barycentricDenPoly idx s w).eval x : ℝ) : ℂ) := by
  rw [barycentricDenPoly_def, barycentricDenPoly_def,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sub]

/-- **Equivalence with `prz` active-weight bad-pole filtering**: `HasBadPoleOnInterval s w` iff
the `(m' + 1) × (m' + 1)` active-weight arrowhead pencil (`e = activeSupportEmb w`) has a real
eigenvalue `z` with `‖z‖ ≤ 1`. -/
theorem hasBadPoleOnInterval_iff_exists_complex_arrowhead_eig {m : ℕ} (s w : Fin m → ℝ) :
    HasBadPoleOnInterval s w ↔
      let e := activeSupportEmb w
      ∃ z : ℂ, z.im = 0 ∧ ‖z‖ ≤ 1 ∧
        (z • barycentricArrowheadMass (activeSupport w).card ℂ -
          barycentricArrowheadMatrix (fun j ↦ (s (e j) : ℂ))
            (fun j ↦ (w (e j) : ℂ))).det = 0 := by
  dsimp only; let e := activeSupportEmb w
  have hden_eq (x : ℝ) :
      (barycentricDenPoly Finset.univ (fun j ↦ (s (e j) : ℂ))
        (fun j ↦ (w (e j) : ℂ))).eval (x : ℂ) =
        (((barycentricDenPoly (activeSupport w) s w).eval x : ℝ) : ℂ) := by
    change (barycentricDenPoly Finset.univ ((fun k ↦ (s k : ℂ)) ∘ e)
        ((fun k ↦ (w k : ℂ)) ∘ e)).eval (x : ℂ) = _
    rw [← barycentricDenPoly_map Finset.univ e, map_univ_activeSupportEmb,
      eval_barycentricDenPoly_ofReal]
  constructor
  · rintro ⟨x, hx, heval⟩
    refine ⟨(x : ℂ), Complex.ofReal_im x, by simpa [Real.norm_eq_abs, abs_le] using hx, ?_⟩
    rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
      hden_eq, heval, Complex.ofReal_zero]
  · rintro ⟨z, him, hnorm, hdet⟩
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using him)] at hnorm hdet
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at hnorm
    rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
      hden_eq, Complex.ofReal_eq_zero] at hdet
    exact ⟨z.re, hnorm, hdet⟩

/-- Generalized eigenvector formulation of `prz` active-weight bad-pole filtering on `[-1, 1]`. -/
theorem hasBadPoleOnInterval_iff_exists_complex_arrowhead_eigenvector {m : ℕ} (s w : Fin m → ℝ) :
    HasBadPoleOnInterval s w ↔
      let m' := (activeSupport w).card
      let e := activeSupportEmb w
      ∃ z : ℂ, z.im = 0 ∧ ‖z‖ ≤ 1 ∧
        ∃ v : Fin (m' + 1) → ℂ, v ≠ 0 ∧
          barycentricArrowheadMatrix (fun j ↦ (s (e j) : ℂ)) (fun j ↦ (w (e j) : ℂ)) *ᵥ v =
            z • (barycentricArrowheadMass m' ℂ *ᵥ v) := by
  rw [hasBadPoleOnInterval_iff_exists_complex_arrowhead_eig]; dsimp only
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [det_smul_barycentricArrowheadMass_sub_barycentricArrowheadMatrix_eq_zero_iff,
    ← exists_barycentricArrowheadMatrix_mulVec_eq_smul_iff]

/-- Pole-freeness on `[-1, 1]` implies `barycentricPolyQuot (activeSupport w)` is analytic. -/
theorem analyticAt_eval_of_not_hasBadPoleOnInterval {m : ℕ} {s w : Fin m → ℝ} (f : ℝ → ℝ)
    (hgood : ¬ HasBadPoleOnInterval s w) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    AnalyticAt ℝ (barycentricPolyQuot (activeSupport w) s w (f ∘ s)) x :=
  analyticAt_barycentricPolyQuot (f ∘ s) fun h0 ↦ hgood ⟨x, hx, h0⟩

/-- Pole-freeness on `[-1, 1]` implies `barycentricPolyQuot (activeSupport w)` is continuous. -/
theorem continuousOn_eval_of_not_hasBadPoleOnInterval {m : ℕ} {s w : Fin m → ℝ} (f : ℝ → ℝ)
    (hgood : ¬ HasBadPoleOnInterval s w) :
    ContinuousOn (barycentricPolyQuot (activeSupport w) s w (f ∘ s)) (Set.Icc (-1 : ℝ) 1) :=
  fun x hx ↦
    (continuousAt_barycentricPolyQuot (f ∘ s) fun h0 ↦ hgood ⟨x, hx, h0⟩).continuousWithinAt

/-- Injectivity on `activeSupport w` and pole-freeness imply `barycentricReval` is analytic. -/
theorem analyticAt_reval_of_not_hasBadPoleOnInterval {m : ℕ} {s w : Fin m → ℝ} (f : ℝ → ℝ)
    (hs : Set.InjOn s (activeSupport w)) (hgood : ¬ HasBadPoleOnInterval s w)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    AnalyticAt ℝ (barycentricReval (activeSupport w) s w (f ∘ s)) x := by
  rw [show barycentricReval (activeSupport w) s w (f ∘ s) =
    barycentricPolyQuot (activeSupport w) s w (f ∘ s) from
    funext (barycentricReval_activeSupport_eq_barycentricPolyQuot hs (f ∘ s))]
  exact analyticAt_eval_of_not_hasBadPoleOnInterval f hgood hx

/-- Injectivity on `activeSupport w` and pole-freeness imply `barycentricReval` is continuous. -/
theorem continuousOn_reval_of_not_hasBadPoleOnInterval {m : ℕ} {s w : Fin m → ℝ} (f : ℝ → ℝ)
    (hs : Set.InjOn s (activeSupport w)) (hgood : ¬ HasBadPoleOnInterval s w) :
    ContinuousOn (barycentricReval (activeSupport w) s w (f ∘ s)) (Set.Icc (-1 : ℝ) 1) := by
  rw [show barycentricReval (activeSupport w) s w (f ∘ s) =
    barycentricPolyQuot (activeSupport w) s w (f ∘ s) from
    funext (barycentricReval_activeSupport_eq_barycentricPolyQuot hs (f ∘ s))]
  exact continuousOn_eval_of_not_hasBadPoleOnInterval f hgood

/-- For a strict subdivision without bad poles on `[-1, 1]`, `activeSupport w` is nonempty,
`w ≠ 0`, and `barycentricReval` / `barycentricPolyQuot` interpolate `f` at every `w j ≠ 0`. -/
theorem active_eval_node_of_not_hasBadPoleOnInterval {N : ℕ} {s w : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1) (f : ℝ → ℝ)
    (hgood : ¬ HasBadPoleOnInterval s w) :
    (activeSupport w).Nonempty ∧ w ≠ 0 ∧
      ∀ j : Fin (N + 1), w j ≠ 0 →
        barycentricReval (activeSupport w) s w (f ∘ s) (s j) = f (s j) ∧
          barycentricPolyQuot (activeSupport w) s w (f ∘ s) (s j) = f (s j) := by
  obtain ⟨hw_ne, hsupp⟩ := w_ne_zero_of_not_hasBadPoleOnInterval hgood
  have hinj : Set.InjOn s (activeSupport w) := hs.strictMono.injective.injOn
  exact ⟨hsupp, hw_ne, fun j hwj ↦ ⟨barycentricReval_activeSupport_node hinj (f ∘ s) hwj,
    barycentricPolyQuot_eval_node hinj (f ∘ s) (mem_activeSupport.mpr hwj) hwj⟩⟩

/-- For a strict subdivision without bad poles on `[-1, 1]`, both the active denominator
polynomial and `Finset.univ` partial-fraction denominator are nonzero on `intervalSampleGrid`. -/
theorem denom_ne_zero_on_sampleGrid_of_not_hasBadPoleOnInterval {N : ℕ} {s w : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    (hgood : ¬ HasBadPoleOnInterval s w) (p : ℕ) (ik : Fin N × Fin p) :
    (barycentricDenPoly (activeSupport w) s w).eval (intervalSampleGrid s p ik) ≠ 0 ∧
      barycentricDen Finset.univ s w (intervalSampleGrid s p ik) ≠ 0 := by
  have hpoly : (barycentricDenPoly (activeSupport w) s w).eval (intervalSampleGrid s p ik) ≠ 0 :=
    fun h0 ↦ hgood ⟨_, Set.Ioo_subset_Icc_self (intervalSampleGrid_mem_Ioo hs p ik), h0⟩
  have hnot : intervalSampleGrid s p ik ∉ s '' ↑(activeSupport w) := by
    rintro ⟨j, -, hj⟩; exact intervalSampleGrid_ne_support hs p ik j hj.symm
  have hden : barycentricDen (activeSupport w) s w (intervalSampleGrid s p ik) ≠ 0 :=
    (mt (barycentricDenPoly_eval_eq_zero_iff w hnot).mpr) hpoly
  rw [barycentricDen_activeSupport] at hden; exact ⟨hpoly, hden⟩

/-- Flattened adaptive interior sample grid `Fin (N * p(N + 1)) → ℝ` for Loewner matrix API. -/
noncomputable def aaaxSampleFlat {N : ℕ} (s : Fin (N + 1) → ℝ) :
    Fin (N * aaaxSamplePerInterval (N + 1)) → ℝ :=
  intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ∘ finProdFinEquiv.symm
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxSampleFlat`. -/
theorem aaaxSampleFlat_def {N : ℕ} (s : Fin (N + 1) → ℝ) :
    aaaxSampleFlat s =
      intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ∘ finProdFinEquiv.symm := rfl
/-- Pointwise evaluation of `Papers.arxiv_2305_03677.aaaxSampleFlat`. -/
@[simp, grind =] theorem aaaxSampleFlat_apply {N : ℕ} (s : Fin (N + 1) → ℝ)
    (r : Fin (N * aaaxSamplePerInterval (N + 1))) :
    aaaxSampleFlat s r =
      intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) (finProdFinEquiv.symm r) := rfl

/-- Unit-norm Loewner minimal singular-vector weights on `N + 1` support points. -/
noncomputable def aaaxWeights {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  (barycentricLoewnerMinimizer (aaaxSampleFlat s) (f ∘ aaaxSampleFlat s) s (f ∘ s)).ofLp
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxWeights`. -/
theorem aaaxWeights_def {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    aaaxWeights f s = (barycentricLoewnerMinimizer
      (aaaxSampleFlat s) (f ∘ aaaxSampleFlat s) s (f ∘ s)).ofLp := rfl
/-- `aaaxWeights f s` has unit Euclidean `2`-norm. -/
@[simp, grind =] theorem norm_toLp_aaaxWeights {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    ‖WithLp.toLp 2 (aaaxWeights f s)‖ = 1 := norm_barycentricLoewnerMinimizer _ _ _ _
/-- `aaaxWeights f s` attains the minimum Loewner residual on the adaptive grid. -/
theorem norm_loewnerMatrix_mulVec_aaaxWeights {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    let x := aaaxSampleFlat s
    ‖WithLp.toLp 2 (barycentricLoewnerMatrix x (f ∘ x) s (f ∘ s) *ᵥ aaaxWeights f s)‖ =
      minBarycentricLoewnerResidual x (f ∘ x) s (f ∘ s) :=
  norm_toLp_barycentricLoewnerMatrix_mulVec_minimizer _ _ _ _

/-- Discrete `∞`-norm approximation error `max_{i : κ} |f (x i) - r (x i)|` on `x : κ → ℝ`. -/
noncomputable def gridMaxError {κ : Type*} [Fintype κ] [Nonempty κ]
    (f r : ℝ → ℝ) (x : κ → ℝ) : ℝ :=
  (Finset.univ.image fun i : κ ↦ |f (x i) - r (x i)|).max' (Finset.univ_nonempty.image _)
/-- Definitional expansion of `Papers.arxiv_2305_03677.gridMaxError`. -/
theorem gridMaxError_def {κ : Type*} [Fintype κ] [Nonempty κ] (f r : ℝ → ℝ) (x : κ → ℝ) :
    gridMaxError f r x = (Finset.univ.image fun i : κ ↦
      |f (x i) - r (x i)|).max' (Finset.univ_nonempty.image _) := rfl
/-- Every grid residual is bounded above by `gridMaxError`. -/
theorem abs_sub_le_gridMaxError {κ : Type*} [Fintype κ] [Nonempty κ]
    (f r : ℝ → ℝ) (x : κ → ℝ) (i : κ) : |f (x i) - r (x i)| ≤ gridMaxError f r x := by
  rw [gridMaxError_def]
  exact Finset.le_max' _ (|f (x i) - r (x i)|) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
/-- `gridMaxError` is nonnegative. -/
theorem gridMaxError_nonneg {κ : Type*} [Fintype κ] [Nonempty κ] (f r : ℝ → ℝ) (x : κ → ℝ) :
    0 ≤ gridMaxError f r x := by
  obtain ⟨i⟩ := ‹Nonempty κ›; exact (abs_nonneg _).trans (abs_sub_le_gridMaxError f r x i)
/-- Some grid point attains `gridMaxError`. -/
theorem exists_eq_gridMaxError {κ : Type*} [Fintype κ] [Nonempty κ] (f r : ℝ → ℝ) (x : κ → ℝ) :
    ∃ i : κ, |f (x i) - r (x i)| = gridMaxError f r x := by
  have hmem := Finset.max'_mem (Finset.univ.image fun i : κ ↦ |f (x i) - r (x i)|)
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨i, -, hi⟩; exact ⟨i, hi⟩

/-- Greedy index maximizing `|f(x) - r(x)|` over `Fin N × Fin p` via `barycentricReval`. -/
noncomputable def aaaxGreedyIndex {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ)
    (p : ℕ) (hp : 0 < p) : Fin N × Fin p :=
  @Classical.choose (Fin N × Fin p)
    (fun ik ↦ |f (intervalSampleGrid s p ik) -
        barycentricReval (activeSupport w) s w (f ∘ s) (intervalSampleGrid s p ik)| =
      @gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
        f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p))
    (@exists_eq_gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
      f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p))
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxGreedyIndex`. -/
theorem aaaxGreedyIndex_def {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ)
    (p : ℕ) (hp : 0 < p) :
    aaaxGreedyIndex hN f s w p hp = @Classical.choose (Fin N × Fin p)
      (fun ik ↦ |f (intervalSampleGrid s p ik) -
          barycentricReval (activeSupport w) s w (f ∘ s) (intervalSampleGrid s p ik)| =
        @gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
          f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p))
      (@exists_eq_gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
        f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p)) := rfl

/-- `aaaxGreedyIndex` attains the maximum sample-grid error over `Fin N × Fin p`. -/
theorem aaaxGreedyIndex_maximizes {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ)
    (p : ℕ) (hp : 0 < p) (ik' : Fin N × Fin p) :
    |f (intervalSampleGrid s p ik') -
        barycentricReval (activeSupport w) s w (f ∘ s) (intervalSampleGrid s p ik')| ≤
      |f (intervalSampleGrid s p (aaaxGreedyIndex hN f s w p hp)) -
        barycentricReval (activeSupport w) s w (f ∘ s)
          (intervalSampleGrid s p (aaaxGreedyIndex hN f s w p hp))| := by
  have hspec := @Classical.choose_spec (Fin N × Fin p) _
    (@exists_eq_gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
      f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p))
  rw [← aaaxGreedyIndex_def hN f s w p hp] at hspec; rw [hspec]
  exact @abs_sub_le_gridMaxError (Fin N × Fin p) _ ⟨(⟨0, hN⟩, ⟨0, hp⟩)⟩
    f (barycentricReval (activeSupport w) s w (f ∘ s)) (intervalSampleGrid s p) ik'

/-- Initial 12-point grid `[initSupport; XS initSupport 10]` on `[-1, 1]` used in `aaax`. -/
noncomputable def aaaxInitGrid : Fin 2 ⊕ (Fin 1 × Fin 10) → ℝ :=
  Sum.elim initSupport (intervalSampleGrid initSupport 10)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxInitGrid`. -/
theorem aaaxInitGrid_def :
    aaaxInitGrid = Sum.elim initSupport (intervalSampleGrid initSupport 10) := rfl
/-- Every point of `aaaxInitGrid` lies in `[-1, 1]`. -/
theorem aaaxInitGrid_mem_Icc (r : Fin 2 ⊕ (Fin 1 × Fin 10)) :
    aaaxInitGrid r ∈ Set.Icc (-1 : ℝ) 1 := by
  cases r with
  | inl j => exact isStrictIntervalSubdivision_initSupport.isIntervalSubdivision.mem_Icc j
  | inr ik =>
    exact Set.Ioo_subset_Icc_self
      (intervalSampleGrid_mem_Ioo isStrictIntervalSubdivision_initSupport 10 ik)

/-- `aaaxInitGrid` is injective (12 distinct nodes in `[-1, 1]`). -/
theorem aaaxInitGrid_injective : Function.Injective aaaxInitGrid := by
  have hs := isStrictIntervalSubdivision_initSupport
  rintro (j₁ | ik₁) (j₂ | ik₂) hab
  · exact congrArg Sum.inl (hs.strictMono.injective hab)
  · exact False.elim (intervalSampleGrid_ne_support hs 10 ik₂ j₁ hab.symm)
  · exact False.elim (intervalSampleGrid_ne_support hs 10 ik₁ j₂ hab)
  · exact congrArg Sum.inr (intervalSampleGrid_injective hs 10 hab)

/-- Mean of `f` over the 12-point initial grid `aaaxInitGrid`. -/
noncomputable def aaaxInitMean (f : ℝ → ℝ) : ℝ :=
  (∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), f (aaaxInitGrid r)) / 12
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxInitMean`. -/
theorem aaaxInitMean_def (f : ℝ → ℝ) :
    aaaxInitMean f = (∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), f (aaaxInitGrid r)) / 12 := rfl

/-- Sample standard deviation of `f` over `aaaxInitGrid` (nonnegative). -/
noncomputable def aaaxInitStd (f : ℝ → ℝ) : ℝ :=
  Real.sqrt ((∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2) / 11)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxInitStd`. -/
theorem aaaxInitStd_def (f : ℝ → ℝ) :
    aaaxInitStd f = Real.sqrt
      ((∑ r : Fin 2 ⊕ (Fin 1 × Fin 10), (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2) / 11) := rfl
/-- `aaaxInitStd f` is always nonnegative. -/
theorem aaaxInitStd_nonneg (f : ℝ → ℝ) : 0 ≤ aaaxInitStd f := Real.sqrt_nonneg _
/-- `aaaxInitStd f = 0` iff `f` takes the constant value `aaaxInitMean f` on `aaaxInitGrid`. -/
theorem aaaxInitStd_eq_zero_iff (f : ℝ → ℝ) :
    aaaxInitStd f = 0 ↔ ∀ r, f (aaaxInitGrid r) = aaaxInitMean f := by
  have hnn : 0 ≤ (∑ r, (f (aaaxInitGrid r) - aaaxInitMean f) ^ 2) / 11 :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  rw [aaaxInitStd_def, Real.sqrt_eq_zero hnn, div_eq_zero_iff, or_iff_left (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _]; simp [sub_eq_zero]

/-- Pre-loop constant early exit (`aaax.m:18-22`): `deg = 0` or small initial deviation. -/
def AaaxEarlyExit (deg : ℕ) (tol : ℝ) (f : ℝ → ℝ) : Prop :=
  deg = 0 ∨ aaaxInitStd f = 0 ∨ aaaxInitStd f ≤ tol * |aaaxInitMean f|
/-- Definitional expansion of `Papers.arxiv_2305_03677.AaaxEarlyExit`. -/
theorem aaaxEarlyExit_def (deg : ℕ) (tol : ℝ) (f : ℝ → ℝ) :
    AaaxEarlyExit deg tol f =
      (deg = 0 ∨ aaaxInitStd f = 0 ∨ aaaxInitStd f ≤ tol * |aaaxInitMean f|) := rfl
/-- Characterization of `Papers.arxiv_2305_03677.AaaxEarlyExit`. -/
@[simp, grind =] theorem aaaxEarlyExit_iff {deg : ℕ} {tol : ℝ} {f : ℝ → ℝ} :
    AaaxEarlyExit deg tol f ↔
      deg = 0 ∨ aaaxInitStd f = 0 ∨ aaaxInitStd f ≤ tol * |aaaxInitMean f| := Iff.rfl

/-- Constant approximant on `AaaxEarlyExit`: pole-free degree-`0` constant `aaaxInitMean f`
under `barycentricPolyQuot` and `barycentricReval`, analytic on `[-1, 1]`, with error bound. -/
theorem aaaxEarlyExit_const_approximant {deg : ℕ} {tol : ℝ} {f : ℝ → ℝ}
    (h : AaaxEarlyExit deg tol f) :
    let s : Fin 1 → ℝ := ![0]
    let w : Fin 1 → ℝ := ![1]
    let r : ℝ → ℝ := barycentricPolyQuot (activeSupport w) s w (fun _ ↦ aaaxInitMean f)
    let rReval : ℝ → ℝ := barycentricReval (activeSupport w) s w (fun _ ↦ aaaxInitMean f)
    ¬ HasBadPoleOnInterval s w ∧
      (barycentricNumPoly (activeSupport w) s w (fun _ ↦ aaaxInitMean f)).natDegree = 0 ∧
      (barycentricDenPoly (activeSupport w) s w).natDegree = 0 ∧
      (∀ x : ℝ, r x = aaaxInitMean f) ∧
      (∀ x : ℝ, rReval x = aaaxInitMean f) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℝ r x) ∧
      (deg = 0 ∨ (∀ i, r (aaaxInitGrid i) = f (aaaxInitGrid i)) ∨
        (aaaxInitStd f ≤ tol * |aaaxInitMean f| ∧
          ∀ i, |f (aaaxInitGrid i) - r (aaaxInitGrid i)| ≤
            Real.sqrt 11 * aaaxInitStd f)) := by
  intro s w r rReval
  have hw_supp : activeSupport w = Finset.univ := by ext j; fin_cases j; simp [w]
  have hden : ∀ x : ℝ, (barycentricDenPoly (activeSupport w) s w).eval x = 1 := fun x ↦ by
    rw [hw_supp, barycentricDenPoly_def]; simp [s, w]
  have hbad : ¬ HasBadPoleOnInterval s w := by
    rintro ⟨x, -, hx⟩; exact one_ne_zero (hden x ▸ hx)
  have hdegN :
      (barycentricNumPoly (activeSupport w) s w (fun _ ↦ aaaxInitMean f)).natDegree = 0 := by
    rw [hw_supp]
    exact Nat.eq_zero_of_le_zero
      ((barycentricNumPoly_natDegree_le Finset.univ s w _).trans (by simp))
  have hdegD : (barycentricDenPoly (activeSupport w) s w).natDegree = 0 := by
    rw [hw_supp]
    exact Nat.eq_zero_of_le_zero
      ((barycentricDenPoly_natDegree_le Finset.univ s w).trans (by simp))
  have hr : ∀ x : ℝ, r x = aaaxInitMean f := fun x ↦
    barycentricPolyQuot_const (aaaxInitMean f) (by rw [hden x]; exact one_ne_zero)
  have hrReval : ∀ x : ℝ, rReval x = aaaxInitMean f := fun x ↦ by
    change barycentricReval (activeSupport w) s w (fun _ ↦ aaaxInitMean f) x = aaaxInitMean f
    rw [barycentricReval_activeSupport_eq_barycentricPolyQuot
      (fun a _ b _ _ ↦ Subsingleton.elim a b)]
    exact hr x
  have han : ∀ x ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℝ r x := fun x _ ↦
    analyticAt_barycentricPolyQuot _ (by rw [hden x]; exact one_ne_zero)
  refine ⟨hbad, hdegN, hdegD, hr, hrReval, han, ?_⟩
  rcases h with hdeg | h0 | hrel
  · exact Or.inl hdeg
  · exact Or.inr (Or.inl fun i ↦ by rw [hr, (aaaxInitStd_eq_zero_iff f).mp h0 i])
  · refine Or.inr (Or.inr ⟨hrel, fun i ↦ ?_⟩)
    rw [hr, aaaxInitStd_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 11),
      mul_div_cancel₀ _ (by norm_num : (11 : ℝ) ≠ 0), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j ↦ (f (aaaxInitGrid j) - aaaxInitMean f) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Combined support and sample function values `F = [f(S); f(X)]` at step `N + 1`. -/
noncomputable def aaaxGridVals {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    Fin (N + 1) ⊕ (Fin N × Fin (aaaxSamplePerInterval (N + 1))) → ℝ :=
  Sum.elim (f ∘ s) (f ∘ intervalSampleGrid s (aaaxSamplePerInterval (N + 1)))

/-- Running maximum magnitude `fmax = max_{x ∈ S ∪ X} |f x|` at step `N + 1`. -/
noncomputable def aaaxFmax {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) : ℝ :=
  (Finset.univ.image fun r ↦ |aaaxGridVals f s r|).max' (Finset.univ_nonempty.image _)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxFmax`. -/
theorem aaaxFmax_def {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    aaaxFmax f s =
      (Finset.univ.image fun r ↦ |aaaxGridVals f s r|).max' (Finset.univ_nonempty.image _) := rfl
/-- Every support value `|f (s j)|` is bounded by `aaaxFmax f s`. -/
theorem abs_apply_support_le_aaaxFmax {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ)
    (j : Fin (N + 1)) : |f (s j)| ≤ aaaxFmax f s := by
  rw [aaaxFmax_def]; exact Finset.le_max' _ (|aaaxGridVals f s (Sum.inl j)|)
    (Finset.mem_image.mpr ⟨Sum.inl j, Finset.mem_univ _, rfl⟩)
/-- Every grid sample value `|f (intervalSampleGrid s _ ik)|` is bounded by `aaaxFmax f s`. -/
theorem abs_apply_sample_le_aaaxFmax {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ)
    (ik : Fin N × Fin (aaaxSamplePerInterval (N + 1))) :
    |f (intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ik)| ≤ aaaxFmax f s := by
  rw [aaaxFmax_def]; exact Finset.le_max' _ (|aaaxGridVals f s (Sum.inr ik)|)
    (Finset.mem_image.mpr ⟨Sum.inr ik, Finset.mem_univ _, rfl⟩)
/-- `aaaxFmax f s` is always nonnegative. -/
theorem aaaxFmax_nonneg {N : ℕ} (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) : 0 ≤ aaaxFmax f s :=
  (abs_nonneg _).trans (abs_apply_support_le_aaaxFmax f s 0)

/-- Stopping criterion of `aaax` main loop, guarding relative-error checks by `0 < fmax`. -/
def AaaxShouldStop (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) : Prop :=
  (¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
    (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax)
/-- Definitional expansion of `Papers.arxiv_2305_03677.AaaxShouldStop`. -/
theorem aaaxShouldStop_def (deg : ℕ) (tol : ℝ) (m m0 : ℕ) (bad : Prop) (err err0 fmax : ℝ) :
    AaaxShouldStop deg tol m m0 bad err err0 fmax =
      ((¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
        (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax)) := rfl
/-- Characterization of `Papers.arxiv_2305_03677.AaaxShouldStop`. -/
@[simp, grind =] theorem aaaxShouldStop_iff {deg : ℕ} {tol : ℝ} {m m0 : ℕ} {bad : Prop}
    {err err0 fmax : ℝ} :
    AaaxShouldStop deg tol m m0 bad err err0 fmax ↔
      (¬ bad ∧ 0 < fmax ∧ err ≤ tol * fmax) ∨ m = deg + 1 ∨
        (m - m0 ≥ 10 ∧ 0 < fmax ∧ 100 * err0 < fmax) := Iff.rfl

/-- `AaaxShouldStop` witnesses (`fmax = 0` / bad poles vs convergence / degree / stagnation). -/
theorem aaaxShouldStop_witness :
    ¬ AaaxShouldStop 150 (10 ^ (-13 : ℤ)) 15 2 False 1 0 0 ∧
      ¬ AaaxShouldStop 150 (10 ^ (-13 : ℤ)) 5 2 True (10 ^ (-13 : ℤ)) 1 2 ∧
      AaaxShouldStop 150 (10 ^ (-13 : ℤ)) 5 2 False (10 ^ (-13 : ℤ)) 1 2 ∧
      AaaxShouldStop 150 (10 ^ (-13 : ℤ)) 151 2 True 1 1 0 ∧
      AaaxShouldStop 150 (10 ^ (-13 : ℤ)) 12 2 True 1 (1 / 200) 1 := by
  simp only [aaaxShouldStop_iff]; norm_num

/-- `∞`-norm sample error at step `N + 1` via `barycentricReval (activeSupport (aaaxWeights f s))`.
If `HasBadPoleOnInterval` hits a sample point, field division totalizes `0` (`AaaxShouldStop`
blocks relative-error exit when `bad = True`), while `¬ HasBadPoleOnInterval` guarantees `≠ 0`. -/
noncomputable def aaaxStepError {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) : ℝ :=
  @gridMaxError (Fin N × Fin (aaaxSamplePerInterval (N + 1))) _
    ⟨(⟨0, hN⟩, ⟨0, aaaxSamplePerInterval_pos (N + 1)⟩)⟩
    f (barycentricReval (activeSupport (aaaxWeights f s)) s (aaaxWeights f s) (f ∘ s))
    (intervalSampleGrid s (aaaxSamplePerInterval (N + 1)))
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxStepError`. -/
theorem aaaxStepError_def {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    aaaxStepError hN f s =
      @gridMaxError (Fin N × Fin (aaaxSamplePerInterval (N + 1))) _
        ⟨(⟨0, hN⟩, ⟨0, aaaxSamplePerInterval_pos (N + 1)⟩)⟩
        f (barycentricReval (activeSupport (aaaxWeights f s)) s (aaaxWeights f s) (f ∘ s))
        (intervalSampleGrid s (aaaxSamplePerInterval (N + 1))) := rfl
/-- `aaaxStepError` is always nonnegative. -/
theorem aaaxStepError_nonneg {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (s : Fin (N + 1) → ℝ) :
    0 ≤ aaaxStepError hN f s :=
  @gridMaxError_nonneg (Fin N × Fin (aaaxSamplePerInterval (N + 1))) _
    ⟨(⟨0, hN⟩, ⟨0, aaaxSamplePerInterval_pos (N + 1)⟩)⟩
    f (barycentricReval (activeSupport (aaaxWeights f s)) s (aaaxWeights f s) (f ∘ s))
    (intervalSampleGrid s (aaaxSamplePerInterval (N + 1)))

/-- Reachability for `aaax` states `(N, s, N0, s0, w0, err0)` starting at `(initSupport,
initWeights, aaaxInitStd f)`. On `step_keep`, if a bad pole hits a sample point then division in
`aaaxStepError` totalizes `0` (`AaaxShouldStop` prevents relative-error exit when `bad = True`),
while `¬ HasBadPoleOnInterval` guarantees nonzero denominators on `[-1, 1]` and sample grids. -/
inductive AaaxReachable (f : ℝ → ℝ) (deg : ℕ) (tol : ℝ) :
    ∀ (N : ℕ), (Fin (N + 1) → ℝ) → ∀ (N0 : ℕ), (Fin (N0 + 1) → ℝ) → (Fin (N0 + 1) → ℝ) → ℝ → Prop
  | init (hloop : ¬ AaaxEarlyExit deg tol f) :
      AaaxReachable f deg tol 1 initSupport 1 initSupport initWeights (aaaxInitStd f)
  | step_save {N : ℕ} {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
      (hreach : AaaxReachable f deg tol N s N0 s0 w0 err0) (hN : 0 < N)
      (hgood : ¬ HasBadPoleOnInterval s (aaaxWeights f s))
      (herr : aaaxStepError hN f s < err0)
      (hcont : ¬ AaaxShouldStop deg tol (N + 1) (N + 1) False
        (aaaxStepError hN f s) (aaaxStepError hN f s) (aaaxFmax f s)) :
      AaaxReachable f deg tol (N + 1)
        (insertSupport s
          (aaaxGreedyIndex hN f s (aaaxWeights f s) (aaaxSamplePerInterval (N + 1))
            (aaaxSamplePerInterval_pos (N + 1))).1
          (intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) (aaaxGreedyIndex hN f s
            (aaaxWeights f s) (aaaxSamplePerInterval (N + 1))
            (aaaxSamplePerInterval_pos (N + 1)))))
        N s (aaaxWeights f s) (aaaxStepError hN f s)
  /-- Skip saving on bad pole or non-decreasing error (`aaax.m:38-40`); totalization on sample
  poles cannot trigger relative-error stopping (`bad = True` in `AaaxShouldStop`). -/
  | step_keep {N : ℕ} {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
      (hreach : AaaxReachable f deg tol N s N0 s0 w0 err0) (hN : 0 < N)
      (hskip : HasBadPoleOnInterval s (aaaxWeights f s) ∨ err0 ≤ aaaxStepError hN f s)
      (hcont : ¬ AaaxShouldStop deg tol (N + 1) (N0 + 1)
        (HasBadPoleOnInterval s (aaaxWeights f s))
        (aaaxStepError hN f s) err0 (aaaxFmax f s)) :
      AaaxReachable f deg tol (N + 1)
        (insertSupport s
          (aaaxGreedyIndex hN f s (aaaxWeights f s) (aaaxSamplePerInterval (N + 1))
            (aaaxSamplePerInterval_pos (N + 1))).1
          (intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) (aaaxGreedyIndex hN f s
            (aaaxWeights f s) (aaaxSamplePerInterval (N + 1))
            (aaaxSamplePerInterval_pos (N + 1)))))
        N0 s0 w0 err0
  | finish_save {N : ℕ} {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
      (hreach : AaaxReachable f deg tol N s N0 s0 w0 err0) (hN : 0 < N)
      (hgood : ¬ HasBadPoleOnInterval s (aaaxWeights f s))
      (herr : aaaxStepError hN f s < err0) :
      AaaxReachable f deg tol N s N s (aaaxWeights f s) (aaaxStepError hN f s)

/-- **Pole-Free Continuum AAA Invariant Theorem**: every reachable state preserves
`¬ AaaxEarlyExit`, `0 < N ≤ deg`, strict subdivision `s`, interior sample nodes,
`0 ≤ err0 ≤ aaaxInitStd f`, `¬ HasBadPoleOnInterval s0 w0`, `w0 ≠ 0`, analyticity and continuity
of `barycentricReval` on `[-1, 1]`, active-node interpolation, and nonzero sample denominators. -/
theorem AaaxReachable.invariant {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
    (h : AaaxReachable f deg tol N s N0 s0 w0 err0) :
    ¬ AaaxEarlyExit deg tol f ∧ 0 < N ∧ N ≤ deg ∧
      Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1 ∧
      (∀ (ik : Fin N × Fin (aaaxSamplePerInterval (N + 1))) (j : Fin (N + 1)),
        intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ik ∈ Set.Ioo (-1 : ℝ) 1 ∧
          intervalSampleGrid s (aaaxSamplePerInterval (N + 1)) ik ≠ s j) ∧
      0 < N0 ∧ N0 ≤ N ∧ Order.IsStrictIntervalSubdivision s0 (-1 : ℝ) 1 ∧
      0 ≤ err0 ∧ err0 ≤ aaaxInitStd f ∧ ¬ HasBadPoleOnInterval s0 w0 ∧
      w0 ≠ 0 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        AnalyticAt ℝ (barycentricReval (activeSupport w0) s0 w0 (f ∘ s0)) x) ∧
      ContinuousOn (barycentricReval (activeSupport w0) s0 w0 (f ∘ s0)) (Set.Icc (-1 : ℝ) 1) ∧
      (∀ j : Fin (N0 + 1), w0 j ≠ 0 →
        barycentricReval (activeSupport w0) s0 w0 (f ∘ s0) (s0 j) = f (s0 j)) ∧
      (∀ (p : ℕ) (ik : Fin N0 × Fin p),
        barycentricDen Finset.univ s0 w0 (intervalSampleGrid s0 p ik) ≠ 0) := by
  have hcore : ¬ AaaxEarlyExit deg tol f ∧ 0 < N ∧ N ≤ deg ∧
      Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1 ∧ 0 < N0 ∧ N0 ≤ N ∧
      Order.IsStrictIntervalSubdivision s0 (-1 : ℝ) 1 ∧ 0 ≤ err0 ∧ err0 ≤ aaaxInitStd f ∧
      ¬ HasBadPoleOnInterval s0 w0 := by
    induction h with
    | init hloop =>
      have hdeg : 1 ≤ deg := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hloop (Or.inl h0)
      exact ⟨hloop, Nat.one_pos, hdeg, isStrictIntervalSubdivision_initSupport, Nat.one_pos,
        le_rfl, isStrictIntervalSubdivision_initSupport, aaaxInitStd_nonneg f, le_rfl,
        not_hasBadPoleOnInterval_init⟩
    | @step_save M sc _ _ _ _ _ hN hgood herr hcont ih =>
      rcases ih with ⟨hloop, _, hdeg, hs, _, _, _, _, herr0, _⟩
      have hne : M + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M + 1)
      let ik := aaaxGreedyIndex hN f sc (aaaxWeights f sc) p (aaaxSamplePerInterval_pos (M + 1))
      exact ⟨hloop, Nat.succ_pos M, by omega, isStrictIntervalSubdivision_insertSupport hs ik.1
        (intervalSampleGrid_mem_Ioo_cell hs p ik.1 ik.2),
        hN, Nat.le_succ M, hs, aaaxStepError_nonneg hN f sc, herr.le.trans herr0, hgood⟩
    | @step_keep M sc _ _ _ _ _ hN _ hcont ih =>
      rcases ih with ⟨hloop, _, hdeg, hs, hN0, hle, hs0, herr0_nn, herr0, hgood0⟩
      have hne : M + 1 ≠ deg + 1 := fun heq ↦ hcont (Or.inr (Or.inl heq))
      let p := aaaxSamplePerInterval (M + 1)
      let ik := aaaxGreedyIndex hN f sc (aaaxWeights f sc) p (aaaxSamplePerInterval_pos (M + 1))
      exact ⟨hloop, Nat.succ_pos M, by omega, isStrictIntervalSubdivision_insertSupport hs ik.1
        (intervalSampleGrid_mem_Ioo_cell hs p ik.1 ik.2),
        hN0, Nat.le_succ_of_le hle, hs0, herr0_nn, herr0, hgood0⟩
    | finish_save _ hN hgood herr ih =>
      rcases ih with ⟨hloop, _, hdeg, hs, _, _, _, _, herr0, _⟩
      exact ⟨hloop, hN, hdeg, hs, hN, le_rfl, hs, aaaxStepError_nonneg hN f _,
        herr.le.trans herr0, hgood⟩
  rcases hcore with ⟨hloop, hN, hdeg, hs, hN0, hle, hs0, herr0_nn, herr0, hgood0⟩
  have hinj0 : Set.InjOn s0 (activeSupport w0) := hs0.strictMono.injective.injOn
  refine ⟨hloop, hN, hdeg, hs, fun ik j ↦
      ⟨intervalSampleGrid_mem_Ioo hs _ ik, intervalSampleGrid_ne_support hs _ ik j⟩,
    hN0, hle, hs0, herr0_nn, herr0, hgood0, (w_ne_zero_of_not_hasBadPoleOnInterval hgood0).1,
    fun _ hx ↦ analyticAt_reval_of_not_hasBadPoleOnInterval f hinj0 hgood0 hx,
    continuousOn_reval_of_not_hasBadPoleOnInterval f hinj0 hgood0,
    fun j hwj ↦ (active_eval_node_of_not_hasBadPoleOnInterval hs0 f hgood0).2.2 j hwj |>.1,
    fun p ik ↦ (denom_ne_zero_on_sampleGrid_of_not_hasBadPoleOnInterval hs0 hgood0 p ik).2⟩

/-- Progress-or-termination dichotomy for `AaaxReachable`: either an updated saved iterate
satisfies `AaaxShouldStop`, or the loop takes a greedy step to `N + 1` support cells. -/
theorem AaaxReachable.step_or_stop {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
    (h : AaaxReachable f deg tol N s N0 s0 w0 err0) :
    (∃ (N0' : ℕ) (s0' w0' : Fin (N0' + 1) → ℝ) (err0' : ℝ),
        AaaxReachable f deg tol N s N0' s0' w0' err0' ∧
        AaaxShouldStop deg tol (N + 1) (N0' + 1)
          (HasBadPoleOnInterval s (aaaxWeights f s))
          (aaaxStepError h.invariant.2.1 f s) err0' (aaaxFmax f s)) ∨
      ∃ (s' : Fin (N + 2) → ℝ) (N0' : ℕ) (s0' w0' : Fin (N0' + 1) → ℝ) (err0' : ℝ),
        AaaxReachable f deg tol (N + 1) s' N0' s0' w0' err0' := by
  have hN : 0 < N := h.invariant.2.1
  let err := aaaxStepError hN f s; let bad := HasBadPoleOnInterval s (aaaxWeights f s)
  by_cases hcond : ¬ bad ∧ err < err0
  · let hfin := AaaxReachable.finish_save h hN hcond.1 hcond.2
    by_cases hstop : AaaxShouldStop deg tol (N + 1) (N + 1) bad err err (aaaxFmax f s)
    · exact Or.inl ⟨N, s, aaaxWeights f s, err, hfin, hstop⟩
    · have hfalse : ¬ AaaxShouldStop deg tol (N + 1) (N + 1) False err err (aaaxFmax f s) := by
        rw [eq_false hcond.1] at hstop; exact hstop
      exact Or.inr ⟨_, _, _, _, _, AaaxReachable.step_save h hN hcond.1 hcond.2 hfalse⟩
  · have hskip : bad ∨ err0 ≤ err := by rwa [not_and_or, not_not, not_lt] at hcond
    by_cases hstop : AaaxShouldStop deg tol (N + 1) (N0 + 1) bad err err0 (aaaxFmax f s)
    · exact Or.inl ⟨N0, s0, w0, err0, h, hstop⟩
    · exact Or.inr ⟨_, _, _, _, _, AaaxReachable.step_keep h hN hskip hstop⟩

end BadPoleAndLoop

/-! ### Section 4: A-Posteriori `XS(S, 30)` Fine-Grid Error Check -/

section FineGrid

/-- A-posteriori finer evaluation grid `[S; XS(S, 30)]` on `[-1, 1]` (`aaax.m:77`). -/
noncomputable def aaaxFineGrid {N : ℕ} (s : Fin (N + 1) → ℝ) :
    Fin (N + 1) ⊕ (Fin N × Fin 30) → ℝ := Sum.elim s (intervalSampleGrid s 30)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxFineGrid`. -/
theorem aaaxFineGrid_def {N : ℕ} (s : Fin (N + 1) → ℝ) :
    aaaxFineGrid s = Sum.elim s (intervalSampleGrid s 30) := rfl
/-- Evaluation of `aaaxFineGrid` on support indices. -/
@[simp, grind =] theorem aaaxFineGrid_inl {N : ℕ} (s : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    aaaxFineGrid s (Sum.inl j) = s j := rfl
/-- Evaluation of `aaaxFineGrid` on fine interior grid indices `Fin N × Fin 30`. -/
@[simp, grind =] theorem aaaxFineGrid_inr {N : ℕ} (s : Fin (N + 1) → ℝ) (ik : Fin N × Fin 30) :
    aaaxFineGrid s (Sum.inr ik) = intervalSampleGrid s 30 ik := rfl

/-- Every point of `aaaxFineGrid s` lies in `[-1, 1]` when `s` strictly subdivides `[-1, 1]`. -/
theorem aaaxFineGrid_mem_Icc {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    (r : Fin (N + 1) ⊕ (Fin N × Fin 30)) : aaaxFineGrid s r ∈ Set.Icc (-1 : ℝ) 1 := by
  cases r with
  | inl j => exact hs.isIntervalSubdivision.mem_Icc j
  | inr ik => exact Set.Ioo_subset_Icc_self (intervalSampleGrid_mem_Ioo hs 30 ik)

/-- `aaaxFineGrid s` is injective (all `31 * N + 1` nodes are distinct). -/
theorem aaaxFineGrid_injective {N : ℕ} {s : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1) :
    Function.Injective (aaaxFineGrid s) := by
  rintro (j₁ | ik₁) (j₂ | ik₂) hab
  · exact congrArg Sum.inl (hs.strictMono.injective hab)
  · exact False.elim (intervalSampleGrid_ne_support hs 30 ik₂ j₁ hab.symm)
  · exact False.elim (intervalSampleGrid_ne_support hs 30 ik₁ j₂ hab)
  · exact congrArg Sum.inr (intervalSampleGrid_injective hs 30 hab)

/-- A-posteriori `∞`-norm error over `[S; XS(S, 30)]` via `barycentricReval` (`aaax.m:77-78`). -/
noncomputable def aaaxFinalError {N : ℕ} (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ) : ℝ :=
  gridMaxError f (barycentricReval (activeSupport w) s w (f ∘ s)) (aaaxFineGrid s)
/-- Definitional expansion of `Papers.arxiv_2305_03677.aaaxFinalError`. -/
theorem aaaxFinalError_def {N : ℕ} (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ) :
    aaaxFinalError f s w =
      gridMaxError f (barycentricReval (activeSupport w) s w (f ∘ s)) (aaaxFineGrid s) := rfl
/-- `aaaxFinalError f s w` is always nonnegative. -/
theorem aaaxFinalError_nonneg {N : ℕ} (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ) :
    0 ≤ aaaxFinalError f s w := gridMaxError_nonneg _ _ _
/-- Every point of `aaaxFineGrid s` has residual bounded by `aaaxFinalError f s w`. -/
theorem abs_sub_le_aaaxFinalError {N : ℕ} (f : ℝ → ℝ) (s w : Fin (N + 1) → ℝ)
    (ik : Fin (N + 1) ⊕ (Fin N × Fin 30)) :
    |f (aaaxFineGrid s ik) - barycentricReval (activeSupport w) s w (f ∘ s)
        (aaaxFineGrid s ik)| ≤ aaaxFinalError f s w := abs_sub_le_gridMaxError _ _ _ ik

/-- Pole-freeness gives nonzero active and `univ` denominators on all points of `XS(S, 30)`. -/
theorem aaaxFinalGrid_denom_ne_zero {N : ℕ} {s w : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s (-1 : ℝ) 1)
    (hgood : ¬ HasBadPoleOnInterval s w) (ik : Fin N × Fin 30) :
    (barycentricDenPoly (activeSupport w) s w).eval (aaaxFineGrid s (Sum.inr ik)) ≠ 0 ∧
      barycentricDen Finset.univ s w (aaaxFineGrid s (Sum.inr ik)) ≠ 0 := by
  rw [aaaxFineGrid_inr]
  exact denom_ne_zero_on_sampleGrid_of_not_hasBadPoleOnInterval hs hgood 30 ik

/-- **A-posteriori fine-grid invariant**: for any reachable state, `w0 ≠ 0`, `aaaxFineGrid s0`
has nonzero denominators on all `30 * N0` interior fine points, residual bounded by
`aaaxFinalError f s0 w0`, and zero residual at active support nodes. -/
theorem AaaxReachable.finalGrid_invariant {f : ℝ → ℝ} {deg : ℕ} {tol : ℝ} {N : ℕ}
    {s : Fin (N + 1) → ℝ} {N0 : ℕ} {s0 w0 : Fin (N0 + 1) → ℝ} {err0 : ℝ}
    (h : AaaxReachable f deg tol N s N0 s0 w0 err0) :
    let r := barycentricReval (activeSupport w0) s0 w0 (f ∘ s0)
    w0 ≠ 0 ∧
      (∀ ik : Fin N0 × Fin 30,
        (barycentricDenPoly (activeSupport w0) s0 w0).eval (aaaxFineGrid s0 (Sum.inr ik)) ≠ 0 ∧
          barycentricDen Finset.univ s0 w0 (aaaxFineGrid s0 (Sum.inr ik)) ≠ 0) ∧
      (∀ ik : Fin (N0 + 1) ⊕ (Fin N0 × Fin 30),
        |f (aaaxFineGrid s0 ik) - r (aaaxFineGrid s0 ik)| ≤ aaaxFinalError f s0 w0) ∧
      (∀ j : Fin (N0 + 1), w0 j ≠ 0 → |f (s0 j) - r (s0 j)| = 0) := by
  rcases h.invariant with ⟨_, _, _, _, _, _, _, hs0, _, _, hgood0, hw0, _, _, heval, _⟩
  refine ⟨hw0, fun ik ↦ aaaxFinalGrid_denom_ne_zero hs0 hgood0 ik,
    fun ik ↦ abs_sub_le_aaaxFinalError f s0 w0 ik,
    fun j hwj ↦ by rw [heval j hwj, sub_self, abs_zero]⟩

end FineGrid

end Papers.arxiv_2305_03677
