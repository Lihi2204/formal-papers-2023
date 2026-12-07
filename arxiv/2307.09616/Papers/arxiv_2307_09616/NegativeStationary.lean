module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v3), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.MultilinearExtension
public import Papers.arxiv_2307_09616.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negative Result for Stationary Points of Non-Monotone DR-Submodular Functions

Formalization of Section 3.1 (and the Section 2 multilinear-extension remark) of
`arXiv:2307.09616v3` (*Continuous Non-monotone DR-submodular Maximization with Down-closed
Convex Constraint*), proved under standard Lean axioms.

We formalize the regular coverage set function, construct the explicit $(2k + 1)$-element
non-monotone nonnegative submodular coverage family, derive the exact closed-form multilinear
extension and coordinate partial derivatives, characterize first-order stationarity on the unit
hypercube via the nonnegative-gradient indicator vector, establish the equivalence of the worst
stationary-ratio minimization problems, construct the explicit boundary stationary point of value
$1$ and global maximizer of value $k$ achieving stationary approximation ratio $1 / k \to 0$, and
prove that the infimum approximation ratio of first-order stationary points over non-monotone
smooth nonnegative continuous DR-submodular instances with down-closed convex constraints is $0$.

## Main declarations

- **Multilinear extension smoothness and DR-submodularity**:
  `multilinearExtension_smooth_and_drSubmodular`.
- **Regular coverage set functions**: `regularCoverage`, `regularCoverage_def`,
  `regularCoverage_apply`, `regularCoverage_empty`, `isSubmodular_regularCoverage`,
  `exists_regularCoverage_neg`.
- **Non-monotone nonnegative regular coverage family**: `firstBlock`, `badExampleSets`,
  `badExampleSetFn`, `badExampleSetFn_eq_ite`, `badExampleSetFn_nonneg`,
  `isSubmodular_badExampleSetFn`, `not_monotone_badExampleSetFn`, `badExampleSetFn_one_values`.
- **Closed-form multilinear extension and gradient**: `badExampleME`, `badExampleME_nonneg`,
  `isDRSubmodularOn_badExampleME`, `not_monotoneOn_badExampleME`, `badExampleME_eq_compact`,
  `badExampleME_eq_closedForm`, `gradVec_badExampleME_apply`, `gradVec_badExampleME_of_lt`,
  `gradVec_badExampleME_of_mid`, `gradVec_badExampleME_last`.
- **Unit-cube stationarity, ratio optimization, and `1 / k` stationary pair**:
  `posGradIndicator`, `max_dotProduct_unitCube_eq_posGradIndicator`,
  `isStationaryPoint_unitCube_iff_posGradIndicator`, `stationaryRatioFeasible_unitCube_iff`,
  `isMinOn_stationary_ratio_unitCube_iff`, `badExampleME_pos_of_isStationaryPoint`,
  `isMinOn_badExampleME_ratio_iff`, `badStationaryPoint`, `optStationaryPoint`,
  `isStationaryPoint_badStationaryPoint`, `isStationaryPoint_optStationaryPoint`,
  `badExampleME_badStationaryPoint`, `badExampleME_optStationaryPoint`,
  `gradVec_badStationaryPoint_one_zero`, `isMaxOn_optStationaryPoint`,
  `badStationaryPoint_max_coord`, `badStationaryPoint_mem_frontier`,
  `badExampleME_stationary_ratio`, `sInf_badExampleME_stationary_ratio_le`.
- **Arbitrarily bad stationary approximation ratio**:
  `tendsto_badExampleME_stationary_ratio`, `not_exists_pos_stationary_approx_ratio`,
  `worstStationaryRatioSet`, `one_div_mem_worstStationaryRatioSet`,
  `worstStationaryRatioSet_nonempty`, `worstStationaryRatioSet_bddBelow`,
  `sInf_worst_stationary_ratio_eq_zero`.

## Source correspondence

- `sample.tex`, Section `\label{section 2}` remark (lines 159--163, 207):
  `multilinearExtension_smooth_and_drSubmodular`.
- `sample.tex`, Subsection `\label{subsection 3.1}`:
  - Definition `\label{definition 9}` and remark (lines 274--278): `regularCoverage`,
    `isSubmodular_regularCoverage`, `exists_regularCoverage_neg`.
  - Example `\label{example 1}` (lines 280--282): `firstBlock`, `badExampleSets`,
    `badExampleSetFn`, `badExampleSetFn_eq_ite`, `badExampleSetFn_nonneg`,
    `isSubmodular_badExampleSetFn`, `not_monotone_badExampleSetFn`.
  - Example 2 ($k = 1$ illustration, lines 284--286): `badExampleSetFn_one_values`.
  - Closed-form multilinear extension and partial derivatives, Eq. (13) (lines 288--300):
    `badExampleME`, `badExampleME_nonneg`, `isDRSubmodularOn_badExampleME`,
    `not_monotoneOn_badExampleME`, `badExampleME_eq_compact`, `badExampleME_eq_closedForm`,
    `gradVec_badExampleME_apply`.
  - Ratio optimization problems Eqs. (14)--(15) (`\label{minimizing problem}` and
    `\label{ratio problem}`, lines 304--326): `posGradIndicator`,
    `max_dotProduct_unitCube_eq_posGradIndicator`,
    `isStationaryPoint_unitCube_iff_posGradIndicator`, `stationaryRatioFeasible_unitCube_iff`,
    `isMinOn_stationary_ratio_unitCube_iff`, `badExampleME_pos_of_isStationaryPoint`,
    `isMinOn_badExampleME_ratio_iff`.
  - Explicit stationary points $\mathbf{x}, \mathbf{y}$ and ratio $1 / k$ (lines 328--334):
    `badStationaryPoint`, `optStationaryPoint`, `gradVec_badStationaryPoint_of_ne_last`,
    `gradVec_badStationaryPoint_one_zero`, `gradVec_badStationaryPoint_last`,
    `gradVec_optStationaryPoint_of_lt`, `gradVec_optStationaryPoint_of_mid`,
    `gradVec_optStationaryPoint_last`, `dotProduct_gradVec_badStationaryPoint`,
    `dotProduct_gradVec_optStationaryPoint`, `isStationaryPoint_badStationaryPoint`,
    `isStationaryPoint_optStationaryPoint`, `badExampleME_badStationaryPoint`,
    `badExampleME_optStationaryPoint`, `isMaxOn_optStationaryPoint`,
    `badStationaryPoint_max_coord`, `badStationaryPoint_mem_frontier`,
    `badExampleME_stationary_ratio`, `sInf_badExampleME_stationary_ratio_le`.
  - Claim `\label{claim}` (lines 337--339): `tendsto_badExampleME_stationary_ratio`,
    `not_exists_pos_stationary_approx_ratio`, `worstStationaryRatioSet`,
    `one_div_mem_worstStationaryRatioSet`, `worstStationaryRatioSet_nonempty`,
    `worstStationaryRatioSet_bddBelow`, `sInf_worst_stationary_ratio_eq_zero`.

## Formalization notes

In `sample.tex`, line 328 writes $\partial F(\mathbf{x})/\partial x_i = 0$ for all
$i = 1, \dots, 2k$ at $\mathbf{x} = (1, \dots, 1, 0)$. From Eq. (13), that holds for all $k \ge 2$
(`gradVec_badStationaryPoint_of_ne_last`) and for $k \le i < 2k$, whereas at $k = 1$, $i = 0$
the product over $\{1, \dots, k\} \setminus \{i\}$ is empty so the partial derivative is
$1 \neq 0$ (`gradVec_badStationaryPoint_one_zero`). Stationarity nevertheless holds for all
$k \ge 1$ (`isStationaryPoint_badStationaryPoint`) because $x_0 = 1$. In line 331, the prose
also writes $\nabla F(\mathbf{x})$ where the check concerns $\nabla F(\mathbf{y})$ at
$\mathbf{y} = (0, \dots, 0, 1)$ (`dotProduct_gradVec_optStationaryPoint`).
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators

/-! ### Multilinear extension smoothness and DR-submodularity -/

/-- For any submodular set function `f : Finset (Fin n) → ℝ`, its multilinear extension is smooth
of order `⊤ : WithTop ℕ∞` (hence infinitely differentiable) on `Fin n → ℝ` and continuous
DR-submodular on `unitCube n`. -/
theorem multilinearExtension_smooth_and_drSubmodular {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hf : TauCeti.IsSubmodular f) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (Optimization.multilinearExtension f) ∧
      Optimization.IsDRSubmodularOn (unitCube n) (Optimization.multilinearExtension f) := by
  rw [unitCube_def]
  exact ⟨Optimization.contDiff_multilinearExtension f,
    Optimization.isDRSubmodularOn_Icc_multilinearExtension_iff.mpr hf⟩

/-! ### Regular coverage set functions -/

/-- Regular coverage function `f(X) = |⋃_{i ∈ X} S_i| - |X|` on `Fin n` associated with a subset
collection `S : Fin n → Finset (Fin n)`. -/
def regularCoverage {n : ℕ} (S : Fin n → Finset (Fin n)) (X : Finset (Fin n)) : ℝ :=
  ((X.biUnion S).card : ℝ) - (X.card : ℝ)

/-- Unfolding equation for `regularCoverage`. -/
theorem regularCoverage_def {n : ℕ} (S : Fin n → Finset (Fin n)) :
    regularCoverage S = fun X ↦ ((X.biUnion S).card : ℝ) - (X.card : ℝ) := by rfl

/-- Subset evaluation formula for `regularCoverage`. -/
@[grind =]
theorem regularCoverage_apply {n : ℕ} (S : Fin n → Finset (Fin n)) (X : Finset (Fin n)) :
    regularCoverage S X = ((X.biUnion S).card : ℝ) - (X.card : ℝ) := by rfl

/-- Every regular coverage function evaluates to `0` on the empty subset. -/
@[simp]
theorem regularCoverage_empty {n : ℕ} (S : Fin n → Finset (Fin n)) :
    regularCoverage S ∅ = 0 := by
  simp [regularCoverage_apply]

/-- Every regular coverage function `regularCoverage S` is submodular on `Finset (Fin n)`. -/
theorem isSubmodular_regularCoverage {n : ℕ} (S : Fin n → Finset (Fin n)) :
    TauCeti.IsSubmodular (regularCoverage S) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  change regularCoverage S (X ∪ Y) + regularCoverage S (X ∩ Y) ≤
    regularCoverage S X + regularCoverage S Y
  simp only [regularCoverage_apply]
  have hunion : (X ∪ Y).biUnion S = X.biUnion S ∪ Y.biUnion S := by
    ext a
    simp [or_and_right, exists_or]
  have hinter_sub : (X ∩ Y).biUnion S ⊆ X.biUnion S ∩ Y.biUnion S := by
    intro a ha
    rw [Finset.mem_biUnion] at ha
    obtain ⟨i, hi, haS⟩ := ha
    rw [Finset.mem_inter] at hi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨i, hi.1, haS⟩, Finset.mem_biUnion.mpr ⟨i, hi.2, haS⟩⟩
  have hcov_nat : ((X ∪ Y).biUnion S).card + ((X ∩ Y).biUnion S).card ≤
      (X.biUnion S).card + (Y.biUnion S).card := by
    calc
      ((X ∪ Y).biUnion S).card + ((X ∩ Y).biUnion S).card
        ≤ (X.biUnion S ∪ Y.biUnion S).card + (X.biUnion S ∩ Y.biUnion S).card := by
          rw [hunion]
          exact Nat.add_le_add_left (Finset.card_le_card hinter_sub) _
      _ = (X.biUnion S).card + (Y.biUnion S).card :=
          Finset.card_union_add_card_inter _ _
  have hcov : (((X ∪ Y).biUnion S).card : ℝ) + (((X ∩ Y).biUnion S).card : ℝ) ≤
      ((X.biUnion S).card : ℝ) + ((Y.biUnion S).card : ℝ) := by exact_mod_cast hcov_nat
  have hcard : ((X ∪ Y).card : ℝ) + ((X ∩ Y).card : ℝ) = (X.card : ℝ) + (Y.card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter X Y
  linarith

/-- A regular coverage function can take strictly negative values (for instance when `S_0 = ∅` on
`Fin 1` at `X = {0}`). -/
theorem exists_regularCoverage_neg :
    ∃ (S : Fin 1 → Finset (Fin 1)) (X : Finset (Fin 1)), regularCoverage S X < 0 := by
  refine ⟨fun _ ↦ ∅, {0}, ?_⟩
  simp [regularCoverage_apply]

/-! ### Non-monotone nonnegative regular coverage instance on `Fin (2 * k + 1)` -/

/-- The first coordinate block `{i : Fin (2 * k + 1) | i.val < k}` of size `k`. -/
def firstBlock (k : ℕ) : Finset (Fin (2 * k + 1)) :=
  Finset.univ.filter (fun i ↦ i.val < k)

/-- Unfolding equation for `firstBlock`. -/
theorem firstBlock_def (k : ℕ) :
    firstBlock k = Finset.univ.filter (fun i ↦ i.val < k) := by rfl

/-- Membership in `firstBlock k` means `i.val < k`. -/
@[simp]
theorem mem_firstBlock_iff {k : ℕ} {i : Fin (2 * k + 1)} :
    i ∈ firstBlock k ↔ i.val < k := by
  simp [firstBlock_def]

/-- `firstBlock k` has cardinality `k`. -/
@[simp]
theorem card_firstBlock (k : ℕ) : (firstBlock k).card = k := by
  let emb : Fin k ↪ Fin (2 * k + 1) :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have heq : firstBlock k = Finset.univ.map emb := by
    ext j
    simp only [mem_firstBlock_iff, Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The last index `Fin.last (2 * k)` does not belong to `firstBlock k`. -/
theorem last_notMem_firstBlock (k : ℕ) : Fin.last (2 * k) ∉ firstBlock k := by
  rw [mem_firstBlock_iff, Fin.val_last]
  omega

private lemma ne_last_of_mem_firstBlock {k : ℕ} {i : Fin (2 * k + 1)} (hi : i ∈ firstBlock k) :
    i ≠ Fin.last (2 * k) := by
  rintro rfl
  exact last_notMem_firstBlock k hi

/-- Subset family on `Fin (2 * k + 1)` mapping `i` with `i.val < k` to `{i, Fin.last (2 * k)}`,
`i` with `k ≤ i.val < 2 * k` to `{i}`, and `Fin.last (2 * k)` to
`firstBlock k ∪ {Fin.last (2 * k)}`. -/
def badExampleSets (k : ℕ) (i : Fin (2 * k + 1)) : Finset (Fin (2 * k + 1)) :=
  if i.val < k then {i, Fin.last (2 * k)}
  else if i.val < 2 * k then {i}
  else firstBlock k ∪ {Fin.last (2 * k)}

/-- Unfolding equation for `badExampleSets`. -/
theorem badExampleSets_def (k : ℕ) :
    badExampleSets k = fun i ↦
      if i.val < k then {i, Fin.last (2 * k)}
      else if i.val < 2 * k then {i}
      else firstBlock k ∪ {Fin.last (2 * k)} := by rfl

/-- Evaluation of `badExampleSets` at index `i`. -/
@[grind =]
theorem badExampleSets_apply (k : ℕ) (i : Fin (2 * k + 1)) :
    badExampleSets k i =
      if i.val < k then {i, Fin.last (2 * k)}
      else if i.val < 2 * k then {i}
      else firstBlock k ∪ {Fin.last (2 * k)} := by rfl

/-- Evaluation of `badExampleSets k` at `Fin.last (2 * k)`. -/
@[simp]
theorem badExampleSets_last (k : ℕ) :
    badExampleSets k (Fin.last (2 * k)) = firstBlock k ∪ {Fin.last (2 * k)} := by
  rw [badExampleSets_apply]
  split_ifs with h1 h2
  · simp only [Fin.val_last] at h1; omega
  · simp only [Fin.val_last] at h2; omega
  · rfl

private lemma self_mem_badExampleSets (k : ℕ) (i : Fin (2 * k + 1)) :
    i ∈ badExampleSets k i := by
  rw [badExampleSets_apply]
  split_ifs with h1 h2
  · exact Finset.mem_insert_self i _
  · exact Finset.mem_singleton_self i
  · have hlast : i = Fin.last (2 * k) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
    rw [hlast]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Regular coverage set function on `Fin (2 * k + 1)` induced by `badExampleSets k`. -/
def badExampleSetFn (k : ℕ) : Finset (Fin (2 * k + 1)) → ℝ :=
  regularCoverage (badExampleSets k)

/-- Unfolding equation for `badExampleSetFn`. -/
theorem badExampleSetFn_def (k : ℕ) :
    badExampleSetFn k = regularCoverage (badExampleSets k) := by rfl

/-- Evaluation of `badExampleSetFn k` at `X`. -/
@[grind =]
theorem badExampleSetFn_apply (k : ℕ) (X : Finset (Fin (2 * k + 1))) :
    badExampleSetFn k X = regularCoverage (badExampleSets k) X := by rfl

/-- `badExampleSetFn k` vanishes on the empty subset. -/
@[simp]
theorem badExampleSetFn_empty (k : ℕ) : badExampleSetFn k ∅ = 0 := by
  simp [badExampleSetFn_apply]

/-- Exact combinatorial evaluation of `badExampleSetFn k X`: equal to `k - |X₁|` when
`Fin.last (2 * k) ∈ X`, `1` when `Fin.last (2 * k) ∉ X` and `X₁ = X.filter (·.val < k)` is
nonempty, and `0` otherwise. -/
theorem badExampleSetFn_eq_ite (k : ℕ) (X : Finset (Fin (2 * k + 1))) :
    badExampleSetFn k X =
      if Fin.last (2 * k) ∈ X then
        (k : ℝ) - ((X.filter (fun j ↦ j.val < k)).card : ℝ)
      else if (X.filter (fun j ↦ j.val < k)).Nonempty then 1
      else 0 := by
  rw [badExampleSetFn_apply, regularCoverage_apply]
  split_ifs with hlast hne
  · have hU : X.biUnion (badExampleSets k) = X ∪ firstBlock k := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨i, hiX, ha⟩
        rw [badExampleSets_apply] at ha
        split_ifs at ha with hi1 hi2
        · rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Or.inl hiX
          · rw [Finset.mem_singleton.mp ha']
            exact Or.inl hlast
        · rw [Finset.mem_singleton.mp ha]
          exact Or.inl hiX
        · rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact Or.inr ha1
          · rw [Finset.mem_singleton.mp ha2]
            exact Or.inl hlast
      · rintro (haX | ha1)
        · exact ⟨a, haX, self_mem_badExampleSets k a⟩
        · exact ⟨Fin.last (2 * k), hlast, by simp [ha1]⟩
    have hinter : X ∩ firstBlock k = X.filter (fun j ↦ j.val < k) := by
      ext j
      simp [firstBlock_def]
    have hcard : ((X ∪ firstBlock k).card : ℝ) + ((X ∩ firstBlock k).card : ℝ) =
        (X.card : ℝ) + ((firstBlock k).card : ℝ) := by
      exact_mod_cast Finset.card_union_add_card_inter X (firstBlock k)
    rw [hU]
    rw [hinter, card_firstBlock] at hcard
    linarith
  · have hU : X.biUnion (badExampleSets k) = insert (Fin.last (2 * k)) X := by
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro ⟨i, hiX, ha⟩
        have hne_last : i ≠ Fin.last (2 * k) := fun h ↦ hlast (h ▸ hiX)
        have hi_lt2k : i.val < 2 * k := by
          have hlt := i.isLt
          have hval : i.val ≠ 2 * k := fun hv ↦ hne_last (Fin.ext hv)
          omega
        rw [badExampleSets_apply] at ha
        split_ifs at ha with hi1
        · rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact Or.inr hiX
          · exact Or.inl (Finset.mem_singleton.mp ha')
        · rw [Finset.mem_singleton.mp ha]
          exact Or.inr hiX
      · rintro (rfl | haX)
        · obtain ⟨i₀, hi₀⟩ := hne
          rw [Finset.mem_filter] at hi₀
          refine ⟨i₀, hi₀.1, ?_⟩
          simp [badExampleSets_apply, hi₀.2]
        · exact ⟨a, haX, self_mem_badExampleSets k a⟩
    rw [hU, Finset.card_insert_of_notMem hlast]
    push_cast
    ring
  · have hU : X.biUnion (badExampleSets k) = X := by
      ext a
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hiX, ha⟩
        have hne_last : i ≠ Fin.last (2 * k) := fun h ↦ hlast (h ▸ hiX)
        have hi_ge : ¬ i.val < k := fun hlt ↦ hne ⟨i, Finset.mem_filter.mpr ⟨hiX, hlt⟩⟩
        have hi_lt2k : i.val < 2 * k := by
          have hlt := i.isLt
          have hval : i.val ≠ 2 * k := fun hv ↦ hne_last (Fin.ext hv)
          omega
        rw [badExampleSets_apply] at ha
        simp only [hi_ge, hi_lt2k, ↓reduceIte] at ha
        rwa [Finset.mem_singleton.mp ha]
      · intro haX
        exact ⟨a, haX, self_mem_badExampleSets k a⟩
    rw [hU, sub_self]

/-- `badExampleSetFn k` is nonnegative on every subset `X ⊆ Fin (2 * k + 1)`. -/
theorem badExampleSetFn_nonneg (k : ℕ) (X : Finset (Fin (2 * k + 1))) :
    0 ≤ badExampleSetFn k X := by
  rw [badExampleSetFn_eq_ite]
  split_ifs with hlast hne
  · have hsub : X.filter (fun j ↦ j.val < k) ⊆ firstBlock k := fun j hj ↦ by
      rw [Finset.mem_filter] at hj
      exact mem_firstBlock_iff.mpr hj.2
    have hle : (X.filter (fun j ↦ j.val < k)).card ≤ k :=
      (Finset.card_le_card hsub).trans_eq (card_firstBlock k)
    have hle_real : ((X.filter (fun j ↦ j.val < k)).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hle
    linarith
  · exact zero_le_one
  · exact le_rfl

/-- `badExampleSetFn k` is submodular on `Finset (Fin (2 * k + 1))`. -/
theorem isSubmodular_badExampleSetFn (k : ℕ) :
    TauCeti.IsSubmodular (badExampleSetFn k) :=
  isSubmodular_regularCoverage (badExampleSets k)

/-- For `1 ≤ k`, `badExampleSetFn k` is not monotone on `Finset (Fin (2 * k + 1))`. -/
theorem not_monotone_badExampleSetFn {k : ℕ} (hk : 1 ≤ k) :
    ¬ Monotone (badExampleSetFn k) := by
  intro hmono
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  have hle := hmono (Finset.subset_univ ({i₀} : Finset (Fin (2 * k + 1))))
  have h1 : badExampleSetFn k {i₀} = 1 := by
    rw [badExampleSetFn_eq_ite]
    have hnot : Fin.last (2 * k) ∉ ({i₀} : Finset (Fin (2 * k + 1))) := by
      intro hmem
      have hv := congrArg Fin.val (Finset.mem_singleton.mp hmem)
      simp only [Fin.val_last, i₀] at hv
      omega
    have hne : (({i₀} : Finset (Fin (2 * k + 1))).filter (fun j ↦ j.val < k)).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i₀, by simp [i₀]; omega⟩⟩
    simp only [hnot, hne, ↓reduceIte]
  have huniv : badExampleSetFn k Finset.univ = 0 := by
    rw [badExampleSetFn_eq_ite]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcard : (Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ j.val < k)).card = k :=
      card_firstBlock k
    rw [hcard, sub_self]
  linarith

private lemma badExampleSetFn_one_eq_cast_int (X : Finset (Fin 3)) :
    badExampleSetFn 1 X =
      ((((X.biUnion (badExampleSets 1)).card : ℤ) - (X.card : ℤ) : ℤ) : ℝ) := by
  rw [badExampleSetFn_apply, regularCoverage_apply]
  push_cast
  rfl

/-- Explicit subset evaluations of `badExampleSetFn 1` on `Fin 3` (`0, 1, 2` corresponding to
`1, 2, 3`). -/
theorem badExampleSetFn_one_values :
    badExampleSetFn 1 ∅ = 0 ∧
    badExampleSetFn 1 {0} = 1 ∧
    badExampleSetFn 1 {1} = 0 ∧
    badExampleSetFn 1 {2} = 1 ∧
    badExampleSetFn 1 {0, 1} = 1 ∧
    badExampleSetFn 1 {0, 2} = 0 ∧
    badExampleSetFn 1 {1, 2} = 1 ∧
    badExampleSetFn 1 {0, 1, 2} = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [badExampleSetFn_one_eq_cast_int]; exact_mod_cast (by decide))

/-! ### Closed-form multilinear extension and coordinate gradient -/

/-- Multilinear extension `F : (Fin (2 * k + 1) → ℝ) → ℝ` of `badExampleSetFn k`. -/
noncomputable def badExampleME (k : ℕ) : (Fin (2 * k + 1) → ℝ) → ℝ :=
  Optimization.multilinearExtension (badExampleSetFn k)

/-- Unfolding equation for `badExampleME`. -/
theorem badExampleME_def (k : ℕ) :
    badExampleME k = Optimization.multilinearExtension (badExampleSetFn k) := by rfl

/-- Pointwise evaluation of `badExampleME k`. -/
@[grind =]
theorem badExampleME_apply (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    badExampleME k x = Optimization.multilinearExtension (badExampleSetFn k) x := by rfl

/-- `badExampleME k` is smooth of every order `m : WithTop ℕ∞`. -/
theorem contDiff_badExampleME (k : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (badExampleME k) :=
  Optimization.contDiff_multilinearExtension (badExampleSetFn k)

/-- `badExampleME k` is globally Fréchet differentiable on `Fin (2 * k + 1) → ℝ`. -/
theorem differentiable_badExampleME (k : ℕ) :
    Differentiable ℝ (badExampleME k) :=
  Optimization.differentiable_multilinearExtension (badExampleSetFn k)

/-- `badExampleME k` is nonnegative everywhere on `unitCube (2 * k + 1)`. -/
theorem badExampleME_nonneg (k : ℕ) {x : Fin (2 * k + 1) → ℝ}
    (hx : x ∈ unitCube (2 * k + 1)) : 0 ≤ badExampleME k x := by
  rw [unitCube_def] at hx
  exact Optimization.forall_mem_Icc_multilinearExtension_nonneg_iff.mpr
    (badExampleSetFn_nonneg k) x hx

/-- `badExampleME k` is continuous DR-submodular on `unitCube (2 * k + 1)`. -/
theorem isDRSubmodularOn_badExampleME (k : ℕ) :
    Optimization.IsDRSubmodularOn (unitCube (2 * k + 1)) (badExampleME k) :=
  (multilinearExtension_smooth_and_drSubmodular (isSubmodular_badExampleSetFn k)).2

private lemma multilinearExtension_mem_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (y : ι → ℝ) :
    Optimization.multilinearExtension (fun S : Finset ι ↦ if i ∈ S then (1 : ℝ) else 0) y =
      y i := by
  rw [Optimization.multilinearExtension_apply]
  have h : (∑ S : Finset ι, (if i ∈ S then (1 : ℝ) else 0) *
      Optimization.bernoulliSetDist y S) =
      ProbabilityTheory.setMarginal (Optimization.bernoulliSetDist y) i := by
    rw [ProbabilityTheory.setMarginal_apply]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  rw [h, Optimization.setMarginal_bernoulliSetDist_apply]

private lemma multilinearExtension_card_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (y : ι → ℝ) :
    Optimization.multilinearExtension (fun S : Finset ι ↦ ((S ∩ A).card : ℝ)) y =
      ∑ i ∈ A, y i := by
  induction A using Finset.induction with
  | empty =>
    have h0 : (fun S : Finset ι ↦ ((S ∩ ∅).card : ℝ)) = 0 := by ext S; simp
    rw [h0, Optimization.multilinearExtension_zero, Finset.sum_empty]
  | insert a A ha ih =>
    have hsplit : (fun S : Finset ι ↦ ((S ∩ insert a A).card : ℝ)) =
        fun S ↦ (if a ∈ S then (1 : ℝ) else 0) + ((S ∩ A).card : ℝ) := by
      ext S
      by_cases haS : a ∈ S
      · have hins : S ∩ insert a A = insert a (S ∩ A) := by
          ext j; by_cases hja : j = a <;> simp [hja, haS]
        have hnot : a ∉ S ∩ A := fun h ↦ ha (Finset.mem_inter.mp h).2
        rw [hins, Finset.card_insert_of_notMem hnot]
        simp only [haS, ↓reduceIte]
        push_cast
        ring
      · have hins : S ∩ insert a A = S ∩ A := by
          ext j; by_cases hja : j = a <;> simp [hja, haS]
        simp [hins, haS]
    rw [hsplit, Optimization.multilinearExtension_add, multilinearExtension_mem_indicator,
      ih, Finset.sum_insert ha]

private lemma multilinearExtension_disjoint_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (y : ι → ℝ) :
    Optimization.multilinearExtension (fun S : Finset ι ↦ if Disjoint B S then (1 : ℝ) else 0) y =
      ∏ i ∈ B, (1 - y i) := by
  induction B using Finset.induction generalizing y with
  | empty =>
    simp
  | insert a B ha ih =>
    rw [Optimization.multilinearExtension_eq_affine_update _ y a, Finset.prod_insert ha]
    have h1 : Optimization.multilinearExtension
        (fun S : Finset ι ↦ if Disjoint (insert a B) S then (1 : ℝ) else 0)
        (Function.update y a 1) = 0 := by
      rw [Optimization.multilinearExtension_apply]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases haS : a ∈ S
      · have hnd : ¬ Disjoint (insert a B) S :=
          Finset.not_disjoint_iff.mpr ⟨a, Finset.mem_insert_self a B, haS⟩
        simp [hnd]
      · have hb0 : Optimization.bernoulliSetDist (Function.update y a 1) S = 0 := by
          rw [Optimization.bernoulliSetDist_eq_prod_ite]
          exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [haS])
        simp [hb0]
    have h0 : Optimization.multilinearExtension
        (fun S : Finset ι ↦ if Disjoint (insert a B) S then (1 : ℝ) else 0)
        (Function.update y a 0) = ∏ i ∈ B, (1 - y i) := by
      have heq : Optimization.multilinearExtension
          (fun S : Finset ι ↦ if Disjoint (insert a B) S then (1 : ℝ) else 0)
          (Function.update y a 0) =
          Optimization.multilinearExtension
            (fun S : Finset ι ↦ if Disjoint B S then (1 : ℝ) else 0)
            (Function.update y a 0) := by
        rw [Optimization.multilinearExtension_apply, Optimization.multilinearExtension_apply]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases haS : a ∈ S
        · have hb0 : Optimization.bernoulliSetDist (Function.update y a 0) S = 0 := by
            rw [Optimization.bernoulliSetDist_eq_prod_ite]
            exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [haS])
          simp [hb0]
        · simp [haS]
      rw [heq, ih]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      rw [Function.update_of_ne hia]
    rw [h1, h0]
    ring

/-- Compact closed-form evaluation of `badExampleME k x` on `Fin (2 * k + 1) → ℝ`. -/
theorem badExampleME_eq_compact (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    badExampleME k x =
      x (Fin.last (2 * k)) * ((k : ℝ) - ∑ i ∈ firstBlock k, x i) +
        (1 - x (Fin.last (2 * k))) * (1 - ∏ i ∈ firstBlock k, (1 - x i)) := by
  rw [badExampleME_apply, Optimization.multilinearExtension_eq_affine_update _ x (Fin.last (2 * k))]
  have hx1 : Optimization.multilinearExtension (badExampleSetFn k)
      (Function.update x (Fin.last (2 * k)) 1) = (k : ℝ) - ∑ i ∈ firstBlock k, x i := by
    have hcongr : Optimization.multilinearExtension (badExampleSetFn k)
        (Function.update x (Fin.last (2 * k)) 1) =
        Optimization.multilinearExtension
          (fun S ↦ (k : ℝ) - ((S ∩ firstBlock k).card : ℝ))
          (Function.update x (Fin.last (2 * k)) 1) := by
      rw [Optimization.multilinearExtension_apply, Optimization.multilinearExtension_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : Fin.last (2 * k) ∈ S
      · have hfilt : S.filter (fun j ↦ j.val < k) = S ∩ firstBlock k := by
          ext j; simp [firstBlock_def]
        rw [badExampleSetFn_eq_ite]
        simp only [hS, ↓reduceIte, hfilt]
      · have hb0 : Optimization.bernoulliSetDist (Function.update x (Fin.last (2 * k)) 1) S =
            0 := by
          rw [Optimization.bernoulliSetDist_eq_prod_ite]
          exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last (2 * k))) (by simp [hS])
        simp [hb0]
    rw [hcongr, Optimization.multilinearExtension_sub, Optimization.multilinearExtension_const,
      multilinearExtension_card_inter]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (ne_last_of_mem_firstBlock hi)]
  have hx0 : Optimization.multilinearExtension (badExampleSetFn k)
      (Function.update x (Fin.last (2 * k)) 0) = 1 - ∏ i ∈ firstBlock k, (1 - x i) := by
    have hcongr : Optimization.multilinearExtension (badExampleSetFn k)
        (Function.update x (Fin.last (2 * k)) 0) =
        Optimization.multilinearExtension
          (fun S ↦ (1 : ℝ) - if Disjoint (firstBlock k) S then 1 else 0)
          (Function.update x (Fin.last (2 * k)) 0) := by
      rw [Optimization.multilinearExtension_apply, Optimization.multilinearExtension_apply]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hS : Fin.last (2 * k) ∈ S
      · have hb0 : Optimization.bernoulliSetDist (Function.update x (Fin.last (2 * k)) 0) S =
            0 := by
          rw [Optimization.bernoulliSetDist_eq_prod_ite]
          exact Finset.prod_eq_zero (Finset.mem_univ (Fin.last (2 * k))) (by simp [hS])
        simp [hb0]
      · rw [badExampleSetFn_eq_ite]
        simp only [hS, ↓reduceIte]
        have hdisj : Disjoint (firstBlock k) S ↔
            ¬ (S.filter (fun j ↦ j.val < k)).Nonempty := by
          rw [Finset.disjoint_left]
          constructor
          · intro hd ⟨j, hj⟩
            rw [Finset.mem_filter] at hj
            exact hd (mem_firstBlock_iff.mpr hj.2) hj.1
          · intro hne j hj1 hjS
            exact hne ⟨j, Finset.mem_filter.mpr ⟨hjS, mem_firstBlock_iff.mp hj1⟩⟩
        by_cases hne : (S.filter (fun j ↦ j.val < k)).Nonempty
        · have hnd : ¬ Disjoint (firstBlock k) S := fun hd ↦ hdisj.mp hd hne
          simp [hne, hnd]
        · have hd : Disjoint (firstBlock k) S := hdisj.mpr hne
          simp [hne, hd]
    rw [hcongr, Optimization.multilinearExtension_sub, Optimization.multilinearExtension_const,
      multilinearExtension_disjoint_indicator]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (ne_last_of_mem_firstBlock hi)]
  rw [hx1, hx0]
  ring

/-- Expanded closed-form polynomial formula for `badExampleME k x`. -/
theorem badExampleME_eq_closedForm (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    badExampleME k x =
      (k : ℝ) + 1 -
        (1 - x (Fin.last (2 * k))) * (∏ i ∈ firstBlock k, (1 - x i)) -
        (1 - x (Fin.last (2 * k))) * ((k : ℝ) - ∑ i ∈ firstBlock k, x i) -
        (∑ i ∈ firstBlock k, x i) - x (Fin.last (2 * k)) := by
  rw [badExampleME_eq_compact]
  ring

/-- For `1 ≤ k`, `badExampleME k` is not monotone on `unitCube (2 * k + 1)`. -/
theorem not_monotoneOn_badExampleME {k : ℕ} (hk : 1 ≤ k) :
    ¬ MonotoneOn (badExampleME k) (unitCube (2 * k + 1)) := by
  intro hmono
  let x : Fin (2 * k + 1) → ℝ := fun i ↦ if i = Fin.last (2 * k) then 1 else 0
  have hx1 : x ≤ 1 := fun i ↦ by dsimp only [x]; split_ifs <;> norm_num
  have hx : x ∈ unitCube (2 * k + 1) :=
    mem_unitCube_iff.mpr ⟨fun i ↦ by dsimp only [x]; split_ifs <;> norm_num, hx1⟩
  have hle := hmono hx one_mem_unitCube hx1
  have hval_x : badExampleME k x = (k : ℝ) := by
    rw [badExampleME_eq_compact]
    have hsum : ∑ i ∈ firstBlock k, x i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp [x, ne_last_of_mem_firstBlock hi]
    rw [hsum]
    simp [x]
  have hval_one : badExampleME k 1 = 0 := by
    rw [badExampleME_eq_compact]
    simp [card_firstBlock]
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Closed-form coordinate partial derivatives `gradVec (badExampleME k) x i` across all three
coordinate blocks of `Fin (2 * k + 1)`. -/
theorem gradVec_badExampleME_apply (k : ℕ) (x : Fin (2 * k + 1) → ℝ) (i : Fin (2 * k + 1)) :
    gradVec (badExampleME k) x i =
      if i.val < k then
        (1 - x (Fin.last (2 * k))) * (∏ j ∈ (firstBlock k).erase i, (1 - x j)) -
          x (Fin.last (2 * k))
      else if i.val < 2 * k then 0
      else (∏ j ∈ firstBlock k, (1 - x j)) + (k : ℝ) - (∑ j ∈ firstBlock k, x j) - 1 := by
  rw [gradVec_apply, badExampleME_def, Optimization.fderiv_multilinearExtension_single,
    ← badExampleME_apply, ← badExampleME_apply, badExampleME_eq_compact, badExampleME_eq_compact]
  split_ifs with hi1 hi2
  · have hi_mem : i ∈ firstBlock k := mem_firstBlock_iff.mpr hi1
    have hil : Fin.last (2 * k) ≠ i := (ne_last_of_mem_firstBlock hi_mem).symm
    have hsum1 : ∑ j ∈ firstBlock k, Function.update x i 1 j =
        1 + ∑ j ∈ (firstBlock k).erase i, x j := by
      rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hsum0 : ∑ j ∈ firstBlock k, Function.update x i 0 j =
        ∑ j ∈ (firstBlock k).erase i, x j := by
      rw [← Finset.add_sum_erase _ _ hi_mem, Function.update_self, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hprod1 : ∏ j ∈ firstBlock k, (1 - Function.update x i 1 j) = 0 :=
      Finset.prod_eq_zero hi_mem (by simp)
    have hprod0 : ∏ j ∈ firstBlock k, (1 - Function.update x i 0 j) =
        ∏ j ∈ (firstBlock k).erase i, (1 - x j) := by
      rw [← Finset.mul_prod_erase _ _ hi_mem, Function.update_self, sub_zero, one_mul]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_of_ne hil, Function.update_of_ne hil, hsum1, hsum0, hprod1, hprod0]
    ring
  · have hi_not : i ∉ firstBlock k := by simp [hi1]
    have hil : Fin.last (2 * k) ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_last] at hv
      omega
    have hsum : ∀ c : ℝ, ∑ j ∈ firstBlock k, Function.update x i c j =
        ∑ j ∈ firstBlock k, x j := fun c ↦ by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := by rintro rfl; exact hi_not hj
      rw [Function.update_of_ne hji]
    have hprod : ∀ c : ℝ, ∏ j ∈ firstBlock k, (1 - Function.update x i c j) =
        ∏ j ∈ firstBlock k, (1 - x j) := fun c ↦ by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := by rintro rfl; exact hi_not hj
      rw [Function.update_of_ne hji]
    rw [Function.update_of_ne hil, Function.update_of_ne hil, hsum 1, hsum 0, hprod 1, hprod 0]
    ring
  · have hil : i = Fin.last (2 * k) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
    subst hil
    have hsum : ∀ c : ℝ, ∑ j ∈ firstBlock k, Function.update x (Fin.last (2 * k)) c j =
        ∑ j ∈ firstBlock k, x j := fun c ↦ by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (ne_last_of_mem_firstBlock hj)]
    have hprod : ∀ c : ℝ, ∏ j ∈ firstBlock k, (1 - Function.update x (Fin.last (2 * k)) c j) =
        ∏ j ∈ firstBlock k, (1 - x j) := fun c ↦ by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (ne_last_of_mem_firstBlock hj)]
    rw [Function.update_self, Function.update_self, hsum 1, hsum 0, hprod 1, hprod 0]
    ring

/-- Partial derivative of `badExampleME k` at coordinate `i` in the first block (`i.val < k`). -/
theorem gradVec_badExampleME_of_lt {k : ℕ} (x : Fin (2 * k + 1) → ℝ) {i : Fin (2 * k + 1)}
    (hi : i.val < k) :
    gradVec (badExampleME k) x i =
      (1 - x (Fin.last (2 * k))) * (∏ j ∈ (firstBlock k).erase i, (1 - x j)) -
        x (Fin.last (2 * k)) := by
  rw [gradVec_badExampleME_apply]
  simp only [hi, ↓reduceIte]

/-- Partial derivative of `badExampleME k` at coordinate `i` in the middle block
(`k ≤ i.val` and `i.val < 2 * k`). -/
theorem gradVec_badExampleME_of_mid {k : ℕ} (x : Fin (2 * k + 1) → ℝ) {i : Fin (2 * k + 1)}
    (hi₁ : k ≤ i.val) (hi₂ : i.val < 2 * k) :
    gradVec (badExampleME k) x i = 0 := by
  have hnot : ¬ i.val < k := not_lt.mpr hi₁
  rw [gradVec_badExampleME_apply]
  simp only [hnot, hi₂, ↓reduceIte]

/-- Partial derivative of `badExampleME k` at the last coordinate `Fin.last (2 * k)`. -/
theorem gradVec_badExampleME_last (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    gradVec (badExampleME k) x (Fin.last (2 * k)) =
      (∏ j ∈ firstBlock k, (1 - x j)) + (k : ℝ) - (∑ j ∈ firstBlock k, x j) - 1 := by
  rw [gradVec_badExampleME_apply]
  split_ifs with h1 h2
  · simp only [Fin.val_last] at h1; omega
  · simp only [Fin.val_last] at h2; omega
  · rfl

/-! ### Unit-cube stationarity characterization and ratio optimization -/

/-- Binary indicator vector `1_{∇F(x) ≥ 0} ∈ {0, 1}^n` whose `i`-th entry is `1` when
`0 ≤ gradVec F x i` and `0` otherwise. -/
noncomputable def posGradIndicator {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 ≤ gradVec F x i then 1 else 0

/-- Unfolding equation for `posGradIndicator`. -/
theorem posGradIndicator_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    posGradIndicator F x = fun i ↦ if 0 ≤ gradVec F x i then 1 else 0 := by rfl

/-- Coordinate evaluation of `posGradIndicator`. -/
@[simp]
theorem posGradIndicator_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    posGradIndicator F x i = if 0 ≤ gradVec F x i then 1 else 0 := by rfl

/-- `posGradIndicator F x` always belongs to `unitCube n`. -/
theorem posGradIndicator_mem_unitCube {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    posGradIndicator F x ∈ unitCube n := by
  rw [mem_unitCube_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (simp only [posGradIndicator_apply]; split_ifs <;> norm_num)

/-- Over `z ∈ unitCube n`, the linear form `⟨∇F(x), z - x⟩` attains its maximum at
`z = posGradIndicator F x`. -/
theorem max_dotProduct_unitCube_eq_posGradIndicator {n : ℕ} (F : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    IsGreatest ((fun z ↦ dotProduct (gradVec F x) (z - x)) '' unitCube n)
      (dotProduct (gradVec F x) (posGradIndicator F x - x)) := by
  refine ⟨⟨posGradIndicator F x, posGradIndicator_mem_unitCube F x, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hz0, hz1⟩ := mem_unitCube_iff.mp hz
  simp only [dotProduct, Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hzi0 : 0 ≤ z i := hz0 i
  have hzi1 : z i ≤ 1 := hz1 i
  rw [posGradIndicator_apply]
  split_ifs with hg
  · exact mul_le_mul_of_nonneg_left (by linarith) hg
  · have hg' : gradVec F x i ≤ 0 := le_of_not_ge hg
    exact mul_le_mul_of_nonpos_left (by linarith) hg'

/-- First-order stationarity of `x ∈ unitCube n` on `unitCube n` is equivalent to the single
inequality `⟨∇F(x), posGradIndicator F x - x⟩ ≤ 0`. -/
theorem isStationaryPoint_unitCube_iff_posGradIndicator {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ unitCube n) :
    IsStationaryPoint (unitCube n) F x ↔
      dotProduct (gradVec F x) (posGradIndicator F x - x) ≤ 0 := by
  rw [isStationaryPoint_iff]
  constructor
  · intro h
    exact h.2 (posGradIndicator F x) (posGradIndicator_mem_unitCube F x)
  · intro h
    refine ⟨hx, fun z hz ↦ ?_⟩
    exact ((max_dotProduct_unitCube_eq_posGradIndicator F x).2 ⟨z, hz, rfl⟩).trans h

/-- Equivalence of the feasible constraint sets of the unit-cube stationary ratio minimization
problems. -/
theorem stationaryRatioFeasible_unitCube_iff {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} :
    (IsStationaryPoint (unitCube n) F x ∧ y ∈ unitCube n) ↔
      (dotProduct (gradVec F x) (posGradIndicator F x - x) ≤ 0 ∧
        x ∈ unitCube n ∧ y ∈ unitCube n) := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(isStationaryPoint_unitCube_iff_posGradIndicator hx.mem).mp hx, hx.mem, hy⟩
  · rintro ⟨hdot, hx, hy⟩
    exact ⟨(isStationaryPoint_unitCube_iff_posGradIndicator hx).mpr hdot, hy⟩

/-- For a stationary point `x ∈ unitCube n` with `0 < F x` and a feasible point `y ∈ unitCube n`
with `0 < F y`, `(x, y)` globally minimizes the ratio `F x' / F y'` over stationary `x'` and
positive-value feasible `y'` if and only if `x` minimizes `F` over the unit-cube stationary set
and `y` maximizes `F` over `unitCube n`. -/
theorem isMinOn_stationary_ratio_unitCube_iff {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    {x y : Fin n → ℝ} (hx_cube : x ∈ unitCube n)
    (hdot : dotProduct (gradVec F x) (posGradIndicator F x - x) ≤ 0)
    (hy_cube : y ∈ unitCube n) (hx_pos : 0 < F x) (hy_pos : 0 < F y) :
    IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ F p.1 / F p.2)
        {p | IsStationaryPoint (unitCube n) F p.1 ∧ p.2 ∈ unitCube n ∧ 0 < F p.2} (x, y) ↔
      IsMinOn F {z ∈ unitCube n | dotProduct (gradVec F z) (posGradIndicator F z - z) ≤ 0} x ∧
        IsMaxOn F (unitCube n) y := by
  simp only [isMinOn_iff, isMaxOn_iff, Set.mem_ofPred_eq, Prod.forall]
  constructor
  · intro hmin
    refine ⟨fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · have hx'_stat : IsStationaryPoint (unitCube n) F x' :=
        (isStationaryPoint_unitCube_iff_posGradIndicator hx'.1).mpr hx'.2
      have hle : F x / F y ≤ F x' / F y := hmin x' y ⟨hx'_stat, hy_cube, hy_pos⟩
      exact (div_le_div_iff_of_pos_right hy_pos).mp hle
    · rcases le_or_gt (F y') 0 with hy'_nonpos | hy'_pos
      · exact hy'_nonpos.trans hy_pos.le
      · have hx_stat : IsStationaryPoint (unitCube n) F x :=
          (isStationaryPoint_unitCube_iff_posGradIndicator hx_cube).mpr hdot
        have hle : F x / F y ≤ F x / F y' := hmin x y' ⟨hx_stat, hy', hy'_pos⟩
        rw [div_le_div_iff₀ hy_pos hy'_pos] at hle
        exact le_of_mul_le_mul_left hle hx_pos
  · rintro ⟨hmin_x, hmax_y⟩ x' y' ⟨hx'_stat, hy'_cube, hy'_pos⟩
    have hx'_mem : x' ∈ unitCube n ∧
        dotProduct (gradVec F x') (posGradIndicator F x' - x') ≤ 0 :=
      ⟨hx'_stat.mem, (isStationaryPoint_unitCube_iff_posGradIndicator hx'_stat.mem).mp hx'_stat⟩
    have hFx : F x ≤ F x' := hmin_x x' hx'_mem
    have hFy : F y' ≤ F y := hmax_y y' hy'_cube
    calc
      F x / F y ≤ F x / F y' := div_le_div_of_nonneg_left hx_pos.le hy'_pos hFy
      _ ≤ F x' / F y' := div_le_div_of_nonneg_right hFx hy'_pos.le

private lemma prod_le_one_of_nonneg_of_le_one {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg0 : ∀ a ∈ s, 0 ≤ g a) (hg1 : ∀ a ∈ s, g a ≤ 1) :
    ∏ a ∈ s, g a ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := hg0 a (Finset.mem_insert_self a s)
    have ha1 := hg1 a (Finset.mem_insert_self a s)
    have hs1 := ih (fun b hb ↦ hg0 b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hg1 b (Finset.mem_insert_of_mem hb))
    have hs0 := Finset.prod_nonneg fun b hb ↦ hg0 b (Finset.mem_insert_of_mem hb)
    nlinarith

/-- For `1 ≤ k`, every stationary point of `badExampleME k` on `unitCube (2 * k + 1)` has
strictly positive objective value. -/
theorem badExampleME_pos_of_isStationaryPoint {k : ℕ} (hk : 1 ≤ k)
    {x : Fin (2 * k + 1) → ℝ}
    (hx : IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) x) :
    0 < badExampleME k x := by
  obtain ⟨hx0_pi, hx1_pi⟩ := mem_unitCube_iff.mp hx.mem
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ hx0_pi j
  have hx1 : ∀ j, x j ≤ 1 := fun j ↦ hx1_pi j
  have hnonneg : 0 ≤ badExampleME k x := badExampleME_nonneg k hx.mem
  by_contra hnot_pos
  have hzero : badExampleME k x = 0 := le_antisymm (not_lt.mp hnot_pos) hnonneg
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  let last : Fin (2 * k + 1) := Fin.last (2 * k)
  have hi₀_lt : i₀.val < k := by simp [i₀]; omega
  have hi₀_mem : i₀ ∈ firstBlock k := mem_firstBlock_iff.mpr hi₀_lt
  set A : ℝ := (k : ℝ) - ∑ i ∈ firstBlock k, x i
  set B : ℝ := 1 - ∏ i ∈ firstBlock k, (1 - x i)
  have hsum_le : ∑ i ∈ firstBlock k, x i ≤ (k : ℝ) := by
    calc
      ∑ i ∈ firstBlock k, x i ≤ ∑ _i ∈ firstBlock k, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hx1 i
      _ = (k : ℝ) := by simp [card_firstBlock]
  have hA_nonneg : 0 ≤ A := sub_nonneg.mpr hsum_le
  have hprod_le : ∏ i ∈ firstBlock k, (1 - x i) ≤ 1 :=
    prod_le_one_of_nonneg_of_le_one _ _ (fun i _ ↦ sub_nonneg.mpr (hx1 i))
      (fun i _ ↦ sub_le_self 1 (hx0 i))
  have hB_nonneg : 0 ≤ B := sub_nonneg.mpr hprod_le
  have hzl0 : 0 ≤ x last := hx0 last
  have hzl1 : 0 ≤ 1 - x last := sub_nonneg.mpr (hx1 last)
  have hcomp : x last * A + (1 - x last) * B = 0 := by
    rw [← hzero, badExampleME_eq_compact]
  have htermA : x last * A = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hzl1 hB_nonneg]) (mul_nonneg hzl0 hA_nonneg)
  have htermB : (1 - x last) * B = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hzl0 hA_nonneg]) (mul_nonneg hzl1 hB_nonneg)
  have hB_zero_imp : B = 0 → x i₀ = 0 ∧ ∏ j ∈ (firstBlock k).erase i₀, (1 - x j) = 1 := by
    intro hB0
    have hp1 : ∏ i ∈ firstBlock k, (1 - x i) = 1 := by linarith
    rw [← Finset.mul_prod_erase _ _ hi₀_mem] at hp1
    set P' : ℝ := ∏ j ∈ (firstBlock k).erase i₀, (1 - x j)
    have hP'_nonneg : 0 ≤ P' :=
      Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hx1 j)
    have hP'_le : P' ≤ 1 :=
      prod_le_one_of_nonneg_of_le_one _ _ (fun j _ ↦ sub_nonneg.mpr (hx1 j))
        (fun j _ ↦ sub_le_self 1 (hx0 j))
    have h1x_le : 1 - x i₀ ≤ 1 := sub_le_self 1 (hx0 i₀)
    have h1x_nonneg : 0 ≤ 1 - x i₀ := sub_nonneg.mpr (hx1 i₀)
    exact ⟨by nlinarith, by nlinarith⟩
  have hA_zero_imp : A = 0 → x i₀ = 1 := by
    intro hA0
    have hs : ∑ i ∈ firstBlock k, x i = (k : ℝ) := by linarith
    rw [← Finset.add_sum_erase _ _ hi₀_mem] at hs
    have herase_le : ∑ j ∈ (firstBlock k).erase i₀, x j ≤ (k : ℝ) - 1 := by
      calc
        ∑ j ∈ (firstBlock k).erase i₀, x j ≤ ∑ _j ∈ (firstBlock k).erase i₀, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hx1 j
        _ = (((firstBlock k).erase i₀).card : ℝ) := by simp
        _ = (k : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hi₀_mem, card_firstBlock, Nat.cast_sub hk, Nat.cast_one]
    linarith [hx1 i₀]
  rcases eq_or_lt_of_le hzl0 with hlast0 | hlast_pos
  · have hB0 : B = 0 := by rw [← hlast0] at htermB; linarith
    obtain ⟨hxi₀, hP'⟩ := hB_zero_imp hB0
    have hgrad : gradVec (badExampleME k) x i₀ = 1 := by
      rw [gradVec_badExampleME_of_lt x hi₀_lt]
      change (1 - x last) * (∏ j ∈ (firstBlock k).erase i₀, (1 - x j)) - x last = 1
      rw [← hlast0, hP']
      ring
    let y : Fin (2 * k + 1) → ℝ := Function.update x i₀ 1
    have hy : y ∈ unitCube (2 * k + 1) := by
      rw [mem_unitCube_iff]
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hji : j = i₀
        · subst hji; simp [y]
        · simpa [y, hji] using hx0 j
      · by_cases hji : j = i₀
        · subst hji; simp [y]
        · simpa [y, hji] using hx1 j
    have hyx : y - x = Pi.single i₀ 1 := by
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [y, hxi₀]
      · simp [y, hji]
    have hstat := hx.dotProduct_le_zero hy
    rw [hyx, dotProduct_single, mul_one, hgrad] at hstat
    linarith
  · rcases eq_or_lt_of_le (hx1 last) with hlast1 | hlast_lt1
    · have hA0 : A = 0 := by rw [hlast1] at htermA; linarith
      have hxi₀ : x i₀ = 1 := hA_zero_imp hA0
      have hgrad : gradVec (badExampleME k) x i₀ = -1 := by
        rw [gradVec_badExampleME_of_lt x hi₀_lt]
        change (1 - x last) * (∏ j ∈ (firstBlock k).erase i₀, (1 - x j)) - x last = -1
        rw [hlast1]
        ring
      let y : Fin (2 * k + 1) → ℝ := Function.update x i₀ 0
      have hy : y ∈ unitCube (2 * k + 1) := by
        rw [mem_unitCube_iff]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · by_cases hji : j = i₀
          · subst hji; simp [y]
          · simpa [y, hji] using hx0 j
        · by_cases hji : j = i₀
          · subst hji; simp [y]
          · simpa [y, hji] using hx1 j
      have hyx : y - x = Pi.single i₀ (-1) := by
        ext j
        by_cases hji : j = i₀
        · subst hji; simp [y, hxi₀]
        · simp [y, hji]
      have hstat := hx.dotProduct_le_zero hy
      rw [hyx, dotProduct_single, hgrad] at hstat
      linarith
    · have hA0 : A = 0 := (mul_eq_zero.mp htermA).resolve_left hlast_pos.ne'
      have hB0 : B = 0 := (mul_eq_zero.mp htermB).resolve_left (sub_pos.mpr hlast_lt1).ne'
      have h0 := (hB_zero_imp hB0).1
      have h1 := hA_zero_imp hA0
      linarith

/-- For `1 ≤ k`, a stationary point `x` of `badExampleME k` on `unitCube (2 * k + 1)` and a
positive-value feasible point `y ∈ unitCube (2 * k + 1)` attain the global minimum of
`badExampleME k x' / badExampleME k y'` if and only if `x` minimizes `badExampleME k` over
`{z ∈ unitCube (2 * k + 1) | ⟨∇F(z), posGradIndicator F z - z⟩ ≤ 0}` and `y` maximizes
`badExampleME k` on `unitCube (2 * k + 1)`. -/
theorem isMinOn_badExampleME_ratio_iff {k : ℕ} (hk : 1 ≤ k)
    {x y : Fin (2 * k + 1) → ℝ}
    (hx : IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) x)
    (hy : y ∈ unitCube (2 * k + 1)) (hy_pos : 0 < badExampleME k y) :
    IsMinOn
        (fun p : (Fin (2 * k + 1) → ℝ) × (Fin (2 * k + 1) → ℝ) ↦
          badExampleME k p.1 / badExampleME k p.2)
        {p | IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) p.1 ∧
          p.2 ∈ unitCube (2 * k + 1) ∧ 0 < badExampleME k p.2} (x, y) ↔
      IsMinOn (badExampleME k)
          {z ∈ unitCube (2 * k + 1) |
            dotProduct (gradVec (badExampleME k) z)
              (posGradIndicator (badExampleME k) z - z) ≤ 0} x ∧
        IsMaxOn (badExampleME k) (unitCube (2 * k + 1)) y :=
  isMinOn_stationary_ratio_unitCube_iff hx.mem
    ((isStationaryPoint_unitCube_iff_posGradIndicator hx.mem).mp hx)
    hy (badExampleME_pos_of_isStationaryPoint hk hx) hy_pos

/-! ### Explicit bad stationary point, optimal solution, and `1 / k` ratio -/

/-- Explicit boundary stationary point `(1, …, 1, 0) ∈ [0, 1]^{2k+1}` of `badExampleME k`. -/
def badStationaryPoint (k : ℕ) : Fin (2 * k + 1) → ℝ :=
  fun i ↦ if i = Fin.last (2 * k) then 0 else 1

/-- Unfolding equation for `badStationaryPoint`. -/
theorem badStationaryPoint_def (k : ℕ) :
    badStationaryPoint k = fun i ↦ if i = Fin.last (2 * k) then 0 else 1 := by rfl

/-- Coordinate evaluation of `badStationaryPoint k`. -/
@[simp]
theorem badStationaryPoint_apply (k : ℕ) (i : Fin (2 * k + 1)) :
    badStationaryPoint k i = if i = Fin.last (2 * k) then 0 else 1 := by rfl

/-- `badStationaryPoint k` belongs to `unitCube (2 * k + 1)`. -/
theorem badStationaryPoint_mem_unitCube (k : ℕ) :
    badStationaryPoint k ∈ unitCube (2 * k + 1) := by
  rw [mem_unitCube_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (simp only [badStationaryPoint_apply]; split_ifs <;> norm_num)

/-- Explicit optimal stationary point `(0, …, 0, 1) ∈ [0, 1]^{2k+1}` of `badExampleME k`. -/
def optStationaryPoint (k : ℕ) : Fin (2 * k + 1) → ℝ :=
  fun i ↦ if i = Fin.last (2 * k) then 1 else 0

/-- Unfolding equation for `optStationaryPoint`. -/
theorem optStationaryPoint_def (k : ℕ) :
    optStationaryPoint k = fun i ↦ if i = Fin.last (2 * k) then 1 else 0 := by rfl

/-- Coordinate evaluation of `optStationaryPoint k`. -/
@[simp]
theorem optStationaryPoint_apply (k : ℕ) (i : Fin (2 * k + 1)) :
    optStationaryPoint k i = if i = Fin.last (2 * k) then 1 else 0 := by rfl

/-- `optStationaryPoint k` belongs to `unitCube (2 * k + 1)`. -/
theorem optStationaryPoint_mem_unitCube (k : ℕ) :
    optStationaryPoint k ∈ unitCube (2 * k + 1) := by
  rw [mem_unitCube_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (simp only [optStationaryPoint_apply]; split_ifs <;> norm_num)

/-- For `2 ≤ k` and `i ≠ Fin.last (2 * k)`, the partial derivative of `badExampleME k` at
`badStationaryPoint k` in direction `i` vanishes. -/
theorem gradVec_badStationaryPoint_of_ne_last {k : ℕ} (hk : 2 ≤ k)
    {i : Fin (2 * k + 1)} (hi : i ≠ Fin.last (2 * k)) :
    gradVec (badExampleME k) (badStationaryPoint k) i = 0 := by
  have hi_lt2k : i.val < 2 * k := by
    have hlt := i.isLt
    have hval : i.val ≠ 2 * k := fun hv ↦ hi (Fin.ext hv)
    omega
  by_cases hi1 : i.val < k
  · rw [gradVec_badExampleME_of_lt _ hi1]
    let j₀ : Fin (2 * k + 1) := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₀_lt : j₀.val < k := by dsimp only [j₀]; split_ifs <;> simp <;> omega
    have hj₀_ne : j₀ ≠ i := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [j₀] at hv
      split_ifs at hv with h0 <;> simp at hv <;> omega
    have hj₀_mem : j₀ ∈ (firstBlock k).erase i :=
      Finset.mem_erase.mpr ⟨hj₀_ne, mem_firstBlock_iff.mpr hj₀_lt⟩
    have hj₀_ne_last : j₀ ≠ Fin.last (2 * k) :=
      ne_last_of_mem_firstBlock (mem_firstBlock_iff.mpr hj₀_lt)
    have hprod : ∏ j ∈ (firstBlock k).erase i, (1 - badStationaryPoint k j) = 0 :=
      Finset.prod_eq_zero hj₀_mem (by simp [hj₀_ne_last])
    rw [hprod]
    simp
  · exact gradVec_badExampleME_of_mid _ (not_lt.mp hi1) hi_lt2k

/-- At `k = 1`, the partial derivative of `badExampleME 1` at `badStationaryPoint 1` in
coordinate `0` equals `1 ≠ 0` (empty erase product), illustrating the `k = 1` exception to the
statement `∂F(x)/∂x_i = 0` for `i < 2 * k`. -/
theorem gradVec_badStationaryPoint_one_zero :
    gradVec (badExampleME 1) (badStationaryPoint 1) 0 = 1 := by
  rw [gradVec_badExampleME_of_lt _ (by decide : (0 : Fin 3).val < 1)]
  have herase : (firstBlock 1).erase 0 = ∅ := by
    ext j
    fin_cases j <;> simp [firstBlock_def]
  rw [herase, Finset.prod_empty]
  simp [badStationaryPoint_apply]

/-- For `1 ≤ k`, the partial derivative of `badExampleME k` at `badStationaryPoint k` at the last
coordinate equals `-1`. -/
theorem gradVec_badStationaryPoint_last {k : ℕ} (hk : 1 ≤ k) :
    gradVec (badExampleME k) (badStationaryPoint k) (Fin.last (2 * k)) = -1 := by
  rw [gradVec_badExampleME_last]
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  have hi₀_mem : i₀ ∈ firstBlock k := mem_firstBlock_iff.mpr (by simp [i₀]; omega)
  have hi₀_ne : i₀ ≠ Fin.last (2 * k) := ne_last_of_mem_firstBlock hi₀_mem
  have hprod : ∏ j ∈ firstBlock k, (1 - badStationaryPoint k j) = 0 :=
    Finset.prod_eq_zero hi₀_mem (by simp [hi₀_ne])
  have hsum : ∑ j ∈ firstBlock k, badStationaryPoint k j = (k : ℝ) := by
    have h1 : ∀ j ∈ firstBlock k, badStationaryPoint k j = 1 := fun j hj ↦ by
      simp [ne_last_of_mem_firstBlock hj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_firstBlock, nsmul_eq_mul, mul_one]
  rw [hprod, hsum]
  ring

/-- For `1 ≤ k`, the maximum directional ascent inner product of `badExampleME k` on
`unitCube (2 * k + 1)` at `badStationaryPoint k` equals `0`. -/
theorem dotProduct_gradVec_badStationaryPoint {k : ℕ} (hk : 1 ≤ k) :
    dotProduct (gradVec (badExampleME k) (badStationaryPoint k))
      (posGradIndicator (badExampleME k) (badStationaryPoint k) - badStationaryPoint k) = 0 := by
  have hind : posGradIndicator (badExampleME k) (badStationaryPoint k) =
      badStationaryPoint k := by
    ext i
    rw [posGradIndicator_apply]
    by_cases hil : i = Fin.last (2 * k)
    · subst hil
      rw [gradVec_badStationaryPoint_last hk]
      norm_num
    · have hg_nonneg : 0 ≤ gradVec (badExampleME k) (badStationaryPoint k) i := by
        have hi_lt2k : i.val < 2 * k := by
          have hlt := i.isLt
          have hval : i.val ≠ 2 * k := fun hv ↦ hil (Fin.ext hv)
          omega
        by_cases hi1 : i.val < k
        · rw [gradVec_badExampleME_of_lt _ hi1]
          simp only [badStationaryPoint_apply, ↓reduceIte, sub_zero, one_mul]
          exact Finset.prod_nonneg fun j _ ↦ by split_ifs <;> norm_num
        · rw [gradVec_badExampleME_of_mid _ (not_lt.mp hi1) hi_lt2k]
      rw [badStationaryPoint_apply]
      simp only [hg_nonneg, hil, ↓reduceIte]
  rw [hind, sub_self, dotProduct_zero]

/-- For `1 ≤ k`, `badStationaryPoint k` is a first-order stationary point of `badExampleME k` on
`unitCube (2 * k + 1)`. -/
theorem isStationaryPoint_badStationaryPoint {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) (badStationaryPoint k) :=
  (isStationaryPoint_unitCube_iff_posGradIndicator (badStationaryPoint_mem_unitCube k)).mpr
    (dotProduct_gradVec_badStationaryPoint hk).le

/-- Partial derivative of `badExampleME k` at `optStationaryPoint k` for `i.val < k` is `-1`. -/
theorem gradVec_optStationaryPoint_of_lt {k : ℕ} {i : Fin (2 * k + 1)} (hi : i.val < k) :
    gradVec (badExampleME k) (optStationaryPoint k) i = -1 := by
  rw [gradVec_badExampleME_of_lt _ hi]
  simp

/-- Partial derivative of `badExampleME k` at `optStationaryPoint k` for `k ≤ i.val < 2 * k`
is `0`. -/
theorem gradVec_optStationaryPoint_of_mid {k : ℕ} {i : Fin (2 * k + 1)}
    (hi₁ : k ≤ i.val) (hi₂ : i.val < 2 * k) :
    gradVec (badExampleME k) (optStationaryPoint k) i = 0 :=
  gradVec_badExampleME_of_mid _ hi₁ hi₂

/-- Partial derivative of `badExampleME k` at `optStationaryPoint k` at `Fin.last (2 * k)`
is `k`. -/
theorem gradVec_optStationaryPoint_last (k : ℕ) :
    gradVec (badExampleME k) (optStationaryPoint k) (Fin.last (2 * k)) = (k : ℝ) := by
  rw [gradVec_badExampleME_last]
  have hprod : ∏ j ∈ firstBlock k, (1 - optStationaryPoint k j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp [ne_last_of_mem_firstBlock hj]
  have hsum : ∑ j ∈ firstBlock k, optStationaryPoint k j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp [ne_last_of_mem_firstBlock hj]
  rw [hprod, hsum]
  ring

/-- The maximum directional ascent inner product of `badExampleME k` on `unitCube (2 * k + 1)` at
`optStationaryPoint k` equals `0`. -/
theorem dotProduct_gradVec_optStationaryPoint (k : ℕ) :
    dotProduct (gradVec (badExampleME k) (optStationaryPoint k))
      (posGradIndicator (badExampleME k) (optStationaryPoint k) - optStationaryPoint k) = 0 := by
  simp only [dotProduct, Pi.sub_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [posGradIndicator_apply]
  by_cases hi1 : i.val < k
  · have hil : i ≠ Fin.last (2 * k) :=
      ne_last_of_mem_firstBlock (mem_firstBlock_iff.mpr hi1)
    rw [gradVec_optStationaryPoint_of_lt hi1, optStationaryPoint_apply]
    simp only [hil, ↓reduceIte]
    norm_num
  · by_cases hi2 : i.val < 2 * k
    · rw [gradVec_optStationaryPoint_of_mid (not_lt.mp hi1) hi2]
      ring
    · have hil : i = Fin.last (2 * k) := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      subst hil
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [gradVec_optStationaryPoint_last, optStationaryPoint_apply]
      simp only [hk0, ↓reduceIte]
      ring

/-- For `1 ≤ k`, `badExampleME k` evaluates to `1` at `badStationaryPoint k`. -/
theorem badExampleME_badStationaryPoint {k : ℕ} (hk : 1 ≤ k) :
    badExampleME k (badStationaryPoint k) = 1 := by
  rw [badExampleME_eq_compact]
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  have hi₀_mem : i₀ ∈ firstBlock k := mem_firstBlock_iff.mpr (by simp [i₀]; omega)
  have hi₀_ne : i₀ ≠ Fin.last (2 * k) := ne_last_of_mem_firstBlock hi₀_mem
  have hprod : ∏ i ∈ firstBlock k, (1 - badStationaryPoint k i) = 0 :=
    Finset.prod_eq_zero hi₀_mem (by simp [hi₀_ne])
  rw [hprod]
  simp

/-- `badExampleME k` evaluates to `k` at `optStationaryPoint k`. -/
theorem badExampleME_optStationaryPoint (k : ℕ) :
    badExampleME k (optStationaryPoint k) = (k : ℝ) := by
  rw [badExampleME_eq_compact]
  have hsum : ∑ i ∈ firstBlock k, optStationaryPoint k i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [ne_last_of_mem_firstBlock hi]
  rw [hsum]
  simp

/-- For `1 ≤ k`, `optStationaryPoint k` is a global maximizer of `badExampleME k` over
`unitCube (2 * k + 1)`. -/
theorem isMaxOn_optStationaryPoint {k : ℕ} (hk : 1 ≤ k) :
    IsMaxOn (badExampleME k) (unitCube (2 * k + 1)) (optStationaryPoint k) := by
  rw [isMaxOn_iff]
  intro z hz
  obtain ⟨hz0, hz1⟩ := mem_unitCube_iff.mp hz
  rw [badExampleME_optStationaryPoint, badExampleME_eq_compact]
  have hsum_nonneg : 0 ≤ ∑ i ∈ firstBlock k, z i :=
    Finset.sum_nonneg fun i _ ↦ hz0 i
  have hprod_nonneg : 0 ≤ ∏ i ∈ firstBlock k, (1 - z i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hz1 i)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ht0 : 0 ≤ z (Fin.last (2 * k)) := hz0 (Fin.last (2 * k))
  have ht1 : 0 ≤ 1 - z (Fin.last (2 * k)) := sub_nonneg.mpr (hz1 (Fin.last (2 * k)))
  nlinarith

/-- For `1 ≤ k`, `optStationaryPoint k` is a first-order stationary point of `badExampleME k` on
`unitCube (2 * k + 1)`. -/
theorem isStationaryPoint_optStationaryPoint {k : ℕ} (hk : 1 ≤ k) :
    IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) (optStationaryPoint k) :=
  IsMaxOn.isStationaryPoint (isMaxOn_optStationaryPoint hk) convex_unitCube
    (optStationaryPoint_mem_unitCube k) (differentiable_badExampleME k (optStationaryPoint k))

/-- For `1 ≤ k`, `badStationaryPoint k` attains coordinate value `1` on `Fin (2 * k + 1)`. -/
theorem badStationaryPoint_max_coord {k : ℕ} (hk : 1 ≤ k) :
    ∃ i : Fin (2 * k + 1), badStationaryPoint k i = 1 := by
  let i₀ : Fin (2 * k + 1) := ⟨0, by omega⟩
  have hne : i₀ ≠ Fin.last (2 * k) :=
    ne_last_of_mem_firstBlock (mem_firstBlock_iff.mpr (by simp [i₀]; omega))
  refine ⟨i₀, ?_⟩
  rw [badStationaryPoint_apply]
  simp only [hne, ↓reduceIte]

/-- `badStationaryPoint k` lies on the topological boundary `frontier (unitCube (2 * k + 1))`. -/
theorem badStationaryPoint_mem_frontier (k : ℕ) :
    badStationaryPoint k ∈ frontier (unitCube (2 * k + 1)) := by
  refine ⟨subset_closure (badStationaryPoint_mem_unitCube k), ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  let y : Fin (2 * k + 1) → ℝ :=
    Function.update (badStationaryPoint k) (Fin.last (2 * k)) (-(ε / 2))
  have hdist : dist y (badStationaryPoint k) < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    by_cases hil : i = Fin.last (2 * k)
    · subst hil
      simp only [y, Function.update_self, badStationaryPoint_apply, ↓reduceIte, Real.dist_eq,
        sub_zero, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    · simp [y, hil, hε]
  have hy_mem : y ∈ unitCube (2 * k + 1) := hball hdist
  obtain ⟨hy0, _⟩ := mem_unitCube_iff.mp hy_mem
  have hy_nonneg : 0 ≤ y (Fin.last (2 * k)) := hy0 (Fin.last (2 * k))
  simp only [y, Function.update_self] at hy_nonneg
  linarith

/-- For `1 ≤ k`, the ratio between `badExampleME k` at `badStationaryPoint k` and at the global
maximizer `optStationaryPoint k` equals `1 / k`. -/
theorem badExampleME_stationary_ratio {k : ℕ} (hk : 1 ≤ k) :
    badExampleME k (badStationaryPoint k) / badExampleME k (optStationaryPoint k) =
      1 / (k : ℝ) := by
  rw [badExampleME_badStationaryPoint hk, badExampleME_optStationaryPoint]

/-- For `1 ≤ k`, the infimum stationary-to-optimal value ratio of `badExampleME k` on
`unitCube (2 * k + 1)` is bounded below by `0` and bounded above by `1 / k`. -/
theorem sInf_badExampleME_stationary_ratio_le {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ sInf ((fun x ↦ badExampleME k x / badExampleME k (optStationaryPoint k)) ''
        {x | IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) x}) ∧
      sInf ((fun x ↦ badExampleME k x / badExampleME k (optStationaryPoint k)) ''
        {x | IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) x}) ≤ 1 / (k : ℝ) := by
  set S : Set ℝ := (fun x ↦ badExampleME k x / badExampleME k (optStationaryPoint k)) ''
    {x | IsStationaryPoint (unitCube (2 * k + 1)) (badExampleME k) x}
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hmem : 1 / (k : ℝ) ∈ S :=
    ⟨badStationaryPoint k, isStationaryPoint_badStationaryPoint hk,
      badExampleME_stationary_ratio hk⟩
  have hlb : ∀ r ∈ S, 0 ≤ r := by
    rintro _ ⟨x, hx, rfl⟩
    rw [badExampleME_optStationaryPoint]
    exact div_nonneg (badExampleME_nonneg k hx.mem) hk_pos.le
  exact ⟨le_csInf ⟨1 / (k : ℝ), hmem⟩ hlb, csInf_le ⟨0, hlb⟩ hmem⟩

/-! ### Arbitrarily bad stationary approximation ratio (zero worst-case guarantee) -/

/-- As `k → ∞`, the stationary-to-optimal value ratio
`badExampleME (k + 1) (badStationaryPoint (k + 1)) /
badExampleME (k + 1) (optStationaryPoint (k + 1))` converges to `0`. -/
theorem tendsto_badExampleME_stationary_ratio :
    Filter.Tendsto
      (fun k : ℕ ↦
        badExampleME (k + 1) (badStationaryPoint (k + 1)) /
          badExampleME (k + 1) (optStationaryPoint (k + 1)))
      Filter.atTop (nhds 0) := by
  have heq : (fun k : ℕ ↦
      badExampleME (k + 1) (badStationaryPoint (k + 1)) /
        badExampleME (k + 1) (optStationaryPoint (k + 1))) =
      fun k : ℕ ↦ 1 / ((k : ℝ) + 1) := by
    ext k
    rw [badExampleME_stationary_ratio (Nat.succ_pos k)]
    push_cast
    rfl
  rw [heq]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- No positive constant approximation ratio `ρ > 0` can hold for all first-order stationary
points of smooth (`ContDiff ℝ (⊤ : WithTop ℕ∞)`) nonnegative non-monotone continuous
DR-submodular functions over down-closed convex domains. -/
theorem not_exists_pos_stationary_approx_ratio :
    ¬ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (n : ℕ) (P : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (x xStar : Fin n → ℝ),
        IsDownClosedConvexDomain P →
        ContDiff ℝ (⊤ : WithTop ℕ∞) F →
        (∀ z ∈ unitCube n, 0 ≤ F z) →
        Optimization.IsDRSubmodularOn (unitCube n) F →
        ¬ MonotoneOn F (unitCube n) →
        IsStationaryPoint P F x →
        xStar ∈ P →
        IsMaxOn F P xStar →
        ρ * F xStar ≤ F x := by
  rintro ⟨ρ, hρ, hall⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / ρ)
  have hk_pos : 0 < (k : ℝ) := lt_trans (one_div_pos.mpr hρ) hk_gt
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
  have hle := hall (2 * k + 1) (unitCube (2 * k + 1)) (badExampleME k)
    (badStationaryPoint k) (optStationaryPoint k)
    (isDownClosedConvexDomain_unitCube (2 * k + 1))
    (contDiff_badExampleME k ⊤)
    (fun _ hz ↦ badExampleME_nonneg k hz)
    (isDRSubmodularOn_badExampleME k)
    (not_monotoneOn_badExampleME hk1)
    (isStationaryPoint_badStationaryPoint hk1)
    (optStationaryPoint_mem_unitCube k)
    (isMaxOn_optStationaryPoint hk1)
  rw [badExampleME_optStationaryPoint, badExampleME_badStationaryPoint hk1] at hle
  have hgt : 1 < ρ * (k : ℝ) := (div_lt_iff₀' hρ).mp hk_gt
  linarith

/-- Set of achievable stationary-to-optimal value ratios `F x / F xStar` across all non-monotone
smooth (`ContDiff ℝ (⊤ : WithTop ℕ∞)`) nonnegative continuous DR-submodular maximization
instances `(n, P, F, x, xStar)` over down-closed convex domains `P` with positive optimal value
`0 < F xStar` and boundary stationary points `x ∈ frontier P` satisfying `∃ i, x i = 1`. -/
def worstStationaryRatioSet : Set ℝ :=
  {r : ℝ | ∃ (n : ℕ) (P : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (x xStar : Fin n → ℝ),
    IsDownClosedConvexDomain P ∧
    ContDiff ℝ (⊤ : WithTop ℕ∞) F ∧
    (∀ z ∈ unitCube n, 0 ≤ F z) ∧
    Optimization.IsDRSubmodularOn (unitCube n) F ∧
    ¬ MonotoneOn F (unitCube n) ∧
    IsStationaryPoint P F x ∧
    x ∈ frontier P ∧
    (∃ i : Fin n, x i = 1) ∧
    xStar ∈ P ∧
    IsMaxOn F P xStar ∧
    0 < F xStar ∧
    r = F x / F xStar}

/-- Unfolding equation for `worstStationaryRatioSet`. -/
theorem worstStationaryRatioSet_def :
    worstStationaryRatioSet =
      {r : ℝ | ∃ (n : ℕ) (P : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) (x xStar : Fin n → ℝ),
        IsDownClosedConvexDomain P ∧
        ContDiff ℝ (⊤ : WithTop ℕ∞) F ∧
        (∀ z ∈ unitCube n, 0 ≤ F z) ∧
        Optimization.IsDRSubmodularOn (unitCube n) F ∧
        ¬ MonotoneOn F (unitCube n) ∧
        IsStationaryPoint P F x ∧
        x ∈ frontier P ∧
        (∃ i : Fin n, x i = 1) ∧
        xStar ∈ P ∧
        IsMaxOn F P xStar ∧
        0 < F xStar ∧
        r = F x / F xStar} := by rfl

/-- For every `k ≥ 1`, `1 / k` belongs to `worstStationaryRatioSet`. -/
theorem one_div_mem_worstStationaryRatioSet {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ∈ worstStationaryRatioSet := by
  refine ⟨2 * k + 1, unitCube (2 * k + 1), badExampleME k,
    badStationaryPoint k, optStationaryPoint k,
    isDownClosedConvexDomain_unitCube (2 * k + 1),
    contDiff_badExampleME k ⊤,
    fun _ hz ↦ badExampleME_nonneg k hz,
    isDRSubmodularOn_badExampleME k,
    not_monotoneOn_badExampleME hk,
    isStationaryPoint_badStationaryPoint hk,
    badStationaryPoint_mem_frontier k,
    badStationaryPoint_max_coord hk,
    optStationaryPoint_mem_unitCube k,
    isMaxOn_optStationaryPoint hk,
    ?_,
    (badExampleME_stationary_ratio hk).symm⟩
  rw [badExampleME_optStationaryPoint]
  exact_mod_cast (Nat.pos_of_ne_zero (by omega))

/-- `worstStationaryRatioSet` is nonempty. -/
theorem worstStationaryRatioSet_nonempty : worstStationaryRatioSet.Nonempty :=
  ⟨_, one_div_mem_worstStationaryRatioSet (k := 1) le_rfl⟩

/-- Every ratio in `worstStationaryRatioSet` is nonnegative, so `worstStationaryRatioSet` is
bounded below by `0`. -/
theorem worstStationaryRatioSet_bddBelow :
    (∀ r ∈ worstStationaryRatioSet, 0 ≤ r) ∧ BddBelow worstStationaryRatioSet := by
  have hnonneg : ∀ r ∈ worstStationaryRatioSet, 0 ≤ r := by
    rintro r ⟨n, P, F, x, xStar, hP, _, hF0, _, _, hx, _, _, _, _, hpos, rfl⟩
    exact div_nonneg (hF0 x (hP.isDownClosed.subset_unitCube hx.mem)) hpos.le
  exact ⟨hnonneg, ⟨0, hnonneg⟩⟩

/-- The infimum `sInf worstStationaryRatioSet` of achievable stationary-to-optimal approximation
ratios over non-monotone smooth nonnegative DR-submodular maximization instances with boundary
stationary points equals `0`. -/
theorem sInf_worst_stationary_ratio_eq_zero :
    sInf worstStationaryRatioSet = 0 := by
  obtain ⟨hnonneg, hbdd⟩ := worstStationaryRatioSet_bddBelow
  refine le_antisymm ?_ (le_csInf worstStationaryRatioSet_nonempty hnonneg)
  by_contra hpos
  push Not at hpos
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (1 / sInf worstStationaryRatioSet)
  have hk_pos : 0 < (k : ℝ) := lt_trans (one_div_pos.mpr hpos) hk_gt
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.cast_pos.mp hk_pos)
  have hle : sInf worstStationaryRatioSet ≤ 1 / (k : ℝ) :=
    csInf_le hbdd (one_div_mem_worstStationaryRatioSet hk1)
  have hlt : 1 / (k : ℝ) < sInf worstStationaryRatioSet :=
    (one_div_lt hk_pos hpos).mpr hk_gt
  linarith

end Papers.arxiv_2307_09616

end
