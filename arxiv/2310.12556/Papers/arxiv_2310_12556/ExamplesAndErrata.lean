module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholami, Zahra Gholami, "An
   Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes", arXiv:2310.12556 (v1),
   https://arxiv.org/abs/2310.12556v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_12556/README.md.
-/

public import Papers.arxiv_2310_12556.CycleMultiplicity

import Mathlib.Tactic.FinCases

/-!
# Concrete Examples and Source-Errata Counterexamples

Verified concrete examples and genuine-carrier compiling counterexamples for the compiled source
discrepancies of `arXiv:2310.12556v1`:

* **Standing-hypothesis non-vacuity**: `exists_standing_hypotheses_allowable_witness` exhibits
  parameters `0 < v < k`, `NeZero m`, `2 ≤ l`, an explicit edge of
  `PaperLib.InformationTheory.tannerGraph`, and an allowable QC cycle chain.
* **Figure 1**: the 14-cycle chain `(2,2,0,1,1,2,0,1,1,0,2,2,1,0)` in a
  `(3, 3)` code with `m = 4` satisfies `IsQCCycleChain` yet fails `IsAllowableQCChain`.
* **16-cycle example (`\label{ex2}`, Figs. 2 & 4, line 461)**: the 16-cycle chain in a `(2, 3)`
  code with `m = 10` is allowable with `minChainPeriod = 4`, `chainRepetition = 2`,
  `repeatedBlockSet = Finset.univ`, explicit `blockRowSet` sets at `r = 4`, and
  `subsetPeriod = 5 = 10 / 2` on every block.
* **8-cycle example (`\label{ex1}`, Fig. 3)**: the two 8-cycle chains `L₁` (`n = 2`,
  `I(L₁) = {(1,2), (0,2), (0,1), (1,1)}`) and `L₂` (`n = 1`, `I(L₂) = ∅`) in a `(2, 3)` code
  with `m = 6`.
* **`(3, 4)` girth-12 example (`\label{ex3}`, Table 1)**: the `(3, 4)` code with `m = 100`, its
  three length-16 chains with `r < 100` (`25`, `50`, `50`), all 60 pairwise non-isomorphic
  allowable 12-cycle chains from Table 1 (`chainRepetition = 1`, `100 / chainRepetition = 100`),
  and the resulting lower bound `6000 ≤ cycleCount 12`.
* **Source-errata counterexamples and sharpness witnesses**:
  * `\label{lem-allow}` (`erratum_lem_allow_counterexample`): allowable APM chain with closing
    `r = 0` that collides at `p = 0, q = 2` for non-closing `r = 4`.
  * `\label{lem-allow-qc}` (`erratum_lem_allow_qc_upper_bound_counterexample`,
    `erratum_lem_allow_qc_strict_bound_counterexample`): both the `p..q` vs `p..q-1` summation
    error and the strict `q < l - 1` vs `q ≤ l - 1` upper-bound error.
  * `\label{lem3}` (`erratum_lem3_without_allowability_counterexample` for sharpness of the
    standing allowability convention at line 403, and `erratum_lem3_period_equality_counterexample`
    refuting `p_m(A(i, j)) = m / n(L)` for allowable chains when a block is revisited within one
    period).

## Main declarations

* `Papers.arxiv_2310_12556.exists_standing_hypotheses_allowable_witness`
* `Papers.arxiv_2310_12556.fig1_isQCCycleChain_and_not_allowable`
* `Papers.arxiv_2310_12556.ex35_allowable_and_period`,
  `Papers.arxiv_2310_12556.ex314_blockRowSet_and_subsetPeriod`
* `Papers.arxiv_2310_12556.ex311_chains`
* `Papers.arxiv_2310_12556.ex316_length16_chains`,
  `Papers.arxiv_2310_12556.table1Chains_allowable`,
  `Papers.arxiv_2310_12556.table1Chains_repetition`,
  `Papers.arxiv_2310_12556.table1Chains_pairwise_nonisomorphic`,
  `Papers.arxiv_2310_12556.ex316_six_thousand_cycles_le`
* `Papers.arxiv_2310_12556.erratum_lem_allow_counterexample`,
  `Papers.arxiv_2310_12556.erratum_lem_allow_qc_upper_bound_counterexample`,
  `Papers.arxiv_2310_12556.erratum_lem_allow_qc_strict_bound_counterexample`,
  `Papers.arxiv_2310_12556.erratum_lem3_without_allowability_counterexample`,
  `Papers.arxiv_2310_12556.erratum_lem3_period_equality_counterexample`
-/

public section

namespace Papers.arxiv_2310_12556

/-! ### Construction and Verification Helpers -/

section Helpers

private def slopeMatrixOfList {m v k : ℕ} (rows : List (List (ZMod m))) :
    Fin v → Fin k → ZMod m :=
  fun i j ↦ (rows.getD i.1 []).getD j.1 0

private def rowAtList (l : ℕ) (cs : List ℕ) (t : ℕ) : ℕ :=
  cs.getD (2 * (t % l)) 0

private def colAtList (l : ℕ) (cs : List ℕ) (t : ℕ) : ℕ :=
  cs.getD (2 * (t % l) + 1) 0

private def validChainData (v k l : ℕ) (cs : List ℕ) : Bool :=
  decide (0 < l ∧ 0 < v ∧ 0 < k ∧ cs.length = 2 * l) &&
  (List.range l).all fun t ↦
    let t' := (t + 1) % l
    decide (rowAtList l cs t < v ∧ colAtList l cs t < k ∧
      rowAtList l cs t ≠ rowAtList l cs t' ∧ colAtList l cs t ≠ colAtList l cs t')

private lemma validChainData_lt_and_ne {v k l : ℕ} {cs : List ℕ}
    (h : validChainData v k l cs = true) (t : ℕ) (ht : t < l) :
    0 < l ∧ 0 < v ∧ 0 < k ∧
      rowAtList l cs t < v ∧ colAtList l cs t < k ∧
      rowAtList l cs t ≠ rowAtList l cs ((t + 1) % l) ∧
      colAtList l cs t ≠ colAtList l cs ((t + 1) % l) := by
  simp only [validChainData, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have ht' := h.2 t ht
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2⟩

private lemma zmod_succ_val {l : ℕ} [NeZero l] (t : ZMod l) :
    (t + 1).val = (t.val + 1) % l := by
  cases l with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    rw [ZMod.val_add]
    simp [ZMod.val_one_eq_one_mod]

private def mkUnivChain {v k l : ℕ} [NeZero l] (cs : List ℕ)
    (h : validChainData v k l cs = true) :
    CycleChain (fun _ : Fin k ↦ (Finset.univ : Finset (Fin v))) l where
  rowIdx t := ⟨rowAtList l cs t.val, (validChainData_lt_and_ne h t.val t.val_lt).2.2.2.1⟩
  colIdx t := ⟨colAtList l cs t.val, (validChainData_lt_and_ne h t.val t.val_lt).2.2.2.2.1⟩
  row_mem_left _ := Finset.mem_univ _
  row_mem_right _ := Finset.mem_univ _
  row_ne_next t := by
    intro heq
    have hne := (validChainData_lt_and_ne h t.val t.val_lt).2.2.2.2.2.1
    have hval := congrArg Fin.val heq
    dsimp only at hval
    rw [zmod_succ_val t] at hval
    exact hne hval
  col_ne_next t := by
    intro heq
    have hne := (validChainData_lt_and_ne h t.val t.val_lt).2.2.2.2.2.2
    have hval := congrArg Fin.val heq
    dsimp only at hval
    rw [zmod_succ_val t] at hval
    exact hne hval

private lemma sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      ih, List.map_singleton, List.sum_singleton]

private lemma sum_zmod_eq_range {l : ℕ} [NeZero l] {M : Type*} [AddCommMonoid M]
    (g : ZMod l → M) :
    ∑ t : ZMod l, g t = ∑ u ∈ Finset.range l, g (u : ZMod l) := by
  symm
  refine Finset.sum_nbij (fun u ↦ (u : ZMod l)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at heq
  · intro z _
    exact ⟨z.val, Finset.mem_coe.mpr (Finset.mem_range.mpr z.val_lt), ZMod.natCast_zmod_val z⟩

private def checkQCCycleList {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) : Bool :=
  decide (((List.range l).map fun t : ℕ ↦
    S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) -
      S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l))).sum = 0)

private lemma isQCCycleChain_of_check {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (h : checkQCCycleList S L = true) : IsQCCycleChain S L := by
  rw [isQCCycleChain_iff, qcChainSum_def, sum_zmod_eq_range, sum_range_eq_list_sum]
  dsimp [checkQCCycleList] at h
  exact decide_eq_true_eq.mp h

private def listRowDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) : ZMod m :=
  ((List.range (q - p)).map fun d ↦
    S (L.rowIdx (((p + d : ℕ) : ZMod l) + 1)) (L.colIdx ((p + d : ℕ) : ZMod l)) -
      S (L.rowIdx ((p + d : ℕ) : ZMod l)) (L.colIdx ((p + d : ℕ) : ZMod l))).sum

private def listColDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) : ZMod m :=
  ((List.range (q - p)).map fun d ↦
    S (L.rowIdx (((p + d : ℕ) : ZMod l) + 1)) (L.colIdx (((p + d : ℕ) : ZMod l) + 1)) -
      S (L.rowIdx (((p + d : ℕ) : ZMod l) + 1)) (L.colIdx ((p + d : ℕ) : ZMod l))).sum

private lemma qcRowDiff_eq_listRowDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) :
    qcRowDiff S L p q = listRowDiff S L p q := by
  rw [qcRowDiff_def, Finset.sum_Ico_eq_sum_range, sum_range_eq_list_sum, listRowDiff]

private lemma qcColDiff_eq_listColDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) :
    qcColDiff S L p q = listColDiff S L p q := by
  rw [qcColDiff_def, Finset.sum_Ico_eq_sum_range, sum_range_eq_list_sum, listColDiff]

private def checkAllowableQC {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) : Bool :=
  checkQCCycleList S L &&
  (List.range l).all fun p ↦
    (List.range l).all fun q ↦
      if p < q then
        decide ((L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) → listRowDiff S L p q ≠ 0) ∧
          (L.colIdx (p : ZMod l) = L.colIdx (q : ZMod l) → listColDiff S L p q ≠ 0))
      else true

private lemma isAllowableQCChain_of_check {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (h : checkAllowableQC S L = true) : IsAllowableQCChain S L := by
  simp only [checkAllowableQC, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rw [isAllowableQCChain_iff]
  refine ⟨isQCCycleChain_of_check S L h.1, fun {p q} hpq hql ↦ ?_⟩
  have hp_lt : p < l := by omega
  have hq_lt : q < l := by omega
  have hpq' := h.2 p hp_lt q hq_lt
  split_ifs at hpq'
  obtain ⟨hrow, hcol⟩ := decide_eq_true_eq.mp hpq'
  rw [qcRowDiff_eq_listRowDiff, qcColDiff_eq_listColDiff]
  exact ⟨hrow, hcol⟩

private def checkChainPeriod {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (e : ℕ) : Bool :=
  (List.range l).all fun t ↦
    decide (L.rowIdx ((t : ZMod l) + (e : ZMod l)) = L.rowIdx (t : ZMod l) ∧
      L.colIdx ((t : ZMod l) + (e : ZMod l)) = L.colIdx (t : ZMod l))

private lemma isChainPeriod_of_check {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (he : 0 < e) (h : checkChainPeriod L e = true) :
    IsChainPeriod L e := by
  simp only [checkChainPeriod, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine (isChainPeriod_iff L e).mpr ⟨he, fun z ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val z]
  exact h z.val z.val_lt

private lemma minChainPeriod_eq_of_check {v k l e : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) (he : 0 < e) (hper : checkChainPeriod L e = true)
    (hno : ((List.range e).filter fun d ↦ 2 ≤ d ∧ d ∣ l).all fun d ↦
      !checkChainPeriod L d) :
    minChainPeriod L = e := by
  have hle : minChainPeriod L ≤ e :=
    minChainPeriod_le_of_isChainPeriod (isChainPeriod_of_check L he hper)
  by_contra hne
  have hlt : minChainPeriod L < e := lt_of_le_of_ne hle hne
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true'] at hno
  have hfail := hno (minChainPeriod L)
    ⟨hlt, two_le_minChainPeriod L, minChainPeriod_dvd_l L⟩
  have hspec := ((isChainPeriod_iff L (minChainPeriod L)).mp (minChainPeriod_spec L)).2
  have htrue : checkChainPeriod L (minChainPeriod L) = true := by
    simp only [checkChainPeriod, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro t _
    exact hspec (t : ZMod l)
  rw [htrue] at hfail
  cases hfail

private lemma minChainPeriod_eq_l_of_check {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l)
    (hno : ((List.range l).filter fun d ↦ 2 ≤ d ∧ d ∣ l).all fun d ↦
      !checkChainPeriod L d) :
    minChainPeriod L = l := by
  refine minChainPeriod_eq_of_check L (NeZero.pos l) ?_ hno
  simp only [checkChainPeriod, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro t _
  simp

private lemma subsetPeriod_eq_of_check {m T : ℕ} [NeZero m] {A : Finset (ZMod m)}
    (hT : 0 < T) (himg : A.image (· + (T : ZMod m)) = A)
    (hno : ((List.range T).filter fun d ↦ 0 < d ∧ d ∣ m).all fun d ↦
      decide (A.image (· + (d : ZMod m)) ≠ A)) :
    subsetPeriod m A = T := by
  have hle : subsetPeriod m A ≤ T := subsetPeriod_le_of_pos hT himg
  by_contra hne
  have hlt : subsetPeriod m A < T := lt_of_le_of_ne hle hne
  simp only [List.all_eq_true, List.mem_filter, List.mem_range, decide_eq_true_eq] at hno
  exact hno (subsetPeriod m A) ⟨hlt, subsetPeriod_pos m A, subsetPeriod_dvd_m m A⟩
    (image_add_subsetPeriod m A)

private lemma blockRowSet_eq_of_check {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m)
    (i : Fin v) (j : Fin k) (A : Finset (ZMod m))
    (h : (((Finset.range l).filter fun t : ℕ ↦
        (L.rowIdx (t : ZMod l), L.colIdx (t : ZMod l)) = (i, j)).image
        (fun t ↦ r + ∑ u ∈ Finset.range t,
          (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
            S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))))) ∪
      (((Finset.range l).filter fun t : ℕ ↦
        (L.rowIdx ((t : ZMod l) + 1), L.colIdx (t : ZMod l)) = (i, j)).image
        (fun t ↦ r + ∑ u ∈ Finset.range (t + 1),
          (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
            S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))))) = A) :
    blockRowSet S L r i j = A := by
  rw [blockRowSet_def, show chainRowOffset S L r = fun t ↦ r + ∑ u ∈ Finset.range t,
    (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
      S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))) from
    funext (chainRowOffset_def S L r)]
  exact h

end Helpers

/-! ### Standing-Hypothesis Non-Vacuity and Concrete Examples -/

section ConcreteExamples

/-- Slopes for a `(2, 3)` QC-LDPC code with CPM size `m = 6`. -/
def ex311Slopes : Fin 2 → Fin 3 → ZMod 6 :=
  slopeMatrixOfList [[0, 0, 0], [5, 5, 2]]

/-- First allowable 8-cycle chain `L₁ = (1,2,0,1,1,2,0,1)` in the `(2, 3)` `m = 6` code. -/
def ex311Chain1 : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 4 :=
  mkUnivChain [1, 2, 0, 1, 1, 2, 0, 1] (by decide)

/-- Second allowable 8-cycle chain `L₂ = (1,2,0,0,1,2,0,1)` in the `(2, 3)` `m = 6` code. -/
def ex311Chain2 : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 4 :=
  mkUnivChain [1, 2, 0, 0, 1, 2, 0, 1] (by decide)

/-- Standing-hypothesis non-vacuity: explicit witness satisfying `0 < v < k`, `NeZero m`,
`2 ≤ l`, a genuine Tanner-graph edge in `PaperLib.InformationTheory.tannerGraph`, and
`IsAllowableQCChain`. -/
theorem exists_standing_hypotheses_allowable_witness :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (L : CycleChain B l),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      (PaperLib.InformationTheory.tannerGraph (qcParityCheckMatrix m B S)).Adj
        (.inr (L.rowIdx 0, 0)) (.inl (L.colIdx 0, -S (L.rowIdx 0) (L.colIdx 0))) ∧
      IsAllowableQCChain S L := by
  refine ⟨2, 3, 6, 4, inferInstance, inferInstance, fun _ ↦ Finset.univ, ex311Slopes,
    ex311Chain1, by decide, by decide, by decide, by decide, ?_,
    isAllowableQCChain_of_check _ _ (by decide)⟩
  rw [PaperLib.InformationTheory.tannerGraph_adj_inr_inl, qcParityCheckMatrix_ne_zero_iff]
  exact ⟨ex311Chain1.row_mem_left 0, (neg_add_cancel _).symm⟩

/-- Slopes for a `(3, 3)` QC-LDPC code with CPM size `m = 4`. -/
def fig1Slopes : Fin 3 → Fin 3 → ZMod 4 :=
  slopeMatrixOfList [[0, 0, 0], [0, 1, 2], [0, 3, 1]]

/-- Non-allowable 14-cycle chain `L = (2,2,0,1,1,2,0,1,1,0,2,2,1,0)` in the `(3, 3)` `m = 4`
code. -/
def fig1Chain : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 3))) 7 :=
  mkUnivChain [2, 2, 0, 1, 1, 2, 0, 1, 1, 0, 2, 2, 1, 0] (by decide)

/-- `fig1Chain` satisfies `IsQCCycleChain` yet fails allowability, with column-index collision at
`(p, q) = (2, 5)` and row-index collision at `(p, q) = (2, 6)`. -/
theorem fig1_isQCCycleChain_and_not_allowable :
    IsQCCycleChain fig1Slopes fig1Chain ∧
    ¬ IsAllowableQCChain fig1Slopes fig1Chain ∧
    (fig1Chain.colIdx (2 : ZMod 7) = fig1Chain.colIdx (5 : ZMod 7) ∧
      qcColDiff fig1Slopes fig1Chain 2 5 = 0) ∧
    (fig1Chain.rowIdx (2 : ZMod 7) = fig1Chain.rowIdx (6 : ZMod 7) ∧
      qcRowDiff fig1Slopes fig1Chain 2 6 = 0) := by
  have hqc : IsQCCycleChain fig1Slopes fig1Chain := isQCCycleChain_of_check _ _ (by decide)
  have hcol : fig1Chain.colIdx (2 : ZMod 7) = fig1Chain.colIdx (5 : ZMod 7) ∧
      qcColDiff fig1Slopes fig1Chain 2 5 = 0 := by
    rw [qcColDiff_eq_listColDiff]
    decide
  have hrow : fig1Chain.rowIdx (2 : ZMod 7) = fig1Chain.rowIdx (6 : ZMod 7) ∧
      qcRowDiff fig1Slopes fig1Chain 2 6 = 0 := by
    rw [qcRowDiff_eq_listRowDiff]
    decide
  refine ⟨hqc, ?_, hcol, hrow⟩
  intro hallow
  have h := ((isAllowableQCChain_iff fig1Slopes fig1Chain).mp hallow).2
    (p := 2) (q := 5) (by decide) (by decide)
  exact h.2 hcol.1 hcol.2

/-- Slopes for a `(2, 3)` QC-LDPC code with CPM size `m = 10`. -/
def ex35Slopes : Fin 2 → Fin 3 → ZMod 10 :=
  slopeMatrixOfList [[0, 0, 0], [0, 1, 4]]

/-- Allowable 16-cycle chain `L = (1,2,0,0,1,1,0,0,1,2,0,0,1,1,0,0)` in the `(2, 3)` `m = 10`
code. -/
def ex35Chain : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 8 :=
  mkUnivChain [1, 2, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0, 0] (by decide)

/-- `ex35Chain` is allowable with minimal translational period `4`, repetition count `2`, and
`repeatedBlockSet ex35Chain = Finset.univ`. -/
theorem ex35_allowable_and_period :
    IsAllowableQCChain ex35Slopes ex35Chain ∧
    minChainPeriod ex35Chain = 4 ∧
    chainRepetition ex35Chain = 2 ∧
    repeatedBlockSet ex35Chain = Finset.univ := by
  have hallow : IsAllowableQCChain ex35Slopes ex35Chain :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hmin : minChainPeriod ex35Chain = 4 :=
    minChainPeriod_eq_of_check ex35Chain (by decide) (by decide) (by decide)
  have hrep : chainRepetition ex35Chain = 2 := by
    rw [chainRepetition_def, hmin]
  have hblocks : repeatedBlockSet ex35Chain = Finset.univ := by
    rw [repeatedBlockSet_def, hmin]
    simp only [show (4 : ℕ) < 8 by decide, ↓reduceIte]
    decide
  exact ⟨hallow, hmin, hrep, hblocks⟩

/-- At initial row offset `r = 4` along `ex35Chain`, the block row-offset sets `blockRowSet` equal
`{0,4,5,9}`, `{4,9}`, `{0,5}` and each has `subsetPeriod = 5 = 10 / chainRepetition`. -/
theorem ex314_blockRowSet_and_subsetPeriod :
    blockRowSet ex35Slopes ex35Chain 4 0 0 = {0, 4, 5, 9} ∧
    blockRowSet ex35Slopes ex35Chain 4 1 0 = {0, 4, 5, 9} ∧
    blockRowSet ex35Slopes ex35Chain 4 0 1 = {4, 9} ∧
    blockRowSet ex35Slopes ex35Chain 4 1 2 = {4, 9} ∧
    blockRowSet ex35Slopes ex35Chain 4 0 2 = {0, 5} ∧
    blockRowSet ex35Slopes ex35Chain 4 1 1 = {0, 5} ∧
    ∀ (i : Fin 2) (j : Fin 3),
      subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 i j) =
        10 / chainRepetition ex35Chain := by
  have h00 : blockRowSet ex35Slopes ex35Chain 4 0 0 = {0, 4, 5, 9} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have h10 : blockRowSet ex35Slopes ex35Chain 4 1 0 = {0, 4, 5, 9} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have h01 : blockRowSet ex35Slopes ex35Chain 4 0 1 = {4, 9} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have h12 : blockRowSet ex35Slopes ex35Chain 4 1 2 = {4, 9} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have h02 : blockRowSet ex35Slopes ex35Chain 4 0 2 = {0, 5} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have h11 : blockRowSet ex35Slopes ex35Chain 4 1 1 = {0, 5} :=
    blockRowSet_eq_of_check _ _ _ _ _ _ (by decide)
  have hp5 : subsetPeriod 10 ({0, 4, 5, 9} : Finset (ZMod 10)) = 5 :=
    subsetPeriod_eq_of_check (by decide) (by decide) (by decide)
  have hp2a : subsetPeriod 10 ({4, 9} : Finset (ZMod 10)) = 5 :=
    subsetPeriod_eq_of_check (by decide) (by decide) (by decide)
  have hp2b : subsetPeriod 10 ({0, 5} : Finset (ZMod 10)) = 5 :=
    subsetPeriod_eq_of_check (by decide) (by decide) (by decide)
  have hrep : 10 / chainRepetition ex35Chain = 5 := by
    rw [ex35_allowable_and_period.2.2.1]
  refine ⟨h00, h10, h01, h12, h02, h11, fun i j ↦ ?_⟩
  rw [hrep]
  fin_cases i <;> fin_cases j
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 0 0) = 5; rw [h00, hp5]
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 0 1) = 5; rw [h01, hp2a]
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 0 2) = 5; rw [h02, hp2b]
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 1 0) = 5; rw [h10, hp5]
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 1 1) = 5; rw [h11, hp2b]
  · change subsetPeriod 10 (blockRowSet ex35Slopes ex35Chain 4 1 2) = 5; rw [h12, hp2a]

/-- Allowability, minimal periods, repetition counts, and repeated block sets for `ex311Chain1`
and `ex311Chain2`. -/
theorem ex311_chains :
    IsAllowableQCChain ex311Slopes ex311Chain1 ∧
    minChainPeriod ex311Chain1 = 2 ∧
    chainRepetition ex311Chain1 = 2 ∧
    repeatedBlockSet ex311Chain1 = {(1, 2), (0, 2), (0, 1), (1, 1)} ∧
    IsAllowableQCChain ex311Slopes ex311Chain2 ∧
    minChainPeriod ex311Chain2 = 4 ∧
    chainRepetition ex311Chain2 = 1 ∧
    repeatedBlockSet ex311Chain2 = ∅ := by
  have hallow1 : IsAllowableQCChain ex311Slopes ex311Chain1 :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hmin1 : minChainPeriod ex311Chain1 = 2 :=
    minChainPeriod_eq_of_check ex311Chain1 (by decide) (by decide) (by decide)
  have hrep1 : chainRepetition ex311Chain1 = 2 := by
    rw [chainRepetition_def, hmin1]
  have hblocks1 : repeatedBlockSet ex311Chain1 = {(1, 2), (0, 2), (0, 1), (1, 1)} := by
    rw [repeatedBlockSet_def, hmin1]
    simp only [show (2 : ℕ) < 4 by decide, ↓reduceIte]
    decide
  have hallow2 : IsAllowableQCChain ex311Slopes ex311Chain2 :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hmin2 : minChainPeriod ex311Chain2 = 4 :=
    minChainPeriod_eq_l_of_check ex311Chain2 (by decide)
  have hrep2 : chainRepetition ex311Chain2 = 1 :=
    (minChainPeriod_eq_l_iff ex311Chain2).mp hmin2
  have hblocks2 : repeatedBlockSet ex311Chain2 = ∅ :=
    (repeatedBlockSet_eq_empty_iff ex311Chain2).mpr hmin2
  exact ⟨hallow1, hmin1, hrep1, hblocks1, hallow2, hmin2, hrep2, hblocks2⟩

/-- Slopes for a `(3, 4)` QC-LDPC code with CPM size `m = 100`. -/
def ex316Slopes : Fin 3 → Fin 4 → ZMod 100 :=
  slopeMatrixOfList [[0, 0, 0, 0], [0, 1, 7, 30], [0, 3, 19, 75]]

/-- First length-16 chain `L₁ = (2,3,0,0,2,3,0,0,2,3,0,0,2,3,0,0)` in the `(3, 4)` `m = 100`
code. -/
def ex316Chain1 : CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 8 :=
  mkUnivChain [2, 3, 0, 0, 2, 3, 0, 0, 2, 3, 0, 0, 2, 3, 0, 0] (by decide)

/-- Second length-16 chain `L₂ = (2,3,0,2,1,1,0,2,2,3,0,2,1,1,0,2)` in the `(3, 4)` `m = 100`
code. -/
def ex316Chain2 : CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 8 :=
  mkUnivChain [2, 3, 0, 2, 1, 1, 0, 2, 2, 3, 0, 2, 1, 1, 0, 2] (by decide)

/-- Third length-16 chain `L₃ = (2,3,1,2,0,0,1,1,2,3,1,2,0,0,1,1)` in the `(3, 4)` `m = 100`
code. -/
def ex316Chain3 : CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 8 :=
  mkUnivChain [2, 3, 1, 2, 0, 0, 1, 1, 2, 3, 1, 2, 0, 0, 1, 1] (by decide)

/-- Allowability and cycle multiplicities `100 / n(L₁) = 25`, `100 / n(L₂) = 50`, and
`100 / n(L₃) = 50` for the three exceptional 16-cycle chains of the `(3, 4)` `m = 100` code. -/
theorem ex316_length16_chains :
    IsAllowableQCChain ex316Slopes ex316Chain1 ∧ 100 / chainRepetition ex316Chain1 = 25 ∧
    IsAllowableQCChain ex316Slopes ex316Chain2 ∧ 100 / chainRepetition ex316Chain2 = 50 ∧
    IsAllowableQCChain ex316Slopes ex316Chain3 ∧ 100 / chainRepetition ex316Chain3 = 50 := by
  have ha1 : IsAllowableQCChain ex316Slopes ex316Chain1 :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hm1 : minChainPeriod ex316Chain1 = 2 :=
    minChainPeriod_eq_of_check ex316Chain1 (by decide) (by decide) (by decide)
  have hr1 : 100 / chainRepetition ex316Chain1 = 25 := by
    rw [chainRepetition_def, hm1]
  have ha2 : IsAllowableQCChain ex316Slopes ex316Chain2 :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hm2 : minChainPeriod ex316Chain2 = 4 :=
    minChainPeriod_eq_of_check ex316Chain2 (by decide) (by decide) (by decide)
  have hr2 : 100 / chainRepetition ex316Chain2 = 50 := by
    rw [chainRepetition_def, hm2]
  have ha3 : IsAllowableQCChain ex316Slopes ex316Chain3 :=
    isAllowableQCChain_of_check _ _ (by decide)
  have hm3 : minChainPeriod ex316Chain3 = 4 :=
    minChainPeriod_eq_of_check ex316Chain3 (by decide) (by decide) (by decide)
  have hr3 : 100 / chainRepetition ex316Chain3 = 50 := by
    rw [chainRepetition_def, hm3]
  exact ⟨ha1, hr1, ha2, hr2, ha3, hr3⟩

/-! ### Explicit Family of 60 Non-Isomorphic Allowable 12-Cycle Chains -/

private def table1Raw : List (List ℕ) :=
  [ [2,1,0,0,1,1,2,0,0,1,1,0], [2,1,1,0,0,1,1,0,0,1,1,0], [1,2,0,0,1,1,0,2,1,0,0,1],
    [1,2,0,1,2,0,0,1,2,0,0,1], [2,2,0,0,1,2,2,0,0,2,1,0], [2,2,0,0,2,1,0,2,2,0,0,1],
    [2,2,0,1,1,2,2,1,0,2,1,1], [2,2,1,0,0,1,2,0,0,2,1,1], [2,2,1,0,0,2,1,1,2,0,0,1],
    [2,2,1,0,2,1,1,2,2,0,1,1], [2,2,1,1,0,2,1,1,0,2,1,0], [2,2,1,1,2,0,0,2,1,0,0,1],
    [1,3,0,0,1,1,0,3,1,0,0,1], [1,3,0,0,1,2,0,3,1,0,0,2], [1,3,0,1,1,2,0,3,1,1,0,2],
    [1,3,0,1,1,2,2,0,0,2,2,1], [1,3,0,2,1,0,0,2,2,1,0,2], [1,3,0,2,2,0,0,1,1,2,2,1],
    [1,3,0,2,2,1,0,2,1,0,0,2], [1,3,0,2,2,1,1,2,2,0,0,1], [2,3,0,0,1,1,0,2,2,3,1,1],
    [2,3,0,0,1,1,2,0,1,3,0,1], [2,3,0,0,1,1,2,3,1,1,0,2], [2,3,0,0,1,3,0,1,2,0,1,1],
    [2,3,0,0,1,3,2,0,0,3,1,0], [2,3,0,0,2,1,0,3,2,0,0,1], [2,3,0,0,2,1,1,3,0,2,1,0],
    [2,3,0,0,2,2,0,1,1,2,0,0], [2,3,0,0,2,2,0,3,2,0,0,2], [2,3,0,1,1,0,0,1,1,3,0,1],
    [2,3,0,1,1,0,0,2,2,3,1,0], [2,3,0,1,1,0,2,3,1,0,0,2], [2,3,0,1,1,2,0,0,2,2,0,0],
    [2,3,0,1,1,3,0,1,1,0,0,1], [2,3,0,1,1,3,2,1,0,3,1,1], [2,3,0,1,2,0,1,3,0,0,1,1],
    [2,3,0,1,2,2,0,1,2,2,1,0], [2,3,0,1,2,2,0,3,2,1,0,2], [2,3,0,1,2,2,1,0,2,2,0,1],
    [2,3,0,1,2,3,0,1,2,3,0,2], [2,3,0,2,1,0,2,1,1,3,0,0], [2,3,0,2,1,3,0,0,2,1,1,0],
    [2,3,0,2,1,3,2,2,0,3,1,2], [2,3,0,2,2,0,1,2,2,3,0,2], [2,3,0,2,2,3,1,0,0,1,1,0],
    [2,3,0,2,2,3,1,1,0,0,1,1], [2,3,1,0,0,1,2,0,0,3,1,2], [2,3,1,0,0,3,1,2,2,0,0,1],
    [2,3,1,0,2,1,0,3,1,1,0,2], [2,3,1,0,2,1,1,3,2,0,1,1], [2,3,1,0,2,2,1,0,2,3,1,1],
    [2,3,1,0,2,2,1,1,2,3,1,0], [2,3,1,0,2,2,1,3,2,0,1,2], [2,3,1,0,2,3,1,1,2,2,1,0],
    [2,3,1,1,0,2,2,1,0,3,1,0], [2,3,1,1,0,3,1,0,2,1,0,2], [2,3,1,1,2,2,1,3,2,1,1,2],
    [2,3,1,2,0,3,1,2,2,1,1,2], [2,3,1,2,2,0,0,3,1,0,0,1], [2,3,1,2,2,1,1,2,0,3,1,2] ]

private lemma table1Raw_all_valid : table1Raw.all (validChainData 3 4 6) = true := by
  decide

/-- The list of 60 12-cycle chains in the `(3, 4)` `m = 100` QC-LDPC code. -/
def table1Chains : List (CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 6) :=
  table1Raw.pmap (fun cs h ↦ mkUnivChain cs h)
    (fun cs hmem ↦ (List.all_eq_true.mp table1Raw_all_valid) cs hmem)

/-- The list `table1Chains` has length `60`. -/
theorem table1Chains_length : table1Chains.length = 60 := by
  decide

private def table1EntryAllowableAndRep1 (cs : List ℕ) : Bool :=
  if h : validChainData 3 4 6 cs = true then
    let L := mkUnivChain cs h
    checkAllowableQC ex316Slopes L &&
    ((List.range 6).filter fun d ↦ 2 ≤ d ∧ d ∣ 6).all fun d ↦ !checkChainPeriod L d
  else false

private lemma table1Raw_all_allowable_and_rep1 :
    table1Raw.all table1EntryAllowableAndRep1 = true := by
  decide

/-- Every chain in `table1Chains` is an allowable QC cycle chain in the `(3, 4)` `m = 100`
code. -/
theorem table1Chains_allowable :
    ∀ L ∈ table1Chains, IsAllowableQCChain ex316Slopes L := by
  intro L hL
  rw [table1Chains, List.mem_pmap] at hL
  rcases hL with ⟨cs, hcs, rfl⟩
  have hvalid : validChainData 3 4 6 cs = true :=
    (List.all_eq_true.mp table1Raw_all_valid) cs hcs
  have hall := (List.all_eq_true.mp table1Raw_all_allowable_and_rep1) cs hcs
  simp only [table1EntryAllowableAndRep1, dite_eq_left hvalid, Bool.and_eq_true] at hall
  exact isAllowableQCChain_of_check _ _ hall.1

/-- Every chain in `table1Chains` has `chainRepetition L = 1` and cycle multiplicity `100`. -/
theorem table1Chains_repetition :
    ∀ L ∈ table1Chains, chainRepetition L = 1 ∧ 100 / chainRepetition L = 100 := by
  intro L hL
  rw [table1Chains, List.mem_pmap] at hL
  rcases hL with ⟨cs, hcs, rfl⟩
  have hvalid : validChainData 3 4 6 cs = true :=
    (List.all_eq_true.mp table1Raw_all_valid) cs hcs
  have hall := (List.all_eq_true.mp table1Raw_all_allowable_and_rep1) cs hcs
  simp only [table1EntryAllowableAndRep1, dite_eq_left hvalid, Bool.and_eq_true] at hall
  have hmin : minChainPeriod (mkUnivChain cs hvalid) = 6 :=
    minChainPeriod_eq_l_of_check _ hall.2
  have hrep : chainRepetition (mkUnivChain cs hvalid) = 1 :=
    (minChainPeriod_eq_l_iff _).mp hmin
  exact ⟨hrep, by rw [hrep]⟩

private def z6List : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_z6List (s : ZMod 6) : s ∈ z6List := by
  revert s
  decide

private def chain6Code {v k : ℕ} {B : BlockDesign v k} (L : CycleChain B 6) : ℕ :=
  let step (acc : ℕ) (t : ZMod 6) : ℕ :=
    (acc * k + (L.rowIdx t).1) * k + (L.colIdx t).1
  z6List.foldl step 0

private def chain6FwdCode {v k : ℕ} {B : BlockDesign v k}
    (L : CycleChain B 6) (s : ZMod 6) : ℕ :=
  let step (acc : ℕ) (t : ZMod 6) : ℕ :=
    (acc * k + (L.rowIdx (t + s)).1) * k + (L.colIdx (t + s)).1
  z6List.foldl step 0

private def chain6RevCode {v k : ℕ} {B : BlockDesign v k}
    (L : CycleChain B 6) (s : ZMod 6) : ℕ :=
  let step (acc : ℕ) (t : ZMod 6) : ℕ :=
    (acc * k + (L.rowIdx (-t + s)).1) * k + (L.colIdx (-t - 1 + s)).1
  z6List.foldl step 0

private lemma chain6FwdCode_eq {v k : ℕ} {B : BlockDesign v k}
    (L : CycleChain B 6) (s : ZMod 6) :
    chain6FwdCode L s = chain6Code (rotateChain L s) := by
  simp only [chain6FwdCode, chain6Code, rotateChain_rowIdx, rotateChain_colIdx]

private lemma chain6RevCode_eq {v k : ℕ} {B : BlockDesign v k}
    (L : CycleChain B 6) (s : ZMod 6) :
    chain6RevCode L s = chain6Code (rotateChain (reverseChain L) (-s)) := by
  simp only [chain6RevCode, chain6Code, rotateChain_rowIdx, rotateChain_colIdx,
    reverseChain_rowIdx, reverseChain_colIdx]
  congr 1
  funext acc t
  rw [show -(t + -s) = -t + s by abel, show -t + s - 1 = -t - 1 + s by abel]

private def orbitList6 {v k : ℕ} {B : BlockDesign v k} (L : CycleChain B 6) : List ℕ :=
  (z6List.map (chain6FwdCode L)) ++ (z6List.map (chain6RevCode L))

private def orbitKey6 {v k : ℕ} {B : BlockDesign v k} (L : CycleChain B 6) : ℕ :=
  (orbitList6 L).foldl Nat.min (chain6Code L)

private lemma foldl_min_le_init (ys : List ℕ) (b : ℕ) : ys.foldl Nat.min b ≤ b := by
  induction ys generalizing b with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (Nat.min_le_left b y)

private lemma foldl_min_le_mem (xs : List ℕ) (a x : ℕ) (hx : x ∈ xs) :
    xs.foldl Nat.min a ≤ x := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (foldl_min_le_init ys (Nat.min a x)).trans (Nat.min_le_right a x)
    · exact ih _ hmem

private lemma le_foldl_min (xs : List ℕ) (a m : ℕ) (ha : m ≤ a) (hxs : ∀ x ∈ xs, m ≤ x) :
    m ≤ xs.foldl Nat.min a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    simp only [List.foldl_cons]
    refine ih _ (le_min ha (hxs y List.mem_cons_self)) fun x hx ↦
      hxs x (List.mem_cons_of_mem y hx)

private lemma foldl_min_eq_of_mem_iff {xs ys : List ℕ} {a b : ℕ}
    (ha : a ∈ xs) (hb : b ∈ ys) (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) :
    xs.foldl Nat.min a = ys.foldl Nat.min b := by
  refine Nat.le_antisymm ?_ ?_
  · refine le_foldl_min ys b _ (foldl_min_le_mem xs a b ((hiff b).mpr hb)) fun x hx ↦ ?_
    exact foldl_min_le_mem xs a x ((hiff x).mpr hx)
  · refine le_foldl_min xs a _ (foldl_min_le_mem ys b a ((hiff a).mp ha)) fun x hx ↦ ?_
    exact foldl_min_le_mem ys b x ((hiff x).mp hx)

private lemma mem_orbitList6_iff {v k : ℕ} {B : BlockDesign v k}
    (L : CycleChain B 6) (x : ℕ) :
    x ∈ orbitList6 L ↔
      ∃ M : CycleChain B 6, IsomorphicChains M L ∧ chain6Code M = x := by
  simp only [orbitList6, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨s, _, rfl⟩ | ⟨s, _, rfl⟩)
    · exact ⟨rotateChain L s, (isomorphicChains_iff _ _).mpr ⟨s, Or.inl rfl⟩,
        (chain6FwdCode_eq L s).symm⟩
    · exact ⟨rotateChain (reverseChain L) (-s), (isomorphicChains_iff _ _).mpr ⟨-s, Or.inr rfl⟩,
        (chain6RevCode_eq L s).symm⟩
  · rintro ⟨M, hM, rfl⟩
    rw [isomorphicChains_iff] at hM
    rcases hM with ⟨s, rfl | rfl⟩
    · exact Or.inl ⟨s, mem_z6List s, chain6FwdCode_eq L s⟩
    · refine Or.inr ⟨-s, mem_z6List (-s), ?_⟩
      rw [chain6RevCode_eq, neg_neg]

private lemma orbitKey6_eq_of_isomorphic {v k : ℕ} {B : BlockDesign v k}
    {L₁ L₂ : CycleChain B 6} (hiso : IsomorphicChains L₁ L₂) :
    orbitKey6 L₁ = orbitKey6 L₂ := by
  refine foldl_min_eq_of_mem_iff ?_ ?_ fun x ↦ ?_
  · rw [mem_orbitList6_iff]
    exact ⟨L₁, isomorphicChains_refl L₁, rfl⟩
  · rw [mem_orbitList6_iff]
    exact ⟨L₂, isomorphicChains_refl L₂, rfl⟩
  · rw [mem_orbitList6_iff, mem_orbitList6_iff]
    constructor <;> rintro ⟨M, hM, rfl⟩
    · exact ⟨M, isomorphicChains_trans hM hiso, rfl⟩
    · exact ⟨M, isomorphicChains_trans hM (isomorphicChains_comm.mp hiso), rfl⟩

private def table1KeyOf (cs : List ℕ) : ℕ :=
  if h : validChainData 3 4 6 cs = true then orbitKey6 (mkUnivChain cs h) else 0

private lemma table1Raw_keys_nodup : (table1Raw.map table1KeyOf).Nodup := by
  decide

private lemma pairwise_pmap_of_map_nodup {α β γ : Type*} {p : α → Prop}
    {f : (a : α) → p a → β} {g : α → γ} {R : β → β → Prop} {l : List α}
    (hp : ∀ a ∈ l, p a) (hnodup : (l.map g).Nodup)
    (himpl : ∀ {a b : α} (ha : p a) (hb : p b), g a ≠ g b → R (f a ha) (f b hb)) :
    (l.pmap f hp).Pairwise R := by
  have hp_map : (l.map g).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp hnodup
  rw [List.pairwise_map] at hp_map
  clear hnodup
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.pmap_cons, List.pairwise_cons] at hp_map ⊢
    refine ⟨fun b hb ↦ ?_, ih (fun a ha ↦ hp a (List.mem_cons_of_mem x ha)) hp_map.2⟩
    rw [List.mem_pmap] at hb
    rcases hb with ⟨y, hy, rfl⟩
    exact himpl _ _ (hp_map.1 y hy)

/-- All 60 cycle chains in `table1Chains` are pairwise non-isomorphic. -/
theorem table1Chains_pairwise_nonisomorphic :
    table1Chains.Pairwise (fun L₁ L₂ ↦ ¬ IsomorphicChains L₁ L₂) := by
  rw [table1Chains]
  refine pairwise_pmap_of_map_nodup _ table1Raw_keys_nodup fun ha hb hne hiso ↦ ?_
  have h1 : table1KeyOf _ = orbitKey6 (mkUnivChain _ ha) := dite_eq_left ha
  have h2 : table1KeyOf _ = orbitKey6 (mkUnivChain _ hb) := dite_eq_left hb
  exact hne (h1.trans ((orbitKey6_eq_of_isomorphic hiso).trans h2.symm))

/-- The 60 pairwise non-isomorphic allowable chains in `table1Chains` induce at least `6000`
distinct unoriented 12-cycles in the Tanner graph of the `(3, 4)` `m = 100` QC-LDPC code. -/
theorem ex316_six_thousand_cycles_le :
    6000 ≤ (PaperLib.InformationTheory.tannerGraph
      (qcParityCheckMatrix 100 (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3)))
        ex316Slopes)).cycleCount 12 := by
  classical
  let G := PaperLib.InformationTheory.tannerGraph
    (qcParityCheckMatrix 100 (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) ex316Slopes)
  let 𝒜 : Finset (CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 6) :=
    table1Chains.toFinset
  have hnodup : table1Chains.Nodup :=
    List.Pairwise.imp (S := (· ≠ ·)) (fun h hab ↦ h (hab ▸ isomorphicChains_refl _))
      table1Chains_pairwise_nonisomorphic
  have hcardA : 𝒜.card = 60 := by
    rw [List.toFinset_card_of_nodup hnodup, table1Chains_length]
  have hallow : ∀ L ∈ 𝒜, IsAllowableQCChain ex316Slopes L := fun L hL ↦
    table1Chains_allowable L (List.mem_toFinset.mp hL)
  have hnoniso : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, IsomorphicChains L₁ L₂ → L₁ = L₂ := by
    intro L₁ h₁ L₂ h₂ hiso
    by_contra hne
    have hmem₁ := List.mem_toFinset.mp h₁
    have hmem₂ := List.mem_toFinset.mp h₂
    obtain ⟨idx₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hmem₁
    obtain ⟨idx₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hmem₂
    rcases lt_trichotomy idx₁ idx₂ with hlt | heq | hgt
    · exact (List.pairwise_iff_getElem.mp table1Chains_pairwise_nonisomorphic
        idx₁ idx₂ hi₁ hi₂ hlt) hiso
    · subst heq; exact hne rfl
    · exact (List.pairwise_iff_getElem.mp table1Chains_pairwise_nonisomorphic
        idx₂ idx₁ hi₂ hi₁ hgt) (isomorphicChains_comm.mp hiso)
  have hsub : (𝒜.attach.biUnion fun x ↦ cyclesOfChain ex316Slopes x.1 (hallow x.1 x.2)) ⊆
      G.cyclesOfLength 12 := by
    refine Finset.biUnion_subset.mpr fun x _ ↦ ?_
    simpa only [show (12 : ℕ) = 2 * 6 by decide] using
      cyclesOfChain_subset_cyclesOfLength ex316Slopes x.1 (hallow x.1 x.2)
  have hdisj : (𝒜.attach : Set {L // L ∈ 𝒜}).PairwiseDisjoint
      fun x ↦ cyclesOfChain ex316Slopes x.1 (hallow x.1 x.2) := by
    rintro ⟨L₁, h₁⟩ _ ⟨L₂, h₂⟩ _ hne
    exact disjoint_cyclesOfChain_of_not_isomorphic ex316Slopes L₁ L₂ (hallow L₁ h₁) (hallow L₂ h₂)
      fun hiso ↦ hne (Subtype.ext (hnoniso L₁ h₁ L₂ h₂ hiso))
  have hsum : ∑ x ∈ 𝒜.attach, (cyclesOfChain ex316Slopes x.1 (hallow x.1 x.2)).card = 6000 := by
    have hterm : ∀ x ∈ 𝒜.attach, (cyclesOfChain ex316Slopes x.1 (hallow x.1 x.2)).card = 100 :=
      fun x _ ↦ by
        rw [card_cyclesOfChain_eq]
        exact (table1Chains_repetition x.1 (List.mem_toFinset.mp x.2)).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_attach, hcardA, smul_eq_mul]
  rw [SimpleGraph.cycleCount_def]
  calc 6000
      = (𝒜.attach.biUnion fun x ↦ cyclesOfChain ex316Slopes x.1 (hallow x.1 x.2)).card := by
          rw [Finset.card_biUnion hdisj, hsum]
    _ ≤ (G.cyclesOfLength 12).card := Finset.card_le_card hsub

end ConcreteExamples

/-! ### Genuine-Carrier Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Counterexample showing an allowable APM cycle chain (`v = 2 < k = 3`, `m = 5`, `l = 4`, unique
closing offset `r = 0`) can still exhibit a collision `δ^{→,0} = δ^{→,2} = 4` at `i₀ = i₂ = 0`
for a non-closing initial row offset `r = 4`. -/
theorem erratum_lem_allow_counterexample :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m)
      (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      IsAPMCycleChain S A L ∧
      IsAllowableAPMChain S A L ∧
      ∃ (r : ZMod m) (p q : ℕ), p < q ∧ q ≤ l - 1 ∧
        L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) ∧
        apmRowTrace S A L r p = apmRowTrace S A L r q := by
  let S : Fin 2 → Fin 3 → ZMod 5 := slopeMatrixOfList [[0, 1, 0], [0, 0, 1]]
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let A : Fin 2 → Fin 3 → (ZMod 5)ˣ := fun i j ↦ if i = 0 ∧ j = 1 then u2 else 1
  let L : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 4 :=
    mkUnivChain [0, 0, 1, 1, 0, 2, 1, 1] (by decide)
  have hapm : IsAPMCycleChain S A L := by
    rw [isAPMCycleChain_iff_gcd_dvd]
    simp_rw [apmChainSum_def, apmChainProd_def]
    decide
  have hl0 : L.rowIdx 0 = 0 ∧ L.colIdx 0 = 0 := by decide
  have hl1 : L.rowIdx 1 = 1 ∧ L.colIdx 1 = 1 := by decide
  have hl2 : L.rowIdx 2 = 0 ∧ L.colIdx 2 = 2 := by decide
  have hl3 : L.rowIdx 3 = 1 ∧ L.colIdx 3 = 1 := by decide
  have hS00 : S 0 0 = 0 := by decide
  have hS10 : S 1 0 = 0 := by decide
  have hS01 : S 0 1 = 1 := by decide
  have hS11 : S 1 1 = 0 := by decide
  have hS02 : S 0 2 = 0 := by decide
  have hS12 : S 1 2 = 1 := by decide
  have hA00 : A 0 0 = 1 := by simp [A]
  have hA10 : A 1 0 = 1 := by simp [A]
  have hA01 : A 0 1 = u2 := by simp [A]
  have hA11 : A 1 1 = 1 := by simp [A]
  have hA02 : A 0 2 = 1 := by simp [A]
  have hA12 : A 1 2 = 1 := by simp [A]
  have hu2 : (u2 : ZMod 5) = 2 := rfl
  have hr0 : ∀ r : ZMod 5, apmRowTrace S A L r 0 = r := apmRowTrace_zero S A L
  have hr1 : ∀ r : ZMod 5, apmRowTrace S A L r 1 = r := fun r ↦ by
    rw [apmRowTrace_succ, hr0]
    simp only [Nat.cast_zero, zero_add, hl0.1, hl0.2, hl1.1, hA10, hA00, inv_one, mul_one,
      Units.val_one, hS00, hS10, sub_zero, add_zero, one_mul]
  have hr2 : ∀ r : ZMod 5, apmRowTrace S A L r 2 = 2 * r + 1 := fun r ↦ by
    rw [apmRowTrace_succ, hr1]
    simp only [Nat.cast_one, show (1 : ZMod 4) + 1 = 2 by decide, hl1.1, hl1.2, hl2.1, hA01,
      hA11, inv_one, mul_one, hu2, hS11, hS01, sub_zero]
  have hr3 : ∀ r : ZMod 5, apmRowTrace S A L r 3 = 2 * r + 2 := fun r ↦ by
    rw [apmRowTrace_succ, hr2]
    simp only [Nat.cast_ofNat, show (2 : ZMod 4) + 1 = 3 by decide, hl2.1, hl2.2, hl3.1, hA12,
      hA02, inv_one, mul_one, Units.val_one, hS02, hS12, sub_zero, one_mul]
    ring
  have hr4 : ∀ r : ZMod 5, apmRowTrace S A L r 4 = 4 * r := fun r ↦ by
    rw [apmRowTrace_succ, hr3]
    simp only [Nat.cast_ofNat, show (3 : ZMod 4) + 1 = 0 by decide, hl3.1, hl3.2, hl0.1, hA01,
      hA11, inv_one, mul_one, hu2, hS11, hS01, sub_zero]
    calc 2 * (2 * r + 2) + 1 = 4 * r + (5 : ZMod 5) := by ring
      _ = 4 * r := by rw [show (5 : ZMod 5) = 0 by decide, add_zero]
  have hallow : IsAllowableAPMChain S A L := by
    rw [isAllowableAPMChain_iff]
    refine ⟨hapm, fun r hr {p q} hpq hql ↦ ?_⟩
    have hr_zero : r = 0 := by
      rw [hr4] at hr
      calc r = (6 : ZMod 5) * r := by rw [show (6 : ZMod 5) = 1 by decide, one_mul]
        _ = 2 * (4 * r - r) := by ring
        _ = 0 := by rw [hr, sub_self, mul_zero]
    subst hr_zero
    have hr0_0 : apmRowTrace S A L 0 0 = 0 := hr0 0
    have hr0_1 : apmRowTrace S A L 0 1 = 0 := hr1 0
    have hr0_2 : apmRowTrace S A L 0 2 = 1 := by rw [hr2]; decide
    have hr0_3 : apmRowTrace S A L 0 3 = 2 := by rw [hr3]; decide
    have hc0_0 : apmColTrace S A L 0 0 = 0 := by
      rw [apmColTrace_eq, hr0_0]
      simp [hl0.1, hl0.2, hA00, hS00]
    have hc0_1 : apmColTrace S A L 0 1 = 0 := by
      rw [apmColTrace_eq, hr0_1]
      simp [hl1.1, hl1.2, hA11, hS11]
    have hc0_2 : apmColTrace S A L 0 2 = 1 := by
      rw [apmColTrace_eq, hr0_2]
      simp [hl2.1, hl2.2, hA02, hS02]
    have hc0_3 : apmColTrace S A L 0 3 = 2 := by
      rw [apmColTrace_eq, hr0_3]
      simp [hl3.1, hl3.2, hA11, hS11]
    rcases (by omega : (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 2) ∨ (p = 0 ∧ q = 3) ∨
        (p = 1 ∧ q = 2) ∨ (p = 1 ∧ q = 3) ∨ (p = 2 ∧ q = 3)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [hr0_0, hr0_1, hr0_2, hr0_3, hc0_0, hc0_1, hc0_2, hc0_3];
       constructor <;> decide)
  refine ⟨2, 3, 5, 4, inferInstance, inferInstance, fun _ ↦ Finset.univ, S, A, L,
    by decide, by decide, by decide, by decide, hapm, hallow, 4, 0, 2, by decide, by decide,
    by decide, ?_⟩
  rw [hr0, hr2]
  decide

/-- Counterexample showing that summing `Finset.Icc p q` instead of `Finset.Ico p q` passes every
`0 ≤ p < q ≤ l - 1` check on a non-allowable QC cycle chain (`v = 3 < k = 4`, `m = 5`, `l = 4`).
-/
theorem erratum_lem_allow_qc_upper_bound_counterexample :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (L : CycleChain B l),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      IsQCCycleChain S L ∧
      (∀ p q : ℕ, p < q → q ≤ l - 1 →
        (L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) →
          (∑ u ∈ Finset.Icc p q,
            (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
              S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l)))) ≠ 0) ∧
        (L.colIdx (p : ZMod l) = L.colIdx (q : ZMod l) →
          (∑ u ∈ Finset.Icc p q,
            (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx ((u : ZMod l) + 1)) -
              S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)))) ≠ 0)) ∧
      ¬ IsAllowableQCChain S L := by
  let S : Fin 3 → Fin 4 → ZMod 5 :=
    slopeMatrixOfList [[0, 4, 0, 4], [1, 0, 0, 0], [0, 0, 1, 0]]
  let L : CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 4 :=
    mkUnivChain [0, 0, 1, 1, 0, 2, 2, 3] (by decide)
  have hqc : IsQCCycleChain S L := isQCCycleChain_of_check S L (by decide)
  have hicc : ∀ p q : Fin 4, p.1 < q.1 →
      (L.rowIdx (p.1 : ZMod 4) = L.rowIdx (q.1 : ZMod 4) →
        (∑ u ∈ Finset.Icc p.1 q.1,
          (S (L.rowIdx ((u : ZMod 4) + 1)) (L.colIdx (u : ZMod 4)) -
            S (L.rowIdx (u : ZMod 4)) (L.colIdx (u : ZMod 4)))) ≠ 0) ∧
      (L.colIdx (p.1 : ZMod 4) = L.colIdx (q.1 : ZMod 4) →
        (∑ u ∈ Finset.Icc p.1 q.1,
          (S (L.rowIdx ((u : ZMod 4) + 1)) (L.colIdx ((u : ZMod 4) + 1)) -
            S (L.rowIdx ((u : ZMod 4) + 1)) (L.colIdx (u : ZMod 4)))) ≠ 0) := by
    decide
  refine ⟨3, 4, 5, 4, inferInstance, inferInstance, fun _ ↦ Finset.univ, S, L,
    by decide, by decide, by decide, by decide, hqc, ?_, ?_⟩
  · intro p q hpq hql
    exact hicc ⟨p, by omega⟩ ⟨q, by omega⟩ hpq
  · intro hallow
    have h := ((isAllowableQCChain_iff S L).mp hallow).2
      (p := 0) (q := 2) (by decide) (by decide)
    rw [qcRowDiff_eq_listRowDiff] at h
    exact h.1 (by decide) (by decide)

/-- Counterexample showing that restricting `q < l - 1` instead of `q ≤ l - 1` satisfies both
`qcRowDiff`/`qcColDiff` and `Icc` nonvanishing for `0 ≤ p < q < l - 1` while missing a collision
at `q = l - 1`. -/
theorem erratum_lem_allow_qc_strict_bound_counterexample :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (L : CycleChain B l),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      IsQCCycleChain S L ∧
      (∀ p q : ℕ, p < q → q < l - 1 →
        (L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) →
          qcRowDiff S L p q ≠ 0 ∧
          (∑ u ∈ Finset.Icc p q,
            (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
              S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l)))) ≠ 0) ∧
        (L.colIdx (p : ZMod l) = L.colIdx (q : ZMod l) →
          qcColDiff S L p q ≠ 0 ∧
          (∑ u ∈ Finset.Icc p q,
            (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx ((u : ZMod l) + 1)) -
              S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)))) ≠ 0)) ∧
      ¬ IsAllowableQCChain S L := by
  let S : Fin 3 → Fin 4 → ZMod 5 :=
    slopeMatrixOfList [[0, 0, 0, 0], [1, 0, 3, 1], [0, 2, 0, 0]]
  let L : CycleChain (fun _ : Fin 4 ↦ (Finset.univ : Finset (Fin 3))) 4 :=
    mkUnivChain [0, 0, 1, 1, 2, 2, 1, 3] (by decide)
  have hqc : IsQCCycleChain S L := isQCCycleChain_of_check S L (by decide)
  have hvac : ∀ p q : Fin 3, p.1 < q.1 →
      L.rowIdx (p.1 : ZMod 4) ≠ L.rowIdx (q.1 : ZMod 4) ∧
      L.colIdx (p.1 : ZMod 4) ≠ L.colIdx (q.1 : ZMod 4) := by
    decide
  refine ⟨3, 4, 5, 4, inferInstance, inferInstance, fun _ ↦ Finset.univ, S, L,
    by decide, by decide, by decide, by decide, hqc, ?_, ?_⟩
  · intro p q hpq hql
    have hne := hvac ⟨p, by omega⟩ ⟨q, by omega⟩ hpq
    exact ⟨fun hr ↦ absurd hr hne.1, fun hc ↦ absurd hc hne.2⟩
  · intro hallow
    have h := ((isAllowableQCChain_iff S L).mp hallow).2
      (p := 1) (q := 3) (by decide) (by decide)
    rw [qcRowDiff_eq_listRowDiff] at h
    exact h.1 (by decide) (by decide)

/-- Sharpness witness showing that without allowability, a QC cycle chain can satisfy
`IsQCCycleChain S L` with `chainRepetition L = 2` and `¬ (chainRepetition L ∣ 5)`. -/
theorem erratum_lem3_without_allowability_counterexample :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (L : CycleChain B l),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      IsQCCycleChain S L ∧
      ¬ IsAllowableQCChain S L ∧
      chainRepetition L = 2 ∧
      ¬ (chainRepetition L ∣ m) := by
  let S : Fin 2 → Fin 3 → ZMod 5 := fun _ _ ↦ 0
  let L : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 4 :=
    mkUnivChain [0, 0, 1, 1, 0, 0, 1, 1] (by decide)
  have hqc : IsQCCycleChain S L := isQCCycleChain_of_check S L (by decide)
  have hnot : ¬ IsAllowableQCChain S L := by
    intro hallow
    have h := ((isAllowableQCChain_iff S L).mp hallow).2
      (p := 0) (q := 2) (by decide) (by decide)
    rw [qcRowDiff_eq_listRowDiff] at h
    exact h.1 (by decide) (by decide)
  have hmin : minChainPeriod L = 2 :=
    minChainPeriod_eq_of_check L (by decide) (by decide) (by decide)
  have hrep : chainRepetition L = 2 := by
    rw [chainRepetition_def, hmin]
  refine ⟨2, 3, 5, 4, inferInstance, inferInstance, fun _ ↦ Finset.univ, S, L,
    by decide, by decide, by decide, by decide, hqc, hnot, hrep, ?_⟩
  rw [hrep]
  decide

/-- Counterexample showing that even for an allowable QC cycle chain (`v = 2 < k = 3`, `m = 4`,
`l = 8`), revisiting block `(0, 0)` within one minimal period yields
`subsetPeriod 4 (blockRowSet S L 0 0 0) = 1 ≠ 2 = 4 / chainRepetition L` (while `1 ∣ 2`). -/
theorem erratum_lem3_period_equality_counterexample :
    ∃ (v k m l : ℕ) (_ : NeZero m) (_ : NeZero l)
      (B : BlockDesign v k) (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
      (r : ZMod m) (i : Fin v) (j : Fin k),
      0 < v ∧ v < k ∧ 0 < m ∧ 2 ≤ l ∧
      IsAllowableQCChain S L ∧
      chainRepetition L = 2 ∧
      (i, j) ∈ repeatedBlockSet L ∧
      subsetPeriod m (blockRowSet S L r i j) = 1 ∧
      m / chainRepetition L = 2 ∧
      subsetPeriod m (blockRowSet S L r i j) ≠ m / chainRepetition L ∧
      subsetPeriod m (blockRowSet S L r i j) ∣ m / chainRepetition L := by
  let S : Fin 2 → Fin 3 → ZMod 4 := slopeMatrixOfList [[0, 1, 1], [0, 0, 0]]
  let L : CycleChain (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) 8 :=
    mkUnivChain [0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0, 0, 1, 2] (by decide)
  have hallow : IsAllowableQCChain S L := isAllowableQCChain_of_check S L (by decide)
  have hmin : minChainPeriod L = 4 :=
    minChainPeriod_eq_of_check L (by decide) (by decide) (by decide)
  have hrep : chainRepetition L = 2 := by
    rw [chainRepetition_def, hmin]
  have hmem : ((0 : Fin 2), (0 : Fin 3)) ∈ repeatedBlockSet L := by
    rw [mem_repeatedBlockSet_iff, hmin]
    refine ⟨by decide, 0, by decide, Or.inl ?_⟩
    decide
  have hset : blockRowSet S L 0 0 0 = Finset.univ :=
    blockRowSet_eq_of_check S L 0 0 0 Finset.univ (by decide)
  have hper : subsetPeriod 4 (blockRowSet S L 0 0 0) = 1 := by
    rw [hset]
    exact subsetPeriod_eq_of_check (by decide) (by decide) (by decide)
  have hdiv : 4 / chainRepetition L = 2 := by
    rw [hrep]
  refine ⟨2, 3, 4, 8, inferInstance, inferInstance, fun _ ↦ Finset.univ, S, L, 0, 0, 0,
    by decide, by decide, by decide, by decide, hallow, hrep, hmem, hper, hdiv, ?_, ?_⟩
  · rw [hper, hdiv]
    decide
  · rw [hper, hdiv]
    decide

end ErrataCounterexamples

end Papers.arxiv_2310_12556
