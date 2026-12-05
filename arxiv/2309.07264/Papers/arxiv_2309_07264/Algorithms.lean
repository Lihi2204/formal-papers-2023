module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07264.Model

/-!
# Tropical Group Testing Algorithms (`arXiv:2309.07264v2`)

Decoding algorithms, error notions, and deterministic structural properties from Sections 3.1 and
3.3–3.6 of *Small Error Algorithms for Tropical Group Testing* by Paligadu, Johnson, and Aldridge
(`arXiv:2309.07264v2`, `revised.tex`, lines 264–529).

## Main declarations

- **Decoder API & probabilities**: `Decoder`, `outcomeMaxBound`,
  `defectiveSet`, `defectiveSetBelow`, `IsFalsePositive`, `IsFalseNegative`,
  `eq_iff_not_isFalsePositive_and_not_isFalseNegative`, `decoderErrorProb`, `decoderSuccessProb`,
  `decoderSuccessProb_add_decoderErrorProb_eq_one`,
  `decoderErrorProb_eq_bernoulliDesignMeasure_of_perm`,
  `decoderSuccessProb_eq_bernoulliDesignMeasure_of_perm`.
- **Explained tests**: `IsExplainedTest`, `IsSatisfying`,
  `unexplainedTests`.
- **Tropical COMP**: `compEstimate`, `compEstimate_isSatisfying`,
  `compEstimate_le_of_isSatisfying`, `compEstimate_not_isFalseNegative`,
  `compEstimate_defectivityLevel_one_iff`, `compEstimate_recovers_defectiveSet_not_vector_witness`,
  `exists_compEstimate_isFalsePositive`.
- **Tropical DD**: `IsSolePDInTest`, `ddEstimate`,
  `ddEstimate_not_isFalsePositive`, `ddEstimate_eq_or_eq_top`,
  `ddEstimate_eq_iff_defectiveSet_eq`, `ddEstimate_defectivityLevel_one_iff`,
  `exists_ddEstimate_isFalseNegative`, `exists_not_ddEstimate_isSatisfying`.
- **Tropical SCOMP**: `scompEstimateWith`, `scompEstimate`,
  `scompEstimateWith_isSatisfying`, `itemMaxOutcome_le_scompEstimateWith`,
  `scompEstimateWith_le_ddEstimate`, `scompEstimateWith_eq_of_ddEstimate_eq`,
  `scompEstimateWith_eq_iff_defectiveSet_eq`, `scompLiteralAllStep`,
  `exists_scompLiteralAllStep_fixed_unexplained`, `exists_scompEstimate_defectiveSet_eq_and_ne`,
  `scompEstimateWith_eq_iff_defectiveSet_eq_and_no_defective_falsePos`.
- **Comparison & worked example**:
  `exists_scompEstimate_isFalsePositive`, `exists_scompEstimate_isFalseNegative`,
  `example_algorithms_witness`.

## Formalization Notes

- **SCOMP retrieval discrepancy (`revised.tex` line 447)**: SCOMP pseudocode retrieves *all* tests
  with outcome $r$ rather than *unexplained* tests, causing non-termination
  (`scompLiteralAllStep`, `exists_scompLiteralAllStep_fixed_unexplained`).
- **SCOMP support-vs-vector discrepancy (`revised.tex` lines 461–463)**:
  $\widehat{\mathbf{U}} = \mathbf{U} \iff \widehat{\mathcal{K}} = \mathcal{K}$ holds for $d = 1$
  (`scompEstimateWith_eq_iff_defectiveSet_eq`), fails for $d \ge 2$
  (`exists_scompEstimate_defectiveSet_eq_and_ne`), and is repaired in
  `scompEstimateWith_eq_iff_defectiveSet_eq_and_no_defective_falsePos`.
-/

namespace Papers.arxiv_2309_07264

open MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

/-! ### Decoders, outcome bounds, defective sets, error predicates, COMP, and DD -/

/-- A decoding algorithm maps a `T × N` test matrix and `T` outcomes to `N` level estimates. -/
abbrev Decoder (T N : ℕ) (α : Type*) := TestMatrix T N → (Fin T → α) → (Fin N → α)

section ExposedDefs
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Highest observed outcome among tests containing item `i`, defaulting to `⊥` if untested. -/
def outcomeMaxBound {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) : α :=
  (Finset.univ.filter fun t ↦ x t i = true).sup y

/-- The defective set $\mathcal{K} = \{i : U_i < \infty\}$. -/
def defectiveSet {N : ℕ} (u : Fin N → α) : Finset (Fin N) := Finset.univ.filter fun i ↦ u i < ⊤

/-- The threshold defective set $\bigcup_{r < t} \mathcal{K}_r = \{i : U_i < t\}$. -/
def defectiveSetBelow {N : ℕ} (u : Fin N → α) (t : α) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ u i < t

/-- Test `t` is explained by estimate `v` if `testOutcome x v t = y t`. -/
def IsExplainedTest {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α)
    (t : Fin T) : Prop := testOutcome x v t = y t

/-- Decidability of `IsExplainedTest`. -/
instance instDecidableIsExplainedTest {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) (t : Fin T) : Decidable (IsExplainedTest x y v t) :=
  decidable_of_iff (testOutcome x v t = y t) Iff.rfl

/-- An estimate vector `v` is a satisfying vector if it explains every test `t`. -/
def IsSatisfying {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α) : Prop :=
  ∀ t : Fin T, IsExplainedTest x y v t

/-- Decidability of `IsSatisfying`. -/
instance instDecidableIsSatisfying {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) : Decidable (IsSatisfying x y v) :=
  decidable_of_iff (∀ t : Fin T, IsExplainedTest x y v t) Iff.rfl

/-- The finite set of tests unexplained by estimate `v`. -/
def unexplainedTests {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α) :
    Finset (Fin T) := Finset.univ.filter fun t ↦ ¬ IsExplainedTest x y v t

/-- Tropical COMP estimate: sets $\widehat{U}_i^{\mathrm{COMP}} = \mu_i$ (`outcomeMaxBound`). -/
def compEstimate {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) : α :=
  outcomeMaxBound x y i

/-- Test `t` witnesses that `i` is the unique `PD(y t)` item in `t` with `y t < ⊤`. -/
def IsSolePDInTest {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (t : Fin T) (i : Fin N) :
    Prop := y t < ⊤ ∧ x t i = true ∧ outcomeMaxBound x y i = y t ∧
  ∀ j : Fin N, x t j = true → outcomeMaxBound x y j = y t → j = i

/-- Decidability of `IsSolePDInTest`. -/
instance instDecidableIsSolePDInTest {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α)
    (t : Fin T) (i : Fin N) : Decidable (IsSolePDInTest x y t i) :=
  decidable_of_iff (y t < ⊤ ∧ x t i = true ∧ outcomeMaxBound x y i = y t ∧
    ∀ j : Fin N, x t j = true → outcomeMaxBound x y j = y t → j = i) Iff.rfl

/-- Tropical DD estimate: `outcomeMaxBound x y i` if `i` is sole `PD(y t)` in some test, else
`⊤`. -/
def ddEstimate {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) : α :=
  if ∃ t : Fin T, IsSolePDInTest x y t i then outcomeMaxBound x y i else ⊤

end ExposedDefs

/-- False positive error at item `i`: underestimation (`û i < u i`). -/
def IsFalsePositive {N : ℕ} {α : Type*} [LT α] (uHat u : Fin N → α) (i : Fin N) : Prop :=
  uHat i < u i

/-- Decidability of `IsFalsePositive`. -/
instance instDecidableIsFalsePositive {N : ℕ} {α : Type*} [LT α] [DecidableLT α]
    (uHat u : Fin N → α) (i : Fin N) : Decidable (IsFalsePositive uHat u i) :=
  decidable_of_iff (uHat i < u i) Iff.rfl

/-- False negative error at item `i`: overestimation (`u i < û i`). -/
def IsFalseNegative {N : ℕ} {α : Type*} [LT α] (uHat u : Fin N → α) (i : Fin N) : Prop :=
  u i < uHat i

/-- Decidability of `IsFalseNegative`. -/
instance instDecidableIsFalseNegative {N : ℕ} {α : Type*} [LT α] [DecidableLT α]
    (uHat u : Fin N → α) (i : Fin N) : Decidable (IsFalseNegative uHat u i) :=
  decidable_of_iff (u i < uHat i) Iff.rfl

end

public section

/-! ### Error probabilities and SCOMP definitions -/

/-- Exact-recovery error probability $\mathbb{P}(\widehat{\mathbf{U}} \neq \mathbf{U})$. -/
noncomputable def decoderErrorProb {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (dec : Decoder T N (DefectivityLevel d)) : ℝ :=
  (jointTestMeasure T hK p).real
    {ux : (Fin N → DefectivityLevel d) × TestMatrix T N | dec ux.2 (testOutcome ux.2 ux.1) ≠ ux.1}

/-- Exact-recovery success probability $\mathbb{P}(\widehat{\mathbf{U}} = \mathbf{U})$. -/
noncomputable def decoderSuccessProb {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (dec : Decoder T N (DefectivityLevel d)) : ℝ :=
  (jointTestMeasure T hK p).real
    {ux : (Fin N → DefectivityLevel d) × TestMatrix T N | dec ux.2 (testOutcome ux.2 ux.1) = ux.1}

section ScompDefs
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

private def explainableUnexplained {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) : Finset (Fin T) := (unexplainedTests x y v).filter fun t ↦
  y t < ⊤ ∧ ∃ i : Fin N, x t i = true ∧ outcomeMaxBound x y i = y t

private def scompOccurCount {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α)
    (r : α) (i : Fin N) : ℕ := ((unexplainedTests x y v).filter fun s ↦ y s = r ∧ x s i = true).card

private def scompMeasure {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ outcomeMaxBound x y i < v i).card

private def scompSelectItem {N : ℕ} (pd : Finset (Fin N)) (hpd : pd.Nonempty)
    (score prio : Fin N → ℕ) : Fin N :=
  let maxPd := pd.filter fun i ↦ score i = pd.sup' hpd score
  have hmax : maxPd.Nonempty := let ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hpd score
    ⟨i, Finset.mem_filter.mpr ⟨hi, hm.symm⟩⟩
  (maxPd.filter fun i ↦ prio i = maxPd.inf' hmax prio).min' <|
    let ⟨i, hi, hp⟩ := Finset.exists_mem_eq_inf' hmax prio
    ⟨i, Finset.mem_filter.mpr ⟨hi, hp.symm⟩⟩

private lemma scompSelectItem_spec {N : ℕ} (pd : Finset (Fin N)) (hpd : pd.Nonempty)
    (score prio : Fin N → ℕ) : let i := scompSelectItem pd hpd score prio
    i ∈ pd ∧ (∀ j ∈ pd, score j ≤ score i) ∧ (∀ j ∈ pd, score j = score i → prio i ≤ prio j) := by
  let maxPd := pd.filter fun i ↦ score i = pd.sup' hpd score
  have hmax : maxPd.Nonempty := let ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hpd score
    ⟨i, Finset.mem_filter.mpr ⟨hi, hm.symm⟩⟩
  let best := maxPd.filter fun i ↦ prio i = maxPd.inf' hmax prio
  have hbest : best.Nonempty := let ⟨i, hi, hp⟩ := Finset.exists_mem_eq_inf' hmax prio
    ⟨i, Finset.mem_filter.mpr ⟨hi, hp.symm⟩⟩
  obtain ⟨hmaxmem, hprio⟩ := Finset.mem_filter.mp (Finset.min'_mem best hbest)
  obtain ⟨hipd, hscore⟩ := Finset.mem_filter.mp hmaxmem
  exact ⟨hipd, fun j hj ↦ hscore.symm ▸ Finset.le_sup' score hj,
    fun j hj heq ↦ hprio.symm ▸ Finset.inf'_le prio (Finset.mem_filter.mpr ⟨hj, heq.trans hscore⟩)⟩

private lemma scomp_pd_nonempty {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hne : (explainableUnexplained x y v).Nonempty) :
    (Finset.univ.filter fun i : Fin N ↦ (explainableUnexplained x y v).inf' hne y < ⊤ ∧
      outcomeMaxBound x y i = (explainableUnexplained x y v).inf' hne y).Nonempty := by
  obtain ⟨t, ht, hyt⟩ := Finset.exists_mem_eq_inf' hne y
  obtain ⟨_, hlt, i, _, hi⟩ := Finset.mem_filter.mp ht
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyt ▸ hlt, hi.trans hyt.symm⟩⟩

private def scompPick {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) (hne : (explainableUnexplained x y v).Nonempty) : Fin N :=
  let r := (explainableUnexplained x y v).inf' hne y
  scompSelectItem (Finset.univ.filter fun i : Fin N ↦ r < ⊤ ∧ outcomeMaxBound x y i = r)
    (scomp_pd_nonempty hne) (scompOccurCount x y v r) prio

private lemma scompPick_spec {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) (hne : (explainableUnexplained x y v).Nonempty) :
    let r := (explainableUnexplained x y v).inf' hne y; let i := scompPick prio x y v hne
    r < ⊤ ∧ outcomeMaxBound x y i = r ∧ (∀ j : Fin N, outcomeMaxBound x y j = r →
      scompOccurCount x y v r j ≤ scompOccurCount x y v r i) ∧ (∀ j : Fin N,
      outcomeMaxBound x y j = r → scompOccurCount x y v r j = scompOccurCount x y v r i →
      prio i ≤ prio j) := by
  intro r i; let pd := Finset.univ.filter fun j : Fin N ↦ r < ⊤ ∧ outcomeMaxBound x y j = r
  obtain ⟨hi, hle, hprio⟩ :=
    scompSelectItem_spec pd (scomp_pd_nonempty hne) (scompOccurCount x y v r) prio
  have hir : r < ⊤ ∧ outcomeMaxBound x y i = r := (Finset.mem_filter.mp hi).2
  exact ⟨hir.1, hir.2, fun j hj ↦ hle j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hir.1, hj⟩),
    fun j hj heq ↦ hprio j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hir.1, hj⟩) heq⟩

private lemma scompMeasure_update_lt {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} {i : Fin N} {r : α} (hr : outcomeMaxBound x y i = r)
    (hlt : outcomeMaxBound x y i < v i) :
    scompMeasure x y (Function.update v i r) < scompMeasure x y v := by
  have hsub : (Finset.univ.filter fun j ↦ outcomeMaxBound x y j < Function.update v i r j) =
      (Finset.univ.filter fun j ↦ outcomeMaxBound x y j < v j).erase i := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hji : j = i
    · subst hji; simp [hr]
    · simp [Function.update, hji]
  rw [scompMeasure, scompMeasure, hsub]
  exact Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)

private def scompLoop {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) : Fin N → α :=
  if hne : (explainableUnexplained x y v).Nonempty then
    let r := (explainableUnexplained x y v).inf' hne y; let i := scompPick prio x y v hne
    if _hlt : outcomeMaxBound x y i < v i then scompLoop prio x y (Function.update v i r) else v
  else v
termination_by scompMeasure x y v
decreasing_by exact scompMeasure_update_lt (scompPick_spec prio x y v hne).2.1 ‹_›

/-- Tropical SCOMP estimate parameterized by tie-breaking priority `prio : Fin N → ℕ` (smaller
wins ties), starting from `ddEstimate x y`. -/
def scompEstimateWith {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α) :
    Fin N → α := scompLoop prio x y (ddEstimate x y)

/-- Canonical Tropical SCOMP estimate breaking ties by item index `Fin.val`. -/
def scompEstimate {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) : Fin N → α :=
  scompEstimateWith Fin.val x y

/-- Literal single-step greedy SCOMP update retrieving **all** tests of outcome `r` rather than
only unexplained tests of outcome `r`. -/
def scompLiteralAllStep {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α)
    (v : Fin N → α) : Fin N → α :=
  if hne : (unexplainedTests x y v).Nonempty then
    let r := (unexplainedTests x y v).inf' hne y
    let pd := Finset.univ.filter fun i : Fin N ↦ r < ⊤ ∧ outcomeMaxBound x y i = r
    if hpd : pd.Nonempty then
      let allCnt := fun i : Fin N ↦ (Finset.univ.filter fun s ↦ y s = r ∧ x s i = true).card
      Function.update v (scompSelectItem pd hpd allCnt prio) r
    else v
  else v

end ScompDefs

/-! ### `outcomeMaxBound`, `defectiveSet`, and error-predicate API -/

section BoundsAPI
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Definitional unfolding of `outcomeMaxBound`. -/
theorem outcomeMaxBound_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) :
    outcomeMaxBound x y i = (Finset.univ.filter fun t ↦ x t i = true).sup y := rfl

/-- An untested item has `outcomeMaxBound x y i = ⊥`. -/
theorem outcomeMaxBound_of_not_tested {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {i : Fin N} (h : ∀ t, x t i ≠ true) : outcomeMaxBound x y i = ⊥ := by
  rw [outcomeMaxBound_def, Finset.filter_eq_empty_iff.mpr (fun t _ ↦ h t), Finset.sup_empty]

@[simp] theorem outcomeMaxBound_testOutcome_eq {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (i : Fin N) : outcomeMaxBound x (testOutcome x u) i = itemMaxOutcome x u i := rfl

/-- Any test containing `i` has outcome at most `outcomeMaxBound x y i`. -/
theorem le_outcomeMaxBound {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α} {t : Fin T}
    {i : Fin N} (h : x t i = true) : y t ≤ outcomeMaxBound x y i :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)

@[simp, grind =] theorem outcomeMaxBound_le_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {i : Fin N} {a : α} : outcomeMaxBound x y i ≤ a ↔ ∀ t, x t i = true → y t ≤ a := by
  simp [outcomeMaxBound_def]

@[simp, grind =] theorem lt_outcomeMaxBound_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {i : Fin N} {a : α} : a < outcomeMaxBound x y i ↔ ∃ t, x t i = true ∧ a < y t := by
  simp [outcomeMaxBound_def]

/-- Non-strict lower bound characterization for `outcomeMaxBound` above `⊥`. -/
theorem le_outcomeMaxBound_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α} {i : Fin N}
    {a : α} (ha : ⊥ < a) : a ≤ outcomeMaxBound x y i ↔ ∃ t, x t i = true ∧ a ≤ y t := by
  rw [outcomeMaxBound_def, Finset.le_sup_iff ha]; simp

/-- On a nontrivial type, `outcomeMaxBound x y i = ⊤` iff `i` is in a test with outcome `⊤`. -/
theorem outcomeMaxBound_eq_top_iff [Nontrivial α] {T N : ℕ} {x : TestMatrix T N}
    {y : Fin T → α} {i : Fin N} : outcomeMaxBound x y i = ⊤ ↔ ∃ t, x t i = true ∧ y t = ⊤ := by
  rw [outcomeMaxBound_def, Finset.sup_eq_top_iff]; simp

/-- Any tested item attains `outcomeMaxBound x y i` at some test containing it. -/
theorem exists_eq_outcomeMaxBound_of_tested {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {i : Fin N} (h : ∃ t, x t i = true) : ∃ t, x t i = true ∧ y t = outcomeMaxBound x y i := by
  obtain ⟨t, ht, hyt⟩ := Finset.sup_mem_of_nonempty (f := y)
    (let ⟨t, ht⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)
  exact ⟨t, (Finset.mem_filter.mp ht).2, hyt⟩

@[simp] theorem outcomeMaxBound_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (y : Fin T → α) (i : Fin N) :
    outcomeMaxBound (fun t j ↦ x t (σ j)) y i = outcomeMaxBound x y (σ i) :=
  le_antisymm (outcomeMaxBound_le_iff.mpr fun _ ht ↦ le_outcomeMaxBound ht)
    (outcomeMaxBound_le_iff.mpr fun t ht ↦
      le_outcomeMaxBound (x := fun t j ↦ x t (σ j)) (t := t) (i := i) ht)

/-- Definitional unfolding of `defectiveSet`. -/
theorem defectiveSet_def {N : ℕ} (u : Fin N → α) :
    defectiveSet u = Finset.univ.filter fun i ↦ u i < ⊤ := rfl

@[simp, grind =] theorem mem_defectiveSet {N : ℕ} {u : Fin N → α} {i : Fin N} :
    i ∈ defectiveSet u ↔ u i < ⊤ := by simp [defectiveSet_def]

/-- `defectiveSet u` equals `defectiveSetBelow u ⊤`. -/
theorem defectiveSet_eq_defectiveSetBelow_top {N : ℕ} (u : Fin N → α) :
    defectiveSet u = defectiveSetBelow u ⊤ := rfl

/-- `defectiveSet u` equals the filter of items with `u i ≠ ⊤`. -/
theorem defectiveSet_eq_filter_ne_top {N : ℕ} (u : Fin N → α) :
    defectiveSet u = Finset.univ.filter fun i ↦ u i ≠ ⊤ := by ext i; simp [lt_top_iff_ne_top]

/-- Exact vector recovery implies defective-set recovery. -/
theorem defectiveSet_eq_of_eq {N : ℕ} {uHat u : Fin N → α} (h : uHat = u) :
    defectiveSet uHat = defectiveSet u := congrArg defectiveSet h

end BoundsAPI

/-- Definitional unfolding of `defectiveSetBelow`. -/
theorem defectiveSetBelow_def {N : ℕ} {α : Type*} [LinearOrder α] (u : Fin N → α) (t : α) :
    defectiveSetBelow u t = Finset.univ.filter fun i ↦ u i < t := rfl

@[simp, grind =] theorem mem_defectiveSetBelow {N : ℕ} {α : Type*} [LinearOrder α]
    {u : Fin N → α} {t : α} {i : Fin N} : i ∈ defectiveSetBelow u t ↔ u i < t := by
  simp [defectiveSetBelow_def]

/-- Exact vector recovery implies threshold-defective-set recovery. -/
theorem defectiveSetBelow_eq_of_eq {N : ℕ} {α : Type*} [LinearOrder α] {uHat u : Fin N → α}
    (h : uHat = u) (t : α) : defectiveSetBelow uHat t = defectiveSetBelow u t :=
  congrArg (fun v ↦ defectiveSetBelow v t) h

/-- Cardinality of `defectiveSet u` for `u ∈ defectiveVectors d N K`. -/
theorem card_defectiveSet_of_mem_defectiveVectors' {d N : ℕ} [NeZero d] {K : Fin d → ℕ}
    {u : Fin N → DefectivityLevel d} (hu : u ∈ defectiveVectors d N K) :
    (defectiveSet u).card = ∑ r, K r :=
  defectiveSet_eq_filter_ne_top u ▸ card_defectiveSet_of_mem_defectiveVectors hu

/-- Definitional unfolding of `IsFalsePositive`. -/
theorem isFalsePositive_def {N : ℕ} {α : Type*} [LT α] (uHat u : Fin N → α) (i : Fin N) :
    IsFalsePositive uHat u i = (uHat i < u i) := rfl

@[simp, grind =] theorem isFalsePositive_iff {N : ℕ} {α : Type*} [LT α] {uHat u : Fin N → α}
    {i : Fin N} : IsFalsePositive uHat u i ↔ uHat i < u i := Iff.rfl

/-- Definitional unfolding of `IsFalseNegative`. -/
theorem isFalseNegative_def {N : ℕ} {α : Type*} [LT α] (uHat u : Fin N → α) (i : Fin N) :
    IsFalseNegative uHat u i = (u i < uHat i) := rfl

@[simp, grind =] theorem isFalseNegative_iff {N : ℕ} {α : Type*} [LT α] {uHat u : Fin N → α}
    {i : Fin N} : IsFalseNegative uHat u i ↔ u i < uHat i := Iff.rfl

/-- An estimate matches `u i` iff item `i` has neither a false positive nor a false negative. -/
theorem eq_iff_not_isFalsePositive_and_not_isFalseNegative {N : ℕ} {α : Type*} [LinearOrder α]
    {uHat u : Fin N → α} {i : Fin N} :
    uHat i = u i ↔ ¬ IsFalsePositive uHat u i ∧ ¬ IsFalseNegative uHat u i := by
  simp only [isFalsePositive_iff, isFalseNegative_iff, not_lt]; exact le_antisymm_iff.trans and_comm

/-! ### Decoder error/success probabilities and permutation symmetry -/

/-- Definitional unfolding of `decoderErrorProb`. -/
theorem decoderErrorProb_def {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (dec : Decoder T N (DefectivityLevel d)) : decoderErrorProb hK p dec =
    (jointTestMeasure T hK p).real {ux | dec ux.2 (testOutcome ux.2 ux.1) ≠ ux.1} := by rfl

/-- Definitional unfolding of `decoderSuccessProb`. -/
theorem decoderSuccessProb_def {d T N : ℕ} [NeZero d] {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (dec : Decoder T N (DefectivityLevel d)) : decoderSuccessProb hK p dec =
    (jointTestMeasure T hK p).real {ux | dec ux.2 (testOutcome ux.2 ux.1) = ux.1} := by rfl

/-- Complement relation $\mathbb{P}_{\mathrm{suc}} + \mathbb{P}_{\mathrm{err}} = 1$. -/
theorem decoderSuccessProb_add_decoderErrorProb_eq_one {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (dec : Decoder T N (DefectivityLevel d)) :
    decoderSuccessProb hK p dec + decoderErrorProb hK p dec = 1 := by
  rw [decoderSuccessProb_def, decoderErrorProb_def]
  have hcompl : {ux : (Fin N → DefectivityLevel d) × TestMatrix T N |
      dec ux.2 (testOutcome ux.2 ux.1) ≠ ux.1} =
      {ux : (Fin N → DefectivityLevel d) × TestMatrix T N |
        dec ux.2 (testOutcome ux.2 ux.1) = ux.1}ᶜ := rfl
  rw [hcompl, measureReal_compl (μ := jointTestMeasure T hK p) MeasurableSet.of_discrete,
    measureReal_def (μ := jointTestMeasure T hK p) Set.univ, measure_univ, ENNReal.toReal_one]; ring

private lemma perm_comp_eq_iff {N : ℕ} {β : Type*} (σ : Equiv.Perm (Fin N)) (f g : Fin N → β) :
    f ∘ σ = g ∘ σ ↔ f = g :=
  ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ h ▸ rfl⟩

private lemma jointTestMeasure_decoder_perm_eq {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (dec : Decoder T N (DefectivityLevel d))
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
      (y : Fin T → DefectivityLevel d), dec (fun t i ↦ x t (σ i)) y = dec x y ∘ σ)
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) (R : Prop → Prop) :
    (jointTestMeasure T hK p).real {ux | R (dec ux.2 (testOutcome ux.2 ux.1) = ux.1)} =
      (bernoulliDesignMeasure T N p).real {x | R (dec x (testOutcome x u₀) = u₀)} := by
  refine jointTestMeasure_real_eq_bernoulliDesignMeasure_of_perm_invariant hK p (fun σ u x _ ↦ ?_)
    hu₀
  have htest : testOutcome (fun t i ↦ x t (σ i)) (u ∘ σ) = testOutcome x u :=
    funext fun t ↦ testOutcome_permCols σ x u t
  simp only [Set.mem_ofPred_eq, htest, hperm σ x (testOutcome x u), perm_comp_eq_iff]

/-- Symmetry reduction for `decoderErrorProb` under column-equivariant decoders. -/
theorem decoderErrorProb_eq_bernoulliDesignMeasure_of_perm {d T N : ℕ} [NeZero d] {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) (dec : Decoder T N (DefectivityLevel d))
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
      (y : Fin T → DefectivityLevel d), dec (fun t i ↦ x t (σ i)) y = dec x y ∘ σ)
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) :
    decoderErrorProb hK p dec = (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | dec x (testOutcome x u₀) ≠ u₀} :=
  decoderErrorProb_def hK p dec ▸ jointTestMeasure_decoder_perm_eq hK p dec hperm hu₀ Not

/-- Symmetry reduction for `decoderSuccessProb` under column-equivariant decoders. -/
theorem decoderSuccessProb_eq_bernoulliDesignMeasure_of_perm {d T N : ℕ} [NeZero d]
    {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) (p : unitInterval)
    (dec : Decoder T N (DefectivityLevel d))
    (hperm : ∀ (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
      (y : Fin T → DefectivityLevel d), dec (fun t i ↦ x t (σ i)) y = dec x y ∘ σ)
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) :
    decoderSuccessProb hK p dec = (bernoulliDesignMeasure T N p).real
      {x : TestMatrix T N | dec x (testOutcome x u₀) = u₀} :=
  decoderSuccessProb_def hK p dec ▸ jointTestMeasure_decoder_perm_eq hK p dec hperm hu₀ id

/-! ### Explained tests, satisfying vectors, and Tropical COMP API -/

section SatisfyingAndCompAPI
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Definitional unfolding of `IsExplainedTest`. -/
theorem isExplainedTest_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α)
    (t : Fin T) : IsExplainedTest x y v t = (testOutcome x v t = y t) := rfl

@[simp, grind =] theorem isExplainedTest_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} {t : Fin T} : IsExplainedTest x y v t ↔ testOutcome x v t = y t := Iff.rfl

/-- Definitional unfolding of `IsSatisfying`. -/
theorem isSatisfying_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α) :
    IsSatisfying x y v = ∀ t : Fin T, IsExplainedTest x y v t := rfl

@[simp, grind =] theorem isSatisfying_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} : IsSatisfying x y v ↔ ∀ t : Fin T, testOutcome x v t = y t := Iff.rfl

/-- A vector `v` is satisfying iff its simulated outcome vector equals `y`. -/
theorem isSatisfying_iff_testOutcome_eq {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} : IsSatisfying x y v ↔ testOutcome x v = y :=
  isSatisfying_iff.trans funext_iff.symm

/-- Definitional unfolding of `unexplainedTests`. -/
theorem unexplainedTests_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α) :
    unexplainedTests x y v = Finset.univ.filter fun t ↦ ¬ IsExplainedTest x y v t := rfl

@[simp, grind =] theorem mem_unexplainedTests {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} {t : Fin T} : t ∈ unexplainedTests x y v ↔ testOutcome x v t ≠ y t := by
  simp [unexplainedTests_def]

@[simp, grind =] theorem unexplainedTests_eq_empty_iff {T N : ℕ} {x : TestMatrix T N}
    {y : Fin T → α} {v : Fin N → α} : unexplainedTests x y v = ∅ ↔ IsSatisfying x y v := by
  simp [Finset.eq_empty_iff_forall_notMem, isSatisfying_iff]

/-- Every test is explained by `u` under `y = testOutcome x u`. -/
theorem isExplainedTest_testOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (t : Fin T) :
    IsExplainedTest x (testOutcome x u) u t := rfl

/-- The true defectivity vector `u` is satisfying for `y = testOutcome x u`. -/
theorem isSatisfying_testOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) :
    IsSatisfying x (testOutcome x u) u := fun _ ↦ rfl

@[simp] theorem unexplainedTests_testOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) :
    unexplainedTests x (testOutcome x u) u = ∅ :=
  unexplainedTests_eq_empty_iff.mpr (isSatisfying_testOutcome x u)

/-- Definitional unfolding of `compEstimate`. -/
theorem compEstimate_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) :
    compEstimate x y i = outcomeMaxBound x y i := rfl

@[simp] theorem compEstimate_eq_itemMaxOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (i : Fin N) : compEstimate x (testOutcome x u) i = itemMaxOutcome x u i := rfl

@[simp] theorem compEstimate_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (y : Fin T → α) (i : Fin N) :
    compEstimate (fun t j ↦ x t (σ j)) y i = compEstimate x y (σ i) :=
  outcomeMaxBound_permCols σ x y i

/-- Tropical COMP always produces a satisfying vector when `y = testOutcome x u`. -/
theorem compEstimate_testOutcome_isSatisfying {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) :
    IsSatisfying x (testOutcome x u) (compEstimate x (testOutcome x u)) := fun _ ↦
  le_antisymm (le_testOutcome_iff.mpr fun i hi ↦ (testOutcome_le hi).trans
      (compEstimate_eq_itemMaxOutcome x u i ▸ itemMaxOutcome_le x u i))
    (le_testOutcome_iff.mpr fun _ hi ↦
      compEstimate_eq_itemMaxOutcome x u _ ▸ testOutcome_le_itemMaxOutcome hi)

/-- **Tropical COMP satisfying property**: `compEstimate x y` explains all tests whenever a
satisfying vector exists. -/
theorem compEstimate_isSatisfying {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    (h : ∃ u, IsSatisfying x y u) : IsSatisfying x y (compEstimate x y) := by
  obtain ⟨u, hu⟩ := h
  rw [← isSatisfying_iff_testOutcome_eq.mp hu]; exact compEstimate_testOutcome_isSatisfying x u

/-- **Tropical COMP least satisfying vector**: `compEstimate x y` is pointwise at most any
satisfying vector `v`. -/
theorem compEstimate_le_of_isSatisfying {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hv : IsSatisfying x y v) (i : Fin N) : compEstimate x y i ≤ v i :=
  outcomeMaxBound_le_iff.mpr fun t ht ↦ isExplainedTest_iff.mp (hv t) ▸ testOutcome_le ht

/-- Upper bound `compEstimate x (testOutcome x u) i ≤ u i`. -/
theorem compEstimate_le {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    compEstimate x (testOutcome x u) i ≤ u i := itemMaxOutcome_le x u i

/-- **No false negatives for Tropical COMP**: `compEstimate` never assigns a strictly larger
level than the true vector `u`. -/
theorem compEstimate_not_isFalseNegative {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (i : Fin N) : ¬ IsFalseNegative (compEstimate x (testOutcome x u)) u i :=
  not_lt.mpr (compEstimate_le x u i)

end SatisfyingAndCompAPI

private lemma defectivityLevel_one_eq_bot_iff_ne_top (a : DefectivityLevel 1) :
    a = ⊥ ↔ a ≠ ⊤ := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe r => fin_cases r; simp [defectivityLevel_bot_eq_coe_zero]

private lemma defectivityLevel_one_lt_top_iff_eq_bot (a : DefectivityLevel 1) :
    a < ⊤ ↔ a = ⊥ := lt_top_iff_ne_top.trans (defectivityLevel_one_eq_bot_iff_ne_top a).symm

/-- Classical `d = 1` equivalence for Tropical COMP: `i` is declared defective (`⊥`) iff it
appears in no negative (`⊤`) test. -/
theorem compEstimate_defectivityLevel_one_iff {T N : ℕ} (x : TestMatrix T N)
    (y : Fin T → DefectivityLevel 1) (i : Fin N) :
    compEstimate x y i = (⊥ : DefectivityLevel 1) ↔ ∀ t, x t i = true → y t ≠ ⊤ := by
  rw [defectivityLevel_one_eq_bot_iff_ne_top, ne_eq, compEstimate_def, outcomeMaxBound_eq_top_iff]
  push Not; rfl

/-- Two-item witness showing Tropical COMP can recover `defectiveSet u` while failing to recover
the full vector `u`. -/
theorem compEstimate_recovers_defectiveSet_not_vector_witness :
    let x : TestMatrix 1 2 := ![![true, true]]
    let u : Fin 2 → DefectivityLevel 2 := ![(0 : DefectivityLevel 2), 1]
    compEstimate x (testOutcome x u) = ![(0 : DefectivityLevel 2), 0] ∧
      defectiveSet (compEstimate x (testOutcome x u)) = defectiveSet u ∧
      compEstimate x (testOutcome x u) ≠ u := by
  intro x u; have heq : compEstimate x (testOutcome x u) = ![(0 : DefectivityLevel 2), 0] := by
    ext i; fin_cases i <;> decide
  exact ⟨heq, by rw [heq]; decide, by rw [heq]; decide⟩

/-- Concrete witness showing Tropical COMP can make false positive errors. -/
theorem exists_compEstimate_isFalsePositive :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
      (i : Fin N), IsFalsePositive (compEstimate x (testOutcome x u)) u i :=
  ⟨1, 2, 1, ⟨by decide⟩, ![![true, true]], ![(0 : DefectivityLevel 1), ⊤], 1, by decide⟩

/-! ### Tropical DD API -/

section DdAPI
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Definitional unfolding of `IsSolePDInTest`. -/
theorem isSolePDInTest_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (t : Fin T)
    (i : Fin N) : IsSolePDInTest x y t i = (y t < ⊤ ∧ x t i = true ∧ outcomeMaxBound x y i = y t ∧
      ∀ j : Fin N, x t j = true → outcomeMaxBound x y j = y t → j = i) := rfl

@[simp, grind =] theorem isSolePDInTest_iff {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {t : Fin T} {i : Fin N} :
    IsSolePDInTest x y t i ↔ y t < ⊤ ∧ x t i = true ∧ outcomeMaxBound x y i = y t ∧
      ∀ j : Fin N, x t j = true → outcomeMaxBound x y j = y t → j = i := Iff.rfl

/-- Definitional unfolding of `ddEstimate`. -/
theorem ddEstimate_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) :
    ddEstimate x y i =
      if ∃ t : Fin T, IsSolePDInTest x y t i then outcomeMaxBound x y i else ⊤ := rfl

@[simp] theorem ddEstimate_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (y : Fin T → α) (i : Fin N) :
    ddEstimate (fun t j ↦ x t (σ j)) y i = ddEstimate x y (σ i) := by
  have hsole : (∃ t : Fin T, IsSolePDInTest (fun t j ↦ x t (σ j)) y t i) ↔
      ∃ t : Fin T, IsSolePDInTest x y t (σ i) := by
    refine exists_congr fun t ↦ ?_
    simp only [isSolePDInTest_iff, outcomeMaxBound_permCols]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h j hj hm ↦ by
        simpa using congrArg σ (h (σ.symm j) (by simpa using hj) (by simpa using hm)),
       fun h j hj hm ↦ σ.injective (h (σ j) hj hm)⟩
  simp only [ddEstimate_def, hsole, outcomeMaxBound_permCols]

/-- Positive-test properties for Tropical DD: every positive test contains at least one item
possibly defective at its outcome level and no item with strictly smaller upper bound. -/
theorem dd_test_properties {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) {t : Fin T}
    (ht : testOutcome x u t < ⊤) :
    (∀ i, x t i = true → ¬ u i < testOutcome x u t) ∧
      (∃ j, x t j = true ∧ u j = testOutcome x u t) ∧
      (∀ i, x t i = true → testOutcome x u t ≤ itemMaxOutcome x u i) :=
  ⟨fun _ hi hlt ↦ not_lt_of_ge (testOutcome_le hi) hlt,
   exists_eq_testOutcome_of_ne_top ht.ne, fun _ hi ↦ testOutcome_le_itemMaxOutcome hi⟩

/-- Lower bound `outcomeMaxBound x y i ≤ ddEstimate x y i` for arbitrary `y`. -/
theorem outcomeMaxBound_le_ddEstimate {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α)
    (i : Fin N) : outcomeMaxBound x y i ≤ ddEstimate x y i := by
  rw [ddEstimate_def]; split_ifs <;> [exact le_rfl; exact le_top]

/-- Lower bound `itemMaxOutcome x u i ≤ ddEstimate x (testOutcome x u) i`. -/
theorem itemMaxOutcome_le_ddEstimate {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (i : Fin N) : itemMaxOutcome x u i ≤ ddEstimate x (testOutcome x u) i :=
  outcomeMaxBound_le_ddEstimate x (testOutcome x u) i

/-- Exact per-item dichotomy for Tropical DD: for every item `i`, either `ddEstimate` equals
`u i` or `u i < ⊤` with `ddEstimate` equal to `⊤`. -/
theorem ddEstimate_eq_or_eq_top {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    ddEstimate x (testOutcome x u) i = u i ∨
      (u i < ⊤ ∧ ddEstimate x (testOutcome x u) i = ⊤) := by
  rw [ddEstimate_def]; split_ifs with hex
  · left; obtain ⟨t, htlt, _, himax, huniq⟩ := hex
    obtain ⟨_, ⟨j, hjt, hjeq⟩, hle⟩ := dd_test_properties x u htlt
    have hjmax : outcomeMaxBound x (testOutcome x u) j = testOutcome x u t := by
      rw [outcomeMaxBound_testOutcome_eq]
      exact le_antisymm (hjeq ▸ itemMaxOutcome_le x u j) (hle j hjt)
    rw [outcomeMaxBound_testOutcome_eq] at himax
    rw [outcomeMaxBound_testOutcome_eq, himax, ← hjeq, huniq j hjt hjmax]
  · by_cases hui : u i = ⊤
    · exact Or.inl hui.symm
    · exact Or.inr ⟨lt_top_iff_ne_top.mpr hui, rfl⟩

/-- Lower bound `u i ≤ ddEstimate x (testOutcome x u) i`. -/
theorem le_ddEstimate {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    u i ≤ ddEstimate x (testOutcome x u) i := by
  rcases ddEstimate_eq_or_eq_top x u i with h | ⟨_, htop⟩ <;> [exact h.ge; exact htop ▸ le_top]

/-- **No false positives for Tropical DD**: `ddEstimate` never assigns a strictly smaller
defectivity level than `u`. -/
theorem ddEstimate_not_isFalsePositive {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (i : Fin N) : ¬ IsFalsePositive (ddEstimate x (testOutcome x u)) u i :=
  not_lt.mpr (le_ddEstimate x u i)

/-- **Support-vs-vector recovery equivalence for Tropical DD**: `ddEstimate` equals `u` iff its
defective support equals `defectiveSet u`. -/
theorem ddEstimate_eq_iff_defectiveSet_eq {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) :
    ddEstimate x (testOutcome x u) = u ↔
      defectiveSet (ddEstimate x (testOutcome x u)) = defectiveSet u := by
  refine ⟨defectiveSet_eq_of_eq, fun hset ↦ funext fun i ↦ ?_⟩
  rcases ddEstimate_eq_or_eq_top x u i with h | ⟨hlt, htop⟩
  · exact h
  · exfalso; have hi : i ∈ defectiveSet (ddEstimate x (testOutcome x u)) := by
      rw [hset, mem_defectiveSet]; exact hlt
    rw [mem_defectiveSet, htop] at hi; exact lt_irrefl ⊤ hi

end DdAPI

/-- Classical `d = 1` specialization of Tropical DD for arbitrary `y`. -/
theorem ddEstimate_defectivityLevel_one_iff {T N : ℕ} (x : TestMatrix T N)
    (y : Fin T → DefectivityLevel 1) (i : Fin N) :
    ddEstimate x y i = (⊥ : DefectivityLevel 1) ↔
      ∃ t, y t = ⊥ ∧ x t i = true ∧ outcomeMaxBound x y i ≠ ⊤ ∧
        ∀ j, x t j = true → outcomeMaxBound x y j ≠ ⊤ → j = i := by
  rw [ddEstimate_def]; constructor
  · intro h; split_ifs at h with hex
    · obtain ⟨t, htlt, hti, _, huniq⟩ := hex
      have hyt : y t = ⊥ := (defectivityLevel_one_lt_top_iff_eq_bot (y t)).mp htlt
      refine ⟨t, hyt, hti, (defectivityLevel_one_eq_bot_iff_ne_top _).mp h, fun j hjt hjne ↦ ?_⟩
      exact huniq j hjt (((defectivityLevel_one_eq_bot_iff_ne_top _).mpr hjne).trans hyt.symm)
    · exact absurd h top_ne_bot
  · rintro ⟨t, hyt, hti, hine, huniq⟩
    have hibot : outcomeMaxBound x y i = ⊥ := (defectivityLevel_one_eq_bot_iff_ne_top _).mpr hine
    have hex : ∃ s, IsSolePDInTest x y s i := by
      refine ⟨t, (defectivityLevel_one_lt_top_iff_eq_bot (y t)).mpr hyt, hti, hibot.trans hyt.symm,
        fun j hjt hjmax ↦ huniq j hjt ?_⟩
      rw [hjmax, hyt]; exact bot_ne_top
    split_ifs; exact hibot

/-- Classical `d = 1` specialization of Tropical DD on `y = testOutcome x u`. -/
theorem ddEstimate_testOutcome_defectivityLevel_one_iff {T N : ℕ} (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel 1) (i : Fin N) :
    ddEstimate x (testOutcome x u) i = (⊥ : DefectivityLevel 1) ↔
      ∃ t, testOutcome x u t = ⊥ ∧ x t i = true ∧
        ∀ j, x t j = true → itemMaxOutcome x u j ≠ ⊤ → j = i := by
  rw [ddEstimate_defectivityLevel_one_iff]
  refine ⟨fun ⟨t, ht, hti, _, huniq⟩ ↦ ⟨t, ht, hti, fun j hj hne ↦ huniq j hj (by simpa)⟩, ?_⟩
  rintro ⟨t, ht, hti, huniq⟩
  obtain ⟨j, hjt, hjeq⟩ := exists_eq_testOutcome_of_ne_top (ht ▸ bot_ne_top)
  have hjne : itemMaxOutcome x u j ≠ ⊤ := fun htop ↦ by
    have hjtop : itemMaxOutcome x u j ≤ u j := itemMaxOutcome_le x u j
    rw [htop, hjeq, ht] at hjtop; exact absurd (top_le_iff.mp hjtop) bot_ne_top
  refine ⟨t, ht, hti, ?_, fun k hk hkne ↦ huniq k hk (by simpa using hkne)⟩
  simpa [← huniq j hjt hjne] using hjne

/-- Concrete witness showing Tropical DD can make false negative errors. -/
theorem exists_ddEstimate_isFalseNegative :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
      (i : Fin N), IsFalseNegative (ddEstimate x (testOutcome x u)) u i :=
  ⟨1, 2, 1, ⟨by decide⟩, ![![true, true]], ![(0 : DefectivityLevel 1), 0], 0, by decide⟩

/-- Concrete witness showing the Tropical DD estimate need not be a satisfying vector. -/
theorem exists_not_ddEstimate_isSatisfying :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d),
      ¬ IsSatisfying x (testOutcome x u) (ddEstimate x (testOutcome x u)) :=
  ⟨1, 2, 1, ⟨by decide⟩, ![![true, true]], ![(0 : DefectivityLevel 1), 0], by decide⟩

/-! ### Tropical SCOMP API -/

section ScompAPI
variable {α : Type*} [LinearOrder α] [BoundedOrder α]

private lemma scompOccurCount_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) (v : Fin N → α)
    (r : α) (i : Fin N) : scompOccurCount x y v r i =
      ((unexplainedTests x y v).filter fun s ↦ y s = r ∧ x s i = true).card := rfl

private lemma scomp_explainableUnexplained_eq {T N : ℕ} {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hbound : ∀ j, outcomeMaxBound x y j ≤ v j)
    (hsat : ∃ u, IsSatisfying x y u) : explainableUnexplained x y v = unexplainedTests x y v := by
  ext t; simp only [explainableUnexplained, Finset.mem_filter, and_iff_left_iff_imp]
  intro ht; rw [mem_unexplainedTests] at ht
  have hlt : y t < ⊤ := by
    by_contra hnot; rw [not_lt, top_le_iff] at hnot; apply ht; rw [hnot, testOutcome_eq_top_iff]
    intro j hj; have hle := (le_outcomeMaxBound hj).trans (hbound j)
    rw [hnot] at hle; exact top_le_iff.mp hle
  obtain ⟨u, hu⟩ := hsat; have hy := isSatisfying_iff_testOutcome_eq.mp hu
  obtain ⟨i, hti, hui⟩ := exists_eq_testOutcome_of_ne_top (hy ▸ hlt.ne)
  exact ⟨hlt, i, hti, le_antisymm (hy ▸ hui ▸ itemMaxOutcome_le x u i) (le_outcomeMaxBound hti)⟩

private lemma scomp_hlt_of_bound {T N : ℕ} (prio : Fin N → ℕ) {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hbound : ∀ j, outcomeMaxBound x y j ≤ v j)
    (hne : (explainableUnexplained x y v).Nonempty) :
    outcomeMaxBound x y (scompPick prio x y v hne) < v (scompPick prio x y v hne) := by
  set r := (explainableUnexplained x y v).inf' hne y; set i := scompPick prio x y v hne
  have hspec := scompPick_spec prio x y v hne
  obtain ⟨t, ht, hyt⟩ := Finset.exists_mem_eq_inf' hne y
  obtain ⟨htunexp, _, j, htj, hjmax⟩ := Finset.mem_filter.mp ht
  have hpos : 1 ≤ scompOccurCount x y v r j := Finset.card_pos.mpr
    ⟨t, Finset.mem_filter.mpr ⟨htunexp, hyt.symm, htj⟩⟩
  obtain ⟨s, hs⟩ := Finset.card_pos.mp
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos.trans (hspec.2.2.1 j (hjmax.trans hyt.symm))))
  obtain ⟨hsunexp, hys, hsi⟩ := Finset.mem_filter.mp hs; rw [mem_unexplainedTests] at hsunexp
  have hle : r ≤ testOutcome x v s := le_testOutcome_iff.mpr fun k hk ↦ by
    have hlk := (le_outcomeMaxBound hk).trans (hbound k); rwa [hys] at hlk
  exact hspec.2.1.symm ▸
    lt_of_lt_of_le (lt_of_le_of_ne hle (hys ▸ hsunexp.symm)) (testOutcome_le hsi)

private lemma scompLoop_done {T N : ℕ} (prio : Fin N → ℕ) {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hempty : explainableUnexplained x y v = ∅) : scompLoop prio x y v = v := by
  rw [scompLoop]; split_ifs with hne
  · exact absurd (hempty ▸ hne) Finset.not_nonempty_empty
  · rfl

private lemma scompLoop_step {T N : ℕ} (prio : Fin N → ℕ) {x : TestMatrix T N} {y : Fin T → α}
    {v : Fin N → α} (hbound : ∀ j, outcomeMaxBound x y j ≤ v j)
    (hne : (explainableUnexplained x y v).Nonempty) :
    scompLoop prio x y v = scompLoop prio x y (Function.update v
      (scompPick prio x y v hne) ((explainableUnexplained x y v).inf' hne y)) := by
  rw [scompLoop]; simp only [hne, ↓reduceDIte, scomp_hlt_of_bound prio hbound hne]

private lemma scompLoop_le {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N) (y : Fin T → α) :
    ∀ n v, scompMeasure x y v = n → ∀ j, scompLoop prio x y v j ≤ v j := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn j; by_cases hne : (explainableUnexplained x y v).Nonempty
    · by_cases hlt : outcomeMaxBound x y (scompPick prio x y v hne) < v (scompPick prio x y v hne)
      · rw [scompLoop]; simp only [hne, hlt, ↓reduceDIte]
        set r := (explainableUnexplained x y v).inf' hne y; set i := scompPick prio x y v hne
        have hir : outcomeMaxBound x y i = r := (scompPick_spec prio x y v hne).2.1
        have hv' : ∀ k, Function.update v i r k ≤ v k := fun k ↦ by
          by_cases hk : k = i
          · subst hk; simp only [Function.update_self]; exact (hir ▸ hlt).le
          · simp [Function.update_of_ne hk]
        exact (ih _ (hn ▸ scompMeasure_update_lt hir hlt) _ rfl j).trans (hv' j)
      · rw [scompLoop]; simp only [hne, hlt, ↓reduceDIte]; exact le_rfl
    · rw [scompLoop]; simp only [hne, ↓reduceDIte]; exact le_rfl

private lemma scompLoop_invariants {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N)
    (y : Fin T → α) :
    ∀ n v, scompMeasure x y v = n → (∀ j, outcomeMaxBound x y j ≤ v j) →
      (∀ j, outcomeMaxBound x y j ≤ scompLoop prio x y v j) ∧
        explainableUnexplained x y (scompLoop prio x y v) = ∅ ∧
        (∀ j, scompLoop prio x y v j = outcomeMaxBound x y j ∨ scompLoop prio x y v j = v j) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn hbound; by_cases hne : (explainableUnexplained x y v).Nonempty
    · set r := (explainableUnexplained x y v).inf' hne y; set i := scompPick prio x y v hne
      set v' := Function.update v i r
      have hir : outcomeMaxBound x y i = r := (scompPick_spec prio x y v hne).2.1
      have hlt : outcomeMaxBound x y i < v i := scomp_hlt_of_bound prio hbound hne
      have hbound' : ∀ j, outcomeMaxBound x y j ≤ v' j := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [v', Function.update_self, hir, le_rfl]
        · simpa [v', Function.update_of_ne hj] using hbound j
      obtain ⟨hb', he', hcases'⟩ := ih _ (hn ▸ scompMeasure_update_lt hir hlt) v' rfl hbound'
      rw [scompLoop_step prio hbound hne]; refine ⟨hb', he', fun j ↦ ?_⟩
      rcases hcases' j with hmax | hv'j
      · exact Or.inl hmax
      · by_cases hj : j = i
        · subst hj; left; dsimp only [v'] at hv'j; rw [hv'j, Function.update_self, hir]
        · right; simpa [v', Function.update_of_ne hj] using hv'j
    · have hempty : explainableUnexplained x y v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [scompLoop_done prio hempty]; exact ⟨hbound, hempty, fun _ ↦ Or.inr rfl⟩

/-- Definitional unfolding of `scompEstimate`. -/
theorem scompEstimate_def {T N : ℕ} (x : TestMatrix T N) (y : Fin T → α) :
    scompEstimate x y = scompEstimateWith Fin.val x y := by rfl

/-- Lower bound `outcomeMaxBound x y i ≤ scompEstimateWith prio x y i`. -/
theorem outcomeMaxBound_le_scompEstimateWith {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N)
    (y : Fin T → α) (i : Fin N) : outcomeMaxBound x y i ≤ scompEstimateWith prio x y i :=
  (scompLoop_invariants prio x y _ (ddEstimate x y) rfl (outcomeMaxBound_le_ddEstimate x y)).1 i

/-- Lower bound `itemMaxOutcome x u i ≤ scompEstimateWith prio x (testOutcome x u) i`. -/
theorem itemMaxOutcome_le_scompEstimateWith {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N)
    (u : Fin N → α) (i : Fin N) :
    itemMaxOutcome x u i ≤ scompEstimateWith prio x (testOutcome x u) i :=
  outcomeMaxBound_le_scompEstimateWith prio x _ i

/-- Upper bound `scompEstimateWith prio x y i ≤ ddEstimate x y i`. -/
theorem scompEstimateWith_le_ddEstimate {T N : ℕ} (prio : Fin N → ℕ) (x : TestMatrix T N)
    (y : Fin T → α) (i : Fin N) : scompEstimateWith prio x y i ≤ ddEstimate x y i :=
  scompLoop_le prio x y _ (ddEstimate x y) rfl i

/-- Every coordinate of `scompEstimateWith` equals either `outcomeMaxBound x y i` or `⊤`. -/
theorem scompEstimateWith_eq_outcomeMaxBound_or_top {T N : ℕ} (prio : Fin N → ℕ)
    (x : TestMatrix T N) (y : Fin T → α) (i : Fin N) :
    scompEstimateWith prio x y i = outcomeMaxBound x y i ∨ scompEstimateWith prio x y i = ⊤ := by
  rcases (scompLoop_invariants prio x y _ (ddEstimate x y) rfl
    (outcomeMaxBound_le_ddEstimate x y)).2.2 i with hmax | hdd
  · exact Or.inl hmax
  · change scompEstimateWith prio x y i = ddEstimate x y i at hdd
    rw [hdd, ddEstimate_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- On `y = testOutcome x u`, `scompEstimateWith` equals either `itemMaxOutcome x u i` or `⊤`. -/
theorem scompEstimateWith_eq_itemMaxOutcome_or_top {T N : ℕ} (prio : Fin N → ℕ)
    (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    scompEstimateWith prio x (testOutcome x u) i = itemMaxOutcome x u i ∨
      scompEstimateWith prio x (testOutcome x u) i = ⊤ := by
  simpa [outcomeMaxBound_testOutcome_eq] using
    scompEstimateWith_eq_outcomeMaxBound_or_top prio x (testOutcome x u) i

/-- **Tropical SCOMP is satisfying**: whenever `y` admits a satisfying vector,
`scompEstimateWith prio x y` explains all tests. -/
theorem scompEstimateWith_isSatisfying {T N : ℕ} (prio : Fin N → ℕ) {x : TestMatrix T N}
    {y : Fin T → α} (h : ∃ u, IsSatisfying x y u) :
    IsSatisfying x y (scompEstimateWith prio x y) := by
  obtain ⟨hb, hex, _⟩ := scompLoop_invariants prio x y _ (ddEstimate x y) rfl
    (outcomeMaxBound_le_ddEstimate x y)
  change ∀ j, outcomeMaxBound x y j ≤ scompEstimateWith prio x y j at hb
  change explainableUnexplained x y (scompEstimateWith prio x y) = ∅ at hex
  rw [← unexplainedTests_eq_empty_iff, ← scomp_explainableUnexplained_eq hb h]; exact hex

/-- On `y = testOutcome x u`, `scompEstimateWith prio x (testOutcome x u)` is satisfying. -/
theorem scompEstimateWith_testOutcome_isSatisfying {T N : ℕ} (prio : Fin N → ℕ)
    (x : TestMatrix T N) (u : Fin N → α) :
    IsSatisfying x (testOutcome x u) (scompEstimateWith prio x (testOutcome x u)) :=
  scompEstimateWith_isSatisfying prio ⟨u, isSatisfying_testOutcome x u⟩

/-- If Tropical DD recovers `u`, then `scompEstimateWith` also recovers `u`. -/
theorem scompEstimateWith_eq_of_ddEstimate_eq {T N : ℕ} (prio : Fin N → ℕ)
    {x : TestMatrix T N} {u : Fin N → α} (hdd : ddEstimate x (testOutcome x u) = u) :
    scompEstimateWith prio x (testOutcome x u) = u := by
  change scompLoop prio x (testOutcome x u) (ddEstimate x (testOutcome x u)) = u
  rw [hdd]; apply scompLoop_done; ext t; simp [explainableUnexplained, unexplainedTests_testOutcome]

/-- Exact characterization of vector recovery for `scompEstimateWith` via support recovery
together with absence of false positives among true defectives. -/
theorem scompEstimateWith_eq_iff_defectiveSet_eq_and_no_defective_falsePos {T N : ℕ}
    (prio : Fin N → ℕ) (x : TestMatrix T N) (u : Fin N → α) :
    scompEstimateWith prio x (testOutcome x u) = u ↔
      defectiveSet (scompEstimateWith prio x (testOutcome x u)) = defectiveSet u ∧
        ∀ i, u i < ⊤ → ¬ IsFalsePositive (scompEstimateWith prio x (testOutcome x u)) u i := by
  constructor
  · intro heq; refine ⟨defectiveSet_eq_of_eq heq, fun i _ hfp ↦ ?_⟩
    rw [isFalsePositive_iff, heq] at hfp; exact lt_irrefl _ hfp
  · rintro ⟨hset, hnofp⟩; funext i
    by_cases hui : u i < ⊤
    · have hi : i ∈ defectiveSet (scompEstimateWith prio x (testOutcome x u)) := by
        rw [hset, mem_defectiveSet]; exact hui
      rw [mem_defectiveSet] at hi
      rcases scompEstimateWith_eq_itemMaxOutcome_or_top prio x u i with hmax | htop
      · exact le_antisymm (hmax ▸ itemMaxOutcome_le x u i) (not_lt.mp (hnofp i hui))
      · exact absurd (htop ▸ hi) (lt_irrefl ⊤)
    · have hni : i ∉ defectiveSet (scompEstimateWith prio x (testOutcome x u)) := by
        rw [hset, mem_defectiveSet]; exact hui
      rw [mem_defectiveSet, not_lt, top_le_iff] at hni
      exact hni.trans (top_le_iff.mp (not_lt.mp hui)).symm

end ScompAPI

/-- Classical `d = 1` equivalence for Tropical SCOMP. -/
theorem scompEstimateWith_eq_iff_defectiveSet_eq {T N : ℕ} (prio : Fin N → ℕ)
    (x : TestMatrix T N) (u : Fin N → DefectivityLevel 1) :
    scompEstimateWith prio x (testOutcome x u) = u ↔
      defectiveSet (scompEstimateWith prio x (testOutcome x u)) = defectiveSet u := by
  rw [scompEstimateWith_eq_iff_defectiveSet_eq_and_no_defective_falsePos]
  refine ⟨fun h ↦ h.1, fun hset ↦ ⟨hset, fun i hui hfp ↦ ?_⟩⟩
  have hbot : u i = ⊥ := (defectivityLevel_one_lt_top_iff_eq_bot (u i)).mp hui
  rw [isFalsePositive_iff, hbot] at hfp; exact not_lt_bot hfp

/-! ### SCOMP counterexamples, comparison table witnesses, and worked example -/

private lemma scompPick_eq_of_lt {T N : ℕ} {α : Type*} [LinearOrder α] [BoundedOrder α]
    (prio : Fin N → ℕ) {x : TestMatrix T N} {y : Fin T → α} {v : Fin N → α}
    (hne : (explainableUnexplained x y v).Nonempty) {i₀ : Fin N}
    (hmax0 : outcomeMaxBound x y i₀ = (explainableUnexplained x y v).inf' hne y)
    (hlt : ∀ j, j ≠ i₀ →
      scompOccurCount x y v ((explainableUnexplained x y v).inf' hne y) j <
        scompOccurCount x y v ((explainableUnexplained x y v).inf' hne y) i₀) :
    scompPick prio x y v hne = i₀ := by
  by_contra hne0
  exact absurd ((scompPick_spec prio x y v hne).2.2.1 i₀ hmax0) (Nat.not_le_of_lt (hlt _ hne0))

private def erratum1aX : TestMatrix 3 4 :=
  ![![true, true, false, false], ![true, false, false, false], ![false, false, true, true]]

private lemma erratum1a_step (prio : Fin 4 → ℕ) :
    let u : Fin 4 → DefectivityLevel 1 := ![(0 : DefectivityLevel 1), ⊤, 0, ⊤]
    let v := ddEstimate erratum1aX (testOutcome erratum1aX u)
    scompLiteralAllStep prio erratum1aX (testOutcome erratum1aX u) v = v := by
  intro u v; have hv : v = ![(0 : DefectivityLevel 1), ⊤, ⊤, ⊤] := by ext i; fin_cases i <;> decide
  have hy : testOutcome erratum1aX u = ![0, 0, 0] := by ext s; fin_cases s <;> decide
  let y₀ : Fin 3 → DefectivityLevel 1 := ![0, 0, 0]
  have hun : unexplainedTests erratum1aX y₀ v = {2} := by rw [hv]; ext s; fin_cases s <;> decide
  have hne : (unexplainedTests erratum1aX y₀ v).Nonempty := ⟨2, by rw [hun]; simp⟩
  have hr : (unexplainedTests erratum1aX y₀ v).inf' hne y₀ = 0 := by simp [hun, y₀]
  rw [hy]; change scompLiteralAllStep prio erratum1aX y₀ v = v
  rw [scompLiteralAllStep]; split_ifs; dsimp only; split_ifs with hpd
  · revert hpd; rw [hr]; intro hpd
    let pd := Finset.univ.filter fun i : Fin 4 ↦ (0 : DefectivityLevel 1) < ⊤ ∧
      outcomeMaxBound erratum1aX y₀ i = 0
    let allCnt := fun i : Fin 4 ↦ (Finset.univ.filter fun s : Fin 3 ↦
      y₀ s = 0 ∧ erratum1aX s i = true).card
    have hsum : ∀ j : Fin 4, allCnt j = (if erratum1aX 0 j = true then 1 else 0) +
        (if erratum1aX 1 j = true then 1 else 0) + (if erratum1aX 2 j = true then 1 else 0) :=
      fun j ↦ by dsimp only [allCnt]; rw [Finset.card_filter, Fin.sum_univ_three]; simp [y₀]
    have hc0 : allCnt 0 = 2 := by rw [hsum 0]; decide
    have hle := (scompSelectItem_spec pd hpd allCnt prio).2.1 0 (by decide)
    rw [hc0] at hle
    have hlt0 : ∀ j : Fin 4, j ≠ 0 → allCnt j < 2 := fun j hj ↦ by
      rw [hsum j]; fin_cases j <;> first | exact absurd rfl hj | decide
    have hi0 : scompSelectItem pd hpd allCnt prio = 0 := by
      by_contra hne0; exact absurd hle (Nat.not_le_of_lt (hlt0 _ hne0))
    change Function.update v (scompSelectItem pd hpd allCnt prio) 0 = v
    rw [hi0, hv]; ext k; fin_cases k <;> simp [Function.update]
  · rfl

/-- Counterexample showing that retrieving *all* tests with outcome `r` (`scompLiteralAllStep`)
can fix `v = ddEstimate x y` under every tie-breaking priority while an unexplained test remains. -/
theorem exists_scompLiteralAllStep_fixed_unexplained :
    let x : TestMatrix 3 4 :=
      ![![true, true, false, false], ![true, false, false, false], ![false, false, true, true]]
    let u : Fin 4 → DefectivityLevel 1 := ![(0 : DefectivityLevel 1), ⊤, 0, ⊤]
    let v := ddEstimate x (testOutcome x u)
    (unexplainedTests x (testOutcome x u) v).Nonempty ∧ ¬ IsSatisfying x (testOutcome x u) v ∧
      ∀ prio : Fin 4 → ℕ, ∀ n : ℕ, (scompLiteralAllStep prio x (testOutcome x u))^[n] v = v := by
  intro x u v
  have hv : v = ![(0 : DefectivityLevel 1), ⊤, ⊤, ⊤] := by ext i; fin_cases i <;> decide
  have hun : unexplainedTests x (testOutcome x u) v = {2} := by rw [hv]; decide
  refine ⟨⟨2, by rw [hun]; simp⟩, by rw [← unexplainedTests_eq_empty_iff, hun]; decide,
    fun prio n ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; exact erratum1a_step prio

private def erratum1bX : TestMatrix 10 7 :=
  ![![true, false, true, false, false, false, false],
    ![true, false, true, true, false, false, false],
    ![true, false, true, false, true, false, false],
    ![false, true, true, false, false, false, false],
    ![false, true, true, true, false, false, false],
    ![false, true, true, false, true, false, false],
    ![true, false, false, true, false, false, false],
    ![true, false, false, false, false, true, false],
    ![false, true, false, false, true, false, false],
    ![false, true, false, false, false, false, true]]

private lemma erratum1b_eval (prio : Fin 7 → ℕ) :
    let u : Fin 7 → DefectivityLevel 2 := ![(0 : DefectivityLevel 2), 0, 1, ⊤, ⊤, ⊤, ⊤]
    scompEstimateWith prio erratum1bX (testOutcome erratum1bX u) =
      ![(0 : DefectivityLevel 2), 0, 0, ⊤, ⊤, ⊤, ⊤] := by
  intro u; let y₀ : Fin 10 → DefectivityLevel 2 := fun _ ↦ 0
  have hy : testOutcome erratum1bX u = y₀ := funext fun s ↦ by fin_cases s <;> decide
  have hxcol : ∀ j : Fin 7, ∃ t : Fin 10, erratum1bX t j = true := fun j ↦ by
    fin_cases j <;> [exact ⟨0, by decide⟩; exact ⟨3, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨2, by decide⟩; exact ⟨7, by decide⟩; exact ⟨9, by decide⟩]
  have hmax : ∀ j : Fin 7, outcomeMaxBound erratum1bX y₀ j = 0 := fun j ↦ by
    obtain ⟨t, ht⟩ := hxcol j
    exact le_antisymm (outcomeMaxBound_le_iff.mpr fun _ _ ↦ le_rfl)
      (le_outcomeMaxBound (y := y₀) ht)
  let v₀ : Fin 7 → DefectivityLevel 2 := ![⊤, ⊤, ⊤, ⊤, ⊤, ⊤, ⊤]
  let v₁ : Fin 7 → DefectivityLevel 2 := ![⊤, ⊤, 0, ⊤, ⊤, ⊤, ⊤]
  let v₂a : Fin 7 → DefectivityLevel 2 := ![0, ⊤, 0, ⊤, ⊤, ⊤, ⊤]
  let v₂b : Fin 7 → DefectivityLevel 2 := ![⊤, 0, 0, ⊤, ⊤, ⊤, ⊤]
  let v₃ : Fin 7 → DefectivityLevel 2 := ![(0 : DefectivityLevel 2), 0, 0, ⊤, ⊤, ⊤, ⊤]
  have hdd : ddEstimate erratum1bX y₀ = v₀ := by ext j; fin_cases j <;> decide
  have hex_eq : ∀ v, (∀ j, outcomeMaxBound erratum1bX y₀ j ≤ v j) →
      explainableUnexplained erratum1bX y₀ v = unexplainedTests erratum1bX y₀ v := fun v hb ↦
    scomp_explainableUnexplained_eq hb ⟨fun _ ↦ 0, fun t ↦ by fin_cases t <;> decide⟩
  have hb : ∀ v : Fin 7 → DefectivityLevel 2, ∀ j, outcomeMaxBound erratum1bX y₀ j ≤ v j :=
    fun v j ↦ by rw [hmax j]; exact bot_le
  have hu0_eq : unexplainedTests erratum1bX y₀ v₀ = Finset.univ := by ext s; fin_cases s <;> decide
  have hu1_eq : unexplainedTests erratum1bX y₀ v₁ = {6, 7, 8, 9} := by ext s; fin_cases s <;> decide
  have hu2a_eq : unexplainedTests erratum1bX y₀ v₂a = {8, 9} := by ext s; fin_cases s <;> decide
  have hu2b_eq : unexplainedTests erratum1bX y₀ v₂b = {6, 7} := by ext s; fin_cases s <;> decide
  have hu3_eq : unexplainedTests erratum1bX y₀ v₃ = ∅ := by ext s; fin_cases s <;> decide
  have inf_zero : ∀ {v} (h : (explainableUnexplained erratum1bX y₀ v).Nonempty),
      (explainableUnexplained erratum1bX y₀ v).inf' h y₀ = 0 := fun h ↦ by
    obtain ⟨t, _, hyt⟩ := Finset.exists_mem_eq_inf' h y₀; exact hyt
  have hne0 : (explainableUnexplained erratum1bX y₀ v₀).Nonempty := by
    rw [hex_eq v₀ (hb v₀), hu0_eq]; exact ⟨0, by simp⟩
  have hne1 : (explainableUnexplained erratum1bX y₀ v₁).Nonempty := by
    rw [hex_eq v₁ (hb v₁), hu1_eq]; exact ⟨6, by simp⟩
  have hne2a : (explainableUnexplained erratum1bX y₀ v₂a).Nonempty := by
    rw [hex_eq v₂a (hb v₂a), hu2a_eq]; exact ⟨8, by simp⟩
  have hne2b : (explainableUnexplained erratum1bX y₀ v₂b).Nonempty := by
    rw [hex_eq v₂b (hb v₂b), hu2b_eq]; exact ⟨6, by simp⟩
  have hi0 : scompPick prio erratum1bX y₀ v₀ hne0 = 2 := by
    refine scompPick_eq_of_lt prio hne0 (by rw [inf_zero hne0, hmax]) fun j hj ↦ ?_
    rw [inf_zero hne0, scompOccurCount_def, scompOccurCount_def, hu0_eq]
    fin_cases j <;> first | exact absurd rfl hj | decide
  have hi1 : scompPick prio erratum1bX y₀ v₁ hne1 = 0 ∨
      scompPick prio erratum1bX y₀ v₁ hne1 = 1 := by
    have hge := (scompPick_spec prio erratum1bX y₀ v₁ hne1).2.2.1 0 (by rw [inf_zero hne1, hmax])
    rw [inf_zero hne1, scompOccurCount_def, scompOccurCount_def, hu1_eq,
      Finset.card_filter, Finset.card_filter] at hge
    have hsum : ∀ j : Fin 7, (∑ a ∈ ({6, 7, 8, 9} : Finset (Fin 10)),
        if y₀ a = 0 ∧ erratum1bX a j = true then 1 else 0) =
        (if erratum1bX 6 j = true then 1 else 0) + (if erratum1bX 7 j = true then 1 else 0) +
          (if erratum1bX 8 j = true then 1 else 0) +
          (if erratum1bX 9 j = true then 1 else 0) := fun j ↦ by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]; simp [y₀]; ring
    rw [hsum 0, hsum _] at hge
    have hc0 : (if erratum1bX 6 0 = true then 1 else 0) +
        (if erratum1bX 7 0 = true then 1 else 0) + (if erratum1bX 8 0 = true then 1 else 0) +
        (if erratum1bX 9 0 = true then 1 else 0) = 2 := by decide
    have hlt1 : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → (if erratum1bX 6 j = true then 1 else 0) +
        (if erratum1bX 7 j = true then 1 else 0) + (if erratum1bX 8 j = true then 1 else 0) +
        (if erratum1bX 9 j = true then 1 else 0) < 2 := fun j h0 h1 ↦ by
      fin_cases j <;> first | exact absurd rfl h0 | exact absurd rfl h1 | decide
    by_contra hnot; push Not at hnot
    exact absurd hge (Nat.not_le_of_lt (by rw [hc0]; exact hlt1 _ hnot.1 hnot.2))
  have hi2a : scompPick prio erratum1bX y₀ v₂a hne2a = 1 := by
    refine scompPick_eq_of_lt prio hne2a (by rw [inf_zero hne2a, hmax]) fun j hj ↦ ?_
    rw [inf_zero hne2a, scompOccurCount_def, scompOccurCount_def, hu2a_eq,
      Finset.card_filter, Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases j <;> first | exact absurd rfl hj | decide
  have hi2b : scompPick prio erratum1bX y₀ v₂b hne2b = 0 := by
    refine scompPick_eq_of_lt prio hne2b (by rw [inf_zero hne2b, hmax]) fun j hj ↦ ?_
    rw [inf_zero hne2b, scompOccurCount_def, scompOccurCount_def, hu2b_eq,
      Finset.card_filter, Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    fin_cases j <;> first | exact absurd rfl hj | decide
  rw [hy]; change scompLoop prio erratum1bX y₀ (ddEstimate erratum1bX y₀) = v₃; rw [hdd]
  rw [scompLoop_step prio (hb v₀) hne0,
    show Function.update v₀ (scompPick prio erratum1bX y₀ v₀ hne0) _ = v₁ by
      rw [hi0, inf_zero hne0]; ext k; fin_cases k <;> simp [v₀, v₁, Function.update],
    scompLoop_step prio (hb v₁) hne1]
  rcases hi1 with h0 | h1
  · rw [show Function.update v₁ (scompPick prio erratum1bX y₀ v₁ hne1) _ = v₂a by
        rw [h0, inf_zero hne1]; ext k; fin_cases k <;> simp [v₁, v₂a, Function.update],
      scompLoop_step prio (hb v₂a) hne2a,
      show Function.update v₂a (scompPick prio erratum1bX y₀ v₂a hne2a) _ = v₃ by
        rw [hi2a, inf_zero hne2a]; ext k; fin_cases k <;> simp [v₂a, v₃, Function.update]]
    exact scompLoop_done prio (by rw [hex_eq v₃ (hb v₃), hu3_eq])
  · rw [show Function.update v₁ (scompPick prio erratum1bX y₀ v₁ hne1) _ = v₂b by
        rw [h1, inf_zero hne1]; ext k; fin_cases k <;> simp [v₁, v₂b, Function.update],
      scompLoop_step prio (hb v₂b) hne2b,
      show Function.update v₂b (scompPick prio erratum1bX y₀ v₂b hne2b) _ = v₃ by
        rw [hi2b, inf_zero hne2b]; ext k; fin_cases k <;> simp [v₂b, v₃, Function.update]]
    exact scompLoop_done prio (by rw [hex_eq v₃ (hb v₃), hu3_eq])

/-- Counterexample at `d = 2` (`7` items, `10` tests, `u = ![0, 0, 1, ⊤, ⊤, ⊤, ⊤]`): for every
tie-breaking priority `prio`, `scompEstimateWith` recovers `defectiveSet u = {0, 1, 2}` yet
outputs `![0, 0, 0, ⊤, ⊤, ⊤, ⊤] ≠ u`. -/
theorem exists_scompEstimate_defectiveSet_eq_and_ne :
    let x : TestMatrix 10 7 :=
      ![![true, false, true, false, false, false, false],
        ![true, false, true, true, false, false, false],
        ![true, false, true, false, true, false, false],
        ![false, true, true, false, false, false, false],
        ![false, true, true, true, false, false, false],
        ![false, true, true, false, true, false, false],
        ![true, false, false, true, false, false, false],
        ![true, false, false, false, false, true, false],
        ![false, true, false, false, true, false, false],
        ![false, true, false, false, false, false, true]]
    let u : Fin 7 → DefectivityLevel 2 := ![(0 : DefectivityLevel 2), 0, 1, ⊤, ⊤, ⊤, ⊤]
    ∀ prio : Fin 7 → ℕ,
      defectiveSet (scompEstimateWith prio x (testOutcome x u)) = defectiveSet u ∧
        scompEstimateWith prio x (testOutcome x u) ≠ u := by
  intro x u prio; rw [show x = erratum1bX from rfl, erratum1b_eval prio]
  exact ⟨by decide, by decide⟩

private lemma scomp_table1_eval :
    let x : TestMatrix 1 2 := ![![true, true]]
    let u : Fin 2 → DefectivityLevel 1 := ![⊤, (0 : DefectivityLevel 1)]
    scompEstimate x (testOutcome x u) = ![(0 : DefectivityLevel 1), ⊤] := by
  intro x u; have hy : testOutcome x u = ![0] := by ext s; fin_cases s; decide
  let y₀ : Fin 1 → DefectivityLevel 1 := ![0]
  let v₀ : Fin 2 → DefectivityLevel 1 := ![⊤, ⊤]
  let v₁ : Fin 2 → DefectivityLevel 1 := ![(0 : DefectivityLevel 1), ⊤]
  have hdd : ddEstimate x y₀ = v₀ := by ext j; fin_cases j <;> decide
  have hb0 : ∀ j, outcomeMaxBound x y₀ j ≤ v₀ j := fun j ↦ by fin_cases j <;> decide
  have hne0 : (explainableUnexplained x y₀ v₀).Nonempty := ⟨0, by decide⟩
  have hr0 : (explainableUnexplained x y₀ v₀).inf' hne0 y₀ = 0 := by
    obtain ⟨t, _, hyt⟩ := Finset.exists_mem_eq_inf' hne0 y₀; exact hyt.trans (by fin_cases t; rfl)
  have hi0 : scompPick Fin.val x y₀ v₀ hne0 = 0 := by
    have hprio := (scompPick_spec Fin.val x y₀ v₀ hne0).2.2.2 0 (by rw [hr0]; decide)
    rw [hr0] at hprio
    have hc0 : scompOccurCount x y₀ v₀ 0 0 = 1 := by decide
    have hc1 : scompOccurCount x y₀ v₀ 0 1 = 1 := by decide
    generalize hi_eq : scompPick Fin.val x y₀ v₀ hne0 = i at hprio ⊢
    fin_cases i
    · rfl
    · exfalso; have hle := hprio (hc0.trans hc1.symm); simp at hle
  rw [scompEstimate_def, hy]; change scompLoop Fin.val x y₀ (ddEstimate x y₀) = v₁; rw [hdd]
  rw [scompLoop_step Fin.val hb0 hne0,
    show Function.update v₀ (scompPick Fin.val x y₀ v₀ hne0) _ = v₁ by
      rw [hi0, hr0]; ext k; fin_cases k <;> simp [v₀, v₁, Function.update],
    scompLoop_done Fin.val (by decide)]

/-- Concrete witness showing Tropical SCOMP can make false positive errors. -/
theorem exists_scompEstimate_isFalsePositive :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
      (i : Fin N), IsFalsePositive (scompEstimate x (testOutcome x u)) u i := by
  refine ⟨1, 2, 1, ⟨by decide⟩, ![![true, true]], ![⊤, (0 : DefectivityLevel 1)], 0, ?_⟩
  rw [isFalsePositive_iff, scomp_table1_eval]; decide

/-- Concrete witness showing Tropical SCOMP can make false negative errors. -/
theorem exists_scompEstimate_isFalseNegative :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d)
      (i : Fin N), IsFalseNegative (scompEstimate x (testOutcome x u)) u i := by
  refine ⟨1, 2, 1, ⟨by decide⟩, ![![true, true]], ![⊤, (0 : DefectivityLevel 1)], 1, ?_⟩
  rw [isFalseNegative_iff, scomp_table1_eval]; decide

/-- Worked `5 × 7` Ct-level benchmark over `WithTop ℕ` comparing `outcomeMaxBound`,
`compEstimate`, `ddEstimate`, and `scompEstimateWith`. -/
theorem example_algorithms_witness :
    let x : TestMatrix 5 7 :=
      ![![true, false, false, false, false, false, false],
        ![true, false, true, false, false, false, true],
        ![false, true, false, true, true, false, false],
        ![false, true, false, false, true, true, false],
        ![true, false, false, false, true, false, false]]
    let y : Fin 5 → WithTop ℕ := ![⊤, (37 : ℕ), ⊤, (29 : ℕ), ⊤]
    let prio : Fin 7 → ℕ := fun i ↦ 6 - i.1
    outcomeMaxBound x y = ![⊤, ⊤, ((37 : ℕ) : WithTop ℕ), ⊤, ⊤, ((29 : ℕ) : WithTop ℕ),
        ((37 : ℕ) : WithTop ℕ)] ∧
      compEstimate x y = ![⊤, ⊤, ((37 : ℕ) : WithTop ℕ), ⊤, ⊤, ((29 : ℕ) : WithTop ℕ),
        ((37 : ℕ) : WithTop ℕ)] ∧
      ddEstimate x y = ![⊤, ⊤, ⊤, ⊤, ⊤, ((29 : ℕ) : WithTop ℕ), ⊤] ∧
      scompEstimateWith prio x y =
        ![⊤, ⊤, ⊤, ⊤, ⊤, ((29 : ℕ) : WithTop ℕ), ((37 : ℕ) : WithTop ℕ)] := by
  intro x y prio
  have hmu : outcomeMaxBound x y =
      ![⊤, ⊤, ((37 : ℕ) : WithTop ℕ), ⊤, ⊤, ((29 : ℕ) : WithTop ℕ),
        ((37 : ℕ) : WithTop ℕ)] := by ext i; fin_cases i <;> decide
  have hdd : ddEstimate x y = ![⊤, ⊤, ⊤, ⊤, ⊤, ((29 : ℕ) : WithTop ℕ), ⊤] := by
    ext i; fin_cases i <;> decide
  refine ⟨hmu, hmu, hdd, ?_⟩
  let v₀ : Fin 7 → WithTop ℕ := ![⊤, ⊤, ⊤, ⊤, ⊤, ((29 : ℕ) : WithTop ℕ), ⊤]
  let v₁ : Fin 7 → WithTop ℕ :=
    ![⊤, ⊤, ⊤, ⊤, ⊤, ((29 : ℕ) : WithTop ℕ), ((37 : ℕ) : WithTop ℕ)]
  have hb0 : ∀ j, outcomeMaxBound x y j ≤ v₀ j := fun j ↦ by rw [hmu]; fin_cases j <;> decide
  have hu0 : unexplainedTests x y v₀ = {1} := by ext s; fin_cases s <;> decide
  have hex0 : explainableUnexplained x y v₀ = {1} := by
    rw [scomp_explainableUnexplained_eq hb0 ⟨v₁, fun t ↦ by fin_cases t <;> decide⟩, hu0]
  have hne0 : (explainableUnexplained x y v₀).Nonempty := by rw [hex0]; exact ⟨1, by simp⟩
  have hr0 : (explainableUnexplained x y v₀).inf' hne0 y = ((37 : ℕ) : WithTop ℕ) := by
    obtain ⟨t, ht, hyt⟩ := Finset.exists_mem_eq_inf' hne0 y
    rw [hex0, Finset.mem_singleton] at ht; exact hyt.trans (by subst ht; rfl)
  have hi0 : scompPick prio x y v₀ hne0 = 6 := by
    have hspec := scompPick_spec prio x y v₀ hne0
    have hmax := hspec.2.1
    have hprio := hspec.2.2.2 6 (by rw [hr0, hmu]; decide)
    rw [hr0, hmu] at hmax
    rw [hr0, scompOccurCount_def, scompOccurCount_def, hu0, Finset.card_filter,
      Finset.card_filter, Finset.sum_singleton, Finset.sum_singleton] at hprio
    have hcnt6 : (if y 1 = ((37 : ℕ) : WithTop ℕ) ∧ x 1 6 = true then 1 else 0) = 1 := by decide
    have hcnt2 : (if y 1 = ((37 : ℕ) : WithTop ℕ) ∧ x 1 2 = true then 1 else 0) = 1 := by decide
    generalize hi_eq : scompPick prio x y v₀ hne0 = i at hmax hprio ⊢
    fin_cases i <;> first
      | exact absurd hmax (by decide)
      | (exfalso; have hle := hprio (hcnt6.trans hcnt2.symm); simp only [prio] at hle; omega)
      | rfl
  change scompLoop prio x y (ddEstimate x y) = v₁; rw [hdd]
  rw [scompLoop_step prio hb0 hne0,
    show Function.update v₀ (scompPick prio x y v₀ hne0) _ = v₁ by
      rw [hi0, hr0]; ext k; fin_cases k <;> simp [v₀, v₁, Function.update]]
  exact scompLoop_done prio (by
    rw [scomp_explainableUnexplained_eq (fun j ↦ by rw [hmu]; fin_cases j <;> decide)
      ⟨v₁, fun t ↦ by fin_cases t <;> decide⟩]
    ext s; fin_cases s <;> decide)

end

end Papers.arxiv_2309_07264
