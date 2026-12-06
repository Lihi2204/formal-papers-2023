module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Byrne, Lawrence Ong, Parastoo
   Sadeghi, Badri N. Vellambi, "Preferential Pliable Index Coding", arXiv:2305.06577 (v1),
   https://arxiv.org/abs/2305.06577v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2305_06577.ParetoBoundary
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce
/-!
# Preferential Greedy Cover (`PrGrCov`) Algorithm and Results for PPICOD

This module formalizes Sections IV–V and Appendices E–F of Byrne–Ong–Sadeghi–Vellambi,
*Preferential Pliable Index Coding* (`arXiv:2305.06577v1`):
- **Section IV-A**: Greedy Cover (`GrCov`) satisfied set $W_1'(\mathcal{S})$ (Equation 8) and
  sub-code decoding (`grCovSatisfiedOn`, `subcode_decode_uniqueDecodedMsg`).
- **Section IV-B & Appendix E**: `PrGrCov` satisfied set $W_1(\mathcal{S})$, fitness function
  $f(\mathcal{S})$ (Equation 9), Property 4 (`fitnessOn_lt_of_card_eq_zero_of_nonempty`),
  nondeterministic Algorithm 1 execution relations (`IsPrGrCovInnerStep`, `IsPrGrCovInnerExec`,
  `IsPrGrCovTraceExec`, `IsPrGrCov`, `prGrCovTraceLinearCode`), deterministic realization
  (`prGrCov`, `prGrCovTrace`, `prGrCovLinearCode`), and $\mathcal{O}(n^2 m^2)$ complexity bounds
  including terminal non-improvement checks (`prGrCovTotalEdgeChecks_le`,
  `IsPrGrCovTraceExec.edgeChecks_le`).
- **Section IV-C**: Propositions 7 (`isPrGrCovInnerStep_one_iff_isGrCovInnerStep`,
  `fitnessOn_one_lt_iff_card_lt`) and 8 (`minAchievableSatisfaction_eq_optimalSatisfactionSum`,
  `prGrCov_satisfactionMetric_eq_optimalSatisfactionSum`) and counterexample
  `erratum_prop_lowest_score_counterexample` to the literal $\min\{m, \dots\}$.
- **Section V & Appendix F**: Consecutive preferences (Equation 10), post-processing
  (`reduceRows`, `redecodeOptimal`), and Group 1/2 preference patterns.

## Main declarations

- `Papers.arxiv_2305_06577.PPICODProblem.grCovSatisfied`
- `Papers.arxiv_2305_06577.PPICODProblem.prGrCovSatisfied`
- `Papers.arxiv_2305_06577.PPICODProblem.fitness`
- `Papers.arxiv_2305_06577.PPICODProblem.IsPrGrCovInnerExec`
- `Papers.arxiv_2305_06577.PPICODProblem.IsPrGrCovTraceExec`
- `Papers.arxiv_2305_06577.PPICODProblem.IsPrGrCov`
- `Papers.arxiv_2305_06577.PPICODProblem.prGrCov`
- `Papers.arxiv_2305_06577.PPICODProblem.prGrCovLinearCode`
- `Papers.arxiv_2305_06577.PPICODProblem.prGrCovTotalEdgeChecks_le`
- `Papers.arxiv_2305_06577.PPICODProblem.isPrGrCovInnerStep_one_iff_isGrCovInnerStep`
- `Papers.arxiv_2305_06577.PPICODProblem.minAchievableSatisfaction_eq_optimalSatisfactionSum`
- `Papers.arxiv_2305_06577.PPICODProblem.prGrCov_satisfactionMetric_eq_optimalSatisfactionSum`
- `Papers.arxiv_2305_06577.erratum_prop_lowest_score_counterexample`
- `Papers.arxiv_2305_06577.PPICODProblem.HasConsecutivePreferences`
- `Papers.arxiv_2305_06577.PPICODProblem.LinearPPICODCode.reduceRows`
- `Papers.arxiv_2305_06577.PPICODProblem.LinearPPICODCode.redecodeOptimal`

## Source correspondence

- `PPICOD-ISIT-extended.tex` (`arXiv:2305.06577v1`), Sections IV–V
  and Appendices E–F.

## Formalization Notes

- In Proposition 8 (`PPICOD-ISIT-extended.tex`, line 614), the minimum satisfaction metric is
  written $s^* = \min\{m, \sum_{i \in [1:n]} \min_{j \in [1:m]} P_{i,j}\}$, conflating the trivial
  code-length bound $\ell \le m$ with $s^* = \sum_{i \in [1:n]} \min_{j \in [1:m] \setminus H_i}
  P_{i,j}$ (repaired in `prGrCov_satisfactionMetric_eq_optimalSatisfactionSum`; counterexample in
  `erratum_prop_lowest_score_counterexample`).
-/

public section
namespace Papers.arxiv_2305_06577
open Finset Function Matrix
namespace PPICODProblem
variable {n m : ℕ} (prob : PPICODProblem n m)
/-! ### 1. Section IV-A: Greedy Cover (`GrCov`) Review and Sub-Code Decoding -/

/-- Receiver `u`'s unknown messages inside a candidate message subset `S ⊆ [1:m]`, namely
`S ∩ ([1:m] \ H_u) = S \ H_u = {v ∈ S | (r_u, v) ∈ E}` (Section IV-A, Equation 8). -/
noncomputable def unknownInSet (S : Finset (Fin m)) (u : Fin n) : Finset (Fin m) :=
  S ∩ prob.unknownMessages u
lemma unknownInSet_def (S : Finset (Fin m)) (u : Fin n) :
    prob.unknownInSet S u = S ∩ prob.unknownMessages u := by rw [unknownInSet]
@[simp, grind =] theorem mem_unknownInSet_iff {S : Finset (Fin m)} {u : Fin n} {v : Fin m} :
    v ∈ prob.unknownInSet S u ↔ v ∈ S ∧ v ∉ prob.sideInfo u := by simp [unknownInSet]
theorem unknownInSet_eq_sdiff (S : Finset (Fin m)) (u : Fin n) :
    prob.unknownInSet S u = S \ prob.sideInfo u := by ext v; simp
@[simp] theorem unknownInSet_empty (u : Fin n) : prob.unknownInSet ∅ u = ∅ := by ext v; simp
theorem unknownInSet_singleton (j : Fin m) (u : Fin n) :
    prob.unknownInSet {j} u = if j ∉ prob.sideInfo u then {j} else ∅ := by
  ext v; by_cases hj : j ∉ prob.sideInfo u
  · rw [ite_eq_left hj, mem_unknownInSet_iff, mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ hj⟩⟩
  · simp only [ite_eq_right hj, mem_unknownInSet_iff, notMem_empty, iff_false, not_and]
    exact fun hv ↦ (mem_singleton.mp hv) ▸ hj
/-- Active receivers in `U` satisfied by `S` in Greedy Cover (`|S \ H_u| = 1`, Equation 8). -/
noncomputable def grCovSatisfiedOn (U : Finset (Fin n)) (S : Finset (Fin m)) : Finset (Fin n) :=
  U.filter fun u ↦ (prob.unknownInSet S u).card = 1
/-- All receivers $W_1'(\mathcal{S}) = \{r_u \in \mathbb{U} : |S \setminus H_u| = 1\}$ satisfied by
`S` in Greedy Cover (Equation 8). -/
noncomputable def grCovSatisfied (S : Finset (Fin m)) : Finset (Fin n) :=
  prob.grCovSatisfiedOn univ S
@[simp, grind =]
theorem mem_grCovSatisfiedOn_iff {U : Finset (Fin n)} {S : Finset (Fin m)} {u : Fin n} :
    u ∈ prob.grCovSatisfiedOn U S ↔ u ∈ U ∧ (prob.unknownInSet S u).card = 1 := by
  simp [grCovSatisfiedOn]
@[simp, grind =] theorem mem_grCovSatisfied_iff {S : Finset (Fin m)} {u : Fin n} :
    u ∈ prob.grCovSatisfied S ↔ (prob.unknownInSet S u).card = 1 := by simp [grCovSatisfied]
theorem grCovSatisfiedOn_subset (U : Finset (Fin n)) (S : Finset (Fin m)) :
    prob.grCovSatisfiedOn U S ⊆ U := filter_subset _ U
@[simp] theorem grCovSatisfiedOn_empty (U : Finset (Fin n)) : prob.grCovSatisfiedOn U ∅ = ∅ := by
  ext u; simp
/-- The unique unknown message $b_u \in \mathcal{S} \setminus H_u$ decoded by a receiver `u`
satisfied by `S` (Section IV-A line 445 and Section IV-B item 2 lines 552–554). -/
noncomputable def uniqueDecodedMsg (S : Finset (Fin m)) (u : Fin n) : Fin m :=
  if h : (prob.unknownInSet S u).Nonempty then (prob.unknownInSet S u).min' h
  else (prob.unknownMessages u).min' (prob.unknownMessages_nonempty u)
theorem uniqueDecodedMsg_mem_unknownInSet_of_nonempty {S : Finset (Fin m)} {u : Fin n}
    (h : (prob.unknownInSet S u).Nonempty) :
    prob.uniqueDecodedMsg S u ∈ prob.unknownInSet S u := by
  simp only [uniqueDecodedMsg, dite_eq_left h]; exact min'_mem _ h
theorem uniqueDecodedMsg_mem_unknownInSet {S : Finset (Fin m)} {u : Fin n}
    (h : (prob.unknownInSet S u).card = 1) :
    prob.uniqueDecodedMsg S u ∈ prob.unknownInSet S u :=
  prob.uniqueDecodedMsg_mem_unknownInSet_of_nonempty (card_pos.mp (by omega))
theorem uniqueDecodedMsg_mem_S {S : Finset (Fin m)} {u : Fin n}
    (h : (prob.unknownInSet S u).card = 1) : prob.uniqueDecodedMsg S u ∈ S :=
  (prob.mem_unknownInSet_iff.mp (prob.uniqueDecodedMsg_mem_unknownInSet h)).1
theorem uniqueDecodedMsg_notMem_sideInfo (S : Finset (Fin m)) (u : Fin n) :
    prob.uniqueDecodedMsg S u ∉ prob.sideInfo u := by
  by_cases h : (prob.unknownInSet S u).Nonempty
  · exact (prob.mem_unknownInSet_iff.mp (prob.uniqueDecodedMsg_mem_unknownInSet_of_nonempty h)).2
  · simp only [uniqueDecodedMsg, dite_eq_right h]
    exact prob.mem_unknownMessages_iff.mp (min'_mem _ (prob.unknownMessages_nonempty u))
theorem eq_uniqueDecodedMsg_of_card_eq_one {S : Finset (Fin m)} {u : Fin n}
    (h : (prob.unknownInSet S u).card = 1) {v : Fin m} (hv : v ∈ prob.unknownInSet S u) :
    v = prob.uniqueDecodedMsg S u := by
  obtain ⟨w, hw⟩ := card_eq_one.mp h
  exact (mem_singleton.mp (hw ▸ hv)).trans
    (mem_singleton.mp (hw ▸ prob.uniqueDecodedMsg_mem_unknownInSet h)).symm
theorem unknownInSet_eq_singleton_uniqueDecodedMsg {S : Finset (Fin m)} {u : Fin n}
    (h : (prob.unknownInSet S u).card = 1) :
    prob.unknownInSet S u = {prob.uniqueDecodedMsg S u} := by
  ext v; exact ⟨fun hv ↦ mem_singleton.mpr (prob.eq_uniqueDecodedMsg_of_card_eq_one h hv),
    fun hv ↦ (mem_singleton.mp hv) ▸ prob.uniqueDecodedMsg_mem_unknownInSet h⟩
/-- **Sub-code linear decoding** (Section IV-A line 445 and Section IV-B line 554): when
`|S \ H_u| = 1`, subtracting receiver `u`'s side information in `S ∩ H_u` from `∑ j ∈ S, x j`
recovers `x (prob.uniqueDecodedMsg S u)`. -/
theorem subcode_decode_uniqueDecodedMsg {F : Type*} [AddCommGroup F] (x : Fin m → F)
    {S : Finset (Fin m)} {u : Fin n} (h : (prob.unknownInSet S u).card = 1) :
    (∑ j ∈ S, x j) - (∑ j ∈ S ∩ prob.sideInfo u, x j) = x (prob.uniqueDecodedMsg S u) := by
  have hpart : (∑ j ∈ S \ (S ∩ prob.sideInfo u), x j) + (∑ j ∈ S ∩ prob.sideInfo u, x j) =
      ∑ j ∈ S, x j := sum_sdiff inter_subset_left
  have hsdiff : S \ (S ∩ prob.sideInfo u) = prob.unknownInSet S u := by ext v; simp
  rw [← hpart, hsdiff, prob.unknownInSet_eq_singleton_uniqueDecodedMsg h, sum_singleton,
    add_sub_cancel_right]
/-! ### 2. Section IV-B: `PrGrCov` Fitness Function and Property 4 -/

/-- Thresholded satisfied active receivers $W_1(\mathcal{S})$ in `U` (Section IV-B lines 544–550).
-/
noncomputable def prGrCovSatisfiedOn (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : Finset (Fin n) :=
  have := Classical.propDecidable
  U.filter fun u ↦
    (prob.unknownInSet S u).card = 1 ∧ ∀ v ∈ prob.unknownInSet S u, prob.prefRank u v ≤ η u
/-- Thresholded satisfied receiver set $W_1(\mathcal{S})$ over all receivers (lines 544–550). -/
noncomputable def prGrCovSatisfied (η : Fin n → ℝ) (S : Finset (Fin m)) : Finset (Fin n) :=
  prob.prGrCovSatisfiedOn η univ S
@[simp, grind =]
theorem mem_prGrCovSatisfiedOn_iff {η : Fin n → ℝ} {U : Finset (Fin n)} {S : Finset (Fin m)}
    {u : Fin n} :
    u ∈ prob.prGrCovSatisfiedOn η U S ↔ u ∈ U ∧ (prob.unknownInSet S u).card = 1 ∧
      ∀ v ∈ prob.unknownInSet S u, prob.prefRank u v ≤ η u := by classical simp [prGrCovSatisfiedOn]
@[simp, grind =] theorem mem_prGrCovSatisfied_iff {η : Fin n → ℝ} {S : Finset (Fin m)} {u : Fin n} :
    u ∈ prob.prGrCovSatisfied η S ↔ (prob.unknownInSet S u).card = 1 ∧
      ∀ v ∈ prob.unknownInSet S u, prob.prefRank u v ≤ η u := by simp [prGrCovSatisfied]
theorem prGrCovSatisfiedOn_subset_grCovSatisfiedOn (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : prob.prGrCovSatisfiedOn η U S ⊆ prob.grCovSatisfiedOn U S :=
  fun _ hu ↦ prob.mem_grCovSatisfiedOn_iff.mpr
    ⟨(prob.mem_prGrCovSatisfiedOn_iff.mp hu).1, (prob.mem_prGrCovSatisfiedOn_iff.mp hu).2.1⟩
theorem prGrCovSatisfiedOn_subset (η : Fin n → ℝ) (U : Finset (Fin n)) (S : Finset (Fin m)) :
    prob.prGrCovSatisfiedOn η U S ⊆ U :=
  (prob.prGrCovSatisfiedOn_subset_grCovSatisfiedOn η U S).trans (prob.grCovSatisfiedOn_subset U S)
@[simp] theorem prGrCovSatisfiedOn_empty (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.prGrCovSatisfiedOn η U ∅ = ∅ := by ext u; simp
theorem card_unknownInSet_of_mem_prGrCovSatisfiedOn {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} {u : Fin n} (hu : u ∈ prob.prGrCovSatisfiedOn η U S) :
    (prob.unknownInSet S u).card = 1 := (prob.mem_prGrCovSatisfiedOn_iff.mp hu).2.1
/-- Every receiver `u ∈ W_1(S)` decodes a unique message in `S` with rank `≤ η u` (line 551). -/
theorem prefRank_uniqueDecodedMsg_le_of_mem_prGrCovSatisfiedOn {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} {u : Fin n} (hu : u ∈ prob.prGrCovSatisfiedOn η U S) :
    prob.prefRank u (prob.uniqueDecodedMsg S u) ≤ η u := by
  have hmem := prob.mem_prGrCovSatisfiedOn_iff.mp hu
  exact hmem.2.2 _ (prob.uniqueDecodedMsg_mem_unknownInSet hmem.2.1)
theorem mem_prGrCovSatisfiedOn_singleton_iff {η : Fin n → ℝ} {U : Finset (Fin n)}
    {j : Fin m} {u : Fin n} :
    u ∈ prob.prGrCovSatisfiedOn η U {j} ↔
      u ∈ U ∧ j ∉ prob.sideInfo u ∧ prob.prefRank u j ≤ η u := by
  rw [mem_prGrCovSatisfiedOn_iff, prob.unknownInSet_singleton j u]; split_ifs with hj <;> simp [hj]
/-- Sum of satisfaction ranks $M(\mathcal{S})$ of receivers in `U` satisfied by `S` (line 555). -/
noncomputable def sumSatisfactionRanksOn (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : ℝ :=
  ∑ u ∈ prob.prGrCovSatisfiedOn η U S, prob.prefRank u (prob.uniqueDecodedMsg S u)
theorem sumSatisfactionRanksOn_def (η : Fin n → ℝ) (U : Finset (Fin n)) (S : Finset (Fin m)) :
    prob.sumSatisfactionRanksOn η U S =
      ∑ u ∈ prob.prGrCovSatisfiedOn η U S, prob.prefRank u (prob.uniqueDecodedMsg S u) := by
  rw [sumSatisfactionRanksOn]
/-- Sum of satisfaction ranks $M(\mathcal{S})$ over all receivers (line 555). -/
noncomputable def sumSatisfactionRanks (η : Fin n → ℝ) (S : Finset (Fin m)) : ℝ :=
  prob.sumSatisfactionRanksOn η univ S
theorem sumSatisfactionRanks_eq_sumSatisfactionRanksOn (η : Fin n → ℝ) (S : Finset (Fin m)) :
    prob.sumSatisfactionRanks η S = prob.sumSatisfactionRanksOn η univ S := by
  rw [sumSatisfactionRanks]
/-- Average satisfaction rank $M(\mathcal{S}) / |W_1(\mathcal{S})|$ on `U` (line 555). -/
noncomputable def avgSatisfactionRankOn (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : ℝ :=
  prob.sumSatisfactionRanksOn η U S / ((prob.prGrCovSatisfiedOn η U S).card : ℝ)
theorem avgSatisfactionRankOn_def (η : Fin n → ℝ) (U : Finset (Fin n)) (S : Finset (Fin m)) :
    prob.avgSatisfactionRankOn η U S =
      prob.sumSatisfactionRanksOn η U S / ((prob.prGrCovSatisfiedOn η U S).card : ℝ) := by
  rw [avgSatisfactionRankOn]
/-- Maximum threshold $\eta_{\max} := \max_{i \in [1:n]} \eta_i$ (line 557). -/
noncomputable def etaMax (η : Fin n → ℝ) : ℝ :=
  if h : (univ : Finset (Fin n)).Nonempty then univ.sup' h η else 0
theorem le_etaMax (η : Fin n → ℝ) (i : Fin n) : η i ≤ etaMax η := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, mem_univ i⟩
  simp only [etaMax, dite_eq_left hne]; exact le_sup' η (mem_univ i)
theorem etaMax_le {η : Fin n → ℝ} {b : ℝ} (h : (univ : Finset (Fin n)).Nonempty)
    (hb : ∀ i : Fin n, η i ≤ b) : etaMax η ≤ b := by
  simp only [etaMax, dite_eq_left h]; exact sup'_le h η fun i _ ↦ hb i
theorem etaMax_nonneg {η : Fin n → ℝ} (hη : ∀ i : Fin n, 0 ≤ η i) : 0 ≤ etaMax η := by
  by_cases h : (univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _⟩ := h; exact (hη i).trans (le_etaMax η i)
  · simp [etaMax, h]
theorem sumSatisfactionRanksOn_le_card_mul_etaMax (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) :
    prob.sumSatisfactionRanksOn η U S ≤
      ((prob.prGrCovSatisfiedOn η U S).card : ℝ) * etaMax η := by
  calc prob.sumSatisfactionRanksOn η U S
      ≤ ∑ _u ∈ prob.prGrCovSatisfiedOn η U S, etaMax η := sum_le_sum fun u hu ↦
        (prob.prefRank_uniqueDecodedMsg_le_of_mem_prGrCovSatisfiedOn hu).trans (le_etaMax η u)
    _ = ((prob.prGrCovSatisfiedOn η U S).card : ℝ) * etaMax η := by simp [sum_const, nsmul_eq_mul]
theorem avgSatisfactionRankOn_le_etaMax {η : Fin n → ℝ} {U : Finset (Fin n)} {S : Finset (Fin m)}
    (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty) :
    prob.avgSatisfactionRankOn η U S ≤ etaMax η := by
  rw [avgSatisfactionRankOn, div_le_iff₀ (Nat.cast_pos.mpr hW.card_pos)]
  linarith [prob.sumSatisfactionRanksOn_le_card_mul_etaMax η U S]
/-- The **`PrGrCov` fitness function** $f(\mathcal{S})$ restricted to active receivers `U`
(Equation 9, lines 523–529). -/
noncomputable def fitnessOn (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) (S : Finset (Fin m)) : ℝ :=
  if (prob.prGrCovSatisfiedOn η U S).card = 0 then -(etaMax η + 1)
  else α * ((prob.prGrCovSatisfiedOn η U S).card : ℝ) -
    (1 - α) * (prob.sumSatisfactionRanksOn η U S / ((prob.prGrCovSatisfiedOn η U S).card : ℝ))
/-- The **`PrGrCov` fitness function** $f(\mathcal{S})$ over `univ` (Equation 9). -/
noncomputable def fitness (α : ℝ) (η : Fin n → ℝ) (S : Finset (Fin m)) : ℝ :=
  prob.fitnessOn α η univ S
theorem fitness_eq_fitnessOn (α : ℝ) (η : Fin n → ℝ) (S : Finset (Fin m)) :
    prob.fitness α η S = prob.fitnessOn α η univ S := by rw [fitness]
theorem fitnessOn_of_card_eq_zero {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} (h : (prob.prGrCovSatisfiedOn η U S).card = 0) :
    prob.fitnessOn α η U S = -(etaMax η + 1) := by simp [fitnessOn, h]
@[simp] theorem fitnessOn_empty (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.fitnessOn α η U ∅ = -(etaMax η + 1) := by simp [fitnessOn]
theorem fitnessOn_of_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)} {S : Finset (Fin m)}
    (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty) :
    prob.fitnessOn α η U S = α * ((prob.prGrCovSatisfiedOn η U S).card : ℝ) -
      (1 - α) * prob.avgSatisfactionRankOn η U S := by
  simp [fitnessOn, avgSatisfactionRankOn, hW.card_pos.ne']
/-- **Property 4(b)** (line 557): for $\alpha \in [0, 1]$ and $\boldsymbol{\eta} \ge 0$, any
$\mathcal{S}$ with $W_1(\mathcal{S}) \neq \emptyset$ satisfies $f(\mathcal{S}) \ge -\eta_{\max}$. -/
theorem neg_etaMax_le_fitnessOn_of_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty) :
    -etaMax η ≤ prob.fitnessOn α η U S := by
  rw [prob.fitnessOn_of_nonempty hW]
  have hcard : (1 : ℝ) ≤ ((prob.prGrCovSatisfiedOn η U S).card : ℝ) := by exact_mod_cast hW.card_pos
  have h1 := mul_le_mul_of_nonneg_left hcard hα0
  have h2 := mul_le_mul_of_nonneg_left (prob.avgSatisfactionRankOn_le_etaMax hW)
    (by linarith : 0 ≤ 1 - α)
  have hηmax := etaMax_nonneg hη; nlinarith
/-- **Property 4(c)** (line 558): for $\alpha \in [0, 1]$ and $\boldsymbol{\eta} \ge 0$, any
$\mathcal{S}$ with $W_1(\mathcal{S}) \neq \emptyset$ satisfies $f(\mathcal{S}_0) < f(\mathcal{S})$
for every $\mathcal{S}_0$ satisfying no receiver ($|W_1(\mathcal{S}_0)| = 0$). -/
theorem fitnessOn_lt_of_card_eq_zero_of_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S₀ S : Finset (Fin m)} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (h0 : (prob.prGrCovSatisfiedOn η U S₀).card = 0)
    (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty) :
    prob.fitnessOn α η U S₀ < prob.fitnessOn α η U S := by
  rw [prob.fitnessOn_of_card_eq_zero h0]
  linarith [prob.neg_etaMax_le_fitnessOn_of_nonempty hα0 hα1 hη hW]
/-- **Property 4(c) at `∅`** (line 558): for $\alpha \in [0, 1]$ and $\boldsymbol{\eta} \ge 0$, any
$\mathcal{S}$ with $W_1(\mathcal{S}) \neq \emptyset$ satisfies $f(\emptyset) < f(\mathcal{S})$. -/
theorem fitnessOn_empty_lt_of_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty) :
    prob.fitnessOn α η U ∅ < prob.fitnessOn α η U S :=
  prob.fitnessOn_lt_of_card_eq_zero_of_nonempty hα0 hα1 hη (by simp) hW
/-! ### 3. Section IV-C Preliminaries: Receiver Min/Max Preference Ranks -/

/-- Receiver `i`'s minimum finite preference rank $\min_{j \in [1:m] \setminus H_i} P_{i,j}$. -/
noncomputable def minPrefRank (i : Fin n) : ℝ :=
  (prob.unknownMessages i).inf' (prob.unknownMessages_nonempty i) (prob.prefRank i)
/-- Receiver `i`'s maximum finite preference rank $\max_{j \in [1:m] \setminus H_i} P_{i,j}$. -/
noncomputable def maxPrefRank (i : Fin n) : ℝ :=
  (prob.unknownMessages i).sup' (prob.unknownMessages_nonempty i) (prob.prefRank i)
theorem minPrefRank_le_prefRank {i : Fin n} {j : Fin m} (hj : j ∉ prob.sideInfo i) :
    prob.minPrefRank i ≤ prob.prefRank i j := inf'_le _ (prob.mem_unknownMessages_iff.mpr hj)
theorem prefRank_le_maxPrefRank {i : Fin n} {j : Fin m} (hj : j ∉ prob.sideInfo i) :
    prob.prefRank i j ≤ prob.maxPrefRank i := le_sup' _ (prob.mem_unknownMessages_iff.mpr hj)
theorem le_minPrefRank {i : Fin n} {b : ℝ} (hb : ∀ j ∉ prob.sideInfo i, b ≤ prob.prefRank i j) :
    b ≤ prob.minPrefRank i :=
  le_inf' (prob.unknownMessages_nonempty i) _ fun j hj ↦ hb j (prob.mem_unknownMessages_iff.mp hj)
theorem maxPrefRank_le {i : Fin n} {b : ℝ} (hb : ∀ j ∉ prob.sideInfo i, prob.prefRank i j ≤ b) :
    prob.maxPrefRank i ≤ b :=
  sup'_le (prob.unknownMessages_nonempty i) _ fun j hj ↦ hb j (prob.mem_unknownMessages_iff.mp hj)
theorem exists_unknown_eq_minPrefRank (i : Fin n) :
    ∃ j ∉ prob.sideInfo i, prob.prefRank i j = prob.minPrefRank i := by
  obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_inf' (prob.unknownMessages_nonempty i) (prob.prefRank i)
  exact ⟨j, prob.mem_unknownMessages_iff.mp hj, hjeq.symm⟩
theorem exists_unknown_eq_maxPrefRank (i : Fin n) :
    ∃ j ∉ prob.sideInfo i, prob.prefRank i j = prob.maxPrefRank i := by
  obtain ⟨j, hj, hjeq⟩ := exists_mem_eq_sup' (prob.unknownMessages_nonempty i) (prob.prefRank i)
  exact ⟨j, prob.mem_unknownMessages_iff.mp hj, hjeq.symm⟩
theorem minPrefRank_pos (hpos : prob.HasPositiveRanks) (i : Fin n) : 0 < prob.minPrefRank i := by
  obtain ⟨j, hj, hjeq⟩ := prob.exists_unknown_eq_minPrefRank i; exact hjeq ▸ hpos i j hj
theorem minPrefRank_nonneg (hpos : prob.HasPositiveRanks) (i : Fin n) :
    0 ≤ prob.minPrefRank i := (prob.minPrefRank_pos hpos i).le
/-! ### 4. Section IV-B & Appendix E: Algorithm 1 (`PrGrCov`) and Complexity Bounds -/

/-- Nondeterministic inner greedy step relation for `PrGrCov` (Algorithm 1, lines 9–13):
`S'` is obtained from `S` by picking any maximizer `j* ∈ arg max_{j ∉ S} f(S ∪ {j})` with strict
fitness improvement `f(S) < f(S ∪ {j*})`. -/
@[expose] def IsPrGrCovInnerStep (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (S S' : Finset (Fin m)) : Prop :=
  ∃ jStar : Fin m, jStar ∉ S ∧
    (∀ j : Fin m, j ∉ S → prob.fitnessOn α η U (insert j S) ≤
      prob.fitnessOn α η U (insert jStar S)) ∧
    prob.fitnessOn α η U S < prob.fitnessOn α η U (insert jStar S) ∧ S' = insert jStar S
/-- Inner-loop termination condition of Algorithm 1 (`PrGrCov`, lines 9–13): no single-message
addition `j ∉ S` strictly increases `fitnessOn α η U` (vacuously true if `S = univ`). -/
@[expose] def IsPrGrCovInnerMaximal (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : Prop :=
  ∀ j : Fin m, j ∉ S → prob.fitnessOn α η U (insert j S) ≤ prob.fitnessOn α η U S
theorem isPrGrCovInnerMaximal_iff_not_exists_step {α : ℝ} {η : Fin n → ℝ}
    {U : Finset (Fin n)} {S : Finset (Fin m)} :
    prob.IsPrGrCovInnerMaximal α η U S ↔
      ¬ ∃ S' : Finset (Fin m), prob.IsPrGrCovInnerStep α η U S S' := by
  constructor
  · rintro hmax ⟨S', jStar, hjStar, _, hlt, _⟩
    exact absurd hlt (not_lt.mpr (hmax jStar hjStar))
  · intro hnot j hj; by_contra! hlt
    obtain ⟨jStar, hjStar, hmaxj⟩ :=
      exists_max_image (univ \ S) (fun j' ↦ prob.fitnessOn α η U (insert j' S))
        ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩
    exact hnot ⟨insert jStar S, jStar, (mem_sdiff.mp hjStar).2,
      fun j' hj' ↦ hmaxj j' (mem_sdiff.mpr ⟨mem_univ j', hj'⟩),
      hlt.trans_le (hmaxj j (mem_sdiff.mpr ⟨mem_univ j, hj⟩)), rfl⟩
section
variable {prob : PPICODProblem n m}
theorem IsPrGrCovInnerStep.card_eq {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S S' : Finset (Fin m)} (hstep : prob.IsPrGrCovInnerStep α η U S S') :
    S'.card = S.card + 1 := by
  obtain ⟨jStar, hjStar, _, _, rfl⟩ := hstep; exact card_insert_of_notMem hjStar
theorem IsPrGrCovInnerStep.fitnessOn_lt {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S S' : Finset (Fin m)} (hstep : prob.IsPrGrCovInnerStep α η U S S') :
    prob.fitnessOn α η U S < prob.fitnessOn α η U S' := by
  obtain ⟨_, _, _, hlt, rfl⟩ := hstep; exact hlt
theorem IsPrGrCovInnerStep.le_of_notMem {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S S' : Finset (Fin m)} (hstep : prob.IsPrGrCovInnerStep α η U S S')
    {j : Fin m} (hj : j ∉ S) :
    prob.fitnessOn α η U (insert j S) ≤ prob.fitnessOn α η U S' := by
  obtain ⟨jStar, _, hmax, _, rfl⟩ := hstep; exact hmax j hj
end
/-- **Appendix E Edge-Check Identity** (lines 733–734): checking `n * |S|` edges for `W_1(S)` and
at most `n * (m - |S|)` edges for `W_1(S ∪ {j})` across `j ∉ S` totals `n * m` edge checks. -/
theorem innerStep_edge_checks_eq (n m s : ℕ) (hs : s ≤ m) :
    n * s + n * (m - s) = n * m := by rw [← Nat.mul_add, Nat.add_sub_of_le hs]
/-- Nondeterministic inner-loop execution relation of Algorithm 1 (`PrGrCov`, lines 7–13),
starting from `S` and terminating at a maximal set `Sfinal`, recording greedy additions `steps`
and edge checks `checks` (including the terminating check of `n * |S| + n * (m - |S|)` edges when
`S ≠ univ`). -/
inductive IsPrGrCovInnerExec (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ)
    (U : Finset (Fin n)) : Finset (Fin m) → Finset (Fin m) → ℕ → ℕ → Prop where
  | stop {S : Finset (Fin m)} (hmax : prob.IsPrGrCovInnerMaximal α η U S) :
      IsPrGrCovInnerExec prob α η U S S 0
        (if S ≠ univ then n * S.card + n * (m - S.card) else 0)
  | step {S S' Sfinal : Finset (Fin m)} {steps checks : ℕ}
      (hstep : prob.IsPrGrCovInnerStep α η U S S')
      (hrest : IsPrGrCovInnerExec prob α η U S' Sfinal steps checks) :
      IsPrGrCovInnerExec prob α η U S Sfinal (steps + 1)
        ((n * S.card + n * (m - S.card)) + checks)
/-- Full nondeterministic inner-loop relation of Algorithm 1 (`PrGrCov`, lines 5–13) from `∅`. -/
@[expose] def IsPrGrCovInnerLoop (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : Prop :=
  ∃ steps checks : ℕ, prob.IsPrGrCovInnerExec α η U ∅ S steps checks
section
variable {prob : PPICODProblem n m}
theorem IsPrGrCovInnerExec.card_eq {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S Sfinal : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U S Sfinal steps checks) :
    Sfinal.card = S.card + steps := by
  induction hexec with
  | stop => simp
  | step hstep _ ih => rw [ih, hstep.card_eq]; omega
theorem IsPrGrCovInnerExec.steps_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S Sfinal : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U S Sfinal steps checks) : S.card + steps ≤ m := by
  rw [← hexec.card_eq]; exact (card_le_univ Sfinal).trans (by simp)
theorem IsPrGrCovInnerExec.checks_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S Sfinal : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U S Sfinal steps checks) :
    checks ≤ (m - S.card) * (n * m) := by
  induction hexec with
  | @stop S _ =>
    by_cases h : S = univ
    · simp [h]
    · have hlt : S.card < m := by simpa using card_lt_card (ssubset_univ_iff.mpr h)
      simp only [ne_eq, h, not_false_eq_true, ↓reduceIte,
        innerStep_edge_checks_eq n m S.card hlt.le]
      exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hlt)
  | @step S S' _ _ checks hstep _ ih =>
    obtain ⟨jStar, hjStar, _, _, rfl⟩ := hstep
    have hle : (insert jStar S).card ≤ m := (card_le_univ _).trans (by simp)
    rw [card_insert_of_notMem hjStar] at hle ih
    rw [innerStep_edge_checks_eq n m S.card (by omega)]
    calc n * m + checks ≤ n * m + (m - (S.card + 1)) * (n * m) := Nat.add_le_add_left ih _
      _ = (m - S.card) * (n * m) := by
        rw [← one_add_mul]; congr 1; omega
theorem IsPrGrCovInnerExec.fitnessOn_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S Sfinal : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U S Sfinal steps checks) :
    prob.fitnessOn α η U S ≤ prob.fitnessOn α η U Sfinal := by
  induction hexec with
  | stop => exact le_rfl
  | step hstep _ ih => exact hstep.fitnessOn_lt.le.trans ih
theorem IsPrGrCovInnerExec.lt_fitnessOn_of_lt {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S Sfinal : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U S Sfinal steps checks) {j : Fin m} (hj : j ∉ S)
    (hlt : prob.fitnessOn α η U S < prob.fitnessOn α η U (insert j S)) :
    prob.fitnessOn α η U (insert j S) ≤ prob.fitnessOn α η U Sfinal := by
  cases hexec with
  | stop hmax => exact absurd hlt (not_lt.mpr (hmax j hj))
  | step hstep hrest => exact (hstep.le_of_notMem hj).trans hrest.fitnessOn_le
end
/-- **Nondeterministic Inner Loop Progress Theorem** (Section IV-B lines 504–512 and Appendix E
line 727): under `0 ≤ α ≤ 1`, `0 ≤ η`, and `minPrefRank u ≤ η u` for some `u ∈ U`, *every*
nondeterministic inner-loop execution produces a subset `S` with `W_1(S) ≠ ∅`. -/
theorem isPrGrCovInnerExec_satisfied_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    {u : Fin n} (hu : u ∈ U) (hmin : prob.minPrefRank u ≤ η u)
    {S : Finset (Fin m)} {steps checks : ℕ}
    (hexec : prob.IsPrGrCovInnerExec α η U ∅ S steps checks) :
    (prob.prGrCovSatisfiedOn η U S).Nonempty := by
  obtain ⟨j, hj_side, hj_rank⟩ := prob.exists_unknown_eq_minPrefRank u
  have hu_mem : u ∈ prob.prGrCovSatisfiedOn η U (insert j ∅) := by
    simpa using prob.mem_prGrCovSatisfiedOn_singleton_iff.mpr ⟨hu, hj_side, hj_rank.trans_le hmin⟩
  have hlt0 := prob.fitnessOn_empty_lt_of_nonempty hα0 hα1 hη ⟨u, hu_mem⟩
  have hfinal : prob.fitnessOn α η U ∅ < prob.fitnessOn α η U S :=
    hlt0.trans_le (hexec.lt_fitnessOn_of_lt (notMem_empty j) hlt0)
  by_contra hnot; rw [not_nonempty_iff_eq_empty] at hnot
  have hcard0 : (prob.prGrCovSatisfiedOn η U S).card = 0 := by simp [hnot]
  rw [prob.fitnessOn_empty, prob.fitnessOn_of_card_eq_zero hcard0] at hfinal
  exact lt_irrefl _ hfinal
/-- One deterministic greedy step of the inner loop of Algorithm 1 (`PrGrCov`, lines 7–13),
resolving any ties in `arg max` via `Classical.choose`. -/
noncomputable def prGrCovInnerStep (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (S : Finset (Fin m)) : Option (Finset (Fin m)) :=
  if h : (univ \ S).Nonempty then
    let jStar := Classical.choose
      (exists_max_image (univ \ S) (fun j ↦ prob.fitnessOn α η U (insert j S)) h)
    if prob.fitnessOn α η U S < prob.fitnessOn α η U (insert jStar S) then some (insert jStar S)
    else none
  else none
theorem prGrCovInnerStep_eq_none_iff {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} :
    prob.prGrCovInnerStep α η U S = none ↔ prob.IsPrGrCovInnerMaximal α η U S := by
  dsimp only [prGrCovInnerStep]; split_ifs with h hlt
  · simp only [false_iff, IsPrGrCovInnerMaximal, not_forall, not_le]
    have hspec := Classical.choose_spec
      (exists_max_image (univ \ S) (fun j ↦ prob.fitnessOn α η U (insert j S)) h)
    exact ⟨_, (mem_sdiff.mp hspec.1).2, hlt⟩
  · simp only [true_iff]; intro j hj
    have hspec := Classical.choose_spec
      (exists_max_image (univ \ S) (fun j' ↦ prob.fitnessOn α η U (insert j' S)) h)
    exact (hspec.2 j (mem_sdiff.mpr ⟨mem_univ j, hj⟩)).trans (not_lt.mp hlt)
  · simp only [true_iff]; intro j hj; exact absurd ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩ h
theorem prGrCovInnerStep_isPrGrCovInnerStep {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S S' : Finset (Fin m)} (hstep : prob.prGrCovInnerStep α η U S = some S') :
    prob.IsPrGrCovInnerStep α η U S S' := by
  dsimp only [prGrCovInnerStep] at hstep; split_ifs at hstep with h hlt
  injection hstep with hS'; subst hS'
  have hspec := Classical.choose_spec
    (exists_max_image (univ \ S) (fun j ↦ prob.fitnessOn α η U (insert j S)) h)
  exact ⟨_, (mem_sdiff.mp hspec.1).2,
    fun j hj ↦ hspec.2 j (mem_sdiff.mpr ⟨mem_univ j, hj⟩), hlt, rfl⟩
theorem prGrCovInnerStep_card {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)} {S S' : Finset (Fin m)}
    (hstep : prob.prGrCovInnerStep α η U S = some S') : S'.card = S.card + 1 :=
  (prob.prGrCovInnerStep_isPrGrCovInnerStep hstep).card_eq
theorem prGrCovInnerStep_fitnessOn_lt {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S S' : Finset (Fin m)} (hstep : prob.prGrCovInnerStep α η U S = some S') :
    prob.fitnessOn α η U S < prob.fitnessOn α η U S' :=
  (prob.prGrCovInnerStep_isPrGrCovInnerStep hstep).fitnessOn_lt
theorem prGrCovInnerStep_eq_some_of_lt {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S : Finset (Fin m)} {j : Fin m} (hj : j ∉ S)
    (hlt : prob.fitnessOn α η U S < prob.fitnessOn α η U (insert j S)) :
    ∃ S' : Finset (Fin m), prob.prGrCovInnerStep α η U S = some S' ∧
      prob.fitnessOn α η U (insert j S) ≤ prob.fitnessOn α η U S' := by
  have hmem : j ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ j, hj⟩
  have h : (univ \ S).Nonempty := ⟨j, hmem⟩
  have hspec := Classical.choose_spec
    (exists_max_image (univ \ S) (fun j' ↦ prob.fitnessOn α η U (insert j' S)) h)
  have hle := hspec.2 j hmem; have hlt' := hlt.trans_le hle
  exact ⟨_, by simp only [prGrCovInnerStep, dite_eq_left h, ite_eq_left hlt'], hle⟩
/-- Auxiliary inner greedy loop of Algorithm 1 (`PrGrCov`, lines 7–13) with iteration bound `k`. -/
noncomputable def prGrCovInnerLoopAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ)
    (U : Finset (Fin n)) : ℕ → Finset (Fin m) → Finset (Fin m)
  | 0, S => S
  | k + 1, S =>
    match prob.prGrCovInnerStep α η U S with
    | none => S
    | some S' => prGrCovInnerLoopAux prob α η U k S'
/-- Number of greedy message additions executed by `prGrCovInnerLoopAux`. -/
noncomputable def prGrCovInnerLoopStepsAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ)
    (U : Finset (Fin n)) : ℕ → Finset (Fin m) → ℕ
  | 0, _ => 0
  | k + 1, S =>
    match prob.prGrCovInnerStep α η U S with
    | none => 0
    | some S' => 1 + prGrCovInnerLoopStepsAux prob α η U k S'
/-- The inner greedy loop of Algorithm 1 (`PrGrCov`, lines 5–13), starting from `S = ∅`. -/
noncomputable def prGrCovInnerLoop (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    Finset (Fin m) := prob.prGrCovInnerLoopAux α η U m ∅
/-- Total number of greedy message-addition steps executed by `prGrCovInnerLoop`. -/
noncomputable def prGrCovInnerLoopSteps (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) : ℕ :=
  prob.prGrCovInnerLoopStepsAux α η U m ∅
theorem fitnessOn_le_prGrCovInnerLoopAux (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (k : ℕ) (S : Finset (Fin m)) :
    prob.fitnessOn α η U S ≤ prob.fitnessOn α η U (prob.prGrCovInnerLoopAux α η U k S) := by
  induction k generalizing S with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [prGrCovInnerLoopAux]
    cases hstep : prob.prGrCovInnerStep α η U S with
    | none => exact le_rfl
    | some S' => exact (prob.prGrCovInnerStep_fitnessOn_lt hstep).le.trans (ih S')
theorem fitnessOn_le_prGrCovInnerLoopAux_of_pos {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {S' : Finset (Fin m)} (hstep : prob.prGrCovInnerStep α η U ∅ = some S') :
    ∀ {k : ℕ}, 0 < k →
      prob.fitnessOn α η U S' ≤ prob.fitnessOn α η U (prob.prGrCovInnerLoopAux α η U k ∅)
  | k + 1, _ => by
    simp only [prGrCovInnerLoopAux, hstep]; exact prob.fitnessOn_le_prGrCovInnerLoopAux α η U k S'
theorem card_prGrCovInnerLoopAux (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (k : ℕ) (S : Finset (Fin m)) :
    (prob.prGrCovInnerLoopAux α η U k S).card =
      S.card + prob.prGrCovInnerLoopStepsAux α η U k S := by
  induction k generalizing S with
  | zero => simp [prGrCovInnerLoopAux, prGrCovInnerLoopStepsAux]
  | succ k ih =>
    simp only [prGrCovInnerLoopAux, prGrCovInnerLoopStepsAux]
    cases hstep : prob.prGrCovInnerStep α η U S with
    | none => simp
    | some S' => simp only [ih S', prob.prGrCovInnerStep_card hstep]; omega
/-- **Appendix E Inner Loop Bound** (line 729): the inner loop executes at most `m` steps. -/
theorem prGrCovInnerLoop_steps_le_m (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.prGrCovInnerLoopSteps α η U ≤ m := by
  have hcard : (prob.prGrCovInnerLoop α η U).card = prob.prGrCovInnerLoopSteps α η U := by
    simpa [prGrCovInnerLoop, prGrCovInnerLoopSteps] using prob.card_prGrCovInnerLoopAux α η U m ∅
  exact hcard ▸ (card_le_univ _).trans (by simp)
/-- Auxiliary outer `while` loop of Algorithm 1 (`PrGrCov`, lines 4–16), recording at each
iteration both the chosen message subset `S` and the newly satisfied active receiver set `W`. -/
noncomputable def prGrCovTraceAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ) :
    ℕ → Finset (Fin n) → List (Finset (Fin m) × Finset (Fin n))
  | 0, _ => []
  | k + 1, U =>
    if U.Nonempty then
      let S := prob.prGrCovInnerLoop α η U
      let W := prob.prGrCovSatisfiedOn η U S
      if W.Nonempty then (S, W) :: prGrCovTraceAux prob α η k (U \ W) else []
    else []
/-- Execution trace of Algorithm 1 (`PrGrCov`, lines 4–16) pairing each transmitted subset `S` with
the exact set `W` of active receivers newly satisfied and removed in that iteration. -/
noncomputable def prGrCovTrace (α : ℝ) (η : Fin n → ℝ) :
    List (Finset (Fin m) × Finset (Fin n)) :=
  prob.prGrCovTraceAux α η n univ
/-- Auxiliary outer `while` loop of Algorithm 1 (`PrGrCov`, lines 4–16). -/
noncomputable def prGrCovOuterLoopAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ)
    (k : ℕ) (U : Finset (Fin n)) : List (Finset (Fin m)) :=
  (prob.prGrCovTraceAux α η k U).map Prod.fst
/-- **Deterministic Realization of Algorithm 1 (`PrGrCov`)** (Section IV-B, lines 495–519), using
`Classical.choose` to break ties in `arg max`; see `IsPrGrCov` and `IsPrGrCovTraceExec` for the
full nondeterministic execution relations over arbitrary tie-breaking. -/
noncomputable def prGrCov (α : ℝ) (η : Fin n → ℝ) : List (Finset (Fin m)) :=
  prob.prGrCovOuterLoopAux α η n univ
theorem length_prGrCovTraceAux_le (α : ℝ) (η : Fin n → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    (prob.prGrCovTraceAux α η k U).length ≤ k := by
  induction k generalizing U with
  | zero => simp [prGrCovTraceAux]
  | succ k ih =>
    dsimp only [prGrCovTraceAux]; split_ifs
    · simp only [List.length_cons, Nat.add_le_add_iff_right]; exact ih _
    · simp
    · simp
/-- **Appendix E Outer Loop Bound** (line 727): `(prob.prGrCov α η).length ≤ n`. -/
theorem prGrCov_length_le_n (α : ℝ) (η : Fin n → ℝ) : (prob.prGrCov α η).length ≤ n := by
  simpa [prGrCov, prGrCovOuterLoopAux] using prob.length_prGrCovTraceAux_le α η n univ
/-- Edge checks performed by `prGrCovInnerLoopAux` (Appendix E, lines 733–734): at each
iteration from `S`, computing `W_1(S)` and `W_1(S ∪ {j})` for all `j ∉ S` checks
`n * |S| + n * (m - |S|)` edges, both on greedy addition (`some S'`) and on the terminating
non-improvement check (`none` when `S ≠ univ`). -/
noncomputable def prGrCovInnerLoopEdgeChecksAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ)
    (U : Finset (Fin n)) : ℕ → Finset (Fin m) → ℕ
  | 0, _ => 0
  | k + 1, S =>
    match prob.prGrCovInnerStep α η U S with
    | none => if S ≠ univ then n * S.card + n * (m - S.card) else 0
    | some S' => (n * S.card + n * (m - S.card)) +
        prGrCovInnerLoopEdgeChecksAux prob α η U k S'
/-- Total edge checks performed in one call to `prGrCovInnerLoop`. -/
noncomputable def prGrCovInnerLoopEdgeChecks (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) : ℕ :=
  prob.prGrCovInnerLoopEdgeChecksAux α η U m ∅
theorem prGrCovInnerLoopAux_isPrGrCovInnerExec (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card + k = m →
      prob.IsPrGrCovInnerExec α η U S (prob.prGrCovInnerLoopAux α η U k S)
        (prob.prGrCovInnerLoopStepsAux α η U k S)
        (prob.prGrCovInnerLoopEdgeChecksAux α η U k S)
  | 0, S, hkm => by
    have huniv : S = univ := eq_univ_of_card S (by simpa using hkm)
    have hmax : prob.IsPrGrCovInnerMaximal α η U S := fun j hj ↦ by
      rw [huniv] at hj; exact absurd (mem_univ j) hj
    simpa [prGrCovInnerLoopAux, prGrCovInnerLoopStepsAux, prGrCovInnerLoopEdgeChecksAux,
      huniv] using IsPrGrCovInnerExec.stop (prob := prob) (α := α) (η := η) (U := U) hmax
  | k + 1, S, hkm => by
    simp only [prGrCovInnerLoopAux, prGrCovInnerLoopStepsAux, prGrCovInnerLoopEdgeChecksAux]
    cases hstep : prob.prGrCovInnerStep α η U S with
    | none => exact IsPrGrCovInnerExec.stop (prob.prGrCovInnerStep_eq_none_iff.mp hstep)
    | some S' =>
      have hstep' := prob.prGrCovInnerStep_isPrGrCovInnerStep hstep
      have hkm' : S'.card + k = m := by rw [hstep'.card_eq]; omega
      simpa [Nat.add_comm] using
        IsPrGrCovInnerExec.step hstep' (prGrCovInnerLoopAux_isPrGrCovInnerExec α η U k S' hkm')
theorem prGrCovInnerLoop_isPrGrCovInnerExec (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.IsPrGrCovInnerExec α η U ∅ (prob.prGrCovInnerLoop α η U)
      (prob.prGrCovInnerLoopSteps α η U) (prob.prGrCovInnerLoopEdgeChecks α η U) :=
  prob.prGrCovInnerLoopAux_isPrGrCovInnerExec α η U m ∅ (by simp)
theorem prGrCovInnerLoop_isPrGrCovInnerLoop (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.IsPrGrCovInnerLoop α η U (prob.prGrCovInnerLoop α η U) :=
  ⟨_, _, prob.prGrCovInnerLoop_isPrGrCovInnerExec α η U⟩
/-- **Inner Loop Progress Theorem** (Section IV-B lines 504–512 and Appendix E line 727). -/
theorem prGrCovInnerLoop_satisfied_nonempty {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    {u : Fin n} (hu : u ∈ U) (hmin : prob.minPrefRank u ≤ η u) :
    (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty :=
  prob.isPrGrCovInnerExec_satisfied_nonempty hα0 hα1 hη hu hmin
    (prob.prGrCovInnerLoop_isPrGrCovInnerExec α η U)
theorem prGrCovInnerLoopEdgeChecksAux_eq (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (k : ℕ) (S : Finset (Fin m)) :
    prob.prGrCovInnerLoopEdgeChecksAux α η U k S =
      n * m * (prob.prGrCovInnerLoopStepsAux α η U k S +
        if prob.prGrCovInnerLoopStepsAux α η U k S < k ∧
            prob.prGrCovInnerLoopAux α η U k S ≠ univ then 1 else 0) := by
  induction k generalizing S with
  | zero => simp [prGrCovInnerLoopEdgeChecksAux, prGrCovInnerLoopStepsAux]
  | succ k ih =>
    simp only [prGrCovInnerLoopEdgeChecksAux, prGrCovInnerLoopStepsAux, prGrCovInnerLoopAux]
    have hcard : S.card ≤ m := (card_le_univ S).trans (by simp)
    by_cases hnone : prob.prGrCovInnerStep α η U S = none
    · simp only [hnone]; by_cases h : S = univ
      · simp [h]
      · simp [h, innerStep_edge_checks_eq n m S.card hcard]
    · obtain ⟨S', hS'⟩ := Option.ne_none_iff_exists'.mp hnone
      simp only [hS']; rw [innerStep_edge_checks_eq n m S.card hcard, ih S']
      have hlt : (1 + prob.prGrCovInnerLoopStepsAux α η U k S' < k + 1) =
          (prob.prGrCovInnerLoopStepsAux α η U k S' < k) := propext (by omega)
      simp only [hlt]; ring
theorem prGrCovInnerLoopEdgeChecksAux_le (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n))
    (k : ℕ) (S : Finset (Fin m)) :
    prob.prGrCovInnerLoopEdgeChecksAux α η U k S ≤ k * (n * m) := by
  induction k generalizing S with
  | zero => simp [prGrCovInnerLoopEdgeChecksAux]
  | succ k ih =>
    simp only [prGrCovInnerLoopEdgeChecksAux]
    have hcard : S.card ≤ m := (card_le_univ S).trans (by simp)
    cases prob.prGrCovInnerStep α η U S with
    | none =>
      by_cases h : S = univ
      · simp [h]
      · simp [h, innerStep_edge_checks_eq n m S.card hcard, Nat.le_mul_of_pos_left _ k.succ_pos]
    | some S' =>
      dsimp only; rw [innerStep_edge_checks_eq n m S.card hcard]
      calc n * m + prob.prGrCovInnerLoopEdgeChecksAux α η U k S'
          ≤ n * m + k * (n * m) := Nat.add_le_add_left (ih S') _
        _ = (k + 1) * (n * m) := by ring
theorem prGrCovInnerLoopEdgeChecks_eq (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.prGrCovInnerLoopEdgeChecks α η U =
      n * m * (prob.prGrCovInnerLoopSteps α η U +
        if prob.prGrCovInnerLoop α η U ≠ univ then 1 else 0) := by
  have hcard : (prob.prGrCovInnerLoop α η U).card = prob.prGrCovInnerLoopSteps α η U := by
    simpa [prGrCovInnerLoop, prGrCovInnerLoopSteps] using prob.card_prGrCovInnerLoopAux α η U m ∅
  rw [prGrCovInnerLoopEdgeChecks, prob.prGrCovInnerLoopEdgeChecksAux_eq]
  dsimp only [prGrCovInnerLoop, prGrCovInnerLoopSteps] at hcard ⊢
  congr 2; by_cases h : prob.prGrCovInnerLoopAux α η U m ∅ = univ
  · simp [h]
  · have hlt : (prob.prGrCovInnerLoopAux α η U m ∅).card < m := by
      simpa using card_lt_card (ssubset_univ_iff.mpr h)
    simp [h, hcard ▸ hlt]
theorem prGrCovInnerLoopEdgeChecks_le (α : ℝ) (η : Fin n → ℝ) (U : Finset (Fin n)) :
    prob.prGrCovInnerLoopEdgeChecks α η U ≤ n * m ^ 2 := by
  calc prob.prGrCovInnerLoopEdgeChecks α η U
      ≤ m * (n * m) := prob.prGrCovInnerLoopEdgeChecksAux_le α η U m ∅
    _ = n * m ^ 2 := by ring
/-- Total greedy message-addition steps executed across all outer iterations of `prGrCov`. -/
noncomputable def prGrCovTotalStepsAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ) :
    ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | k + 1, U =>
    if U.Nonempty then
      let S := prob.prGrCovInnerLoop α η U
      let W := prob.prGrCovSatisfiedOn η U S
      if W.Nonempty then
        prob.prGrCovInnerLoopSteps α η U + prGrCovTotalStepsAux prob α η k (U \ W)
      else 0
    else 0
/-- Total inner-loop steps executed by `prob.prGrCov α η`. -/
noncomputable def prGrCovTotalSteps (α : ℝ) (η : Fin n → ℝ) : ℕ :=
  prob.prGrCovTotalStepsAux α η n univ
/-- Total inner-loop edge checks executed across all outer iterations of `prGrCov`. -/
noncomputable def prGrCovTotalEdgeChecksAux (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ) :
    ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | k + 1, U =>
    if U.Nonempty then
      let S := prob.prGrCovInnerLoop α η U
      let W := prob.prGrCovSatisfiedOn η U S
      if W.Nonempty then
        prob.prGrCovInnerLoopEdgeChecks α η U + prGrCovTotalEdgeChecksAux prob α η k (U \ W)
      else prob.prGrCovInnerLoopEdgeChecks α η U
    else 0
/-- Extra `n * m`-sized edge-check blocks executed across outer iterations of `prGrCov` beyond
`prGrCovTotalStepsAux`, accounting for terminating non-improvement checks (`S ≠ univ`) and any
outer iteration that terminates with `W = ∅`. -/
noncomputable def prGrCovTotalTerminalChecksAux (prob : PPICODProblem n m) (α : ℝ)
    (η : Fin n → ℝ) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | k + 1, U =>
    if U.Nonempty then
      let S := prob.prGrCovInnerLoop α η U
      let W := prob.prGrCovSatisfiedOn η U S
      let term := if S ≠ univ then 1 else 0
      if W.Nonempty then term + prGrCovTotalTerminalChecksAux prob α η k (U \ W)
      else prob.prGrCovInnerLoopSteps α η U + term
    else 0
/-- Total inner-loop edge checks executed by `prob.prGrCov α η` (Appendix E, lines 726–743). -/
noncomputable def prGrCovTotalEdgeChecks (α : ℝ) (η : Fin n → ℝ) : ℕ :=
  prob.prGrCovTotalEdgeChecksAux α η n univ
theorem prGrCovTotalStepsAux_le (α : ℝ) (η : Fin n → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    prob.prGrCovTotalStepsAux α η k U ≤ k * m := by
  induction k generalizing U with
  | zero => simp [prGrCovTotalStepsAux]
  | succ k ih =>
    dsimp only [prGrCovTotalStepsAux]; split_ifs
    · have h1 := prob.prGrCovInnerLoop_steps_le_m α η U
      have h2 := ih (U \ prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U))
      calc prob.prGrCovInnerLoopSteps α η U + _ ≤ m + k * m := Nat.add_le_add h1 h2
        _ = (k + 1) * m := by ring
    · exact Nat.zero_le _
    · exact Nat.zero_le _
/-- **Appendix E Total Inner-Step Bound** (lines 727–729): `prob.prGrCov α η` executes at most
`n * m` greedy message additions across all outer iterations. -/
theorem prGrCovTotalSteps_le (α : ℝ) (η : Fin n → ℝ) : prob.prGrCovTotalSteps α η ≤ n * m :=
  prob.prGrCovTotalStepsAux_le α η n univ
theorem prGrCovTotalEdgeChecksAux_eq (α : ℝ) (η : Fin n → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    prob.prGrCovTotalEdgeChecksAux α η k U =
      n * m * (prob.prGrCovTotalStepsAux α η k U +
        prob.prGrCovTotalTerminalChecksAux α η k U) := by
  induction k generalizing U with
  | zero => simp [prGrCovTotalEdgeChecksAux, prGrCovTotalStepsAux, prGrCovTotalTerminalChecksAux]
  | succ k ih =>
    dsimp only [prGrCovTotalEdgeChecksAux, prGrCovTotalStepsAux, prGrCovTotalTerminalChecksAux]
    by_cases hU : U.Nonempty
    · simp only [ite_eq_left hU]
      by_cases hW : (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty
      · simp only [ite_eq_left hW, prob.prGrCovInnerLoopEdgeChecks_eq α η U,
          ih (U \ prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U))]; ring
      · simp only [ite_eq_right hW, prob.prGrCovInnerLoopEdgeChecks_eq α η U]; ring
    · simp [hU]
theorem prGrCovTotalEdgeChecksAux_le (α : ℝ) (η : Fin n → ℝ) (k : ℕ) (U : Finset (Fin n)) :
    prob.prGrCovTotalEdgeChecksAux α η k U ≤ k * (n * m ^ 2) := by
  induction k generalizing U with
  | zero => simp [prGrCovTotalEdgeChecksAux]
  | succ k ih =>
    dsimp only [prGrCovTotalEdgeChecksAux]; split_ifs
    · have h1 := prob.prGrCovInnerLoopEdgeChecks_le α η U
      have h2 := ih (U \ prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U))
      calc prob.prGrCovInnerLoopEdgeChecks α η U + _
          ≤ n * m ^ 2 + k * (n * m ^ 2) := Nat.add_le_add h1 h2
        _ = (k + 1) * (n * m ^ 2) := by ring
    · exact (prob.prGrCovInnerLoopEdgeChecks_le α η U).trans (Nat.le_mul_of_pos_left _ k.succ_pos)
    · exact Nat.zero_le _
/-- **Appendix E Overall Time Complexity Bound** (line 743): the total number of inner-loop edge
checks performed by `prob.prGrCov α η` (including terminating non-improvement checks when
`S ≠ univ`) is at most `n ^ 2 * m ^ 2` ($\mathcal{O}(n^2 m^2)$), and including the at most `n * m`
edge deletions per outer iteration (line 740) yields at most `n ^ 2 * m ^ 2 + n ^ 2 * m`. -/
theorem prGrCovTotalEdgeChecks_le (α : ℝ) (η : Fin n → ℝ) :
    prob.prGrCovTotalEdgeChecks α η ≤ n ^ 2 * m ^ 2 ∧
      prob.prGrCovTotalEdgeChecks α η + (prob.prGrCov α η).length * (n * m) ≤
        n ^ 2 * m ^ 2 + n ^ 2 * m := by
  have h1 : prob.prGrCovTotalEdgeChecks α η ≤ n ^ 2 * m ^ 2 := by
    calc prob.prGrCovTotalEdgeChecks α η
        ≤ n * (n * m ^ 2) := prob.prGrCovTotalEdgeChecksAux_le α η n univ
      _ = n ^ 2 * m ^ 2 := by ring
  have h2 : (prob.prGrCov α η).length * (n * m) ≤ n ^ 2 * m := by
    calc (prob.prGrCov α η).length * (n * m)
        ≤ n * (n * m) := Nat.mul_le_mul_right (n * m) (prob.prGrCov_length_le_n α η)
      _ = n ^ 2 * m := by ring
  exact ⟨h1, Nat.add_le_add h1 h2⟩
private theorem prGrCovTraceAux_succ_of_nonempty {α : ℝ} {η : Fin n → ℝ} (k : ℕ)
    {U : Finset (Fin n)} (hU : U.Nonempty)
    (hW : (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty) :
    prob.prGrCovTraceAux α η (k + 1) U =
      (prob.prGrCovInnerLoop α η U, prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)) ::
        prob.prGrCovTraceAux α η k
          (U \ prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)) := by
  simp only [prGrCovTraceAux, ite_eq_left hU, ite_eq_left hW]
private theorem prGrCovTraceAux_succ_of_not_nonempty (α : ℝ) (η : Fin n → ℝ) (k : ℕ)
    {U : Finset (Fin n)} (hU : ¬ U.Nonempty) :
    prob.prGrCovTraceAux α η (k + 1) U = [] := by
  simp only [prGrCovTraceAux, ite_eq_right hU]
private theorem prGrCovTraceAux_succ_of_satisfied_empty {α : ℝ} {η : Fin n → ℝ} (k : ℕ)
    {U : Finset (Fin n)} (hU : U.Nonempty)
    (hW : ¬ (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty) :
    prob.prGrCovTraceAux α η (k + 1) U = [] := by
  simp only [prGrCovTraceAux, ite_eq_left hU, ite_eq_right hW]
theorem mem_prGrCovTraceAux_subset_U {α : ℝ} {η : Fin n → ℝ} (k : ℕ) (U : Finset (Fin n)) :
    ∀ r : Fin (prob.prGrCovTraceAux α η k U).length,
      ((prob.prGrCovTraceAux α η k U).get r).2 ⊆ U := by
  induction k generalizing U with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
    intro r; by_cases hU : U.Nonempty
    · by_cases hW : (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty
      · have hstep := prob.prGrCovTraceAux_succ_of_nonempty k hU hW
        rcases r with ⟨_ | r', hr'⟩
        · simpa [hstep] using prob.prGrCovSatisfiedOn_subset η U (prob.prGrCovInnerLoop α η U)
        · exact (by simpa [hstep] using
            (ih _ ⟨r', by simpa [hstep] using hr'⟩).trans sdiff_subset)
      · exact Fin.elim0 ⟨r.1, by simpa [prob.prGrCovTraceAux_succ_of_satisfied_empty k hU hW]
          using r.2⟩
    · exact Fin.elim0 ⟨r.1, by simpa [prob.prGrCovTraceAux_succ_of_not_nonempty α η k hU]
        using r.2⟩
theorem mem_prGrCovTraceAux_satisfied {α : ℝ} {η : Fin n → ℝ} (k : ℕ) (U : Finset (Fin n)) :
    ∀ (r : Fin (prob.prGrCovTraceAux α η k U).length) {u : Fin n},
      u ∈ ((prob.prGrCovTraceAux α η k U).get r).2 →
      u ∈ prob.prGrCovSatisfied η ((prob.prGrCovTraceAux α η k U).get r).1 := by
  induction k generalizing U with
  | zero => intro r; exact Fin.elim0 r
  | succ k ih =>
    intro r u hu; by_cases hU : U.Nonempty
    · by_cases hW : (prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).Nonempty
      · have hstep := prob.prGrCovTraceAux_succ_of_nonempty k hU hW
        rcases r with ⟨_ | r', hr'⟩
        · simp only [List.get_eq_getElem, hstep, List.getElem_cons_zero] at hu ⊢
          exact prob.mem_prGrCovSatisfied_iff.mpr (prob.mem_prGrCovSatisfiedOn_iff.mp hu).2
        · simp only [List.get_eq_getElem, hstep, List.getElem_cons_succ] at hu ⊢
          exact ih _ ⟨r', by simpa [hstep] using hr'⟩ hu
      · exact Fin.elim0 ⟨r.1, by simpa [prob.prGrCovTraceAux_succ_of_satisfied_empty k hU hW]
          using r.2⟩
    · exact Fin.elim0 ⟨r.1, by simpa [prob.prGrCovTraceAux_succ_of_not_nonempty α η k hU]
        using r.2⟩
/-- Nondeterministic outer `while` loop execution relation of Algorithm 1 (`PrGrCov`, lines 4–16),
starting from active receiver set `U`, producing trace `tr` of `(S, W)` pairs, and incurring
`totalSteps` inner greedy additions and `totalChecks` inner-loop edge checks. -/
inductive IsPrGrCovTraceExec (prob : PPICODProblem n m) (α : ℝ) (η : Fin n → ℝ) :
    Finset (Fin n) → List (Finset (Fin m) × Finset (Fin n)) → ℕ → ℕ → Prop where
  | done : IsPrGrCovTraceExec prob α η ∅ [] 0 0
  | step {U : Finset (Fin n)} (hU : U.Nonempty)
      {S : Finset (Fin m)} {steps checks restSteps restChecks : ℕ}
      {tr : List (Finset (Fin m) × Finset (Fin n))}
      (hinner : prob.IsPrGrCovInnerExec α η U ∅ S steps checks)
      (hW : (prob.prGrCovSatisfiedOn η U S).Nonempty)
      (hrest : IsPrGrCovTraceExec prob α η (U \ prob.prGrCovSatisfiedOn η U S) tr
        restSteps restChecks) :
      IsPrGrCovTraceExec prob α η U ((S, prob.prGrCovSatisfiedOn η U S) :: tr)
        (steps + restSteps) (checks + restChecks)
/-- Full nondeterministic output relation of Algorithm 1 (`PrGrCov`, lines 495–519): `L` is the
list of sub-code subsets produced by some execution of `PrGrCov` over arbitrary `arg max`
tie-breaking choices. -/
@[expose] def IsPrGrCov (α : ℝ) (η : Fin n → ℝ) (L : List (Finset (Fin m))) : Prop :=
  ∃ (tr : List (Finset (Fin m) × Finset (Fin n))) (steps checks : ℕ),
    prob.IsPrGrCovTraceExec α η univ tr steps checks ∧ tr.map Prod.fst = L
section
variable {prob : PPICODProblem n m}
theorem IsPrGrCovTraceExec.length_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) : tr.length ≤ U.card := by
  induction htr with
  | done => simp
  | @step U _ S _ _ _ _ _ _ hW _ ih =>
    have hsub := prob.prGrCovSatisfiedOn_subset η U S
    have hle := card_le_card hsub; have hcard := card_sdiff_of_subset hsub
    have hpos := hW.card_pos; simp only [List.length_cons]; omega
theorem IsPrGrCovTraceExec.steps_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) : steps ≤ U.card * m := by
  induction htr with
  | done => simp
  | @step U _ S steps _ restSteps _ _ hinner hW _ ih =>
    have h1 : steps ≤ m := by simpa using hinner.steps_le
    have hsub := prob.prGrCovSatisfiedOn_subset η U S
    have hcard : (U \ prob.prGrCovSatisfiedOn η U S).card ≤ U.card - 1 := by
      rw [card_sdiff_of_subset hsub]; have := hW.card_pos; omega
    obtain ⟨w, hw⟩ := hW
    have hUpos : 1 ≤ U.card := Nat.one_le_of_lt (card_pos.mpr ⟨w, mem_of_subset hsub hw⟩)
    calc steps + restSteps ≤ m + (U.card - 1) * m :=
          Nat.add_le_add h1 (ih.trans (Nat.mul_le_mul_right m hcard))
      _ = U.card * m := by rw [← one_add_mul]; congr 1; omega
theorem IsPrGrCovTraceExec.checks_le {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) :
    checks ≤ U.card * (n * m ^ 2) := by
  induction htr with
  | done => simp
  | @step U _ S _ checks _ restChecks _ hinner hW _ ih =>
    have h1 : checks ≤ n * m ^ 2 :=
      hinner.checks_le.trans (by simp [pow_two, mul_left_comm])
    have hsub := prob.prGrCovSatisfiedOn_subset η U S
    have hcard : (U \ prob.prGrCovSatisfiedOn η U S).card ≤ U.card - 1 := by
      rw [card_sdiff_of_subset hsub]; have := hW.card_pos; omega
    obtain ⟨w, hw⟩ := hW
    have hUpos : 1 ≤ U.card := Nat.one_le_of_lt (card_pos.mpr ⟨w, mem_of_subset hsub hw⟩)
    calc checks + restChecks ≤ n * m ^ 2 + (U.card - 1) * (n * m ^ 2) :=
          Nat.add_le_add h1 (ih.trans (Nat.mul_le_mul_right _ hcard))
      _ = U.card * (n * m ^ 2) := by rw [← one_add_mul]; congr 1; omega
/-- **Appendix E Complexity Bounds for Arbitrary Nondeterministic `PrGrCov` Executions**
(lines 726–743): for every valid tie-breaking execution `htr` on `univ`, `tr.length ≤ n`,
`steps ≤ n * m`, `checks ≤ n ^ 2 * m ^ 2`, and `checks + tr.length * (n * m) ≤ n ^ 2 * m ^ 2 +
n ^ 2 * m`. -/
theorem IsPrGrCovTraceExec.edgeChecks_le {α : ℝ} {η : Fin n → ℝ}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η univ tr steps checks) :
    tr.length ≤ n ∧ steps ≤ n * m ∧ checks ≤ n ^ 2 * m ^ 2 ∧
      checks + tr.length * (n * m) ≤ n ^ 2 * m ^ 2 + n ^ 2 * m := by
  have hlen : tr.length ≤ n := by simpa using htr.length_le
  have hsteps : steps ≤ n * m := by simpa using htr.steps_le
  have hchecks : checks ≤ n ^ 2 * m ^ 2 := by
    calc checks ≤ (univ : Finset (Fin n)).card * (n * m ^ 2) := htr.checks_le
      _ = n ^ 2 * m ^ 2 := by simp; ring
  have hdel : tr.length * (n * m) ≤ n ^ 2 * m :=
    (Nat.mul_le_mul_right _ hlen).trans (by ring_nf; rfl)
  exact ⟨hlen, hsteps, hchecks, Nat.add_le_add hchecks hdel⟩
theorem IsPrGrCovTraceExec.mem_subset {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) :
    ∀ r : Fin tr.length, (tr.get r).2 ⊆ U := by
  induction htr with
  | done => intro r; exact Fin.elim0 r
  | @step U _ S _ _ _ _ _ _ _ _ ih =>
    intro r; rcases r with ⟨_ | r', hr'⟩
    · exact prob.prGrCovSatisfiedOn_subset η U S
    · exact (ih ⟨r', by simpa using hr'⟩).trans sdiff_subset
theorem IsPrGrCovTraceExec.mem_satisfied {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) :
    ∀ (r : Fin tr.length) {u : Fin n},
      u ∈ (tr.get r).2 → u ∈ prob.prGrCovSatisfied η (tr.get r).1 := by
  induction htr with
  | done => intro r; exact Fin.elim0 r
  | step _ _ _ _ ih =>
    intro r u hu; rcases r with ⟨_ | r', hr'⟩
    · exact prob.mem_prGrCovSatisfied_iff.mpr (prob.mem_prGrCovSatisfiedOn_iff.mp hu).2
    · exact ih ⟨r', by simpa using hr'⟩ hu
theorem IsPrGrCovTraceExec.existsUnique_mem {α : ℝ} {η : Fin n → ℝ} {U : Finset (Fin n)}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η U tr steps checks) {u : Fin n} (hu : u ∈ U) :
    ∃! r : Fin tr.length, u ∈ (tr.get r).2 := by
  induction htr with
  | done => exact absurd hu (notMem_empty u)
  | @step U _ S _ _ _ _ _ _ _ hrest ih =>
    by_cases huW : u ∈ prob.prGrCovSatisfiedOn η U S
    · refine ⟨⟨0, by simp⟩, huW, fun r hr ↦ ?_⟩
      rcases r with ⟨_ | r', hr'⟩
      · rfl
      · exact absurd huW (mem_sdiff.mp (hrest.mem_subset ⟨r', by simpa using hr'⟩ hr)).2
    · obtain ⟨r', hr', huniq⟩ := ih (mem_sdiff.mpr ⟨hu, huW⟩)
      refine ⟨⟨r'.1 + 1, by simp [r'.2]⟩, hr', fun r hr ↦ ?_⟩
      rcases r with ⟨_ | r₁, hr₁⟩
      · exact absurd hr huW
      · exact Fin.ext (by simpa using congr_arg Fin.val (huniq ⟨r₁, by simpa using hr₁⟩ hr))
end
theorem prGrCovTraceAux_isPrGrCovTraceExec {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k → (∀ u ∈ U, prob.minPrefRank u ≤ η u) →
      prob.IsPrGrCovTraceExec α η U (prob.prGrCovTraceAux α η k U)
        (prob.prGrCovTotalStepsAux α η k U) (prob.prGrCovTotalEdgeChecksAux α η k U)
  | 0, U, hUk, _ => by
    have hU0 : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hUk)
    subst hU0; simpa [prGrCovTraceAux, prGrCovTotalStepsAux, prGrCovTotalEdgeChecksAux] using
      IsPrGrCovTraceExec.done (prob := prob) (α := α) (η := η)
  | k + 1, U, hUk, hmin => by
    by_cases hU : U.Nonempty
    · have ⟨u, hu⟩ := hU
      have hW := prob.prGrCovInnerLoop_satisfied_nonempty hα0 hα1 hη hu (hmin u hu)
      have hcard : (U \ prob.prGrCovSatisfiedOn η U (prob.prGrCovInnerLoop α η U)).card ≤ k := by
        rw [card_sdiff_of_subset (prob.prGrCovSatisfiedOn_subset η U _)]
        have := hW.card_pos; omega
      have hrest := prGrCovTraceAux_isPrGrCovTraceExec hα0 hα1 hη k _ hcard
        (fun v hv ↦ hmin v (mem_sdiff.mp hv).1)
      simpa [prGrCovTraceAux, prGrCovTotalStepsAux, prGrCovTotalEdgeChecksAux, hU, hW] using
        IsPrGrCovTraceExec.step hU (prob.prGrCovInnerLoop_isPrGrCovInnerExec α η U) hW hrest
    · rw [not_nonempty_iff_eq_empty] at hU; subst hU
      simpa [prGrCovTraceAux, prGrCovTotalStepsAux, prGrCovTotalEdgeChecksAux] using
        IsPrGrCovTraceExec.done (prob := prob) (α := α) (η := η)
theorem prGrCovTrace_isPrGrCovTraceExec {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) :
    prob.IsPrGrCovTraceExec α η univ (prob.prGrCovTrace α η)
      (prob.prGrCovTotalSteps α η) (prob.prGrCovTotalEdgeChecks α η) :=
  prob.prGrCovTraceAux_isPrGrCovTraceExec hα0 hα1 hη n univ (by simp) (fun u _ ↦ hmin u)
theorem prGrCov_isPrGrCov {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) :
    prob.IsPrGrCov α η (prob.prGrCov α η) :=
  ⟨prob.prGrCovTrace α η, prob.prGrCovTotalSteps α η, prob.prGrCovTotalEdgeChecks α η,
    prob.prGrCovTrace_isPrGrCovTraceExec hα0 hα1 hη hmin, rfl⟩
/-- Every active receiver `u ∈ U` is newly satisfied and removed at a **unique** iteration `r` of
`prGrCovTraceAux` (Algorithm 1 lines 15–17). -/
theorem existsUnique_mem_prGrCovTraceAux {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (k : ℕ) (U : Finset (Fin n)) (hUk : U.card ≤ k)
    (hmin : ∀ u ∈ U, prob.minPrefRank u ≤ η u) {u : Fin n} (hu : u ∈ U) :
    ∃! r : Fin (prob.prGrCovTraceAux α η k U).length,
      u ∈ ((prob.prGrCovTraceAux α η k U).get r).2 :=
  (prob.prGrCovTraceAux_isPrGrCovTraceExec hα0 hα1 hη k U hUk hmin).existsUnique_mem hu
/-- Every receiver `i` is newly satisfied and removed at a **unique** outer iteration `r` of
`prob.prGrCovTrace α η` (Algorithm 1 lines 15–17). -/
theorem existsUnique_mem_prGrCovTrace {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) (i : Fin n) :
    ∃! r : Fin (prob.prGrCovTrace α η).length, i ∈ ((prob.prGrCovTrace α η).get r).2 :=
  prob.existsUnique_mem_prGrCovTraceAux hα0 hα1 hη n univ (by simp) (fun u _ ↦ hmin u) (mem_univ i)
private theorem prGrCov_get_eq_trace_fst {α : ℝ} {η : Fin n → ℝ}
    (r : Fin (prob.prGrCovTrace α η).length) :
    (prob.prGrCov α η).get
        ⟨r.1, by simpa [prGrCov, prGrCovOuterLoopAux, prGrCovTrace] using r.2⟩ =
      ((prob.prGrCovTrace α η).get r).1 := by
  simp only [prGrCov, prGrCovOuterLoopAux, prGrCovTrace, List.get_eq_getElem, List.getElem_map]
  rfl
/-- Every receiver `i` is satisfied by some sub-code subset in `prob.prGrCov α η`. -/
theorem exists_mem_prGrCov_satisfied {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) (i : Fin n) :
    ∃ r : Fin (prob.prGrCov α η).length,
      i ∈ prob.prGrCovSatisfied η ((prob.prGrCov α η).get r) := by
  obtain ⟨r, hr, -⟩ := prob.existsUnique_mem_prGrCovTrace hα0 hα1 hη hmin i
  refine ⟨⟨r.1, by simpa [prGrCov, prGrCovOuterLoopAux, prGrCovTrace] using r.2⟩, ?_⟩
  rw [prob.prGrCov_get_eq_trace_fst r]
  exact prob.mem_prGrCovTraceAux_satisfied n univ r hr
/-- The `|L| × m` indicator encoding matrix of a list of message subsets `L`. -/
noncomputable def subcodeMatrix (F : Type*) [Semiring F] (L : List (Finset (Fin m))) :
    Matrix (Fin L.length) (Fin m) F :=
  Matrix.of fun (r : Fin L.length) (j : Fin m) ↦ if j ∈ L.get r then 1 else 0
@[simp] theorem subcodeMatrix_mulVec {F : Type*} [Semiring F] (L : List (Finset (Fin m)))
    (x : Fin m → F) (r : Fin L.length) :
    ((subcodeMatrix F L).mulVec x) r = ∑ j ∈ L.get r, x j := by
  simp [subcodeMatrix, Matrix.mulVec, dotProduct]
theorem canDecodeMessage_subcodeMatrix {F : Type*} [Ring F] (L : List (Finset (Fin m)))
    (r : Fin L.length) {u : Fin n} (hu : (prob.unknownInSet (L.get r) u).card = 1) :
    prob.CanDecodeMessage (subcodeMatrix F L) u (prob.uniqueDecodedMsg (L.get r) u) := by
  refine ⟨prob.uniqueDecodedMsg_notMem_sideInfo (L.get r) u,
    fun y s ↦ y r - ∑ k : prob.sideInfo u, if k.1 ∈ L.get r then s k else 0, fun x ↦ ?_⟩
  dsimp only; rw [subcodeMatrix_mulVec]
  have hside :
      (∑ k : prob.sideInfo u, if k.1 ∈ L.get r then prob.restrictSideInfo u x k else 0) =
        ∑ j ∈ L.get r ∩ prob.sideInfo u, x j := by
    simp only [restrictSideInfo_apply]
    rw [sum_coe_sort (prob.sideInfo u) (fun j ↦ if j ∈ L.get r then x j else 0), ← sum_filter]
    refine sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  rw [hside]; exact prob.subcode_decode_uniqueDecodedMsg x hu
/-- The linear PPICOD code over a ring `F` constructed from an arbitrary nondeterministic trace
`htr : prob.IsPrGrCovTraceExec α η univ tr steps checks` of Algorithm 1 (`PrGrCov`). -/
noncomputable def prGrCovTraceLinearCode (F : Type*) [Ring F] {α : ℝ} {η : Fin n → ℝ}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η univ tr steps checks) :
    prob.LinearPPICODCode F (tr.map Prod.fst).length :=
  let rT (i : Fin n) := Classical.choose (htr.existsUnique_mem (mem_univ i)).exists
  let rI (i : Fin n) : Fin (tr.map Prod.fst).length := ⟨(rT i).1, by simp⟩
  LinearPPICODCode.ofCanDecode prob (subcodeMatrix F (tr.map Prod.fst))
    (fun i ↦ prob.uniqueDecodedMsg ((tr.map Prod.fst).get (rI i)) i) fun i ↦
      have hsat : i ∈ prob.prGrCovSatisfied η ((tr.map Prod.fst).get (rI i)) := by
        simpa [rI] using htr.mem_satisfied (rT i)
          (Classical.choose_spec (htr.existsUnique_mem (mem_univ i)).exists)
      prob.canDecodeMessage_subcodeMatrix (tr.map Prod.fst) (rI i)
        (prob.card_unknownInSet_of_mem_prGrCovSatisfiedOn hsat)
theorem prefRank_prGrCovTraceLinearCode_le (F : Type*) [Ring F] {α : ℝ} {η : Fin n → ℝ}
    {tr : List (Finset (Fin m) × Finset (Fin n))} {steps checks : ℕ}
    (htr : prob.IsPrGrCovTraceExec α η univ tr steps checks) (i : Fin n) :
    prob.prefRank i ((prob.prGrCovTraceLinearCode F htr).decodeChoice i) ≤ η i := by
  dsimp only [prGrCovTraceLinearCode, LinearPPICODCode.ofCanDecode_decodeChoice]
  set rT := Classical.choose (htr.existsUnique_mem (mem_univ i)).exists
  have hsat : i ∈ prob.prGrCovSatisfied η ((tr.map Prod.fst).get ⟨rT.1, by simp⟩) := by
    simpa using htr.mem_satisfied rT
      (Classical.choose_spec (htr.existsUnique_mem (mem_univ i)).exists)
  exact prob.prefRank_uniqueDecodedMsg_le_of_mem_prGrCovSatisfiedOn hsat
theorem isPrGrCov_exists_linearCode (F : Type*) [Ring F] {α : ℝ} {η : Fin n → ℝ}
    {L : List (Finset (Fin m))} (hL : prob.IsPrGrCov α η L) :
    ∃ C : prob.LinearPPICODCode F L.length,
      C.A = subcodeMatrix F L ∧ ∀ i : Fin n, prob.prefRank i (C.decodeChoice i) ≤ η i := by
  rcases hL with ⟨tr, steps, checks, htr, rfl⟩
  exact ⟨prob.prGrCovTraceLinearCode F htr, by simp [prGrCovTraceLinearCode],
    prob.prefRank_prGrCovTraceLinearCode_le F htr⟩
/-- The linear PPICOD code over a ring `F` constructed by the deterministic realization
`prob.prGrCov α η` (Footnote 4 line 554 and Section V-A line 671). -/
noncomputable def prGrCovLinearCode (F : Type*) [Ring F] {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) :
    prob.LinearPPICODCode F (prob.prGrCov α η).length :=
  prob.prGrCovTraceLinearCode F (prob.prGrCovTrace_isPrGrCovTraceExec hα0 hα1 hη hmin)
/-- **Quality-of-service guarantee of `PrGrCov`** (Section IV-B item 1, line 551): every receiver
`i` decodes a message with preference rank at most `η i`. -/
theorem prefRank_prGrCovLinearCode_le (F : Type*) [Ring F] {α : ℝ} {η : Fin n → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmin : ∀ i : Fin n, prob.minPrefRank i ≤ η i) (i : Fin n) :
    prob.prefRank i ((prob.prGrCovLinearCode F hα0 hα1 hη hmin).decodeChoice i) ≤ η i :=
  prob.prefRank_prGrCovTraceLinearCode_le F (prob.prGrCovTrace_isPrGrCovTraceExec hα0 hα1 hη hmin) i

/-! ### 5. Section IV-C: Propositions 7 and 8 (and Erratum Counterexample) -/

/-- Nondeterministic inner greedy step relation for the original `GrCov` algorithm (Section IV-A,
line 455): `S'` is obtained from `S` by picking any maximizer `j* ∈ arg max_{j ∉ S} |W_1'(S ∪ {j})|`
with strict improvement `|W_1'(S)| < |W_1'(S ∪ {j*})|`. -/
@[expose] def IsGrCovInnerStep (U : Finset (Fin n)) (S S' : Finset (Fin m)) : Prop :=
  ∃ jStar : Fin m, jStar ∉ S ∧
    (∀ j : Fin m, j ∉ S → (prob.grCovSatisfiedOn U (insert j S)).card ≤
      (prob.grCovSatisfiedOn U (insert jStar S)).card) ∧
    (prob.grCovSatisfiedOn U S).card < (prob.grCovSatisfiedOn U (insert jStar S)).card ∧
    S' = insert jStar S
/-- **Proposition 7(a)** (lines 560, 608): when $\eta_i \ge \max_{j \notin H_i} P_{i,j}$ for all
$i$, $W_1(\mathcal{S}) = W_1'(\mathcal{S})$. -/
theorem prGrCovSatisfiedOn_eq_grCovSatisfiedOn {η : Fin n → ℝ}
    (hmax : ∀ i : Fin n, prob.maxPrefRank i ≤ η i) (U : Finset (Fin n)) (S : Finset (Fin m)) :
    prob.prGrCovSatisfiedOn η U S = prob.grCovSatisfiedOn U S := by
  ext u; rw [mem_prGrCovSatisfiedOn_iff, mem_grCovSatisfiedOn_iff]
  refine and_congr_right fun _ ↦ and_iff_left fun v hv ↦ ?_
  exact (prob.prefRank_le_maxPrefRank (prob.mem_unknownInSet_iff.mp hv).2).trans (hmax u)
/-- **Proposition 7(b)** (line 608): at $\alpha = 1$ and $\eta_i \ge \max_{j \notin H_i} P_{i,j}$,
$f(\mathcal{S}) = |W_1'(\mathcal{S})|$ whenever $W_1'(\mathcal{S}) \neq \emptyset$. -/
theorem fitnessOn_one_eq_card_grCovSatisfiedOn {η : Fin n → ℝ}
    (hmax : ∀ i : Fin n, prob.maxPrefRank i ≤ η i) {U : Finset (Fin n)} {S : Finset (Fin m)}
    (hW : (prob.grCovSatisfiedOn U S).Nonempty) :
    prob.fitnessOn 1 η U S = ((prob.grCovSatisfiedOn U S).card : ℝ) := by
  have heq := prob.prGrCovSatisfiedOn_eq_grCovSatisfiedOn hmax U S
  have hW' : (prob.prGrCovSatisfiedOn η U S).Nonempty := heq.symm ▸ hW
  rw [prob.fitnessOn_of_nonempty hW', heq]; ring
/-- **Proposition 7(c)** (line 608): at $\alpha = 1$, $\eta_i \ge 0$, and
$\eta_i \ge \max_{j \notin H_i} P_{i,j}$, `fitnessOn 1 η U S₁ < fitnessOn 1 η U S₂` is equivalent
to `|W_1'(S₁)| < |W_1'(S₂)|`, recovering `GrCov`. -/
theorem fitnessOn_one_lt_iff_card_lt {η : Fin n → ℝ} (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmax : ∀ i : Fin n, prob.maxPrefRank i ≤ η i) (U : Finset (Fin n))
    (S₁ S₂ : Finset (Fin m)) :
    prob.fitnessOn 1 η U S₁ < prob.fitnessOn 1 η U S₂ ↔
      (prob.grCovSatisfiedOn U S₁).card < (prob.grCovSatisfiedOn U S₂).card := by
  have heq₁ := prob.prGrCovSatisfiedOn_eq_grCovSatisfiedOn hmax U S₁
  have heq₂ := prob.prGrCovSatisfiedOn_eq_grCovSatisfiedOn hmax U S₂
  have hηmax := etaMax_nonneg hη
  by_cases h1 : (prob.grCovSatisfiedOn U S₁).card = 0 <;>
    by_cases h2 : (prob.grCovSatisfiedOn U S₂).card = 0
  · simp [fitnessOn, heq₁, heq₂, h1, h2]
  · have hW₂ : (prob.grCovSatisfiedOn U S₂).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h2)
    rw [prob.fitnessOn_of_card_eq_zero (heq₁.symm ▸ h1),
      prob.fitnessOn_one_eq_card_grCovSatisfiedOn hmax hW₂, h1]
    have hpos : (0 : ℝ) < ((prob.grCovSatisfiedOn U S₂).card : ℝ) := Nat.cast_pos.mpr hW₂.card_pos
    exact ⟨fun _ ↦ hW₂.card_pos, fun _ ↦ by linarith⟩
  · have hW₁ : (prob.grCovSatisfiedOn U S₁).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h1)
    rw [prob.fitnessOn_one_eq_card_grCovSatisfiedOn hmax hW₁,
      prob.fitnessOn_of_card_eq_zero (heq₂.symm ▸ h2), h2]
    have hpos : (0 : ℝ) < ((prob.grCovSatisfiedOn U S₁).card : ℝ) := Nat.cast_pos.mpr hW₁.card_pos
    exact ⟨fun hlt ↦ by linarith, fun hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
  · have hW₁ : (prob.grCovSatisfiedOn U S₁).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h1)
    have hW₂ : (prob.grCovSatisfiedOn U S₂).Nonempty := card_pos.mp (Nat.pos_of_ne_zero h2)
    rw [prob.fitnessOn_one_eq_card_grCovSatisfiedOn hmax hW₁,
      prob.fitnessOn_one_eq_card_grCovSatisfiedOn hmax hW₂, Nat.cast_lt]
/-- **Proposition 7 (Full Algorithm Specialization)** (lines 608–610): when $\alpha = 1$,
$\eta_i \ge 0$, and $\eta_i \ge \max_{j \notin H_i} P_{i,j}$ for all $i \in [1:n]$, the inner
greedy transition relation of `PrGrCov` (over arbitrary `arg max` tie-breaking) coincides
identically with `GrCov` (together with `W_1(S) = W_1'(S)`). -/
theorem isPrGrCovInnerStep_one_iff_isGrCovInnerStep {η : Fin n → ℝ} (hη : ∀ i : Fin n, 0 ≤ η i)
    (hmax : ∀ i : Fin n, prob.maxPrefRank i ≤ η i) (U : Finset (Fin n))
    (S S' : Finset (Fin m)) :
    prob.IsPrGrCovInnerStep 1 η U S S' ↔ prob.IsGrCovInnerStep U S S' := by
  have hle_iff : ∀ A B : Finset (Fin m),
      prob.fitnessOn 1 η U A ≤ prob.fitnessOn 1 η U B ↔
        (prob.grCovSatisfiedOn U A).card ≤ (prob.grCovSatisfiedOn U B).card := fun A B ↦ by
    rw [← not_lt, ← not_lt, prob.fitnessOn_one_lt_iff_card_lt hη hmax U B A]
  refine exists_congr fun jStar ↦ and_congr_right fun _ ↦
    and_congr (forall₂_congr fun j _ ↦ hle_iff _ _)
      (and_congr (prob.fitnessOn_one_lt_iff_card_lt hη hmax U S (insert jStar S)) Iff.rfl)
/-- Minimum achievable satisfaction metric $s^* = \sum_{i=1}^n \min_{j \notin H_i} P_{i,j}$. -/
noncomputable def optimalSatisfactionSum : ℝ := ∑ i : Fin n, prob.minPrefRank i
theorem optimalSatisfactionSum_le_satisfactionMetric {D : Fin n → Fin m}
    (hD : prob.IsValidDecodingChoice D) :
    prob.optimalSatisfactionSum ≤ prob.satisfactionMetric D :=
  sum_le_sum fun i _ ↦ prob.minPrefRank_le_prefRank (hD i)
/-- Canonical optimal decoding choice $D^*(i) \in \arg\min_{j \notin H_i} P_{i,j}$ (line 617). -/
noncomputable def optimalDecodeChoice (i : Fin n) : Fin m :=
  Classical.choose (prob.exists_unknown_eq_minPrefRank i)
theorem isValidDecodingChoice_optimalDecodeChoice :
    prob.IsValidDecodingChoice prob.optimalDecodeChoice :=
  fun i ↦ (Classical.choose_spec (prob.exists_unknown_eq_minPrefRank i)).1
@[simp] theorem prefRank_optimalDecodeChoice (i : Fin n) :
    prob.prefRank i (prob.optimalDecodeChoice i) = prob.minPrefRank i :=
  (Classical.choose_spec (prob.exists_unknown_eq_minPrefRank i)).2
@[simp] theorem satisfactionMetric_optimalDecodeChoice :
    prob.satisfactionMetric prob.optimalDecodeChoice = prob.optimalSatisfactionSum := by
  simp [satisfactionMetric_def, optimalSatisfactionSum]
/-- Trivial construction (i) (line 617): sending `n` uncoded most-preferred messages. -/
noncomputable def uncodedBestLinearCode (F : Type*) [Semiring F] :
    prob.LinearPPICODCode F n where
  A := Matrix.of fun i j ↦ if j = prob.optimalDecodeChoice i then 1 else 0
  decodeChoice := prob.optimalDecodeChoice
  validChoice := prob.isValidDecodingChoice_optimalDecodeChoice
  decode i y _ := y i
  decode_correct _ _ := by simp [Matrix.mulVec, dotProduct]
/-- Trivial construction (ii) (line 617): sending all `m` uncoded messages. -/
noncomputable def uncodedAllLinearCode (F : Type*) [Semiring F] :
    prob.LinearPPICODCode F m where
  A := 1
  decodeChoice := prob.optimalDecodeChoice
  validChoice := prob.isValidDecodingChoice_optimalDecodeChoice
  decode i y _ := y (prob.optimalDecodeChoice i)
  decode_correct _ _ := by simp
theorem mem_feasibleRegion_optimalSatisfactionSum (F : Type*) [Semiring F] :
    (n, prob.optimalSatisfactionSum) ∈ prob.feasibleRegion F ∧
      (m, prob.optimalSatisfactionSum) ∈ prob.feasibleRegion F :=
  ⟨⟨prob.uncodedBestLinearCode F, prob.satisfactionMetric_optimalDecodeChoice⟩,
    ⟨prob.uncodedAllLinearCode F, prob.satisfactionMetric_optimalDecodeChoice⟩⟩
/-- **Exact Formula for $s^*$** (Section II line 275 and Section IV-C): the minimum achievable
satisfaction metric `prob.minAchievableSatisfaction F` over the Pareto boundary $\mathcal{R}^*$
equals $\sum_{i=1}^n \min_{j \notin H_i} P_{i,j}$ (`prob.optimalSatisfactionSum`). -/
theorem minAchievableSatisfaction_eq_optimalSatisfactionSum (F : Type*) [Semiring F] :
    prob.minAchievableSatisfaction F = prob.optimalSatisfactionSum := by
  rw [prob.minAchievableSatisfaction_eq_sInf_feasibleRegion F]
  have hmem : prob.optimalSatisfactionSum ∈ Prod.snd '' prob.feasibleRegion F :=
    ⟨(m, prob.optimalSatisfactionSum), (prob.mem_feasibleRegion_optimalSatisfactionSum F).2, rfl⟩
  have hle : ∀ s ∈ Prod.snd '' prob.feasibleRegion F, prob.optimalSatisfactionSum ≤ s := by
    rintro _ ⟨⟨ℓ, s⟩, ⟨C, hCs⟩, rfl⟩
    exact hCs ▸ prob.optimalSatisfactionSum_le_satisfactionMetric C.validChoice
  exact le_antisymm (csInf_le ⟨prob.optimalSatisfactionSum, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)
/-- **Sharp Repaired Proposition 8 (Full Nondeterministic Quantification)**
(`PPICOD-ISIT-extended.tex`, lines 613–615): choosing $\eta_i = \min_{j \notin H_i} P_{i,j}$ for
all $i \in [1:n]$ and $\alpha \in [0, 1]$, *every* nondeterministic execution `L` of Algorithm 1
(`PrGrCov`, over arbitrary `arg max` tie-breaking choices) produces a valid linear code `C`
achieving $P_{i, D(i)} = \min_{j \notin H_i} P_{i,j}$ for all $i$ and overall satisfaction metric
$s^* = \sum_{i=1}^n \min_{j \notin H_i} P_{i,j} = \mathrm{minAchievableSatisfaction}$ (and
at least one such execution exists, namely `prob.prGrCov α prob.minPrefRank`). -/
theorem prGrCov_satisfactionMetric_eq_optimalSatisfactionSum (F : Type*) [Ring F]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : prob.HasPositiveRanks) :
    (∃ L : List (Finset (Fin m)), prob.IsPrGrCov α prob.minPrefRank L) ∧
      (∀ {L : List (Finset (Fin m))}, prob.IsPrGrCov α prob.minPrefRank L →
        ∃ C : prob.LinearPPICODCode F L.length,
          C.A = subcodeMatrix F L ∧
          (∀ i : Fin n, prob.prefRank i (C.decodeChoice i) = prob.minPrefRank i) ∧
          prob.satisfactionMetric C.decodeChoice = prob.optimalSatisfactionSum ∧
          prob.satisfactionMetric C.decodeChoice = prob.minAchievableSatisfaction F) ∧
      (prob.optimalSatisfactionSum = min (m : ℝ) prob.optimalSatisfactionSum ↔
        prob.optimalSatisfactionSum ≤ (m : ℝ)) := by
  refine ⟨⟨prob.prGrCov α prob.minPrefRank,
      prob.prGrCov_isPrGrCov hα0 hα1 (prob.minPrefRank_nonneg hpos) (fun _ ↦ le_rfl)⟩,
    fun {_} hL ↦ ?_, ⟨fun h ↦ h ▸ min_le_left (m : ℝ) _, fun h ↦ (min_eq_right h).symm⟩⟩
  obtain ⟨C, hA, hle⟩ := prob.isPrGrCov_exists_linearCode F hL
  have hrow : ∀ i : Fin n, prob.prefRank i (C.decodeChoice i) = prob.minPrefRank i := fun i ↦
    le_antisymm (hle i) (prob.minPrefRank_le_prefRank (C.validChoice i))
  have hsat : prob.satisfactionMetric C.decodeChoice = prob.optimalSatisfactionSum := by
    simp [satisfactionMetric_def, optimalSatisfactionSum, hrow]
  exact ⟨C, hA, hrow, hsat,
    hsat.trans (prob.minAchievableSatisfaction_eq_optimalSatisfactionSum F).symm⟩
/-- Deterministic-realization corollary of Proposition 8 for `prob.prGrCovLinearCode`. -/
theorem prGrCovLinearCode_satisfactionMetric_eq_optimalSatisfactionSum (F : Type*) [Ring F]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hpos : prob.HasPositiveRanks) :
    let C := prob.prGrCovLinearCode F hα0 hα1 (prob.minPrefRank_nonneg hpos) (fun _ ↦ le_rfl)
    (∀ i : Fin n, prob.prefRank i (C.decodeChoice i) = prob.minPrefRank i) ∧
      prob.satisfactionMetric C.decodeChoice = prob.optimalSatisfactionSum ∧
      prob.satisfactionMetric C.decodeChoice = prob.minAchievableSatisfaction F ∧
      (prob.optimalSatisfactionSum = min (m : ℝ) prob.optimalSatisfactionSum ↔
        prob.optimalSatisfactionSum ≤ (m : ℝ)) := by
  intro C
  have hrow : ∀ i : Fin n, prob.prefRank i (C.decodeChoice i) = prob.minPrefRank i := fun i ↦
    le_antisymm (prob.prefRank_prGrCovLinearCode_le F hα0 hα1 (prob.minPrefRank_nonneg hpos)
      (fun _ ↦ le_rfl) i) (prob.minPrefRank_le_prefRank (C.validChoice i))
  have hsat : prob.satisfactionMetric C.decodeChoice = prob.optimalSatisfactionSum := by
    simp [satisfactionMetric_def, optimalSatisfactionSum, hrow]
  refine ⟨hrow, hsat, hsat.trans (prob.minAchievableSatisfaction_eq_optimalSatisfactionSum F).symm,
    ⟨fun h ↦ h ▸ min_le_left (m : ℝ) _, fun h ↦ (min_eq_right h).symm⟩⟩
/-! ### 6. Section V & Appendix F: Consecutive Preferences, Post-Processing, and Group Patterns -/

/-- Consecutive-integer preference structure (Equation 10). -/
@[expose] def HasConsecutivePreferences : Prop :=
  have := Classical.decEq ℝ
  ∀ i : Fin n, (prob.unknownMessages i).image (prob.prefRank i) =
    (Finset.Icc 1 (m - (prob.sideInfo i).card)).image (Nat.cast : ℕ → ℝ)
theorem HasConsecutivePreferences.hasPositiveRanks (hcons : prob.HasConsecutivePreferences) :
    prob.HasPositiveRanks := by
  classical intro i j hj
  have hmem : prob.prefRank i j ∈ (prob.unknownMessages i).image (prob.prefRank i) :=
    mem_image_of_mem _ (prob.mem_unknownMessages_iff.mpr hj)
  rw [hcons i, mem_image] at hmem; obtain ⟨k, hk, hkeq⟩ := hmem
  exact hkeq ▸ Nat.cast_pos.mpr (mem_Icc.mp hk).1
theorem HasConsecutivePreferences.minPrefRank_eq_one (hcons : prob.HasConsecutivePreferences)
    (i : Fin n) : prob.minPrefRank i = 1 := by
  classical
  have h1_le : 1 ≤ m - (prob.sideInfo i).card := by have := prob.card_sideInfo_lt i; omega
  have hmem1 : (1 : ℝ) ∈ (prob.unknownMessages i).image (prob.prefRank i) := by
    rw [hcons i, mem_image]; exact ⟨1, mem_Icc.mpr ⟨le_rfl, h1_le⟩, Nat.cast_one⟩
  obtain ⟨j₁, hj₁, hj₁_eq⟩ := mem_image.mp hmem1
  refine le_antisymm ?_ ?_
  · rw [← hj₁_eq]; exact prob.minPrefRank_le_prefRank (prob.mem_unknownMessages_iff.mp hj₁)
  · rw [minPrefRank, le_inf'_iff]; intro j hj
    have hmem : prob.prefRank i j ∈ (prob.unknownMessages i).image (prob.prefRank i) :=
      mem_image_of_mem _ hj
    rw [hcons i, mem_image] at hmem; obtain ⟨k, hk, hkeq⟩ := hmem
    rw [← hkeq]; exact_mod_cast (mem_Icc.mp hk).1
theorem HasConsecutivePreferences.optimalSatisfactionSum_eq_n
    (hcons : prob.HasConsecutivePreferences) : prob.optimalSatisfactionSum = (n : ℝ) := by
  simp [optimalSatisfactionSum, hcons.minPrefRank_eq_one]
theorem exists_vecMul_iff_mem_span_row {F : Type*} [Field F] {r : ℕ}
    (M : Matrix (Fin r) (Fin m) F) (v : Fin m → F) :
    (∃ b : Fin r → F, M.vecMul b = v) ↔ v ∈ Submodule.span F (Set.range M.row) := by
  constructor
  · rintro ⟨b, rfl⟩
    have hsum : M.vecMul b = ∑ i : Fin r, b i • M.row i := by
      ext j; simp [Matrix.vecMul, dotProduct]
    rw [hsum]; exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hv
    have hsub : Submodule.span F (Set.range M.row) ≤ LinearMap.range M.vecMulLinear := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]⟩
    exact hsub hv
theorem canDecodeMessage_rowReduceMatrix_iff {F : Type*} [Field F] [DecidableEq F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) (j : Fin m) :
    prob.CanDecodeMessage (TauCeti.rowReduceMatrix (List.ofFn A)) i j ↔
      prob.CanDecodeMessage A i j := by
  rw [prob.canDecodeMessage_iff_exists_vecMul, prob.canDecodeMessage_iff_exists_vecMul]
  have hrows : Set.range A.row = {v | v ∈ List.ofFn A} := Set.ext fun v ↦ (List.mem_ofFn' A v).symm
  have hspan : Submodule.span F (Set.range (TauCeti.rowReduceMatrix (List.ofFn A)).row) =
      Submodule.span F (Set.range A.row) := by
    rw [TauCeti.range_row_rowReduceMatrix, hrows, TauCeti.span_rowReduce]
  have htransfer : ∀ {r₁ r₂ : ℕ} (M₁ : Matrix (Fin r₁) (Fin m) F) (M₂ : Matrix (Fin r₂) (Fin m) F),
      Submodule.span F (Set.range M₁.row) = Submodule.span F (Set.range M₂.row) →
      ∀ v : Fin m → F, (∃ b, M₁.vecMul b = v) → (∃ b, M₂.vecMul b = v) :=
    fun M₁ M₂ hs v ⟨b, hb⟩ ↦ (exists_vecMul_iff_mem_span_row M₂ v).mpr
      (hs ▸ (exists_vecMul_iff_mem_span_row M₁ v).mp ⟨b, hb⟩)
  refine and_congr_right fun _ ↦ ⟨fun ⟨b, hbj, hbk⟩ ↦ ?_, fun ⟨b, hbj, hbk⟩ ↦ ?_⟩
  · obtain ⟨b', hb'⟩ := htransfer _ _ hspan _ ⟨b, rfl⟩
    exact ⟨b', hb'.symm ▸ hbj, fun k hk hne ↦ hb'.symm ▸ hbk k hk hne⟩
  · obtain ⟨b', hb'⟩ := htransfer _ _ hspan.symm _ ⟨b, rfl⟩
    exact ⟨b', hb'.symm ▸ hbj, fun k hk hne ↦ hb'.symm ▸ hbk k hk hne⟩
/-- **Section V-A Post-Processing (1): Linear Independence Reduction** (line 670). -/
noncomputable def LinearPPICODCode.reduceRows {F : Type*} [Field F] [DecidableEq F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) :
    prob.LinearPPICODCode F (TauCeti.rowReduce (List.ofFn C.A)).length :=
  LinearPPICODCode.ofCanDecode prob (TauCeti.rowReduceMatrix (List.ofFn C.A)) C.decodeChoice
    fun i ↦ (prob.canDecodeMessage_rowReduceMatrix_iff C.A i (C.decodeChoice i)).mpr
      (C.canDecodeMessage prob i)
theorem LinearPPICODCode.reduceRows_length_eq_rank_and_le {F : Type*} [Field F] [DecidableEq F]
    {ℓ : ℕ} (C : prob.LinearPPICODCode F ℓ) :
    (TauCeti.rowReduce (List.ofFn C.A)).length = C.A.rank ∧
      (TauCeti.rowReduce (List.ofFn C.A)).length ≤ ℓ ∧
      prob.satisfactionMetric (C.reduceRows prob).decodeChoice =
        prob.satisfactionMetric C.decodeChoice := ⟨TauCeti.length_rowReduce_ofFn C.A,
    (TauCeti.length_rowReduce_ofFn C.A).trans_le C.A.rank_le_height, rfl⟩
/-- All unknown messages decodable by receiver `i` from the full code matrix `A` (line 671). -/
noncomputable def codeDecodableMessages {F : Type*} [Semiring F] {ℓ : ℕ}
    (A : Matrix (Fin ℓ) (Fin m) F) (i : Fin n) : Finset (Fin m) :=
  have := Classical.propDecidable; univ.filter fun j ↦ prob.CanDecodeMessage A i j
@[simp] theorem mem_codeDecodableMessages_iff {F : Type*} [Semiring F] {ℓ : ℕ}
    {A : Matrix (Fin ℓ) (Fin m) F} {i : Fin n} {j : Fin m} :
    j ∈ prob.codeDecodableMessages A i ↔ prob.CanDecodeMessage A i j := by
  classical simp [codeDecodableMessages]
theorem LinearPPICODCode.codeDecodableMessages_nonempty {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) (i : Fin n) : (prob.codeDecodableMessages C.A i).Nonempty :=
  ⟨C.decodeChoice i, prob.mem_codeDecodableMessages_iff.mpr (C.canDecodeMessage prob i)⟩
/-- **Section V-A Post-Processing (2): Optimal Message Re-Decoding** (line 671). -/
noncomputable def LinearPPICODCode.redecodeOptimal {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) : prob.LinearPPICODCode F ℓ :=
  let hmin (i : Fin n) :=
    exists_mem_eq_inf' (C.codeDecodableMessages_nonempty prob i) (prob.prefRank i)
  LinearPPICODCode.ofCanDecode prob C.A (fun i ↦ Classical.choose (hmin i))
    fun i ↦ prob.mem_codeDecodableMessages_iff.mp (Classical.choose_spec (hmin i)).1
theorem LinearPPICODCode.prefRank_redecodeOptimal_le {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) (i : Fin n) {j : Fin m}
    (hj : prob.CanDecodeMessage C.A i j) :
    prob.prefRank i ((C.redecodeOptimal prob).decodeChoice i) ≤ prob.prefRank i j := by
  dsimp only [redecodeOptimal, LinearPPICODCode.ofCanDecode_decodeChoice]
  have hspec := Classical.choose_spec
    (exists_mem_eq_inf' (C.codeDecodableMessages_nonempty prob i) (prob.prefRank i))
  rw [← hspec.2]; exact inf'_le (prob.prefRank i) (prob.mem_codeDecodableMessages_iff.mpr hj)
theorem LinearPPICODCode.satisfactionMetric_redecodeOptimal_le {F : Type*} [Semiring F] {ℓ : ℕ}
    (C : prob.LinearPPICODCode F ℓ) :
    prob.satisfactionMetric (C.redecodeOptimal prob).decodeChoice ≤
      prob.satisfactionMetric C.decodeChoice :=
  sum_le_sum fun i _ ↦ C.prefRank_redecodeOptimal_le prob i (C.canDecodeMessage prob i)
/-- **Appendix F Group 1 Preference Pattern** (lines 768–771). -/
@[expose] def IsGroup1Preference (k : Fin n) : Prop :=
  ∀ i ∈ prob.unknownMessages k, ∀ j ∈ prob.unknownMessages k,
    i < j → prob.prefRank k i < prob.prefRank k j
/-- **Appendix F Group 2 Preference Pattern** (lines 776–779):
for 0-indexed `i : Fin 8` corresponding to 1-indexed `i_1 = i.1 + 1`,
`(i_1 + 3) % 8 = (i.1 + 4) % 8`. -/
@[expose] def IsGroup2Preference {n : ℕ} (prob : PPICODProblem n 8) (k : Fin n) : Prop :=
  ∀ i ∈ prob.unknownMessages k, ∀ j ∈ prob.unknownMessages k,
    (i.1 + 4) % 8 < (j.1 + 4) % 8 → prob.prefRank k i < prob.prefRank k j
end PPICODProblem
/-! ### 7. Concrete Instances: Proposition 8 Erratum Counterexample and Appendix F Examples -/

/-- Side-information sets $H_0 = \{1\}, H_1 = \{0\}, H_2 = \{1\}$ for `counterexampleProp8`. -/
@[expose] def counterexampleProp8SideInfo (i : Fin 3) : Finset (Fin 2) := if i = 1 then {0} else {1}
theorem counterexampleProp8SideInfo_ssubset (i : Fin 3) :
    counterexampleProp8SideInfo i ⊂ univ := by fin_cases i <;> decide
/-- Concrete `3`-receiver, `2`-message PPICOD instance (`n = 3, m = 2`) with `|H_i| = 1` and
$P_{i,j} = 1$ for $j \notin H_i$, witnessing that $\min\{m, \sum_{i=1}^n \min_{j \notin H_i}
P_{i,j}\} = \min\{2, 3\} = 2$ in Proposition 8 is unachievable. -/
noncomputable def counterexampleProp8 : PPICODProblem 3 2 :=
  PPICODProblem.ofSideInfo counterexampleProp8SideInfo counterexampleProp8SideInfo_ssubset
    (fun _ _ ↦ 1)
/-- **Compiling Counterexample to the Literal `min {m, ...}` Typo in Proposition 8** (line 614). -/
theorem erratum_prop_lowest_score_counterexample :
    counterexampleProp8.HasPositiveRanks ∧ counterexampleProp8.HasConsecutivePreferences ∧
      counterexampleProp8.optimalSatisfactionSum = 3 ∧
      min (2 : ℝ) counterexampleProp8.optimalSatisfactionSum = 2 ∧
      (∀ p ∈ counterexampleProp8.feasibleRegion (ZMod 2), p.2 = 3) ∧
      ¬ counterexampleProp8.IsAchievableSatisfaction (ZMod 2)
          (min (2 : ℝ) counterexampleProp8.optimalSatisfactionSum) := by
  have hrk : ∀ (i : Fin 3) (j : Fin 2), j ∉ counterexampleProp8SideInfo i →
      counterexampleProp8.prefRank i j = 1 :=
    fun _ _ h ↦ PPICODProblem.prefRank_ofSideInfo_of_notMem _ _ _ h
  have hside : ∀ i : Fin 3, counterexampleProp8.sideInfo i = counterexampleProp8SideInfo i :=
    fun i ↦ PPICODProblem.sideInfo_ofSideInfo _ _ _ i
  have hcons : counterexampleProp8.HasConsecutivePreferences := by
    classical intro i
    have hcard : (counterexampleProp8.sideInfo i).card = 1 := by
      rw [hside]; fin_cases i <;> decide
    have hIcc : (Finset.Icc 1 (2 - 1)).image (Nat.cast : ℕ → ℝ) = {1} := by ext x; simp
    rw [hcard, hIcc]; ext x; simp only [mem_image, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      exact hrk i j (by simpa [hside] using counterexampleProp8.mem_unknownMessages_iff.mp hj)
    · rintro rfl; obtain ⟨j, hj⟩ := counterexampleProp8.unknownMessages_nonempty i
      exact ⟨j, hj, hrk i j
        (by simpa [hside] using counterexampleProp8.mem_unknownMessages_iff.mp hj)⟩
  have hopt : counterexampleProp8.optimalSatisfactionSum = 3 := by
    simpa using hcons.optimalSatisfactionSum_eq_n
  have hmin : min (2 : ℝ) counterexampleProp8.optimalSatisfactionSum = 2 := by rw [hopt]; norm_num
  have hval : ∀ D : Fin 3 → Fin 2, counterexampleProp8.IsValidDecodingChoice D →
      counterexampleProp8.satisfactionMetric D = 3 := fun D hD ↦ by
    have h1 : ∀ i : Fin 3, counterexampleProp8.prefRank i (D i) = 1 :=
      fun i ↦ hrk i (D i) (by simpa [hside] using hD i)
    simp [PPICODProblem.satisfactionMetric_def, h1]
  refine ⟨hcons.hasPositiveRanks, hcons, hopt, hmin, ?_, ?_⟩
  · rintro ⟨ℓ, s⟩ ⟨C, hs⟩; exact hs.symm.trans (hval C.decodeChoice C.validChoice)
  · rintro ⟨ℓ, C, hs⟩; have h3 := hval C.decodeChoice C.validChoice; linarith
/-- Concrete Group 1 example preference vector $[\infty, 1, 2, \infty, 3, \infty, 4, 5]$
(Appendix F, line 773). -/
@[expose] def exampleGroup1Vec : Fin 8 → WithTop ℝ :=
  ![⊤, (1 : ℝ), (2 : ℝ), ⊤, (3 : ℝ), ⊤, (4 : ℝ), (5 : ℝ)]
/-- Concrete Group 2 example preference vector $[\infty, 3, 4, 5, \infty, 1, \infty, 2]$
(Appendix F, line 781). -/
@[expose] def exampleGroup2Vec : Fin 8 → WithTop ℝ :=
  ![⊤, (3 : ℝ), (4 : ℝ), (5 : ℝ), ⊤, (1 : ℝ), ⊤, (2 : ℝ)]
/-- Side-information sets $H_0 = \{0, 3, 5\}$ and $H_1 = \{0, 4, 6\}$ for Appendix F examples. -/
@[expose] def exampleGroupedSideInfo (i : Fin 2) : Finset (Fin 8) :=
  if i = 0 then {0, 3, 5} else {0, 4, 6}
theorem exampleGroupedSideInfo_ssubset (i : Fin 2) :
    exampleGroupedSideInfo i ⊂ univ := by fin_cases i <;> decide
/-- Finite real rank vectors underlying `exampleGroup1Vec` and `exampleGroup2Vec`. -/
@[expose] def exampleGroupedRank (i : Fin 2) : Fin 8 → ℝ :=
  if i = 0 then ![0, 1, 2, 0, 3, 0, 4, 5] else ![0, 3, 4, 5, 0, 1, 0, 2]
/-- Two-receiver (`n = 2, m = 8`) PPICOD instance combining `exampleGroup1Vec` and
`exampleGroup2Vec` from Appendix F (lines 773 and 781). -/
noncomputable def exampleGroupedProblem : PPICODProblem 2 8 :=
  PPICODProblem.ofSideInfo exampleGroupedSideInfo exampleGroupedSideInfo_ssubset exampleGroupedRank
theorem exampleGroupedProblem_prefVectors :
    exampleGroupedProblem.prefVector 0 = exampleGroup1Vec ∧
      exampleGroupedProblem.prefVector 1 = exampleGroup2Vec := by
  constructor <;> ext j <;> fin_cases j <;>
    simp [exampleGroupedProblem, exampleGroupedSideInfo, exampleGroupedRank,
      exampleGroup1Vec, exampleGroup2Vec]
theorem exampleGroupedProblem_isGroup1_and_isGroup2 :
    (exampleGroupedProblem.sideInfo 0).card = 3 ∧ (exampleGroupedProblem.sideInfo 1).card = 3 ∧
      exampleGroupedProblem.IsGroup1Preference 0 ∧ exampleGroupedProblem.IsGroup2Preference 1 := by
  refine ⟨by rw [exampleGroupedProblem, PPICODProblem.sideInfo_ofSideInfo]; decide,
    by rw [exampleGroupedProblem, PPICODProblem.sideInfo_ofSideInfo]; decide, ?_, ?_⟩ <;>
  · intro i hi j hj hij
    rw [exampleGroupedProblem, PPICODProblem.unknownMessages_ofSideInfo] at hi hj
    have hi' := (mem_sdiff.mp hi).2; have hj' := (mem_sdiff.mp hj).2
    rw [exampleGroupedProblem, PPICODProblem.prefRank_ofSideInfo_of_notMem _ _ _ hi',
      PPICODProblem.prefRank_ofSideInfo_of_notMem _ _ _ hj']
    fin_cases i <;> fin_cases j <;>
      revert hi' hj' hij <;> simp [exampleGroupedSideInfo, exampleGroupedRank] <;> norm_num
end Papers.arxiv_2305_06577
