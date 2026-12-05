module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Wu, "Learning Deterministic Finite
   Automata from Confidence Oracles", arXiv:2311.10963, https://arxiv.org/abs/2311.10963.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.SymmDiff
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Confidence Oracles, Language Metric Space, and Finite Truncation

Formalizes Sections 1.2–1.4 and Section 3.0 of Wilson Wu,
"Learning Deterministic Finite Automata from Confidence Oracles" (`arXiv:2311.10963`).

## Main definitions

- `ConfidenceOracle`: a function `Q : α* → [-1, 1]` assigning signed confidences to words.
- `langIndicator`, `oracleLanguage`, `oracleMeasure`, `oracleDist`, `langDist`: the `±1` indicator
  `χ_L`, induced language `L_Q`, measure `π_Q`, oracle distance `d(Q, L)`, and symmetric-difference
  pseudometric `d_Q(L₁, L₂) = π_Q(L₁ ∆ L₂)`.
- `minDFAStateCount`, `IsOptimalFeasibleDFA`: Myhill–Nerode minimal state count and Problem (1).
- `wordsOfLen`, `wordsLeLen`, `truncDist`: words up to length `k` and truncated distance `d_Q^{≤k}`.
- `IsGeometricOracle`: geometric confidence decay `|Q(x)| = (λ |α|)^{-|x|}`.

## Main results

- `oracleDist_eq_langDist`: `d(Q, L) = d_Q(L_Q, L)`.
- `langDist_triangle`, `langDist_eq_zero_iff`: pseudometric structure (metric when `Q` is
  nowhere zero).
- `exists_feasible_dfa`, `exists_optimal_feasible_dfa`: density of regular languages in
  `(2^{α*}, d_Q)` and existence of an optimal minimal-state feasible DFA `A*`.
- `trunc_optimal_bicriteria`: `(1, 2)`-bicriteria guarantee for the length-`k` truncation.
- `isSummable_of_isGeometricOracle_iff`, `geom_oracleMeasure_univ`, `geom_tail_measure`,
  `geom_truncation_log_bound`: convergence iff `λ > 1`, exact tail mass, and `O(-log η)`
  truncation depth.
-/

public section

namespace Papers.arxiv_2311_10963

/-- A confidence oracle over alphabet `α` maps every string to a confidence score in `[-1, 1]`. -/
@[ext]
structure ConfidenceOracle (α : Type*) where
  /-- Signed confidence score `Q(x) ∈ [-1, 1]` for each string `x ∈ α*`. -/
  score : List α → ℝ
  /-- Every confidence score has magnitude at most `1`. -/
  abs_score_le_one : ∀ x : List α, |score x| ≤ 1

/-- Every score of a confidence oracle lies in `[-1, 1]`. -/
theorem ConfidenceOracle.score_mem_Icc {α : Type*} (Q : ConfidenceOracle α) (x : List α) :
    Q.score x ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (Q.abs_score_le_one x)

/-- Standing summability hypothesis `∑_{x ∈ α*} |Q(x)| < ∞` (`main.tex:254-257`). -/
@[expose]
def ConfidenceOracle.IsSummable {α : Type*} (Q : ConfidenceOracle α) : Prop :=
  Summable fun x : List α ↦ |Q.score x|

/-- The underlying set of words `{x | x ∈ L}` of a language `L : Language α`. -/
@[expose]
def langSet {α : Type*} (L : Language α) : Set (List α) :=
  {x : List α | x ∈ L}

/-- Membership in `langSet L` is equivalent to membership in `L`. -/
@[simp]
theorem mem_langSet {α : Type*} {L : Language α} {x : List α} :
    x ∈ langSet L ↔ x ∈ L :=
  Iff.rfl

/-- The `{-1, 1}` indicator function `χ_L` of a language `L ⊆ α*` (`main.tex:219-224`). -/
@[expose]
noncomputable def langIndicator {α : Type*} (L : Language α) (x : List α) : ℝ :=
  by classical exact if x ∈ L then 1 else -1

/-- Indicator value on words belonging to `L`. -/
@[simp]
theorem langIndicator_of_mem {α : Type*} {L : Language α} {x : List α} (hx : x ∈ L) :
    langIndicator L x = 1 := by
  classical
  simp [langIndicator, hx]

/-- Indicator value on words outside `L`. -/
@[simp]
theorem langIndicator_of_not_mem {α : Type*} {L : Language α} {x : List α} (hx : x ∉ L) :
    langIndicator L x = -1 := by
  classical
  simp [langIndicator, hx]

/-- Language `L_Q = {x ∈ α* | Q(x) ≥ 0}` induced by confidence oracle `Q` (`main.tex:311`). -/
@[expose]
def oracleLanguage {α : Type*} (Q : ConfidenceOracle α) : Language α :=
  {x : List α | 0 ≤ Q.score x}

/-- Membership characterization for `oracleLanguage`. -/
@[simp]
theorem mem_oracleLanguage_iff {α : Type*} {Q : ConfidenceOracle α} {x : List α} :
    x ∈ oracleLanguage Q ↔ 0 ≤ Q.score x :=
  Iff.rfl

/-- Measure `π_Q(S) = ∑_{x ∈ S} |Q(x)|` induced by a confidence oracle (`main.tex:307`). -/
@[expose]
noncomputable def oracleMeasure {α : Type*} (Q : ConfidenceOracle α) (S : Set (List α)) : ℝ :=
  ∑' x : List α, S.indicator (fun y ↦ |Q.score y|) x

/-- Oracle distance `d(Q, L) = ∑_{x ∈ α*} |Q(x)| · 1{sgn(Q(x)) ≠ χ_L(x)}` (`main.tex:231`). -/
@[expose]
noncomputable def oracleDist {α : Type*} (Q : ConfidenceOracle α) (L : Language α) : ℝ :=
  by classical
  exact ∑' x : List α, if Real.sign (Q.score x) ≠ langIndicator L x then |Q.score x| else 0

/-- Symmetric-difference language distance `d_Q(L₁, L₂) = π_Q(L₁ ∆ L₂)` (`main.tex:320`). -/
@[expose]
noncomputable def langDist {α : Type*} (Q : ConfidenceOracle α)
    (L₁ L₂ : Language α) : ℝ :=
  oracleMeasure Q (symmDiff (langSet L₁) (langSet L₂))

section MeasureAndMetric

variable {α : Type*}

private lemma indicator_abs_nonneg (Q : ConfidenceOracle α) (S : Set (List α)) (x : List α) :
    0 ≤ S.indicator (fun y ↦ |Q.score y|) x := by
  by_cases hx : x ∈ S <;> simp [Set.indicator, hx, abs_nonneg]

private lemma summable_indicator_abs {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (S : Set (List α)) : Summable (S.indicator fun x ↦ |Q.score x|) :=
  hQ.indicator S

/-- `π_Q(S)` as an indicator `tsum` over `α*`. -/
theorem oracleMeasure_eq_tsum_indicator (Q : ConfidenceOracle α) (S : Set (List α)) :
    oracleMeasure Q S = ∑' x : List α, S.indicator (fun y ↦ |Q.score y|) x :=
  rfl

/-- `π_Q(S)` as a subtype `tsum` over `S`. -/
theorem oracleMeasure_eq_tsum_subtype (Q : ConfidenceOracle α) (S : Set (List α)) :
    oracleMeasure Q S = ∑' x : S, |Q.score x.1| := by
  rw [oracleMeasure, tsum_subtype S (fun x ↦ |Q.score x|)]

/-- `d_Q(L₁, L₂)` equals the oracle measure of the symmetric difference `L₁ ∆ L₂`. -/
theorem langDist_eq_oracleMeasure (Q : ConfidenceOracle α) (L₁ L₂ : Language α) :
    langDist Q L₁ L₂ = oracleMeasure Q (symmDiff (langSet L₁) (langSet L₂)) :=
  rfl

/-- `π_Q(S) ≥ 0` for every subset `S ⊆ α*`. -/
theorem oracleMeasure_nonneg (Q : ConfidenceOracle α) (S : Set (List α)) :
    0 ≤ oracleMeasure Q S :=
  tsum_nonneg (indicator_abs_nonneg Q S)

/-- `π_Q(∅) = 0`. -/
@[simp]
theorem oracleMeasure_empty (Q : ConfidenceOracle α) : oracleMeasure Q ∅ = 0 := by
  simp [oracleMeasure]

/-- Monotonicity of `π_Q`. -/
@[gcongr]
theorem oracleMeasure_mono {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {S T : Set (List α)} (hST : S ⊆ T) :
    oracleMeasure Q S ≤ oracleMeasure Q T := by
  refine (summable_indicator_abs hQ S).tsum_le_tsum ?_ (summable_indicator_abs hQ T)
  intro x
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hST hx)]
  · simp [Set.indicator_of_notMem hx, indicator_abs_nonneg Q T x]

/-- Finite subadditivity of `π_Q`. -/
theorem oracleMeasure_union_le {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (S T : Set (List α)) :
    oracleMeasure Q (S ∪ T) ≤ oracleMeasure Q S + oracleMeasure Q T := by
  rw [oracleMeasure, oracleMeasure, oracleMeasure,
    ← (summable_indicator_abs hQ S).tsum_add (summable_indicator_abs hQ T)]
  refine (summable_indicator_abs hQ (S ∪ T)).tsum_le_tsum ?_
    ((summable_indicator_abs hQ S).add (summable_indicator_abs hQ T))
  intro x
  by_cases hS : x ∈ S <;> by_cases hT : x ∈ T <;>
    simp [Set.indicator, hS, hT, abs_nonneg]

/-- Additivity of `π_Q` on disjoint sets. -/
theorem oracleMeasure_union_of_disjoint {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {S T : Set (List α)} (hST : Disjoint S T) :
    oracleMeasure Q (S ∪ T) = oracleMeasure Q S + oracleMeasure Q T := by
  rw [oracleMeasure, oracleMeasure, oracleMeasure,
    ← (summable_indicator_abs hQ S).tsum_add (summable_indicator_abs hQ T)]
  congr 1
  exact Set.indicator_union_of_disjoint hST (fun y ↦ |Q.score y|)

/-- Partition of total weight into a set and its complement. -/
theorem oracleMeasure_add_compl {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (S : Set (List α)) :
    oracleMeasure Q S + oracleMeasure Q Sᶜ = oracleMeasure Q Set.univ := by
  rw [← oracleMeasure_union_of_disjoint hQ disjoint_compl_right, Set.union_compl_self]

/-- On a finite set `F`, `π_Q(F)` equals the finite sum over `F`. -/
theorem oracleMeasure_finset (Q : ConfidenceOracle α) (F : Finset (List α)) :
    oracleMeasure Q (F : Set (List α)) = ∑ x ∈ F, |Q.score x| := by
  rw [oracleMeasure, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [Set.indicator_of_mem hx]
  · intro x hx
    simp [Set.indicator_of_notMem hx]

/-- On a finite set `F`, `π_Q(S ∩ F)` equals the finite indicator sum over `F`. -/
theorem oracleMeasure_inter_finset (Q : ConfidenceOracle α) (S : Set (List α))
    (F : Finset (List α)) :
    oracleMeasure Q (S ∩ (F : Set (List α))) =
      ∑ x ∈ F, S.indicator (fun y ↦ |Q.score y|) x := by
  rw [oracleMeasure, tsum_eq_sum (s := F)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hS : x ∈ S <;> simp [Set.indicator, hS, hx]
  · intro x hx
    simp [Set.indicator, hx]

/-- Single-word lower bound on `oracleMeasure`. -/
theorem abs_score_le_oracleMeasure {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {S : Set (List α)} {x : List α} (hx : x ∈ S) :
    |Q.score x| ≤ oracleMeasure Q S := by
  have hle := (summable_indicator_abs hQ S).le_tsum x (fun y _ ↦ indicator_abs_nonneg Q S y)
  simpa [oracleMeasure, Set.indicator_of_mem hx] using hle

/-- Equality between oracle distance `d(Q, L)` and symmetric-difference distance `d_Q(L_Q, L)`
(`main.tex:325`). -/
theorem oracleDist_eq_langDist (Q : ConfidenceOracle α) (L : Language α) :
    oracleDist Q L = langDist Q (oracleLanguage Q) L := by
  classical
  unfold oracleDist langDist oracleMeasure
  congr 1
  ext x
  by_cases hL : x ∈ L
  · rcases lt_trichotomy (Q.score x) 0 with hneg | hzero | hpos
    · have hsign : Real.sign (Q.score x) = -1 := Real.sign_of_neg hneg
      have hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet L) :=
        Or.inr ⟨hL, not_le.mpr hneg⟩
      rw [hsign, langIndicator_of_mem hL, Set.indicator_of_mem hmem]
      norm_num
    · rw [hzero, abs_zero]
      by_cases hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet L) <;>
        simp [Set.indicator, hmem, hzero]
    · have hsign : Real.sign (Q.score x) = 1 := Real.sign_of_pos hpos
      have hnot : x ∉ symmDiff (langSet (oracleLanguage Q)) (langSet L) := by
        rintro (⟨_, h2⟩ | ⟨_, h1⟩)
        · exact h2 hL
        · exact h1 (le_of_lt hpos)
      rw [hsign, langIndicator_of_mem hL, Set.indicator_of_notMem hnot]
      simp
  · rcases lt_trichotomy (Q.score x) 0 with hneg | hzero | hpos
    · have hsign : Real.sign (Q.score x) = -1 := Real.sign_of_neg hneg
      have hnot : x ∉ symmDiff (langSet (oracleLanguage Q)) (langSet L) := by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact not_le.mpr hneg h1
        · exact hL h2
      rw [hsign, langIndicator_of_not_mem hL, Set.indicator_of_notMem hnot]
      simp
    · rw [hzero, abs_zero]
      by_cases hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet L) <;>
        simp [Set.indicator, hmem, hzero]
    · have hsign : Real.sign (Q.score x) = 1 := Real.sign_of_pos hpos
      have hmem : x ∈ symmDiff (langSet (oracleLanguage Q)) (langSet L) :=
        Or.inl ⟨le_of_lt hpos, hL⟩
      rw [hsign, langIndicator_of_not_mem hL, Set.indicator_of_mem hmem]
      norm_num

/-- Nonnegativity of `langDist`. -/
theorem langDist_nonneg (Q : ConfidenceOracle α) (L₁ L₂ : Language α) :
    0 ≤ langDist Q L₁ L₂ :=
  oracleMeasure_nonneg Q _

/-- Self-distance is zero. -/
@[simp]
theorem langDist_self (Q : ConfidenceOracle α) (L : Language α) :
    langDist Q L L = 0 := by
  simp [langDist]

/-- Symmetry of `langDist`. -/
theorem langDist_comm (Q : ConfidenceOracle α) (L₁ L₂ : Language α) :
    langDist Q L₁ L₂ = langDist Q L₂ L₁ := by
  simp only [langDist, symmDiff_comm]

/-- Triangle inequality for `langDist` (`main.tex:317-322`). -/
theorem langDist_triangle {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (L₁ L₂ L₃ : Language α) :
    langDist Q L₁ L₃ ≤ langDist Q L₁ L₂ + langDist Q L₂ L₃ := by
  have hsub : symmDiff (langSet L₁) (langSet L₃) ⊆
      symmDiff (langSet L₁) (langSet L₂) ∪ symmDiff (langSet L₂) (langSet L₃) := by
    intro x hx
    by_cases h2 : x ∈ langSet L₂
    · rcases hx with ⟨h1, h3⟩ | ⟨h3, h1⟩
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · rcases hx with ⟨h1, h3⟩ | ⟨h3, h1⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h3, h2⟩)
  exact (oracleMeasure_mono hQ hsub).trans (oracleMeasure_union_le hQ _ _)

/-- Distance between any two languages is bounded by total oracle mass. -/
theorem langDist_le_oracleMeasure_univ {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (L₁ L₂ : Language α) :
    langDist Q L₁ L₂ ≤ oracleMeasure Q Set.univ :=
  oracleMeasure_mono hQ (Set.subset_univ _)

/-- Definiteness of `langDist` when `Q` is nowhere zero (making `d_Q` a genuine metric). -/
theorem langDist_eq_zero_iff {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (hpos : ∀ x : List α, Q.score x ≠ 0) (L₁ L₂ : Language α) :
    langDist Q L₁ L₂ = 0 ↔ L₁ = L₂ := by
  constructor
  · intro hzero
    ext x
    by_contra hne
    have hmem : x ∈ symmDiff (langSet L₁) (langSet L₂) := by
      by_cases h1 : x ∈ L₁
      · exact Or.inl ⟨h1, fun h2 ↦ hne (iff_of_true h1 h2)⟩
      · exact Or.inr ⟨by by_contra h2; exact hne (iff_of_false h1 h2), h1⟩
    have hle : |Q.score x| ≤ langDist Q L₁ L₂ := abs_score_le_oracleMeasure hQ hmem
    have hgt : 0 < |Q.score x| := abs_pos.mpr (hpos x)
    linarith
  · rintro rfl
    exact langDist_self Q L₁

end MeasureAndMetric

section DensityAndOptimality

variable {α : Type*}

/-- Every finite language over any alphabet is regular (`main.tex:339`). -/
theorem isRegular_of_finite {L : Language α} (hL : (langSet L).Finite) : L.IsRegular := by
  classical
  rw [Language.isRegular_iff_finite_range_leftQuotient]
  let S : Set (List α) := ⋃ w ∈ langSet L, {v : List α | ∃ p : List α, p ++ v = w}
  have hSfin : S.Finite := by
    refine hL.biUnion fun w _ ↦ ?_
    have hsub : {v : List α | ∃ p : List α, p ++ v = w} ⊆
        (List.range (w.length + 1)).toFinset.image (fun k ↦ w.drop k) := by
      intro v ⟨p, hp⟩
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p.length, ?_, ?_⟩)
      · rw [List.mem_toFinset, List.mem_range]
        have : p.length ≤ w.length := by rw [← hp, List.length_append]; omega
        omega
      · rw [← hp, List.drop_left]
    exact (Finset.finite_toSet _).subset hsub
  have hrange : (Set.range fun u ↦ langSet (L.leftQuotient u)) ⊆ Set.powerset S := by
    rintro _ ⟨u, rfl⟩ v hv
    have hv' : u ++ v ∈ langSet L := (Language.mem_leftQuotient u v).mp hv
    exact Set.mem_biUnion hv' ⟨u, rfl⟩
  have hfin_img : (Set.range fun u ↦ langSet (L.leftQuotient u)).Finite :=
    hSfin.powerset.subset hrange
  have hinj : Function.Injective (langSet (α := α)) := by
    intro L₁ L₂ h
    ext x
    exact Set.ext_iff.mp h x
  refine Set.Finite.of_finite_image (f := langSet) ?_ hinj.injOn
  have heq : langSet '' Set.range L.leftQuotient = Set.range fun u ↦ langSet (L.leftQuotient u) :=
    (Set.range_comp langSet L.leftQuotient).symm
  rw [heq]
  exact hfin_img

/-- For any summable oracle `Q` and `η > 0`, there is a finite subset `S ⊆ α*` whose complement
has measure at most `η` (`main.tex:333-336`). -/
theorem exists_finset_compl_measure_le {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (List α), oracleMeasure Q (S : Set (List α))ᶜ ≤ η := by
  have hsum : HasSum (fun x : List α ↦ |Q.score x|) (oracleMeasure Q Set.univ) := by
    simpa [oracleMeasure] using hQ.hasSum
  have hmem : Set.Ioi (oracleMeasure Q Set.univ - η) ∈ nhds (oracleMeasure Q Set.univ) :=
    Ioi_mem_nhds (sub_lt_self _ hη)
  have hev := (Filter.tendsto_iff_forall_eventually_mem.mp hsum) _ hmem
  rcases Filter.eventually_atTop.mp hev with ⟨S, hS⟩
  refine ⟨S, ?_⟩
  have hge : oracleMeasure Q Set.univ - η < ∑ x ∈ S, |Q.score x| := hS S le_rfl
  have hpart := oracleMeasure_add_compl hQ (S : Set (List α))
  rw [oracleMeasure_finset] at hpart
  linarith

/-- Minimal DFA state count of a regular language via Myhill–Nerode (`main.tex:245-246`). -/
@[expose]
noncomputable def minDFAStateCount (L : Language α) : ℕ :=
  Nat.card (Set.range L.leftQuotient)

/-- Any finite DFA accepting `L` has at least `minDFAStateCount L` states. -/
theorem minDFAStateCount_le_card {Q : Type*} [Fintype Q] (M : DFA α Q) :
    minDFAStateCount M.accepts ≤ Fintype.card Q := by
  unfold minDFAStateCount
  have hsub : Set.range M.accepts.leftQuotient ⊆ Set.range M.acceptsFrom := by
    rw [Language.leftQuotient_accepts]
    exact Set.range_comp_subset_range M.eval M.acceptsFrom
  have hfin : (Set.range M.acceptsFrom).Finite := Set.finite_range M.acceptsFrom
  have hsurj : Function.Surjective (Set.rangeFactorization M.acceptsFrom) := by
    rintro ⟨_, ⟨q, rfl⟩⟩
    exact ⟨q, rfl⟩
  have hcard_range : Nat.card (Set.range M.acceptsFrom) ≤ Nat.card Q :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization M.acceptsFrom) hsurj
  calc
    Nat.card (Set.range M.accepts.leftQuotient)
      ≤ Nat.card (Set.range M.acceptsFrom) := Nat.card_mono hfin hsub
    _ ≤ Nat.card Q := hcard_range
    _ = Fintype.card Q := Nat.card_eq_fintype_card

/-- Lower bound on `minDFAStateCount L` from `n` pairwise distinct left quotients. -/
theorem minDFAStateCount_ge_of_injective {L : Language α} (hreg : L.IsRegular) {n : ℕ}
    (f : Fin n → Set.range L.leftQuotient) (hf : Function.Injective f) :
    n ≤ minDFAStateCount L := by
  have : Finite (Set.range L.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
  have hcard := Nat.card_le_card_of_injective f hf
  simpa [minDFAStateCount] using hcard

/-- Density of regular languages in `(2^{α*}, d_Q)` (`main.tex:330-342`): for any summable oracle
`Q`, any language `L`, and any `η > 0`, there is a finite DFA `M` with `d_Q(L, M) ≤ η`. -/
theorem exists_dfa_langDist_le {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (L : Language α) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (M : DFA α (Fin n)), langDist Q L M.accepts ≤ η := by
  rcases exists_finset_compl_measure_le hQ hη with ⟨S, hS⟩
  let Lfin : Language α := {x : List α | x ∈ L ∧ x ∈ S}
  have hreg : Lfin.IsRegular := by
    refine isRegular_of_finite ((Finset.finite_toSet S).subset ?_)
    intro x hx
    exact hx.2
  rw [Language.isRegular_iff.{_, 0}] at hreg
  rcases hreg with ⟨σ, hfin, M, hM⟩
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  refine ⟨Fintype.card σ, M.reindex e, ?_⟩
  rw [DFA.accepts_reindex, hM]
  have hsub : symmDiff (langSet L) (langSet Lfin) ⊆ (S : Set (List α))ᶜ := by
    intro x hx
    rcases hx with ⟨h1, hnot⟩ | ⟨⟨h1, _⟩, hnot⟩
    · intro hxS
      exact hnot ⟨h1, hxS⟩
    · exact False.elim (hnot h1)
  exact (oracleMeasure_mono hQ hsub).trans hS

/-- Existence of a feasible finite DFA within distance `η` of any summable oracle `Q` for `η > 0`
(`main.tex:333-343`). -/
theorem exists_feasible_dfa {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (M : DFA α (Fin n)), langDist Q (oracleLanguage Q) M.accepts ≤ η :=
  exists_dfa_langDist_le hQ (oracleLanguage Q) hη

/-- Optimality predicate for Problem (1) (`eq:prob`, `main.tex:238-244`): `M` is an `n`-state DFA
within `η` of `Q`, and no DFA with fewer states satisfies the constraint. -/
@[expose]
def IsOptimalFeasibleDFA (Q : ConfidenceOracle α) (η : ℝ) (n : ℕ) (M : DFA α (Fin n)) : Prop :=
  langDist Q (oracleLanguage Q) M.accepts ≤ η ∧
    ∀ (m : ℕ) (M' : DFA α (Fin m)), langDist Q (oracleLanguage Q) M'.accepts ≤ η → n ≤ m

/-- Existence of an optimal minimal-state feasible DFA solving Problem (1)
(`main.tex:238-244, 343`). -/
theorem exists_optimal_feasible_dfa {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (M : DFA α (Fin n)), IsOptimalFeasibleDFA Q η n M := by
  classical
  have hex : ∃ n : ℕ, ∃ M : DFA α (Fin n), langDist Q (oracleLanguage Q) M.accepts ≤ η :=
    exists_feasible_dfa hQ hη
  let n₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨M₀, hM₀⟩
  refine ⟨n₀, M₀, hM₀, fun m M' hM' ↦ Nat.find_min' hex ⟨M', hM'⟩⟩

end DensityAndOptimality

section Truncation

/-- Finite set `α^k` of all strings of length exactly `k` over a finite alphabet `α`. -/
noncomputable def wordsOfLen (α : Type*) [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | k + 1 =>
    by classical
    exact (Finset.univ ×ˢ wordsOfLen α k).image fun p ↦ p.1 :: p.2

/-- Membership in `wordsOfLen α k` is equivalent to having length `k`. -/
@[simp]
theorem mem_wordsOfLen {α : Type*} [Fintype α] {k : ℕ} {x : List α} :
    x ∈ wordsOfLen α k ↔ x.length = k := by
  classical
  induction k generalizing x with
  | zero =>
    simp [wordsOfLen]
  | succ k ih =>
    cases x with
    | nil =>
      simp [wordsOfLen]
    | cons a xs =>
      simp only [wordsOfLen, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, ih, List.length_cons, Nat.succ_inj]
      constructor
      · rintro ⟨⟨a', xs'⟩, hlen, hcons⟩
        cases hcons
        exact hlen
      · intro hlen
        exact ⟨⟨a, xs⟩, hlen, rfl⟩

/-- Exact cardinality `|α^k| = |α|^k`. -/
theorem card_wordsOfLen (α : Type*) [Fintype α] (k : ℕ) :
    (wordsOfLen α k).card = (Fintype.card α) ^ k := by
  classical
  induction k with
  | zero =>
    simp [wordsOfLen]
  | succ k ih =>
    rw [wordsOfLen, Finset.card_image_of_injective]
    · rw [Finset.card_product, Finset.card_univ, ih, pow_succ']
    · rintro ⟨a₁, x₁⟩ ⟨a₂, x₂⟩ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2

/-- Finite set `α^{≤ k} = ⋃_{j=0}^k α^j` of strings of length at most `k` (`main.tex:509`). -/
noncomputable def wordsLeLen (α : Type*) [Fintype α] (k : ℕ) : Finset (List α) :=
  by classical
  exact (Finset.range (k + 1)).biUnion (wordsOfLen α)

variable {α : Type*} [Fintype α]

/-- Membership in `wordsLeLen α k` is equivalent to having length at most `k`. -/
@[simp]
theorem mem_wordsLeLen {k : ℕ} {x : List α} :
    x ∈ wordsLeLen α k ↔ x.length ≤ k := by
  classical
  simp [wordsLeLen]

/-- Length-`k` truncated language distance `d_Q^{≤ k}(L₁, L₂)` (`main.tex:522`). -/
@[expose]
noncomputable def truncDist (Q : ConfidenceOracle α) (k : ℕ)
    (L₁ L₂ : Language α) : ℝ :=
  ∑ x ∈ wordsLeLen α k,
    (symmDiff (langSet L₁) (langSet L₂)).indicator (fun y ↦ |Q.score y|) x

/-- Finite-sum formula for `truncDist`. -/
theorem truncDist_eq_sum_indicator (Q : ConfidenceOracle α) (k : ℕ)
    (L₁ L₂ : Language α) :
    truncDist Q k L₁ L₂ =
      ∑ x ∈ wordsLeLen α k,
        (symmDiff (langSet L₁) (langSet L₂)).indicator (fun y ↦ |Q.score y|) x :=
  rfl

/-- `truncDist` equals the measure of the symmetric difference intersected with `α^{≤ k}`. -/
theorem truncDist_eq_oracleMeasure (Q : ConfidenceOracle α) (k : ℕ)
    (L₁ L₂ : Language α) :
    truncDist Q k L₁ L₂ =
      oracleMeasure Q (symmDiff (langSet L₁) (langSet L₂) ∩
        (wordsLeLen α k : Set (List α))) := by
  rw [oracleMeasure_inter_finset, truncDist]

/-- Nonnegativity of `truncDist`. -/
theorem truncDist_nonneg (Q : ConfidenceOracle α) (k : ℕ) (L₁ L₂ : Language α) :
    0 ≤ truncDist Q k L₁ L₂ := by
  rw [truncDist_eq_oracleMeasure]
  exact oracleMeasure_nonneg Q _

/-- Monotonicity: truncated distance never exceeds full distance (`main.tex:535`). -/
theorem truncDist_le_langDist {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (k : ℕ) (L₁ L₂ : Language α) :
    truncDist Q k L₁ L₂ ≤ langDist Q L₁ L₂ := by
  rw [truncDist_eq_oracleMeasure, langDist]
  exact oracleMeasure_mono hQ Set.inter_subset_left

/-- Full distance is bounded by truncated distance plus tail mass beyond length `k`. -/
theorem langDist_le_truncDist_add_tail {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    (k : ℕ) (L₁ L₂ : Language α) :
    langDist Q L₁ L₂ ≤ truncDist Q k L₁ L₂ + oracleMeasure Q {x : List α | k < x.length} := by
  rw [langDist, truncDist_eq_oracleMeasure]
  have hsub : symmDiff (langSet L₁) (langSet L₂) ⊆
      (symmDiff (langSet L₁) (langSet L₂) ∩ (wordsLeLen α k : Set (List α))) ∪
        {x : List α | k < x.length} := by
    intro x hx
    by_cases hlen : x.length ≤ k
    · exact Or.inl ⟨hx, mem_wordsLeLen.mpr hlen⟩
    · exact Or.inr (Nat.lt_of_not_ge hlen)
  exact (oracleMeasure_mono hQ hsub).trans (oracleMeasure_union_le hQ _ _)

/-- If tail mass beyond length `k` is at most `η` and truncated distance is at most `η`, then full
distance is at most `2η` (`main.tex:524-532`). -/
theorem langDist_le_two_mul_of_truncDist {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {k : ℕ} {η : ℝ} {L : Language α}
    (htail : oracleMeasure Q {x : List α | k < x.length} ≤ η)
    (htrunc : truncDist Q k (oracleLanguage Q) L ≤ η) :
    langDist Q (oracleLanguage Q) L ≤ 2 * η := by
  have h := langDist_le_truncDist_add_tail hQ k (oracleLanguage Q) L
  linarith

/-- Bicriteria guarantee for the length-`k` truncation (`main.tex:524-538`): a minimal DFA `M_k`
achieving `d_Q^{≤ k}(L_Q, M_k) ≤ η` has size at most `|M*|` and full distance at most `2η`. -/
theorem trunc_optimal_bicriteria {Q : ConfidenceOracle α} (hQ : Q.IsSummable)
    {k m n : ℕ} {η : ℝ} {Mk : DFA α (Fin m)} {Mstar : DFA α (Fin n)}
    (htail : oracleMeasure Q {x : List α | k < x.length} ≤ η)
    (hMk_feas : truncDist Q k (oracleLanguage Q) Mk.accepts ≤ η)
    (hMk_min : ∀ (r : ℕ) (M' : DFA α (Fin r)),
      truncDist Q k (oracleLanguage Q) M'.accepts ≤ η → m ≤ r)
    (hMstar_feas : langDist Q (oracleLanguage Q) Mstar.accepts ≤ η) :
    m ≤ n ∧ langDist Q (oracleLanguage Q) Mk.accepts ≤ 2 * η := by
  refine ⟨hMk_min n Mstar ((truncDist_le_langDist hQ k _ _).trans hMstar_feas),
    langDist_le_two_mul_of_truncDist hQ htail hMk_feas⟩

end Truncation

section GeometricOracle

variable {α : Type*} [Fintype α]

/-- Geometric confidence decay `|Q(x)| = (λ |α|)^{-|x|}` (`main.tex:453, 459, 860`). -/
@[expose]
def IsGeometricOracle (Q : ConfidenceOracle α) (lam : ℝ) : Prop :=
  ∀ x : List α, |Q.score x| = ((lam * (Fintype.card α : ℝ)) ^ x.length)⁻¹

/-- Constructor building a geometric confidence oracle realizing any target language `L`. -/
noncomputable def mkGeometricOracle [Nonempty α] (L : Language α) (lam : ℝ) (hlam : 1 ≤ lam) :
    ConfidenceOracle α where
  score x := langIndicator L x * ((lam * (Fintype.card α : ℝ)) ^ x.length)⁻¹
  abs_score_le_one x := by
    have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α)
    have hbase : 1 ≤ lam * (Fintype.card α : ℝ) := by nlinarith
    have hpow : 1 ≤ (lam * (Fintype.card α : ℝ)) ^ x.length := one_le_pow₀ hbase
    have hind : |langIndicator L x| = 1 := by
      by_cases hx : x ∈ L <;> simp [hx]
    rw [abs_mul, hind, one_mul, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hpow

/-- `mkGeometricOracle` has the requested geometric weight decay. -/
theorem mkGeometricOracle_isGeometric [Nonempty α] (L : Language α) {lam : ℝ} (hlam : 1 ≤ lam) :
    IsGeometricOracle (mkGeometricOracle L lam hlam) lam := by
  intro x
  have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hbase : 0 ≤ lam * (Fintype.card α : ℝ) := by nlinarith
  have hind : |langIndicator L x| = 1 := by
    by_cases hx : x ∈ L <;> simp [hx]
  simp [mkGeometricOracle, abs_mul, hind, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hbase _))]

/-- `mkGeometricOracle` induces the target language `L`. -/
theorem oracleLanguage_mkGeometricOracle [Nonempty α] (L : Language α)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    oracleLanguage (mkGeometricOracle L lam hlam) = L := by
  ext x
  have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hpos : 0 < ((lam * (Fintype.card α : ℝ)) ^ x.length)⁻¹ :=
    inv_pos.mpr (pow_pos (by nlinarith) _)
  simp only [mem_oracleLanguage_iff, mkGeometricOracle]
  by_cases hx : x ∈ L
  · simp [hx, le_of_lt hpos]
  · simp [hx, not_le.mpr (neg_lt_zero.mpr hpos)]

/-- Every geometric oracle with `0 < λ` and nonempty `α` is nowhere zero. -/
theorem IsGeometricOracle.score_ne_zero [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 0 < lam) (x : List α) :
    Q.score x ≠ 0 := by
  intro h0
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  have hpos : 0 < ((lam * (Fintype.card α : ℝ)) ^ x.length)⁻¹ :=
    inv_pos.mpr (pow_pos (mul_pos hlam hcard) _)
  have heq := hgeom x
  rw [h0, abs_zero] at heq
  linarith

/-- Total weight on words of length `k` equals `λ^{-k}` for a geometric oracle. -/
theorem geom_sum_wordsOfLen [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (k : ℕ) :
    ∑ x ∈ wordsOfLen α k, |Q.score x| = (lam ^ k)⁻¹ := by
  have hcard_ne : ((Fintype.card α : ℝ) ^ k) ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))
  have hsum : ∑ x ∈ wordsOfLen α k, |Q.score x| =
      ((wordsOfLen α k).card : ℝ) * ((lam * (Fintype.card α : ℝ)) ^ k)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hgeom x, mem_wordsOfLen.mp hx]
  rw [hsum, card_wordsOfLen, Nat.cast_pow, mul_pow, mul_inv, mul_left_comm,
    mul_inv_cancel₀ hcard_ne, mul_one]

/-- Equivalence `List α ≃ Σ k : ℕ, {x : List α // x.length = k}` decomposing `α*` by length. -/
private def listLengthSigmaEquiv (α : Type*) :
    List α ≃ Σ k : ℕ, {x : List α // x.length = k} where
  toFun x := ⟨x.length, ⟨x, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨k, ⟨x, rfl⟩⟩
    rfl

/-- Fiber over length `k` is equivalent to the `Finset` `wordsOfLen α k`. -/
private def lengthFiberEquiv (k : ℕ) :
    {x : List α // x.length = k} ≃ wordsOfLen α k where
  toFun x := ⟨x.1, mem_wordsOfLen.mpr x.2⟩
  invFun x := ⟨x.1, mem_wordsOfLen.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tsum_lengthFiber_eq_sum (f : List α → ℝ) (k : ℕ) :
    (∑' x : {x : List α // x.length = k}, f x.1) = ∑ x ∈ wordsOfLen α k, f x := by
  have heq : (fun x : {x : List α // x.length = k} ↦ f x.1) =
      fun x ↦ f ((lengthFiberEquiv (α := α) k x).1) := rfl
  rw [heq, (lengthFiberEquiv (α := α) k).tsum_eq (fun y : wordsOfLen α k ↦ f y.1), tsum_fintype,
    Finset.sum_coe_sort]

/-- Decomposition of a summable series over `α*` into sums over word lengths `k : ℕ`. -/
theorem tsum_list_eq_tsum_length {f : List α → ℝ} (hf : Summable f) :
    ∑' x : List α, f x = ∑' k : ℕ, ∑ x ∈ wordsOfLen α k, f x := by
  have hcomp : Summable (fun p : Σ k : ℕ, {x : List α // x.length = k} ↦ f p.2.1) :=
    (listLengthSigmaEquiv α).symm.summable_iff.mpr hf
  calc
    ∑' x : List α, f x
      = ∑' p : Σ k : ℕ, {x : List α // x.length = k}, f p.2.1 :=
        ((listLengthSigmaEquiv α).symm.tsum_eq f).symm
    _ = ∑' k : ℕ, ∑' x : {x : List α // x.length = k}, f x.1 :=
        hcomp.tsum_sigma' (fun k ↦ hcomp.comp_injective sigma_mk_injective)
    _ = ∑' k : ℕ, ∑ x ∈ wordsOfLen α k, f x := by
        congr 1
        ext k
        exact tsum_lengthFiber_eq_sum f k

/-- Summability over `α*` of a nonnegative function is equivalent to summability of its length
slice sums. -/
theorem summable_list_iff_summable_length {f : List α → ℝ} (hnn : ∀ x, 0 ≤ f x) :
    Summable f ↔ Summable (fun k : ℕ ↦ ∑ x ∈ wordsOfLen α k, f x) := by
  have hcomp_iff : Summable f ↔
      Summable (fun p : Σ k : ℕ, {x : List α // x.length = k} ↦ f p.2.1) :=
    ((listLengthSigmaEquiv α).symm.summable_iff).symm
  rw [hcomp_iff]
  constructor
  · intro h
    have hsigma : Summable (fun k : ℕ ↦ ∑' x : {x : List α // x.length = k}, f x.1) := h.sigma
    simpa only [tsum_lengthFiber_eq_sum f] using hsigma
  · intro h
    rw [summable_sigma_of_nonneg (f := fun p : Σ k : ℕ, {x : List α // x.length = k} ↦ f p.2.1)
      (fun p ↦ hnn p.2.1)]
    refine ⟨fun k ↦ ?_, ?_⟩
    · have : Finite {x : List α // x.length = k} :=
        Finite.of_equiv (wordsOfLen α k) (lengthFiberEquiv (α := α) k).symm
      exact Summable.of_finite
    · simpa only [tsum_lengthFiber_eq_sum f] using h

/-- Convergence of a geometric oracle with `λ > 0` holds iff `λ > 1`. -/
theorem isSummable_of_isGeometricOracle_iff [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 0 < lam) :
    Q.IsSummable ↔ 1 < lam := by
  unfold ConfidenceOracle.IsSummable
  rw [summable_list_iff_summable_length (α := α) (fun _ ↦ abs_nonneg _)]
  have hslice : (fun k : ℕ ↦ ∑ x ∈ wordsOfLen α k, |Q.score x|) = fun k : ℕ ↦ lam⁻¹ ^ k := by
    ext k
    rw [geom_sum_wordsOfLen hgeom k, inv_pow]
  rw [hslice, summable_geometric_iff_norm_lt_one,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlam))]
  exact inv_lt_one_iff₀.trans (by
    constructor
    · rintro (h | h)
      · linarith
      · exact h
    · intro h
      exact Or.inr h)

/-- Convenience lemma: every geometric oracle with `λ > 1` is summable. -/
theorem IsGeometricOracle.isSummable [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam) :
    Q.IsSummable :=
  (isSummable_of_isGeometricOracle_iff hgeom (by linarith)).mpr hlam

/-- Total measure of `α*` for a geometric oracle with `λ > 1` equals `λ / (λ - 1)`. -/
theorem geom_oracleMeasure_univ [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam) :
    oracleMeasure Q Set.univ = lam / (lam - 1) := by
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hinv_nn : 0 ≤ lam⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    oracleMeasure Q Set.univ
      = ∑' x : List α, |Q.score x| := by simp [oracleMeasure]
    _ = ∑' k : ℕ, ∑ x ∈ wordsOfLen α k, |Q.score x| := tsum_list_eq_tsum_length hQ
    _ = ∑' k : ℕ, (lam⁻¹) ^ k := by
        congr 1; ext k; rw [geom_sum_wordsOfLen hgeom k, inv_pow]
    _ = (1 - lam⁻¹)⁻¹ := tsum_geometric_of_lt_one hinv_nn hinv_lt
    _ = lam / (lam - 1) := by
        have hlam0 : lam ≠ 0 := by linarith
        have hsub0 : lam - 1 ≠ 0 := by linarith
        field_simp [hlam0, hsub0]

/-- Tail measure beyond length `k` for a geometric oracle with `λ > 1` equals
`(λ^k * (λ - 1))⁻¹`. -/
theorem geom_tail_measure [Nonempty α] {Q : ConfidenceOracle α} {lam : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam) (k : ℕ) :
    oracleMeasure Q {x : List α | k < x.length} = (lam ^ k * (lam - 1))⁻¹ := by
  classical
  have hQ : Q.IsSummable := hgeom.isSummable hlam
  have hinv_lt : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hpart := oracleMeasure_add_compl hQ (wordsLeLen α k : Set (List α))
  have hcompl : (wordsLeLen α k : Set (List α))ᶜ = {x : List α | k < x.length} := by
    ext x
    simp [Set.mem_compl_iff, not_le]
  rw [hcompl, oracleMeasure_finset, geom_oracleMeasure_univ hgeom hlam] at hpart
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) (wordsOfLen α) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((mem_wordsOfLen.mp hxi).symm.trans (mem_wordsOfLen.mp hxj))
  have hfin : ∑ x ∈ wordsLeLen α k, |Q.score x| =
      ∑ j ∈ Finset.range (k + 1), (lam⁻¹) ^ j := by
    rw [wordsLeLen, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [geom_sum_wordsOfLen hgeom j, inv_pow]
  rw [hfin, geom_sum_eq (ne_of_lt hinv_lt)] at hpart
  have hlam0 : lam ≠ 0 := by linarith
  have hsub0 : lam - 1 ≠ 0 := by linarith
  have h1sub0 : 1 - lam ≠ 0 := by linarith
  have hpow0 : lam ^ k ≠ 0 := pow_ne_zero k hlam0
  have hinv_sub0 : lam⁻¹ - 1 ≠ 0 := by
    intro h
    have : lam⁻¹ = 1 := sub_eq_zero.mp h
    linarith
  have hcalc : lam / (lam - 1) - ((lam⁻¹) ^ (k + 1) - 1) / (lam⁻¹ - 1) =
      (lam ^ k * (lam - 1))⁻¹ := by
    rw [inv_pow]
    field_simp [hlam0, hsub0, h1sub0, hpow0, hinv_sub0]
    ring
  linarith

/-- Logarithmic truncation depth `k = ⌈log(1 / ((λ - 1) η)) / log λ⌉` suffices for the geometric
tail beyond length `k` to be at most `η` (`main.tex:538-545`). -/
theorem geom_truncation_log_bound [Nonempty α] {Q : ConfidenceOracle α} {lam η : ℝ}
    (hgeom : IsGeometricOracle Q lam) (hlam : 1 < lam) (hη : 0 < η)
    {k : ℕ} (hk : Real.log (1 / ((lam - 1) * η)) / Real.log lam ≤ k) :
    oracleMeasure Q {x : List α | k < x.length} ≤ η := by
  rw [geom_tail_measure hgeom hlam k]
  have hsub : 0 < lam - 1 := by linarith
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hpos_arg : 0 < 1 / ((lam - 1) * η) := div_pos one_pos (mul_pos hsub hη)
  have hmul : Real.log (1 / ((lam - 1) * η)) ≤ (k : ℝ) * Real.log lam :=
    (div_le_iff₀ hlog).mp hk
  have hexp : 1 / ((lam - 1) * η) ≤ lam ^ k := by
    calc
      1 / ((lam - 1) * η)
        = Real.exp (Real.log (1 / ((lam - 1) * η))) := (Real.exp_log hpos_arg).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log lam) := Real.exp_le_exp.mpr hmul
      _ = lam ^ k := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hpow_pos : 0 < lam ^ k := pow_pos (by linarith) k
  rw [inv_le_iff_one_le_mul₀ (mul_pos hpow_pos hsub)]
  have h1 : 1 ≤ lam ^ k * ((lam - 1) * η) := (div_le_iff₀ (mul_pos hsub hη)).mp hexp
  linarith

end GeometricOracle

end Papers.arxiv_2311_10963
