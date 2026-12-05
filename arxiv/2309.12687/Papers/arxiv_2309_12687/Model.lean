module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meera Pai, Nikhil Karamchandani,
   Jayakrishnan Nair, "Fixed confidence community mode estimation", arXiv:2309.12687v1,
   https://arxiv.org/abs/2309.12687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# Community Mode Estimation: Sampling Models and Algorithms

This module defines the population partition model (`CommunityPartition`), the i.i.d. identityless
sampling model (`identitylessMeasure`), the Markovian identity-based sampling model
(`identityBasedMeasure`), sequential fixed-confidence stopping/estimation procedures
(`IdentitylessAlg`, `IdentityBasedAlg`, `IsDeltaPCIdentityless`, `IsDeltaPCIdentityBased`),
empirical statistics (`countAt`, `empFreq`, `empMode`, `empRunnerUp`, `distinctCountAt`,
`distinctMode`, `distinctRunnerUp`), and the identityless information rate `gStar`.

## Main declarations

- `CommunityPartition`, `CommunityPartition.totalSize`, `CommunityPartition.prob`,
  `CommunityPartition.popSimplex`, `IsOrdered`.
- `identitylessMeasure`, `sampleFiltration`, `IdentitylessAlg`, `IsDeltaPCIdentityless`.
- `countAt`, `empFreq`, `empMode`, `empRunnerUp`, `gStar`.
- `PopMember`, `idFullMeasure`, `obsFromMember`, `identityBasedMeasure`, `idFiltration`,
  `IdentityBasedAlg`, `IsDeltaPCIdentityBased`, `distinctCountAt`, `distinctMode`,
  `distinctRunnerUp`.
- `examplePartitionI1`, `examplePartitionI1_ordered`: active non-degenerate partition instance.

## Source correspondence

From `revised_model.tex` (`arXiv:2309.12687v1`):

- Section 2: population partition `d₁ > d₂ ≥ ... ≥ d_K`, identityless sampling process,
  identity-based observation process `(x_t, σ_t)`, and `δ`-PC fixed-confidence algorithms.
- Section 3 (`revised_identityless.tex`): `N_i(t)`, `\hat{p}_i(t)`, `\hat{a}_t`, `\hat{b}_t`,
  and `g*(p)`.
- Section 4 (`revised_identity.tex`): `S_j(t)`, `\tilde{a}_t`, `\tilde{b}_t`.

## Formalization notes

None in Section 2 (`revised_model.tex`).
-/

@[expose] public section

open Convexity InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_12687

/-! ### Community partition model -/

/-- A population partitioned into `K` nonempty communities with sizes `sizes j ≥ 1` and a unique
strict mode `mode`. -/
@[ext]
structure CommunityPartition (K : ℕ) where
  /-- Size `d_j` of community `j`. -/
  sizes : Fin K → ℕ
  /-- Every community in the partition is nonempty (`d_j ≥ 1`). -/
  pos : ∀ j : Fin K, 0 < sizes j
  /-- Unique largest community (mode). -/
  mode : Fin K
  /-- Strict uniqueness of the mode: `d_j < d_mode` for all `j ≠ mode`. -/
  mode_strict : ∀ j : Fin K, j ≠ mode → sizes j < sizes mode

namespace CommunityPartition

variable {K : ℕ}

/-- Total population size `N = ∑ j, d_j`. -/
def totalSize (d : CommunityPartition K) : ℕ := ∑ j : Fin K, d.sizes j

theorem totalSize_def (d : CommunityPartition K) :
    d.totalSize = ∑ j : Fin K, d.sizes j := rfl

theorem totalSize_pos [NeZero K] (d : CommunityPartition K) : 0 < d.totalSize :=
  Finset.sum_pos (fun j _ ↦ d.pos j) Finset.univ_nonempty

theorem sizes_lt_totalSize (hK : 2 ≤ K) (d : CommunityPartition K) (j : Fin K) :
    d.sizes j < d.totalSize := by
  classical
  have hne : ∃ k : Fin K, k ≠ j := by
    rcases eq_or_ne j ⟨0, by omega⟩ with rfl | hj
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, hj.symm⟩
  obtain ⟨k, hkj⟩ := hne
  have hle : d.sizes k ≤ ∑ i ∈ Finset.univ.erase j, d.sizes i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩)
  have hsum : d.sizes j + d.sizes k ≤ d.totalSize := by
    rw [totalSize_def, ← Finset.add_sum_erase Finset.univ d.sizes (Finset.mem_univ j)]
    exact Nat.add_le_add_left hle _
  have hkpos := d.pos k
  omega

/-- Community sampling probability `p_j = d_j / N` as a real number. -/
noncomputable def prob (d : CommunityPartition K) (j : Fin K) : ℝ :=
  (d.sizes j : ℝ) / (d.totalSize : ℝ)

theorem prob_def (d : CommunityPartition K) (j : Fin K) :
    d.prob j = (d.sizes j : ℝ) / (d.totalSize : ℝ) := rfl

theorem prob_pos [NeZero K] (d : CommunityPartition K) (j : Fin K) : 0 < d.prob j :=
  div_pos (Nat.cast_pos.mpr (d.pos j)) (Nat.cast_pos.mpr d.totalSize_pos)

theorem prob_lt_one (hK : 2 ≤ K) (d : CommunityPartition K) (j : Fin K) : d.prob j < 1 := by
  have : NeZero K := ⟨by omega⟩
  rw [prob_def, div_lt_one (Nat.cast_pos.mpr d.totalSize_pos)]
  exact Nat.cast_lt.mpr (d.sizes_lt_totalSize hK j)

theorem sum_prob [NeZero K] (d : CommunityPartition K) : ∑ j : Fin K, d.prob j = 1 := by
  simp only [prob_def, ← Finset.sum_div]
  have hN : (d.totalSize : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.totalSize_pos.ne'
  rw [← Nat.cast_sum, ← totalSize_def, div_self hN]

theorem prob_lt_prob_mode (d : CommunityPartition K) {j : Fin K} (hj : j ≠ d.mode) :
    d.prob j < d.prob d.mode := by
  have hpos : 0 < (d.totalSize : ℝ) :=
    Nat.cast_pos.mpr (Finset.sum_pos (fun k _ ↦ d.pos k) ⟨j, Finset.mem_univ j⟩)
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (d.mode_strict j hj)) hpos

/-- Canonical `StdSimplex NNReal (Fin K)` probability vector `p_j = d_j / N`. -/
noncomputable def popSimplex [NeZero K] (d : CommunityPartition K) : StdSimplex NNReal (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ (⟨d.prob j, (d.prob_pos j).le⟩ : ℝ≥0)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.eq
    simp only [NNReal.coe_sum, NNReal.coe_one]
    change ∑ x : Fin K, (d.prob x) = 1
    exact d.sum_prob

@[simp]
theorem popSimplex_weights [NeZero K] (d : CommunityPartition K) (j : Fin K) :
    (d.popSimplex.weights j : ℝ) = d.prob j := rfl

end CommunityPartition

/-- Standard descending ordering `d₁ > d₂ ≥ ... ≥ d_K` with community `0` as the unique mode. -/
def IsOrdered {K : ℕ} (d : CommunityPartition K) : Prop :=
  Antitone d.sizes ∧ d.mode.val = 0

theorem isOrdered_iff {K : ℕ} (d : CommunityPartition K) :
    IsOrdered d ↔ Antitone d.sizes ∧ d.mode.val = 0 := Iff.rfl

theorem IsOrdered.mode_val_eq {K : ℕ} {d : CommunityPartition K} (hd : IsOrdered d) :
    d.mode.val = 0 := hd.2

theorem IsOrdered.mode_eq {K : ℕ} [NeZero K] {d : CommunityPartition K} (hd : IsOrdered d) :
    d.mode = 0 := Fin.ext hd.2

theorem IsOrdered.sizes_one_lt_zero {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) : d.sizes ⟨1, by omega⟩ < d.sizes ⟨0, by omega⟩ := by
  have hmode : d.mode = ⟨0, by omega⟩ := Fin.ext hd.2
  have hne : (⟨1, by omega⟩ : Fin K) ≠ d.mode := by
    rw [hmode]; simp [Fin.ext_iff]
  simpa only [hmode] using d.mode_strict ⟨1, by omega⟩ hne

theorem IsOrdered.sizes_le_one {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K}
    (hd : IsOrdered d) {j : Fin K} (hj : j.val ≠ 0) :
    d.sizes j ≤ d.sizes ⟨1, by omega⟩ := by
  apply hd.1
  change 1 ≤ j.val
  omega

/-- Concrete non-degenerate ordered partition `[20, 12, 8, 5, 5]` (instance `I₁` from the paper),
verifying intended-domain inhabitation. -/
def examplePartitionI1 : CommunityPartition 5 where
  sizes := ![20, 12, 8, 5, 5]
  pos j := by fin_cases j <;> simp
  mode := 0
  mode_strict j hj := by fin_cases j <;> simp_all

theorem examplePartitionI1_ordered : IsOrdered examplePartitionI1 := by
  refine ⟨fun i j hij ↦ ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [examplePartitionI1]

/-! ### Identityless sampling model -/

section Identityless

/-- The i.i.d. law of community observations under identityless sampling from `d`. -/
noncomputable def identitylessMeasure {K : ℕ} [NeZero K] (d : CommunityPartition K) :
    Measure (ℕ → Fin K) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure d.popSimplex)

theorem identitylessMeasure_def {K : ℕ} [NeZero K] (d : CommunityPartition K) :
    identitylessMeasure d =
      Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure d.popSimplex) := rfl

noncomputable instance instIsProbabilityMeasure_identitylessMeasure
    {K : ℕ} [NeZero K] (d : CommunityPartition K) :
    IsProbabilityMeasure (identitylessMeasure d) := by
  rw [identitylessMeasure_def]
  infer_instance

/-- Canonical filtration generated by identityless community observations `(x₀, ..., x_{t-1})`. -/
def sampleFiltration (K : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin K)) :=
  ProbabilityTheory.prefixFiltration (fun t (ω : ℕ → Fin K) ↦ ω t) measurable_pi_apply

theorem sampleFiltration_def (K : ℕ) :
    sampleFiltration K =
      ProbabilityTheory.prefixFiltration (fun t (ω : ℕ → Fin K) ↦ ω t) measurable_pi_apply := rfl

theorem sampleFiltration_apply (K t : ℕ) :
    sampleFiltration K t =
      ⨆ (k : ℕ) (_ : k < t), MeasurableSpace.comap (fun ω : ℕ → Fin K ↦ ω k) inferInstance := by
  rw [sampleFiltration_def, ProbabilityTheory.prefixFiltration_def]

/-- Sequential mode-estimation algorithm under identityless sampling: a stopping time wrt
`sampleFiltration K` and a stopped-σ-algebra measurable estimator. -/
structure IdentitylessAlg (K : ℕ) where
  /-- Stopping time `τ_δ` taking values in `ℕ∞`. -/
  stop : (ℕ → Fin K) → WithTop ℕ
  /-- Stopping-time measurability wrt `sampleFiltration K`. -/
  isStoppingTime : IsStoppingTime (sampleFiltration K) stop
  /-- Estimated community mode `â_{τ_δ}`. -/
  est : (ℕ → Fin K) → Fin K
  /-- Estimator measurability wrt the stopped σ-algebra `ℱ_τ`. -/
  est_measurable : Measurable[isStoppingTime.measurableSpace] est

/-- A sequential identityless algorithm is `δ`-PC if its error probability is at most `δ` on every
valid community partition `d`. -/
def IsDeltaPCIdentityless (K : ℕ) [NeZero K] (alg : IdentitylessAlg K) (δ : ℝ) : Prop :=
  ∀ d : CommunityPartition K,
    (identitylessMeasure d).real {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω ≠ d.mode} ≤ δ

theorem isDeltaPCIdentityless_def (K : ℕ) [NeZero K] (alg : IdentitylessAlg K) (δ : ℝ) :
    IsDeltaPCIdentityless K alg δ ↔
      ∀ d : CommunityPartition K,
        (identitylessMeasure d).real {ω | alg.stop ω ≠ ⊤ ∧ alg.est ω ≠ d.mode} ≤ δ := Iff.rfl

/-- Number of samples `N_i(t)` from community `i` among the first `t` observations. -/
def countAt {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℕ :=
  ((Finset.range t).filter (fun s ↦ ω s = i)).card

theorem countAt_def {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    countAt i t ω = ((Finset.range t).filter (fun s ↦ ω s = i)).card := rfl

theorem countAt_eq_sum {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    countAt i t ω = ∑ s ∈ Finset.range t, if ω s = i then 1 else 0 := by
  rw [countAt_def, Finset.card_filter]

@[simp]
theorem countAt_zero {K : ℕ} (i : Fin K) (ω : ℕ → Fin K) : countAt i 0 ω = 0 := by
  simp [countAt]

theorem countAt_succ {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    countAt i (t + 1) ω = countAt i t ω + if ω t = i then 1 else 0 := by
  rw [countAt_eq_sum, Finset.sum_range_succ, ← countAt_eq_sum]

theorem sum_countAt {K : ℕ} (t : ℕ) (ω : ℕ → Fin K) :
    ∑ i : Fin K, countAt i t ω = t := by
  simp_rw [countAt_eq_sum]
  rw [Finset.sum_comm]
  simp

theorem countAt_mono {K : ℕ} (i : Fin K) {s t : ℕ} (hst : s ≤ t) (ω : ℕ → Fin K) :
    countAt i s ω ≤ countAt i t ω := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [countAt_succ]; omega)

theorem measurable_countAt {K : ℕ} (i : Fin K) (t : ℕ) :
    Measurable[sampleFiltration K t] (countAt i t) := by
  induction t with
  | zero =>
    rw [funext (countAt_zero i)]
    exact measurable_const
  | succ t ih =>
    have hfun : countAt i (t + 1) = fun ω ↦ countAt i t ω + if ω t = i then 1 else 0 :=
      funext (countAt_succ i t)
    rw [hfun]
    have h1 : Measurable[sampleFiltration K (t + 1)] (countAt i t) :=
      ih.mono ((sampleFiltration K).mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[sampleFiltration K (t + 1)]
        (fun ω : ℕ → Fin K ↦ if ω t = i then 1 else 0) :=
      (measurable_of_countable (fun x : Fin K ↦ if x = i then 1 else 0)).comp
        (ProbabilityTheory.measurable_prefixFiltration_succ _ measurable_pi_apply t)
    exact h1.add h2

/-- Empirical frequency `p̂_i(t) = N_i(t) / t` (totalized to `0` at `t = 0`). -/
noncomputable def empFreq {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) : ℝ :=
  (countAt i t ω : ℝ) / (t : ℝ)

theorem empFreq_def {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    empFreq i t ω = (countAt i t ω : ℝ) / (t : ℝ) := rfl

theorem empFreq_nonneg {K : ℕ} (i : Fin K) (t : ℕ) (ω : ℕ → Fin K) :
    0 ≤ empFreq i t ω := by
  rw [empFreq_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Deterministic tie-breaking comparator selecting the index with higher count, breaking ties
by smaller `Fin` index. -/
def maxBy {K : ℕ} (f : Fin K → ℕ) (a b : Fin K) : Fin K :=
  if f b < f a ∨ (f b = f a ∧ a ≤ b) then a else b

/-- Commutativity of `maxBy f`. -/
theorem maxBy_comm {K : ℕ} (f : Fin K → ℕ) : Std.Commutative (maxBy f) where
  comm a b := by
    dsimp only [maxBy]
    split_ifs <;> simp_all only [Fin.ext_iff, Fin.le_def] <;> omega

/-- Associativity of `maxBy f`. -/
theorem maxBy_assoc {K : ℕ} (f : Fin K → ℕ) : Std.Associative (maxBy f) where
  assoc a b c := by
    dsimp only [maxBy]
    split_ifs <;> simp_all only [Fin.ext_iff, Fin.le_def] <;> omega

attribute [local instance] maxBy_comm maxBy_assoc

private lemma fold_max_spec {K : ℕ} (f : Fin K → ℕ) (s : Finset (Fin K)) (init : Fin K) :
    let m := s.fold (maxBy f) init id
    (m = init ∨ m ∈ s) ∧ f init ≤ f m ∧ ∀ j ∈ s, f j ≤ f m := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    dsimp only
    rw [Finset.fold_insert hx]
    set m := s.fold (maxBy f) init id
    rcases ih with ⟨hm_mem, hinit, hs⟩
    change (maxBy f x m = init ∨ maxBy f x m ∈ insert x s) ∧
      f init ≤ f (maxBy f x m) ∧ ∀ j ∈ insert x s, f j ≤ f (maxBy f x m)
    dsimp only [maxBy]
    split_ifs with hxm
    · refine ⟨Or.inr (Finset.mem_insert_self x s), le_trans hinit ?_, fun j hj ↦ ?_⟩
      · rcases hxm with hlt | ⟨heq, _⟩ <;> omega
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact le_rfl
        · have hjm := hs j hjs
          rcases hxm with hlt | ⟨heq, _⟩ <;> omega
    · refine ⟨?_, hinit, fun j hj ↦ ?_⟩
      · exact hm_mem.imp id (Finset.mem_insert_of_mem)
      · rcases Finset.mem_insert.mp hj with rfl | hjs
        · omega
        · exact hs j hjs

/-- Generic deterministic `argmax` on a nonempty finset `s : Finset (Fin K)` wrt `f : Fin K → ℕ`. -/
def finMaxOn {K : ℕ} (f : Fin K → ℕ) (s : Finset (Fin K)) (hs : s.Nonempty) : Fin K :=
  let init := Finset.min' s hs
  s.fold (maxBy f) init id

theorem finMaxOn_mem {K : ℕ} (f : Fin K → ℕ) (s : Finset (Fin K)) (hs : s.Nonempty) :
    finMaxOn f s hs ∈ s := by
  rcases (fold_max_spec f s (Finset.min' s hs)).1 with h | h
  · rw [finMaxOn, h]; exact Finset.min'_mem s hs
  · exact h

theorem le_finMaxOn {K : ℕ} (f : Fin K → ℕ) (s : Finset (Fin K)) (hs : s.Nonempty)
    {j : Fin K} (hj : j ∈ s) : f j ≤ f (finMaxOn f s hs) :=
  (fold_max_spec f s (Finset.min' s hs)).2.2 j hj

/-- Empirical mode `â_t = argmax_{i ∈ Fin K} N_i(t)` (breaking ties by smallest index). -/
def empMode {K : ℕ} [NeZero K] (t : ℕ) (ω : ℕ → Fin K) : Fin K :=
  finMaxOn (fun i ↦ countAt i t ω) Finset.univ Finset.univ_nonempty

theorem empMode_spec {K : ℕ} [NeZero K] (t : ℕ) (ω : ℕ → Fin K) (j : Fin K) :
    countAt j t ω ≤ countAt (empMode t ω) t ω :=
  le_finMaxOn (fun i ↦ countAt i t ω) _ _ (Finset.mem_univ j)

theorem empFreq_le_empMode {K : ℕ} [NeZero K] (t : ℕ) (ω : ℕ → Fin K) (j : Fin K) :
    empFreq j t ω ≤ empFreq (empMode t ω) t ω := by
  simp only [empFreq_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (empMode_spec t ω j)) (Nat.cast_nonneg _)

/-- Empirical runner-up community `b̂_t = argmax_{j ≠ â_t} N_j(t)` (defined for `2 ≤ K`). -/
def empRunnerUp {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) : Fin K :=
  let s := Finset.univ.erase (empMode t ω)
  have hs : s.Nonempty := by
    have hcard : 0 < s.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  finMaxOn (fun i ↦ countAt i t ω) s hs

theorem empRunnerUp_ne {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    empRunnerUp hK t ω ≠ empMode t ω :=
  Finset.ne_of_mem_erase (finMaxOn_mem _ _ _)

theorem empRunnerUp_spec {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K)
    {j : Fin K} (hj : j ≠ empMode t ω) :
    countAt j t ω ≤ countAt (empRunnerUp hK t ω) t ω :=
  le_finMaxOn (fun i ↦ countAt i t ω) _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

theorem empFreq_le_empRunnerUp {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K)
    {j : Fin K} (hj : j ≠ empMode t ω) :
    empFreq j t ω ≤ empFreq (empRunnerUp hK t ω) t ω := by
  simp only [empFreq_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (empRunnerUp_spec hK t ω hj)) (Nat.cast_nonneg _)

theorem empRunnerUp_le_empMode {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (ω : ℕ → Fin K) :
    countAt (empRunnerUp hK t ω) t ω ≤ countAt (empMode t ω) t ω :=
  empMode_spec t ω _

/-- Information rate `g*(p) = (p₀ + p₁) * kl(p₀ / (p₀ + p₁), 1/2)` governing identityless
sample complexity for ordered `p`. -/
noncomputable def gStar {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) : ℝ :=
  let p₀ := p ⟨0, by omega⟩
  let p₁ := p ⟨1, by omega⟩
  (p₀ + p₁) * binaryKLDiv (p₀ / (p₀ + p₁)) (1 / 2)

theorem gStar_def {K : ℕ} (hK : 2 ≤ K) (p : Fin K → ℝ) :
    gStar hK p =
      (p ⟨0, by omega⟩ + p ⟨1, by omega⟩) *
        binaryKLDiv (p ⟨0, by omega⟩ / (p ⟨0, by omega⟩ + p ⟨1, by omega⟩)) (1 / 2) := rfl

theorem gStar_pos {K : ℕ} (hK : 2 ≤ K) {d : CommunityPartition K} (hd : IsOrdered d) :
    0 < gStar hK d.prob := by
  have : NeZero K := ⟨by omega⟩
  set p₀ := d.prob ⟨0, by omega⟩
  set p₁ := d.prob ⟨1, by omega⟩
  have hp₀ : 0 < p₀ := d.prob_pos _
  have hp₁ : 0 < p₁ := d.prob_pos _
  have hsum : 0 < p₀ + p₁ := add_pos hp₀ hp₁
  have hlt : p₁ < p₀ := by
    have hmode : d.mode = ⟨0, by omega⟩ := Fin.ext hd.2
    have hne : (⟨1, by omega⟩ : Fin K) ≠ d.mode := by
      rw [hmode]; simp [Fin.ext_iff]
    simpa only [p₁, p₀, hmode] using d.prob_lt_prob_mode hne
  have hratio_mem : p₀ / (p₀ + p₁) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hp₀.le hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  have hratio_ne : p₀ / (p₀ + p₁) ≠ (1 / 2 : ℝ) := by
    intro heq
    have : 2 * p₀ = p₀ + p₁ := by
      field_simp [hsum.ne'] at heq
      linarith
    linarith
  have hkl_pos : 0 < binaryKLDiv (p₀ / (p₀ + p₁)) (1 / 2) :=
    (binaryKLDiv_pos_iff hratio_mem ⟨by norm_num, by norm_num⟩).mpr hratio_ne
  exact mul_pos hsum hkl_pos

end Identityless

/-! ### Identity-based sampling model -/

section IdentityBased

/-- Individual member `(comm, idx)` of a population with community sizes `d : Fin K → ℕ`. -/
@[ext]
structure PopMember {K : ℕ} (d : Fin K → ℕ) where
  /-- Community of the individual. -/
  comm : Fin K
  /-- Index within the community. -/
  idx : Fin (d comm)
  deriving DecidableEq

instance instMeasurableSpace_popMember {K : ℕ} (d : Fin K → ℕ) :
    MeasurableSpace (PopMember d) := ⊤

instance instDiscreteMeasurableSpace_popMember {K : ℕ} (d : Fin K → ℕ) :
    DiscreteMeasurableSpace (PopMember d) := ⟨fun _ ↦ trivial⟩

/-- Equivalence between `PopMember d` and the dependent sum `Σ j, Fin (d j)`. -/
def popMemberEquivSigma {K : ℕ} (d : Fin K → ℕ) :
    PopMember d ≃ Σ j : Fin K, Fin (d j) where
  toFun m := ⟨m.comm, m.idx⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype_popMember {K : ℕ} (d : Fin K → ℕ) : Fintype (PopMember d) :=
  Fintype.ofEquiv _ (popMemberEquivSigma d).symm

theorem card_popMember {K : ℕ} (d : Fin K → ℕ) :
    Fintype.card (PopMember d) = ∑ j : Fin K, d j := by
  rw [Fintype.card_congr (popMemberEquivSigma d), Fintype.card_sigma]
  simp

/-- Probability measure of i.i.d. uniform draws of individuals from `PopMember d`. -/
noncomputable def idFullMeasure {K : ℕ} (d : Fin K → ℕ) : Measure (ℕ → PopMember d) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn Set.univ)

theorem idFullMeasure_def {K : ℕ} (d : Fin K → ℕ) :
    idFullMeasure d = Measure.infinitePi (fun _ : ℕ ↦ uniformOn Set.univ) := rfl

theorem isProbabilityMeasure_idFullMeasure
    {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j) :
    IsProbabilityMeasure (idFullMeasure d) := by
  obtain ⟨j, hj⟩ := hd
  have : Nonempty (PopMember d) := ⟨⟨j, ⟨0, hj⟩⟩⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (PopMember d))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [idFullMeasure_def]
  infer_instance

/-- Observation map `(x_t, σ_t)` extracting community label and first-visit indicator (`true` for
first observation, `false` for repeat) from a sequence of sampled individuals. -/
def obsFromMember {K : ℕ} (d : Fin K → ℕ) (ω : ℕ → PopMember d) (t : ℕ) : Fin K × Bool :=
  ((ω t).comm, decide (∀ s < t, ω s ≠ ω t))

theorem obsFromMember_def {K : ℕ} (d : Fin K → ℕ) (ω : ℕ → PopMember d) (t : ℕ) :
    obsFromMember d ω t = ((ω t).comm, decide (∀ s < t, ω s ≠ ω t)) := rfl

theorem measurable_obsFromMember {K : ℕ} (d : Fin K → ℕ) : Measurable (obsFromMember d) := by
  refine Measurable.of_eval fun t ↦ ?_
  have h1 : Measurable (fun ω : ℕ → PopMember d ↦ (ω t).comm) :=
    (measurable_of_countable (fun m : PopMember d ↦ m.comm)).comp (measurable_pi_apply t)
  have h2 : Measurable (fun ω : ℕ → PopMember d ↦ decide (∀ s < t, ω s ≠ ω t)) := by
    have hfin : (fun ω : ℕ → PopMember d ↦ decide (∀ s < t, ω s ≠ ω t)) =
        fun ω ↦ decide (∀ s : Fin t, ω s.1 ≠ ω t) := by
      ext ω
      simp [Fin.forall_iff]
    rw [hfin]
    have hm : Measurable (fun ω : ℕ → PopMember d ↦ (fun s : Fin t ↦ ω s.1, ω t)) :=
      (Measurable.of_eval fun s : Fin t ↦ measurable_pi_apply s.1).prodMk (measurable_pi_apply t)
    exact (measurable_of_countable
      (fun p : (Fin t → PopMember d) × PopMember d ↦ decide (∀ s : Fin t, p.1 s ≠ p.2))).comp hm
  exact h1.prodMk h2

/-- Law of the Markovian observation process `(x_t, σ_t)_{t ≥ 0}` under identity-based sampling
with community sizes `d : Fin K → ℕ`. -/
noncomputable def identityBasedMeasure {K : ℕ} (d : Fin K → ℕ) : Measure (ℕ → Fin K × Bool) :=
  (idFullMeasure d).map (obsFromMember d)

theorem identityBasedMeasure_def {K : ℕ} (d : Fin K → ℕ) :
    identityBasedMeasure d = (idFullMeasure d).map (obsFromMember d) := rfl

theorem isProbabilityMeasure_identityBasedMeasure
    {K : ℕ} (d : Fin K → ℕ) (hd : ∃ j : Fin K, 0 < d j) :
    IsProbabilityMeasure (identityBasedMeasure d) := by
  have := isProbabilityMeasure_idFullMeasure d hd
  rw [identityBasedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_obsFromMember d).aemeasurable).mpr
    inferInstance

/-- Canonical filtration generated by identity-based observations
`((x₀, σ₀), ..., (x_{t-1}, σ_{t-1}))`. -/
def idFiltration (K : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin K × Bool)) :=
  ProbabilityTheory.prefixFiltration (fun t (y : ℕ → Fin K × Bool) ↦ y t) measurable_pi_apply

theorem idFiltration_def (K : ℕ) :
    idFiltration K =
      ProbabilityTheory.prefixFiltration (fun t (y : ℕ → Fin K × Bool) ↦ y t)
        measurable_pi_apply := rfl

/-- Sequential mode-estimation algorithm under identity-based sampling. -/
structure IdentityBasedAlg (K : ℕ) where
  /-- Stopping time `τ_δ` taking values in `ℕ∞`. -/
  stop : (ℕ → Fin K × Bool) → WithTop ℕ
  /-- Stopping-time measurability wrt `idFiltration K`. -/
  isStoppingTime : IsStoppingTime (idFiltration K) stop
  /-- Estimated community mode `â_{τ_δ}`. -/
  est : (ℕ → Fin K × Bool) → Fin K
  /-- Estimator measurability wrt the stopped σ-algebra `ℱ_τ`. -/
  est_measurable : Measurable[isStoppingTime.measurableSpace] est

/-- A sequential identity-based algorithm is `δ`-PC if its error probability is at most `δ` on
every valid community partition `d`. -/
def IsDeltaPCIdentityBased (K : ℕ) (alg : IdentityBasedAlg K) (δ : ℝ) : Prop :=
  ∀ d : CommunityPartition K,
    (identityBasedMeasure d.sizes).real {y | alg.stop y ≠ ⊤ ∧ alg.est y ≠ d.mode} ≤ δ

theorem isDeltaPCIdentityBased_def (K : ℕ) (alg : IdentityBasedAlg K) (δ : ℝ) :
    IsDeltaPCIdentityBased K alg δ ↔
      ∀ d : CommunityPartition K,
        (identityBasedMeasure d.sizes).real {y | alg.stop y ≠ ⊤ ∧ alg.est y ≠ d.mode} ≤ δ :=
  Iff.rfl

/-- Number of distinct individuals `S_j(t)` seen from community `j` in the first `t` epochs. -/
def distinctCountAt {K : ℕ} (j : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) : ℕ :=
  ((Finset.range t).filter (fun s ↦ y s = (j, true))).card

theorem distinctCountAt_def {K : ℕ} (j : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) :
    distinctCountAt j t y = ((Finset.range t).filter (fun s ↦ y s = (j, true))).card := rfl

theorem distinctCountAt_eq_sum {K : ℕ} (j : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) :
    distinctCountAt j t y = ∑ s ∈ Finset.range t, if y s = (j, true) then 1 else 0 := by
  rw [distinctCountAt_def, Finset.card_filter]

@[simp]
theorem distinctCountAt_zero {K : ℕ} (j : Fin K) (y : ℕ → Fin K × Bool) :
    distinctCountAt j 0 y = 0 := by
  simp [distinctCountAt]

theorem distinctCountAt_succ {K : ℕ} (j : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) :
    distinctCountAt j (t + 1) y =
      distinctCountAt j t y + if y t = (j, true) then 1 else 0 := by
  rw [distinctCountAt_eq_sum, Finset.sum_range_succ, ← distinctCountAt_eq_sum]

theorem distinctCountAt_mono {K : ℕ} (j : Fin K) {s t : ℕ} (hst : s ≤ t) (y : ℕ → Fin K × Bool) :
    distinctCountAt j s y ≤ distinctCountAt j t y := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [distinctCountAt_succ]; omega)

theorem sum_distinctCountAt_le {K : ℕ} (t : ℕ) (y : ℕ → Fin K × Bool) :
    ∑ j : Fin K, distinctCountAt j t y ≤ t := by
  induction t with
  | zero => simp [distinctCountAt_zero]
  | succ t ih =>
    simp_rw [distinctCountAt_succ, Finset.sum_add_distrib]
    have hsum : (∑ j : Fin K, if y t = (j, true) then 1 else 0) ≤ 1 := by
      cases hy : (y t).2
      · simp [hy, Prod.ext_iff]
      · simp [hy, Prod.ext_iff]
    omega

theorem measurable_distinctCountAt {K : ℕ} (j : Fin K) (t : ℕ) :
    Measurable[idFiltration K t] (distinctCountAt j t) := by
  induction t with
  | zero =>
    rw [funext (distinctCountAt_zero j)]
    exact measurable_const
  | succ t ih =>
    have hfun : distinctCountAt j (t + 1) =
        fun y ↦ distinctCountAt j t y + if y t = (j, true) then 1 else 0 :=
      funext (distinctCountAt_succ j t)
    rw [hfun]
    have h1 : Measurable[idFiltration K (t + 1)] (distinctCountAt j t) :=
      ih.mono ((idFiltration K).mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[idFiltration K (t + 1)]
        (fun y : ℕ → Fin K × Bool ↦ if y t = (j, true) then 1 else 0) :=
      (measurable_of_countable (fun x : Fin K × Bool ↦ if x = (j, true) then 1 else 0)).comp
        (ProbabilityTheory.measurable_prefixFiltration_succ _ measurable_pi_apply t)
    exact h1.add h2

/-- Community with the largest number of distinct individuals `ã_t = argmax_j S_j(t)`. -/
def distinctMode {K : ℕ} [NeZero K] (t : ℕ) (y : ℕ → Fin K × Bool) : Fin K :=
  finMaxOn (fun j ↦ distinctCountAt j t y) Finset.univ Finset.univ_nonempty

theorem distinctMode_spec {K : ℕ} [NeZero K] (t : ℕ) (y : ℕ → Fin K × Bool) (j : Fin K) :
    distinctCountAt j t y ≤ distinctCountAt (distinctMode t y) t y :=
  le_finMaxOn (fun i ↦ distinctCountAt i t y) _ _ (Finset.mem_univ j)

/-- Community with the second-largest number of distinct individuals
`b̃_t = argmax_{j ≠ ã_t} S_j(t)`. -/
def distinctRunnerUp {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (y : ℕ → Fin K × Bool) : Fin K :=
  let s := Finset.univ.erase (distinctMode t y)
  have hs : s.Nonempty := by
    have hcard : 0 < s.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    exact Finset.card_pos.mp hcard
  finMaxOn (fun j ↦ distinctCountAt j t y) s hs

theorem distinctRunnerUp_ne {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (y : ℕ → Fin K × Bool) :
    distinctRunnerUp hK t y ≠ distinctMode t y :=
  Finset.ne_of_mem_erase (finMaxOn_mem _ _ _)

theorem distinctRunnerUp_spec {K : ℕ} [NeZero K] (hK : 2 ≤ K) (t : ℕ) (y : ℕ → Fin K × Bool)
    {j : Fin K} (hj : j ≠ distinctMode t y) :
    distinctCountAt j t y ≤ distinctCountAt (distinctRunnerUp hK t y) t y :=
  le_finMaxOn (fun i ↦ distinctCountAt i t y) _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)

/-- Community count process `(N_i(t))` extracted from the community labels of identity-based
observations `(x_t, σ_t)`. -/
def idCountAt {K : ℕ} (i : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) : ℕ :=
  countAt i t (fun s ↦ (y s).1)

theorem idCountAt_def {K : ℕ} (i : Fin K) (t : ℕ) (y : ℕ → Fin K × Bool) :
    idCountAt i t y = countAt i t (fun s ↦ (y s).1) := rfl

end IdentityBased

end Papers.arxiv_2309_12687
