module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2309_12025.Defs
public import Papers.arxiv_2309_12025.Knapsack
public import Papers.arxiv_2309_12025.LinearApprox
public import Papers.arxiv_2309_12025.RobustLinearApprox
public import Papers.arxiv_2309_12025.Submodular

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# $k$-Topic Influence Maximization ($\mathsf{kIMK}$) under Linear Threshold Diffusion

Formalizes Section V.A (`\label{IM}`, lines 475–487, eq. (6), Definition 3) and Section V.C.1
(`\label{sigmahat}`, lines 502–507, eq. (8)) of *Robust Approximation Algorithms for
Non-monotone $k$-Submodular Maximization under a Knapsack Constraint* (`arXiv:2309.12025v1`),
reusing canonical `Optimization.KSubpartition` (`KSet`), `Digraph`, and
`InformationTheory.cardSetCoverFn`: `unitIntervalMeasure`, `ltTopicMeasure`, `ltMeasure`,
`ltStep`, `ltActiveSet`, `imkObjective`, `IsKIMKOptimal`, the LT = live-edge equivalence
(`ltTopicMeasure_ltActiveSet_eq_sum_liveEdge`, `imkObjective_eq_sum_liveEdge`), normalization,
nonnegativity, $k$-submodularity (`isKSubmodular_imkObjective`), `IsLambdaDeltaApprox`, a `Fin 3`
`Digraph` witness, and `laa_rla_imkObjective_approx`.
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function MeasureTheory Optimization
open scoped BigOperators

section ThresholdMeasures

/-- Uniform probability measure on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

theorem unitIntervalMeasure_univ : unitIntervalMeasure Set.univ = 1 := by
  rw [unitIntervalMeasure_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure :=
  ⟨unitIntervalMeasure_univ⟩

/-- Measure of `(a, b]` under `unitIntervalMeasure` for `0 ≤ a` and `b ≤ 1`. -/
theorem unitIntervalMeasure_Ioc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitIntervalMeasure (Set.Ioc a b) = ENNReal.ofReal (b - a) := by
  have hsub : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a b := Set.inter_eq_left.mpr fun _ h ↦
    ⟨ha.trans h.1.le, h.2.trans hb⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioc, hsub, Real.volume_Ioc]

/-- Measure of `(-∞, b]` under `unitIntervalMeasure` for `b ≤ 1`. -/
theorem unitIntervalMeasure_Iic {b : ℝ} (hb : b ≤ 1) :
    unitIntervalMeasure (Set.Iic b) = ENNReal.ofReal b := by
  have hsub : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) b := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hb⟩⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iic, hsub, Real.volume_Icc,
    sub_zero]

/-- Measure of `(a, ∞)` under `unitIntervalMeasure` for `0 ≤ a`. -/
theorem unitIntervalMeasure_Ioi {a : ℝ} (ha : 0 ≤ a) :
    unitIntervalMeasure (Set.Ioi a) = ENNReal.ofReal (1 - a) := by
  have hsub : Set.Ioi a ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ha.trans h.1.le, h.2⟩⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioi, hsub, Real.volume_Ioc]

/-- Independent uniform threshold probability measure for a single topic on `V`. -/
noncomputable def ltTopicMeasure (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ : V ↦ unitIntervalMeasure)

theorem ltTopicMeasure_def (V : Type*) [Fintype V] :
    ltTopicMeasure V = Measure.pi (fun _ : V ↦ unitIntervalMeasure) := by rfl

instance instIsProbabilityMeasureLtTopic (V : Type*) [Fintype V] :
    IsProbabilityMeasure (ltTopicMeasure V) := by rw [ltTopicMeasure_def]; infer_instance

/-- Joint independent $k$-topic threshold probability measure on `Fin k → V → ℝ`. -/
noncomputable def ltMeasure (k : ℕ) (V : Type*) [Fintype V] :
    Measure (Fin k → V → ℝ) := Measure.pi (fun _ : Fin k ↦ ltTopicMeasure V)

theorem ltMeasure_def (k : ℕ) (V : Type*) [Fintype V] :
    ltMeasure k V = Measure.pi (fun _ : Fin k ↦ ltTopicMeasure V) := by rfl

instance instIsProbabilityMeasureLtMeasure (k : ℕ) (V : Type*) [Fintype V] :
    IsProbabilityMeasure (ltMeasure k V) := by rw [ltMeasure_def]; infer_instance

private lemma ltMeasure_pos_thresholds (k : ℕ) (V : Type*) [Fintype V] :
    {θ : Fin k → V → ℝ | ∀ i v, 0 < θ i v} ∈ ae (ltMeasure k V) := by
  have hpi : {θ : Fin k → V → ℝ | ∀ i v, 0 < θ i v} =
      Set.pi Set.univ fun _ : Fin k ↦ Set.pi Set.univ fun _ : V ↦ Set.Ioi (0 : ℝ) := by ext θ; simp
  have hmeas : MeasurableSet {θ : Fin k → V → ℝ | ∀ i v, 0 < θ i v} := by
    rw [hpi]; exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  rw [mem_ae_iff, measure_compl hmeas (measure_ne_top _ _), ltMeasure_def, hpi, Measure.pi_pi]
  have hprod : (∏ _ : Fin k, ltTopicMeasure V (Set.pi Set.univ fun _ : V ↦ Set.Ioi (0 : ℝ))) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by
      rw [ltTopicMeasure_def, Measure.pi_pi]; exact Finset.prod_eq_one fun _ _ ↦ by
        rw [unitIntervalMeasure_Ioi le_rfl, sub_zero, ENNReal.ofReal_one]
  simp [hprod]

end ThresholdMeasures

section LTModel

private lemma iterate_eq_of_step_eq {V : Type*} {f : Finset V → Finset V} (S : Finset V) {r : ℕ}
    (hr : f^[r + 1] S = f^[r] S) : ∀ m, r ≤ m → f^[m] S = f^[r] S := by
  intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, Function.iterate_succ_apply' f (r + d) S, ih (Nat.le_add_right r d),
      ← Function.iterate_succ_apply' f r S, hr]

private lemma inflationary_iterate_card_idem {V : Type*} [Fintype V] {f : Finset V → Finset V}
    (hf : ∀ A, A ⊆ f A) (S : Finset V) : f (f^[Fintype.card V] S) = f^[Fintype.card V] S := by
  set N := Fintype.card V; by_contra hne
  have hstrict : ∀ m ≤ N, f^[m] S ⊂ f^[m + 1] S := fun m hm ↦
    Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [Function.iterate_succ_apply']; exact hf (f^[m] S), fun heq ↦ hne <| by
        have hN1 := iterate_eq_of_step_eq S heq.symm (N + 1) (by omega)
        exact (Function.iterate_succ_apply' f N S).symm.trans
          (hN1.trans (iterate_eq_of_step_eq S heq.symm N hm).symm)⟩
  have hcard : ∀ m ≤ N + 1, m ≤ (f^[m] S).card := fun m hm ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := Finset.card_lt_card (hstrict m (Nat.le_of_succ_le_succ hm))
      have := ih (Nat.le_succ_of_le (Nat.le_of_succ_le_succ hm)); omega
  have := Finset.card_le_univ (f^[N + 1] S); have := hcard (N + 1) le_rfl; omega

section Steps

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- One discrete propagation step of the Linear Threshold model for a fixed topic. -/
noncomputable def ltStep (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (A : Finset V) : Finset V := by
  classical exact A ∪ Finset.univ.filter fun v ↦ θᵢ v ≤ ∑ u ∈ A, wᵢ u v

@[simp, grind =]
theorem mem_ltStep_iff {wᵢ : V → V → ℝ} {θᵢ : V → ℝ} {A : Finset V} {v : V} :
    v ∈ ltStep wᵢ θᵢ A ↔ v ∈ A ∨ θᵢ v ≤ ∑ u ∈ A, wᵢ u v := by classical simp [ltStep]

/-- `ltStep` only sums edge weights along arcs present in `D`. -/
theorem mem_ltStep_iff_adj {D : Digraph V} [DecidableRel D.Adj] {wᵢ : V → V → ℝ}
    (hw_adj : ∀ u v, ¬ D.Adj u v → wᵢ u v = 0) {θᵢ : V → ℝ} {A : Finset V} {v : V} :
    v ∈ ltStep wᵢ θᵢ A ↔ v ∈ A ∨ θᵢ v ≤ ∑ u ∈ A with D.Adj u v, wᵢ u v := by
  rw [mem_ltStep_iff, ← Finset.sum_filter_add_sum_filter_not A (fun u ↦ D.Adj u v)]
  simp [Finset.sum_eq_zero fun u hu ↦ hw_adj u v (Finset.mem_filter.mp hu).2]

theorem subset_ltStep (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (A : Finset V) : A ⊆ ltStep wᵢ θᵢ A :=
  fun _ hv ↦ mem_ltStep_iff.mpr (Or.inl hv)

/-- Stabilized active node set reached from seed `S` under topic threshold `θᵢ`. -/
noncomputable def ltActiveSet (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (S : Finset V) : Finset V :=
  (ltStep wᵢ θᵢ)^[Fintype.card V] S

theorem ltActiveSet_def (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (S : Finset V) :
    ltActiveSet wᵢ θᵢ S = (ltStep wᵢ θᵢ)^[Fintype.card V] S := by rfl

theorem ltStep_ltActiveSet (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (S : Finset V) :
    ltStep wᵢ θᵢ (ltActiveSet wᵢ θᵢ S) = ltActiveSet wᵢ θᵢ S :=
  inflationary_iterate_card_idem (subset_ltStep wᵢ θᵢ) S

theorem ltStep_iterate_ge_card (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (S : Finset V) {m : ℕ}
    (hm : Fintype.card V ≤ m) : (ltStep wᵢ θᵢ)^[m] S = ltActiveSet wᵢ θᵢ S :=
  iterate_eq_of_step_eq S ((Function.iterate_succ_apply' (ltStep wᵢ θᵢ) _ S).trans
    (ltStep_ltActiveSet wᵢ θᵢ S)) m hm

/-- Expected multi-topic influence spread $\sigma(\mathbf{s})$ (eq. (6)). -/
noncomputable def imkObjective (w : Fin k → V → V → ℝ) (s : KSet k V) : ℝ :=
  ∫ θ : Fin k → V → ℝ,
    ((Finset.univ.biUnion fun i : Fin k ↦ ltActiveSet (w i) (θ i) (s.parts i)).card : ℝ)
    ∂(ltMeasure k V)

theorem imkObjective_def (w : Fin k → V → V → ℝ) (s : KSet k V) :
    imkObjective w s = ∫ θ : Fin k → V → ℝ,
      ((Finset.univ.biUnion fun i : Fin k ↦ ltActiveSet (w i) (θ i) (s.parts i)).card : ℝ)
      ∂(ltMeasure k V) := by rfl

theorem imkObjective_nonneg (w : Fin k → V → V → ℝ) (s : KSet k V) : 0 ≤ imkObjective w s := by
  rw [imkObjective_def]; exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

private lemma ltActiveSet_empty_of_pos (wᵢ : V → V → ℝ) {θᵢ : V → ℝ} (hθ : ∀ v, 0 < θᵢ v) :
    ltActiveSet wᵢ θᵢ ∅ = ∅ := by
  have hstep : ltStep wᵢ θᵢ ∅ = ∅ := by ext v; simpa using not_le.mpr (hθ v)
  rw [ltActiveSet_def]; induction Fintype.card V with
  | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih, hstep]

/-- The influence spread of the empty seed $k$-set `⊥` is `0`. -/
@[simp]
theorem imkObjective_bot (w : Fin k → V → V → ℝ) :
    imkObjective w (⊥ : KSet k V) = 0 := by
  rw [imkObjective_def]
  have hae : (fun θ : Fin k → V → ℝ ↦ ((Finset.univ.biUnion fun i : Fin k ↦
      ltActiveSet (w i) (θ i) ((⊥ : KSet k V).parts i)).card : ℝ)) =ᵐ[ltMeasure k V]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [ltMeasure_pos_thresholds k V] with θ hθ
    have hbi : (Finset.univ.biUnion fun i : Fin k ↦ ltActiveSet (w i) (θ i) ∅) = ∅ := by
      ext v; simp [ltActiveSet_empty_of_pos (w _) (hθ _)]
    simp [hbi]
  rw [integral_congr_ae hae, integral_zero]

/-- Optimal solution to the $\mathsf{kIMK}$ problem (Definition 3, `KSE.tex`, line 486). -/
def IsKIMKOptimal (w : Fin k → V → V → ℝ) (c : V → ℝ) (B : ℝ) (o : KSet k V) : Prop :=
  IsKnapsackOptimal (imkObjective w) c B o

@[simp, grind =]
theorem isKIMKOptimal_iff {w : Fin k → V → V → ℝ} {c : V → ℝ} {B : ℝ} {o : KSet k V} :
    IsKIMKOptimal w c B o ↔ IsKnapsackOptimal (imkObjective w) c B o := by rfl

theorem exists_isKIMKOptimal (w : Fin k → V → V → ℝ) (c : V → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ o : KSet k V, IsKIMKOptimal w c B o := exists_isKnapsackOptimal (imkObjective w) c hB

end Steps

end LTModel

section LiveEdge

section VertexWeights

variable {V : Type*} [Fintype V]

/-- Single-vertex probability weight for a live-edge parent choice `x : Option V`. -/
def liveEdgeVertexWeight (wᵢ : V → V → ℝ) (v : V) (x : Option V) : ℝ :=
  match x with | some u => wᵢ u v | none => 1 - ∑ u : V, wᵢ u v

theorem liveEdgeVertexWeight_def (wᵢ : V → V → ℝ) (v : V) (x : Option V) :
    liveEdgeVertexWeight wᵢ v x = match x with
      | some u => wᵢ u v | none => 1 - ∑ u : V, wᵢ u v := by rfl

@[simp]
theorem liveEdgeVertexWeight_some (wᵢ : V → V → ℝ) (u v : V) :
    liveEdgeVertexWeight wᵢ v (some u) = wᵢ u v := by rfl

@[simp]
theorem liveEdgeVertexWeight_none (wᵢ : V → V → ℝ) (v : V) :
    liveEdgeVertexWeight wᵢ v none = 1 - ∑ u : V, wᵢ u v := by rfl

theorem liveEdgeVertexWeight_nonneg {wᵢ : V → V → ℝ}
    (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v) (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1)
    (v : V) (x : Option V) : 0 ≤ liveEdgeVertexWeight wᵢ v x := by
  cases x with | some u => exact hw_nonneg u v | none => exact sub_nonneg.mpr (hw_sum v)

theorem sum_liveEdgeVertexWeight (wᵢ : V → V → ℝ) (v : V) :
    ∑ x : Option V, liveEdgeVertexWeight wᵢ v x = 1 := by
  rw [Fintype.sum_option]; simp only [liveEdgeVertexWeight_none, liveEdgeVertexWeight_some]; ring

/-- Probability weight of a live-edge parent choice map `p : V → Option V` for topic `i`. -/
def liveEdgeTopicWeight (wᵢ : V → V → ℝ) (p : V → Option V) : ℝ :=
  ∏ v : V, liveEdgeVertexWeight wᵢ v (p v)

theorem liveEdgeTopicWeight_def (wᵢ : V → V → ℝ) (p : V → Option V) :
    liveEdgeTopicWeight wᵢ p = ∏ v : V, liveEdgeVertexWeight wᵢ v (p v) := by rfl

theorem liveEdgeTopicWeight_nonneg {wᵢ : V → V → ℝ}
    (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v) (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1)
    (p : V → Option V) : 0 ≤ liveEdgeTopicWeight wᵢ p := by
  rw [liveEdgeTopicWeight_def]
  exact Finset.prod_nonneg fun v _ ↦ liveEdgeVertexWeight_nonneg hw_nonneg hw_sum v (p v)

end VertexWeights

section ChainHelpers

private lemma trace_eq_iff {V : Type*} {N : ℕ} (step : Finset V → Finset V) (S : Finset V)
    (A : Fin (N + 1) → Finset V) :
    (fun r : Fin (N + 1) ↦ step^[r.val] S) = A ↔
      A 0 = S ∧ ∀ r : Fin N, step (A r.castSucc) = A r.succ := by
  refine ⟨by rintro rfl; exact ⟨rfl, fun r ↦ by simp [Function.iterate_succ_apply']⟩, ?_⟩
  rintro ⟨h0, hstep⟩; funext ⟨r, hr⟩; induction r with
  | zero => simpa [Fin.ext_iff] using h0.symm
  | succ r ih =>
    have hrN : r < N := Nat.lt_of_succ_lt_succ hr
    have hcast : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (N + 1)) = (⟨r, hrN⟩ : Fin N).castSucc := rfl
    have hsucc : (⟨r + 1, hr⟩ : Fin (N + 1)) = (⟨r, hrN⟩ : Fin N).succ := rfl
    dsimp only
    rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hr), hcast, hstep ⟨r, hrN⟩, hsucc]

private lemma chain_mono {V : Type*} {N : ℕ} {A : Fin (N + 1) → Finset V}
    (hstep : ∀ r : Fin N, A r.castSucc ⊆ A r.succ) : Monotone A := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; change i ≤ j at hij
  obtain ⟨d, hjd⟩ := Nat.exists_eq_add_of_le hij; subst hjd
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep ⟨i + d, by omega⟩)

private lemma exists_entry_idx {V : Type*} {N : ℕ} {A : Fin (N + 1) → Finset V}
    {v : V} (hv0 : v ∉ A 0) (hvN : v ∈ A (Fin.last N)) :
    ∃ r₀ : Fin N, v ∉ A r₀.castSucc ∧ v ∈ A r₀.succ := by
  by_contra hno; push Not at hno
  have hback : ∀ m (hm : m < N + 1), v ∈ A ⟨m, hm⟩ → v ∈ A 0 := fun m hm hvm ↦ by
    induction m with
    | zero => exact hvm
    | succ m ih =>
      by_cases hp : v ∈ A ⟨m, Nat.lt_of_succ_lt hm⟩
      · exact ih (Nat.lt_of_succ_lt hm) hp
      · exact False.elim (hno ⟨m, Nat.lt_of_succ_lt_succ hm⟩ hp hvm)
  exact hv0 (hback N (Nat.lt_succ_self N) hvN)

private lemma chain_step_iff_of_entry {V : Type*} {N : ℕ} {A : Fin (N + 1) → Finset V}
    (hmono : Monotone A) {v : V} {r₀ : Fin N} (hnot : v ∉ A r₀.castSucc)
    (hmem : v ∈ A r₀.succ) {P : Fin N → Prop} (hP : Monotone P) :
    (∀ r : Fin N, v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ P r) ↔
      (∀ h : 0 < r₀.val, ¬ P ⟨r₀.val - 1, by omega⟩) ∧ P r₀ := by
  refine ⟨fun h ↦ ⟨fun hpos hp ↦ hnot ?_, ((h r₀).mp hmem).resolve_left hnot⟩, ?_⟩
  · have hrprev : (⟨r₀.val - 1, by omega⟩ : Fin N).succ = r₀.castSucc := Fin.ext (by dsimp; omega)
    rw [← hrprev]; exact (h ⟨r₀.val - 1, by omega⟩).mpr (Or.inr hp)
  · rintro ⟨hnotP, hPr0⟩ r; rcases lt_trichotomy r r₀ with hlt | rfl | hgt
    · have hnot_s : v ∉ A r.succ := fun h ↦
        hnot (hmono (by change r.val + 1 ≤ r₀.val; exact hlt) h)
      have hnot_c : v ∉ A r.castSucc := fun h ↦ hnot_s (hmono (Fin.castSucc_le_succ r) h)
      have hnotPr : ¬ P r := fun h ↦
        hnotP (Nat.lt_of_le_of_lt (Nat.zero_le r.val) hlt) (hP (Nat.le_sub_one_of_lt hlt) h)
      simp [hnot_s, hnot_c, hnotPr]
    · simp [hnot, hmem, hPr0]
    · have hle_c : r₀.succ ≤ r.castSucc := by change r₀.val + 1 ≤ r.val; exact hgt
      simp [hmono hle_c hmem, hmono (hle_c.trans (Fin.castSucc_le_succ r)) hmem]

private lemma chain_step_iff_of_notMem_last {V : Type*} {N : ℕ} (hN : 0 < N)
    {A : Fin (N + 1) → Finset V} (hmono : Monotone A) {v : V}
    (hvN : v ∉ A (Fin.last N)) {P : Fin N → Prop} (hP : Monotone P) :
    (∀ r : Fin N, v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ P r) ↔
      ¬ P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  let rLast : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  refine ⟨fun h hPr ↦ hvN (hmono (Fin.le_last _) ((h rLast).mpr (Or.inr hPr))), fun hnotP r ↦ ?_⟩
  have hnot_s : v ∉ A r.succ := fun hs ↦ hvN (hmono (Fin.le_last _) hs)
  have hnot_c : v ∉ A r.castSucc := fun hc ↦ hnot_s (hmono (Fin.castSucc_le_succ r) hc)
  have hnotPr : ¬ P r := fun h ↦ hnotP (hP (by change r.val ≤ N - 1; omega) h)
  simp [hnot_s, hnot_c, hnotPr]

private lemma coord_sum_mono {V : Type*} {wᵢ : V → V → ℝ} (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v)
    {A B : Finset V} (hAB : A ⊆ B) (v : V) : ∑ u ∈ A, wᵢ u v ≤ ∑ u ∈ B, wᵢ u v :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun u _ _ ↦ hw_nonneg u v

end ChainHelpers

section TopicAndGlobal

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- One BFS step along a live-edge choice map `p : V → Option V`. -/
def liveStep (p : V → Option V) (A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter fun v ↦ ∃ u ∈ A, p v = some u

@[simp, grind =]
theorem mem_liveStep_iff {p : V → Option V} {A : Finset V} {v : V} :
    v ∈ liveStep p A ↔ v ∈ A ∨ ∃ u ∈ A, p v = some u := by simp [liveStep]

theorem subset_liveStep (p : V → Option V) (A : Finset V) : A ⊆ liveStep p A :=
  fun _ hv ↦ mem_liveStep_iff.mpr (Or.inl hv)

/-- Reachable active vertex set from seed `S` under a live-edge parent map `p`. -/
def liveActiveSet (p : V → Option V) (S : Finset V) : Finset V :=
  (liveStep p)^[Fintype.card V] S

theorem liveActiveSet_def (p : V → Option V) (S : Finset V) :
    liveActiveSet p S = (liveStep p)^[Fintype.card V] S := by rfl

private lemma liveStep_union (p : V → Option V) (A B : Finset V) :
    liveStep p (A ∪ B) = liveStep p A ∪ liveStep p B := by
  ext v; simp only [mem_liveStep_iff, Finset.mem_union, or_and_right, exists_or]
  exact or_or_or_comm

private lemma liveStep_iterate_union (p : V → Option V) (n : ℕ) (A B : Finset V) :
    (liveStep p)^[n] (A ∪ B) = (liveStep p)^[n] A ∪ (liveStep p)^[n] B := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, liveStep_union]

private lemma liveStep_iterate_empty (p : V → Option V) (n : ℕ) : (liveStep p)^[n] ∅ = ∅ := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply', ih]; ext v; simp

/-- Reachability from a seed set `S` is the union of reachability sets from singletons `{u}`. -/
theorem liveActiveSet_eq_biUnion (p : V → Option V) (S : Finset V) :
    liveActiveSet p S = S.biUnion fun u ↦ liveActiveSet p {u} := by
  rw [liveActiveSet_def]; induction S using Finset.induction_on with
  | empty => simp [liveStep_iterate_empty]
  | @insert u S hu ih =>
    rw [Finset.biUnion_insert, ← Finset.singleton_union, liveStep_iterate_union, ih,
      liveActiveSet_def]

private noncomputable def ltTrace (wᵢ : V → V → ℝ) (θᵢ : V → ℝ) (S : Finset V) :
    Fin (Fintype.card V + 1) → Finset V := fun r ↦ (ltStep wᵢ θᵢ)^[r.val] S

private def liveTrace (p : V → Option V) (S : Finset V) :
    Fin (Fintype.card V + 1) → Finset V := fun r ↦ (liveStep p)^[r.val] S

omit [DecidableEq V] in
private lemma vertex_cyl_data (wᵢ : V → V → ℝ) (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v)
    (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1) {A : Fin (Fintype.card V + 1) → Finset V}
    (hstep : ∀ r : Fin (Fintype.card V), A r.castSucc ⊆ A r.succ) (v : V) :
    ∃ (I : Set ℝ) (C : Finset (Option V)), MeasurableSet I ∧
      (unitIntervalMeasure I).toReal = (∑ x ∈ C, liveEdgeVertexWeight wᵢ v x) ∧
      (∀ θᵢ : V → ℝ, (∀ r : Fin (Fintype.card V),
          v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ θᵢ v ≤ ∑ u ∈ A r.castSucc, wᵢ u v) ↔ θᵢ v ∈ I) ∧
      (∀ p : V → Option V, (∀ r : Fin (Fintype.card V),
          v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ ∃ u ∈ A r.castSucc, p v = some u) ↔ p v ∈ C) := by
  classical
  have hmono : Monotone A := chain_mono hstep
  have hle1 (B : Finset V) : ∑ u ∈ B, wᵢ u v ≤ 1 :=
    (coord_sum_mono hw_nonneg (Finset.subset_univ B) v).trans (hw_sum v)
  have hge0 (B : Finset V) : 0 ≤ ∑ u ∈ B, wᵢ u v := Finset.sum_nonneg fun u _ ↦ hw_nonneg u v
  have hP_lt (θᵢ : V → ℝ) :
      Monotone (fun r : Fin (Fintype.card V) ↦ θᵢ v ≤ ∑ u ∈ A r.castSucc, wᵢ u v) :=
    fun _ _ hr hle ↦ hle.trans (coord_sum_mono hw_nonneg (hmono hr) v)
  have hP_live (p : V → Option V) :
      Monotone (fun r : Fin (Fintype.card V) ↦ ∃ u ∈ A r.castSucc, p v = some u) :=
    fun _ _ hr ⟨u, hu, hp⟩ ↦ ⟨u, hmono hr hu, hp⟩
  by_cases hv0 : v ∈ A 0
  · refine ⟨Set.univ, Finset.univ, MeasurableSet.univ, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [sum_liveEdgeVertexWeight]; simp
    · simp only [Set.mem_univ, iff_true]; exact fun r ↦ by
        simp [hmono (Fin.zero_le r.castSucc) hv0, hmono (Fin.zero_le r.succ) hv0]
    · simp only [Finset.mem_univ, iff_true]; exact fun r ↦ by
        simp [hmono (Fin.zero_le r.castSucc) hv0, hmono (Fin.zero_le r.succ) hv0]
  · by_cases hvN : v ∈ A (Fin.last (Fintype.card V))
    · rcases exists_entry_idx hv0 hvN with ⟨r₀, hr₀_not, hr₀_mem⟩
      by_cases hz : r₀.val = 0
      · have heq0 : r₀.castSucc = 0 := Fin.ext hz
        refine ⟨Set.Iic (∑ u ∈ A 0, wᵢ u v), (A 0).image some, measurableSet_Iic, ?_,
          fun θᵢ ↦ ?_, fun p ↦ ?_⟩
        · rw [unitIntervalMeasure_Iic (hle1 (A 0)), ENNReal.toReal_ofReal (hge0 (A 0)),
            Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]; simp
        · rw [chain_step_iff_of_entry hmono hr₀_not hr₀_mem (hP_lt θᵢ)]; simp [hz, heq0]
        · rw [chain_step_iff_of_entry hmono hr₀_not hr₀_mem (hP_live p)]; simp [hz, heq0, eq_comm]
      · have hpos : 0 < r₀.val := Nat.pos_of_ne_zero hz
        let prev : Fin (Fintype.card V + 1) := ⟨r₀.val - 1, by omega⟩
        have hsub : A prev ⊆ A r₀.castSucc := hmono (by change r₀.val - 1 ≤ r₀.val; omega)
        refine ⟨Set.Ioc (∑ u ∈ A prev, wᵢ u v) (∑ u ∈ A r₀.castSucc, wᵢ u v),
          (A r₀.castSucc \ A prev).image some, measurableSet_Ioc, ?_, fun θᵢ ↦ ?_, fun p ↦ ?_⟩
        · rw [unitIntervalMeasure_Ioc (hge0 (A prev)) (hle1 (A r₀.castSucc)),
            ENNReal.toReal_ofReal (sub_nonneg.mpr (coord_sum_mono hw_nonneg hsub v)),
            Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
          simp only [liveEdgeVertexWeight_some]
          have := Finset.sum_sdiff hsub (f := fun u ↦ wᵢ u v); linarith
        · rw [chain_step_iff_of_entry hmono hr₀_not hr₀_mem (hP_lt θᵢ)]; simp [hpos, prev, not_le]
        · rw [chain_step_iff_of_entry hmono hr₀_not hr₀_mem (hP_live p)]
          simp only [hpos, forall_true_left, prev, Finset.mem_image, Finset.mem_sdiff]
          exact ⟨fun ⟨hn, u, hu, hpu⟩ ↦ ⟨u, ⟨hu, fun hp ↦ hn ⟨u, hp, hpu⟩⟩, hpu.symm⟩,
            fun ⟨u, ⟨hu, hn⟩, hpu⟩ ↦ ⟨fun ⟨u', hu', hpu'⟩ ↦
              hn (Option.some.inj (hpu'.symm.trans hpu.symm) ▸ hu'), u, hu, hpu.symm⟩⟩
    · have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      let lastPrev : Fin (Fintype.card V + 1) := ⟨Fintype.card V - 1, by omega⟩
      refine ⟨Set.Ioi (∑ u ∈ A lastPrev, wᵢ u v),
        Finset.univ.filter (fun x : Option V ↦ ¬ ∃ u ∈ A lastPrev, x = some u),
        measurableSet_Ioi, ?_, fun θᵢ ↦ ?_, fun p ↦ ?_⟩
      · rw [unitIntervalMeasure_Ioi (hge0 (A lastPrev)),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (hle1 (A lastPrev)))]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Option V))
          (fun x : Option V ↦ ¬ ∃ u ∈ A lastPrev, x = some u) (liveEdgeVertexWeight wᵢ v)
        rw [sum_liveEdgeVertexWeight] at hsplit
        have hcomp : Finset.univ.filter (fun x : Option V ↦ ¬ ¬ ∃ u ∈ A lastPrev, x = some u) =
            (A lastPrev).image some := by ext x; simp [eq_comm]
        rw [hcomp, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at hsplit
        simp only [liveEdgeVertexWeight_some] at hsplit; linarith
      · rw [chain_step_iff_of_notMem_last hcard_pos hmono hvN (hP_lt θᵢ)]; simp [lastPrev, not_le]
      · rw [chain_step_iff_of_notMem_last hcard_pos hmono hvN (hP_live p)]; simp [lastPrev]

private lemma sum_prod_filter_pi {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (C : α → Finset β) (f : α → β → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : α → β ↦ ∀ a, p a ∈ C a), ∏ a : α, f a (p a)) =
      ∏ a : α, ∑ b ∈ C a, f a b := by
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : α → β ↦ ∀ a, p a ∈ C a), ∏ a : α, f a (p a)) =
      ∑ p : α → β, ∏ a : α, (if p a ∈ C a then f a (p a) else 0) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · exact Finset.prod_congr rfl fun a _ ↦ by simp [hp a]
    · push Not at hp; rcases hp with ⟨a₀, ha₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])).symm
  rw [h1, ← Fintype.prod_sum (fun a b ↦ if b ∈ C a then f a b else 0)]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext b; simp) fun _ _ ↦ rfl

private lemma ltTopicMeasure_ltTrace_eq (wᵢ : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v) (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1)
    (S : Finset V) (A : Fin (Fintype.card V + 1) → Finset V) :
    MeasurableSet {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A} ∧
      (ltTopicMeasure V {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A}).toReal =
        ∑ p ∈ Finset.univ.filter (fun p : V → Option V ↦ liveTrace p S = A),
          liveEdgeTopicWeight wᵢ p := by
  classical
  by_cases hvalid : A 0 = S ∧ ∀ r : Fin (Fintype.card V), A r.castSucc ⊆ A r.succ
  · let data (v : V) := vertex_cyl_data wᵢ hw_nonneg hw_sum hvalid.2 v
    let I (v : V) : Set ℝ := (data v).choose
    let C (v : V) : Finset (Option V) := (data v).choose_spec.choose
    have hpi_lt : {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A} = Set.pi Set.univ I := by
      ext θᵢ; rw [Set.mem_ofPred_eq, Set.mem_pi]; simp only [Set.mem_univ, true_implies]
      have hcoord : (∀ r : Fin (Fintype.card V), ltStep wᵢ θᵢ (A r.castSucc) = A r.succ) ↔
          ∀ (v : V) (r : Fin (Fintype.card V)),
            v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ θᵢ v ≤ ∑ u ∈ A r.castSucc, wᵢ u v :=
        ⟨fun h v r ↦ by rw [← h r, mem_ltStep_iff],
         fun h r ↦ by ext v; rw [mem_ltStep_iff]; exact (h v r).symm⟩
      change (fun r : Fin (Fintype.card V + 1) ↦ (ltStep wᵢ θᵢ)^[r.val] S) = A ↔ _
      rw [trace_eq_iff, and_iff_right hvalid.1, hcoord]
      exact forall_congr' fun v ↦ (data v).choose_spec.choose_spec.2.2.1 θᵢ
    have hpi_live : Finset.univ.filter (fun p : V → Option V ↦ liveTrace p S = A) =
        Finset.univ.filter (fun p : V → Option V ↦ ∀ v, p v ∈ C v) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcoord : (∀ r : Fin (Fintype.card V), liveStep p (A r.castSucc) = A r.succ) ↔
          ∀ (v : V) (r : Fin (Fintype.card V)),
            v ∈ A r.succ ↔ v ∈ A r.castSucc ∨ ∃ u ∈ A r.castSucc, p v = some u :=
        ⟨fun h v r ↦ by rw [← h r, mem_liveStep_iff],
         fun h r ↦ by ext v; rw [mem_liveStep_iff]; exact (h v r).symm⟩
      change (fun r : Fin (Fintype.card V + 1) ↦ (liveStep p)^[r.val] S) = A ↔ _
      rw [trace_eq_iff, and_iff_right hvalid.1, hcoord]
      exact forall_congr' fun v ↦ (data v).choose_spec.choose_spec.2.2.2 p
    refine ⟨by rw [hpi_lt]; exact MeasurableSet.univ_pi fun v ↦
        (data v).choose_spec.choose_spec.1, ?_⟩
    rw [hpi_lt, ltTopicMeasure_def, Measure.pi_pi, ENNReal.toReal_prod, hpi_live]
    have hprod : (∏ v : V, (unitIntervalMeasure (I v)).toReal) =
        ∏ v : V, ∑ x ∈ C v, liveEdgeVertexWeight wᵢ v x :=
      Finset.prod_congr rfl fun v _ ↦ (data v).choose_spec.choose_spec.2.1
    rw [hprod, ← sum_prod_filter_pi]
    exact Finset.sum_congr rfl fun _ _ ↦ (liveEdgeTopicWeight_def wᵢ _).symm
  · have hempty_lt : {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A} = ∅ := by
      ext θᵢ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h
      refine hvalid ⟨((trace_eq_iff (ltStep wᵢ θᵢ) S A).mp h).1, fun r ↦ ?_⟩
      rw [← ((trace_eq_iff (ltStep wᵢ θᵢ) S A).mp h).2 r]; exact subset_ltStep wᵢ θᵢ _
    have hempty_live : Finset.univ.filter (fun p : V → Option V ↦ liveTrace p S = A) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; refine hvalid ⟨((trace_eq_iff (liveStep p) S A).mp h).1, fun r ↦ ?_⟩
      rw [← ((trace_eq_iff (liveStep p) S A).mp h).2 r]; exact subset_liveStep p _
    rw [hempty_lt, hempty_live]; exact ⟨MeasurableSet.empty, by simp⟩

private lemma ltActiveSet_eq_iUnion_ltTrace (wᵢ : V → V → ℝ) (S T : Finset V) :
    {θᵢ : V → ℝ | ltActiveSet wᵢ θᵢ S = T} =
      ⋃ A ∈ Finset.univ.filter (fun A : Fin (Fintype.card V + 1) → Finset V ↦
          A (Fin.last (Fintype.card V)) = T),
        {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A} := by
  ext θᵢ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, exists_prop]
  exact ⟨fun h ↦ ⟨ltTrace wᵢ θᵢ S, h, rfl⟩, fun ⟨A, hAT, htr⟩ ↦ by rw [← htr] at hAT; exact hAT⟩

theorem measurableSet_ltActiveSet_eq (wᵢ : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v) (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1)
    (S T : Finset V) : MeasurableSet {θᵢ : V → ℝ | ltActiveSet wᵢ θᵢ S = T} := by
  classical
  rw [ltActiveSet_eq_iUnion_ltTrace]
  exact Finset.measurableSet_biUnion _ fun A _ ↦
    (ltTopicMeasure_ltTrace_eq wᵢ hw_nonneg hw_sum S A).1

/-- **LT = Live-Edge Distribution Equivalence**: for each topic with nonnegative, sub-unit
indegree weights, the LT active-set distribution equals the live-edge distribution. -/
theorem ltTopicMeasure_ltActiveSet_eq_sum_liveEdge (wᵢ : V → V → ℝ)
    (hw_nonneg : ∀ u v, 0 ≤ wᵢ u v) (hw_sum : ∀ v, ∑ u : V, wᵢ u v ≤ 1)
    (S T : Finset V) :
    (ltTopicMeasure V {θᵢ : V → ℝ | ltActiveSet wᵢ θᵢ S = T}).toReal =
      ∑ p ∈ Finset.univ.filter (fun p : V → Option V ↦ liveActiveSet p S = T),
        liveEdgeTopicWeight wᵢ p := by
  classical
  let traces := Finset.univ.filter fun A : Fin (Fintype.card V + 1) → Finset V ↦
    A (Fin.last (Fintype.card V)) = T
  have hdisj : (traces : Set (Fin (Fintype.card V + 1) → Finset V)).PairwiseDisjoint
      fun A ↦ {θᵢ : V → ℝ | ltTrace wᵢ θᵢ S = A} := fun A _ B _ hAB ↦ by
    rw [Function.onFun, Set.disjoint_left]; exact fun θᵢ hA hB ↦ hAB (hA.symm.trans hB)
  rw [ltActiveSet_eq_iUnion_ltTrace, measure_biUnion_finset hdisj fun A _ ↦
      (ltTopicMeasure_ltTrace_eq wᵢ hw_nonneg hw_sum S A).1,
    ENNReal.toReal_sum fun A _ ↦ measure_ne_top _ _]
  rw [Finset.sum_congr rfl (fun A _ ↦ (ltTopicMeasure_ltTrace_eq wᵢ hw_nonneg hw_sum S A).2),
    ← Finset.sum_biUnion]
  · refine Finset.sum_congr (by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, traces]
      exact ⟨fun ⟨A, hAT, htr⟩ ↦ by rw [← htr] at hAT; exact hAT,
        fun h ↦ ⟨liveTrace p S, h, rfl⟩⟩) fun _ _ ↦ rfl
  · intro A _ B _ hAB; rw [Function.onFun, Finset.disjoint_left]; intro p hA hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact hAB (hA.symm.trans hB)

/-- **Live-Edge Expectation Formula** for `imkObjective`: the LT influence spread equals the
finite expectation over independent live-edge choices `p : Fin k → V → Option V`. -/
theorem imkObjective_eq_sum_liveEdge {w : Fin k → V → V → ℝ}
    (hw_nonneg : ∀ i u v, 0 ≤ w i u v) (hw_sum : ∀ i v, ∑ u : V, w i u v ≤ 1) (s : KSet k V) :
    imkObjective w s = ∑ p : Fin k → V → Option V,
      (∏ i : Fin k, liveEdgeTopicWeight (w i) (p i)) *
        ((Finset.univ.biUnion fun i : Fin k ↦ liveActiveSet (p i) (s.parts i)).card : ℝ) := by
  classical
  let Φ (θ : Fin k → V → ℝ) : Fin k → Finset V := fun i ↦ ltActiveSet (w i) (θ i) (s.parts i)
  let score (T : Fin k → Finset V) : ℝ := ((Finset.univ.biUnion T).card : ℝ)
  have hpi (T : Fin k → Finset V) : {θ : Fin k → V → ℝ | Φ θ = T} =
      Set.pi Set.univ fun i ↦ {θᵢ | ltActiveSet (w i) θᵢ (s.parts i) = T i} := by
    ext θ; simp [Φ, funext_iff]
  have hmeas (T : Fin k → Finset V) : MeasurableSet {θ : Fin k → V → ℝ | Φ θ = T} := by
    rw [hpi T]; exact MeasurableSet.univ_pi fun i ↦
      measurableSet_ltActiveSet_eq (w i) (hw_nonneg i) (hw_sum i) (s.parts i) (T i)
  have hsplit : (fun θ : Fin k → V → ℝ ↦ score (Φ θ)) = fun θ ↦ ∑ T : Fin k → Finset V,
      ({θ' : Fin k → V → ℝ | Φ θ' = T}.indicator (fun _ ↦ score T) θ) := by
    ext θ; symm; rw [Finset.sum_eq_single (Φ θ)]
    · simp
    · intro T _ hT; rw [Set.indicator_of_notMem]; exact fun h ↦ hT h.symm
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [imkObjective_def]
  change (∫ θ, score (Φ θ) ∂(ltMeasure k V)) = _
  rw [hsplit, MeasureTheory.integral_finsetSum _ fun T _ ↦
    (integrable_const (score T)).indicator (hmeas T)]
  have hterm (T : Fin k → Finset V) :
      (∫ θ, ({θ' | Φ θ' = T}.indicator (fun _ ↦ score T) θ) ∂(ltMeasure k V)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k → V → Option V ↦
          ∀ i, liveActiveSet (p i) (s.parts i) = T i),
        (∏ i : Fin k, liveEdgeTopicWeight (w i) (p i)) *
          ((Finset.univ.biUnion fun i ↦ liveActiveSet (p i) (s.parts i)).card : ℝ) := by
    rw [integral_indicator (hmeas T), setIntegral_const, smul_eq_mul, measureReal_def,
      hpi T, ltMeasure_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : (∏ i : Fin k,
        (ltTopicMeasure V {θᵢ | ltActiveSet (w i) θᵢ (s.parts i) = T i}).toReal) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k → V → Option V ↦
            ∀ i, liveActiveSet (p i) (s.parts i) = T i),
          ∏ i : Fin k, liveEdgeTopicWeight (w i) (p i) := by
      rw [Finset.prod_congr rfl fun i _ ↦ ltTopicMeasure_ltActiveSet_eq_sum_liveEdge
        (w i) (hw_nonneg i) (hw_sum i) (s.parts i) (T i), ← sum_prod_filter_pi]
      exact Finset.sum_congr (by ext p; simp) fun _ _ ↦ rfl
    rw [hprod, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by dsimp [score]; rw [funext (Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl fun T _ ↦ hterm T, ← Finset.sum_biUnion]
  · exact Finset.sum_congr (by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨fun i ↦ liveActiveSet (p i) (s.parts i), fun _ ↦ rfl⟩) fun _ _ ↦ rfl
  · intro T₁ _ T₂ _ hT; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact hT (funext fun i ↦ (hp1 i).symm.trans (hp2 i))

private lemma liveReach_biUnion_eq (p : Fin k → V → Option V) (s : KSet k V) :
    s.indexedGraph.biUnion (fun q ↦ liveActiveSet (p q.2) {q.1}) =
      Finset.univ.biUnion fun i : Fin k ↦ liveActiveSet (p i) (s.parts i) := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    KSubpartition.mem_indexedGraph_iff, Prod.exists]
  exact ⟨fun ⟨u, i, hui, hv⟩ ↦
      ⟨i, by rw [liveActiveSet_eq_biUnion]; exact Finset.mem_biUnion.mpr ⟨u, hui, hv⟩⟩,
    fun ⟨i, hv⟩ ↦ by
      rw [liveActiveSet_eq_biUnion] at hv
      rcases Finset.mem_biUnion.mp hv with ⟨u, hui, hvu⟩; exact ⟨u, i, hui, hvu⟩⟩

omit [Fintype V] in
private lemma isKSubmodular_nonneg_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ a ∈ s, 0 ≤ c a) (f : ι → KSet k V → ℝ) (hf : ∀ a ∈ s, IsKSubmodular (f a)) :
    IsKSubmodular fun x : KSet k V ↦ ∑ a ∈ s, c a * f a x := by
  intro x y; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  calc c a * f a (x ⊓ y) + c a * f a (x.sqcup y)
      = c a * (f a (x ⊓ y) + f a (x.sqcup y)) := by ring
    _ ≤ c a * (f a x + f a y) := mul_le_mul_of_nonneg_left (hf a ha x y) (hc a ha)
    _ = c a * f a x + c a * f a y := by ring

/-- **Main Theorem (LT $k$-submodularity)**: under nonnegative, sub-unit-indegree edge weights,
the $k$-topic Linear Threshold influence spread `imkObjective w` is $k$-submodular. -/
theorem isKSubmodular_imkObjective {w : Fin k → V → V → ℝ}
    (hw_nonneg : ∀ i u v, 0 ≤ w i u v) (hw_sum : ∀ i v, ∑ u : V, w i u v ≤ 1) :
    IsKSubmodular (imkObjective w) := by
  have heq : imkObjective w = fun s : KSet k V ↦ ∑ p : Fin k → V → Option V,
      (∏ i : Fin k, liveEdgeTopicWeight (w i) (p i)) *
        PaperLib.InformationTheory.cardSetCoverFn
          (fun q : V × Fin k ↦ liveActiveSet (p q.2) {q.1}) s.indexedGraph := by
    ext s; rw [imkObjective_eq_sum_liveEdge hw_nonneg hw_sum s]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [PaperLib.InformationTheory.cardSetCoverFn_def, liveReach_biUnion_eq]
  rw [heq]
  exact isKSubmodular_nonneg_sum Finset.univ _ (fun p _ ↦
    Finset.prod_nonneg fun i _ ↦ liveEdgeTopicWeight_nonneg (hw_nonneg i) (hw_sum i) (p i))
    _ (fun p _ ↦ (isKSubmodular_comp_indexedGraph_of_isPolymatroidFn
      (PaperLib.InformationTheory.isPolymatroidFn_cardSetCoverFn
        fun q : V × Fin k ↦ liveActiveSet (p q.2) {q.1})).1)

end TopicAndGlobal

end LiveEdge

section SamplingApprox

/-- $(\lambda, \delta)$-approximation predicate (`KSE.tex`, eq. (8)). -/
def IsLambdaDeltaApprox {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σhat : Ω → KSet k V → ℝ) (σ : KSet k V → ℝ) (lam delta : ℝ) : Prop :=
  ∀ s : KSet k V,
    ENNReal.ofReal (1 - delta) ≤
      P {ω | (1 - lam) * σ s ≤ σhat ω s ∧ σhat ω s ≤ (1 + lam) * σ s}

theorem isLambdaDeltaApprox_def {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (σhat : Ω → KSet k V → ℝ) (σ : KSet k V → ℝ) (lam delta : ℝ) :
    IsLambdaDeltaApprox P σhat σ lam delta ↔ ∀ s : KSet k V,
      ENNReal.ofReal (1 - delta) ≤
        P {ω | (1 - lam) * σ s ≤ σhat ω s ∧ σhat ω s ≤ (1 + lam) * σ s} := by rfl

@[simp, grind =]
theorem isLambdaDeltaApprox_iff {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σhat : Ω → KSet k V → ℝ} {σ : KSet k V → ℝ} {lam delta : ℝ} :
    IsLambdaDeltaApprox P σhat σ lam delta ↔ ∀ s : KSet k V,
      ENNReal.ofReal (1 - delta) ≤
        P {ω | (1 - lam) * σ s ≤ σhat ω s ∧ σhat ω s ≤ (1 + lam) * σ s} := by rfl

theorem isLambdaDeltaApprox_mono_lam {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σhat : Ω → KSet k V → ℝ} {σ : KSet k V → ℝ} (hσ : ∀ s, 0 ≤ σ s) {lam lam' delta : ℝ}
    (hlam : lam ≤ lam') (h : IsLambdaDeltaApprox P σhat σ lam delta) :
    IsLambdaDeltaApprox P σhat σ lam' delta := by
  rw [isLambdaDeltaApprox_iff] at h ⊢
  intro s
  exact (h s).trans <| measure_mono fun _ hω ↦
    ⟨(mul_le_mul_of_nonneg_right (by linarith) (hσ s)).trans hω.1,
      hω.2.trans (mul_le_mul_of_nonneg_right (by linarith) (hσ s))⟩

theorem isLambdaDeltaApprox_mono_delta {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σhat : Ω → KSet k V → ℝ} {σ : KSet k V → ℝ} {lam delta delta' : ℝ} (hdelta : delta ≤ delta')
    (h : IsLambdaDeltaApprox P σhat σ lam delta) : IsLambdaDeltaApprox P σhat σ lam delta' := by
  rw [isLambdaDeltaApprox_iff] at h ⊢
  exact fun s ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans (h s)

theorem isLambdaDeltaApprox_iff_real {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {σhat : Ω → KSet k V → ℝ} {σ : KSet k V → ℝ} {lam delta : ℝ} :
    IsLambdaDeltaApprox P σhat σ lam delta ↔ ∀ s : KSet k V,
      1 - delta ≤ P.real {ω | (1 - lam) * σ s ≤ σhat ω s ∧ σhat ω s ≤ (1 + lam) * σ s} := by
  rw [isLambdaDeltaApprox_iff]
  exact forall_congr' fun _ ↦ by
    rw [measureReal_def, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)]

theorem isLambdaDeltaApprox_exact {k : ℕ} {V Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {σ : KSet k V → ℝ} (hσ : ∀ s, 0 ≤ σ s) {lam delta : ℝ}
    (hlam : 0 ≤ lam) (hdelta : 0 ≤ delta) :
    IsLambdaDeltaApprox P (fun _ s ↦ σ s) σ lam delta := by
  rw [isLambdaDeltaApprox_iff]; intro s
  have hmem : (1 - lam) * σ s ≤ σ s ∧ σ s ≤ (1 + lam) * σ s :=
    ⟨mul_le_of_le_one_left (hσ s) (by linarith), le_mul_of_one_le_left (hσ s) (by linarith)⟩
  have huniv : {ω : Ω | (1 - lam) * σ s ≤ (fun _ s ↦ σ s) ω s ∧
      (fun _ s ↦ σ s) ω s ≤ (1 + lam) * σ s} = Set.univ := by ext ω; simp [hmem]
  rw [huniv, measure_univ]; exact ENNReal.ofReal_le_one.mpr (by linarith)

end SamplingApprox

section ConcreteWitness

/-- Three-vertex directed path graph `0 → 1 → 2` on `Fin 3`. -/
def demoDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

@[simp]
theorem demoDigraph_adj (u v : Fin 3) :
    demoDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by rfl

/-- Non-trivial $2$-topic edge weights on `demoDigraph`: `w 0 0 1 = 1/2` and `w 1 1 2 = 1/2`. -/
noncomputable def demoWeights : Fin 2 → Fin 3 → Fin 3 → ℝ
  | 0, 0, 1 => 1 / 2 | 1, 1, 2 => 1 / 2 | _, _, _ => 0

@[simp] theorem demoWeights_001 : demoWeights 0 0 1 = 1 / 2 := by rfl
@[simp] theorem demoWeights_112 : demoWeights 1 1 2 = 1 / 2 := by rfl

theorem demoWeights_nonneg (i : Fin 2) (u v : Fin 3) : 0 ≤ demoWeights i u v := by
  fin_cases i <;> fin_cases u <;> fin_cases v <;> norm_num [demoWeights]

theorem demoWeights_adj (i : Fin 2) (u v : Fin 3) (h : ¬ demoDigraph.Adj u v) :
    demoWeights i u v = 0 := by
  fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all [demoDigraph, demoWeights]

theorem demoWeights_sum_le_one (i : Fin 2) (v : Fin 3) :
    ∑ u : Fin 3, demoWeights i u v ≤ 1 := by
  fin_cases i <;> fin_cases v <;> norm_num [Fin.sum_univ_three, demoWeights]

theorem isKSubmodular_demoWeights : IsKSubmodular (imkObjective demoWeights) :=
  isKSubmodular_imkObjective demoWeights_nonneg demoWeights_sum_le_one

private lemma demo_ltActiveSet_zero {θ₀ : Fin 3 → ℝ} (hθ : ∀ v, 0 < θ₀ v) :
    ltActiveSet (demoWeights 0) θ₀ {0} = if θ₀ 1 ≤ 1 / 2 then {0, 1} else {0} := by
  have h1 : ltStep (demoWeights 0) θ₀ {0} = if θ₀ 1 ≤ 1 / 2 then {0, 1} else {0} := by
    ext v; rw [mem_ltStep_iff, Finset.sum_singleton]; fin_cases v <;> dsimp
    · split_ifs <;> simp
    · split_ifs with h
      · simp only [Finset.mem_singleton, Finset.mem_insert, Fin.reduceEq, or_true, iff_true,
          false_or]; exact h
      · simp only [Finset.mem_singleton, Fin.reduceEq, false_or, iff_false]; exact h
    · have hw : demoWeights 0 0 2 = 0 := rfl; split_ifs <;> simp [hw, not_le.mpr (hθ 2)]
  have h2 (hle : θ₀ 1 ≤ 1 / 2) : ltStep (demoWeights 0) θ₀ {0, 1} = {0, 1} := by
    ext v; rw [mem_ltStep_iff]; fin_cases v <;> simp [demoWeights, not_le.mpr (hθ 2)]
  rw [ltActiveSet_def, show Fintype.card (Fin 3) = 3 by decide]; split_ifs with hle
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      h1, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hle)), h2 hle, h2 hle]
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one,
      h1, ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)), h1,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)), h1,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]

/-- Exact influence spread of the singleton seed `(0, 0)` on `demoDigraph`: `3 / 2`. -/
theorem imkObjective_demoWeights_kSingleton_zero :
    imkObjective demoWeights (kSingleton 0 0) = 3 / 2 := by
  let rect (T₀₁ : Set ℝ) : Set (Fin 2 → Fin 3 → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.pi Set.univ fun v ↦ if i = 0 ∧ v = 1 then T₀₁ else Set.Ioi 0
  let S₀ := rect (Set.Ioc 0 (1 / 2)); let S₁ := rect (Set.Ioi (1 / 2))
  have hmeas (T₀₁ : Set ℝ) (hT : MeasurableSet T₀₁) : MeasurableSet (rect T₀₁) :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ by
      split_ifs <;> [exact hT; exact measurableSet_Ioi]
  have hmu (T₀₁ : Set ℝ) : ltMeasure 2 (Fin 3) (rect T₀₁) = unitIntervalMeasure T₀₁ := by
    rw [ltMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
    simp only [ltTopicMeasure_def, Measure.pi_pi, Fin.prod_univ_three, Fin.isValue, true_and,
      false_and, ↓reduceIte, Fin.reduceEq]
    have h1 : unitIntervalMeasure (Set.Ioi (0 : ℝ)) = 1 := by
      rw [unitIntervalMeasure_Ioi le_rfl, sub_zero, ENNReal.ofReal_one]
    simp [h1]
  have hmeas0 := hmeas (Set.Ioc 0 (1 / 2)) measurableSet_Ioc
  have hmeas1 := hmeas (Set.Ioi (1 / 2)) measurableSet_Ioi
  have hmu0 : ltMeasure 2 (Fin 3) S₀ = ENNReal.ofReal (1 / 2) := by
    rw [hmu, unitIntervalMeasure_Ioc le_rfl (by norm_num), sub_zero]
  have hmu1 : ltMeasure 2 (Fin 3) S₁ = ENNReal.ofReal (1 / 2) := by
    rw [hmu, unitIntervalMeasure_Ioi (by norm_num)]; norm_num
  have hae : (fun θ : Fin 2 → Fin 3 → ℝ ↦ ((Finset.univ.biUnion fun i : Fin 2 ↦
      ltActiveSet (demoWeights i) (θ i) ((kSingleton 0 0).parts i)).card : ℝ)) =ᵐ[
        ltMeasure 2 (Fin 3)]
      fun θ ↦ S₀.indicator (fun _ ↦ (2 : ℝ)) θ + S₁.indicator (fun _ ↦ (1 : ℝ)) θ := by
    filter_upwards [ltMeasure_pos_thresholds 2 (Fin 3)] with θ hθ
    have hbi : (Finset.univ.biUnion fun i : Fin 2 ↦
        ltActiveSet (demoWeights i) (θ i) ((kSingleton 0 0).parts i)) =
        ltActiveSet (demoWeights 0) (θ 0) {0} := by
      ext v; simp [Fin.exists_fin_two, kSingleton_parts,
        ltActiveSet_empty_of_pos (demoWeights 1) (hθ 1)]
    rw [hbi, demo_ltActiveSet_zero (hθ 0)]
    have hmem0 : θ ∈ S₀ ↔ θ 0 1 ≤ 1 / 2 := by
      simp only [S₀, rect, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun h ↦ (by simpa using h 0 1 : 0 < θ 0 1 ∧ θ 0 1 ≤ 1 / 2).2, fun hle i v ↦ by
        split_ifs with hiv <;> [exact ⟨hθ i v, hiv.1 ▸ hiv.2 ▸ hle⟩; exact hθ i v]⟩
    have hmem1 : θ ∈ S₁ ↔ 1 / 2 < θ 0 1 := by
      simp only [S₁, rect, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun h ↦ by simpa using h 0 1, fun hlt i v ↦ by
        split_ifs with hiv <;> [exact hiv.1 ▸ hiv.2 ▸ hlt; exact hθ i v]⟩
    by_cases hle : θ 0 1 ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hle)), Set.indicator_of_mem (hmem0.mpr hle),
        Set.indicator_of_notMem (fun h ↦ not_lt_of_ge hle (hmem1.mp h))]; norm_num
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h)),
        Set.indicator_of_notMem (fun h ↦ hle (hmem0.mp h)),
        Set.indicator_of_mem (hmem1.mpr (lt_of_not_ge hle))]; norm_num
  rw [imkObjective_def, integral_congr_ae hae,
    integral_add ((integrable_const _).indicator hmeas0) ((integrable_const _).indicator hmeas1),
    integral_indicator hmeas0, integral_indicator hmeas1, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, measureReal_def, measureReal_def, hmu0, hmu1,
    ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Non-degenerate positive spread witness: `1 < imkObjective demoWeights (kSingleton 0 0)`. -/
theorem one_lt_imkObjective_demoWeights_kSingleton_zero :
    1 < imkObjective demoWeights (kSingleton 0 0) := by
  rw [imkObjective_demoWeights_kSingleton_zero]; norm_num

end ConcreteWitness

section AlgorithmGuarantees

/-- End-to-end specialization of $\mathsf{LAA}$ (Theorem 1) and $\mathsf{RLA}$ (Theorem 2) to the
$k$-topic Influence Maximization under Knapsack constraint ($\mathsf{kIMK}$) Linear Threshold
objective `imkObjective w` (Section V.A, eq. (6) and Definition 3). -/
theorem laa_rla_imkObjective_approx {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w : Fin k → V → V → ℝ} (hw_nonneg : ∀ i u v, 0 ≤ w i u v)
    (hw_sum : ∀ i v, ∑ u : V, w i u v ≤ 1) {B : ℝ} (hB : 0 < B) {c : V → ℝ}
    (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ B) (hk : 2 ≤ k) {stream : List V}
    (hnodup : stream.Nodup) (hcov : ∀ e, e ∈ stream) {ε : ℝ} (hε0 : 0 < ε) (hε5 : ε < 1 / 5)
    {o : KSet k V} (ho : IsKIMKOptimal w c B o) :
    let laaRes := laa (imkObjective w) c B hk stream
    let rlaRes := rla (imkObjective w) c B ε hk stream
    (IsKnapsackFeasible c B laaRes.output ∧
      imkObjective w o ≤ 19 * imkObjective w laaRes.output ∧
      laaRes.loopQueries = stream.length * k ∧ laaRes.totalQueries ≤ stream.length * k + 1) ∧
    (IsKnapsackFeasible c B rlaRes.output ∧
      (1 / 5 - ε) * imkObjective w o ≤ imkObjective w rlaRes.output ∧
      (rlaRes.totalQueries : ℝ) ≤ (3 + 2 * Real.log 19 / ε) * (stream.length * k : ℝ) + 1) := by
  have ho' : IsKnapsackOptimal (imkObjective w) c B o := isKIMKOptimal_iff.mp ho
  exact ⟨laa_theorem1 (isKSubmodular_imkObjective hw_nonneg hw_sum) (imkObjective_bot w)
      (imkObjective_nonneg w) hB hc_pos hc_le hk hnodup hcov ho',
    rla_theorem2 (isKSubmodular_imkObjective hw_nonneg hw_sum) (imkObjective_bot w)
      (imkObjective_nonneg w) hB hc_pos hc_le hk hnodup hcov hε0 hε5 ho'⟩

/-- Joint non-vacuity witness for `laa_rla_imkObjective_approx` on the 3-vertex path
`demoDigraph` (`0 → 1 → 2`) with `demoWeights`, costs `c = ![1, 1, 2]`, budget `B = 2`,
`ε = 1 / 10`, and `stream = [0, 1, 2]`, verifying all hypotheses, strict positivity
`1 < imkObjective demoWeights o`, and all $\mathsf{LAA}$/$\mathsf{RLA}$ bounds. -/
theorem demoWeights_laa_rla_joint_witness :
    let c : Fin 3 → ℝ := ![1, 1, 2]
    let B : ℝ := 2
    let ε : ℝ := 1 / 10
    let stream : List (Fin 3) := [0, 1, 2]
    ∃ o : KSet 2 (Fin 3),
      (∀ i u v, 0 ≤ demoWeights i u v) ∧
      (∀ i u v, ¬ demoDigraph.Adj u v → demoWeights i u v = 0) ∧
      (∀ i v, ∑ u : Fin 3, demoWeights i u v ≤ 1) ∧
      (∀ e, 0 < c e ∧ c e ≤ B) ∧ IsKIMKOptimal demoWeights c B o ∧
      1 < imkObjective demoWeights o ∧
      let laaRes := laa (imkObjective demoWeights) c B (by omega) stream
      let rlaRes := rla (imkObjective demoWeights) c B ε (by omega) stream
      (IsKnapsackFeasible c B laaRes.output ∧
        imkObjective demoWeights o ≤ 19 * imkObjective demoWeights laaRes.output ∧
        laaRes.loopQueries = stream.length * 2 ∧ laaRes.totalQueries ≤ stream.length * 2 + 1) ∧
      (IsKnapsackFeasible c B rlaRes.output ∧
        (1 / 5 - ε) * imkObjective demoWeights o ≤ imkObjective demoWeights rlaRes.output ∧
        (rlaRes.totalQueries : ℝ) ≤
          (3 + 2 * Real.log 19 / ε) * (stream.length * 2 : ℝ) + 1) := by
  dsimp only
  let c : Fin 3 → ℝ := ![1, 1, 2]
  let B : ℝ := 2
  let ε : ℝ := 1 / 10
  let stream : List (Fin 3) := [0, 1, 2]
  have hc_bounds : ∀ e : Fin 3, 0 < c e ∧ c e ≤ B := fun e ↦ by
    fin_cases e <;> norm_num [c, B]
  have hnd : stream.Nodup := by decide
  have hcov : ∀ e : Fin 3, e ∈ stream := fun e ↦ by fin_cases e <;> decide
  rcases exists_isKIMKOptimal demoWeights c (by norm_num [B] : (0 : ℝ) ≤ B) with ⟨o, ho⟩
  have hs00_feas : IsKnapsackFeasible c B (kSingleton (0 : Fin 3) (0 : Fin 2)) := by
    rw [isKnapsackFeasible_iff, kCost_kSingleton]; norm_num [c, B]
  have ho_gt : 1 < imkObjective demoWeights o :=
    one_lt_imkObjective_demoWeights_kSingleton_zero.trans_le
      (((isKnapsackOptimal_def (imkObjective demoWeights) c B o).mp
        (isKIMKOptimal_iff.mp ho)).2 _ hs00_feas)
  have happrox := laa_rla_imkObjective_approx (ε := ε) demoWeights_nonneg demoWeights_sum_le_one
    (by norm_num [B]) (fun e ↦ (hc_bounds e).1) (fun e ↦ (hc_bounds e).2) (by omega)
    hnd hcov (by norm_num [ε]) (by norm_num [ε]) ho
  exact ⟨o, demoWeights_nonneg, demoWeights_adj, demoWeights_sum_le_one, hc_bounds, ho,
    ho_gt, happrox.1, happrox.2⟩

end AlgorithmGuarantees

end Papers.arxiv_2309_12025
