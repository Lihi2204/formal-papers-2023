module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouman Khan, Kangle Mu, Mehrdad Moharrami,
   Vijay Subramanian, "Backward and Forward Inference in Interacting Independent-Cascade
   Processes: A Scalable and Convergent Message-Passing Approach", arXiv:2310.19138 (v1),
   https://arxiv.org/abs/2310.19138v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.SetTheory.Cardinal.Finite
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Interacting Two-Process Independent-Cascade Model and Probability Space

This module formalizes the stochastic network diffusion model, infection-time fixed-point
equations, noisy snapshot observation model, truncated geometric observation-time prior, and joint
probability space for backward and forward inference in two-process interacting
independent-cascade (IC) dynamics over an undirected simple graph `G : SimpleGraph V`, proved
under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_19138.HasNontrivialComponents`, `Papers.arxiv_2310_19138.CascadeProcess`,
  `Papers.arxiv_2310_19138.TransferDuration`, `Papers.arxiv_2310_19138.activationProb`,
  `Papers.arxiv_2310_19138.edgeActivationKernel`,
  `Papers.arxiv_2310_19138.fullActivationKernel`.
* `Papers.arxiv_2310_19138.icState`, `Papers.arxiv_2310_19138.infectionTime`,
  `Papers.arxiv_2310_19138.stateFromTimes`, `Papers.arxiv_2310_19138.gammaPerf`,
  `Papers.arxiv_2310_19138.propTime`, `Papers.arxiv_2310_19138.rhsInfectionTime`,
  `Papers.arxiv_2310_19138.fTiKernel`.
* `Papers.arxiv_2310_19138.obsSnapshotKernel`, `Papers.arxiv_2310_19138.gammaObs`,
  `Papers.arxiv_2310_19138.truncGeomDist`, `Papers.arxiv_2310_19138.truncGeomPMF`,
  `Papers.arxiv_2310_19138.DiffusionSample`, `Papers.arxiv_2310_19138.activationPMF`,
  `Papers.arxiv_2310_19138.obsSnapshotPMF`, `Papers.arxiv_2310_19138.factorizedInitPrior`,
  `Papers.arxiv_2310_19138.diffusionPMF`, `Papers.arxiv_2310_19138.diffusionMeasure`,
  `Papers.arxiv_2310_19138.obsEvent`.

## Source correspondence

* Section `sec:problem`: `HasNontrivialComponents`, `CascadeProcess`, `TransferDuration`,
  `icState` (`eq:networkstate`), `activationProb` (`eq:fdijij`), `obsSnapshotKernel` (`eq:fo`),
  `truncGeomDist` and `truncGeomPMF` (`eq:fw`), `DiffusionSample`, `diffusionPMF`,
  `diffusionMeasure`, `obsEvent`.
* Section `sec:map`: `edgeActivationKernel` (`eq:fdij`), `fullActivationKernel` (`eq:pd`),
  `infectionTime` (`eq:tii`), `stateFromTimes` (`eq:xit`), `gammaPerf` (`eq:gammaip`),
  `propTime` (`eq:Tkii`, `eq:tkii`), `rhsInfectionTime` (`eq:tii2`), `fTiKernel` (`eq:fti`),
  `gammaObs` (`eq:po`).
* Section `sec:inference_2`: `factorizedInitPrior` (`assump:factorizedfx0`, `eq:fx0factorized`).
-/

namespace Papers.arxiv_2310_19138

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

public section

/-! ### 1. Network and Nontrivial Component Hypothesis -/

/-- Standing network condition that every connected component of `G` has at least two vertices. -/
def HasNontrivialComponents {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ C : G.ConnectedComponent, 2 ≤ Nat.card C.supp
/-- Unapplied definitional equality for `HasNontrivialComponents`. -/
theorem hasNontrivialComponents_def {V : Type*} (G : SimpleGraph V) :
    HasNontrivialComponents G = ∀ C : G.ConnectedComponent, 2 ≤ Nat.card C.supp := by rfl
/-- Characterization of `HasNontrivialComponents`. -/
@[simp] theorem hasNontrivialComponents_iff {V : Type*} {G : SimpleGraph V} :
    HasNontrivialComponents G ↔ ∀ C : G.ConnectedComponent, 2 ≤ Nat.card C.supp := Iff.rfl

/-- On a finite vertex set, every connected component of `G` has at least two vertices iff every
vertex has at least one neighbor. -/
theorem hasNontrivialComponents_iff_forall_exists_adj {V : Type*} [Finite V] {G : SimpleGraph V} :
    HasNontrivialComponents G ↔ ∀ i : V, ∃ j : V, G.Adj i j := by
  constructor
  · intro h i
    have hcard : 1 < Nat.card (G.connectedComponentMk i).supp := h (G.connectedComponentMk i)
    rw [Finite.one_lt_card_iff_nontrivial, nontrivial_iff] at hcard
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hcard
    have hab' : a ≠ b := fun heq ↦ hab (Subtype.ext heq)
    obtain ⟨k, hk_mem, hne⟩ : ∃ k ∈ (G.connectedComponentMk i).supp, k ≠ i := by
      by_cases hai : a = i
      · exact ⟨b, hb, fun hbi ↦ hab' (hai.trans hbi.symm)⟩
      · exact ⟨a, ha, hai⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hk_mem
    obtain ⟨p⟩ := hk_mem.symm
    exact ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne hne.symm)⟩
  · intro hadj C
    obtain ⟨i, rfl⟩ := C.exists_rep; obtain ⟨j, hij⟩ := hadj i
    have hj_mem : j ∈ (G.connectedComponentMk i).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hij.reachable.symm)
    exact Finite.one_lt_card_iff_nontrivial.mpr
      ⟨⟨i, ConnectedComponent.connectedComponentMk_mem⟩, ⟨j, hj_mem⟩,
       fun h ↦ G.ne_of_adj hij (congrArg Subtype.val h)⟩
/-- Every vertex in a finite graph satisfying `HasNontrivialComponents` has an adjacent vertex. -/
theorem HasNontrivialComponents.exists_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : HasNontrivialComponents G) (i : V) : ∃ j : V, G.Adj i j :=
  hasNontrivialComponents_iff_forall_exists_adj.mp h i
/-- Every vertex in a finite graph satisfying `HasNontrivialComponents` has a nonempty neighbor
finset. -/
theorem HasNontrivialComponents.neighborFinset_nonempty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasNontrivialComponents G) (i : V) :
    (G.neighborFinset i).Nonempty := by
  obtain ⟨j, hij⟩ := h.exists_adj i; exact ⟨j, (G.mem_neighborFinset i j).mpr hij⟩
/-- Every vertex in a finite graph satisfying `HasNontrivialComponents` has an incoming dart. -/
theorem HasNontrivialComponents.exists_dart_snd {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : HasNontrivialComponents G) (i : V) : ∃ e : G.Dart, e.snd = i := by
  obtain ⟨k, hki⟩ := h.exists_adj i; exact ⟨⟨(k, i), hki.symm⟩, rfl⟩
/-- Every connected component of a finite graph satisfying `HasNontrivialComponents` contains an
edge in its induced subgraph. -/
theorem HasNontrivialComponents.nonempty_component_edgeSet {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : HasNontrivialComponents G) (C : G.ConnectedComponent) :
    C.toSimpleGraph.edgeSet.Nonempty := by
  obtain ⟨i, rfl⟩ := C.exists_rep; obtain ⟨j, hij⟩ := h.exists_adj i
  let ui : (G.connectedComponentMk i).supp := ⟨i, ConnectedComponent.connectedComponentMk_mem⟩
  let uj : (G.connectedComponentMk i).supp :=
    ⟨j, (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hij.reachable.symm)⟩
  exact ⟨s(ui, uj), (G.connectedComponentMk i).toSimpleGraph.mem_edgeSet.mpr hij⟩

/-! ### 2. Two-Process Interacting IC Diffusion -/

/-- The two concurrent cascade processes `procA` and `procB`. -/
inductive CascadeProcess : Type | procA | procB deriving DecidableEq

/-- Finite enumeration of `CascadeProcess`. -/
instance instFintypeCascadeProcess : Fintype CascadeProcess where
  elems := {.procA, .procB}; complete x := by cases x <;> simp

/-- Universal finset of `CascadeProcess`. -/
theorem CascadeProcess.univ_eq :
    (Finset.univ : Finset CascadeProcess) = {.procA, .procB} := by rfl
/-- Cardinality of `CascadeProcess` is `2`. -/
@[simp] theorem card_cascadeProcess : Fintype.card CascadeProcess = 2 := by rfl
/-- Cardinality of the single-node state space `Finset CascadeProcess` is `4`. -/
theorem card_finset_cascadeProcess : Fintype.card (Finset CascadeProcess) = 4 := by rfl
/-- Product over `CascadeProcess` expands into `procA` and `procB`. -/
theorem CascadeProcess.prod_univ {M : Type*} [CommMonoid M] (f : CascadeProcess → M) :
    (∏ I : CascadeProcess, f I) = f .procA * f .procB := by
  rw [CascadeProcess.univ_eq, Finset.prod_pair (by decide)]
/-- Sum over `CascadeProcess` expands into `procA` and `procB`. -/
theorem CascadeProcess.sum_univ {M : Type*} [AddCommMonoid M] (f : CascadeProcess → M) :
    (∑ I : CascadeProcess, f I) = f .procA + f .procB := by
  rw [CascadeProcess.univ_eq, Finset.sum_pair (by decide)]

/-- The complementary cascade process (`procA ↦ procB`, `procB ↦ procA`). -/
def CascadeProcess.other : CascadeProcess → CascadeProcess
  | .procA => .procB | .procB => .procA
/-- Unapplied definitional equality for `CascadeProcess.other`. -/
theorem CascadeProcess.other_def :
    CascadeProcess.other = fun I ↦ match I with | .procA => .procB | .procB => .procA := by rfl
/-- Complementary process of `procA`. -/
@[simp] theorem CascadeProcess.other_procA : CascadeProcess.procA.other = .procB := by rfl
/-- Complementary process of `procB`. -/
@[simp] theorem CascadeProcess.other_procB : CascadeProcess.procB.other = .procA := by rfl

/-- `CascadeProcess.other` is an involution. -/
@[simp] theorem CascadeProcess.other_other (I : CascadeProcess) : I.other.other = I := by
  cases I <;> rfl

/-- `CascadeProcess.other` never equals its input. -/
@[simp] theorem CascadeProcess.other_ne_self (I : CascadeProcess) : I.other ≠ I := by
  cases I <;> decide

/-- A process and its complement exhaust `CascadeProcess`. -/
@[simp] theorem CascadeProcess.pair_other_eq_univ (I : CascadeProcess) :
    ({I, I.other} : Finset CascadeProcess) = Finset.univ := by
  cases I <;> ext J <;> cases J <;> simp

/-- Possible infection transfer durations `{1, ∞}` on a directed edge. -/
inductive TransferDuration : Type | one | top deriving DecidableEq

/-- Finite enumeration of `TransferDuration`. -/
instance instFintypeTransferDuration : Fintype TransferDuration where
  elems := {.one, .top}; complete x := by cases x <;> simp
/-- Cardinality of `TransferDuration` is `2`. -/
@[simp] theorem card_transferDuration : Fintype.card TransferDuration = 2 := by rfl
/-- Sum over `TransferDuration` expands to `.one` and `.top`. -/
theorem TransferDuration.sum_univ {M : Type*} [AddCommMonoid M] (f : TransferDuration → M) :
    (∑ d : TransferDuration, f d) = f .one + f .top := Finset.sum_pair (by decide)
/-- Cardinality of the per-dart activation vector space is `16`. -/
theorem card_edgeDelaySpace :
    Fintype.card (CascadeProcess → Bool → TransferDuration) = 16 := by simp [Fintype.card_pi]

/-- Embedding of `TransferDuration` into `ℕ∞` sending `one ↦ 1` and `top ↦ ⊤`. -/
def TransferDuration.toENat : TransferDuration → ℕ∞ | .one => 1 | .top => ⊤
/-- Unapplied definitional equality for `TransferDuration.toENat`. -/
theorem TransferDuration.toENat_def :
    TransferDuration.toENat = fun d ↦ match d with | .one => 1 | .top => ⊤ := by rfl

/-- `TransferDuration.one` maps to `1 : ℕ∞`. -/
@[simp] theorem TransferDuration.toENat_one : TransferDuration.one.toENat = 1 := by rfl

/-- `TransferDuration.top` maps to `⊤ : ℕ∞`. -/
@[simp] theorem TransferDuration.toENat_top : TransferDuration.top.toENat = ⊤ := by rfl
/-- Every transfer duration is at least `1` in `ℕ∞`. -/
@[simp] theorem TransferDuration.one_le_toENat (d : TransferDuration) : 1 ≤ d.toENat := by
  cases d <;> simp
/-- Characterization of `d.toENat = 1`. -/
@[simp] theorem TransferDuration.toENat_eq_one_iff {d : TransferDuration} :
    d.toENat = 1 ↔ d = .one := by cases d <;> simp
/-- Characterization of `d.toENat = ⊤`. -/
@[simp] theorem TransferDuration.toENat_eq_top_iff {d : TransferDuration} :
    d.toENat = ⊤ ↔ d = .top := by cases d <;> simp

/-- Single activation kernel assigning probability `lam` to `.one` and `1 - lam` to `.top`. -/
def activationProb (lam : ℝ) (d : TransferDuration) : ℝ :=
  match d with | .one => lam | .top => 1 - lam
/-- Unapplied definitional equality for `activationProb`. -/
theorem activationProb_def (lam : ℝ) :
    activationProb lam = fun d ↦ match d with | .one => lam | .top => 1 - lam := by rfl
/-- Evaluation of `activationProb` at `.one`. -/
@[simp] theorem activationProb_one (lam : ℝ) : activationProb lam .one = lam := by rfl
/-- Evaluation of `activationProb` at `.top`. -/
@[simp] theorem activationProb_top (lam : ℝ) : activationProb lam .top = 1 - lam := by rfl
/-- Total mass of `activationProb lam` over `TransferDuration` equals `1`. -/
@[simp] theorem sum_activationProb (lam : ℝ) :
    ∑ d : TransferDuration, activationProb lam d = 1 := by
  rw [TransferDuration.sum_univ, activationProb_one, activationProb_top]; ring

/-- `activationProb lam` is a valid probability distribution when `lam ∈ [0, 1]`. -/
theorem isProbDist_activationProb {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbDist (activationProb lam) := by
  rw [isProbDist_iff]; refine ⟨fun d ↦ ?_, sum_activationProb lam⟩
  cases d <;> simp <;> linarith

/-- Per-dart activation kernel over the four susceptibility-indexed transfer durations
(`b = false` for target state `∅`, `b = true` for `{I.other}`). -/
def edgeActivationKernel {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart)
    (de : CascadeProcess → Bool → TransferDuration) : ℝ :=
  ∏ I : CascadeProcess, ∏ b : Bool, activationProb (lam e I b) (de I b)
/-- Unapplied definitional equality for `edgeActivationKernel`. -/
theorem edgeActivationKernel_def {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) :
    edgeActivationKernel lam e =
      fun de ↦ ∏ I : CascadeProcess, ∏ b : Bool, activationProb (lam e I b) (de I b) := by rfl
/-- Evaluation of `edgeActivationKernel`. -/
@[simp] theorem edgeActivationKernel_apply {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart)
    (de : CascadeProcess → Bool → TransferDuration) :
    edgeActivationKernel lam e de =
      ∏ I : CascadeProcess, ∏ b : Bool, activationProb (lam e I b) (de I b) := by rfl
/-- Total mass of `edgeActivationKernel` over all `16` per-dart configurations equals `1`. -/
theorem sum_edgeActivationKernel {V : Type*} {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (e : G.Dart) :
    ∑ de : CascadeProcess → Bool → TransferDuration, edgeActivationKernel lam e de = 1 := by
  have h := (Fintype.prod_sum (fun (I : CascadeProcess) (g : Bool → TransferDuration) ↦
    ∏ b : Bool, activationProb (lam e I b) (g b))).symm
  simp_rw [edgeActivationKernel_apply]; rw [h]
  refine Finset.prod_eq_one fun I _ ↦ ?_
  rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun b _ ↦ sum_activationProb (lam e I b)

/-- Full network activation kernel across all directed edges `G.Dart`. -/
noncomputable def fullActivationKernel {V : Type*} [Fintype V] {G : SimpleGraph V}
    (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) : ℝ := by
  classical exact ∏ e : G.Dart, edgeActivationKernel lam e (d e)
/-- Unapplied definitional equality for `fullActivationKernel`. -/
theorem fullActivationKernel_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lam : G.Dart → CascadeProcess → Bool → ℝ) :
    fullActivationKernel lam = fun d ↦ ∏ e : G.Dart, edgeActivationKernel lam e (d e) := by
  ext d; unfold fullActivationKernel; convert rfl
/-- Evaluation of `fullActivationKernel` under any `[DecidableRel G.Adj]` instance. -/
@[simp] theorem fullActivationKernel_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    fullActivationKernel lam d = ∏ e : G.Dart, edgeActivationKernel lam e (d e) :=
  congrFun (fullActivationKernel_def lam) d

/-- `fullActivationKernel` is a probability distribution when all `lam e I b ∈ [0, 1]`. -/
theorem isProbDist_fullActivationKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : G.Dart → CascadeProcess → Bool → ℝ)
    (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1) :
    IsProbDist (fullActivationKernel lam) := by
  rw [isProbDist_iff]; refine ⟨fun d ↦ ?_, ?_⟩
  · rw [fullActivationKernel_apply]
    refine Finset.prod_nonneg fun e _ ↦ Finset.prod_nonneg fun I _ ↦
      Finset.prod_nonneg fun b _ ↦ ?_
    exact (isProbDist_activationProb (hlam e I b).1 (hlam e I b).2).nonneg _
  · simp_rw [fullActivationKernel_apply]; rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun e _ ↦ sum_edgeActivationKernel lam e

/-- Step-by-step discrete-time state `X_j^(t)` of the interacting two-process IC dynamics. -/
noncomputable def icState {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) : ℕ → V → Finset CascadeProcess
  | 0 => x0
  | t + 1 => fun j ↦ by
      classical
      exact Finset.univ.filter fun I ↦
        I ∈ icState G x0 d t j ∨
          ∃ (i : V) (h : G.Adj i j),
            (I ∈ icState G x0 d t i ∧ ∀ s < t, I ∉ icState G x0 d s i) ∧
              d ⟨(i, j), h⟩ I (decide (I.other ∈ icState G x0 d t j)) = .one
termination_by t => t
/-- Initial network state of `icState` at time `0`. -/
@[simp] theorem icState_zero {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    icState G x0 d 0 = x0 := by rw [icState]
/-- Single-step transition characterization for `I ∈ icState G x0 d (t + 1) j`. -/
@[simp] theorem mem_icState_succ_iff {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {t : ℕ} {j : V} {I : CascadeProcess} :
    I ∈ icState G x0 d (t + 1) j ↔
      I ∈ icState G x0 d t j ∨
        ∃ (i : V) (h : G.Adj i j),
          (I ∈ icState G x0 d t i ∧ ∀ s < t, I ∉ icState G x0 d s i) ∧
            d ⟨(i, j), h⟩ I (decide (I.other ∈ icState G x0 d t j)) = .one := by
  conv_lhs => rw [icState]
  simp
/-- Monotonicity of `icState`: once infected with process `I`, a node remains infected. -/
theorem icState_mono {V : Type*} {G : SimpleGraph V} {x0 : V → Finset CascadeProcess}
    {d : G.Dart → CascadeProcess → Bool → TransferDuration} {s t : ℕ} (hst : s ≤ t) (j : V) :
    icState G x0 d s j ⊆ icState G x0 d t j := by
  induction hst with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact fun I hI ↦ mem_icState_succ_iff.mpr (Or.inl (ih hI))

/-- First-infection time `T_i^I = inf {t ≥ 0 : I ∈ X_i^(t)}` in `ℕ∞` (with `inf ∅ = ⊤`). -/
noncomputable def infectionTime {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) (I : CascadeProcess) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : I ∈ icState G x0 d t i), (t : ℕ∞)
/-- Unapplied definitional equality for `infectionTime`. -/
theorem infectionTime_def {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    infectionTime G x0 d = fun i I ↦ ⨅ (t : ℕ) (_ : I ∈ icState G x0 d t i), (t : ℕ∞) := by rfl
/-- Evaluation of `infectionTime` as an infimum in `ℕ∞`. -/
theorem infectionTime_apply {V : Type*} (G : SimpleGraph V) (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I = ⨅ (t : ℕ) (_ : I ∈ icState G x0 d t i), (t : ℕ∞) := by rfl

/-- Node `i` has `infectionTime ≤ n` for process `I` iff `I ∈ icState G x0 d n i`. -/
@[simp] theorem infectionTime_le_coe_iff {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} {n : ℕ} :
    infectionTime G x0 d i I ≤ (n : ℕ∞) ↔ I ∈ icState G x0 d n i := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ iInf₂_le n hmem⟩
  by_contra hnot
  have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ infectionTime G x0 d i I :=
    le_iInf₂ fun t ht ↦ Nat.cast_le.mpr <| Nat.lt_iff_add_one_le.mp <|
      Nat.lt_of_not_ge fun hle_t ↦ hnot (icState_mono hle_t i ht)
  exact absurd (hgt.trans hle) (by norm_cast; omega)
/-- Characterization of initial infection `infectionTime = 0`. -/
@[simp] theorem infectionTime_eq_zero_iff {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} :
    infectionTime G x0 d i I = 0 ↔ I ∈ x0 i := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, infectionTime_le_coe_iff, icState_zero]
/-- Characterization of never-infected `infectionTime = ⊤`. -/
@[simp] theorem infectionTime_eq_top_iff {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} :
    infectionTime G x0 d i I = ⊤ ↔ ∀ t : ℕ, I ∉ icState G x0 d t i := by
  simp [infectionTime_apply]
/-- Characterization of finite exact infection time `infectionTime = (n : ℕ∞)`. -/
theorem infectionTime_eq_coe_iff {V : Type*} {G : SimpleGraph V}
    {x0 : V → Finset CascadeProcess} {d : G.Dart → CascadeProcess → Bool → TransferDuration}
    {i : V} {I : CascadeProcess} {n : ℕ} :
    infectionTime G x0 d i I = (n : ℕ∞) ↔
      I ∈ icState G x0 d n i ∧ ∀ s < n, I ∉ icState G x0 d s i := by
  refine ⟨fun heq ↦ ⟨infectionTime_le_coe_iff.mp heq.le, fun s hs hmem ↦ ?_⟩, ?_⟩
  · have hle : (n : ℕ∞) ≤ (s : ℕ∞) := heq ▸ infectionTime_le_coe_iff.mpr hmem
    exact absurd (Nat.cast_le.mp hle) (by omega)
  · rintro ⟨hmem, hprev⟩
    refine le_antisymm (infectionTime_le_coe_iff.mpr hmem) (le_iInf₂ fun t ht ↦ ?_)
    by_contra hlt
    exact hprev t (Nat.lt_of_not_ge fun hge ↦ hlt (Nat.cast_le.mpr hge)) ht

/-- Reconstructed single-node state at time `t` from its infection-time pair `ti`. -/
noncomputable def stateFromTimes (ti : CascadeProcess → ℕ∞) (t : ℕ) : Finset CascadeProcess :=
  if (t : ℕ∞) < min (ti .procA) (ti .procB) then ∅
  else if (t : ℕ∞) < max (ti .procA) (ti .procB) then
    if ti .procA ≤ ti .procB then {.procA} else {.procB}
  else Finset.univ
/-- Unapplied definitional equality for `stateFromTimes`. -/
theorem stateFromTimes_def :
    stateFromTimes = fun (ti : CascadeProcess → ℕ∞) (t : ℕ) ↦
      if (t : ℕ∞) < min (ti .procA) (ti .procB) then ∅
      else if (t : ℕ∞) < max (ti .procA) (ti .procB) then
        if ti .procA ≤ ti .procB then {.procA} else {.procB}
      else Finset.univ := by rfl
/-- Three-branch piecewise formula for `stateFromTimes`. -/
theorem stateFromTimes_apply (ti : CascadeProcess → ℕ∞) (t : ℕ) :
    stateFromTimes ti t =
      if (t : ℕ∞) < min (ti .procA) (ti .procB) then ∅
      else if (t : ℕ∞) < max (ti .procA) (ti .procB) then
        if ti .procA ≤ ti .procB then {.procA} else {.procB}
      else Finset.univ := by rfl

/-- Process `I` belongs to `stateFromTimes ti t` if and only if `ti I ≤ t`. -/
@[simp] theorem mem_stateFromTimes_iff {ti : CascadeProcess → ℕ∞} {t : ℕ} {I : CascadeProcess} :
    I ∈ stateFromTimes ti t ↔ ti I ≤ (t : ℕ∞) := by
  rw [stateFromTimes_apply]
  split_ifs with hmin hmax hab
  · simp only [Finset.notMem_empty, false_iff, not_le]
    cases I <;> [exact lt_of_lt_of_le hmin (min_le_left _ _);
      exact lt_of_lt_of_le hmin (min_le_right _ _)]
  · rw [not_lt, min_eq_left hab] at hmin; rw [max_eq_right hab] at hmax
    cases I <;> simp [hmin, not_le.mpr hmax]
  · have hba : ti .procB ≤ ti .procA := le_of_not_ge hab
    rw [not_lt, min_eq_right hba] at hmin; rw [max_eq_left hba] at hmax
    cases I <;> simp [hmin, not_le.mpr hmax]
  · rw [not_lt] at hmax; simp only [Finset.mem_univ, true_iff]
    cases I <;> [exact (le_max_left _ _).trans hmax; exact (le_max_right _ _).trans hmax]

/-- Reconstructing the state from `infectionTime` recovers `icState` identically. -/
@[simp] theorem stateFromTimes_infectionTime {V : Type*} (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) (t : ℕ) :
    stateFromTimes (infectionTime G x0 d i) t = icState G x0 d t i := by ext I; simp
/-- Stabilization of `stateFromTimes` for `w ≥ N` when finite infection times are at most `N`. -/
theorem stateFromTimes_eq_of_ge {ti : CascadeProcess → ℕ∞} {N w : ℕ} (hw : N ≤ w)
    (hti : ∀ I, ti I ≤ (N : ℕ∞) ∨ ti I = ⊤) :
    stateFromTimes ti w = stateFromTimes ti N := by
  ext I; simp only [mem_stateFromTimes_iff]
  rcases hti I with hle | htop
  · exact ⟨fun _ ↦ hle, fun _ ↦ hle.trans (Nat.cast_le.mpr hw)⟩
  · simp [htop]

/-- Perfect-observation consistency kernel `γ_i^p(w, t_i; x_i)`. -/
noncomputable def gammaPerf (w : ℕ) (ti : CascadeProcess → ℕ∞)
    (xi : Finset CascadeProcess) : ℝ :=
  (if xi = ∅ ∧ (w : ℕ∞) < min (ti .procA) (ti .procB) then 1 else 0) +
  (if xi = (if ti .procA ≤ ti .procB then {.procA} else {.procB}) ∧
      min (ti .procA) (ti .procB) ≤ (w : ℕ∞) ∧
      (w : ℕ∞) < max (ti .procA) (ti .procB) then 1 else 0) +
  (if xi = {.procA, .procB} ∧ max (ti .procA) (ti .procB) ≤ (w : ℕ∞) then 1 else 0)
/-- Unapplied definitional equality for `gammaPerf`. -/
theorem gammaPerf_def :
    gammaPerf = fun (w : ℕ) (ti : CascadeProcess → ℕ∞) (xi : Finset CascadeProcess) ↦
      (if xi = ∅ ∧ (w : ℕ∞) < min (ti .procA) (ti .procB) then 1 else 0) +
      (if xi = (if ti .procA ≤ ti .procB then {.procA} else {.procB}) ∧
          min (ti .procA) (ti .procB) ≤ (w : ℕ∞) ∧
          (w : ℕ∞) < max (ti .procA) (ti .procB) then 1 else 0) +
      (if xi = {.procA, .procB} ∧ max (ti .procA) (ti .procB) ≤ (w : ℕ∞) then 1 else 0) := by rfl
/-- Three-indicator sum formula for `gammaPerf`. -/
theorem gammaPerf_sum_eq (w : ℕ) (ti : CascadeProcess → ℕ∞) (xi : Finset CascadeProcess) :
    gammaPerf w ti xi =
      (if xi = ∅ ∧ (w : ℕ∞) < min (ti .procA) (ti .procB) then 1 else 0) +
      (if xi = (if ti .procA ≤ ti .procB then {.procA} else {.procB}) ∧
          min (ti .procA) (ti .procB) ≤ (w : ℕ∞) ∧
          (w : ℕ∞) < max (ti .procA) (ti .procB) then 1 else 0) +
      (if xi = {.procA, .procB} ∧ max (ti .procA) (ti .procB) ≤ (w : ℕ∞) then 1 else 0) := by rfl

/-- `gammaPerf w ti xi` equals the indicator of `xi = stateFromTimes ti w`. -/
@[simp] theorem gammaPerf_eq_ite (w : ℕ) (ti : CascadeProcess → ℕ∞)
    (xi : Finset CascadeProcess) :
    gammaPerf w ti xi = if xi = stateFromTimes ti w then 1 else 0 := by
  rw [gammaPerf_sum_eq, stateFromTimes_apply]
  have hle : min (ti .procA) (ti .procB) ≤ max (ti .procA) (ti .procB) :=
    (min_le_left _ _).trans (le_max_left _ _)
  by_cases h1 : (w : ℕ∞) < min (ti .procA) (ti .procB)
  · simp [h1, not_le.mpr h1, not_le.mpr (h1.trans_le hle)]
  · by_cases h2 : (w : ℕ∞) < max (ti .procA) (ti .procB)
    · simp [h1, not_lt.mp h1, h2, not_le.mpr h2]
    · rw [← CascadeProcess.univ_eq]; simp [h1, h2, not_lt.mp h2]

/-- Candidate propagation time `T_{k → i}^I` along directed edge `e = (k → i)`. -/
def propTime {V : Type*} {G : SimpleGraph V} (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (e : G.Dart) (I : CascadeProcess) : ℕ∞ :=
  t e.fst I +
    if t e.fst I < t e.snd I.other then (d e I false).toENat else (d e I true).toENat
/-- Unapplied definitional equality for `propTime`. -/
theorem propTime_def {V : Type*} {G : SimpleGraph V} (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    propTime t d = fun e I ↦ t e.fst I +
      if t e.fst I < t e.snd I.other then (d e I false).toENat else (d e I true).toENat := by rfl
/-- Evaluation of `propTime`. -/
@[simp] theorem propTime_apply {V : Type*} {G : SimpleGraph V} (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (e : G.Dart) (I : CascadeProcess) :
    propTime t d e I = t e.fst I +
      if t e.fst I < t e.snd I.other then (d e I false).toENat else (d e I true).toENat := by rfl
/-- Every propagation time is at least `1`. -/
theorem one_le_propTime {V : Type*} {G : SimpleGraph V} (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (e : G.Dart) (I : CascadeProcess) :
    1 ≤ propTime t d e I := by
  rw [propTime_apply]; split_ifs <;> exact le_add_of_le_right (TransferDuration.one_le_toENat _)

/-- Right-hand side of the fixed-point infection-time equation
`1[I ∉ x_i^(0)] min_{k ∈ ∂i} t_{k → i}^I`. -/
noncomputable def rhsInfectionTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) : ℕ∞ := by
  classical
  exact if I ∈ x0i then 0
    else (Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)).inf (fun e ↦ propTime t d e I)
/-- Unapplied definitional equality for `rhsInfectionTime`. -/
theorem rhsInfectionTime_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    rhsInfectionTime G x0i t d = fun i I ↦
      if I ∈ x0i then 0
      else (Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)).inf (fun e ↦ propTime t d e I) := by
  ext i I; unfold rhsInfectionTime
  by_cases hI : I ∈ x0i
  · simp [hI]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI, ite_eq_right_iff.mpr fun h ↦ absurd h hI]
    convert rfl

/-- Decidability-free characterization of `rhsInfectionTime` via `⨅`. -/
theorem rhsInfectionTime_eq_ite_iInf {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) (I : CascadeProcess) :
    rhsInfectionTime G x0i t d i I =
      if I ∈ x0i then 0 else ⨅ (e : G.Dart) (_ : e.snd = i), propTime t d e I := by
  classical
  rw [congrFun (congrFun (rhsInfectionTime_def G x0i t d) i) I]
  split_ifs <;> simp [Finset.inf_eq_iInf]
/-- Evaluation of `rhsInfectionTime` when `I ∈ x0i`. -/
@[simp] theorem rhsInfectionTime_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    {x0i : Finset CascadeProcess} (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) {I : CascadeProcess} (hI : I ∈ x0i) :
    rhsInfectionTime G x0i t d i I = 0 := by
  rw [rhsInfectionTime_eq_ite_iInf, ite_eq_left_iff.mpr fun h ↦ absurd hI h]
/-- Evaluation of `rhsInfectionTime` when `I ∉ x0i`. -/
@[simp] theorem rhsInfectionTime_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x0i : Finset CascadeProcess}
    (t : V → CascadeProcess → ℕ∞) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) {I : CascadeProcess} (hI : I ∉ x0i) :
    rhsInfectionTime G x0i t d i I =
      (Finset.univ.filter (fun e : G.Dart ↦ e.snd = i)).inf (fun e ↦ propTime t d e I) := by
  rw [congrFun (congrFun (rhsInfectionTime_def G x0i t d) i) I,
    ite_eq_right_iff.mpr fun hm ↦ absurd hm hI]

/-- Exact fixed-point equation relating `infectionTime` to `rhsInfectionTime`. -/
theorem infectionTime_eq_rhsInfectionTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x0 : V → Finset CascadeProcess) (d : G.Dart → CascadeProcess → Bool → TransferDuration)
    (i : V) (I : CascadeProcess) :
    infectionTime G x0 d i I = rhsInfectionTime G (x0 i) (infectionTime G x0 d) d i I := by
  rw [rhsInfectionTime_eq_ite_iInf]
  split_ifs with h0
  · exact infectionTime_eq_zero_iff.mpr h0
  · refine le_antisymm (le_iInf₂ fun e he ↦ ?_) ?_
    · rcases eq_top_or_lt_top (infectionTime G x0 d e.fst I) with htop | hlt
      · simp [propTime_apply, htop]
      · obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        have hs_iff := infectionTime_eq_coe_iff.mp hs.symm
        rw [propTime_apply, ← hs]
        split_ifs with hlt'
        · have hb : decide (I.other ∈ icState G x0 d s e.snd) = false := by
            rw [decide_eq_false_iff_not, ← infectionTime_le_coe_iff, not_le]; exact hlt'
          cases hdel : d e I false
          · have hsucc : I ∈ icState G x0 d (s + 1) i := by
              subst he
              exact mem_icState_succ_iff.mpr (Or.inr ⟨e.fst, e.adj, hs_iff, by simpa [hb]⟩)
            simpa [Nat.cast_add] using infectionTime_le_coe_iff.mpr hsucc
          · simp
        · have hb : decide (I.other ∈ icState G x0 d s e.snd) = true := by
            rw [decide_eq_true_iff, ← infectionTime_le_coe_iff]; exact not_lt.mp hlt'
          cases hdel : d e I true
          · have hsucc : I ∈ icState G x0 d (s + 1) i := by
              subst he
              exact mem_icState_succ_iff.mpr (Or.inr ⟨e.fst, e.adj, hs_iff, by simpa [hb]⟩)
            simpa [Nat.cast_add] using infectionTime_le_coe_iff.mpr hsucc
          · simp
    · rcases eq_top_or_lt_top (infectionTime G x0 d i I) with htop | hlt
      · simp [htop]
      · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne
        cases n with
        | zero => exact absurd (infectionTime_eq_zero_iff.mp hn.symm) h0
        | succ s =>
          obtain ⟨hmem, hprev⟩ := infectionTime_eq_coe_iff.mp hn.symm
          rcases mem_icState_succ_iff.mp hmem with hs_mem | ⟨k, hki, hk_new, hdel⟩
          · exact absurd hs_mem (hprev s (Nat.lt_succ_self s))
          · let e : G.Dart := ⟨(k, i), hki⟩
            have hk_time : infectionTime G x0 d e.fst I = (s : ℕ∞) :=
              infectionTime_eq_coe_iff.mpr hk_new
            refine iInf₂_le_of_le e rfl ?_
            rw [← hn, Nat.cast_add, Nat.cast_one, propTime_apply, hk_time]
            split_ifs with hlt'
            · have hb : decide (I.other ∈ icState G x0 d s i) = false := by
                rw [decide_eq_false_iff_not, ← infectionTime_le_coe_iff, not_le]; exact hlt'
              rw [hb] at hdel; simp [e, hdel]
            · have hb : decide (I.other ∈ icState G x0 d s i) = true := by
                rw [decide_eq_true_iff, ← infectionTime_le_coe_iff]; exact not_lt.mp hlt'
              rw [hb] at hdel; simp [e, hdel]

/-- Single-node infection-time consistency kernel `f_{T_i}`. -/
noncomputable def fTiKernel {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ti : CascadeProcess → ℕ∞) (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) : ℝ :=
  ∏ I : CascadeProcess, if ti I = rhsInfectionTime G x0i t d i I then 1 else 0
/-- Unapplied definitional equality for `fTiKernel`. -/
theorem fTiKernel_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fTiKernel G = fun ti x0i t d i ↦
      ∏ I : CascadeProcess, if ti I = rhsInfectionTime G x0i t d i I then 1 else 0 := by rfl
/-- Evaluation of `fTiKernel`. -/
@[simp] theorem fTiKernel_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ti : CascadeProcess → ℕ∞) (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) :
    fTiKernel G ti x0i t d i =
      ∏ I : CascadeProcess, if ti I = rhsInfectionTime G x0i t d i I then 1 else 0 := by rfl
/-- Nonnegativity of `gammaPerf`. -/
theorem gammaPerf_nonneg (w : ℕ) (ti : CascadeProcess → ℕ∞) (xi : Finset CascadeProcess) :
    0 ≤ gammaPerf w ti xi := by
  rw [gammaPerf_eq_ite]; split_ifs <;> norm_num
/-- Nonnegativity of `fTiKernel`. -/
theorem fTiKernel_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ti : CascadeProcess → ℕ∞) (x0i : Finset CascadeProcess) (t : V → CascadeProcess → ℕ∞)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) (i : V) :
    0 ≤ fTiKernel G ti x0i t d i := by
  rw [fTiKernel_apply]; refine Finset.prod_nonneg fun _ _ ↦ ?_; split_ifs <;> norm_num

/-! ### 3. Observation Model, Truncated Geometric Prior, and Probability Space -/

/-- Factorized noisy observation snapshot kernel `f_{X̃ | X}(x̃ | x)`. -/
def obsSnapshotKernel {V : Type*} [Fintype V]
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde x : V → Finset CascadeProcess) : ℝ :=
  ∏ i : V, fObs i (xTilde i) (x i)
/-- Unapplied definitional equality for `obsSnapshotKernel`. -/
theorem obsSnapshotKernel_def {V : Type*} [Fintype V]
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ) :
    obsSnapshotKernel fObs = fun xTilde x ↦ ∏ i : V, fObs i (xTilde i) (x i) := by rfl
/-- Evaluation of `obsSnapshotKernel`. -/
@[simp] theorem obsSnapshotKernel_apply {V : Type*} [Fintype V]
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (xTilde x : V → Finset CascadeProcess) :
    obsSnapshotKernel fObs xTilde x = ∏ i : V, fObs i (xTilde i) (x i) := by rfl
/-- Nonnegativity of `obsSnapshotKernel` when single-node observation kernels are nonnegative. -/
theorem obsSnapshotKernel_nonneg {V : Type*} [Fintype V]
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (xTilde x : V → Finset CascadeProcess) :
    0 ≤ obsSnapshotKernel fObs xTilde x := by
  rw [obsSnapshotKernel_apply]; exact Finset.prod_nonneg fun i _ ↦ hfObs i (xTilde i) (x i)

/-- Single-node noisy observation consistency kernel `γ_i(w, t_i; x̃_i)`. -/
noncomputable def gammaObs {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (i : V) (w : ℕ) (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) : ℝ :=
  ∑ xi : Finset CascadeProcess, fObs i xTilde_i xi * gammaPerf w ti xi
/-- Unapplied definitional equality for `gammaObs`. -/
theorem gammaObs_def {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ) :
    gammaObs fObs = fun i w ti xTilde_i ↦
      ∑ xi : Finset CascadeProcess, fObs i xTilde_i xi * gammaPerf w ti xi := by rfl
/-- Sum-over-states formula for `gammaObs`. -/
theorem gammaObs_sum_eq {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (i : V) (w : ℕ) (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) :
    gammaObs fObs i w ti xTilde_i =
      ∑ xi : Finset CascadeProcess, fObs i xTilde_i xi * gammaPerf w ti xi := by rfl

/-- `gammaObs` collapses to evaluating `fObs` at `stateFromTimes ti w`. -/
@[simp] theorem gammaObs_eq {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (i : V) (w : ℕ) (ti : CascadeProcess → ℕ∞) (xTilde_i : Finset CascadeProcess) :
    gammaObs fObs i w ti xTilde_i = fObs i xTilde_i (stateFromTimes ti w) := by
  simp [gammaObs_sum_eq]
/-- Stabilization of `gammaObs` for `w ≥ N` when finite infection times are at most `N`. -/
theorem gammaObs_eq_of_ge {V : Type*}
    (fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ)
    (i : V) {N w : ℕ} (hw : N ≤ w) {ti : CascadeProcess → ℕ∞}
    (hti : ∀ I, ti I ≤ (N : ℕ∞) ∨ ti I = ⊤) (xTilde_i : Finset CascadeProcess) :
    gammaObs fObs i w ti xTilde_i = gammaObs fObs i N ti xTilde_i := by
  simp [stateFromTimes_eq_of_ge hw hti]
/-- Nonnegativity of `gammaObs` when single-node observation kernels are nonnegative. -/
theorem gammaObs_nonneg {V : Type*}
    {fObs : V → Finset CascadeProcess → Finset CascadeProcess → ℝ}
    (hfObs : ∀ i x y, 0 ≤ fObs i x y) (i : V) (w : ℕ) (ti : CascadeProcess → ℕ∞)
    (xTilde_i : Finset CascadeProcess) :
    0 ≤ gammaObs fObs i w ti xTilde_i := by
  rw [gammaObs_eq]; exact hfObs i xTilde_i (stateFromTimes ti w)

/-- Truncated geometric distribution `f_W(w)` on `{w : ℕ | wMin ≤ w ∧ (w : ℕ∞) ≤ wMax}`. -/
noncomputable def truncGeomDist (α : ℝ) (wMin : ℕ) (wMax : ℕ∞) (w : ℕ) : ℝ :=
  if wMin ≤ w ∧ (w : ℕ∞) ≤ wMax then
    α * (1 - α) ^ w /
      ((1 - α) ^ wMin - match wMax with | (m : ℕ) => (1 - α) ^ (m + 1) | ⊤ => 0)
  else 0
/-- Unapplied definitional equality for `truncGeomDist`. -/
theorem truncGeomDist_def (α : ℝ) (wMin : ℕ) (wMax : ℕ∞) :
    truncGeomDist α wMin wMax = fun w ↦
      if wMin ≤ w ∧ (w : ℕ∞) ≤ wMax then
        α * (1 - α) ^ w /
          ((1 - α) ^ wMin - match wMax with | (m : ℕ) => (1 - α) ^ (m + 1) | ⊤ => 0)
      else 0 := by rfl
/-- Evaluation of `truncGeomDist`. -/
theorem truncGeomDist_apply (α : ℝ) (wMin : ℕ) (wMax : ℕ∞) (w : ℕ) :
    truncGeomDist α wMin wMax w =
      if wMin ≤ w ∧ (w : ℕ∞) ≤ wMax then
        α * (1 - α) ^ w /
          ((1 - α) ^ wMin - match wMax with | (m : ℕ) => (1 - α) ^ (m + 1) | ⊤ => 0)
      else 0 := by rfl

/-- `truncGeomDist` vanishes strictly below `wMin`. -/
@[simp] theorem truncGeomDist_of_lt_wMin (α : ℝ) {wMin : ℕ} (wMax : ℕ∞) {w : ℕ} (hw : w < wMin) :
    truncGeomDist α wMin wMax w = 0 := by
  rw [truncGeomDist_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hw)

/-- `truncGeomDist` vanishes strictly above `wMax`. -/
@[simp] theorem truncGeomDist_of_wMax_lt (α : ℝ) (wMin : ℕ) {wMax : ℕ∞} {w : ℕ}
    (hw : wMax < (w : ℕ∞)) : truncGeomDist α wMin wMax w = 0 := by
  rw [truncGeomDist_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le.mpr hw)

/-- Telescoping finite geometric sum for `α * (1 - α) ^ w` over `Finset.Icc wMin m`. -/
theorem sum_Icc_geom_sub (α : ℝ) {wMin m : ℕ} (hm : wMin ≤ m) :
    ∑ w ∈ Finset.Icc wMin m, α * (1 - α) ^ w = (1 - α) ^ wMin - (1 - α) ^ (m + 1) := by
  have hIcc : Finset.Icc wMin m = Finset.Ico wMin (m + 1) := by ext w; simp
  have h := geom_sum_Ico_mul_neg (1 - α) (Nat.le_succ_of_le hm)
  rw [hIcc, ← Finset.mul_sum, mul_comm]
  rwa [sub_sub_cancel] at h

private noncomputable def truncGeomDenom (α : ℝ) (wMin : ℕ) (wMax : ℕ∞) : ℝ :=
  (1 - α) ^ wMin - match wMax with | (m : ℕ) => (1 - α) ^ (m + 1) | ⊤ => 0

private theorem truncGeomDenom_pos {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) :
    0 < truncGeomDenom α wMin wMax := by
  have hsub0 : 0 < 1 - α := sub_pos.mpr hα1
  have hsub1 : 1 - α < 1 := sub_lt_self 1 hα0
  rcases eq_top_or_lt_top wMax with rfl | hlt
  · change 0 < (1 - α) ^ wMin - 0
    rw [sub_zero]; exact pow_pos hsub0 wMin
  · obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    subst hm_eq
    change 0 < (1 - α) ^ wMin - (1 - α) ^ (m + 1)
    have hm : wMin ≤ m := Nat.cast_le.mp hw
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hsub0 hsub1 (Nat.lt_succ_of_le hm))

/-- `truncGeomDist` is strictly positive precisely on `[wMin, wMax]`. -/
theorem truncGeomDist_pos_iff {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) {w : ℕ} :
    0 < truncGeomDist α wMin wMax w ↔ wMin ≤ w ∧ (w : ℕ∞) ≤ wMax := by
  rw [truncGeomDist_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h,
      fun _ ↦ div_pos (mul_pos hα0 (pow_pos (sub_pos.mpr hα1) w)) (truncGeomDenom_pos hα0 hα1 hw)⟩
  · simp [h]

/-- Nonnegativity of `truncGeomDist` when `α ∈ (0, 1)` and `wMin ≤ wMax`. -/
theorem truncGeomDist_nonneg {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) (w : ℕ) :
    0 ≤ truncGeomDist α wMin wMax w := by
  by_cases h : wMin ≤ w ∧ (w : ℕ∞) ≤ wMax
  · exact ((truncGeomDist_pos_iff hα0 hα1 hw).mpr h).le
  · rw [truncGeomDist_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc h]

/-- `truncGeomDist` vanishes precisely outside `[wMin, wMax]`. -/
theorem truncGeomDist_eq_zero_iff {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) {w : ℕ} :
    truncGeomDist α wMin wMax w = 0 ↔ ¬ (wMin ≤ w ∧ (w : ℕ∞) ≤ wMax) := by
  refine ⟨fun hz hc ↦ ((truncGeomDist_pos_iff hα0 hα1 hw).mpr hc).ne' hz, fun hnc ↦ ?_⟩
  rw [truncGeomDist_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc hnc]

/-- `truncGeomDist` sums to `1` over `ℕ` for both finite and infinite `wMax`. -/
theorem hasSum_truncGeomDist {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) :
    HasSum (truncGeomDist α wMin wMax) 1 := by
  have hZ : 0 < truncGeomDenom α wMin wMax := truncGeomDenom_pos hα0 hα1 hw
  rcases eq_top_or_lt_top wMax with rfl | hlt
  · rw [← hasSum_nat_add_iff' wMin]
    have hrange : ∑ i ∈ Finset.range wMin, truncGeomDist α wMin ⊤ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ truncGeomDist_of_lt_wMin α ⊤ (Finset.mem_range.mp hi)
    rw [hrange, sub_zero]
    have hpow_ne : (1 - α) ^ wMin ≠ 0 := (pow_pos (sub_pos.mpr hα1) wMin).ne'
    have hfun : (fun n ↦ truncGeomDist α wMin ⊤ (n + wMin)) = fun n ↦ α * (1 - α) ^ n := by
      ext n
      have hcond : wMin ≤ n + wMin ∧ ((n + wMin : ℕ) : ℕ∞) ≤ ⊤ := ⟨Nat.le_add_left _ _, le_top⟩
      rw [truncGeomDist_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
      change α * (1 - α) ^ (n + wMin) / ((1 - α) ^ wMin - 0) = α * (1 - α) ^ n
      rw [sub_zero, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hpow_ne]
    rw [hfun]
    have hgeom :=
      (hasSum_geometric_of_lt_one (sub_nonneg.mpr hα1.le) (sub_lt_self 1 hα0)).mul_left α
    rwa [sub_sub_cancel, mul_inv_cancel₀ hα0.ne'] at hgeom
  · obtain ⟨m, hm_eq⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    subst hm_eq
    have hm : wMin ≤ m := Nat.cast_le.mp hw
    have hvanish : ∀ w ∉ Finset.Icc wMin m, truncGeomDist α wMin (m : ℕ) w = 0 := by
      intro w hnot
      rw [Finset.mem_Icc] at hnot
      rw [truncGeomDist_apply]
      exact ite_eq_right_iff.mpr fun hc ↦ (hnot ⟨hc.1, Nat.cast_le.mp hc.2⟩).elim
    have hsum : ∑ w ∈ Finset.Icc wMin m, truncGeomDist α wMin (m : ℕ) w = 1 := by
      have hcongr : ∑ w ∈ Finset.Icc wMin m, truncGeomDist α wMin (m : ℕ) w =
          ∑ w ∈ Finset.Icc wMin m,
            α * (1 - α) ^ w / ((1 - α) ^ wMin - (1 - α) ^ (m + 1)) := by
        refine Finset.sum_congr rfl fun w hw_mem ↦ ?_
        rw [Finset.mem_Icc] at hw_mem
        have hcond : wMin ≤ w ∧ (w : ℕ∞) ≤ (m : ℕ) := ⟨hw_mem.1, Nat.cast_le.mpr hw_mem.2⟩
        rw [truncGeomDist_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
      have hZ_eq : (1 - α) ^ wMin - (1 - α) ^ (m + 1) = truncGeomDenom α wMin (m : ℕ) := rfl
      rw [hcongr, ← Finset.sum_div, sum_Icc_geom_sub α hm, hZ_eq, div_self hZ.ne']
    rw [← hsum]
    exact hasSum_sum_of_ne_finset_zero hvanish

private theorem hasSum_ennreal_truncGeomDist {α : ℝ} {wMin : ℕ} {wMax : ℕ∞}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) :
    HasSum (fun w ↦ ENNReal.ofReal (truncGeomDist α wMin wMax w)) 1 := by
  have hnn : HasSum (fun w ↦ Real.toNNReal (truncGeomDist α wMin wMax w)) 1 := by
    rw [← NNReal.hasSum_coe]
    simpa [Real.coe_toNNReal _ (truncGeomDist_nonneg hα0 hα1 hw _)] using
      hasSum_truncGeomDist hα0 hα1 hw
  simpa [ENNReal.ofReal] using ENNReal.hasSum_coe.mpr hnn

/-- Truncated geometric `PMF` on `ℕ` for the unknown observation time `W`. -/
noncomputable def truncGeomPMF (α : ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) : PMF ℕ :=
  ⟨fun w ↦ ENNReal.ofReal (truncGeomDist α wMin wMax w),
    hasSum_ennreal_truncGeomDist hα0 hα1 hw⟩

/-- Evaluation of `truncGeomPMF` in `ℝ≥0∞`. -/
@[simp] theorem truncGeomPMF_apply (α : ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) (w : ℕ) :
    truncGeomPMF α wMin wMax hα0 hα1 hw w =
      ENNReal.ofReal (truncGeomDist α wMin wMax w) := by rfl

/-- Real-valued evaluation of `truncGeomPMF` recovering `truncGeomDist`. -/
theorem toReal_truncGeomPMF_apply (α : ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) (w : ℕ) :
    (truncGeomPMF α wMin wMax hα0 hα1 hw w).toReal = truncGeomDist α wMin wMax w := by
  rw [truncGeomPMF_apply, ENNReal.toReal_ofReal (truncGeomDist_nonneg hα0 hα1 hw w)]

/-- Support of `truncGeomPMF` equals `{w : ℕ | wMin ≤ w ∧ (w : ℕ∞) ≤ wMax}`. -/
theorem support_truncGeomPMF (α : ℝ) (wMin : ℕ) (wMax : ℕ∞)
    (hα0 : 0 < α) (hα1 : α < 1) (hw : (wMin : ℕ∞) ≤ wMax) :
    (truncGeomPMF α wMin wMax hα0 hα1 hw).support =
      {w : ℕ | wMin ≤ w ∧ (w : ℕ∞) ≤ wMax} := by
  ext w
  simp [PMF.mem_support_iff, ENNReal.ofReal_eq_zero, not_le,
    truncGeomDist_pos_iff hα0 hα1 hw]

/-- Sample outcome `(X^(0), W, D, X̃^(W))` of the interacting IC diffusion model. -/
@[ext]
structure DiffusionSample (V : Type*) (G : SimpleGraph V) where
  /-- Initial network state `X^(0)`. -/
  init : V → Finset CascadeProcess
  /-- Unknown snapshot observation time `W`. -/
  obsTime : ℕ
  /-- Realized activation durations `D` across all directed edges. -/
  delays : G.Dart → CascadeProcess → Bool → TransferDuration
  /-- Observed noisy network state `X̃^(W)`. -/
  snapshot : V → Finset CascadeProcess
/-- Discrete measurable space on `DiffusionSample V G`. -/
instance instMeasurableSpaceDiffusionSample {V : Type*} {G : SimpleGraph V} :
    MeasurableSpace (DiffusionSample V G) := ⊤
/-- Singleton measurability on `DiffusionSample V G`. -/
instance instMeasurableSingletonClassDiffusionSample {V : Type*} {G : SimpleGraph V} :
    MeasurableSingletonClass (DiffusionSample V G) := ⟨fun _ ↦ trivial⟩
/-- Countability of `DiffusionSample V G` when `V` is finite. -/
instance instCountableDiffusionSample {V : Type*} [Finite V] {G : SimpleGraph V} :
    Countable (DiffusionSample V G) := by
  have : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine Function.Injective.countable
    (f := fun ω : DiffusionSample V G ↦ (ω.init, ω.obsTime, ω.delays, ω.snapshot)) ?_
  intro a b h; cases a; cases b; simpa using h

/-- Joint probability mass function of the edge activation variables `D`. -/
noncomputable def activationPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1) :
    PMF (G.Dart → CascadeProcess → Bool → TransferDuration) := by
  classical exact (isProbDist_fullActivationKernel G lam hlam).toPMF
/-- Evaluation of `activationPMF` in `ℝ≥0∞`. -/
@[simp] theorem activationPMF_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    activationPMF G lam hlam d = ENNReal.ofReal (fullActivationKernel lam d) := by
  unfold activationPMF; classical
  convert IsProbDist.toPMF_apply (isProbDist_fullActivationKernel G lam hlam) d
/-- Real-valued evaluation of `activationPMF`. -/
theorem toReal_activationPMF_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (d : G.Dart → CascadeProcess → Bool → TransferDuration) :
    (activationPMF G lam hlam d).toReal = fullActivationKernel lam d := by
  classical
  rw [activationPMF_apply, ENNReal.toReal_ofReal]
  exact (isProbDist_fullActivationKernel G lam hlam).nonneg d

/-- Factorized noisy snapshot `PMF` given true network state `x`. -/
noncomputable def obsSnapshotPMF {V : Type*} [Fintype V]
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x : V → Finset CascadeProcess) : PMF (V → Finset CascadeProcess) := by
  classical
  refine PMF.ofFintype (fun xTilde ↦ ∏ i : V, P_obs i (x i) (xTilde i)) ?_
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← tsum_fintype (L := .unconditional _)]; exact (P_obs i (x i)).tsum_coe
/-- Evaluation of `obsSnapshotPMF` at a candidate snapshot `xTilde`. -/
@[simp] theorem obsSnapshotPMF_apply {V : Type*} [Fintype V]
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x xTilde : V → Finset CascadeProcess) :
    obsSnapshotPMF P_obs x xTilde = ∏ i : V, P_obs i (x i) (xTilde i) := by
  unfold obsSnapshotPMF; simp only [PMF.ofFintype_apply]
/-- Real-valued evaluation of `obsSnapshotPMF` via `obsSnapshotKernel`. -/
theorem toReal_obsSnapshotPMF_apply {V : Type*} [Fintype V]
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (x xTilde : V → Finset CascadeProcess) :
    (obsSnapshotPMF P_obs x xTilde).toReal =
      obsSnapshotKernel (fun i xTilde_i xi ↦ (P_obs i xi xTilde_i).toReal) xTilde x := by
  rw [obsSnapshotPMF_apply, obsSnapshotKernel_apply, ENNReal.toReal_prod]

/-- Factorized node-independent initial-state prior `∏_{i ∈ V} f_{X_i^(0)}(x_i^(0))`. -/
def factorizedInitPrior {V : Type*} [Fintype V]
    (fX0_node : V → Finset CascadeProcess → ℝ) (x0 : V → Finset CascadeProcess) : ℝ :=
  ∏ i : V, fX0_node i (x0 i)
/-- Unapplied definitional equality for `factorizedInitPrior`. -/
theorem factorizedInitPrior_def {V : Type*} [Fintype V]
    (fX0_node : V → Finset CascadeProcess → ℝ) :
    factorizedInitPrior fX0_node = fun x0 ↦ ∏ i : V, fX0_node i (x0 i) := by rfl
/-- Evaluation of `factorizedInitPrior`. -/
@[simp] theorem factorizedInitPrior_apply {V : Type*} [Fintype V]
    (fX0_node : V → Finset CascadeProcess → ℝ) (x0 : V → Finset CascadeProcess) :
    factorizedInitPrior fX0_node x0 = ∏ i : V, fX0_node i (x0 i) := by rfl
/-- Nonnegativity of `factorizedInitPrior` when single-node priors are nonnegative. -/
theorem factorizedInitPrior_nonneg {V : Type*} [Fintype V]
    {fX0_node : V → Finset CascadeProcess → ℝ} (hfX0 : ∀ i x0i, 0 ≤ fX0_node i x0i)
    (x0 : V → Finset CascadeProcess) :
    0 ≤ factorizedInitPrior fX0_node x0 := by
  rw [factorizedInitPrior_apply]; exact Finset.prod_nonneg fun i _ ↦ hfX0 i (x0 i)

/-- Joint `PMF` on `DiffusionSample V G` induced by `P_X0`, `P_W`, `lam`, and `P_obs`. -/
noncomputable def diffusionPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    PMF (DiffusionSample V G) :=
  P_X0.bind fun x0 ↦ P_W.bind fun w ↦ (activationPMF G lam hlam).bind fun d ↦
    (obsSnapshotPMF P_obs (icState G x0 d w)).map fun xTilde ↦ ⟨x0, w, d, xTilde⟩
/-- Unapplied definitional equality for `diffusionPMF`. -/
theorem diffusionPMF_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    diffusionPMF G P_X0 P_W lam hlam P_obs =
      P_X0.bind fun x0 ↦ P_W.bind fun w ↦ (activationPMF G lam hlam).bind fun d ↦
        (obsSnapshotPMF P_obs (icState G x0 d w)).map fun xTilde ↦ ⟨x0, w, d, xTilde⟩ := by rfl

/-- Exact four-factor product evaluation of `diffusionPMF` at any sample point `ω`. -/
@[simp] theorem diffusionPMF_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (ω : DiffusionSample V G) :
    diffusionPMF G P_X0 P_W lam hlam P_obs ω =
      P_X0 ω.init * P_W ω.obsTime * activationPMF G lam hlam ω.delays *
        obsSnapshotPMF P_obs (icState G ω.init ω.delays ω.obsTime) ω.snapshot := by
  classical
  rw [diffusionPMF_def, PMF.bind_apply, tsum_eq_single ω.init]
  · rw [PMF.bind_apply, tsum_eq_single ω.obsTime]
    · rw [PMF.bind_apply, tsum_eq_single ω.delays]
      · rw [PMF.map_apply, tsum_eq_single ω.snapshot]
        · simp [mul_assoc]
        · exact fun _ hx ↦
            ite_eq_right_iff.mpr fun h ↦ absurd (congrArg DiffusionSample.snapshot h).symm hx
      · intro d hd; rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        exact fun _ ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (congrArg DiffusionSample.delays h).symm hd
    · intro w hw; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro d; rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      exact fun _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (congrArg DiffusionSample.obsTime h).symm hw
  · intro x0 hx0; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro w; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro d; rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    exact fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (congrArg DiffusionSample.init h).symm hx0

/-- Real-valued four-factor product evaluation of `diffusionPMF` at any sample point `ω`. -/
theorem toReal_diffusionPMF_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (ω : DiffusionSample V G) :
    (diffusionPMF G P_X0 P_W lam hlam P_obs ω).toReal =
      (P_X0 ω.init).toReal * (P_W ω.obsTime).toReal * fullActivationKernel lam ω.delays *
        obsSnapshotKernel (fun i xTilde_i xi ↦ (P_obs i xi xTilde_i).toReal)
          ω.snapshot (icState G ω.init ω.delays ω.obsTime) := by
  rw [diffusionPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    toReal_activationPMF_apply, toReal_obsSnapshotPMF_apply]

/-- The real-valued point masses of `diffusionPMF` sum to `1`. -/
theorem hasSum_toReal_diffusionPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    HasSum (fun ω ↦ (diffusionPMF G P_X0 P_W lam hlam P_obs ω).toReal) 1 := by
  let p := diffusionPMF G P_X0 P_W lam hlam P_obs
  have h := ENNReal.hasSum_toReal p.tsum_coe_ne_top
  rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at h

/-- Summability of the real-valued point masses of `diffusionPMF`. -/
theorem summable_toReal_diffusionPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    Summable (fun ω ↦ (diffusionPMF G P_X0 P_W lam hlam P_obs ω).toReal) :=
  (hasSum_toReal_diffusionPMF G P_X0 P_W lam hlam P_obs).summable

/-- Probability measure `ℙ` on `DiffusionSample V G` induced by `diffusionPMF`. -/
noncomputable def diffusionMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    Measure (DiffusionSample V G) :=
  (diffusionPMF G P_X0 P_W lam hlam P_obs).toMeasure
/-- Unapplied definitional equality for `diffusionMeasure`. -/
theorem diffusionMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs =
      (diffusionPMF G P_X0 P_W lam hlam P_obs).toMeasure := by rfl

/-- `diffusionMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDiffusionMeasure {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess)) :
    IsProbabilityMeasure (diffusionMeasure G P_X0 P_W lam hlam P_obs) := by
  rw [diffusionMeasure_def]; infer_instance
/-- Evaluation of `diffusionMeasure` on any event `s`. -/
theorem diffusionMeasure_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (s : Set (DiffusionSample V G)) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs s =
      ∑' ω, s.indicator (diffusionPMF G P_X0 P_W lam hlam P_obs) ω :=
  PMF.toMeasure_apply _ trivial
/-- Singleton evaluation of `diffusionMeasure` recovers `diffusionPMF`. -/
@[simp] theorem diffusionMeasure_singleton {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (ω : DiffusionSample V G) :
    diffusionMeasure G P_X0 P_W lam hlam P_obs {ω} =
      diffusionPMF G P_X0 P_W lam hlam P_obs ω :=
  PMF.toMeasure_apply_singleton _ ω trivial
/-- Real-valued probability of an event `s` under `diffusionMeasure`. -/
theorem toReal_diffusionMeasure_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P_X0 : PMF (V → Finset CascadeProcess)) (P_W : PMF ℕ)
    (lam : G.Dart → CascadeProcess → Bool → ℝ) (hlam : ∀ e I b, lam e I b ∈ Set.Icc 0 1)
    (P_obs : V → Finset CascadeProcess → PMF (Finset CascadeProcess))
    (s : Set (DiffusionSample V G)) :
    (diffusionMeasure G P_X0 P_W lam hlam P_obs s).toReal =
      ∑' ω, s.indicator (fun ω ↦ (diffusionPMF G P_X0 P_W lam hlam P_obs ω).toReal) ω := by
  let p := diffusionPMF G P_X0 P_W lam hlam P_obs
  rw [diffusionMeasure_apply, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun ω ↦ ?_
    by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]
  · intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]; exact PMF.apply_ne_top _ ω
    · rw [Set.indicator_of_notMem hω]; exact ENNReal.zero_ne_top

/-- Observation event `𝒪_n = {X̃^(W) = x̃}`. -/
def obsEvent {V : Type*} {G : SimpleGraph V}
    (xTilde : V → Finset CascadeProcess) : Set (DiffusionSample V G) := {ω | ω.snapshot = xTilde}
/-- Unapplied definitional equality for `obsEvent`. -/
theorem obsEvent_def {V : Type*} {G : SimpleGraph V} (xTilde : V → Finset CascadeProcess) :
    obsEvent (G := G) xTilde = {ω | ω.snapshot = xTilde} := by rfl
/-- Membership in `obsEvent xTilde`. -/
@[simp] theorem mem_obsEvent_iff {V : Type*} {G : SimpleGraph V}
    {xTilde : V → Finset CascadeProcess} {ω : DiffusionSample V G} :
    ω ∈ obsEvent xTilde ↔ ω.snapshot = xTilde := Iff.rfl

end

end Papers.arxiv_2310_19138

