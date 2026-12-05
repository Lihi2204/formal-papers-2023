module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Multiset.Basic
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distributed Network Communication Models

This module formalizes the four synchronous distributed network models of Section 1.1 of
Peter Davies, *"Optimal Message-Passing with Noisy Beeps"* (`arXiv:2303.15346`):

* **Noiseless Beeping Model** (`BeepingProtocol`, `runNoiselessBeeping`, `main.tex:56, 121`)
* **Noisy Beeping Model** (`runNoisyBeeping`, `main.tex:59, 294`)
* **Broadcast CONGEST Model** (`BroadcastCongestProtocol`, `runBroadcastCongest`, `main.tex:65`)
* **CONGEST Model** (`CongestProtocol`, `runCongest`, `main.tex:68`)

It also proves the general bipartite transcript bottleneck theorem
(`exists_hard_instance_prob_le_two_pow_div`) used in both Section 5 (`LowerBounds.lean`) and
Section 6 (`MaximalMatching.lean`), holding uniformly for both the noiseless (`ε = 0`) and noisy
(`ε ∈ (0, 1/2)`) beeping models.

## Main definitions

* `BeepingProtocol`, `execBeepingWithNoise`, `runNoiselessBeeping`, `runNoisyBeeping`.
* `BroadcastCongestProtocol`, `execBroadcastCongest`, `runBroadcastCongest`.
* `CongestProtocol`, `execCongest`, `runCongest`.

## Main results

* `runNoisyBeeping_zero`: setting `ε = 0` recovers the noiseless beeping model.
* `execBeepingWithNoise_eq_execRightFromTranscript`: in any graph where every node in `R` has
  exact neighborhood `L`, the outputs of `R` depend on `L` solely through the `T`-bit transcript
  of whether some node in `L` beeped in each round.
* `exists_hard_instance_prob_le_two_pow_div`: general Yao/transcript lower bound showing that any
  `T`-round (noiseless or noisy) beeping protocol succeeds on some instance in an injective family
  of size `M` with probability at most `2^T / M`.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-! ### Beeping Models (Noiseless and Noisy) -/

/-- A synchronous distributed protocol in the (noiseless or noisy) beeping model on vertex set `V`
with per-node inputs `Input v` and outputs `Output v` (`main.tex:56-60`). -/
structure BeepingProtocol (V : Type*) (Input Output : V → Type*) where
  /-- Local state space of node `v`. -/
  State : V → Type*
  /-- Local randomness space of node `v`. -/
  Rand : V → Type*
  /-- Each node's local randomness space is finite. -/
  [randFintype : ∀ v, Fintype (Rand v)]
  /-- Each node's local randomness space is nonempty. -/
  [randNonempty : ∀ v, Nonempty (Rand v)]
  /-- Number of synchronous communication rounds. -/
  rounds : ℕ
  /-- Initial local state of node `v` determined by its input and local randomness. -/
  init : ∀ v, Input v → Rand v → State v
  /-- Action of node `v` in round `t`: `true` = beep, `false` = listen. -/
  action : ∀ v, Fin rounds → State v → Bool
  /-- State update of node `v` in round `t` given the bit received (`true` = beep). -/
  transition : ∀ v, Fin rounds → State v → Bool → State v
  /-- Final output extracted from node `v`'s state after `rounds` rounds. -/
  output : ∀ v, State v → Output v

instance instFintypeBeepingProtocolRand {V : Type*} {Input Output : V → Type*}
    (P : BeepingProtocol V Input Output) (v : V) : Fintype (P.Rand v) :=
  P.randFintype v

instance instNonemptyBeepingProtocolRand {V : Type*} {Input Output : V → Type*}
    (P : BeepingProtocol V Input Output) (v : V) : Nonempty (P.Rand v) :=
  P.randNonempty v

/-- Noiseless carrier-sensing signal received by node `v` (`main.tex:121`): `true` iff `v` beeps
itself or at least one neighbor of `v` in `G` beeps. -/
def noiselessHeard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → Bool) (v : V) : Bool :=
  b v || decide (∃ u : V, G.Adj v u ∧ b u = true)

theorem noiselessHeard_eq_true_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → Bool) (v : V) :
    noiselessHeard G b v = true ↔ b v = true ∨ ∃ u : V, G.Adj v u ∧ b u = true := by
  simp [noiselessHeard]

/-- Noisy carrier-sensing signal received by node `v` under bit-flip vector `flip`
(`main.tex:60, 294`). -/
def noisyHeard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b flip : V → Bool) (v : V) : Bool :=
  xor (noiselessHeard G b v) (flip v)

theorem noisyHeard_eq_xor {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b flip : V → Bool) (v : V) :
    noisyHeard G b flip v = xor (noiselessHeard G b v) (flip v) := by
  rfl

/-- Single synchronous round update of a beeping protocol under noise flips `flip`. -/
def beepingStep {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) (flip : V → Bool) : ∀ v, P.State v :=
  let b : V → Bool := fun u ↦ P.action u t (st u)
  fun v ↦ P.transition v t (st v) (noisyHeard G b flip v)

theorem beepingStep_apply {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) (flip : V → Bool) (v : V) :
    beepingStep G P t st flip v =
      P.transition v t (st v) (noisyHeard G (fun u ↦ P.action u t (st u)) flip v) := by
  rfl

/-- Global state of a beeping protocol after `k ≤ P.rounds` rounds under fixed randomness `r`
and noise flips `η`. -/
def execBeepingState {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) :
    (k : ℕ) → k ≤ P.rounds → ∀ v, P.State v
  | 0, _ => fun v ↦ P.init v (inp v) (r v)
  | k + 1, hk =>
    let prev := execBeepingState G P inp r η k (Nat.le_of_succ_le hk)
    beepingStep G P ⟨k, hk⟩ prev (η ⟨k, hk⟩)

@[simp] theorem execBeepingState_zero {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) :
    execBeepingState G P inp r η 0 (Nat.zero_le _) = fun v ↦ P.init v (inp v) (r v) := by
  rfl

@[simp] theorem execBeepingState_succ {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool)
    (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    execBeepingState G P inp r η (k + 1) hk =
      beepingStep G P ⟨k, hk⟩ (execBeepingState G P inp r η k (Nat.le_of_succ_le hk))
        (η ⟨k, hk⟩) := by
  rfl

/-- Deterministic output vector of a beeping protocol given local randomness `r` and noise `η`. -/
def execBeepingWithNoise {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) :
    ∀ v, Output v :=
  fun v ↦ P.output v (execBeepingState G P inp r η P.rounds le_rfl v)

theorem execBeepingWithNoise_apply {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) (v : V) :
    execBeepingWithNoise G P inp r η v =
      P.output v (execBeepingState G P inp r η P.rounds le_rfl v) := by
  rfl

/-- Deterministic output vector in the noiseless beeping model given local randomness `r`. -/
def execNoiselessBeeping {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) : ∀ v, Output v :=
  execBeepingWithNoise G P inp r (fun _ _ ↦ false)

/-- Independent noise distribution across `rounds` rounds and vertices `V` with flip rate `ε`. -/
noncomputable def beepingNoisePMF (V : Type*) [Fintype V] (rounds : ℕ) (ε : I) :
    PMF (Fin rounds → V → Bool) :=
  Cslib.Probability.PMF.pi fun _ : Fin rounds ↦ Cslib.BitString.bscNoise (ι := V) ε

theorem beepingNoisePMF_apply (V : Type*) [Fintype V] (rounds : ℕ) (ε : I)
    (η : Fin rounds → V → Bool) :
    beepingNoisePMF V rounds ε η =
      ∏ t : Fin rounds, Cslib.BitString.bscNoise (ι := V) ε (η t) := by
  simp [beepingNoisePMF, Cslib.Probability.PMF.pi_apply]

/-- Output distribution of `P` in the noiseless beeping model on graph `G`. -/
noncomputable def runNoiselessBeeping {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) : PMF (∀ v, Output v) :=
  let _ : DecidableEq V := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).map (execNoiselessBeeping G P inp)

/-- Output distribution of `P` in the noisy beeping model with flip probability `ε` on graph `G`. -/
noncomputable def runNoisyBeeping {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (ε : I) (inp : ∀ v, Input v) : PMF (∀ v, Output v) :=
  let _ : DecidableEq V := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).bind fun r ↦
    (beepingNoisePMF V P.rounds ε).map (execBeepingWithNoise G P inp r)

theorem runNoisyBeeping_toOuterMeasure_toReal {V : Type*} [Fintype V] [DecidableEq V]
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BeepingProtocol V Input Output) (ε : I) (inp : ∀ v, Input v)
    (S : Set (∀ v, Output v)) :
    ((runNoisyBeeping G P ε inp).toOuterMeasure S).toReal =
      ∑ r : ∀ v, P.Rand v,
        ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)) r).toReal *
          ((beepingNoisePMF V P.rounds ε).toOuterMeasure
            {η | execBeepingWithNoise G P inp r η ∈ S}).toReal := by
  rw [runNoisyBeeping, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun r _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
  congr 2
  simp [Cslib.Probability.PMF.uniformOfFintype_apply]

/-- Noise distribution at flip probability `0` concentrates on the all-`false` vector. -/
theorem beepingNoisePMF_zero (V : Type*) [Fintype V] (rounds : ℕ) :
    beepingNoisePMF V rounds 0 = PMF.pure (fun _ _ ↦ false) := by
  ext η
  simp only [beepingNoisePMF, Cslib.Probability.PMF.pi_apply, Cslib.BitString.bscNoise_eq_pi,
    PMF.pure_apply]
  by_cases hη : η = fun _ _ ↦ false
  · subst hη
    simp [Cslib.Probability.PMF.coin_apply]
  · rw [ite_eq_right (fun h ↦ hη h)]
    have hex : ∃ t v, η t v = true := by
      by_contra h
      push Not at h
      apply hη
      funext t v
      cases htv : η t v
      · rfl
      · exact absurd htv (h t v)
    obtain ⟨t, v, htv⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    simp [htv, Cslib.Probability.PMF.coin_apply]

/-- At `ε = 0`, the noisy beeping model coincides identically with the noiseless beeping model. -/
theorem runNoisyBeeping_zero {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (inp : ∀ v, Input v) :
    runNoisyBeeping G P 0 inp = runNoiselessBeeping G P inp := by
  simp only [runNoisyBeeping, runNoiselessBeeping, beepingNoisePMF_zero, PMF.map, PMF.pure_bind]
  rfl

/-! ### Bipartite Transcript Bottleneck Theorem -/

/-- The `T`-bit transcript of whether at least one vertex in `L` beeped in each round. -/
def leftBeepTranscript {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (L : Finset V) (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) :
    BitString P.rounds :=
  fun t ↦ decide (∃ v ∈ L, P.action v t (execBeepingState G P inp r η t.1 t.isLt.le v) = true)

/-- Standalone state evolution of vertices in `R` driven solely by their own inputs/randomness/noise
and an external `T`-bit transcript `τ`. -/
def execRightStateFromTranscript {V : Type*} {Input Output : V → Type*}
    (P : BeepingProtocol V Input Output) (R : Finset V)
    (inpR : ∀ u : R, Input u.1) (rR : ∀ u : R, P.Rand u.1)
    (ηR : Fin P.rounds → R → Bool) (τ : BitString P.rounds) :
    (k : ℕ) → k ≤ P.rounds → ∀ u : R, P.State u.1
  | 0, _ => fun u ↦ P.init u.1 (inpR u) (rR u)
  | k + 1, hk =>
    let prev := execRightStateFromTranscript P R inpR rR ηR τ k (Nat.le_of_succ_le hk)
    fun u ↦ P.transition u.1 ⟨k, hk⟩ (prev u)
      (xor (P.action u.1 ⟨k, hk⟩ (prev u) || τ ⟨k, hk⟩) (ηR ⟨k, hk⟩ u))

/-- Standalone outputs of vertices in `R` driven solely by an external `T`-bit transcript `τ`. -/
def execRightFromTranscript {V : Type*} {Input Output : V → Type*}
    (P : BeepingProtocol V Input Output) (R : Finset V)
    (inpR : ∀ u : R, Input u.1) (rR : ∀ u : R, P.Rand u.1)
    (ηR : Fin P.rounds → R → Bool) (τ : BitString P.rounds) : ∀ u : R, Output u.1 :=
  fun u ↦ P.output u.1 (execRightStateFromTranscript P R inpR rR ηR τ P.rounds le_rfl u)

/-- If every vertex in `R` has exact neighborhood `L` in `G`, then throughout the execution of `P`
the state of every `u ∈ R` matches `execRightStateFromTranscript` driven by `leftBeepTranscript`. -/
theorem execBeepingState_eq_execRightStateFromTranscript
    {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (L R : Finset V) (hLR : ∀ u ∈ R, ∀ w : V, G.Adj u w ↔ w ∈ L)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool)
    (k : ℕ) (hk : k ≤ P.rounds) (u : R) :
    execBeepingState G P inp r η k hk u.1 =
      execRightStateFromTranscript P R (fun w ↦ inp w.1) (fun w ↦ r w.1)
        (fun t w ↦ η t w.1) (leftBeepTranscript G P L inp r η) k hk u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [execBeepingState_succ, beepingStep, execRightStateFromTranscript,
      noisyHeard, noiselessHeard, leftBeepTranscript]
    rw [ih (Nat.le_of_succ_le hk)]
    congr 3
    refine decide_eq_decide.mpr ?_
    exact exists_congr fun w ↦ and_congr_left fun _ ↦ hLR u.1 u.2 w

/-- Under the complete-bipartite neighborhood condition on `(L, R)`, the outputs of all nodes in `R`
depend on the inputs and randomness outside `R` solely through the `P.rounds`-bit transcript
`leftBeepTranscript`. -/
theorem execBeepingWithNoise_eq_execRightFromTranscript
    {V : Type*} [Fintype V] {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (L R : Finset V) (hLR : ∀ u ∈ R, ∀ w : V, G.Adj u w ↔ w ∈ L)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) (u : R) :
    execBeepingWithNoise G P inp r η u.1 =
      execRightFromTranscript P R (fun w ↦ inp w.1) (fun w ↦ r w.1)
        (fun t w ↦ η t w.1) (leftBeepTranscript G P L inp r η) u := by
  simp only [execBeepingWithNoise, execRightFromTranscript]
  rw [execBeepingState_eq_execRightStateFromTranscript G P L R hLR inp r η P.rounds le_rfl u]

/-- **General transcript counting bound**: for any fixed randomness `r` and noise `η`, if the
inputs on `R` are fixed across an index set `ι` and `target : ι → α` is injective, at most
`2 ^ P.rounds` instances `i : ι` can produce `extract (out|_R) = target i`. -/
theorem card_solved_by_right_le_two_pow
    {V ι α : Type*} [Fintype V] [Fintype ι] [DecidableEq α]
    {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (L R : Finset V) (hLR : ∀ u ∈ R, ∀ w : V, G.Adj u w ↔ w ∈ L)
    (inp : ι → ∀ v, Input v) (inpR : ∀ u : R, Input u.1)
    (hinpR : ∀ i (u : R), inp i u.1 = inpR u)
    (extract : (∀ u : R, Output u.1) → α)
    (target : ι → α) (htarget : Function.Injective target)
    (r : ∀ v, P.Rand v) (η : Fin P.rounds → V → Bool) :
    (Finset.univ.filter fun i : ι ↦
      extract (fun u : R ↦ execBeepingWithNoise G P (inp i) r η u.1) = target i).card ≤
        2 ^ P.rounds := by
  let S := Finset.univ.filter fun i : ι ↦
    extract (fun u : R ↦ execBeepingWithNoise G P (inp i) r η u.1) = target i
  let τ : ι → BitString P.rounds := fun i ↦ leftBeepTranscript G P L (inp i) r η
  have hinj : Set.InjOn τ (S : Set ι) := by
    intro i₁ hi₁ i₂ hi₂ hτ
    have h1 : extract (fun u : R ↦ execBeepingWithNoise G P (inp i₁) r η u.1) = target i₁ :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
    have h2 : extract (fun u : R ↦ execBeepingWithNoise G P (inp i₂) r η u.1) = target i₂ :=
      (Finset.mem_filter.mp (Finset.mem_coe.mp hi₂)).2
    have hout : (fun u : R ↦ execBeepingWithNoise G P (inp i₁) r η u.1) =
        (fun u : R ↦ execBeepingWithNoise G P (inp i₂) r η u.1) := by
      funext u
      rw [execBeepingWithNoise_eq_execRightFromTranscript G P L R hLR (inp i₁) r η u,
        execBeepingWithNoise_eq_execRightFromTranscript G P L R hLR (inp i₂) r η u]
      have hinpEq : (fun w : R ↦ inp i₁ w.1) = (fun w : R ↦ inp i₂ w.1) := by
        funext w
        rw [hinpR i₁ w, hinpR i₂ w]
      rw [hinpEq]
      exact congrArg (fun t ↦ execRightFromTranscript P R _ _ _ t u) hτ
    exact htarget (h1.symm.trans ((congrArg extract hout).trans h2))
  calc S.card = (S.image τ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (BitString P.rounds)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ P.rounds := by rw [Finset.card_univ, Cslib.BitString.card]

/-- **General Yao/transcript lower bound** (for both noiseless `ε = 0` and noisy `ε ∈ (0, 1/2)`
beeping models): there exists an instance `i : ι` on which `P` succeeds with probability at most
`2 ^ P.rounds / |ι|`. -/
theorem exists_hard_instance_prob_le_two_pow_div
    {V ι α : Type*} [Fintype V] [Fintype ι] [Nonempty ι]
    {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : BeepingProtocol V Input Output)
    (ε : I)
    (L R : Finset V) (hLR : ∀ u ∈ R, ∀ w : V, G.Adj u w ↔ w ∈ L)
    (inp : ι → ∀ v, Input v) (inpR : ∀ u : R, Input u.1)
    (hinpR : ∀ i (u : R), inp i u.1 = inpR u)
    (extract : (∀ u : R, Output u.1) → α)
    (target : ι → α) (htarget : Function.Injective target) :
    ∃ i : ι,
      ((runNoisyBeeping G P ε (inp i)).toOuterMeasure
        {out | extract (fun u : R ↦ out u.1) = target i}).toReal ≤
          (2 : ℝ) ^ P.rounds / (Fintype.card ι : ℝ) := by
  classical
  let μR : PMF (∀ v, P.Rand v) := Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)
  let μN : PMF (Fin P.rounds → V → Bool) := beepingNoisePMF V P.rounds ε
  have hprob : ∀ i : ι,
      ((runNoisyBeeping G P ε (inp i)).toOuterMeasure
          {out | extract (fun u : R ↦ out u.1) = target i}).toReal =
        ∑ r : ∀ v, P.Rand v, ∑ η : Fin P.rounds → V → Bool,
          (μR r).toReal * (μN η).toReal *
            if extract (fun u : R ↦ execBeepingWithNoise G P (inp i) r η u.1) = target i
            then (1 : ℝ) else 0 := by
    intro i
    rw [runNoisyBeeping, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun r _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply,
      Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_assoc]
    convert rfl
  have hsum : ∑ i : ι, ((runNoisyBeeping G P ε (inp i)).toOuterMeasure
        {out | extract (fun u : R ↦ out u.1) = target i}).toReal ≤ (2 : ℝ) ^ P.rounds := by
    simp_rw [hprob]
    rw [Finset.sum_comm]
    calc ∑ r : ∀ v, P.Rand v, ∑ i : ι, ∑ η : Fin P.rounds → V → Bool,
            (μR r).toReal * (μN η).toReal *
              (if extract (fun u : R ↦ execBeepingWithNoise G P (inp i) r η u.1) = target i
               then (1 : ℝ) else 0)
        = ∑ r : ∀ v, P.Rand v, ∑ η : Fin P.rounds → V → Bool,
            (μR r).toReal * (μN η).toReal *
              ((Finset.univ.filter fun i : ι ↦
                extract (fun u : R ↦ execBeepingWithNoise G P (inp i) r η u.1) = target i).card :
                ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_boole]
      _ ≤ ∑ r : ∀ v, P.Rand v, ∑ η : Fin P.rounds → V → Bool,
            (μR r).toReal * (μN η).toReal * (2 : ℝ) ^ P.rounds := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun η _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          exact_mod_cast card_solved_by_right_le_two_pow G P L R hLR inp inpR hinpR
            extract target htarget r η
      _ = (2 : ℝ) ^ P.rounds := by
          have hμN : ∑ η : Fin P.rounds → V → Bool, (μN η).toReal = 1 :=
            Cslib.Probability.PMF.sum_toReal μN
          have hμR : ∑ r : ∀ v, P.Rand v, (μR r).toReal = 1 :=
            Cslib.Probability.PMF.sum_toReal μR
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hμN, mul_one, hμR, one_mul]
  by_contra h
  push Not at h
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hgt : (2 : ℝ) ^ P.rounds < ∑ i : ι, ((runNoisyBeeping G P ε (inp i)).toOuterMeasure
      {out | extract (fun u : R ↦ out u.1) = target i}).toReal := by
    calc (2 : ℝ) ^ P.rounds
        = ∑ _i : ι, (2 : ℝ) ^ P.rounds / (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
      _ < ∑ i : ι, ((runNoisyBeeping G P ε (inp i)).toOuterMeasure
            {out | extract (fun u : R ↦ out u.1) = target i}).toReal :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
  linarith

/-! ### Broadcast CONGEST Model -/

/-- A synchronous distributed protocol in the `Broadcast CONGEST` model (`main.tex:65`), where each
node broadcasts a single `msgLen`-bit message to all its neighbors in every round. -/
structure BroadcastCongestProtocol (V : Type*) (msgLen : ℕ) (Input Output : V → Type*) where
  /-- Local state space of node `v`. -/
  State : V → Type*
  /-- Local randomness space of node `v`. -/
  Rand : V → Type*
  /-- Each node's local randomness space is finite. -/
  [randFintype : ∀ v, Fintype (Rand v)]
  /-- Each node's local randomness space is nonempty. -/
  [randNonempty : ∀ v, Nonempty (Rand v)]
  /-- Number of synchronous communication rounds. -/
  rounds : ℕ
  /-- Initial state of node `v` from its input and local randomness. -/
  init : ∀ v, Input v → Rand v → State v
  /-- Message broadcast by node `v` to all neighbors in round `t`. -/
  broadcast : ∀ v, Fin rounds → State v → BitString msgLen
  /-- State update of node `v` in round `t` given the multiset of messages from its neighbors. -/
  transition : ∀ v, Fin rounds → State v → Multiset (BitString msgLen) → State v
  /-- Final output extracted from node `v`'s state after `rounds` rounds. -/
  output : ∀ v, State v → Output v

instance instFintypeBroadcastCongestProtocolRand {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (P : BroadcastCongestProtocol V msgLen Input Output) (v : V) :
    Fintype (P.Rand v) :=
  P.randFintype v

instance instNonemptyBroadcastCongestProtocolRand {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (P : BroadcastCongestProtocol V msgLen Input Output) (v : V) :
    Nonempty (P.Rand v) :=
  P.randNonempty v

/-- Single synchronous round update of a `Broadcast CONGEST` protocol on graph `G`. -/
def broadcastCongestStep {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) : ∀ v, P.State v :=
  let msg : V → BitString msgLen := fun u ↦ P.broadcast u t (st u)
  fun v ↦ P.transition v t (st v) ((G.neighborFinset v).val.map msg)

theorem broadcastCongestStep_apply {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) (v : V) :
    broadcastCongestStep G P t st v =
      P.transition v t (st v) ((G.neighborFinset v).val.map fun u ↦ P.broadcast u t (st u)) := by
  rfl

/-- Global state of a `Broadcast CONGEST` protocol after `k ≤ P.rounds` rounds. -/
def execBroadcastCongestState {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    (k : ℕ) → k ≤ P.rounds → ∀ v, P.State v
  | 0, _ => fun v ↦ P.init v (inp v) (r v)
  | k + 1, hk =>
    let prev := execBroadcastCongestState G P inp r k (Nat.le_of_succ_le hk)
    broadcastCongestStep G P ⟨k, hk⟩ prev

@[simp] theorem execBroadcastCongestState_zero {V : Type*} [Fintype V] {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    execBroadcastCongestState G P inp r 0 (Nat.zero_le _) = fun v ↦ P.init v (inp v) (r v) := by
  rfl

@[simp] theorem execBroadcastCongestState_succ {V : Type*} [Fintype V] {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    execBroadcastCongestState G P inp r (k + 1) hk =
      broadcastCongestStep G P ⟨k, hk⟩
        (execBroadcastCongestState G P inp r k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Deterministic output vector of a `Broadcast CONGEST` protocol given local randomness `r`. -/
def execBroadcastCongest {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) : ∀ v, Output v :=
  fun v ↦ P.output v (execBroadcastCongestState G P inp r P.rounds le_rfl v)

theorem execBroadcastCongest_apply {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (v : V) :
    execBroadcastCongest G P inp r v =
      P.output v (execBroadcastCongestState G P inp r P.rounds le_rfl v) := by
  rfl

/-- Output distribution of a `Broadcast CONGEST` protocol on graph `G`. -/
noncomputable def runBroadcastCongest {V : Type*} [Fintype V] {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output) (inp : ∀ v, Input v) :
    PMF (∀ v, Output v) :=
  let _ : DecidableEq V := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).map (execBroadcastCongest G P inp)

theorem runBroadcastCongest_toOuterMeasure_toReal {V : Type*} [Fintype V] [DecidableEq V]
    {msgLen : ℕ} {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : BroadcastCongestProtocol V msgLen Input Output) (inp : ∀ v, Input v)
    (S : Set (∀ v, Output v)) :
    ((runBroadcastCongest G P inp).toOuterMeasure S).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).toOuterMeasure
        {r | execBroadcastCongest G P inp r ∈ S}).toReal := by
  rw [runBroadcastCongest, PMF.toOuterMeasure_map_apply]
  congr 2
  exact congrArg PMF.toOuterMeasure (by ext r; simp [Cslib.Probability.PMF.uniformOfFintype_apply])

/-! ### CONGEST Model -/

/-- A synchronous distributed protocol in the `CONGEST` model (`main.tex:68`), where each node may
send a different `msgLen`-bit message to each neighbor in every round. -/
structure CongestProtocol (V : Type*) (msgLen : ℕ) (Input Output : V → Type*) where
  /-- Local state space of node `v`. -/
  State : V → Type*
  /-- Local randomness space of node `v`. -/
  Rand : V → Type*
  /-- Each node's local randomness space is finite. -/
  [randFintype : ∀ v, Fintype (Rand v)]
  /-- Each node's local randomness space is nonempty. -/
  [randNonempty : ∀ v, Nonempty (Rand v)]
  /-- Number of synchronous communication rounds. -/
  rounds : ℕ
  /-- Initial state of node `v` from its input and local randomness. -/
  init : ∀ v, Input v → Rand v → State v
  /-- Message sent from node `v` to neighbor `u` in round `t`. -/
  send : ∀ v, Fin rounds → State v → V → BitString msgLen
  /-- State update of node `v` in round `t` given the message from each neighbor (`none` for
  non-neighbors). -/
  transition : ∀ v, Fin rounds → State v → (V → Option (BitString msgLen)) → State v
  /-- Final output extracted from node `v`'s state after `rounds` rounds. -/
  output : ∀ v, State v → Output v

instance instFintypeCongestProtocolRand {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (P : CongestProtocol V msgLen Input Output) (v : V) :
    Fintype (P.Rand v) :=
  P.randFintype v

instance instNonemptyCongestProtocolRand {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (P : CongestProtocol V msgLen Input Output) (v : V) :
    Nonempty (P.Rand v) :=
  P.randNonempty v

/-- Single synchronous round update of a `CONGEST` protocol on graph `G`. -/
def congestStep {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) : ∀ v, P.State v :=
  fun v ↦ P.transition v t (st v) fun u ↦
    if G.Adj v u then some (P.send u t (st u) v) else none

theorem congestStep_apply {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (t : Fin P.rounds) (st : ∀ v, P.State v) (v : V) :
    congestStep G P t st v =
      P.transition v t (st v) (fun u ↦ if G.Adj v u then some (P.send u t (st u) v) else none) := by
  rfl

/-- Global state of a `CONGEST` protocol after `k ≤ P.rounds` rounds. -/
def execCongestState {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    (k : ℕ) → k ≤ P.rounds → ∀ v, P.State v
  | 0, _ => fun v ↦ P.init v (inp v) (r v)
  | k + 1, hk =>
    let prev := execCongestState G P inp r k (Nat.le_of_succ_le hk)
    congestStep G P ⟨k, hk⟩ prev

@[simp] theorem execCongestState_zero {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) :
    execCongestState G P inp r 0 (Nat.zero_le _) = fun v ↦ P.init v (inp v) (r v) := by
  rfl

@[simp] theorem execCongestState_succ {V : Type*} {msgLen : ℕ}
    {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (k : ℕ) (hk : k + 1 ≤ P.rounds) :
    execCongestState G P inp r (k + 1) hk =
      congestStep G P ⟨k, hk⟩ (execCongestState G P inp r k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Deterministic output vector of a `CONGEST` protocol given local randomness `r`. -/
def execCongest {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) : ∀ v, Output v :=
  fun v ↦ P.output v (execCongestState G P inp r P.rounds le_rfl v)

theorem execCongest_apply {V : Type*} {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output)
    (inp : ∀ v, Input v) (r : ∀ v, P.Rand v) (v : V) :
    execCongest G P inp r v = P.output v (execCongestState G P inp r P.rounds le_rfl v) := by
  rfl

/-- Output distribution of a `CONGEST` protocol on graph `G`. -/
noncomputable def runCongest {V : Type*} [Fintype V] {msgLen : ℕ} {Input Output : V → Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output) (inp : ∀ v, Input v) : PMF (∀ v, Output v) :=
  let _ : DecidableEq V := Classical.decEq V
  (Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).map (execCongest G P inp)

theorem runCongest_toOuterMeasure_toReal {V : Type*} [Fintype V] [DecidableEq V]
    {msgLen : ℕ} {Input Output : V → Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : CongestProtocol V msgLen Input Output) (inp : ∀ v, Input v)
    (S : Set (∀ v, Output v)) :
    ((runCongest G P inp).toOuterMeasure S).toReal =
      ((Cslib.Probability.PMF.uniformOfFintype (∀ v, P.Rand v)).toOuterMeasure
        {r | execCongest G P inp r ∈ S}).toReal := by
  rw [runCongest, PMF.toOuterMeasure_map_apply]
  congr 2
  exact congrArg PMF.toOuterMeasure (by ext r; simp [Cslib.Probability.PMF.uniformOfFintype_apply])

end Papers.arxiv_2303_15346
