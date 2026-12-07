module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v3), https://arxiv.org/abs/2305.05829v3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Inhomogeneous
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation and Markov Arrival Law for Network Revenue Management

This module formalizes the problem instance and time-inhomogeneous Markovian arrival process
(Section 2) of Jiashuo Jiang's *"Constant Approximation for Network Revenue Management with
Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v3`):

1. **NRM instance and resource/product structure (`NRMInstance`)**: $m$ resources with initial
   capacities $C_i \ge 0$, $n$ product types with rewards $r_j \in \mathbb{R}$ and binary
   consumption profiles $a_{j,i} \in \{0,1\}$, product requirement sets $\mathcal{A}_j$, resource
   usage sets $\mathcal{B}_i$, maximum resources per product $L = \max_j |\mathcal{A}_j|$, and a
   finite-state time-inhomogeneous Markov chain $(S, j(\cdot), p_1, \{p_t\}_{t})$.
2. **Inhomogeneous Markov trajectory law and marginals**: the canonical Markov kernel sequence
   `markovKernel` (`ProbabilityTheory.Kernel.ofPMF`), the Ionescu–Tulcea path measure
   `ProbabilityTheory.inhomMarkovChainLaw`, recursive marginals `ProbabilityTheory.inhomMarginal`,
   finite-horizon trajectory PMF `pathPMF` (`pathPMF_toMeasure_eq`), and pointwise marginal and
   multi-step transition probabilities `marginalProb` and `condProb`.

Causal randomized online policies, pathwise capacity constraints, and the backward-induction
dynamic program (`dpVal`, `optReward`, `approxRatio`) are developed in
`Papers/arxiv_2305_05829/DynamicProgram.lean`.

## Main declarations

* `Papers.arxiv_2305_05829.NRMInstance`, `Papers.arxiv_2305_05829.reqSet`,
  `Papers.arxiv_2305_05829.prodSet`, `Papers.arxiv_2305_05829.maxResources`,
  `Papers.arxiv_2305_05829.canServe`, `Papers.arxiv_2305_05829.consumeCap`.
* `Papers.arxiv_2305_05829.markovKernel`, `Papers.arxiv_2305_05829.markovChainMeasure`,
  `Papers.arxiv_2305_05829.marginalPMF`, `Papers.arxiv_2305_05829.marginalProb`,
  `Papers.arxiv_2305_05829.condPMF`, `Papers.arxiv_2305_05829.condProb`,
  `Papers.arxiv_2305_05829.pathPMF`, `Papers.arxiv_2305_05829.pathPMF_toMeasure_eq`,
  `Papers.arxiv_2305_05829.pathPMF_eval`.

## Source correspondence

* Section 2 (`sec:problem`): `NRMInstance`, `reqVal`, `reqSet`, `prodSet`, `canServe`,
  `consumeCap`, `markovKernel`, `markovChainMeasure`, `marginalProb`, `condProb`, `pathPMF`,
  `pathPMF_toMeasure_eq`.
* Equation `eqn:042203`: `maxResources`, `card_reqSet_le_maxResources`.

## Formalization Notes

None for the problem instance and Markov arrival process in Section 2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_05829

/-! ### 1. Problem Instance, Resource Sets, and Capacity Arithmetic -/

/-- A Markovian-correlated network revenue management (NRM) instance over a state space `S`.
Time periods `0, …, T - 1` correspond to `t = 1, …, T` in the source paper, with initial state
distribution `initDist` and inhomogeneous transition kernels `trans t s`. -/
@[ext]
structure NRMInstance (S : Type*) where
  /-- Number of discrete arrival periods `T`. -/
  T : ℕ
  /-- Number of resources `m`. -/
  m : ℕ
  /-- Number of product types `n`. -/
  n : ℕ
  /-- Initial resource capacities `C : Fin m → ℝ`. -/
  C : Fin m → ℝ
  /-- Nonnegativity of initial capacities (`C_i ≥ 0`). -/
  hC : ∀ i, 0 ≤ C i
  /-- Reward `r j` collected upon serving a type-`j` customer. -/
  r : Fin n → ℝ
  /-- Binary resource-consumption matrix: `a j i = true` iff product `j` uses one unit of `i`. -/
  a : Fin n → Fin m → Bool
  /-- Customer type `j(s)` arriving in state `s`. -/
  typeOf : S → Fin n
  /-- Initial distribution `p_1` over `S` at period `0`. -/
  initDist : PMF S
  /-- Time-inhomogeneous transition distribution `p_t(s, ·)` from state `s` at period `t`. -/
  trans : ℕ → S → PMF S

section SetsAndCapacity

variable {S : Type*} (inst : NRMInstance S)

/-- Unit consumption indicator `a_{j,i} ∈ {0, 1}` as a real number. -/
noncomputable def reqVal (j : Fin inst.n) (i : Fin inst.m) : ℝ :=
  if inst.a j i then 1 else 0

lemma reqVal_def (j : Fin inst.n) (i : Fin inst.m) :
    reqVal inst j i = if inst.a j i then 1 else 0 := by
  rfl

@[simp, grind =]
lemma reqVal_apply (j : Fin inst.n) (i : Fin inst.m) :
    reqVal inst j i = if inst.a j i then 1 else 0 := by
  rfl

lemma reqVal_nonneg (j : Fin inst.n) (i : Fin inst.m) : 0 ≤ reqVal inst j i := by
  rw [reqVal_apply]; split_ifs <;> norm_num

lemma reqVal_le_one (j : Fin inst.n) (i : Fin inst.m) : reqVal inst j i ≤ 1 := by
  rw [reqVal_apply]; split_ifs <;> norm_num

/-- Set `𝒜_j` of resources required to serve a type-`j` product. -/
noncomputable def reqSet (j : Fin inst.n) : Finset (Fin inst.m) := by
  classical
  exact Finset.univ.filter fun i ↦ inst.a j i = true

lemma reqSet_def (j : Fin inst.n) :
    reqSet inst j = @Finset.filter (Fin inst.m) (fun i ↦ inst.a j i = true)
      (Classical.decPred _) Finset.univ := by
  classical
  rw [reqSet]
  congr

@[simp, grind =]
lemma mem_reqSet_iff {j : Fin inst.n} {i : Fin inst.m} :
    i ∈ reqSet inst j ↔ inst.a j i = true := by
  classical
  simp [reqSet_def]

/-- Set `ℬ_i` of product types requiring one unit of resource `i`. -/
noncomputable def prodSet (i : Fin inst.m) : Finset (Fin inst.n) := by
  classical
  exact Finset.univ.filter fun j ↦ inst.a j i = true

lemma prodSet_def (i : Fin inst.m) :
    prodSet inst i = @Finset.filter (Fin inst.n) (fun j ↦ inst.a j i = true)
      (Classical.decPred _) Finset.univ := by
  classical
  rw [prodSet]
  congr

@[simp, grind =]
lemma mem_prodSet_iff {i : Fin inst.m} {j : Fin inst.n} :
    j ∈ prodSet inst i ↔ inst.a j i = true := by
  classical
  simp [prodSet_def]

/-- Maximum number of distinct resources `L = max_j |𝒜_j|` used by any product (`eqn:042203`). -/
noncomputable def maxResources : ℕ :=
  Finset.univ.sup fun j : Fin inst.n ↦ (reqSet inst j).card

lemma maxResources_def :
    maxResources inst = Finset.univ.sup fun j : Fin inst.n ↦ (reqSet inst j).card := by
  rfl

lemma card_reqSet_le_maxResources (j : Fin inst.n) :
    (reqSet inst j).card ≤ maxResources inst := by
  rw [maxResources_def]
  exact Finset.le_sup (f := fun j' : Fin inst.n ↦ (reqSet inst j').card) (Finset.mem_univ j)

/-- Remaining capacity vector `c_i ≥ a_{j,i}` feasibility check for serving product `j`. -/
noncomputable def canServe (c : Fin inst.m → ℝ) (j : Fin inst.n) : Prop :=
  ∀ i : Fin inst.m, reqVal inst j i ≤ c i

lemma canServe_def (c : Fin inst.m → ℝ) (j : Fin inst.n) :
    canServe inst c j = ∀ i : Fin inst.m, reqVal inst j i ≤ c i := by
  rfl

@[simp, grind =]
lemma canServe_iff {c : Fin inst.m → ℝ} {j : Fin inst.n} :
    canServe inst c j ↔ ∀ i : Fin inst.m, reqVal inst j i ≤ c i := by
  rw [canServe_def]

lemma canServe_iff_reqSet {c : Fin inst.m → ℝ} {j : Fin inst.n}
    (hc : ∀ i, 0 ≤ c i) :
    canServe inst c j ↔ ∀ i ∈ reqSet inst j, 1 ≤ c i := by
  rw [canServe_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := h i
    rw [reqVal_apply, (mem_reqSet_iff inst).mp hi] at h1
    simpa using h1
  · rw [reqVal_apply]
    split_ifs with ha
    · exact h i ((mem_reqSet_iff inst).mpr ha)
    · exact hc i

/-- Remaining capacity vector after serving product `j` from remaining capacity `c`. -/
noncomputable def consumeCap (c : Fin inst.m → ℝ) (j : Fin inst.n) : Fin inst.m → ℝ :=
  fun i ↦ c i - reqVal inst j i

lemma consumeCap_def (c : Fin inst.m → ℝ) (j : Fin inst.n) :
    consumeCap inst c j = fun i ↦ c i - reqVal inst j i := by
  rfl

@[simp, grind =]
lemma consumeCap_apply (c : Fin inst.m → ℝ) (j : Fin inst.n) (i : Fin inst.m) :
    consumeCap inst c j i = c i - reqVal inst j i := by
  rfl

lemma consumeCap_nonneg {c : Fin inst.m → ℝ} {j : Fin inst.n} (hcs : canServe inst c j) :
    ∀ i, 0 ≤ consumeCap inst c j i := by
  intro i
  rw [consumeCap_apply]
  exact sub_nonneg.mpr ((canServe_iff inst).mp hcs i)

lemma consumeCap_le {c : Fin inst.m → ℝ} {j : Fin inst.n} :
    ∀ i, consumeCap inst c j i ≤ c i := by
  intro i
  rw [consumeCap_apply]
  exact sub_le_self (c i) (reqVal_nonneg inst j i)

end SetsAndCapacity

/-! ### 2. Inhomogeneous Markov Chain Law, Finite-Horizon Path PMF, and Marginals -/

section MarkovChain

variable {S : Type*} (inst : NRMInstance S)

/-- Canonical `TauCeti` Markov kernel family associated with `inst.trans`. -/
noncomputable def markovKernel [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (t : ℕ) : Kernel S S :=
  Kernel.ofPMF (inst.trans t)

lemma markovKernel_def [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (t : ℕ) :
    markovKernel inst t = Kernel.ofPMF (inst.trans t) := by
  rfl

@[simp, grind =]
lemma markovKernel_apply [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (t : ℕ) (s : S) :
    markovKernel inst t s = (inst.trans t s).toMeasure := by
  rw [markovKernel_def, Kernel.ofPMF_apply]

instance instIsMarkovKernelMarkovKernel [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (t : ℕ) :
    IsMarkovKernel (markovKernel inst t) := by
  rw [markovKernel_def]
  infer_instance

/-- The Ionescu–Tulcea inhomogeneous Markov chain trajectory law on `ℕ → S` induced by
`inst.initDist` and `markovKernel inst`. -/
noncomputable def markovChainMeasure [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] : Measure (ℕ → S) :=
  inhomMarkovChainLaw inst.initDist.toMeasure (markovKernel inst)

lemma markovChainMeasure_def [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] :
    markovChainMeasure inst =
      inhomMarkovChainLaw inst.initDist.toMeasure (markovKernel inst) := by
  rfl

instance instIsProbabilityMeasureMarkovChainMeasure [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] :
    IsProbabilityMeasure (markovChainMeasure inst) := by
  rw [markovChainMeasure_def]
  infer_instance

/-- Marginal probability `P(s_t = s)` defined recursively along `inst.trans` from `inst.initDist`.
At `t = 0`, `marginalPMF inst 0 = inst.initDist`. -/
noncomputable def marginalPMF : ℕ → PMF S
  | 0 => inst.initDist
  | t + 1 => (marginalPMF t).bind (inst.trans t)

@[simp, grind =]
lemma marginalPMF_zero : marginalPMF inst 0 = inst.initDist := by
  rfl

@[simp, grind =]
lemma marginalPMF_succ (t : ℕ) :
    marginalPMF inst (t + 1) = (marginalPMF inst t).bind (inst.trans t) := by
  rfl

/-- Real-valued marginal state probability `P(s_t = s)`. -/
noncomputable def marginalProb (t : ℕ) (s : S) : ℝ :=
  (marginalPMF inst t s).toReal

lemma marginalProb_def (t : ℕ) (s : S) :
    marginalProb inst t s = (marginalPMF inst t s).toReal := by
  rfl

@[simp, grind =]
lemma marginalProb_zero (s : S) :
    marginalProb inst 0 s = (inst.initDist s).toReal := by
  rw [marginalProb_def, marginalPMF_zero]

lemma marginalProb_nonneg (t : ℕ) (s : S) : 0 ≤ marginalProb inst t s := by
  rw [marginalProb_def]
  exact ENNReal.toReal_nonneg

lemma marginalProb_le_one (t : ℕ) (s : S) : marginalProb inst t s ≤ 1 := by
  rw [marginalProb_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (marginalPMF inst t) s)

lemma marginalProb_succ [Fintype S] (t : ℕ) (s' : S) :
    marginalProb inst (t + 1) s' =
      ∑ s : S, marginalProb inst t s * (inst.trans t s s').toReal := by
  simp only [marginalProb_def, marginalPMF_succ, PMF.bind_apply, tsum_fintype]
  have hne : ∀ s : S, marginalPMF inst t s * inst.trans t s s' ≠ ⊤ := fun s ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum (fun s _ ↦ hne s)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul]

lemma sum_marginalProb [Fintype S] (t : ℕ) :
    ∑ s : S, marginalProb inst t s = 1 := by
  simp [marginalProb_def]

/-- `marginalPMF inst t` agrees with `ProbabilityTheory.inhomMarginal` at every time `t`. -/
theorem marginalPMF_toMeasure_eq [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (t : ℕ) :
    (marginalPMF inst t).toMeasure =
      inhomMarginal inst.initDist.toMeasure (markovKernel inst) t := by
  induction t with
  | zero => simp [marginalPMF_zero]
  | succ t ih =>
    rw [marginalPMF_succ, PMF.toMeasure_bind, ih, inhomMarginal_succ, markovKernel_def]

/-- Marginal law identification: pushing `markovChainMeasure inst` forward to time `t` recovers
`(marginalPMF inst t).toMeasure`. -/
theorem markovChainMeasure_map_eval [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (t : ℕ) :
    (markovChainMeasure inst).map (fun ω ↦ ω t) = (marginalPMF inst t).toMeasure := by
  rw [markovChainMeasure_def, inhomMarkovChainLaw_map_eval, marginalPMF_toMeasure_eq]

lemma marginalProb_eq_markovChainMeasure [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (t : ℕ) (s : S) :
    marginalProb inst t s = ((markovChainMeasure inst).map (fun ω ↦ ω t) {s}).toReal := by
  rw [marginalProb_def, markovChainMeasure_map_eval,
    PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s)]

/-- Multi-step transition probability distribution `P(s_{t'} = · | s_t = s)` for `t' ≥ t`,
indexed by step count `d = t' - t`. -/
noncomputable def condPMF (t : ℕ) (s : S) : ℕ → PMF S
  | 0 => PMF.pure s
  | d + 1 => (condPMF t s d).bind (inst.trans (t + d))

@[simp, grind =]
lemma condPMF_zero (t : ℕ) (s : S) : condPMF inst t s 0 = PMF.pure s := by
  rfl

@[simp, grind =]
lemma condPMF_succ (t : ℕ) (s : S) (d : ℕ) :
    condPMF inst t s (d + 1) = (condPMF inst t s d).bind (inst.trans (t + d)) := by
  rfl

/-- Real-valued multi-step conditional transition probability `P(s_{t + d} = s' | s_t = s)`. -/
noncomputable def condProb (t : ℕ) (s : S) (d : ℕ) (s' : S) : ℝ :=
  (condPMF inst t s d s').toReal

lemma condProb_def (t : ℕ) (s : S) (d : ℕ) (s' : S) :
    condProb inst t s d s' = (condPMF inst t s d s').toReal := by
  rfl

@[simp, grind =]
lemma condProb_zero (t : ℕ) (s s' : S) :
    condProb inst t s 0 s' = @ite _ (s' = s) (Classical.propDecidable _) 1 0 := by
  classical
  rw [condProb_def, condPMF_zero, PMF.pure_apply]
  split_ifs <;> simp

lemma condProb_succ [Fintype S] (t : ℕ) (s : S) (d : ℕ) (s'' : S) :
    condProb inst t s (d + 1) s'' =
      ∑ s' : S, condProb inst t s d s' * (inst.trans (t + d) s' s'').toReal := by
  simp only [condProb_def, condPMF_succ, PMF.bind_apply, tsum_fintype]
  have hne : ∀ s' : S, condPMF inst t s d s' * inst.trans (t + d) s' s'' ≠ ⊤ := fun s' ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum (fun s' _ ↦ hne s')]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [ENNReal.toReal_mul]

lemma condPMF_step_comm (t : ℕ) (s : S) (d : ℕ) :
    condPMF inst t s (d + 1) =
      (inst.trans t s).bind (fun s₁ ↦ condPMF inst (t + 1) s₁ d) := by
  induction d with
  | zero =>
    simp [condPMF_succ, condPMF_zero, PMF.bind_pure]
  | succ d ih =>
    rw [condPMF_succ, ih, PMF.bind_bind]
    congr 1
    funext s₁
    rw [condPMF_succ, Nat.add_assoc, Nat.add_comm 1 d]

lemma marginalProb_add [Fintype S] (t d : ℕ) (s' : S) :
    marginalProb inst (t + d) s' =
      ∑ s : S, marginalProb inst t s * condProb inst t s d s' := by
  classical
  induction d generalizing s' with
  | zero =>
    rw [Nat.add_zero]
    simp_rw [condProb_zero]
    simp [marginalProb_def]
  | succ d ih =>
    rw [← Nat.add_assoc, marginalProb_succ]
    simp_rw [ih, Finset.sum_mul, condProb_succ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring

/-- Prefix trajectory PMF on `Fin k → S` generated by `inst.initDist` and `inst.trans`. -/
noncomputable def prefixPathPMF : (k : ℕ) → PMF (Fin k → S)
  | 0 => PMF.pure Fin.elim0
  | 1 => inst.initDist.map (fun s _ ↦ s)
  | k + 2 =>
    (prefixPathPMF (k + 1)).bind fun h ↦
      (inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s'

/-- Finite-horizon trajectory PMF `pathPMF inst : PMF (Fin inst.T → S)`. -/
noncomputable def pathPMF : PMF (Fin inst.T → S) :=
  prefixPathPMF inst inst.T

lemma pathPMF_def : pathPMF inst = prefixPathPMF inst inst.T := by
  rfl

lemma prefixPathPMF_zero : prefixPathPMF inst 0 = PMF.pure Fin.elim0 := by
  rw [prefixPathPMF.eq_def]

lemma prefixPathPMF_one : prefixPathPMF inst 1 = inst.initDist.map (fun s _ ↦ s) := by
  rw [prefixPathPMF.eq_def]

lemma prefixPathPMF_succ_succ (k : ℕ) :
    prefixPathPMF inst (k + 2) =
      (prefixPathPMF inst (k + 1)).bind fun h ↦
        (inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s' := by
  rw [prefixPathPMF.eq_def]

lemma prefixPathPMF_one_apply (h : Fin 1 → S) :
    prefixPathPMF inst 1 h = inst.initDist (h 0) := by
  classical
  rw [prefixPathPMF_one, PMF.map_apply]
  refine (tsum_eq_single (h 0) fun s hs ↦ ?_).trans ?_
  · exact @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
      fun heq ↦ False.elim (hs (congrFun heq 0).symm)
  · have hfn : h = fun _ ↦ h 0 := funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
    exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
      fun hnot ↦ False.elim (hnot hfn)

lemma prefixPathPMF_succ_succ_apply (k : ℕ) (w : Fin (k + 2) → S) :
    prefixPathPMF inst (k + 2) w =
      prefixPathPMF inst (k + 1) (Fin.init w) *
        inst.trans k (w (Fin.last k).castSucc) (w (Fin.last (k + 1))) := by
  classical
  rw [prefixPathPMF_succ_succ, PMF.bind_apply]
  have hsingle : ∀ h : Fin (k + 1) → S, h ≠ Fin.init w →
      ((inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s') w = 0 := by
    intro h heq
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun s' ↦ ?_
    split_ifs with hsnoc
    · exfalso
      apply heq
      ext i
      have := congrFun hsnoc i.castSucc
      simpa [Fin.snoc_castSucc, Fin.init] using this.symm
    · rfl
  calc
    ∑' h : Fin (k + 1) → S,
        prefixPathPMF inst (k + 1) h *
          ((inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s') w
      = ∑' h : Fin (k + 1) → S,
          if h = Fin.init w then
            prefixPathPMF inst (k + 1) h *
              ((inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s') w
          else 0 := by
        refine tsum_congr fun h ↦ ?_
        split_ifs with heq
        · rfl
        · rw [hsingle h heq, mul_zero]
    _ = prefixPathPMF inst (k + 1) (Fin.init w) *
          ((inst.trans k (Fin.init w (Fin.last k))).map fun s' ↦ Fin.snoc (Fin.init w) s') w :=
        tsum_ite_eq (Fin.init w) _
    _ = prefixPathPMF inst (k + 1) (Fin.init w) *
          inst.trans k (w (Fin.last k).castSucc) (w (Fin.last (k + 1))) := by
        congr 1
        have hlast : Fin.init w (Fin.last k) = w (Fin.last k).castSucc := rfl
        rw [hlast, PMF.map_apply]
        refine (tsum_eq_single (w (Fin.last (k + 1))) fun s' hs' ↦ ?_).trans ?_
        · split_ifs with heq
          · exfalso
            apply hs'
            have := congrFun heq (Fin.last (k + 1))
            simpa [Fin.snoc_last] using this.symm
          · rfl
        · rw [Fin.snoc_init_self]
          exact @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
            fun hnot ↦ False.elim (hnot rfl)

private lemma prefixPathPMF_map_eq [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (n : ℕ) (w : Fin (n + 1) → S) :
    ((markovChainMeasure inst).map (fun (ω : ℕ → S) (i : Fin (n + 1)) ↦ ω i)) {w} =
      prefixPathPMF inst (n + 1) w := by
  induction n with
  | zero =>
    have hc : (fun (ω : ℕ → S) (i : Fin 1) ↦ ω i) =
        (fun (s : S) (_ : Fin 1) ↦ s) ∘ (fun ω : ℕ → S ↦ ω 0) := by
      ext ω i
      simp [Fin.fin_one_eq_zero i]
    have hpre : (fun (s : S) (_ : Fin 1) ↦ s) ⁻¹' {w} = {w 0} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      exact ⟨fun h ↦ h 0, fun h i ↦ by rw [h, Subsingleton.elim (0 : Fin 1) i]⟩
    have hm1 : Measurable (fun ω : ℕ → S ↦ ω 0) := measurable_pi_apply 0
    have hm2 : Measurable (fun (s : S) (_ : Fin 1) ↦ s) := measurable_of_countable _
    rw [hc, ← Measure.map_map hm2 hm1,
      markovChainMeasure_map_eval, marginalPMF_zero,
      Measure.map_apply hm2 (measurableSet_singleton w),
      hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w 0)),
      prefixPathPMF_one_apply]
  | succ n ih =>
    let f : ((_ : ↥(Finset.Iic n)) → S) → Fin (n + 1) → S :=
      fun u i ↦ u ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
    have hf : Measurable f := measurable_of_countable _
    have hprod : Measurable (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i), x (n + 1))) := by
      fun_prop
    have hcomp_prod :
        (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i), x (n + 1))) =
          Prod.map f (id : S → S) ∘ (fun x : ℕ → S ↦ (Preorder.frestrictLe n x, x (n + 1))) := rfl
    let κFin : Kernel (Fin (n + 1) → S) S :=
      (markovKernel inst n).comap (fun h : Fin (n + 1) → S ↦ h (Fin.last n))
        (measurable_pi_apply (Fin.last n))
    have hlaw_pair :
        (markovChainMeasure inst).map
            (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i), x (n + 1))) =
          ((markovChainMeasure inst).map (fun x : ℕ → S ↦ fun i : Fin (n + 1) ↦ x i)) ⊗ₘ
            κFin := by
      have hcomap : inhomMarkovStep (markovKernel inst) n = κFin.comap f hf := by
        ext u A _
        simp [inhomMarkovStep_apply, Kernel.comap_apply, κFin, f]
      calc (markovChainMeasure inst).map
              (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i), x (n + 1)))
          = ((markovChainMeasure inst).map
              (fun x : ℕ → S ↦ (Preorder.frestrictLe n x, x (n + 1)))).map
              (Prod.map f (id : S → S)) := by
            rw [hcomp_prod, Measure.map_map (hf.prodMap measurable_id) (by fun_prop)]
        _ = (((markovChainMeasure inst).map (Preorder.frestrictLe n)) ⊗ₘ
              inhomMarkovStep (markovKernel inst) n).map (Prod.map f (id : S → S)) := by
            rw [markovChainMeasure_def, inhomMarkovChainLaw_def,
              Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
        _ = ((markovChainMeasure inst).map (Preorder.frestrictLe n)).map f ⊗ₘ κFin := by
            rw [hcomap]
            exact Measure.map_prodMap_compProd_comap _ κFin hf
        _ = ((markovChainMeasure inst).map (fun x : ℕ → S ↦ fun i : Fin (n + 1) ↦ x i)) ⊗ₘ
              κFin := by
            rw [Measure.map_map hf (Preorder.measurable_frestrictLe n)]
            rfl
    have hpre :
        (fun (x : ℕ → S) (i : Fin (n + 2)) ↦ x i) ⁻¹' {w} =
          (fun x : ℕ → S ↦ ((fun i : Fin (n + 1) ↦ x i), x (n + 1))) ⁻¹'
            {(Fin.init w, w (Fin.last (n + 1)))} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, funext_iff]
      refine ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last (n + 1))⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
      exact Fin.lastCases h2 (fun j ↦ h1 j) i
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w),
      hpre, ← Measure.map_apply hprod (measurableSet_singleton _),
      hlaw_pair, Measure.compProd_apply (measurableSet_singleton _)]
    have hlint :
        (fun v : Fin (n + 1) → S ↦
          κFin v (Prod.mk v ⁻¹' {(Fin.init w, w (Fin.last (n + 1)))})) =
        Set.indicator {Fin.init w}
          (fun _ ↦ inst.trans n (w (Fin.last n).castSucc) (w (Fin.last (n + 1)))) := by
      funext v
      by_cases hv : v = Fin.init w
      · subst hv
        have hfib : Prod.mk (Fin.init w) ⁻¹' {(Fin.init w, w (Fin.last (n + 1)))} =
            {w (Fin.last (n + 1))} := by ext c; simp
        rw [hfib]
        simp only [κFin, Kernel.comap_apply, markovKernel_apply,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (w (Fin.last (n + 1)))),
          Set.mem_singleton_iff, Set.indicator_of_mem]
        rfl
      · have hfib : Prod.mk v ⁻¹' {(Fin.init w, w (Fin.last (n + 1)))} = ∅ := by
          ext c; simp [hv]
        rw [hfib]
        simp [hv]
    rw [hlint, lintegral_indicator (measurableSet_singleton _),
      setLIntegral_const, ih (Fin.init w), mul_comm,
      prefixPathPMF_succ_succ_apply]

/-- Finite-horizon trajectory law equivalence: the PMF `pathPMF inst` on `Fin inst.T → S` agrees
with the finite prefix restriction of the Ionescu–Tulcea measure `markovChainMeasure inst`. -/
theorem pathPMF_toMeasure_eq [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] :
    (pathPMF inst).toMeasure =
      (markovChainMeasure inst).map (fun (ω : ℕ → S) (i : Fin inst.T) ↦ ω i) := by
  rw [pathPMF]
  cases hT : inst.T with
  | zero =>
    ext A _
    have h0 : ∀ f : Fin 0 → S, f = Fin.elim0 := fun f ↦ funext fun i ↦ Fin.elim0 i
    by_cases hmem : Fin.elim0 ∈ A
    · have hA : A = Set.univ := Set.eq_univ_iff_forall.mpr fun f ↦ by rwa [h0 f]
      subst hA
      simp [prefixPathPMF_zero]
    · have hA : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hmem (by rwa [← h0 f])
      subst hA
      simp [prefixPathPMF_zero]
  | succ n =>
    refine Measure.ext_of_singleton fun w ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), prefixPathPMF_map_eq]

lemma prefixPathPMF_eval [Finite S] (k : ℕ) (t : Fin k) :
    (prefixPathPMF inst k).map (fun h ↦ h t) = marginalPMF inst t := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.fin_one_eq_zero t, prefixPathPMF_one, PMF.map_comp, Fin.val_zero, marginalPMF_zero]
      have hfn : (fun h : Fin 1 → S ↦ h 0) ∘ (fun s (_ : Fin 1) ↦ s) = id := rfl
      rw [hfn, PMF.map_id]
    | succ k =>
      rw [prefixPathPMF_succ_succ, PMF.map_bind]
      refine Fin.lastCases ?_ (fun j ↦ ?_) t
      · simp only [Fin.val_last]
        have hlast_map : ∀ h : Fin (k + 1) → S,
            ((inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s').map
              (fun w : Fin (k + 2) → S ↦ w (Fin.last (k + 1))) =
            inst.trans k (h (Fin.last k)) := fun h ↦ by
          rw [PMF.map_comp]
          have hfn : (fun w : Fin (k + 2) → S ↦ w (Fin.last (k + 1))) ∘ Fin.snoc h = id := by
            ext s'; simp [Fin.snoc_last]
          rw [hfn, PMF.map_id]
        simp_rw [hlast_map]
        rw [marginalPMF_succ]
        ext s'
        simp only [PMF.bind_apply, tsum_fintype]
        calc
          ∑ h : Fin (k + 1) → S,
              prefixPathPMF inst (k + 1) h * inst.trans k (h (Fin.last k)) s'
            = ∑ s : S, ∑ h ∈ Finset.univ.filter (fun h : Fin (k + 1) → S ↦ h (Fin.last k) = s),
                prefixPathPMF inst (k + 1) h * inst.trans k s s' := by
              rw [← Finset.sum_fiberwise Finset.univ (fun h ↦ h (Fin.last k))]
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun h hh ↦ ?_
              rw [(Finset.mem_filter.mp hh).2]
          _ = ∑ s : S, (∑ h ∈ Finset.univ.filter
                (fun h : Fin (k + 1) → S ↦ h (Fin.last k) = s),
                prefixPathPMF inst (k + 1) h) * inst.trans k s s' := by
              refine Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ s : S, marginalPMF inst k s * inst.trans k s s' := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              congr 1
              have hmarg := congrFun (congrArg DFunLike.coe (ih (Fin.last k))) s
              rw [PMF.map_apply, tsum_fintype] at hmarg
              simpa [Finset.sum_filter, eq_comm] using hmarg
      · have hconst : ∀ h : Fin (k + 1) → S,
            ((inst.trans k (h (Fin.last k))).map fun s' ↦ Fin.snoc h s').map
                (fun w : Fin (k + 2) → S ↦ w j.castSucc) =
              PMF.pure (h j) := fun h ↦ by
          rw [PMF.map_comp]
          have hfn : (fun w : Fin (k + 2) → S ↦ w j.castSucc) ∘ Fin.snoc h =
              Function.const S (h j) := by
            ext s'
            simp [Fin.snoc_castSucc]
          rw [hfn, PMF.map_const]
        simp_rw [hconst]
        have hbp : (prefixPathPMF inst (k + 1)).bind (fun h ↦ PMF.pure (h j)) =
            (prefixPathPMF inst (k + 1)).map (fun h ↦ h j) :=
          PMF.bind_pure_comp (fun h : Fin (k + 1) → S ↦ h j) (prefixPathPMF inst (k + 1))
        rw [hbp]
        simpa [Fin.val_castSucc] using ih j

lemma pathPMF_eval [Finite S] (t : Fin inst.T) :
    (pathPMF inst).map (fun h ↦ h t) = marginalPMF inst t :=
  prefixPathPMF_eval inst inst.T t

end MarkovChain

attribute [nolint defsWithUnderscore]
  NRMInstance.T NRMInstance.m NRMInstance.n NRMInstance.C NRMInstance.r NRMInstance.a
  NRMInstance.typeOf NRMInstance.initDist NRMInstance.trans
  reqVal reqSet prodSet maxResources canServe consumeCap
  markovKernel markovChainMeasure marginalPMF marginalProb condPMF condProb
  prefixPathPMF pathPMF

end Papers.arxiv_2305_05829
