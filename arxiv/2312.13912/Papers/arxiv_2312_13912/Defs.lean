module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Ehsan Kafshdar
   Goharshady, Mehrdad Karrabi, Petr Novotný, Đorđe Žikelić, "Solving Long-run Average Reward
   Robust MDPs via Stochastic Games", arXiv:2312.13912, https://arxiv.org/abs/2312.13912.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Core Models and Trajectory Semantics for Polytopic RMDPs and TBSGs

This module formalizes the foundational mathematical models of `arXiv:2312.13912`
("Solving Long-run Average Reward Robust MDPs via Stochastic Games", Sections 2–3 and
Appendices C–D):

* Finite-state, discrete-time `(s, a)`-rectangular polytopic (and vertex-bounded) robust Markov
  decision processes (`PolytopicRMDP`),
* Finite-state, two-player, zero-sum turn-based stochastic games (`TBSG`) with state-dependent
  nonempty finite action sets,
* General history-dependent, Markovian, positional, and pure positional policies for agents,
  environments, Max players, and Min players,
* Ionescu–Tulcea trajectory probability measures (`rmdpTrajMeasure`, `tbsgTrajMeasure`) via
  `ProbabilityTheory.Kernel.trajMeasure`,
* Long-run average (`limAvgPayoff`, `rmdpValLimAvg`, `tbsgValLimAvg`) and discounted-sum
  (`discPayoff`, `rmdpValDisc`, `tbsgValDisc`) objectives and optimal values,
* The linear-size RMDP-to-TBSG reductions (`inducedTBSG`, `inducedDiscTBSG`) and underlying
  undirected transition graphs (`PolytopicRMDP.underlyingGraph`, `TBSG.underlyingGraph`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2312_13912

/-! ### Discrete Measurable Wrapper -/

/-- Wrapper equipping any type `α` with the discrete `MeasurableSpace` `⊤` without declaring
orphan global `MeasurableSpace` instances on upstream types. -/
@[ext]
structure Discrete (α : Type*) where
  /-- Underlying value. -/
  val : α
  deriving DecidableEq

/-- Equivalence between `Discrete α` and `α`. -/
@[expose, simps]
def discreteEquiv (α : Type*) : Discrete α ≃ α where
  toFun := Discrete.val
  invFun := Discrete.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance (α : Type*) : MeasurableSpace (Discrete α) := ⊤

instance (α : Type*) : DiscreteMeasurableSpace (Discrete α) := ⟨fun _ ↦ trivial⟩

instance (α : Type*) [Fintype α] : Fintype (Discrete α) :=
  Fintype.ofEquiv α (discreteEquiv α).symm

instance (α : Type*) [Nonempty α] : Nonempty (Discrete α) :=
  ⟨⟨Classical.arbitrary α⟩⟩

instance (α : Type*) [Countable α] : Countable (Discrete α) :=
  (discreteEquiv α).countable_iff.mpr inferInstance

instance (α : Type*) [Finite α] : Finite (Discrete α) :=
  Finite.of_equiv α (discreteEquiv α).symm

/-- Embed a `PMF α` as a real-valued function `α → ℝ`. -/
def pmfToReal {α : Type*} (p : PMF α) : α → ℝ :=
  fun x ↦ (p x).toReal

/-- Value of `pmfToReal p x` as `(p x).toReal`. -/
theorem pmfToReal_eq {α : Type*} (p : PMF α) (x : α) : pmfToReal p x = (p x).toReal := by rfl

theorem pmfToReal_nonneg {α : Type*} (p : PMF α) (x : α) : 0 ≤ pmfToReal p x :=
  ENNReal.toReal_nonneg

theorem pmfToReal_le_one {α : Type*} (p : PMF α) (x : α) : pmfToReal p x ≤ 1 := by
  simpa [pmfToReal] using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)

theorem sum_pmfToReal {α : Type*} [Fintype α] (p : PMF α) : ∑ x, pmfToReal p x = 1 := by
  have htsum : ∑ x : α, p x = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  calc
    ∑ x : α, pmfToReal p x = (∑ x : α, p x).toReal :=
      (ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x).symm
    _ = 1 := by rw [htsum]; simp

theorem pmfToReal_injective {α : Type*} : Function.Injective (pmfToReal (α := α)) := by
  intro p q h
  ext x
  have hx : (p x).toReal = (q x).toReal := congrFun h x
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp hx

/-! ### Generic History-Dependent Trajectory Measure via Ionescu–Tulcea -/

/-- Extract the prefix list `[x 0, ..., x (n - 1)]` from a trajectory prefix indexed by `Iic n`. -/
def prefixHist {X : Type*} {n : ℕ} (h : Π _ : Finset.Iic n, Discrete X) : List X :=
  List.ofFn fun i : Fin n ↦ (h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_of_lt i.2)⟩).val

/-- Extract the full prefix list `[x 0, ..., x n]` from a trajectory prefix indexed by `Iic n`. -/
def prefixList {X : Type*} {n : ℕ} (h : Π _ : Finset.Iic n, Discrete X) : List X :=
  List.ofFn fun i : Fin (n + 1) ↦ (h ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).val

/-- Current (last) element `x n` of a trajectory prefix indexed by `Iic n`. -/
def prefixLast {X : Type*} {n : ℕ} (h : Π _ : Finset.Iic n, Discrete X) : X :=
  (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).val

theorem prefixList_eq_prefixHist_concat {X : Type*} {n : ℕ}
    (h : Π _ : Finset.Iic n, Discrete X) :
    prefixList h = prefixHist h ++ [prefixLast h] := by
  simp only [prefixList, prefixHist, prefixLast, List.ofFn_succ', List.concat_eq_append]
  rfl

theorem prefixHist_frestrictLe {X : Type*} (n : ℕ) (τ : ℕ → Discrete X) :
    prefixHist (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n τ) =
      List.ofFn fun i : Fin n ↦ (τ i.1).val := by rfl

theorem prefixLast_frestrictLe {X : Type*} (n : ℕ) (τ : ℕ → Discrete X) :
    prefixLast (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n τ) = (τ n).val := by rfl

/-- One-step Markov kernel on `Discrete X` from a history-dependent `PMF` transition rule. -/
noncomputable def stepKernel {X : Type*} [Countable X] (step : List X → X → PMF X) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Discrete X) (Discrete X) where
  toFun h := ((step (prefixHist h) (prefixLast h)).map Discrete.mk).toMeasure
  measurable' := measurable_of_countable _

instance stepKernel_isMarkov {X : Type*} [Countable X] (step : List X → X → PMF X) (n : ℕ) :
    IsMarkovKernel (stepKernel step n) :=
  ⟨fun h ↦ by
    change IsProbabilityMeasure (((step (prefixHist h) (prefixLast h)).map Discrete.mk).toMeasure)
    infer_instance⟩

/-- Trajectory probability measure on `ℕ → Discrete X` induced by initial distribution `init` and
history-dependent transition `step`, constructed via Mathlib's Ionescu–Tulcea theorem. -/
noncomputable def trajMeasureOfStep {X : Type*} [Countable X] (init : PMF X)
    (step : List X → X → PMF X) : Measure (ℕ → Discrete X) :=
  Kernel.trajMeasure (X := fun _ : ℕ ↦ Discrete X)
    (init.map Discrete.mk).toMeasure (stepKernel step)

instance trajMeasureOfStep_isProb {X : Type*} [Countable X] (init : PMF X)
    (step : List X → X → PMF X) : IsProbabilityMeasure (trajMeasureOfStep init step) := by
  unfold trajMeasureOfStep
  infer_instance

/-- Finite-horizon marginal probability of a concrete prefix `x : Fin (n + 1) → X` under
`trajMeasureOfStep init step`. -/
noncomputable def prefixProb {X : Type*} (init : PMF X) (step : List X → X → PMF X) :
    (n : ℕ) → (Fin (n + 1) → X) → ℝ≥0∞
  | 0, x => init (x 0)
  | n + 1, x =>
    prefixProb init step n (fun i ↦ x i.castSucc) *
      step (List.ofFn fun i : Fin n ↦ x i.castSucc.castSucc)
        (x (Fin.last n).castSucc) (x (Fin.last (n + 1)))

/-- Length-1 `prefixProb` equals the initial probability. -/
theorem prefixProb_zero {X : Type*} (init : PMF X) (step : List X → X → PMF X)
    (x : Fin 1 → X) : prefixProb init step 0 x = init (x 0) := by rfl

/-- Step recurrence for `prefixProb`. -/
theorem prefixProb_succ {X : Type*} (init : PMF X) (step : List X → X → PMF X)
    (n : ℕ) (x : Fin (n + 2) → X) :
    prefixProb init step (n + 1) x =
      prefixProb init step n (fun i ↦ x i.castSucc) *
        step (List.ofFn fun i : Fin n ↦ x i.castSucc.castSucc)
          (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by rfl

/-- Pushforward of `trajMeasureOfStep` to `Fin (n + 1) → X` evaluated on a singleton prefix equals
`prefixProb`. -/
theorem trajMeasureOfStep_cylinder_singleton {X : Type*} [Countable X]
    (init : PMF X) (step : List X → X → PMF X) (n : ℕ) (x : Fin (n + 1) → X) :
    trajMeasureOfStep init step
      {ω | ∀ i : Fin (n + 1), (ω i.1).val = x i} = prefixProb init step n x := by
  classical
  let emb (k : ℕ) : (Π _ : Finset.Iic k, Discrete X) ≃ (Fin (k + 1) → X) :=
    { toFun := fun f i ↦ (f ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).val
      invFun := fun g j ↦ ⟨g ⟨j.1, Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.2)⟩⟩
      left_inv := fun f ↦ by ext j; rfl
      right_inv := fun g ↦ by ext i; rfl }
  have hset : ∀ (k : ℕ) (y : Fin (k + 1) → X),
      {ω : ℕ → Discrete X | ∀ i : Fin (k + 1), (ω i.1).val = y i} =
        Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) k ⁻¹' ({(emb k).symm y} : Set _) := by
    intro k y
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      ext ⟨j, hj⟩
      have hj' : j < k + 1 := Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hj)
      simpa [emb, Preorder.frestrictLe] using h ⟨j, hj'⟩
    · intro h i
      have hi := congrFun h ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
      simpa [emb, Preorder.frestrictLe] using congrArg Discrete.val hi
  rw [hset n x,
    ← Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _)]
  induction n with
  | zero =>
    unfold trajMeasureOfStep
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (MeasurableSet.singleton _)]
    have hpre :
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Discrete X)).symm ⁻¹'
          ({(emb 0).symm x} : Set _) = {Discrete.mk (x 0)} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hy
        have h0 := congrFun hy ⟨0, Finset.mem_Iic.mpr le_rfl⟩
        simpa [emb] using h0
      · intro hy
        ext ⟨j, hj⟩
        have hj0 : j = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp hj)
        subst hj0
        simpa [emb] using congrArg Discrete.val hy
    rw [hpre, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.map_apply]
    simp only [prefixProb]
    rw [tsum_eq_single (x 0)]
    · simp
    · intro b hb
      simp [Discrete.ext_iff, hb.symm]
  | succ n ih =>
    have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ Discrete X)
      (μ₀ := (init.map Discrete.mk).toMeasure) (κ := stepKernel step) (a := n)
    let x' : Fin (n + 1) → X := fun i ↦ x i.castSucc
    have hpre :
        Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) (n + 1) ⁻¹'
          ({(emb (n + 1)).symm x} : Set _) =
          (fun ω : ℕ → Discrete X ↦
            (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n ω, ω (n + 1))) ⁻¹'
            (({(emb n).symm x'} : Set _) ×ˢ {Discrete.mk (x (Fin.last (n + 1)))}) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · intro h
        constructor
        · ext ⟨j, hj⟩
          have hj1 : j ≤ n + 1 := Nat.le_succ_of_le (Finset.mem_Iic.mp hj)
          have h' := congrFun h ⟨j, Finset.mem_Iic.mpr hj1⟩
          simpa [emb, x', Preorder.frestrictLe] using congrArg Discrete.val h'
        · have h' := congrFun h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩
          exact Discrete.ext (by
            simpa [emb, Preorder.frestrictLe, Fin.last] using congrArg Discrete.val h')
      · rintro ⟨h1, h2⟩
        ext ⟨j, hj⟩
        have hj' : j ≤ n + 1 := Finset.mem_Iic.mp hj
        rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
        · have h' := congrFun h1 ⟨j, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hlt)⟩
          simpa [emb, x', Preorder.frestrictLe] using congrArg Discrete.val h'
        · simpa [emb, Preorder.frestrictLe, Fin.last] using congrArg Discrete.val h2
    have hmeas_pair : Measurable
        (fun ω : ℕ → Discrete X ↦
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n ω, ω (n + 1))) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
    rw [Measure.map_apply (Preorder.measurable_frestrictLe (n + 1)) (MeasurableSet.singleton _),
      hpre, ← Measure.map_apply hmeas_pair
        ((MeasurableSet.singleton _).prod (MeasurableSet.singleton _))]
    change (trajMeasureOfStep init step).map
        (fun ω ↦ (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n ω, ω (n + 1)))
        (({(emb n).symm x'} : Set _) ×ˢ {Discrete.mk (x (Fin.last (n + 1)))}) = _
    unfold trajMeasureOfStep at hmap ⊢
    rw [← hmap, Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
      lintegral_singleton]
    have ih' :
        (Kernel.trajMeasure (X := fun _ : ℕ ↦ Discrete X)
          (init.map Discrete.mk).toMeasure (stepKernel step)).map
          (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n)
          ({(emb n).symm x'} : Set _) = prefixProb init step n x' := ih x'
    rw [ih', mul_comm]
    change _ * ((step (prefixHist ((emb n).symm x')) (prefixLast ((emb n).symm x'))).map
      Discrete.mk).toMeasure {Discrete.mk (x (Fin.last (n + 1)))} = _
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), PMF.map_apply,
      tsum_eq_single (x (Fin.last (n + 1)))]
    · have hhist : prefixHist ((emb n).symm x') =
          List.ofFn (fun i : Fin n ↦ x i.castSucc.castSucc) := by
        simp only [prefixHist, emb, x', Equiv.coe_fn_symm_mk]
        congr 1
      have hlast : prefixLast ((emb n).symm x') = x (Fin.last n).castSucc := by
        simp only [prefixLast, emb, x', Equiv.coe_fn_symm_mk]
        rfl
      rw [hhist, hlast]
      simp [prefixProb, x']
    · intro b hb
      simp [Discrete.ext_iff, hb.symm]

/-- Two measures on `ℕ → Discrete X` (with `X` countable and `μ` finite) are equal if they agree on
all finite-prefix singleton cylinders. -/
theorem measure_pi_eq_of_cylinder_singleton {X : Type*} [Countable X]
    {μ ν : Measure (ℕ → Discrete X)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (x : Fin (n + 1) → X),
      μ {ω | ∀ i : Fin (n + 1), (ω i.1).val = x i} =
        ν {ω | ∀ i : Fin (n + 1), (ω i.1).val = x i}) :
    μ = ν := by
  have hP := isProjectiveMeasureFamily_map_restrict (P := μ)
    (X := fun n (ω : ℕ → Discrete X) ↦ ω n)
    (fun n ↦ (measurable_pi_apply n).aemeasurable)
  have hμ := isProjectiveLimit_map (P := μ) (X := fun n (ω : ℕ → Discrete X) ↦ ω n)
    aemeasurable_id
  have hν : IsProjectiveLimit ν
      (fun I : Finset ℕ ↦ μ.map (fun ω : ℕ → Discrete X ↦ I.restrict (fun t ↦ ω t))) := by
    rw [isProjectiveLimit_nat_iff hP]
    intro n
    apply Measure.ext_of_singleton
    intro y
    let x : Fin (n + 1) → X :=
      fun i ↦ (y ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩).val
    have hpre :
        Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n ⁻¹' ({y} : Set _) =
          {ω : ℕ → Discrete X | ∀ i : Fin (n + 1), (ω i.1).val = x i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro hω i
        have hi := congrFun hω ⟨i.1, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp i.2)⟩
        simpa [x, Preorder.frestrictLe] using congrArg Discrete.val hi
      · intro hω
        ext ⟨j, hj⟩
        have hj' : j < n + 1 := Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp hj)
        simpa [x, Preorder.frestrictLe] using hω ⟨j, hj'⟩
    have hres :
        (fun ω : ℕ → Discrete X ↦ (Finset.Iic n).restrict (fun t ↦ ω t)) =
          Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n := rfl
    rw [hres, Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _),
      Measure.map_apply (Preorder.measurable_frestrictLe n) (MeasurableSet.singleton _), hpre]
    exact (h n x).symm
  have hμ' : IsProjectiveLimit μ
      (fun I : Finset ℕ ↦ μ.map (fun ω : ℕ → Discrete X ↦ I.restrict (fun t ↦ ω t))) := by
    simpa using hμ
  exact hμ'.unique hν

/-- Expectation of a function of the initial coordinate `ω 0` under `trajMeasureOfStep`. -/
theorem integral_trajMeasureOfStep_zero {X : Type*} [Fintype X]
    (init : PMF X) (step : List X → X → PMF X) (f : X → ℝ) :
    ∫ ω, f (ω 0).val ∂(trajMeasureOfStep init step) = ∑ x : X, pmfToReal init x * f x := by
  have hmap0 :
      (trajMeasureOfStep init step).map (fun ω : ℕ → Discrete X ↦ ω 0) =
        (init.map Discrete.mk).toMeasure := by
    let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Discrete X)
    have hcomp : (fun ω : ℕ → Discrete X ↦ ω 0) =
        e ∘ Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) 0 := rfl
    rw [hcomp, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0)]
    unfold trajMeasureOfStep
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have h1 :
      ∫ ω, f (ω 0).val ∂(trajMeasureOfStep init step) =
        ∫ d : Discrete X, f d.val ∂((init.map Discrete.mk).toMeasure) := by
    rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)]
  rw [h1, PMF.integral_eq_tsum _ _ (Integrable.of_finite), tsum_fintype]
  have hmap_val : ∀ d : Discrete X, (init.map Discrete.mk) d = init d.val := by
    intro d
    rw [PMF.map_apply, tsum_eq_single d.val]
    · simp
    · intro b hb
      simp [Discrete.ext_iff, hb.symm]
  simp only [hmap_val, smul_eq_mul]
  exact Fintype.sum_equiv (discreteEquiv X) _ _ fun _ ↦ rfl

/-- One-step conditional expectation (in set-integral form over `Filtration.piLE n`) for
`trajMeasureOfStep`. -/
theorem setIntegral_trajMeasureOfStep_succ {X : Type*} [Fintype X]
    (init : PMF X) (step : List X → X → PMF X) (n : ℕ) (f : X → ℝ)
    {s : Set (ℕ → Discrete X)} (hs : MeasurableSet[Filtration.piLE n] s) :
    ∫ ω in s, f (ω (n + 1)).val ∂(trajMeasureOfStep init step) =
      ∫ ω in s,
        ∑ y : X,
          pmfToReal (step (prefixHist (Preorder.frestrictLe n ω))
            (prefixLast (Preorder.frestrictLe n ω))) y * f y
        ∂(trajMeasureOfStep init step) := by
  let μ := trajMeasureOfStep init step
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  let g : (Π _ : Finset.Iic n, Discrete X) × Discrete X → ℝ :=
    fun p ↦ (t.indicator (fun _ ↦ (1 : ℝ)) p.1) * f p.2.val
  have hg_meas : Measurable g := Measurable.of_discrete
  have hmeas_pair : Measurable
      (fun ω : ℕ → Discrete X ↦
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Discrete X) n ω, ω (n + 1))) :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hlhs :
      ∫ ω in Preorder.frestrictLe n ⁻¹' t, f (ω (n + 1)).val ∂μ =
        ∫ p, g p ∂(μ.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) := by
    rw [← integral_indicator (ht.preimage (Preorder.measurable_frestrictLe n)),
      integral_map hmeas_pair.aemeasurable hg_meas.aestronglyMeasurable]
    congr 1; ext ω
    by_cases hω : Preorder.frestrictLe n ω ∈ t <;> simp [g, hω]
  have hmap := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ Discrete X)
    (μ₀ := (init.map Discrete.mk).toMeasure) (κ := stepKernel step) (a := n)
  have hlhs' :
      ∫ p, g p ∂(μ.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) =
        ∫ h, ∫ d, g (h, d) ∂(stepKernel step n h) ∂(μ.map (Preorder.frestrictLe n)) := by
    change ∫ p, g p ∂((Kernel.trajMeasure (X := fun _ : ℕ ↦ Discrete X)
        (init.map Discrete.mk).toMeasure (stepKernel step)).map
        (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))) = _
    rw [← hmap, Measure.integral_compProd (Integrable.of_finite)]
    rfl
  rw [hlhs, hlhs', integral_map (Preorder.measurable_frestrictLe n).aemeasurable
    (Measurable.of_discrete.aestronglyMeasurable),
    ← integral_indicator (ht.preimage (Preorder.measurable_frestrictLe n))]
  congr 1; ext ω
  by_cases hω : Preorder.frestrictLe n ω ∈ t
  · simp only [Set.mem_preimage, hω, Set.indicator_of_mem, g, one_mul]
    change ∫ d : Discrete X, f d.val
        ∂((step (prefixHist (Preorder.frestrictLe n ω))
          (prefixLast (Preorder.frestrictLe n ω))).map Discrete.mk).toMeasure = _
    rw [PMF.integral_eq_tsum _ _ (Integrable.of_finite), tsum_fintype]
    have hmap_val : ∀ (p : PMF X) (d : Discrete X), (p.map Discrete.mk) d = p d.val := by
      intro p d
      rw [PMF.map_apply, tsum_eq_single d.val]
      · simp
      · intro b hb; simp [Discrete.ext_iff, hb.symm]
    simp only [hmap_val, smul_eq_mul]
    exact Fintype.sum_equiv (discreteEquiv X) _ _ fun _ ↦ rfl
  · simp [g, hω]

/-! ### Long-Run Average and Discounted Payoffs -/

/-- Partial Cesàro average of rewards up to step `N`:
`(1 / (N + 1)) * ∑_{i=0}^N r(τ i)`. -/
noncomputable def cesaroAvg {X : Type*} (r : X → ℝ) (τ : ℕ → Discrete X) (N : ℕ) : ℝ :=
  (1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.range (N + 1), r (τ i).val

/-- Long-run average (mean-payoff) of a trajectory:
`LimAvg(τ) = liminf_{N → ∞} (1 / (N + 1)) * ∑_{i=0}^N r(τ i)` (`arXiv:2312.13912`, Section 2). -/
noncomputable def limAvgPayoff {X : Type*} (r : X → ℝ) (τ : ℕ → Discrete X) : ℝ :=
  Filter.liminf (fun N ↦ cesaroAvg r τ N) atTop

/-- `γ`-discounted-sum payoff of a trajectory:
`Disc_γ(τ) = ∑'_{i=0}^∞ γ^i * r(τ i)` (`arXiv:2312.13912`, Section 2). -/
noncomputable def discPayoff {X : Type*} (r : X → ℝ) (γ : ℝ) (τ : ℕ → Discrete X) : ℝ :=
  ∑' i : ℕ, γ ^ i * r (τ i).val

/-- Expansion of `cesaroAvg`. -/
theorem cesaroAvg_eq {X : Type*} (r : X → ℝ) (τ : ℕ → Discrete X) (N : ℕ) :
    cesaroAvg r τ N = (1 / ((N : ℝ) + 1)) * ∑ i ∈ Finset.range (N + 1), r (τ i).val := by rfl

/-- Expansion of `limAvgPayoff`. -/
theorem limAvgPayoff_eq {X : Type*} (r : X → ℝ) (τ : ℕ → Discrete X) :
    limAvgPayoff r τ = Filter.liminf (fun N ↦ cesaroAvg r τ N) atTop := by rfl

/-- Expansion of `discPayoff` as a `tsum`. -/
theorem discPayoff_eq_tsum {X : Type*} (r : X → ℝ) (γ : ℝ) (τ : ℕ → Discrete X) :
    discPayoff r γ τ = ∑' i : ℕ, γ ^ i * r (τ i).val := by rfl

/-- Uniform upper bound on `|r x|` over a finite nonempty type `X`. -/
noncomputable def rewardBound {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ) : ℝ :=
  Finset.univ.sup' ⟨Classical.arbitrary X, Finset.mem_univ _⟩ (fun x ↦ |r x|)

theorem rewardBound_nonneg {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ) :
    0 ≤ rewardBound r := by
  let x₀ := Classical.arbitrary X
  exact le_trans (abs_nonneg (r x₀))
    (Finset.le_sup' (f := fun x ↦ |r x|) (Finset.mem_univ x₀))

theorem abs_le_rewardBound {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ) (x : X) :
    |r x| ≤ rewardBound r :=
  Finset.le_sup' (f := fun y ↦ |r y|) (Finset.mem_univ x)

theorem abs_cesaroAvg_le {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ)
    (τ : ℕ → Discrete X) (N : ℕ) :
    |cesaroAvg r τ N| ≤ rewardBound r := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [cesaroAvg, abs_mul, abs_of_pos (one_div_pos.mpr hpos)]
  calc
    1 / ((N : ℝ) + 1) * |∑ i ∈ Finset.range (N + 1), r (τ i).val|
      ≤ 1 / ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1), |r (τ i).val| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / ((N : ℝ) + 1) * ∑ _i ∈ Finset.range (N + 1), rewardBound r := by
        gcongr with i _; exact abs_le_rewardBound r _
    _ = rewardBound r := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hpos.ne']

theorem abs_limAvgPayoff_le {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ)
    (τ : ℕ → Discrete X) :
    |limAvgPayoff r τ| ≤ rewardBound r := by
  have hle : ∀ N, cesaroAvg r τ N ≤ rewardBound r := fun N ↦ (abs_le.mp (abs_cesaroAvg_le r τ N)).2
  have hge : ∀ N, -rewardBound r ≤ cesaroAvg r τ N := fun N ↦ (abs_le.mp (abs_cesaroAvg_le r τ N)).1
  have hbddUp : Filter.IsBoundedUnder (· ≤ ·) atTop (fun N ↦ cesaroAvg r τ N) :=
    ⟨rewardBound r, Filter.eventually_map.mpr (Eventually.of_forall hle)⟩
  have hbddLo : Filter.IsBoundedUnder (· ≥ ·) atTop (fun N ↦ cesaroAvg r τ N) :=
    ⟨-rewardBound r, Filter.eventually_map.mpr (Eventually.of_forall hge)⟩
  rw [abs_le]
  constructor
  · exact Filter.le_liminf_of_le hbddUp.isCoboundedUnder_ge (Eventually.of_forall hge)
  · exact Filter.liminf_le_of_le hbddLo fun b hb ↦ by
      obtain ⟨N, hN⟩ := hb.exists
      exact hN.trans (hle N)

@[fun_prop]
theorem measurable_cesaroAvg {X : Type*} (r : X → ℝ) (N : ℕ) :
    Measurable (fun τ : ℕ → Discrete X ↦ cesaroAvg r τ N) := by
  unfold cesaroAvg
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  exact (Measurable.of_discrete (f := fun d : Discrete X ↦ r d.val)).comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_limAvgPayoff {X : Type*} (r : X → ℝ) :
    Measurable (limAvgPayoff r) :=
  Measurable.liminf (measurable_cesaroAvg r)

theorem integrable_limAvgPayoff {X : Type*} [Finite X] [Nonempty X] (r : X → ℝ)
    (μ : Measure (ℕ → Discrete X)) [IsFiniteMeasure μ] :
    Integrable (limAvgPayoff r) μ := by
  let _ := Fintype.ofFinite X
  exact Integrable.of_bound (measurable_limAvgPayoff r).aestronglyMeasurable (rewardBound r)
    (Eventually.of_forall fun τ ↦ by simpa [Real.norm_eq_abs] using abs_limAvgPayoff_le r τ)

theorem summable_discPayoff {X : Type*} [Finite X] [Nonempty X] (r : X → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (τ : ℕ → Discrete X) :
    Summable (fun i : ℕ ↦ γ ^ i * r (τ i).val) := by
  let _ := Fintype.ofFinite X
  refine Summable.of_norm_bounded (g := fun i : ℕ ↦ γ ^ i * rewardBound r) ?_ (fun i ↦ ?_)
  · exact (summable_geometric_of_lt_one hγ0 hγ1).mul_right (rewardBound r)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 i)]
    exact mul_le_mul_of_nonneg_left (abs_le_rewardBound r _) (pow_nonneg hγ0 i)

theorem abs_discPayoff_le {X : Type*} [Fintype X] [Nonempty X] (r : X → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (τ : ℕ → Discrete X) :
    |discPayoff r γ τ| ≤ rewardBound r / (1 - γ) := by
  have hsum : Summable (fun i : ℕ ↦ γ ^ i * rewardBound r) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right (rewardBound r)
  calc
    |discPayoff r γ τ|
      = ‖∑' i : ℕ, γ ^ i * r (τ i).val‖ := by rw [discPayoff, Real.norm_eq_abs]
    _ ≤ ∑' i : ℕ, ‖γ ^ i * r (τ i).val‖ := norm_tsum_le_tsum_norm
          (summable_discPayoff r hγ0 hγ1 τ).norm
    _ ≤ ∑' i : ℕ, γ ^ i * rewardBound r := by
        refine Summable.tsum_le_tsum (fun i ↦ ?_) (summable_discPayoff r hγ0 hγ1 τ).norm hsum
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 i)]
        exact mul_le_mul_of_nonneg_left (abs_le_rewardBound r _) (pow_nonneg hγ0 i)
    _ = (∑' i : ℕ, γ ^ i) * rewardBound r := tsum_mul_right
    _ = rewardBound r / (1 - γ) := by
        rw [tsum_geometric_of_lt_one hγ0 hγ1, mul_comm, div_eq_mul_inv]

theorem discPayoff_neg {X : Type*} (r : X → ℝ) (γ : ℝ) (τ : ℕ → Discrete X) :
    discPayoff (fun x ↦ -r x) γ τ = -discPayoff r γ τ := by
  unfold discPayoff
  rw [← tsum_neg]
  congr 1; ext i; ring

theorem measurable_discPayoff {X : Type*} [Finite X] [Nonempty X] (r : X → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Measurable (discPayoff r γ) := by
  have hlim : ∀ τ : ℕ → Discrete X,
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, γ ^ i * r (τ i).val) atTop (𝓝 (discPayoff r γ τ)) :=
    fun τ ↦ (summable_discPayoff r hγ0 hγ1 τ).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (fun N ↦ ?_) (tendsto_pi_nhds.mpr hlim)
  refine Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ?_
  exact (Measurable.of_discrete (f := fun d : Discrete X ↦ r d.val)).comp (measurable_pi_apply i)

theorem integrable_discPayoff {X : Type*} [Finite X] [Nonempty X] (r : X → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : Measure (ℕ → Discrete X)) [IsFiniteMeasure μ] :
    Integrable (discPayoff r γ) μ := by
  let _ := Fintype.ofFinite X
  exact Integrable.of_bound (measurable_discPayoff r hγ0 hγ1).aestronglyMeasurable
    (rewardBound r / (1 - γ))
    (Eventually.of_forall fun τ ↦ by simpa [Real.norm_eq_abs] using abs_discPayoff_le r hγ0 hγ1 τ)

/-! ### Polytopic Robust Markov Decision Processes (RMDPs) -/

/-- A finite-state, discrete-time `(s, a)`-rectangular polytopic (or vertex-containing subset of a
polytope) robust Markov decision process `(S, A, P, r, s₀)` (`arXiv:2312.13912`, Section 2).
For each `(s, a)`, `vertices s a` is a nonempty finite set of vertex distributions contained in
`uncert s a`, and `uncert s a` lies inside the convex hull of `vertices s a` in `S → ℝ`. -/
structure PolytopicRMDP (S A : Type*) [Fintype S] [Fintype A] where
  /-- `(s, a)`-rectangular uncertainty set `P(s, a) ⊆ Δ(S)`. -/
  uncert : S → A → Set (PMF S)
  /-- Finite nonempty vertex set `V_{s, a}` of the enclosing polytope. -/
  vertices : S → A → Finset (PMF S)
  /-- Each vertex set is nonempty. -/
  vertices_nonempty : ∀ s a, (vertices s a).Nonempty
  /-- Every polytope vertex belongs to the uncertainty set (`main.tex:228`). -/
  vertices_subset : ∀ s a, (vertices s a : Set (PMF S)) ⊆ uncert s a
  /-- Every distribution in `uncert s a` lies in the convex hull of `vertices s a`. -/
  uncert_subset_convexHull :
    ∀ s a, pmfToReal '' uncert s a ⊆ convexHull ℝ (pmfToReal '' (vertices s a : Set (PMF S)))
  /-- Immediate reward function `r : S × A → ℝ`. -/
  reward : S → A → ℝ
  /-- Initial state `s₀ ∈ S`. -/
  init : S

/-- An RMDP agent policy `σ : (S × A)* × S → Δ(A)` (`arXiv:2312.13912`, Section 2). -/
@[ext]
structure AgentPolicy (S A : Type*) where
  /-- Action distribution chosen given past state-action history and current state. -/
  choose : List (S × A) → S → PMF A

/-- An agent policy is positional (memoryless) if its choice depends only on the current state. -/
def AgentPolicy.IsPositional {S A : Type*} (σ : AgentPolicy S A) : Prop :=
  ∀ h₁ h₂ s, σ.choose h₁ s = σ.choose h₂ s

/-- An agent policy is pure if it assigns probability `1` to a single action on every history. -/
def AgentPolicy.IsPure {S A : Type*} (σ : AgentPolicy S A) : Prop :=
  ∀ h s, ∃ a, σ.choose h s = PMF.pure a

/-- Pure positional agent policy `S → A` viewed as a general `AgentPolicy`. -/
noncomputable def purePosAgentPolicy {S A : Type*} (f : S → A) : AgentPolicy S A :=
  ⟨fun _ s ↦ PMF.pure (f s)⟩

/-- Action distribution of `purePosAgentPolicy`. -/
theorem purePosAgentPolicy_choose {S A : Type*} (f : S → A) (h : List (S × A)) (s : S) :
    (purePosAgentPolicy f).choose h s = PMF.pure (f s) := by rfl

theorem purePosAgentPolicy_isPositional {S A : Type*} (f : S → A) :
    (purePosAgentPolicy f).IsPositional :=
  fun _ _ _ ↦ rfl

theorem purePosAgentPolicy_isPure {S A : Type*} (f : S → A) :
    (purePosAgentPolicy f).IsPure :=
  fun _ s ↦ ⟨f s, rfl⟩

/-- An RMDP environment (adversarial) policy `π : (S × A)* × S × A → P` selecting a transition
distribution in `M.uncert s a` for each environmental history (`arXiv:2312.13912`, Section 2). -/
@[ext]
structure EnvPolicy {S A : Type*} [Fintype S] [Fintype A] (M : PolytopicRMDP S A) where
  /-- Transition distribution chosen given past history, current state, and chosen action. -/
  choose : List (S × A) → S → A → PMF S
  /-- The chosen distribution belongs to the uncertainty set `M.uncert s a`. -/
  mem_uncert : ∀ h s a, choose h s a ∈ M.uncert s a

/-- An environment policy is positional (stationary) if it depends only on `(s, a)`. -/
def EnvPolicy.IsPositional {S A : Type*} [Fintype S] [Fintype A] {M : PolytopicRMDP S A}
    (π : EnvPolicy M) : Prop :=
  ∀ h₁ h₂ s a, π.choose h₁ s a = π.choose h₂ s a

/-- An environment policy is Markovian (time-dependent) if it depends only on time `h.length`
and `(s, a)` (`arXiv:2312.13912`, Section 2). -/
def EnvPolicy.IsMarkovian {S A : Type*} [Fintype S] [Fintype A] {M : PolytopicRMDP S A}
    (π : EnvPolicy M) : Prop :=
  ∀ h₁ h₂ s a, h₁.length = h₂.length → π.choose h₁ s a = π.choose h₂ s a

/-- An environment policy is vertex-selecting if it always picks a vertex of `M.vertices s a`. -/
def EnvPolicy.IsVertex {S A : Type*} [Fintype S] [Fintype A] {M : PolytopicRMDP S A}
    (π : EnvPolicy M) : Prop :=
  ∀ h s a, π.choose h s a ∈ M.vertices s a

/-- Characterization of `EnvPolicy.IsVertex`. -/
theorem EnvPolicy.isVertex_iff {S A : Type*} [Fintype S] [Fintype A] {M : PolytopicRMDP S A}
    (π : EnvPolicy M) : π.IsVertex ↔ ∀ h s a, π.choose h s a ∈ M.vertices s a := by rfl

/-- Pure positional (stationary) environment policy in an RMDP. -/
@[ext]
structure PosEnvPolicy {S A : Type*} [Fintype S] [Fintype A] (M : PolytopicRMDP S A) where
  /-- Transition distribution selected at `(s, a)`. -/
  choose : S → A → PMF S
  /-- Membership in the uncertainty set `M.uncert s a`. -/
  mem_uncert : ∀ s a, choose s a ∈ M.uncert s a

noncomputable instance posEnvPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) : Nonempty (PosEnvPolicy M) :=
  ⟨⟨fun s a ↦ (M.vertices_nonempty s a).choose,
    fun s a ↦ M.vertices_subset s a (M.vertices_nonempty s a).choose_spec⟩⟩

/-- Embed a positional environment policy into general history-dependent environment policies. -/
def PosEnvPolicy.toEnvPolicy {S A : Type*} [Fintype S] [Fintype A] {M : PolytopicRMDP S A}
    (π : PosEnvPolicy M) : EnvPolicy M :=
  ⟨fun _ s a ↦ π.choose s a, fun _ s a ↦ π.mem_uncert s a⟩

/-- Transition distribution chosen by `PosEnvPolicy.toEnvPolicy`. -/
theorem PosEnvPolicy.toEnvPolicy_choose {S A : Type*} [Fintype S] [Fintype A]
    {M : PolytopicRMDP S A} (π : PosEnvPolicy M) (h : List (S × A)) (s : S) (a : A) :
    π.toEnvPolicy.choose h s a = π.choose s a := by rfl

theorem PosEnvPolicy.toEnvPolicy_isPositional {S A : Type*} [Fintype S] [Fintype A]
    {M : PolytopicRMDP S A} (π : PosEnvPolicy M) :
    π.toEnvPolicy.IsPositional :=
  fun _ _ _ _ ↦ rfl

theorem EnvPolicy.IsPositional.isMarkovian {S A : Type*} [Fintype S] [Fintype A]
    {M : PolytopicRMDP S A} {π : EnvPolicy M} (h : π.IsPositional) :
    π.IsMarkovian :=
  fun h₁ h₂ s a _ ↦ h h₁ h₂ s a

/-- Trajectory probability measure `ℙ^{σ, π}_{M, s₀}` of an RMDP starting from state `s₀`. -/
noncomputable def rmdpTrajMeasureFrom {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    Measure (ℕ → Discrete (S × A)) :=
  trajMeasureOfStep
    ((σ.choose [] s₀).map (fun a ↦ (s₀, a)))
    (fun h sa ↦ (π.choose h sa.1 sa.2).bind fun s' ↦
      (σ.choose (h ++ [sa]) s').map fun a' ↦ (s', a'))

/-- Trajectory probability measure `ℙ^{σ, π}_M` starting from `M.init`. -/
noncomputable def rmdpTrajMeasure {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    Measure (ℕ → Discrete (S × A)) :=
  rmdpTrajMeasureFrom M M.init σ π

instance rmdpTrajMeasureFrom_isProb {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    IsProbabilityMeasure (rmdpTrajMeasureFrom M s₀ σ π) := by
  unfold rmdpTrajMeasureFrom
  infer_instance

instance rmdpTrajMeasure_isProb {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    IsProbabilityMeasure (rmdpTrajMeasure M σ π) := by
  unfold rmdpTrajMeasure
  infer_instance

/-- Long-run average value `Val(M, σ, π)` starting from state `s₀`. -/
noncomputable def rmdpValLimAvgFrom {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) : ℝ :=
  ∫ τ, limAvgPayoff (Function.uncurry M.reward) τ ∂(rmdpTrajMeasureFrom M s₀ σ π)

/-- Long-run average value `Val(M, σ, π)` starting from `M.init`. -/
noncomputable def rmdpValLimAvg {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (σ : AgentPolicy S A) (π : EnvPolicy M) : ℝ :=
  rmdpValLimAvgFrom M M.init σ π

/-- Optimal long-run average value `Val*(M) = sup_σ inf_π Val(M, σ, π)`. -/
noncomputable def rmdpOptValLimAvg {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) : ℝ :=
  ⨆ σ : AgentPolicy S A, ⨅ π : EnvPolicy M, rmdpValLimAvg M σ π

/-- `γ`-discounted value `Val_γ(M, σ, π)` starting from state `s₀`. -/
noncomputable def rmdpValDiscFrom {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) : ℝ :=
  ∫ τ, discPayoff (Function.uncurry M.reward) γ τ ∂(rmdpTrajMeasureFrom M s₀ σ π)

/-- `γ`-discounted value `Val_γ(M, σ, π)` starting from `M.init`. -/
noncomputable def rmdpValDisc {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) (σ : AgentPolicy S A) (π : EnvPolicy M) : ℝ :=
  rmdpValDiscFrom M γ M.init σ π

/-- Optimal `γ`-discounted value `Val*_γ(M) = sup_σ inf_π Val_γ(M, σ, π)`. -/
noncomputable def rmdpOptValDisc {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) : ℝ :=
  ⨆ σ : AgentPolicy S A, ⨅ π : EnvPolicy M, rmdpValDisc M γ σ π

noncomputable instance agentPolicy_nonempty {S A : Type*} [Nonempty A] :
    Nonempty (AgentPolicy S A) :=
  ⟨purePosAgentPolicy fun _ ↦ Classical.arbitrary A⟩

noncomputable instance envPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) : Nonempty (EnvPolicy M) :=
  ⟨⟨fun _ s a ↦ (M.vertices_nonempty s a).choose,
    fun _ s a ↦ M.vertices_subset s a (M.vertices_nonempty s a).choose_spec⟩⟩

theorem rmdpTrajMeasureFrom_eq {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpTrajMeasureFrom M s₀ σ π =
      trajMeasureOfStep
        (PMF.map (fun a ↦ (s₀, a)) (σ.choose [] s₀))
        (fun h sa ↦ PMF.bind (π.choose h sa.1 sa.2) fun s' ↦
          PMF.map (fun a' ↦ (s', a')) (σ.choose (h ++ [sa]) s')) := by rfl

theorem rmdpTrajMeasure_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpTrajMeasure M σ π = rmdpTrajMeasureFrom M M.init σ π := by rfl

theorem rmdpValLimAvgFrom_eq_integral {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpValLimAvgFrom M s₀ σ π =
      ∫ τ, limAvgPayoff (Function.uncurry M.reward) τ ∂(rmdpTrajMeasureFrom M s₀ σ π) := by rfl

theorem rmdpValLimAvg_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpValLimAvg M σ π = rmdpValLimAvgFrom M M.init σ π := by rfl

theorem rmdpOptValLimAvg_eq_iSup {S A : Type*} [Fintype S] [Fintype A] (M : PolytopicRMDP S A) :
    rmdpOptValLimAvg M = ⨆ σ : AgentPolicy S A, ⨅ π : EnvPolicy M, rmdpValLimAvg M σ π := by rfl

theorem rmdpValDiscFrom_eq_integral {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpValDiscFrom M γ s₀ σ π =
      ∫ τ, discPayoff (Function.uncurry M.reward) γ τ ∂(rmdpTrajMeasureFrom M s₀ σ π) := by rfl

theorem rmdpValDisc_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    rmdpValDisc M γ σ π = rmdpValDiscFrom M γ M.init σ π := by rfl

theorem rmdpOptValDisc_eq_iSup {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (γ : ℝ) :
    rmdpOptValDisc M γ = ⨆ σ : AgentPolicy S A, ⨅ π : EnvPolicy M, rmdpValDisc M γ σ π := by rfl

/-! ### Turn-Based Stochastic Games (TBSGs) -/

/-- A finite-state, two-player, zero-sum turn-based stochastic game
`G = (S, A, isMax, avail, δ, r, s₀)` (`arXiv:2312.13912`, Section 3.1).
`isMax s = true` designates player Max (`S_max`) and `isMax s = false` designates player Min
(`S_min`); `avail s` is the nonempty finite set of actions available at state `s`. -/
structure TBSG (S A : Type*) [Fintype S] [Fintype A] where
  /-- Player ownership: `true` for Max (`S_max`), `false` for Min (`S_min`). -/
  isMax : S → Bool
  /-- Nonempty finite set of available actions at each state. -/
  avail : S → Finset A
  /-- Every state has at least one available action. -/
  avail_nonempty : ∀ s, (avail s).Nonempty
  /-- Probabilistic transition function `δ : S × A → Δ(S)`. -/
  trans : S → A → PMF S
  /-- Immediate reward function `r : S × A → ℝ`. -/
  reward : S → A → ℝ
  /-- Initial state `s₀ ∈ S`. -/
  init : S

/-- General history-dependent policy of player Max in a TBSG. -/
@[ext]
structure MaxPolicy {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) where
  /-- Action distribution chosen at a Max-history ending in `s ∈ S_max`. -/
  choose : List (S × A) → (s : S) → G.isMax s = true → PMF A
  /-- All positive-probability actions are available at `s`. -/
  support_subset : ∀ h s hs, (choose h s hs).support ⊆ (G.avail s : Set A)

/-- General history-dependent policy of player Min in a TBSG. -/
@[ext]
structure MinPolicy {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) where
  /-- Action distribution chosen at a Min-history ending in `s ∈ S_min`. -/
  choose : List (S × A) → (s : S) → G.isMax s = false → PMF A
  /-- All positive-probability actions are available at `s`. -/
  support_subset : ∀ h s hs, (choose h s hs).support ⊆ (G.avail s : Set A)

/-- Pure positional policy of player Max in a TBSG (`Σ_p`). -/
@[ext]
structure PurePosMaxPolicy {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) where
  /-- Action chosen at each Max state. -/
  act : (s : S) → G.isMax s = true → A
  /-- Chosen action is available at `s`. -/
  mem_avail : ∀ s hs, act s hs ∈ G.avail s

/-- Pure positional policy of player Min in a TBSG (`Π_p`). -/
@[ext]
structure PurePosMinPolicy {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) where
  /-- Action chosen at each Min state. -/
  act : (s : S) → G.isMax s = false → A
  /-- Chosen action is available at `s`. -/
  mem_avail : ∀ s hs, act s hs ∈ G.avail s

/-- Embed a pure positional Max policy into `MaxPolicy G`. -/
noncomputable def PurePosMaxPolicy.toMaxPolicy {S A : Type*} [Fintype S] [Fintype A] {G : TBSG S A}
    (σ : PurePosMaxPolicy G) : MaxPolicy G where
  choose _ s hs := PMF.pure (σ.act s hs)
  support_subset _ s hs := by
    intro a ha
    rw [PMF.support_pure, Set.mem_singleton_iff] at ha
    rw [ha]
    exact σ.mem_avail s hs

/-- Embed a pure positional Min policy into `MinPolicy G`. -/
noncomputable def PurePosMinPolicy.toMinPolicy {S A : Type*} [Fintype S] [Fintype A] {G : TBSG S A}
    (π : PurePosMinPolicy G) : MinPolicy G where
  choose _ s hs := PMF.pure (π.act s hs)
  support_subset _ s hs := by
    intro a ha
    rw [PMF.support_pure, Set.mem_singleton_iff] at ha
    rw [ha]
    exact π.mem_avail s hs

noncomputable instance purePosMaxPolicy_fintype {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Fintype (PurePosMaxPolicy G) := by
  classical
  exact Fintype.ofEquiv
    (Π s : {s : S // G.isMax s = true}, {a : A // a ∈ G.avail s.1})
    { toFun := fun f ↦ ⟨fun s hs ↦ (f ⟨s, hs⟩).1, fun s hs ↦ (f ⟨s, hs⟩).2⟩
      invFun := fun σ s ↦ ⟨σ.act s.1 s.2, σ.mem_avail s.1 s.2⟩
      left_inv := fun f ↦ by ext s; rfl
      right_inv := fun σ ↦ by ext s hs; rfl }

noncomputable instance purePosMinPolicy_fintype {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Fintype (PurePosMinPolicy G) := by
  classical
  exact Fintype.ofEquiv
    (Π s : {s : S // G.isMax s = false}, {a : A // a ∈ G.avail s.1})
    { toFun := fun f ↦ ⟨fun s hs ↦ (f ⟨s, hs⟩).1, fun s hs ↦ (f ⟨s, hs⟩).2⟩
      invFun := fun π s ↦ ⟨π.act s.1 s.2, π.mem_avail s.1 s.2⟩
      left_inv := fun f ↦ by ext s; rfl
      right_inv := fun π ↦ by ext s hs; rfl }

noncomputable instance purePosMaxPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Nonempty (PurePosMaxPolicy G) :=
  ⟨⟨fun s _ ↦ (G.avail_nonempty s).choose, fun s _ ↦ (G.avail_nonempty s).choose_spec⟩⟩

noncomputable instance purePosMinPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Nonempty (PurePosMinPolicy G) :=
  ⟨⟨fun s _ ↦ (G.avail_nonempty s).choose, fun s _ ↦ (G.avail_nonempty s).choose_spec⟩⟩

noncomputable instance maxPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Nonempty (MaxPolicy G) :=
  ⟨(Classical.arbitrary (PurePosMaxPolicy G)).toMaxPolicy⟩

noncomputable instance minPolicy_nonempty {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : Nonempty (MinPolicy G) :=
  ⟨(Classical.arbitrary (PurePosMinPolicy G)).toMinPolicy⟩

theorem PurePosMaxPolicy.toMaxPolicy_choose {S A : Type*} [Fintype S] [Fintype A]
    {G : TBSG S A} (σ : PurePosMaxPolicy G) (h : List (S × A)) (s : S) (hs : G.isMax s = true) :
    σ.toMaxPolicy.choose h s hs = PMF.pure (σ.act s hs) := by rfl

theorem PurePosMinPolicy.toMinPolicy_choose {S A : Type*} [Fintype S] [Fintype A]
    {G : TBSG S A} (π : PurePosMinPolicy G) (h : List (S × A)) (s : S) (hs : G.isMax s = false) :
    π.toMinPolicy.choose h s hs = PMF.pure (π.act s hs) := by rfl

/-- Combined action distribution at history `h` and state `s` under Max policy `σ` and Min
policy `π`. -/
def tbsgActionDist {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : MaxPolicy G) (π : MinPolicy G) (h : List (S × A)) (s : S) : PMF A :=
  match hs : G.isMax s with
  | true => σ.choose h s hs
  | false => π.choose h s hs

theorem tbsgActionDist_of_isMax {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : MaxPolicy G) (π : MinPolicy G) (h : List (S × A)) (s : S) (hs : G.isMax s = true) :
    tbsgActionDist G σ π h s = σ.choose h s hs := by
  unfold tbsgActionDist
  split
  · rfl
  · rename_i hfalse; rw [hs] at hfalse; cases hfalse

theorem tbsgActionDist_of_isMin {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : MaxPolicy G) (π : MinPolicy G) (h : List (S × A)) (s : S) (hs : G.isMax s = false) :
    tbsgActionDist G σ π h s = π.choose h s hs := by
  unfold tbsgActionDist
  split
  · rename_i htrue; rw [hs] at htrue; cases htrue
  · rfl

/-- Combined pure positional action at state `s`. -/
def tbsgPureAction {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) : A :=
  match hs : G.isMax s with
  | true => σ.act s hs
  | false => π.act s hs

theorem tbsgPureAction_of_isMax {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) (hs : G.isMax s = true) :
    tbsgPureAction G σ π s = σ.act s hs := by
  unfold tbsgPureAction
  split
  · rfl
  · rename_i hfalse; rw [hs] at hfalse; cases hfalse

theorem tbsgPureAction_of_isMin {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) (hs : G.isMax s = false) :
    tbsgPureAction G σ π s = π.act s hs := by
  unfold tbsgPureAction
  split
  · rename_i htrue; rw [hs] at htrue; cases htrue
  · rfl

theorem tbsgPureAction_mem_avail {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (s : S) :
    tbsgPureAction G σ π s ∈ G.avail s := by
  unfold tbsgPureAction
  split
  · exact σ.mem_avail s _
  · exact π.mem_avail s _

theorem tbsgActionDist_purePos {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A)
    (σ : PurePosMaxPolicy G) (π : PurePosMinPolicy G) (h : List (S × A)) (s : S) :
    tbsgActionDist G σ.toMaxPolicy π.toMinPolicy h s = PMF.pure (tbsgPureAction G σ π s) := by
  unfold tbsgActionDist tbsgPureAction
  split <;> rfl

/-- Trajectory probability measure `ℙ^{σ, π}_{G, s₀}` of a TBSG starting from state `s₀`. -/
noncomputable def tbsgTrajMeasureFrom {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    Measure (ℕ → Discrete (S × A)) :=
  trajMeasureOfStep
    ((tbsgActionDist G σ π [] s₀).map (fun a ↦ (s₀, a)))
    (fun h sa ↦ (G.trans sa.1 sa.2).bind fun s' ↦
      (tbsgActionDist G σ π (h ++ [sa]) s').map fun a' ↦ (s', a'))

/-- Trajectory probability measure `ℙ^{σ, π}_G` starting from `G.init`. -/
noncomputable def tbsgTrajMeasure {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (σ : MaxPolicy G) (π : MinPolicy G) :
    Measure (ℕ → Discrete (S × A)) :=
  tbsgTrajMeasureFrom G G.init σ π

instance tbsgTrajMeasureFrom_isProb {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    IsProbabilityMeasure (tbsgTrajMeasureFrom G s₀ σ π) := by
  unfold tbsgTrajMeasureFrom
  infer_instance

instance tbsgTrajMeasure_isProb {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (σ : MaxPolicy G) (π : MinPolicy G) :
    IsProbabilityMeasure (tbsgTrajMeasure G σ π) := by
  unfold tbsgTrajMeasure
  infer_instance

/-- Long-run average value `Val(G, σ, π)` starting from state `s₀`. -/
noncomputable def tbsgValLimAvgFrom {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) : ℝ :=
  ∫ τ, limAvgPayoff (Function.uncurry G.reward) τ ∂(tbsgTrajMeasureFrom G s₀ σ π)

/-- Long-run average value `Val(G, σ, π)` starting from `G.init`. -/
noncomputable def tbsgValLimAvg {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (σ : MaxPolicy G) (π : MinPolicy G) : ℝ :=
  tbsgValLimAvgFrom G G.init σ π

/-- Optimal long-run average value `Val*(G) = sup_σ inf_π Val(G, σ, π)`. -/
noncomputable def tbsgOptValLimAvg {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) : ℝ :=
  ⨆ σ : MaxPolicy G, ⨅ π : MinPolicy G, tbsgValLimAvg G σ π

/-- `γ`-discounted value `Val_γ(G, σ, π)` starting from state `s₀`. -/
noncomputable def tbsgValDiscFrom {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) : ℝ :=
  ∫ τ, discPayoff (Function.uncurry G.reward) γ τ ∂(tbsgTrajMeasureFrom G s₀ σ π)

/-- `γ`-discounted value `Val_γ(G, σ, π)` starting from `G.init`. -/
noncomputable def tbsgValDisc {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) (σ : MaxPolicy G) (π : MinPolicy G) : ℝ :=
  tbsgValDiscFrom G γ G.init σ π

/-- Optimal `γ`-discounted value `Val*_γ(G) = sup_σ inf_π Val_γ(G, σ, π)`. -/
noncomputable def tbsgOptValDisc {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) : ℝ :=
  ⨆ σ : MaxPolicy G, ⨅ π : MinPolicy G, tbsgValDisc G γ σ π

theorem tbsgTrajMeasureFrom_eq {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgTrajMeasureFrom G s₀ σ π =
      trajMeasureOfStep
        (PMF.map (fun a ↦ (s₀, a)) (tbsgActionDist G σ π [] s₀))
        (fun h sa ↦ PMF.bind (G.trans sa.1 sa.2) fun s' ↦
          PMF.map (fun a' ↦ (s', a')) (tbsgActionDist G σ π (h ++ [sa]) s')) := by rfl

theorem tbsgTrajMeasure_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgTrajMeasure G σ π = tbsgTrajMeasureFrom G G.init σ π := by rfl

theorem tbsgValLimAvgFrom_eq_integral {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgValLimAvgFrom G s₀ σ π =
      ∫ τ, limAvgPayoff (Function.uncurry G.reward) τ ∂(tbsgTrajMeasureFrom G s₀ σ π) := by rfl

theorem tbsgValLimAvg_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgValLimAvg G σ π = tbsgValLimAvgFrom G G.init σ π := by rfl

theorem tbsgOptValLimAvg_eq_iSup {S A : Type*} [Fintype S] [Fintype A] (G : TBSG S A) :
    tbsgOptValLimAvg G = ⨆ σ : MaxPolicy G, ⨅ π : MinPolicy G, tbsgValLimAvg G σ π := by rfl

theorem tbsgValDiscFrom_eq_integral {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgValDiscFrom G γ s₀ σ π =
      ∫ τ, discPayoff (Function.uncurry G.reward) γ τ ∂(tbsgTrajMeasureFrom G s₀ σ π) := by rfl

theorem tbsgValDisc_eq_from {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) (σ : MaxPolicy G) (π : MinPolicy G) :
    tbsgValDisc G γ σ π = tbsgValDiscFrom G γ G.init σ π := by rfl

theorem tbsgOptValDisc_eq_iSup {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (γ : ℝ) :
    tbsgOptValDisc G γ = ⨆ σ : MaxPolicy G, ⨅ π : MinPolicy G, tbsgValDisc G γ σ π := by rfl

/-! ### Value Boundedness Lemmas -/

theorem abs_tbsgValLimAvgFrom_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (G : TBSG S A) (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    |tbsgValLimAvgFrom G s₀ σ π| ≤
      have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
      rewardBound (Function.uncurry G.reward) := by
  have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
  rw [tbsgValLimAvgFrom]
  calc
    |∫ τ, limAvgPayoff (Function.uncurry G.reward) τ ∂tbsgTrajMeasureFrom G s₀ σ π|
      ≤ ∫ τ, |limAvgPayoff (Function.uncurry G.reward) τ| ∂tbsgTrajMeasureFrom G s₀ σ π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _τ, rewardBound (Function.uncurry G.reward) ∂tbsgTrajMeasureFrom G s₀ σ π :=
        integral_mono (integrable_limAvgPayoff _ _).abs (integrable_const _)
          (fun τ ↦ abs_limAvgPayoff_le _ τ)
    _ = rewardBound (Function.uncurry G.reward) := by simp

theorem abs_tbsgValDiscFrom_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (G : TBSG S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : MaxPolicy G) (π : MinPolicy G) :
    |tbsgValDiscFrom G γ s₀ σ π| ≤
      have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
      rewardBound (Function.uncurry G.reward) / (1 - γ) := by
  have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
  rw [tbsgValDiscFrom]
  calc
    |∫ τ, discPayoff (Function.uncurry G.reward) γ τ ∂tbsgTrajMeasureFrom G s₀ σ π|
      ≤ ∫ τ, |discPayoff (Function.uncurry G.reward) γ τ| ∂tbsgTrajMeasureFrom G s₀ σ π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _τ, rewardBound (Function.uncurry G.reward) / (1 - γ)
          ∂tbsgTrajMeasureFrom G s₀ σ π :=
        integral_mono (integrable_discPayoff _ hγ0 hγ1 _).abs (integrable_const _)
          (fun τ ↦ abs_discPayoff_le _ hγ0 hγ1 τ)
    _ = rewardBound (Function.uncurry G.reward) / (1 - γ) := by simp

theorem abs_rmdpValLimAvgFrom_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    |rmdpValLimAvgFrom M s₀ σ π| ≤
      have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
      rewardBound (Function.uncurry M.reward) := by
  have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
  rw [rmdpValLimAvgFrom]
  calc
    |∫ τ, limAvgPayoff (Function.uncurry M.reward) τ ∂rmdpTrajMeasureFrom M s₀ σ π|
      ≤ ∫ τ, |limAvgPayoff (Function.uncurry M.reward) τ| ∂rmdpTrajMeasureFrom M s₀ σ π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _τ, rewardBound (Function.uncurry M.reward) ∂rmdpTrajMeasureFrom M s₀ σ π :=
        integral_mono (integrable_limAvgPayoff _ _).abs (integrable_const _)
          (fun τ ↦ abs_limAvgPayoff_le _ τ)
    _ = rewardBound (Function.uncurry M.reward) := by simp

theorem abs_rmdpValDiscFrom_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s₀ : S) (σ : AgentPolicy S A) (π : EnvPolicy M) :
    |rmdpValDiscFrom M γ s₀ σ π| ≤
      have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
      rewardBound (Function.uncurry M.reward) / (1 - γ) := by
  have _ : Nonempty (S × A) := ⟨(s₀, Classical.arbitrary A)⟩
  rw [rmdpValDiscFrom]
  calc
    |∫ τ, discPayoff (Function.uncurry M.reward) γ τ ∂rmdpTrajMeasureFrom M s₀ σ π|
      ≤ ∫ τ, |discPayoff (Function.uncurry M.reward) γ τ| ∂rmdpTrajMeasureFrom M s₀ σ π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _τ, rewardBound (Function.uncurry M.reward) / (1 - γ)
          ∂rmdpTrajMeasureFrom M s₀ σ π :=
        integral_mono (integrable_discPayoff _ hγ0 hγ1 _).abs (integrable_const _)
          (fun τ ↦ abs_discPayoff_le _ hγ0 hγ1 τ)
    _ = rewardBound (Function.uncurry M.reward) / (1 - γ) := by simp

/-! ### RMDP-to-TBSG Reduction (Section 3.2 and Appendix C) -/

/-- State space `S^{G_M} = S ⊕ (S × A)` of the TBSG induced by an RMDP (`main.tex:279`). -/
abbrev InducedState (S A : Type*) := S ⊕ (S × A)

/-- Action space `A^{G_M} = A ⊕ ⋃_{(s,a)} V_{s,a}` of the TBSG induced by `M` (`main.tex:282`). -/
abbrev InducedAction {S A : Type*} [Fintype S] [Fintype A] (M : PolytopicRMDP S A) :=
  A ⊕ (Σ p : S × A, {v : PMF S // v ∈ M.vertices p.1 p.2})

/-- The TBSG `G_M` induced by a polytopic RMDP `M` for the long-run average objective
(`arXiv:2312.13912`, Section 3.2, lines 277–308). -/
noncomputable def inducedTBSG {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : TBSG (InducedState S A) (InducedAction M) where
  isMax
    | Sum.inl _ => true
    | Sum.inr _ => false
  avail
    | Sum.inl _ => Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    | Sum.inr sa =>
        (M.vertices sa.1 sa.2).attach.map
          ⟨fun v ↦ Sum.inr ⟨sa, v⟩, fun _ _ h ↦ by
            cases h; rfl⟩
  avail_nonempty
    | Sum.inl _ => ⟨Sum.inl (Classical.arbitrary A), by simp⟩
    | Sum.inr sa =>
        let ⟨v, hv⟩ := M.vertices_nonempty sa.1 sa.2
        ⟨Sum.inr ⟨sa, ⟨v, hv⟩⟩, Finset.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
  trans
    | Sum.inl s, Sum.inl a => PMF.pure (Sum.inr (s, a))
    | Sum.inr _, Sum.inr ⟨_, ⟨v, _⟩⟩ => v.map Sum.inl
    | _, _ => PMF.pure (Sum.inl M.init)
  reward
    | Sum.inl s, Sum.inl a => 2 * M.reward s a
    | _, _ => 0
  init := Sum.inl M.init

/-- The modified TBSG `G^{disc}_M` induced by `M` for the discounted-sum objective (omitting the
reward doubling factor `2`, `arXiv:2312.13912`, Appendix C, line 821). -/
noncomputable def inducedDiscTBSG {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : TBSG (InducedState S A) (InducedAction M) where
  isMax := (inducedTBSG M).isMax
  avail := (inducedTBSG M).avail
  avail_nonempty := (inducedTBSG M).avail_nonempty
  trans := (inducedTBSG M).trans
  reward
    | Sum.inl s, Sum.inl a => M.reward s a
    | _, _ => 0
  init := Sum.inl M.init

/-- Max ownership of `Sum.inl s` in `inducedTBSG M`. -/
theorem inducedTBSG_isMax_inl {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s : S) : (inducedTBSG M).isMax (Sum.inl s) = true := by rfl

/-- Min ownership of `Sum.inr sa` in `inducedTBSG M`. -/
theorem inducedTBSG_isMax_inr {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (sa : S × A) : (inducedTBSG M).isMax (Sum.inr sa) = false := by rfl

/-- Available actions at a Max state `Sum.inl s` in `inducedTBSG M`. -/
theorem inducedTBSG_avail_inl {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s : S) :
    (inducedTBSG M).avail (Sum.inl s) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by rfl

/-- Characterization of available actions at a Min state `Sum.inr sa` in `inducedTBSG M`. -/
theorem inducedTBSG_avail_inr {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (sa : S × A) (x : InducedAction M) :
    x ∈ (inducedTBSG M).avail (Sum.inr sa) ↔
      ∃ v : {v : PMF S // v ∈ M.vertices sa.1 sa.2}, x = Sum.inr ⟨sa, v⟩ := by
  simp [inducedTBSG, eq_comm]
  rfl

/-- Transition from a Max state `Sum.inl s` on `Sum.inl a` in `inducedTBSG M`. -/
theorem inducedTBSG_trans_inl {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s : S) (a : A) :
    (inducedTBSG M).trans (Sum.inl s) (Sum.inl a) = PMF.pure (Sum.inr (s, a)) := by rfl

/-- Transition from a Min state `Sum.inr sa` in `inducedTBSG M`. -/
theorem inducedTBSG_trans_inr {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (sa p : S × A) (v : {v : PMF S // v ∈ M.vertices p.1 p.2}) :
    (inducedTBSG M).trans (Sum.inr sa) (Sum.inr ⟨p, v⟩) = PMF.map Sum.inl v.1 := by rfl

/-- Reward at a Max state `Sum.inl s` on `Sum.inl a` in `inducedTBSG M`. -/
theorem inducedTBSG_reward_inl {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s : S) (a : A) :
    (inducedTBSG M).reward (Sum.inl s) (Sum.inl a) = 2 * M.reward s a := by rfl

/-- Reward at a Min state `Sum.inr sa` in `inducedTBSG M`. -/
theorem inducedTBSG_reward_inr {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (sa : S × A) (x : InducedAction M) :
    (inducedTBSG M).reward (Sum.inr sa) x = 0 := by rfl

/-- Initial state of `inducedTBSG M`. -/
theorem inducedTBSG_init {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : (inducedTBSG M).init = Sum.inl M.init := by rfl

/-- Ownership of states in `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_isMax {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : (inducedDiscTBSG M).isMax = (inducedTBSG M).isMax := by rfl

/-- Available actions in `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_avail {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : (inducedDiscTBSG M).avail = (inducedTBSG M).avail := by rfl

/-- Transition kernel in `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_trans {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : (inducedDiscTBSG M).trans = (inducedTBSG M).trans := by rfl

/-- Reward at a Max state `Sum.inl s` on `Sum.inl a` in `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_reward_inl {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (s : S) (a : A) :
    (inducedDiscTBSG M).reward (Sum.inl s) (Sum.inl a) = M.reward s a := by rfl

/-- Reward at a Min state `Sum.inr sa` in `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_reward_inr {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) (sa : S × A) (x : InducedAction M) :
    (inducedDiscTBSG M).reward (Sum.inr sa) x = 0 := by rfl

/-- Initial state of `inducedDiscTBSG M`. -/
theorem inducedDiscTBSG_init {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : PolytopicRMDP S A) : (inducedDiscTBSG M).init = Sum.inl M.init := by rfl

/-! ### Underlying Undirected Graphs (Appendix D) -/

/-- Underlying undirected graph of a polytopic RMDP `M`: two distinct states `u ≠ v` are adjacent
if some action `a` and some distribution `d ∈ M.uncert u a` (or vice versa) assigns positive
transition probability to the other (`arXiv:2312.13912`, Section 3.3 & Appendix D). -/
def PolytopicRMDP.underlyingGraph {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) : SimpleGraph S where
  Adj u v :=
    u ≠ v ∧
      ((∃ a : A, ∃ d ∈ M.uncert u a, d v ≠ 0) ∨ (∃ a : A, ∃ d ∈ M.uncert v a, d u ≠ 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Underlying undirected graph of a TBSG `G`: two distinct states `u ≠ v` are adjacent if some
available action transitions between them with positive probability (`arXiv:2312.13912`,
Appendix D). -/
def TBSG.underlyingGraph {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) : SimpleGraph S where
  Adj u v :=
    u ≠ v ∧
      ((∃ a ∈ G.avail u, G.trans u a v ≠ 0) ∨ (∃ a ∈ G.avail v, G.trans v a u ≠ 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `PolytopicRMDP.underlyingGraph`. -/
theorem PolytopicRMDP.underlyingGraph_adj_iff {S A : Type*} [Fintype S] [Fintype A]
    (M : PolytopicRMDP S A) (u v : S) :
    M.underlyingGraph.Adj u v ↔
      u ≠ v ∧
        ((∃ a : A, ∃ d ∈ M.uncert u a, d v ≠ 0) ∨
          (∃ a : A, ∃ d ∈ M.uncert v a, d u ≠ 0)) := by rfl

/-- Adjacency characterization for `TBSG.underlyingGraph`. -/
theorem TBSG.underlyingGraph_adj_iff {S A : Type*} [Fintype S] [Fintype A]
    (G : TBSG S A) (u v : S) :
    G.underlyingGraph.Adj u v ↔
      u ≠ v ∧
        ((∃ a ∈ G.avail u, G.trans u a v ≠ 0) ∨
          (∃ a ∈ G.avail v, G.trans v a u ≠ 0)) := by rfl

end Papers.arxiv_2312_13912
