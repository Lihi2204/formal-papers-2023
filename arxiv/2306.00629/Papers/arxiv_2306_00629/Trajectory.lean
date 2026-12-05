module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Schlaginhaufen and Maryam Kamgarpour, "Identifiability and Generalizability in Constrained
Inverse Reinforcement Learning", arXiv:2306.00629 (v1), https://arxiv.org/abs/2306.00629. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_00629.CMDP
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Trajectory Probability Measures and Discounted Occupancy Measures

Formalization of finite-horizon trajectory distributions, the infinite-horizon Ionescu–Tulcea
trajectory probability measure $\mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}}$, the
discounted state-action occupancy measure $\boldsymbol{\mu}^{\boldsymbol{\pi}}$, expectation
rewriting via inner products, and Bellman flow feasibility from Sections 2 and 3.1 of Schlaginhaufen
and Kamgarpour, "Identifiability and Generalizability in Constrained Inverse Reinforcement Learning"
(`arXiv:2306.00629v1`).

## Main declarations

- `Papers.arxiv_2306_00629.stepKernel`, `Papers.arxiv_2306_00629.stepPMF`,
  `Papers.arxiv_2306_00629.trajPMF`, `Papers.arxiv_2306_00629.trajMeasure`: finite-horizon and
  Ionescu–Tulcea infinite-horizon trajectory distributions
  $\mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}}$.
- `Papers.arxiv_2306_00629.occupancyMeasure`,
  `Papers.arxiv_2306_00629.occupancyMeasure_apply_eq_tsum`,
  `Papers.arxiv_2306_00629.integral_tsum_discounted_eq_inner_occupancy`,
  `Papers.arxiv_2306_00629.occupancyMeasure_mem_bellmanFlowSet`: discounted state-action
  occupancy measures $\boldsymbol{\mu}^{\boldsymbol{\pi}}$ and membership in $\mathcal{M}$.

## Source correspondence

- Section 2 (`\label{sec:background}`, `\eqref{eq:cmdp_policy}`): `stepKernel`, `stepPMF`,
  `trajPMF`, `trajMeasure`, `trajMeasure_map_eval`.
- Section 3.1 (`\label{sec:convex_viewpoint}`, `\eqref{eq:bellman_flow}`): `occupancyMeasure`,
  `occupancyMeasure_apply_eq_tsum`, `integral_tsum_discounted_eq_inner_occupancy`,
  `occupancyMeasure_mem_bellmanFlowSet`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2306_00629

/-! ### Trajectory Distributions and Occupancy Measures -/

section TrajectoriesAndOccupancy

variable {S A : Type*}

/-- One-step state-action transition kernel `(s, a) ↦ (s', a')` under `P` and `π`. -/
def stepKernel (P : S → A → PMF S) (π : S → PMF A) (sa : S × A) : PMF (S × A) :=
  (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a')

/-- Definitional unfolding of `stepKernel`. -/
lemma stepKernel_def (P : S → A → PMF S) (π : S → PMF A) (sa : S × A) :
    stepKernel P π sa = (P sa.1 sa.2).bind fun s' ↦ (π s').map fun a' ↦ (s', a') := rfl

/-- Evaluation formula for `stepKernel`. -/
@[simp, grind =] lemma stepKernel_apply [Finite S] [Finite A]
    (P : S → A → PMF S) (π : S → PMF A) (sa sa' : S × A) :
    stepKernel P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype A
  simp only [stepKernel, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.ext_iff]
  have hinner : ∀ s' : S,
      (∑ a' : A, if sa'.1 = s' ∧ sa'.2 = a' then π s' a' else 0) =
        if sa'.1 = s' then π s' sa'.2 else 0 := fun s' ↦ by
    by_cases hs : sa'.1 = s'
    · simp [hs, Finset.sum_ite_eq]
    · simp [hs]
  simp_rw [hinner]
  simp

/-- Marginal distribution of `(s_t, a_t)` at step `t : ℕ` starting from `ν₀` under policy `π`. -/
def stepPMF (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) : ℕ → PMF (S × A)
  | 0 => ν₀.bind fun s ↦ (π s).map fun a ↦ (s, a)
  | t + 1 => (stepPMF P ν₀ π t).bind (stepKernel P π)

/-- Initial distribution `stepPMF P ν₀ π 0`. -/
lemma stepPMF_zero (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    stepPMF P ν₀ π 0 = ν₀.bind fun s ↦ (π s).map fun a ↦ (s, a) := rfl

/-- Transition step recurrence for `stepPMF`. -/
lemma stepPMF_succ (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) (t : ℕ) :
    stepPMF P ν₀ π (t + 1) = (stepPMF P ν₀ π t).bind (stepKernel P π) := rfl

/-- Initial distribution `stepPMF P ν₀ π 0` at `(s, a)`. -/
@[simp, grind =] lemma stepPMF_zero_apply [Finite S] [Finite A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) (sa : S × A) :
    stepPMF P ν₀ π 0 sa = ν₀ sa.1 * π sa.1 sa.2 := by
  classical
  cases nonempty_fintype S
  cases nonempty_fintype A
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.ext_iff]
  have hinner : ∀ s : S,
      (∑ a : A, if sa.1 = s ∧ sa.2 = a then π s a else 0) =
        if sa.1 = s then π s sa.2 else 0 := fun s ↦ by
    by_cases hs : sa.1 = s
    · simp [hs, Finset.sum_ite_eq]
    · simp [hs]
  simp_rw [hinner]
  simp

/-- Step transition recurrence `stepPMF P ν₀ π (t + 1)` at `sa'`. -/
@[simp, grind =] lemma stepPMF_succ_apply [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) (t : ℕ) (sa' : S × A) :
    stepPMF P ν₀ π (t + 1) sa' =
      ∑ sa : S × A, stepPMF P ν₀ π t sa * P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by
  simp only [stepPMF, PMF.bind_apply, stepKernel_apply, tsum_fintype, mul_assoc]

private lemma stepPMF_apply_eq_sum_mul [Finite S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) (π : S → PMF A) :
    ∀ (t : ℕ) (s : S) (a : A),
      stepPMF P ν₀ π t (s, a) = (∑ a' : A, stepPMF P ν₀ π t (s, a')) * π s a
  | 0, s, a => by
    classical
    cases nonempty_fintype S
    simp only [stepPMF_zero_apply, ← Finset.mul_sum]
    have hπ : ∑ b : A, π s b = 1 := (tsum_fintype _).symm.trans (PMF.tsum_coe _)
    rw [hπ, mul_one]
  | t + 1, s, a => by
    cases nonempty_fintype S
    simp only [stepPMF_succ_apply, ← Finset.sum_mul, ← Finset.mul_sum]
    nth_rw 1 [← mul_one (∑ sa : S × A, stepPMF P ν₀ π t sa * P sa.1 sa.2 s)]
    congr 2
    exact ((tsum_fintype (π s)).symm.trans (PMF.tsum_coe (π s))).symm

/-- Finite-horizon trajectory PMF over $(s_0, a_0, \dots, s_T, a_T)$ of length $T + 1$. -/
def trajPMF (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    (T : ℕ) → PMF (Fin (T + 1) → S × A)
  | 0 => (stepPMF P ν₀ π 0).map (fun sa _ ↦ sa)
  | T + 1 =>
    (trajPMF P ν₀ π T).bind fun ω ↦
      (stepKernel P π (ω (Fin.last T))).map fun sa' ↦ Fin.snoc ω sa'

/-- Length-one base case of `trajPMF`. -/
@[simp, grind =] lemma trajPMF_zero (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    trajPMF P ν₀ π 0 = (stepPMF P ν₀ π 0).map (fun sa _ ↦ sa) := rfl

/-- Horizon-extension step of `trajPMF`. -/
@[simp, grind =] lemma trajPMF_succ (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) (T : ℕ) :
    trajPMF P ν₀ π (T + 1) = (trajPMF P ν₀ π T).bind fun ω ↦
      (stepKernel P π (ω (Fin.last T))).map fun sa' ↦ Fin.snoc ω sa' := rfl

/-- Marginal distribution of coordinate `t : Fin (T + 1)` under `trajPMF P ν₀ π T` equals
`stepPMF P ν₀ π t.1`. -/
theorem trajPMF_map_coord (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    ∀ (T : ℕ) (t : Fin (T + 1)), (trajPMF P ν₀ π T).map (fun ω ↦ ω t) = stepPMF P ν₀ π t.1
  | 0, t => by
    have ht : t = 0 := Fin.eq_zero t
    subst ht
    simp only [trajPMF, PMF.map_comp, Function.comp_def, Fin.val_zero]
    exact PMF.map_id _
  | T + 1, t => by
    have ih := trajPMF_map_coord P ν₀ π T
    rw [trajPMF, PMF.map_bind]
    by_cases h : t.1 ≤ T
    · let t' : Fin (T + 1) := ⟨t.1, Nat.lt_succ_of_le h⟩
      have ht : t = t'.castSucc := by ext; rfl
      have hmap : ∀ ω : Fin (T + 1) → S × A,
          ((stepKernel P π (ω (Fin.last T))).map fun sa' ↦ Fin.snoc ω sa').map
              (fun ω' : Fin (T + 2) → S × A ↦ ω' t) =
            PMF.pure (ω t') := fun ω ↦ by
        have hsnoc : ((fun ω' : Fin (T + 2) → S × A ↦ ω' t) ∘
            fun sa' ↦ Fin.snoc ω sa') = Function.const (S × A) (ω t') := funext fun sa' ↦ by
          dsimp
          rw [ht, Fin.snoc_castSucc]
        exact (PMF.map_comp (fun sa' ↦ Fin.snoc ω sa')
          (stepKernel P π (ω (Fin.last T))) (fun ω' : Fin (T + 2) → S × A ↦ ω' t)).trans
          (hsnoc ▸ PMF.map_const (stepKernel P π (ω (Fin.last T))) (ω t'))
      have hbind : ((trajPMF P ν₀ π T).bind fun a : Fin (T + 1) → S × A ↦
          PMF.map (fun ω : Fin (T + 2) → S × A ↦ ω t)
            (PMF.map (fun sa' ↦ Fin.snoc a sa') (stepKernel P π (a (Fin.last T))))) =
          (trajPMF P ν₀ π T).bind fun a ↦ PMF.pure (a t') :=
        congr_arg (PMF.bind (trajPMF P ν₀ π T)) (funext hmap)
      exact hbind.trans (ih t')
    · have ht : t = Fin.last (T + 1) := Fin.ext (by simp; omega)
      have hsnoc : ∀ ω : Fin (T + 1) → S × A,
          ((fun ω' : Fin (T + 2) → S × A ↦ ω' t) ∘ fun sa' ↦ Fin.snoc ω sa') = id :=
        fun ω ↦ funext fun sa' ↦ by
          dsimp
          rw [ht, Fin.snoc_last]
      simp_rw [PMF.map_comp, hsnoc, PMF.map_id]
      have hlast : (stepPMF P ν₀ π (Fin.last T).1).bind (stepKernel P π) =
          stepPMF P ν₀ π (T + 1) := rfl
      have ht1 : t.1 = T + 1 := by omega
      rw [ht1, ← hlast, ← ih (Fin.last T), PMF.bind_map]
      rfl

/-- Measurable equivalence between `(i : Finset.Iic 0) → X` and `X`. -/
def piIicZeroEquiv (X : Type*) [MeasurableSpace X] :
    ((i : ↥(Finset.Iic 0)) → X) ≃ᵐ X where
  toFun f := f ⟨0, Finset.mem_Iic.2 le_rfl⟩
  invFun x _ := x
  left_inv f := by
    ext ⟨i, hi⟩
    have hi0 : i = 0 := Nat.le_zero.1 (Finset.mem_Iic.1 hi)
    subst hi0
    rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.2 fun _ ↦ measurable_id

/-- Forward evaluation of `piIicZeroEquiv`. -/
@[simp, grind =] lemma piIicZeroEquiv_apply (X : Type*) [MeasurableSpace X]
    (f : (i : ↥(Finset.Iic 0)) → X) :
    piIicZeroEquiv X f = f ⟨0, Finset.mem_Iic.2 le_rfl⟩ := rfl

/-- Inverse evaluation of `piIicZeroEquiv`. -/
@[simp, grind =] lemma piIicZeroEquiv_symm_apply (X : Type*) [MeasurableSpace X] (x : X)
    (i : ↥(Finset.Iic 0)) : (piIicZeroEquiv X).symm x i = x := rfl

/-- One-step Ionescu–Tulcea transition kernel on history `(i : Finset.Iic n) → S × A` into
`S × A`. -/
def mdpKernel [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (π : S → PMF A) (n : ℕ) :
    Kernel ((i : ↥(Finset.Iic n)) → S × A) (S × A) :=
  Kernel.ofFunOfCountable fun hist ↦
    (stepKernel P π (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure

/-- Definitional unfolding of `mdpKernel`. -/
lemma mdpKernel_def [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (π : S → PMF A) (n : ℕ) :
    mdpKernel P π n = Kernel.ofFunOfCountable fun hist ↦
      (stepKernel P π (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure := rfl

/-- Fiber evaluation of `mdpKernel`. -/
@[simp, grind =] lemma mdpKernel_apply [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (π : S → PMF A) (n : ℕ) (hist : (i : ↥(Finset.Iic n)) → S × A) :
    mdpKernel P π n hist = (stepKernel P π (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure := rfl

/-- `mdpKernel P π n` is a Markov kernel. -/
instance instIsMarkovKernelMdpKernel [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (π : S → PMF A) (n : ℕ) :
    IsMarkovKernel (mdpKernel P π n) :=
  ⟨fun hist ↦ by
    change IsProbabilityMeasure (stepKernel P π (hist ⟨n, Finset.mem_Iic.2 le_rfl⟩)).toMeasure
    infer_instance⟩

/-- Infinite-horizon trajectory probability measure
$\mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}}$ on
$(\mathcal{S} \times \mathcal{A})^{\mathbb{N}}$ via Ionescu–Tulcea extension. -/
def trajMeasure [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) : Measure (ℕ → S × A) :=
  (Kernel.traj (X := fun _ ↦ S × A) (mdpKernel P π) 0) ∘ₘ
    ((stepPMF P ν₀ π 0).toMeasure.map (piIicZeroEquiv (S × A)).symm)

/-- Definitional unfolding of `trajMeasure`. -/
lemma trajMeasure_def [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    trajMeasure P ν₀ π =
      (Kernel.traj (X := fun _ ↦ S × A) (mdpKernel P π) 0) ∘ₘ
        ((stepPMF P ν₀ π 0).toMeasure.map (piIicZeroEquiv (S × A)).symm) := rfl

/-- `trajMeasure P ν₀ π` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    IsProbabilityMeasure (trajMeasure P ν₀ π) := by
  rw [trajMeasure]
  infer_instance

/-- Coordinate marginal of `trajMeasure P ν₀ π` at step `t : ℕ` equals
`(stepPMF P ν₀ π t).toMeasure`. -/
theorem trajMeasure_map_eval [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) (π : S → PMF A) :
    ∀ t : ℕ, (trajMeasure P ν₀ π).map (fun ω ↦ ω t) = (stepPMF P ν₀ π t).toMeasure
  | 0 => by
    have hev : (fun ω : ℕ → S × A ↦ ω 0) =
        (piIicZeroEquiv (S × A)) ∘ (Preorder.frestrictLe 0) := by
      ext ω <;> rfl
    rw [hev, ← Measure.map_map (by fun_prop) (by fun_prop), trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map (by fun_prop) (by fun_prop), MeasurableEquiv.self_comp_symm,
      Measure.map_id]
  | t + 1 => by
    have ih := trajMeasure_map_eval P ν₀ π t
    let κ : (n : ℕ) → Kernel ((i : ↥(Finset.Iic n)) → S × A) (S × A) := mdpKernel P π
    let μ₀ : Measure ((i : ↥(Finset.Iic 0)) → S × A) :=
      (stepPMF P ν₀ π 0).toMeasure.map (piIicZeroEquiv (S × A)).symm
    have hcomp : Kernel.traj (X := fun _ ↦ S × A) κ 0 =
        Kernel.traj (X := fun _ ↦ S × A) κ t ∘ₖ
          Kernel.partialTraj (X := fun _ ↦ S × A) κ 0 t :=
      (Kernel.traj_comp_partialTraj (Nat.zero_le t)).symm
    have hmap : (trajMeasure P ν₀ π).map (fun ω ↦ ω (t + 1)) =
        κ t ∘ₘ ((trajMeasure P ν₀ π).map (Preorder.frestrictLe t)) := by
      calc
        (trajMeasure P ν₀ π).map (fun ω ↦ ω (t + 1))
          = ((Kernel.traj (X := fun _ ↦ S × A) κ 0) ∘ₘ μ₀).map (fun ω ↦ ω (t + 1)) := rfl
        _ = ((Kernel.traj (X := fun _ ↦ S × A) κ t ∘ₖ
              Kernel.partialTraj (X := fun _ ↦ S × A) κ 0 t) ∘ₘ μ₀).map
              (fun ω ↦ ω (t + 1)) := by rw [hcomp]
        _ = (Kernel.traj (X := fun _ ↦ S × A) κ t ∘ₘ
              (Kernel.partialTraj (X := fun _ ↦ S × A) κ 0 t ∘ₘ μ₀)).map
              (fun ω ↦ ω (t + 1)) := by rw [Measure.comp_assoc]
        _ = ((Kernel.traj (X := fun _ ↦ S × A) κ t).map (fun ω ↦ ω (t + 1))) ∘ₘ
              (Kernel.partialTraj (X := fun _ ↦ S × A) κ 0 t ∘ₘ μ₀) := by
            rw [Measure.map_comp _ _ (by fun_prop)]
        _ = κ t ∘ₘ (Kernel.partialTraj (X := fun _ ↦ S × A) κ 0 t ∘ₘ μ₀) := by
            rw [Kernel.map_traj_succ_self]
        _ = κ t ∘ₘ ((Kernel.traj (X := fun _ ↦ S × A) κ 0) ∘ₘ μ₀).map
              (Preorder.frestrictLe t) := by
            rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe t),
              Kernel.traj_map_frestrictLe]
        _ = κ t ∘ₘ ((trajMeasure P ν₀ π).map (Preorder.frestrictLe t)) := rfl
    rw [hmap]
    classical
    cases nonempty_fintype S
    cases nonempty_fintype A
    ext s hs
    have hkeval : (fun ω : ℕ → S × A ↦ κ t (Preorder.frestrictLe t ω) s) =
        fun ω : ℕ → S × A ↦ (stepKernel P π (ω t)).toMeasure s := funext fun ω ↦ by
      simp [κ, mdpKernel, Kernel.ofFunOfCountable]
    calc
      (κ t ∘ₘ ((trajMeasure P ν₀ π).map (Preorder.frestrictLe t))) s
        = ∫⁻ hist, κ t hist s ∂((trajMeasure P ν₀ π).map (Preorder.frestrictLe t)) :=
            Measure.bind_apply hs (Kernel.aemeasurable _)
      _ = ∫⁻ ω, κ t (Preorder.frestrictLe t ω) s ∂(trajMeasure P ν₀ π) :=
            lintegral_map (Kernel.measurable_coe _ hs) (Preorder.measurable_frestrictLe t)
      _ = ∫⁻ ω, (stepKernel P π (ω t)).toMeasure s ∂(trajMeasure P ν₀ π) := by
            rw [hkeval]
      _ = ∫⁻ sa, (stepKernel P π sa).toMeasure s ∂((trajMeasure P ν₀ π).map (fun ω ↦ ω t)) :=
            (lintegral_map (f := fun sa : S × A ↦ (stepKernel P π sa).toMeasure s)
              (measurable_of_countable _) (measurable_pi_apply t)).symm
      _ = ∫⁻ sa, (stepKernel P π sa).toMeasure s ∂(stepPMF P ν₀ π t).toMeasure := by rw [ih]
      _ = ∑ sa : S × A, (stepKernel P π sa).toMeasure s * (stepPMF P ν₀ π t).toMeasure {sa} :=
            lintegral_fintype _
      _ = ∑ sa : S × A, stepPMF P ν₀ π t sa * (stepKernel P π sa).toMeasure s := by
            refine Finset.sum_congr rfl fun sa _ ↦ ?_
            rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
      _ = ∑' sa : S × A, stepPMF P ν₀ π t sa * (stepKernel P π sa).toMeasure s :=
            (tsum_fintype _).symm
      _ = ((stepPMF P ν₀ π t).bind (stepKernel P π)).toMeasure s :=
            (PMF.toMeasure_bind_apply _ _ s hs).symm
      _ = (stepPMF P ν₀ π (t + 1)).toMeasure s := rfl

private lemma sum_stepPMF_succ_eq [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    (π : S → PMF A) (t : ℕ) (s' : S) :
    ∑ a' : A, (stepPMF P ν₀ π (t + 1) (s', a')).toReal =
      ∑ s : S, (∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
        ∑ a : A, (π s a).toReal * (P s a s').toReal := by
  simp_rw [stepPMF_succ_apply]
  have htr : ∀ a' : A,
      (∑ sa : S × A, stepPMF P ν₀ π t sa * P sa.1 sa.2 s' * π s' a').toReal =
        (π s' a').toReal * ∑ sa : S × A,
          (stepPMF P ν₀ π t sa).toReal * (P sa.1 sa.2 s').toReal := fun a' ↦ by
    rw [ENNReal.toReal_sum (fun sa _ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    simp only [ENNReal.toReal_mul]
    ring
  simp_rw [htr, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmarg : (stepPMF P ν₀ π t (s, a)).toReal =
      (∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) * (π s a).toReal := by
    rw [stepPMF_apply_eq_sum_mul P ν₀ π t s a, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun a₀ _ ↦ PMF.apply_ne_top _ _)]
  rw [hmarg]
  ring

private lemma iterate_occupancyAdjointOp_eq_sum_stepPMF [Fintype S] [Fintype A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    ∀ (n : ℕ) (s : S),
      ((occupancyAdjointLp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π)^[n] 0).ofLp s =
        (1 - γ) * ∑ t ∈ Finset.range n, γ ^ t * ∑ a : A, (stepPMF P ν₀ π t (s, a)).toReal
  | 0, s => by simp
  | n + 1, s' => by
    have ih := iterate_occupancyAdjointOp_eq_sum_stepPMF P ν₀ hγ₀ hγ₁ π n
    rw [Function.iterate_succ_apply', ofLp_occupancyAdjointLp, occupancyAdjointOp_apply]
    simp_rw [ih]
    have hswap : ∀ s : S, ∑ a : A,
        ((1 - γ) * ∑ t ∈ Finset.range n, γ ^ t * ∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
          (π s a).toReal * (P s a s').toReal =
        ∑ t ∈ Finset.range n, (1 - γ) * γ ^ t *
          ((∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
            ∑ a : A, (π s a).toReal * (P s a s').toReal) := fun s ↦ by
      have h1 : ∀ a : A,
          ((1 - γ) * ∑ t ∈ Finset.range n, γ ^ t * ∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
            (π s a).toReal * (P s a s').toReal =
          ∑ t ∈ Finset.range n, (1 - γ) * γ ^ t *
            (∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
            ((π s a).toReal * (P s a s').toReal) := fun a ↦ by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum]
      ring
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hterm : ∑ t ∈ Finset.range n, ∑ s : S, (1 - γ) * γ ^ t *
        ((∑ a₀ : A, (stepPMF P ν₀ π t (s, a₀)).toReal) *
          ∑ a : A, (π s a).toReal * (P s a s').toReal) =
        ∑ t ∈ Finset.range n, (1 - γ) * (γ ^ t *
          ∑ a' : A, (stepPMF P ν₀ π (t + 1) (s', a')).toReal) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.mul_sum, ← sum_stepPMF_succ_eq P ν₀ π t s', mul_assoc]
    rw [hterm, ← Finset.mul_sum, Finset.sum_range_succ', pow_zero, one_mul]
    have h0 : ∑ a' : A, (stepPMF P ν₀ π 0 (s', a')).toReal = (ν₀ s').toReal := by
      simp_rw [stepPMF_zero_apply, ENNReal.toReal_mul]
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
    rw [h0]
    simp_rw [pow_succ', mul_assoc]
    rw [← Finset.mul_sum]
    ring

/-- Discounted state-action occupancy measure $\boldsymbol{\mu}^{\boldsymbol{\pi}} \in
\mathbb{R}^{\mathcal{S} \times \mathcal{A}}$ induced by policy $\boldsymbol{\pi}$. -/
def occupancyMeasure [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) : EuclideanSpace ℝ (S × A) :=
  toEuclid (policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π)

/-- Definitional unfolding of `occupancyMeasure`. -/
lemma occupancyMeasure_def [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    occupancyMeasure P ν₀ hγ₀ hγ₁ π =
      toEuclid (policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π) :=
  rfl

/-- State marginal of `occupancyMeasure P ν₀ hγ₀ hγ₁ π` equals `stateOccupancy`. -/
lemma stateSum_occupancyMeasure [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (s : S) :
    stateSum (occupancyMeasure P ν₀ hγ₀ hγ₁ π) s =
      stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π s := by
  simp only [stateSum_apply, occupancyMeasure_def, toEuclid_apply, policyOccupancyFlow_apply,
    ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

private lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (a : α) : (p a).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p a)

/-- Coordinate evaluation of `occupancyMeasure` as $(1 - \gamma) \sum_{t=0}^\infty \gamma^t
\mathbb{P}_{\boldsymbol{\nu}_0}^{\boldsymbol{\pi}}(s_t = s, a_t = a)$. -/
theorem occupancyMeasure_apply_eq_tsum [Fintype S] [Fintype A] (P : S → A → PMF S) (ν₀ : PMF S)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (sa : S × A) :
    occupancyMeasure P ν₀ hγ₀ hγ₁ π sa =
      (1 - γ) * ∑' t : ℕ, γ ^ t * (stepPMF P ν₀ π t sa).toReal := by
  have hB := contractingWith_occupancyAdjointLp P hγ₀ hγ₁
    (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π
  have htend_s : Tendsto
      (fun n ↦ ((occupancyAdjointLp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π)^[n] 0).ofLp sa.1)
      atTop (nhds (stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π sa.1)) := by
    rw [stateOccupancy_def]
    exact ((continuous_apply sa.1).comp (PiLp.continuous_ofLp 1 (fun _ : S ↦ ℝ))).tendsto _ |>.comp
      (hB.tendsto_iterate_fixedPoint 0)
  have htend_sa : Tendsto
      (fun n ↦ (1 - γ) * ∑ t ∈ Finset.range n, γ ^ t * (stepPMF P ν₀ π t sa).toReal)
      atTop (nhds (occupancyMeasure P ν₀ hγ₀ hγ₁ π sa)) := by
    have hmul := htend_s.mul_const (π sa.1 sa.2).toReal
    have heq : (fun n ↦
        ((occupancyAdjointLp P γ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π)^[n] 0).ofLp sa.1 *
          (π sa.1 sa.2).toReal) =
        fun n ↦ (1 - γ) * ∑ t ∈ Finset.range n, γ ^ t * (stepPMF P ν₀ π t sa).toReal := by
      ext n
      rw [iterate_occupancyAdjointOp_eq_sum_stepPMF P ν₀ hγ₀ hγ₁ π n sa.1]
      have hterm : ∀ t : ℕ,
          (∑ a' : A, (stepPMF P ν₀ π t (sa.1, a')).toReal) * (π sa.1 sa.2).toReal =
            (stepPMF P ν₀ π t sa).toReal := fun t ↦ by
        conv_rhs =>
          rw [← Prod.eta sa, stepPMF_apply_eq_sum_mul P ν₀ π t sa.1 sa.2, ENNReal.toReal_mul,
            ENNReal.toReal_sum (fun a' _ ↦ PMF.apply_ne_top _ _)]
      have hsum_mul : (∑ t ∈ Finset.range n, γ ^ t * (stepPMF P ν₀ π t sa).toReal) =
          (∑ t ∈ Finset.range n, γ ^ t * ∑ a' : A, (stepPMF P ν₀ π t (sa.1, a')).toReal) *
            (π sa.1 sa.2).toReal := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [← hterm t]; ring
      rw [hsum_mul]
      ring
    have hocc : stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (1 - γ) * (ν₀ s').toReal) π sa.1 *
        (π sa.1 sa.2).toReal = occupancyMeasure P ν₀ hγ₀ hγ₁ π sa := by
      rw [occupancyMeasure_def, toEuclid_apply, policyOccupancyFlow_apply]
    rwa [heq, hocc] at hmul
  have hsum : Summable (fun t : ℕ ↦ γ ^ t * (stepPMF P ν₀ π t sa).toReal) :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) ENNReal.toReal_nonneg)
      (fun t ↦ mul_le_of_le_one_right (pow_nonneg hγ₀ t) (pmf_toReal_le_one _ _))
      (summable_geometric_of_lt_one hγ₀ hγ₁)
  exact tendsto_nhds_unique htend_sa (hsum.hasSum.tendsto_sum_nat.const_mul (1 - γ))

/-- Summability of the discounted trajectory series `t ↦ γ ^ t * h (ω t)`. -/
lemma summable_geom_mul_euclid [Finite S] [Finite A] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (h : EuclideanSpace ℝ (S × A)) (ω : ℕ → S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * h (ω t)) := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  let M : ℝ := ∑ sa : S × A, |h sa|
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
    fun t ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun x _ ↦ abs_nonneg (h x)) (Finset.mem_univ _))
    (pow_nonneg hγ₀ t)

/-- Integrability of the discounted trajectory sum `ω ↦ ∑' t, γ ^ t * h (ω t)` against
`trajMeasure P ν₀ π`. -/
lemma integrable_tsum_discounted [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : S → PMF A) (h : EuclideanSpace ℝ (S × A)) :
    Integrable (fun ω : ℕ → S × A ↦ ∑' t : ℕ, γ ^ t * h (ω t)) (trajMeasure P ν₀ π) := by
  cases nonempty_fintype S
  cases nonempty_fintype A
  let M : ℝ := ∑ sa : S × A, |h sa|
  refine Integrable.of_bound ?_ (M / (1 - γ)) (ae_of_all _ fun ω ↦ ?_)
  · exact Measurable.aestronglyMeasurable (Measurable.tsum fun t ↦
      measurable_const.mul ((measurable_of_countable h).comp (measurable_pi_apply t)))
  · rw [Real.norm_eq_abs]
    have hs := summable_geom_mul_euclid hγ₀ hγ₁ h ω
    calc
      |∑' t : ℕ, γ ^ t * h (ω t)|
        ≤ ∑' t : ℕ, ‖γ ^ t * h (ω t)‖ := norm_tsum_le_tsum_norm hs.norm
      _ ≤ ∑' t : ℕ, γ ^ t * M := by
          refine Summable.tsum_le_tsum (fun t ↦ ?_) hs.norm
            ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun x _ ↦ abs_nonneg (h x)) (Finset.mem_univ _))
            (pow_nonneg hγ₀ t)
      _ = M / (1 - γ) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_mul_inv, mul_comm]

/-- Expresses discounted expected trajectory sums against `trajMeasure P ν₀ π` as the inner
product $\langle \mathbf{h}, \boldsymbol{\mu}^{\boldsymbol{\pi}} \rangle$. -/
theorem integral_tsum_discounted_eq_inner_occupancy [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : S → A → PMF S) (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (h : EuclideanSpace ℝ (S × A)) :
    (1 - γ) * ∫ ω, (∑' t : ℕ, γ ^ t * h (ω t)) ∂(trajMeasure P ν₀ π) =
      ⟪h, occupancyMeasure P ν₀ hγ₀ hγ₁ π⟫_ℝ := by
  let M : ℝ := ∑ sa : S × A, |h sa|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ abs_nonneg (h x)
  have hleM : ∀ sa : S × A, |h sa| ≤ M := fun sa ↦
    Finset.single_le_sum (fun x _ ↦ abs_nonneg (h x)) (Finset.mem_univ sa)
  have haes : ∀ t : ℕ, AEStronglyMeasurable (fun ω : ℕ → S × A ↦ γ ^ t * h (ω t))
      (trajMeasure P ν₀ π) := fun t ↦
    (Measurable.aestronglyMeasurable
      (measurable_const.mul (measurable_of_countable h |>.comp (measurable_pi_apply t))))
  have hfin : (∑' t : ℕ, ∫⁻ ω : ℕ → S × A, ‖γ ^ t * h (ω t)‖ₑ ∂(trajMeasure P ν₀ π)) ≠ ⊤ := by
    have hle : ∀ t : ℕ,
        (∫⁻ ω : ℕ → S × A, ‖γ ^ t * h (ω t)‖ₑ ∂(trajMeasure P ν₀ π)) ≤
          ENNReal.ofReal (γ ^ t * M) := fun t ↦ by
      calc
        ∫⁻ ω : ℕ → S × A, ‖γ ^ t * h (ω t)‖ₑ ∂(trajMeasure P ν₀ π)
          ≤ ∫⁻ _ : ℕ → S × A, ENNReal.ofReal (γ ^ t * M) ∂(trajMeasure P ν₀ π) := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hleM (ω t)) (pow_nonneg hγ₀ t))
        _ = ENNReal.ofReal (γ ^ t * M) := by simp
    have hsum_geom : Summable (fun t : ℕ ↦ γ ^ t * M) :=
      (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M
    refine ne_of_lt ?_
    calc
      ∑' t : ℕ, ∫⁻ ω : ℕ → S × A, ‖γ ^ t * h (ω t)‖ₑ ∂(trajMeasure P ν₀ π)
        ≤ ∑' t : ℕ, ENNReal.ofReal (γ ^ t * M) := tsum_le_tsum hle
      _ = ENNReal.ofReal (∑' t : ℕ, γ ^ t * M) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) hM0)
            hsum_geom).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  rw [integral_tsum haes hfin]
  have hint_t : ∀ t : ℕ,
      (∫ ω : ℕ → S × A, γ ^ t * h (ω t) ∂(trajMeasure P ν₀ π)) =
        γ ^ t * ∑ sa : S × A, (stepPMF P ν₀ π t sa).toReal * h sa := fun t ↦ by
    rw [integral_const_mul]
    congr 1
    have hmap : (∫ ω : ℕ → S × A, h (ω t) ∂(trajMeasure P ν₀ π)) =
        ∫ sa : S × A, h sa ∂((trajMeasure P ν₀ π).map fun ω ↦ ω t) :=
      (integral_map (measurable_pi_apply t).aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable h))).symm
    have hint_meas : Integrable h (stepPMF P ν₀ π t).toMeasure := Integrable.of_finite
    rw [hmap, trajMeasure_map_eval P ν₀ π t, integral_fintype hint_meas]
    refine Finset.sum_congr rfl fun sa _ ↦ ?_
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton sa),
      smul_eq_mul]
  simp_rw [hint_t]
  have hsum_double : Summable
      (Function.uncurry fun (t : ℕ) (sa : S × A) ↦
        γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa)) := by
    have hdom : Summable (fun p : ℕ × (S × A) ↦ γ ^ p.1 * M) := by
      have h1 : Summable (fun t : ℕ ↦ γ ^ t * M) :=
        (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M
      have h2 : Summable (fun _ : S × A ↦ (1 : ℝ)) := ⟨_, hasSum_fintype _⟩
      simpa using h1.mul_of_nonneg h2 (fun t ↦ mul_nonneg (pow_nonneg hγ₀ t) hM0)
        (fun _ ↦ zero_le_one)
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ p.1)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ p.1)
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      (stepPMF P ν₀ π p.1 p.2).toReal * |h p.2| ≤ 1 * M :=
        mul_le_mul (pmf_toReal_le_one _ _) (hleM p.2) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hrow : ∀ t : ℕ, γ ^ t * ∑ sa : S × A, (stepPMF P ν₀ π t sa).toReal * h sa =
      ∑' sa : S × A, γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa) := fun t ↦ by
    rw [tsum_fintype, Finset.mul_sum]
  simp_rw [hrow]
  have hcomm : (∑' t : ℕ, ∑' sa : S × A, γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa)) =
      ∑' sa : S × A, ∑' t : ℕ, γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa) :=
    (Summable.tsum_comm hsum_double).symm
  rw [hcomm, tsum_fintype]
  rw [Finset.mul_sum, inner_euclid_eq_sum]
  refine Finset.sum_congr rfl fun sa _ ↦ ?_
  rw [occupancyMeasure_apply_eq_tsum P ν₀ hγ₀ hγ₁ π sa]
  have hpull : (∑' t : ℕ, γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa)) =
      (∑' t : ℕ, γ ^ t * (stepPMF P ν₀ π t sa).toReal) * h sa := by
    have hmul : (fun t : ℕ ↦ γ ^ t * ((stepPMF P ν₀ π t sa).toReal * h sa)) =
        fun t : ℕ ↦ (γ ^ t * (stepPMF P ν₀ π t sa).toReal) * h sa := by
      ext t; ring
    rw [hmul, tsum_mul_right]
  rw [hpull, mul_comm (h sa)]
  ring

/-- `occupancyMeasure P ν₀ hγ₀ hγ₁ π` lies in `bellmanFlowSet P ν₀ γ`. -/
theorem occupancyMeasure_mem_bellmanFlowSet [Fintype S] [Fintype A] (P : S → A → PMF S)
    (ν₀ : PMF S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) :
    occupancyMeasure P ν₀ hγ₀ hγ₁ π ∈ bellmanFlowSet P ν₀ γ := by
  rw [mem_bellmanFlowSet_iff_isBellmanOccupancyFlow]
  exact isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
    (fun s' ↦ mul_nonneg (sub_nonneg.2 hγ₁.le) ENNReal.toReal_nonneg) π

end TrajectoriesAndOccupancy

end Papers.arxiv_2306_00629
end
