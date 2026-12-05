module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Partially Observed Risk-Sensitive Stochastic Control System and Information States

This module formalizes the discrete-time partially observed risk-sensitive stochastic control
system, Radon–Nikodym change of probability measure, unnormalized information-state recursion,
and risk-sensitive cost equivalence from Section III-A of Liu and Zhu (arXiv:2304.01134).

## Main declarations

* `Papers.arxiv_2304_01134.IsProbDensity`: Lebesgue probability density functions on a measure
  space, together with probability-measure construction via `Measure.withDensity`.
* `Papers.arxiv_2304_01134.ControlSystem`, `Papers.arxiv_2304_01134.IsControlSystem`:
  discrete-time system dynamics, noise densities, running/terminal costs, risk sensitivity, and
  compact control sets.
* `Papers.arxiv_2304_01134.ControlSpace`, `Papers.arxiv_2304_01134.CausalControl`,
  `Papers.arxiv_2304_01134.stateTraj`, `Papers.arxiv_2304_01134.refMeasure`,
  `Papers.arxiv_2304_01134.controlledMeasure`: concrete product sample space, i.i.d. reference
  measure $\mathcal{P}^\dagger$, and Radon–Nikodym controlled measure $\mathcal{P}^u$.
* `Papers.arxiv_2304_01134.dmCost`, `Papers.arxiv_2304_01134.dmCostRef`,
  `Papers.arxiv_2304_01134.infoStateKernel`, `Papers.arxiv_2304_01134.infoStateUpdate`,
  `Papers.arxiv_2304_01134.infoStateSeq`, `Papers.arxiv_2304_01134.infoStateCost`,
  `Papers.arxiv_2304_01134.isProbabilityMeasure_controlledMeasure`,
  `Papers.arxiv_2304_01134.infoStateSeq_integrable`: information-state recursion, probability
  measure verification, and integrability.

## Source correspondence

* Section III-A in `gaslighting.tex`:
  equations `\eqref{eq:system}`–`\eqref{eq:cost information states}`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### Probability density functions -/

/-- A function `f : E → ℝ` is a Lebesgue probability density if it is everywhere nonnegative,
measurable, integrable with respect to `volume`, and integrates to `1`. -/
def IsProbDensity {E : Type*} [MeasureSpace E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Measurable f ∧ Integrable f volume ∧ ∫ x, f x = 1

/-- Definitional unfolding of `IsProbDensity`. -/
lemma isProbDensity_iff {E : Type*} [MeasureSpace E] (f : E → ℝ) :
    IsProbDensity f ↔ (∀ x, 0 ≤ f x) ∧ Measurable f ∧ Integrable f volume ∧ ∫ x, f x = 1 :=
  Iff.rfl

lemma IsProbDensity.nonneg {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : IsProbDensity f) (x : E) : 0 ≤ f x :=
  hf.1 x

lemma IsProbDensity.measurable {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : IsProbDensity f) : Measurable f :=
  hf.2.1

lemma IsProbDensity.integrable {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : IsProbDensity f) : Integrable f volume :=
  hf.2.2.1

lemma IsProbDensity.integral_eq_one {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : IsProbDensity f) : ∫ x, f x = 1 :=
  hf.2.2.2

/-- The measure `volume.withDensity (ENNReal.ofReal ∘ f)` induced by a probability density `f` is
a probability measure. -/
lemma IsProbDensity.isProbabilityMeasure_withDensity {E : Type*} [MeasureSpace E]
    {f : E → ℝ} (hf : IsProbDensity f) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg)]
  simp [hf.integral_eq_one]

/-- Integrability of `g` under `volume.withDensity (ENNReal.ofReal ∘ f)` reduces to integrability
of `f • g` under `volume`. -/
lemma IsProbDensity.integrable_withDensity_iff {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : IsProbDensity f) (g : E → F) :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) ↔
      Integrable (fun x ↦ f x • g x) volume :=
  TauCeti.Probability.integrable_withDensity_ofReal_iff hf.integrable.aemeasurable
    (ae_of_all _ hf.nonneg)

/-- Integration of `g` under `volume.withDensity (ENNReal.ofReal ∘ f)` equals the `volume`
integral of `f • g`. -/
lemma IsProbDensity.integral_withDensity {E F : Type*} [MeasureSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : IsProbDensity f) (g : E → F) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x, f x • g x :=
  TauCeti.Probability.integral_withDensity_ofReal hf.integrable.aemeasurable
    (ae_of_all _ hf.nonneg) g

/-! ### Discrete-time partially observed stochastic control system -/

/-- Data of a finite-horizon discrete-time partially observed risk-sensitive stochastic control
system over state space $\mathbb{R}^n$, observation space $\mathbb{R}$, control space
$\mathbb{R}^m$, and horizon $K$. -/
@[ext]
structure ControlSystem (n m K : ℕ) where
  /-- State drift `b(x, u)`. -/
  b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Observation map `h(x)`. -/
  h : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Stage running cost `L(x, u)`. -/
  L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Terminal cost `Φ(x)`. -/
  Φ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Risk-sensitivity parameter `μ`. -/
  μ : ℝ
  /-- Initial state probability density `ρ`. -/
  ρ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Process noise probability density `ψ`. -/
  ψ : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Observation noise probability density `φ`. -/
  φ : ℝ → ℝ
  /-- Stage-dependent compact control constraint sets `U_k`. -/
  U : Fin K → Set (EuclideanSpace ℝ (Fin m))

/-- Regularity and standing probabilistic hypotheses for a `ControlSystem`. -/
def IsControlSystem {n m K : ℕ} (sys : ControlSystem n m K) : Prop :=
  0 < sys.μ ∧
  IsProbDensity sys.ρ ∧
  IsProbDensity sys.ψ ∧
  IsProbDensity sys.φ ∧
  (∀ k, IsCompact (sys.U k)) ∧
  Measurable (Function.uncurry sys.b) ∧
  Measurable sys.h ∧
  Measurable (Function.uncurry sys.L) ∧
  Measurable sys.Φ

/-- Definitional characterization of `IsControlSystem`. -/
lemma isControlSystem_iff {n m K : ℕ} (sys : ControlSystem n m K) :
    IsControlSystem sys ↔
      0 < sys.μ ∧ IsProbDensity sys.ρ ∧ IsProbDensity sys.ψ ∧ IsProbDensity sys.φ ∧
      (∀ k, IsCompact (sys.U k)) ∧ Measurable (Function.uncurry sys.b) ∧
      Measurable sys.h ∧ Measurable (Function.uncurry sys.L) ∧ Measurable sys.Φ :=
  Iff.rfl

/-! ### Sample space, reference measure, and Radon–Nikodym change of measure -/

/-- Canonical product sample space `(x₀, w, y)` for the finite-horizon stochastic system. -/
abbrev ControlSpace (n K : ℕ) :=
  EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ)

/-- Causal observation-feedback control policy: at stage `k`, `u k` depends on observations
`(y₁, ..., yₖ)` (indexed by `Fin k`). -/
abbrev CausalControl (m K : ℕ) := (k : Fin K) → (Fin k → ℝ) → EuclideanSpace ℝ (Fin m)

/-- Extracts the prefix `(y₀, ..., y_{k-1})` of length `k` from an observation trajectory. -/
def obsPrefix {K : ℕ} (y : Fin K → ℝ) (k : Fin K) : Fin k → ℝ :=
  fun i ↦ y ⟨i.1, lt_trans i.2 k.2⟩

@[simp]
lemma obsPrefix_apply {K : ℕ} (y : Fin K → ℝ) (k : Fin K) (i : Fin k) :
    obsPrefix y k i = y ⟨i.1, lt_trans i.2 k.2⟩ := rfl

lemma measurable_obsPrefix {K : ℕ} (k : Fin K) :
    Measurable (fun y : Fin K → ℝ ↦ obsPrefix y k) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

/-- Admissibility of a causal control policy: each `u k` is measurable and takes values in `U k`. -/
def IsAdmissibleControl {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) : Prop :=
  ∀ k, Measurable (u k) ∧ ∀ hist, u k hist ∈ sys.U k

lemma isAdmissibleControl_iff {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) :
    IsAdmissibleControl sys u ↔ ∀ k, Measurable (u k) ∧ ∀ hist, u k hist ∈ sys.U k :=
  Iff.rfl

/-- Auxiliary prefix state trajectory up to step `k` driven by initial state `x₀`, process noise
`w : Fin k → ℝⁿ`, and observations `y : Fin K → ℝ`. -/
def stateTrajPrefix {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : Fin K → ℝ) :
    ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)
  | 0, _ => x₀
  | k + 1, w =>
    if hk : k < K then
      sys.b (stateTrajPrefix sys u x₀ y k (Fin.init w)) (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) +
        w (Fin.last k)
    else
      stateTrajPrefix sys u x₀ y k (Fin.init w)

@[simp]
lemma stateTrajPrefix_zero {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : Fin K → ℝ) (w : Fin 0 → EuclideanSpace ℝ (Fin n)) :
    stateTrajPrefix sys u x₀ y 0 w = x₀ := rfl

lemma stateTrajPrefix_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (x₀ : EuclideanSpace ℝ (Fin n)) (y : Fin K → ℝ) {k : ℕ} (hk : k < K)
    (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    stateTrajPrefix sys u x₀ y (k + 1) w =
      sys.b (stateTrajPrefix sys u x₀ y k (Fin.init w)) (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) +
        w (Fin.last k) := by
  simp [stateTrajPrefix, hk]

/-- Restricts a length-`K` noise trajectory `w` to its prefix of length `k ≤ K`. -/
def noisePrefix {E : Type*} {K : ℕ} (w : Fin K → E) {k : ℕ} (hk : k ≤ K) : Fin k → E :=
  fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩

@[simp]
lemma noisePrefix_init {E : Type*} {K k : ℕ} (w : Fin K → E) (hk : k + 1 ≤ K) :
    Fin.init (noisePrefix w hk) = noisePrefix w (Nat.le_of_succ_le hk) := by
  ext i
  simp [noisePrefix, Fin.init]

@[simp]
lemma noisePrefix_last {E : Type*} {K k : ℕ} (w : Fin K → E) (hk : k + 1 ≤ K) :
    noisePrefix w hk (Fin.last k) = w ⟨k, hk⟩ := by
  simp [noisePrefix]

/-- Full state trajectory `x₀, x₁, ..., x_K` on `Fin (K + 1)`. -/
def stateTraj {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin n) :=
  stateTrajPrefix sys u ω.1 ω.2.2 k.1 (noisePrefix ω.2.1 (Nat.lt_succ_iff.mp k.2))

@[simp]
lemma stateTraj_zero {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) :
    stateTraj sys u ω 0 = ω.1 := rfl

lemma stateTraj_succ {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) (k : Fin K) :
    stateTraj sys u ω k.succ =
      sys.b (stateTraj sys u ω k.castSucc) (u k (obsPrefix ω.2.2 k)) + ω.2.1 k := by
  simp only [stateTraj, Fin.val_succ, Fin.val_castSucc]
  rw [stateTrajPrefix_succ_of_lt sys u ω.1 ω.2.2 k.2]
  simp

lemma measurable_stateTrajPrefix {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hb : Measurable (Function.uncurry sys.b)) (hu : ∀ k, Measurable (u k)) :
    ∀ k : ℕ, Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin k → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
      stateTrajPrefix sys u p.1 p.2.2 k p.2.1)
  | 0 => measurable_fst
  | k + 1 => by
    have ih := measurable_stateTrajPrefix sys u hb hu k
    simp only [stateTrajPrefix]
    split_ifs with hk
    · have hinit : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
        (p.1, Fin.init p.2.1, p.2.2)) :=
        measurable_fst.prodMk ((measurable_pi_iff.mpr fun (i : Fin k) ↦
          (measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
          measurable_snd.snd)
      have hx : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
        stateTrajPrefix sys u p.1 p.2.2 k (Fin.init p.2.1)) := ih.comp hinit
      have hu_k : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
        u ⟨k, hk⟩ (obsPrefix p.2.2 ⟨k, hk⟩)) :=
        (hu ⟨k, hk⟩).comp ((measurable_obsPrefix ⟨k, hk⟩).comp measurable_snd.snd)
      have hb_comp : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
        sys.b (stateTrajPrefix sys u p.1 p.2.2 k (Fin.init p.2.1))
          (u ⟨k, hk⟩ (obsPrefix p.2.2 ⟨k, hk⟩))) :=
        hb.comp (hx.prodMk hu_k)
      exact hb_comp.add ((measurable_pi_apply (Fin.last k)).comp measurable_snd.fst)
    · have hinit : Measurable (fun p : EuclideanSpace ℝ (Fin n) ×
          (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
        (p.1, Fin.init p.2.1, p.2.2)) :=
        measurable_fst.prodMk ((measurable_pi_iff.mpr fun (i : Fin k) ↦
          (measurable_pi_apply i.castSucc).comp (measurable_fst.comp measurable_snd)).prodMk
          measurable_snd.snd)
      exact ih.comp hinit

lemma measurable_stateTraj {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hb : Measurable (Function.uncurry sys.b)) (hu : ∀ k, Measurable (u k)) (k : Fin (K + 1)) :
    Measurable (fun ω : ControlSpace n K ↦ stateTraj sys u ω k) := by
  have hm := measurable_stateTrajPrefix sys u hb hu k.1
  have hmap : Measurable (fun ω : ControlSpace n K ↦
      (ω.1, noisePrefix ω.2.1 (Nat.lt_succ_iff.mp k.2), ω.2.2)) :=
    measurable_fst.prodMk ((measurable_pi_iff.mpr fun (i : Fin k.1) ↦
      (measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp k.2)⟩ : Fin K)).comp
        measurable_snd.fst).prodMk measurable_snd.snd)
  exact hm.comp hmap

/-- Single-stage Radon–Nikodym likelihood ratio $\Psi(x, y) = \phi(y - h(x)) / \phi(y)$. -/
def likelihoodRatio (φ : ℝ → ℝ) {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) : ℝ :=
  φ (y - h x) / φ y

lemma likelihoodRatio_def (φ : ℝ → ℝ) {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    likelihoodRatio φ h x y = φ (y - h x) / φ y := rfl

lemma likelihoodRatio_nonneg {φ : ℝ → ℝ} (hφ : ∀ y, 0 ≤ φ y) {n : ℕ}
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    0 ≤ likelihoodRatio φ h x y :=
  div_nonneg (hφ _) (hφ _)

/-- Cumulative Radon–Nikodym product $Z_k = \prod_{i=0}^{k-1} \Psi(x_i, y_{i+1})$. -/
def radonNikodymFactor {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) (k : ℕ) : ℝ :=
  ∏ i : Fin K, if i.1 < k then likelihoodRatio sys.φ sys.h (stateTraj sys u ω i.castSucc) (ω.2.2 i)
    else 1

lemma radonNikodymFactor_def {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) (k : ℕ) :
    radonNikodymFactor sys u ω k =
      ∏ i : Fin K,
        if i.1 < k then
          likelihoodRatio sys.φ sys.h (stateTraj sys u ω i.castSucc) (ω.2.2 i)
        else 1 := rfl

@[simp]
lemma radonNikodymFactor_zero {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) :
    radonNikodymFactor sys u ω 0 = 1 := by
  simp [radonNikodymFactor]

lemma radonNikodymFactor_nonneg {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hφ : ∀ y, 0 ≤ sys.φ y) (ω : ControlSpace n K) (k : ℕ) :
    0 ≤ radonNikodymFactor sys u ω k := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs
  · exact likelihoodRatio_nonneg hφ sys.h _ _
  · exact zero_le_one

lemma radonNikodymFactor_succ {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) {k : ℕ} (hk : k < K) :
    radonNikodymFactor sys u ω (k + 1) =
      radonNikodymFactor sys u ω k *
        likelihoodRatio sys.φ sys.h (stateTraj sys u ω ⟨k, Nat.lt_succ_of_lt hk⟩)
          (ω.2.2 ⟨k, hk⟩) := by
  simp only [radonNikodymFactor]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K))]
  have hk_lt : (⟨k, hk⟩ : Fin K).1 < k + 1 := Nat.lt_succ_self k
  simp only [hk_lt, ↓reduceIte]
  rw [mul_comm]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk⟩ : Fin K))]
  simp only [lt_self_iff_false, ↓reduceIte, one_mul]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ k := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  have hiff : i.1 < k + 1 ↔ i.1 < k := Nat.lt_succ_iff_lt_or_eq.trans
    ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
  simp only [hiff]

lemma measurable_radonNikodymFactor {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hb : Measurable (Function.uncurry sys.b))
    (hh : Measurable sys.h) (hφ : Measurable sys.φ) (hu : ∀ k, Measurable (u k)) (k : ℕ) :
    Measurable (fun ω : ControlSpace n K ↦ radonNikodymFactor sys u ω k) := by
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  split_ifs
  · have hx := measurable_stateTraj sys u hb hu i.castSucc
    have hy : Measurable (fun ω : ControlSpace n K ↦ ω.2.2 i) :=
      (measurable_pi_apply i).comp measurable_snd.snd
    exact (hφ.comp (hy.sub (hh.comp hx))).div (hφ.comp hy)
  · exact measurable_const

/-- Reference probability measure $\mathcal{P}^\dagger$ under which $x_0 \sim \rho$,
$w_0,\dots,w_{K-1} \stackrel{\text{i.i.d.}}{\sim} \psi$, and
$y_1,\dots,y_K \stackrel{\text{i.i.d.}}{\sim} \phi$ are mutually independent. -/
def refMeasure {n m K : ℕ} (sys : ControlSystem n m K) : Measure (ControlSpace n K) :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (sys.ρ x))).prod
    ((Measure.pi fun _ : Fin K ↦ volume.withDensity (fun w ↦ ENNReal.ofReal (sys.ψ w))).prod
      (Measure.pi fun _ : Fin K ↦ volume.withDensity (fun y ↦ ENNReal.ofReal (sys.φ y))))

lemma refMeasure_def {n m K : ℕ} (sys : ControlSystem n m K) :
    refMeasure sys =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (sys.ρ x))).prod
        ((Measure.pi fun _ : Fin K ↦
            volume.withDensity (fun w ↦ ENNReal.ofReal (sys.ψ w))).prod
          (Measure.pi fun _ : Fin K ↦
            volume.withDensity (fun y ↦ ENNReal.ofReal (sys.φ y)))) := rfl

lemma isProbabilityMeasure_refMeasure {n m K : ℕ} (sys : ControlSystem n m K)
    (hρ : IsProbDensity sys.ρ) (hψ : IsProbDensity sys.ψ) (hφ : IsProbDensity sys.φ) :
    IsProbabilityMeasure (refMeasure sys) := by
  have := hρ.isProbabilityMeasure_withDensity
  have := hψ.isProbabilityMeasure_withDensity
  have := hφ.isProbabilityMeasure_withDensity
  dsimp [refMeasure]
  infer_instance

/-- Controlled probability measure $\mathcal{P}^u$ defined via the Radon–Nikodym derivative
$\frac{d\mathcal{P}^u}{d\mathcal{P}^\dagger} = Z_K$. -/
def controlledMeasure {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) :
    Measure (ControlSpace n K) :=
  (refMeasure sys).withDensity (fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω K))

/-! ### Risk-sensitive cost and information-state operator -/

/-- Total path cost $\sum_{i=0}^{K-1} L(x_i, u_i) + \Phi(x_K)$ along a trajectory `ω`. -/
def totalPathCost {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) : ℝ :=
  ∑ i : Fin K, sys.L (stateTraj sys u ω i.castSucc) (u i (obsPrefix ω.2.2 i)) +
    sys.Φ (stateTraj sys u ω (Fin.last K))

lemma totalPathCost_def {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (ω : ControlSpace n K) :
    totalPathCost sys u ω =
      ∑ i : Fin K, sys.L (stateTraj sys u ω i.castSucc) (u i (obsPrefix ω.2.2 i)) +
        sys.Φ (stateTraj sys u ω (Fin.last K)) := rfl

lemma measurable_totalPathCost {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hb : Measurable (Function.uncurry sys.b)) (hL : Measurable (Function.uncurry sys.L))
    (hΦ : Measurable sys.Φ) (hu : ∀ k, Measurable (u k)) :
    Measurable (totalPathCost sys u) := by
  refine Finset.measurable_sum _ (fun i _ ↦ ?_) |>.add
    (hΦ.comp (measurable_stateTraj sys u hb hu (Fin.last K)))
  exact hL.comp ((measurable_stateTraj sys u hb hu i.castSucc).prodMk
    ((hu i).comp ((measurable_obsPrefix i).comp measurable_snd.snd)))

/-- DM's risk-sensitive cost $J(u) = \mathbb{E}^u[\exp(\mu (\sum L(x_i,u_i) + \Phi(x_K)))]$. -/
def dmCost {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) : ℝ :=
  ∫ ω, Real.exp (sys.μ * totalPathCost sys u ω) ∂(controlledMeasure sys u)

/-- Equivalent reference-measure formulation of `dmCost` under $\mathcal{P}^\dagger$. -/
def dmCostRef {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) : ℝ :=
  ∫ ω, radonNikodymFactor sys u ω K * Real.exp (sys.μ * totalPathCost sys u ω) ∂(refMeasure sys)

/-- Equivalence between `dmCost` under $\mathcal{P}^u$ and `dmCostRef` under
$\mathcal{P}^\dagger$. -/
theorem dmCost_eq_dmCostRef {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k)) :
    dmCost sys u = dmCostRef sys u := by
  have hm : AEMeasurable (fun ω ↦ radonNikodymFactor sys u ω K) (refMeasure sys) :=
    (measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
      hsys.2.2.2.1.measurable hu K).aemeasurable
  have hnn : 0 ≤ᵐ[refMeasure sys] fun ω ↦ radonNikodymFactor sys u ω K :=
    ae_of_all _ fun ω ↦ radonNikodymFactor_nonneg sys u hsys.2.2.2.1.nonneg ω K
  simpa [dmCost, dmCostRef, controlledMeasure, smul_eq_mul] using
    TauCeti.Probability.integral_withDensity_ofReal hm hnn
      (fun ω ↦ Real.exp (sys.μ * totalPathCost sys u ω))

/-- Transition kernel $T(u, y, z, \xi) = \psi(z - b(\xi, u)) \exp(\mu L(\xi, u)) \phi(y - h(\xi))$.
-/
def infoStateKernel {n m K : ℕ} (sys : ControlSystem n m K) (u : EuclideanSpace ℝ (Fin m))
    (y : ℝ) (z ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ)

lemma infoStateKernel_def {n m K : ℕ} (sys : ControlSystem n m K) (u : EuclideanSpace ℝ (Fin m))
    (y : ℝ) (z ξ : EuclideanSpace ℝ (Fin n)) :
    infoStateKernel sys u y z ξ =
      sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ) := rfl

lemma infoStateKernel_nonneg {n m K : ℕ} (sys : ControlSystem n m K)
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (z ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ infoStateKernel sys u y z ξ :=
  mul_nonneg (mul_nonneg (hψ _) (Real.exp_pos _).le) (hφ _)

/-- Marginalized kernel $\tilde{T}(u, y, \xi) = \int_{\mathbb{R}^n} T(u, y, z, \xi)\,dz =
\exp(\mu L(\xi, u)) \phi(y - h(\xi))$. -/
def infoStateKernelMarginal {n m K : ℕ} (sys : ControlSystem n m K)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ)

lemma infoStateKernelMarginal_def {n m K : ℕ} (sys : ControlSystem n m K)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    infoStateKernelMarginal sys u y ξ = Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ) := rfl

lemma integral_infoStateKernel {n m K : ℕ} (sys : ControlSystem n m K) (hψ : IsProbDensity sys.ψ)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∫ z, infoStateKernel sys u y z ξ = infoStateKernelMarginal sys u y ξ := by
  simp only [infoStateKernel, infoStateKernelMarginal]
  have hshift : ∫ z : EuclideanSpace ℝ (Fin n), sys.ψ (z - sys.b ξ u) = 1 := by
    simpa [sub_eq_add_neg] using
      (integral_add_right_eq_self sys.ψ (-sys.b ξ u)).trans hψ.integral_eq_one
  calc
    ∫ z, sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ)
      = ∫ z, sys.ψ (z - sys.b ξ u) * (Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ)) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    _ = (∫ z, sys.ψ (z - sys.b ξ u)) * (Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ)) :=
        integral_mul_const _ _
    _ = Real.exp (sys.μ * sys.L ξ u) * sys.φ (y - sys.h ξ) := by rw [hshift, one_mul]

/-- Information-state update operator $\Sigma^*(u, y)\sigma(z)$ driven by the transition kernel
and observation likelihood ratio. -/
def infoStateUpdate {n m K : ℕ} (sys : ControlSystem n m K) (u : EuclideanSpace ℝ (Fin m))
    (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ξ, sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
    likelihoodRatio sys.φ sys.h ξ y * σ ξ

lemma infoStateUpdate_def {n m K : ℕ} (sys : ControlSystem n m K) (u : EuclideanSpace ℝ (Fin m))
    (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    infoStateUpdate sys u y σ z =
      ∫ ξ, sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ := rfl

lemma infoStateUpdate_eq_div_kernel {n m K : ℕ} (sys : ControlSystem n m K)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    infoStateUpdate sys u y σ z =
      (sys.φ y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * σ ξ := by
  simp only [infoStateUpdate, infoStateKernel, likelihoodRatio]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  ring

/-- Recursive unnormalized information-state sequence $\sigma_0, \sigma_1, \dots, \sigma_K$ driven
by policy `u` and observations `y`. -/
def infoStateSeq {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => sys.ρ
  | k + 1 =>
    if hk : k < K then
      infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (infoStateSeq sys u y k)
    else
      infoStateSeq sys u y k

@[simp]
lemma infoStateSeq_zero {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) :
    infoStateSeq sys u y 0 = sys.ρ := rfl

lemma infoStateSeq_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    infoStateSeq sys u y (k + 1) =
      infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
        (infoStateSeq sys u y k) := by
  simp [infoStateSeq, hk]

lemma infoStateSeq_of_ge {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) {k : ℕ} (hk : K ≤ k) :
    infoStateSeq sys u y (k + 1) = infoStateSeq sys u y k := by
  simp [infoStateSeq, not_lt.mpr hk]

lemma infoStateSeq_def {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (y : Fin K → ℝ) (k : ℕ) :
    infoStateSeq sys u y (k + 1) =
      if hk : k < K then
        infoStateUpdate sys (u ⟨k, hk⟩ (obsPrefix y ⟨k, hk⟩)) (y ⟨k, hk⟩)
          (infoStateSeq sys u y k)
      else
        infoStateSeq sys u y k := rfl

/-- Information-state representation of the DM's risk-sensitive cost:
$\mathcal{J}(u) = \mathbb{E}^\dagger[\int_{\mathbb{R}^n} \sigma_K(z)\exp(\mu\Phi(z))\,dz]$. -/
def infoStateCost {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) : ℝ :=
  ∫ ω, (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z)) ∂(refMeasure sys)

lemma infoStateCost_def {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K) :
    infoStateCost sys u =
      ∫ ω, (∫ z, infoStateSeq sys u ω.2.2 K z * Real.exp (sys.μ * sys.Φ z))
        ∂(refMeasure sys) := rfl

/-! ### Truncation helpers and Radon–Nikodym probability measure proof -/

/-- Truncates a `(K + 1)`-stage control system to its first `K` stages. -/
def truncateSystem {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    ControlSystem n m K where
  b := sys.b
  h := sys.h
  L := sys.L
  Φ := sys.Φ
  μ := sys.μ
  ρ := sys.ρ
  ψ := sys.ψ
  φ := sys.φ
  U := fun k ↦ sys.U k.castSucc

lemma truncateSystem_b {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).b = sys.b := rfl

lemma truncateSystem_h {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).h = sys.h := rfl

lemma truncateSystem_L {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).L = sys.L := rfl

lemma truncateSystem_Φ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).Φ = sys.Φ := rfl

lemma truncateSystem_μ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).μ = sys.μ := rfl

lemma truncateSystem_ρ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).ρ = sys.ρ := rfl

lemma truncateSystem_ψ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).ψ = sys.ψ := rfl

lemma truncateSystem_φ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).φ = sys.φ := rfl

lemma truncateSystem_U {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (truncateSystem sys).U = fun k ↦ sys.U k.castSucc := rfl

/-- Restricts a `(K + 1)`-stage causal control policy to its first `K` stages. -/
def truncateControl {m K : ℕ} (u : CausalControl m (K + 1)) : CausalControl m K :=
  fun k ↦ u k.castSucc

lemma truncateControl_apply {m K : ℕ} (u : CausalControl m (K + 1)) (k : Fin K) :
    truncateControl u k = u k.castSucc := rfl

lemma isControlSystem_truncate {n m K : ℕ} {sys : ControlSystem n m (K + 1)}
    (hsys : IsControlSystem sys) : IsControlSystem (truncateSystem sys) :=
  ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1, fun k ↦ hsys.2.2.2.2.1 k.castSucc,
   hsys.2.2.2.2.2.1, hsys.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2⟩

lemma obsPrefix_truncate {K : ℕ} (y : Fin (K + 1) → ℝ) (k : Fin K) :
    obsPrefix (Fin.init y) k = obsPrefix y k.castSucc := by
  ext i
  simp [obsPrefix, Fin.init]

private lemma stateTrajPrefix_truncate {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (x₀ : EuclideanSpace ℝ (Fin n)) (y : Fin (K + 1) → ℝ) :
    ∀ (k : ℕ), k ≤ K → ∀ (w : Fin k → EuclideanSpace ℝ (Fin n)),
      stateTrajPrefix (truncateSystem sys) (truncateControl u) x₀ (Fin.init y) k w =
        stateTrajPrefix sys u x₀ y k w
  | 0, _, _ => rfl
  | k + 1, hk, w => by
    have hk_lt : k < K := hk
    have hk_lt' : k < K + 1 := Nat.lt_succ_of_lt hk_lt
    rw [stateTrajPrefix_succ_of_lt _ _ _ _ hk_lt, stateTrajPrefix_succ_of_lt _ _ _ _ hk_lt']
    rw [stateTrajPrefix_truncate sys u x₀ y k (Nat.le_of_lt hk_lt) (Fin.init w)]
    simp [truncateSystem, truncateControl, obsPrefix_truncate]

lemma stateTraj_truncate {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (x₀ : EuclideanSpace ℝ (Fin n))
    (w : Fin (K + 1) → EuclideanSpace ℝ (Fin n)) (y : Fin (K + 1) → ℝ)
    (i : Fin (K + 1)) :
    stateTraj (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, Fin.init y) i =
      stateTraj sys u (x₀, w, y) i.castSucc := by
  simp only [stateTraj, Fin.val_castSucc]
  have hle : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
  have hnw : noisePrefix (Fin.init w) hle = noisePrefix w (Nat.le_trans hle (Nat.le_succ K)) := by
    ext j
    simp [noisePrefix, Fin.init]
  rw [hnw]
  exact stateTrajPrefix_truncate sys u x₀ y i.1 hle _

private lemma radonNikodymFactor_truncate {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (u : CausalControl m (K + 1)) (x₀ : EuclideanSpace ℝ (Fin n))
    (w : Fin (K + 1) → EuclideanSpace ℝ (Fin n)) (y : Fin (K + 1) → ℝ) :
    radonNikodymFactor sys u (x₀, w, y) (K + 1) =
      radonNikodymFactor (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, Fin.init y) K *
        likelihoodRatio sys.φ sys.h
          (stateTraj (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, Fin.init y)
            (Fin.last K))
          (y (Fin.last K)) := by
  rw [radonNikodymFactor_succ sys u (x₀, w, y) (Nat.lt_succ_self K)]
  have hst : stateTraj sys u (x₀, w, y) ⟨K, Nat.lt_succ_of_lt (Nat.lt_succ_self K)⟩ =
      stateTraj (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, Fin.init y)
        (Fin.last K) := by
    simpa [Fin.last] using (stateTraj_truncate sys u x₀ w y (Fin.last K)).symm
  rw [hst]
  congr 1
  simp only [radonNikodymFactor, Fin.prod_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : i.1 < K := i.2
  simp only [Fin.val_castSucc, hi, ↓reduceIte]
  rw [stateTraj_truncate sys u x₀ w y i.castSucc]
  rfl

private lemma lintegral_likelihoodRatio_eq_one {n : ℕ} {φ : ℝ → ℝ} (hφ : IsProbDensity φ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_abs : ∀ x y, φ y = 0 → φ (y - h x) = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (likelihoodRatio φ h x y)
      ∂(volume.withDensity fun v ↦ ENNReal.ofReal (φ v)) = 1 := by
  have hm : Measurable (fun y ↦ ENNReal.ofReal (likelihoodRatio φ h x y)) :=
    ((hφ.measurable.comp (measurable_id.sub_const (h x))).div hφ.measurable).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hφ.measurable.ennreal_ofReal hm]
  have hcongr : ∀ y, ENNReal.ofReal (φ y) * ENNReal.ofReal (likelihoodRatio φ h x y) =
      ENNReal.ofReal (φ (y - h x)) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (hφ.nonneg y)]
    congr 1
    by_cases hy : φ y = 0
    · simp [likelihoodRatio, hy, hφ_abs x y hy]
    · simp [likelihoodRatio, mul_div_cancel₀ _ hy]
  simp_rw [Pi.mul_apply, hcongr]
  have hshift : ∫⁻ y, ENNReal.ofReal (φ (y - h x)) ∂volume =
      ∫⁻ v, ENNReal.ofReal (φ v) ∂volume := by
    simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (fun v ↦ ENNReal.ofReal (φ v)) (-h x)
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hφ.integrable (ae_of_all _ hφ.nonneg),
    hφ.integral_eq_one, ENNReal.ofReal_one]

lemma lintegral_radonNikodymFactor_eq_one :
    ∀ {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K),
      IsControlSystem sys → (∀ k, Measurable (u k)) →
      (∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) →
      ∫⁻ ω, ENNReal.ofReal (radonNikodymFactor sys u ω K) ∂(refMeasure sys) = 1
  | _, _, 0, sys, u, hsys, _, _ => by
    have := isProbabilityMeasure_refMeasure sys hsys.2.1 hsys.2.2.1 hsys.2.2.2.1
    simp [radonNikodymFactor_zero]
  | n, m, K + 1, sys, u, hsys, hu, hφ_abs => by
    have hρ := hsys.2.1
    have hψ := hsys.2.2.1
    have hφ := hsys.2.2.2.1
    have := hρ.isProbabilityMeasure_withDensity
    have := hψ.isProbabilityMeasure_withDensity
    have := hφ.isProbabilityMeasure_withDensity
    let ρM := volume.withDensity fun x ↦ ENNReal.ofReal (sys.ρ x)
    let ψM := volume.withDensity fun w ↦ ENNReal.ofReal (sys.ψ w)
    let φM := volume.withDensity fun y ↦ ENNReal.ofReal (sys.φ y)
    have hmZ : AEMeasurable (fun ω ↦ ENNReal.ofReal (radonNikodymFactor sys u ω (K + 1)))
        (refMeasure sys) :=
      (measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
        hφ.measurable hu (K + 1)).ennreal_ofReal.aemeasurable
    rw [refMeasure, lintegral_prod _ hmZ]
    have hinner : ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∫⁻ p : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) × (Fin (K + 1) → ℝ),
          ENNReal.ofReal (radonNikodymFactor sys u (x₀, p) (K + 1))
          ∂((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) =
        ∫⁻ p : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ),
          ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
            (x₀, p) K)
          ∂((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) := by
      intro x₀
      have hm_x₀ : AEMeasurable (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ×
            (Fin (K + 1) → ℝ) ↦
          ENNReal.ofReal (radonNikodymFactor sys u (x₀, p) (K + 1)))
          ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) :=
        ((measurable_radonNikodymFactor sys u hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1
          hφ.measurable hu (K + 1)).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
      rw [lintegral_prod _ hm_x₀]
      have hw : ∀ w : Fin (K + 1) → EuclideanSpace ℝ (Fin n),
          ∫⁻ y : Fin (K + 1) → ℝ,
            ENNReal.ofReal (radonNikodymFactor sys u (x₀, w, y) (K + 1))
            ∂(Measure.pi fun _ ↦ φM) =
          ∫⁻ y' : Fin K → ℝ,
            ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
              (x₀, Fin.init w, y') K) ∂(Measure.pi fun _ ↦ φM) := by
        intro w
        let e_y := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℝ) (Fin.last K)).symm
        have mp_y : MeasurePreserving e_y (φM.prod (Measure.pi fun _ ↦ φM))
            (Measure.pi fun _ : Fin (K + 1) ↦ φM) :=
          (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ φM) (Fin.last K)).symm
        rw [← mp_y.lintegral_comp_emb e_y.measurableEmbedding]
        have hsnoc : ∀ p : ℝ × (Fin K → ℝ), e_y p = Fin.snoc p.2 p.1 := fun p ↦ by
          ext j
          simp [e_y, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
        have hcomp : (fun p : ℝ × (Fin K → ℝ) ↦
            ENNReal.ofReal (radonNikodymFactor sys u (x₀, w, e_y p) (K + 1))) =
            fun p : ℝ × (Fin K → ℝ) ↦
              ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
                (x₀, Fin.init w, p.2) K) *
              ENNReal.ofReal (likelihoodRatio sys.φ sys.h
                (stateTraj (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, p.2)
                  (Fin.last K)) p.1) := by
          ext p
          rw [hsnoc p, radonNikodymFactor_truncate, Fin.init_snoc, Fin.snoc_last,
            ENNReal.ofReal_mul]
          exact radonNikodymFactor_nonneg (truncateSystem sys) (truncateControl u) hφ.nonneg _ K
        change ∫⁻ p, ENNReal.ofReal (radonNikodymFactor sys u (x₀, w, e_y p) (K + 1))
            ∂(φM.prod (Measure.pi fun _ ↦ φM)) = _
        rw [hcomp]
        have hm_swap : AEMeasurable (fun p : ℝ × (Fin K → ℝ) ↦
            ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
              (x₀, Fin.init w, p.2) K) *
            ENNReal.ofReal (likelihoodRatio sys.φ sys.h
              (stateTraj (truncateSystem sys) (truncateControl u) (x₀, Fin.init w, p.2)
                (Fin.last K)) p.1))
            (φM.prod (Measure.pi fun _ ↦ φM)) := by
          have hm1 : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
              radonNikodymFactor (truncateSystem sys) (truncateControl u)
                (x₀, Fin.init w, p.2) K) :=
            (measurable_radonNikodymFactor (truncateSystem sys) (truncateControl u)
              hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1 hφ.measurable (fun k ↦ hu k.castSucc) K).comp
              ((measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
          have hm2 : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
              likelihoodRatio sys.φ sys.h (stateTraj (truncateSystem sys) (truncateControl u)
                (x₀, Fin.init w, p.2) (Fin.last K)) p.1) := by
            have hx : Measurable (fun p : ℝ × (Fin K → ℝ) ↦
                stateTraj (truncateSystem sys) (truncateControl u)
                  (x₀, Fin.init w, p.2) (Fin.last K)) :=
              (measurable_stateTraj (truncateSystem sys) (truncateControl u)
                hsys.2.2.2.2.2.1 (fun k ↦ hu k.castSucc) (Fin.last K)).comp
                (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
            exact (hφ.measurable.comp (measurable_fst.sub (hsys.2.2.2.2.2.2.1.comp hx))).div
              (hφ.measurable.comp measurable_fst)
          exact (hm1.ennreal_ofReal.mul hm2.ennreal_ofReal).aemeasurable
        rw [lintegral_prod_symm _ hm_swap]
        refine lintegral_congr_ae (ae_of_all _ fun y' ↦ ?_)
        dsimp only
        rw [lintegral_const_mul]
        · rw [lintegral_likelihoodRatio_eq_one hφ sys.h hφ_abs, mul_one]
        · exact ((hφ.measurable.comp (measurable_id.sub_const _)).div
            hφ.measurable).ennreal_ofReal
      simp_rw [hw]
      let e_w := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (K + 1) ↦ EuclideanSpace ℝ (Fin n)) (Fin.last K)).symm
      have mp_w : MeasurePreserving e_w (ψM.prod (Measure.pi fun _ ↦ ψM))
          (Measure.pi fun _ : Fin (K + 1) ↦ ψM) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ ψM) (Fin.last K)).symm
      rw [← mp_w.lintegral_comp_emb e_w.measurableEmbedding]
      have hsnoc_w : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)),
          e_w p = Fin.snoc p.2 p.1 := fun p ↦ by
        ext j
        simp [e_w, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hcomp_w : (fun p : EuclideanSpace ℝ (Fin n) × (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          ∫⁻ y' : Fin K → ℝ, ENNReal.ofReal (radonNikodymFactor (truncateSystem sys)
            (truncateControl u) (x₀, Fin.init (e_w p), y') K) ∂(Measure.pi fun _ ↦ φM)) =
          fun p ↦ ∫⁻ y' : Fin K → ℝ, ENNReal.ofReal (radonNikodymFactor (truncateSystem sys)
            (truncateControl u) (x₀, p.2, y') K) ∂(Measure.pi fun _ ↦ φM) := by
        ext p
        rw [hsnoc_w p, Fin.init_snoc]
      change ∫⁻ p, ∫⁻ y' : Fin K → ℝ, ENNReal.ofReal (radonNikodymFactor (truncateSystem sys)
          (truncateControl u) (x₀, Fin.init (e_w p), y') K) ∂(Measure.pi fun _ ↦ φM)
          ∂(ψM.prod (Measure.pi fun _ ↦ ψM)) = _
      rw [hcomp_w]
      have hm_w : AEMeasurable (fun p : EuclideanSpace ℝ (Fin n) ×
            (Fin K → EuclideanSpace ℝ (Fin n)) ↦
          ∫⁻ y' : Fin K → ℝ,
            ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
              (x₀, p.2, y') K) ∂(Measure.pi fun _ ↦ φM))
          (ψM.prod (Measure.pi fun _ ↦ ψM)) := by
        have hm_joint : Measurable (fun q : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
            ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
              (x₀, q.1, q.2) K)) :=
          ((measurable_radonNikodymFactor (truncateSystem sys) (truncateControl u)
            hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1 hφ.measurable (fun k ↦ hu k.castSucc) K).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal
        exact (hm_joint.lintegral_prod_right'.comp measurable_snd).aemeasurable
      rw [lintegral_prod _ hm_w]
      dsimp only
      rw [lintegral_const, measure_univ, mul_one]
      have hm_trunc : AEMeasurable (fun p : (Fin K → EuclideanSpace ℝ (Fin n)) × (Fin K → ℝ) ↦
          ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u)
            (x₀, p) K))
          ((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) :=
        ((measurable_radonNikodymFactor (truncateSystem sys) (truncateControl u)
          hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1 hφ.measurable (fun k ↦ hu k.castSucc) K).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable
      exact (lintegral_prod _ hm_trunc).symm
    have hcongr_out : ∫⁻ x₀, ∫⁻ p, ENNReal.ofReal (radonNikodymFactor sys u (x₀, p) (K + 1))
          ∂((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) ∂ρM =
        ∫⁻ x₀, ∫⁻ p, ENNReal.ofReal (radonNikodymFactor (truncateSystem sys)
          (truncateControl u) (x₀, p) K)
          ∂((Measure.pi fun _ ↦ ψM).prod (Measure.pi fun _ ↦ φM)) ∂ρM :=
      lintegral_congr_ae (ae_of_all _ hinner)
    rw [hcongr_out]
    have ih := lintegral_radonNikodymFactor_eq_one (truncateSystem sys) (truncateControl u)
      (isControlSystem_truncate hsys) (fun k ↦ hu k.castSucc) hφ_abs
    have hm_trunc_all : AEMeasurable (fun ω : ControlSpace n K ↦
        ENNReal.ofReal (radonNikodymFactor (truncateSystem sys) (truncateControl u) ω K))
        (refMeasure (truncateSystem sys)) :=
      (measurable_radonNikodymFactor (truncateSystem sys) (truncateControl u)
        hsys.2.2.2.2.2.1 hsys.2.2.2.2.2.2.1 hφ.measurable
        (fun k ↦ hu k.castSucc) K).ennreal_ofReal.aemeasurable
    rwa [refMeasure, lintegral_prod _ hm_trunc_all] at ih

/-- Under `IsControlSystem sys` and absolute continuity `φ(y) = 0 → φ(y - h(x)) = 0`, the
Radon–Nikodym controlled measure `controlledMeasure sys u` is a probability measure. -/
theorem isProbabilityMeasure_controlledMeasure {n m K : ℕ} (sys : ControlSystem n m K)
    (u : CausalControl m K) (hsys : IsControlSystem sys) (hu : ∀ k, Measurable (u k))
    (hφ_abs : ∀ x y, sys.φ y = 0 → sys.φ (y - sys.h x) = 0) :
    IsProbabilityMeasure (controlledMeasure sys u) := by
  refine ⟨?_⟩
  rw [controlledMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_radonNikodymFactor_eq_one sys u hsys hu hφ_abs

/-! ### Integrability of information states and risk-sensitive cost equivalence -/

/-- The information-state update operator preserves nonnegativity when `ψ`, `φ` are
nonnegative. -/
lemma infoStateUpdate_nonneg {n m K : ℕ} (sys : ControlSystem n m K)
    (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : ∀ ξ, 0 ≤ σ ξ) (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ infoStateUpdate sys u y σ z := by
  refine integral_nonneg fun ξ ↦ ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hψ _) (Real.exp_pos _).le)
    (likelihoodRatio_nonneg hφ sys.h _ _)) (hσ ξ)

lemma infoStateSeq_nonneg {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hρ : ∀ x, 0 ≤ sys.ρ x) (hψ : ∀ w, 0 ≤ sys.ψ w) (hφ : ∀ v, 0 ≤ sys.φ v)
    (y : Fin K → ℝ) :
    ∀ k z, 0 ≤ infoStateSeq sys u y k z
  | 0, z => hρ z
  | k + 1, z => by
    simp only [infoStateSeq]
    split_ifs
    · exact infoStateUpdate_nonneg sys hψ hφ _ _ (infoStateSeq_nonneg sys u hρ hψ hφ y k) z
    · exact infoStateSeq_nonneg sys u hρ hψ hφ y k z

/-- Joint measurability of `(z, ξ) ↦ infoStateKernel sys u y z ξ * σ ξ / φ y`. -/
lemma measurable_infoStateIntegrand {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (u : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ : Measurable σ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
        likelihoodRatio sys.φ sys.h p.2 y * σ p.2) := by
  have hψm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (p.1 - sys.b p.2 u)) :=
    hsys.2.2.1.measurable.comp
      (measurable_fst.sub (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))
  have hLm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (sys.μ * sys.L p.2 u)) :=
    (measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
      (measurable_snd.prodMk measurable_const))).exp
  have hhm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      likelihoodRatio sys.φ sys.h p.2 y) :=
    ((hsys.2.2.2.1.measurable.comp
      (measurable_const.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div_const
      (sys.φ y))
  exact ((hψm.mul hLm).mul hhm).mul (hσ.comp measurable_snd)

/-- Information-state update maps nonnegative integrable densities to nonnegative integrable
densities whenever `exp(μ L)` and `φ` are bounded above. -/
theorem infoStateUpdate_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_nn : ∀ ξ, 0 ≤ σ ξ) (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    Integrable (infoStateUpdate sys u y σ) volume ∧ Measurable (infoStateUpdate sys u y σ) := by
  have hjoint := measurable_infoStateIntegrand sys hsys u y hσ_meas
  have hmeas_out : Measurable (infoStateUpdate sys u y σ) :=
    hjoint.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨⟨hmeas_out.aestronglyMeasurable, ?_⟩, hmeas_out⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
      likelihoodRatio sys.φ sys.h p.2 y * σ p.2)
  have hf_nn : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      0 ≤ sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
        likelihoodRatio sys.φ sys.h p.2 y * σ p.2 := fun p ↦
    mul_nonneg (mul_nonneg (mul_nonneg (hsys.2.2.1.nonneg _) (Real.exp_pos _).le)
      (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h _ _)) (hσ_nn _)
  have hbound : ∫⁻ z, ∫⁻ ξ, f (z, ξ) ∂volume ∂volume < ⊤ := by
    rw [lintegral_lintegral_swap hjoint.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ξ, ∫⁻ z, f (z, ξ) ∂volume =
        ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ) := by
      intro ξ
      have hfactor : (fun z ↦ f (z, ξ)) = fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
          ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
            likelihoodRatio sys.φ sys.h ξ y * σ ξ) := by
        ext z
        simp only [f]
        rw [← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]
        congr 1
        ring
      have hmψ : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
        (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
      rw [hfactor, lintegral_mul_const _ hmψ]
      have hψ1 : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume = 1 := by
        have hsh : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume =
            ∫⁻ w, ENNReal.ofReal (sys.ψ w) ∂volume := by
          simpa [sub_eq_add_neg] using
            lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (sys.ψ w)) (-sys.b ξ u)
        rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.1.integrable
          (ae_of_all _ hsys.2.2.1.nonneg), hsys.2.2.1.integral_eq_one, ENNReal.ofReal_one]
      rw [hψ1, one_mul]
    simp_rw [hinner]
    let C := (sys.φ y)⁻¹ * φHat * l
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      (le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0))) (le_trans (Real.exp_pos _).le (hl 0 0))
    have hle : ∀ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ) ≤ ENNReal.ofReal C * ENNReal.ofReal (σ ξ) := by
      intro ξ
      rw [← ENNReal.ofReal_mul hC_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlr : likelihoodRatio sys.φ sys.h ξ y ≤ (sys.φ y)⁻¹ * φHat := by
        rw [likelihoodRatio, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hφHat _) (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      calc
        Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ
          ≤ l * ((sys.φ y)⁻¹ * φHat) * σ ξ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hl ξ u) hlr (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h ξ y)
                (le_trans (Real.exp_pos _).le (hl 0 0)))
              (hσ_nn ξ)
        _ = C * σ ξ := by simp only [C]; ring
    calc
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
          likelihoodRatio sys.φ sys.h ξ y * σ ξ) ∂volume
        ≤ ∫⁻ ξ, ENNReal.ofReal C * ENNReal.ofReal (σ ξ) ∂volume := lintegral_mono hle
      _ = ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal (σ ξ) ∂volume :=
          lintegral_const_mul _ hσ_meas.ennreal_ofReal
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
          rw [← ofReal_integral_eq_lintegral_ofReal hσ_int (ae_of_all _ hσ_nn)]
          exact ENNReal.ofReal_lt_top)
  have hpoint : ∀ z, ‖infoStateUpdate sys u y σ z‖ₑ ≤ ∫⁻ ξ, f (z, ξ) ∂volume := by
    intro z
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn (z, ξ))]
  exact lt_of_le_of_lt (lintegral_mono hpoint) hbound

/-- For a.e. `z`, the integrand of `infoStateUpdate` is integrable in `ξ`. -/
lemma infoStateUpdate_ae_integrable {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ_nn : ∀ ξ, 0 ≤ σ ξ) (hσ_meas : Measurable σ) (hσ_int : Integrable σ volume) :
    ∀ᵐ z ∂volume, Integrable (fun ξ ↦ sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
      likelihoodRatio sys.φ sys.h ξ y * σ ξ) volume := by
  have hjoint := measurable_infoStateIntegrand sys hsys u y hσ_meas
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (sys.ψ (p.1 - sys.b p.2 u) * Real.exp (sys.μ * sys.L p.2 u) *
      likelihoodRatio sys.φ sys.h p.2 y * σ p.2)
  have hlt : ∫⁻ z, ∫⁻ ξ, f (z, ξ) ∂volume ∂volume < ⊤ := by
    rw [lintegral_lintegral_swap hjoint.ennreal_ofReal.aemeasurable]
    have hinner : ∀ ξ, ∫⁻ z, f (z, ξ) ∂volume =
        ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ) := by
      intro ξ
      have hfactor : (fun z ↦ f (z, ξ)) = fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
          ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
            likelihoodRatio sys.φ sys.h ξ y * σ ξ) := by
        ext z
        simp only [f]
        rw [← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]
        congr 1; ring
      have hmψ : Measurable (fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
        (hsys.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
      rw [hfactor, lintegral_mul_const _ hmψ]
      have hψ1 : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume = 1 := by
        have hsh : ∫⁻ z, ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) ∂volume =
            ∫⁻ w, ENNReal.ofReal (sys.ψ w) ∂volume := by
          simpa [sub_eq_add_neg] using
            lintegral_add_right_eq_self (fun w ↦ ENNReal.ofReal (sys.ψ w)) (-sys.b ξ u)
        rw [hsh, ← ofReal_integral_eq_lintegral_ofReal hsys.2.2.1.integrable
          (ae_of_all _ hsys.2.2.1.nonneg), hsys.2.2.1.integral_eq_one, ENNReal.ofReal_one]
      rw [hψ1, one_mul]
    simp_rw [hinner]
    let C := (sys.φ y)⁻¹ * φHat * l
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      (le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0))) (le_trans (Real.exp_pos _).le (hl 0 0))
    have hle : ∀ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
        likelihoodRatio sys.φ sys.h ξ y * σ ξ) ≤ ENNReal.ofReal C * ENNReal.ofReal (σ ξ) := by
      intro ξ
      rw [← ENNReal.ofReal_mul hC_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlr : likelihoodRatio sys.φ sys.h ξ y ≤ (sys.φ y)⁻¹ * φHat := by
        rw [likelihoodRatio, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hφHat _) (inv_nonneg.mpr (hsys.2.2.2.1.nonneg y))
      calc
        Real.exp (sys.μ * sys.L ξ u) * likelihoodRatio sys.φ sys.h ξ y * σ ξ
          ≤ l * ((sys.φ y)⁻¹ * φHat) * σ ξ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hl ξ u) hlr (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h ξ y)
                (le_trans (Real.exp_pos _).le (hl 0 0)))
              (hσ_nn ξ)
        _ = C * σ ξ := by simp only [C]; ring
    calc
      ∫⁻ ξ, ENNReal.ofReal (Real.exp (sys.μ * sys.L ξ u) *
          likelihoodRatio sys.φ sys.h ξ y * σ ξ) ∂volume
        ≤ ∫⁻ ξ, ENNReal.ofReal C * ENNReal.ofReal (σ ξ) ∂volume := lintegral_mono hle
      _ = ENNReal.ofReal C * ∫⁻ ξ, ENNReal.ofReal (σ ξ) ∂volume :=
          lintegral_const_mul _ hσ_meas.ennreal_ofReal
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by
          rw [← ofReal_integral_eq_lintegral_ofReal hσ_int (ae_of_all _ hσ_nn)]
          exact ENNReal.ofReal_lt_top)
  have hae_lt : ∀ᵐ z ∂volume, ∫⁻ ξ, f (z, ξ) ∂volume < ⊤ :=
    ae_lt_top (hjoint.ennreal_ofReal.lintegral_prod_right') hlt.ne
  filter_upwards [hae_lt] with z hz
  refine ⟨(hjoint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hcongr : (fun ξ ↦ ‖sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
      likelihoodRatio sys.φ sys.h ξ y * σ ξ‖ₑ) = fun ξ ↦ f (z, ξ) := by
    ext ξ
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hsys.2.2.1.nonneg _) (Real.exp_pos _).le)
      (likelihoodRatio_nonneg hsys.2.2.2.1.nonneg sys.h _ _)) (hσ_nn _)
  rwa [hcongr]

lemma infoStateSeq_integrable {n m K : ℕ} (sys : ControlSystem n m K) (u : CausalControl m K)
    (hsys : IsControlSystem sys) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (y : Fin K → ℝ) :
    ∀ k, Integrable (infoStateSeq sys u y k) volume ∧ Measurable (infoStateSeq sys u y k)
  | 0 => ⟨hsys.2.1.integrable, hsys.2.1.measurable⟩
  | k + 1 => by
    have ih := infoStateSeq_integrable sys u hsys hφHat hl y k
    simp only [infoStateSeq]
    split_ifs
    · exact infoStateUpdate_integrable sys hsys hφHat hl _ _
        (infoStateSeq_nonneg sys u hsys.2.1.nonneg hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg y k)
        ih.2 ih.1
    · exact ih

end

end Papers.arxiv_2304_01134
