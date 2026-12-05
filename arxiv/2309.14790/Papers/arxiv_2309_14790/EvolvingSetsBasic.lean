module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Erb, "Bounds on Mixing Time for
   Time-Inhomogeneous Markov Chains", arXiv:2309.14790, https://arxiv.org/abs/2309.14790v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.InhomogeneousMixing
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Evolving Sets: Stationary Flow, Martingale Property, and Conductance Quantities

This module formalizes Section 3.1 of Raphael Erb, *"Bounds on Mixing Time for Time-Inhomogeneous
Markov Chains"* (`arXiv:2309.14790v1`,
`markovMixingBounds.tex`, lines 195–295) under standard Lean axioms:

1. **Stationary flow**: `stationaryFlowPt`, `stationaryFlowSet`, nonnegativity, complement
   identities, incoming/outgoing marginals (`stationaryFlowPt_univ_left`,
   `stationaryFlowSet_univ_right`), and agreement with `ProbabilityTheory.inhomogStationaryLaw`
   (`stationaryFlowPt_eq_stationaryLaw`).
2. **Canonical product probability space and evolving set process**: `unitUniform`, `evoMeasure`,
   `evoFiltration`, `evolvingSetStep`, `evolvingSetProcess`, one-step inclusion probabilities
   (`unitUniform_prob_mem_step`, `evolvingSetProcess_prob_mem`), and measurability/step-mass API
   (`stepMass`, `measurable_stepMass`, `integrable_stepMass`, `integral_unitUniform_stepMass`,
   `measurableSet_evolvingSetStep_eq`, `measurableSet_evolvingSetProcess_eq`,
   `measurableSet_evolvingSetProcess_pred`, `stronglyMeasurable_comp_evolvingSetProcess`,
   `integrable_sqrt_sum_le`, `integral_indicator_comp_evolvingSet`,
   `measurePreserving_eval_evoMeasure`, `integral_comp_eval_evoMeasure`).
3. **Martingale property**: `MarkovMartProp` and `MartProp`, showing that $k \mapsto \pi_k(S_k)$
   is a martingale under `evoMeasure` with respect to `evoFiltration`.
4. **Positivity and conductance quantities**: `pi_pos_of_pi_zero_pos`,
   `pi_zero_pos_of_exists_neg`, `rateOfChange` ($g_t$), `piMin` ($\pi_t^{\mathrm{min}}$),
   `evoPsi` ($\psi_t$), `evoPhi` ($\Phi_t$), `bottleneckRatio` ($\Phi_t^*$), and `thetaSeq`
   ($\Theta_t$).

## Source correspondence

* `markovMixingBounds.tex`:
  * Section 3.1, Eq. (3.2)–(3.5): `stationaryFlowPt`, `stationaryFlowSet`,
    `stationaryFlowPt_univ_left`, `stationaryFlowSet_univ_right`,
    `stationaryFlowPt_eq_stationaryLaw`.
  * Section 3.1, Eq. (3.6)–(3.8): `unitUniform`, `evoMeasure`, `evoFiltration`,
    `evolvingSetStep`, `evolvingSetProcess`, `evolvingSetProcess_prob_mem`.
  * Section 3.1, Lemma 3.1 & Eq. (3.9): `MartProp`, `MarkovMartProp`.
  * Section 3.1, Eq. (3.10)–(3.14) and Section 3.2 ($\Theta_t$): `pi_pos_of_pi_zero_pos`,
    `pi_zero_pos_of_exists_neg`, `rateOfChange`, `piMin`, `evoPsi`, `evoPhi`, `bottleneckRatio`,
    `thetaSeq`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_14790

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Topology

/-! ### 1. Stationary Flow -/

section StationaryFlow

variable {V : Type*}

/-- Stationary flow from $A \subseteq V$ to $y \in V$ between times $t$ and $t + 1$:
$Q_{t+1}(A, y) = \sum_{x \in A} \pi_t(x)\,P_{t+1}(x, y)$. -/
noncomputable def stationaryFlowPt (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A : Finset V) (y : V) : ℝ :=
  ∑ x ∈ A, π t x * P (t + 1) x y

/-- Definitional unfolding of `stationaryFlowPt`. -/
theorem stationaryFlowPt_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A : Finset V) (y : V) :
    stationaryFlowPt P π t A y = ∑ x ∈ A, π t x * P (t + 1) x y := by rfl

/-- Evaluation formula for `stationaryFlowPt`. -/
@[simp, grind =]
theorem stationaryFlowPt_apply (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A : Finset V) (y : V) :
    stationaryFlowPt P π t A y = ∑ x ∈ A, π t x * P (t + 1) x y := by rfl

/-- Stationary flow from $A \subseteq V$ to $B \subseteq V$ between times $t$ and $t + 1$:
$Q_{t+1}(A, B) = \sum_{y \in B} Q_{t+1}(A, y)$. -/
noncomputable def stationaryFlowSet (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A B : Finset V) : ℝ :=
  ∑ y ∈ B, stationaryFlowPt P π t A y

/-- Definitional unfolding of `stationaryFlowSet`. -/
theorem stationaryFlowSet_def (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A B : Finset V) :
    stationaryFlowSet P π t A B = ∑ y ∈ B, stationaryFlowPt P π t A y := by rfl

/-- Evaluation formula for `stationaryFlowSet`. -/
@[simp, grind =]
theorem stationaryFlowSet_apply (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (A B : Finset V) :
    stationaryFlowSet P π t A B = ∑ y ∈ B, stationaryFlowPt P π t A y := by rfl

/-- Nonnegativity of pointwise stationary flow $Q_{t+1}(A, y) \ge 0$. -/
lemma stationaryFlowPt_nonneg [Fintype V] [DecidableEq V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (A : Finset V) (y : V) :
    0 ≤ stationaryFlowPt P π t A y :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg ((hπ t).1.nonneg x) ((hP (t + 1)).nonneg x y)

/-- Nonnegativity of set-to-set stationary flow $Q_{t+1}(A, B) \ge 0$. -/
lemma stationaryFlowSet_nonneg [Fintype V] [DecidableEq V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (A B : Finset V) :
    0 ≤ stationaryFlowSet P π t A B :=
  Finset.sum_nonneg fun y _ ↦ stationaryFlowPt_nonneg hP hπ t A y

/-- Additivity of pointwise stationary flow over a subset and its complement:
$Q_{t+1}(A, y) + Q_{t+1}(A^c, y) = Q_{t+1}(V, y)$. -/
lemma stationaryFlowPt_add_compl [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (A : Finset V) (y : V) :
    stationaryFlowPt P π t A y + stationaryFlowPt P π t Aᶜ y =
      stationaryFlowPt P π t Finset.univ y :=
  Finset.sum_add_sum_compl A fun x ↦ π t x * P (t + 1) x y

/-- Total incoming stationary flow to $y$ equals $\pi_{t+1}(y)$:
$Q_{t+1}(V, y) = \pi_{t+1}(y)$. -/
theorem stationaryFlowPt_univ_left [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (y : V) :
    stationaryFlowPt P π t Finset.univ y = π (t + 1) y := by
  have hinv := hasRankOneLimitAt_vecMul_inhomogTransition (by omega : t ≤ t + 1)
    (hπ t) (hπ (t + 1))
  simpa [stationaryFlowPt_apply, Matrix.vecMul, dotProduct] using (congrFun hinv y).symm

/-- Complementary incoming stationary flow identity:
$Q_{t+1}(A^c, y) = \pi_{t+1}(y) - Q_{t+1}(A, y)$. -/
lemma stationaryFlowPt_compl_left [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (A : Finset V) (y : V) :
    stationaryFlowPt P π t Aᶜ y = π (t + 1) y - stationaryFlowPt P π t A y := by
  linarith [stationaryFlowPt_add_compl P π t A y, stationaryFlowPt_univ_left hπ t y]

/-- Upper bound on pointwise stationary flow: $Q_{t+1}(A, y) \le \pi_{t+1}(y)$. -/
lemma stationaryFlowPt_le_pi [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (A : Finset V) (y : V) :
    stationaryFlowPt P π t A y ≤ π (t + 1) y := by
  linarith [stationaryFlowPt_compl_left hπ t A y, stationaryFlowPt_nonneg hP hπ t Aᶜ y]

/-- Total outgoing stationary flow from $A$ equals $\pi_t(A)$:
$Q_{t+1}(A, V) = \sum_{x \in A} \pi_t(x)$. -/
theorem stationaryFlowSet_univ_right [Fintype V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) (π : ℤ → V → ℝ) (t : ℤ) (A : Finset V) :
    stationaryFlowSet P π t A Finset.univ = ∑ x ∈ A, π t x := by
  simp only [stationaryFlowSet_apply, stationaryFlowPt_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, (hP (t + 1)).row_sum x, mul_one]

/-- Bridge between `stationaryFlowPt` and `ProbabilityTheory.inhomogStationaryLaw`. -/
theorem stationaryFlowPt_eq_stationaryLaw [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (A : Finset V) (y : V) :
    (inhomogStationaryLaw hP (fun u ↦ (hπ u).1)
      (fun r u hru ↦ hasRankOneLimitAt_vecMul_inhomogTransition hru (hπ r) (hπ u))).real
        {ω : ℤ → V | ω t ∈ A ∧ ω (t + 1) = y} =
      stationaryFlowPt P π t A y :=
  inhomogStationaryLaw_mem_pair_singleton hP _ _ t A y

end StationaryFlow

/-! ### 2. Uniform Measure, Canonical Filtration, and Evolving Set Process -/

section EvolvingSetDef

/-- Canonical uniform probability measure on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `unitUniform`. -/
theorem unitUniform_def : unitUniform = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform :=
  isProbabilityMeasure_iff.mpr <| by
    rw [unitUniform_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- Cumulative distribution function of `unitUniform` on $[0, 1]$. -/
lemma unitUniform_real_Iic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    unitUniform.real {u : ℝ | u ≤ p} = p := by
  rw [measureReal_def, unitUniform_def, Measure.restrict_apply' measurableSet_Icc]
  have hinter : {u : ℝ | u ≤ p} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) p := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0]

/-- Probability of $\{u \le p \land u \le 1/2\}$ under `unitUniform` for $p \ge 0$. -/
lemma unitUniform_real_Iic_inter_half {p : ℝ} (hp0 : 0 ≤ p) :
    unitUniform.real {u : ℝ | u ≤ p ∧ u ≤ (1 / 2 : ℝ)} = min p (1 / 2 : ℝ) := by
  rw [show {u : ℝ | u ≤ p ∧ u ≤ (1 / 2 : ℝ)} = {u : ℝ | u ≤ min p (1 / 2 : ℝ)} from
    Set.ext fun u ↦ by simp [le_min_iff]]
  exact unitUniform_real_Iic (le_min hp0 (by norm_num))
    ((min_le_right p (1 / 2 : ℝ)).trans (by norm_num))

/-- Almost every point under `unitUniform` lies in $(0, 1]$. -/
lemma ae_mem_Ioc_unitUniform : ∀ᵐ u ∂unitUniform, u ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [ae_iff]
  have hIoc : unitUniform (Set.Ioc (0 : ℝ) 1) = 1 := by
    rw [unitUniform_def, Measure.restrict_apply' measurableSet_Icc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]; norm_num
  rw [show {u : ℝ | u ∉ Set.Ioc (0 : ℝ) 1} = (Set.Ioc (0 : ℝ) 1)ᶜ from rfl,
    measure_compl measurableSet_Ioc (measure_ne_top unitUniform _), hIoc, measure_univ, tsub_self]

/-- Reflection $u \mapsto 1 - u$ preserves `unitUniform`. -/
lemma measurePreserving_one_sub_unitUniform :
    MeasurePreserving (fun u : ℝ ↦ 1 - u) unitUniform unitUniform := by
  refine ⟨by fun_prop, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs, unitUniform_def,
    Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨hu, h0, h1⟩ ↦ ⟨hu, by linarith, by linarith⟩,
      fun ⟨hu, h0, h1⟩ ↦ ⟨hu, by linarith, by linarith⟩⟩
  rw [hpre]
  exact ((volume : Measure ℝ).measurePreserving_sub_left 1).measure_preimage
    (hs.inter measurableSet_Icc).nullMeasurableSet

/-- Canonical i.i.d. $\mathrm{Uniform}[0, 1]$ product probability measure on
$\mathbb{N} \to \mathbb{R}$. -/
noncomputable def evoMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unitUniform)

/-- Definitional unfolding of `evoMeasure`. -/
theorem evoMeasure_def : evoMeasure = Measure.infinitePi (fun _ : ℕ ↦ unitUniform) := by rfl

instance instIsProbabilityMeasureEvoMeasure : IsProbabilityMeasure evoMeasure := by
  rw [evoMeasure_def]; infer_instance

/-- Each coordinate evaluation $\omega \mapsto \omega(k)$ preserves measure from `evoMeasure` to
`unitUniform`. -/
lemma measurePreserving_eval_evoMeasure (k : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) evoMeasure unitUniform := by
  rw [evoMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ unitUniform) k

/-- Change of variables for integrating a measurable function of a single coordinate under
`evoMeasure`. -/
lemma integral_comp_eval_evoMeasure (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω : ℕ → ℝ, f (ω k) ∂evoMeasure = ∫ u : ℝ, f u ∂unitUniform := by
  have hmp := measurePreserving_eval_evoMeasure k
  exact (integral_map hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hf.aestronglyMeasurable)).symm.trans (by rw [hmp.map_eq])

/-- Canonical coordinate filtration $\mathcal{F}_j = \sigma(\omega_0, \dots, \omega_j)$ on
$\mathbb{N} \to \mathbb{R}$. -/
def evoFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) where
  seq j := Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) (Finset.Iic j)
  mono' _ _ hij :=
    (Filtration.piFinset (X := fun _ : ℕ ↦ ℝ)).mono (Finset.Iic_subset_Iic.mpr hij)
  le' j := (Filtration.piFinset (X := fun _ : ℕ ↦ ℝ)).le (Finset.Iic j)

/-- Definitional unfolding of `evoFiltration`. -/
theorem evoFiltration_def :
    evoFiltration =
      ({ seq := fun j : ℕ ↦ Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) (Finset.Iic j)
         mono' := fun _ _ hij ↦
           (Filtration.piFinset (X := fun _ : ℕ ↦ ℝ)).mono (Finset.Iic_subset_Iic.mpr hij)
         le' := fun j ↦ (Filtration.piFinset (X := fun _ : ℕ ↦ ℝ)).le (Finset.Iic j) } :
        Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ))) := by rfl

/-- Evaluation of `evoFiltration` at time $j$. -/
@[simp, grind =]
theorem evoFiltration_apply (j : ℕ) :
    evoFiltration j = Filtration.piFinset (X := fun _ : ℕ ↦ ℝ) (Finset.Iic j) := by rfl

variable {V : Type*}

/-- One-step evolving set transition from $S \subseteq V$ at time $t$ driven by $u \in \mathbb{R}$:
$S_{t+1} = \{y \in V : u \le Q_{t+1}(S, y) / \pi_{t+1}(y)\}$. -/
noncomputable def evolvingSetStep [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) (u : ℝ) : Finset V :=
  Finset.univ.filter fun y : V ↦ u ≤ stationaryFlowPt P π t S y / π (t + 1) y

/-- Definitional unfolding of `evolvingSetStep`. -/
theorem evolvingSetStep_def [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) (u : ℝ) :
    evolvingSetStep P π t S u =
      Finset.univ.filter fun y : V ↦ u ≤ stationaryFlowPt P π t S y / π (t + 1) y := by rfl

/-- Membership characterization for `evolvingSetStep`. -/
@[simp, grind =]
theorem mem_evolvingSetStep_iff [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) (u : ℝ) (y : V) :
    y ∈ evolvingSetStep P π t S u ↔ u ≤ stationaryFlowPt P π t S y / π (t + 1) y := by
  rw [evolvingSetStep_def, Finset.mem_filter]; simp

/-- Level-set description of $\{u \in \mathbb{R} : y \in S_{t+1}(u)\}$ for `evolvingSetStep`. -/
lemma setOf_mem_evolvingSetStep [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) (y : V) :
    {u : ℝ | y ∈ evolvingSetStep P π t S u} =
      {u : ℝ | u ≤ stationaryFlowPt P π t S y / π (t + 1) y} := by
  ext u; simp

/-- Evolving set Markov chain $(S_{t_0 + k})_{k \ge 0}$ started at $S_{t_0} = S_0$ driven by
$\omega : \mathbb{N} \to \mathbb{R}$ (using $\omega(k+1)$ at step $k+1$). -/
noncomputable def evolvingSetProcess [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t₀ : ℤ) (S₀ : Finset V) (ω : ℕ → ℝ) : ℕ → Finset V
  | 0 => S₀
  | k + 1 => evolvingSetStep P π (t₀ + k) (evolvingSetProcess P π t₀ S₀ ω k) (ω (k + 1))

/-- Initial state of `evolvingSetProcess`. -/
@[simp, grind =]
theorem evolvingSetProcess_zero [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t₀ : ℤ) (S₀ : Finset V) (ω : ℕ → ℝ) :
    evolvingSetProcess P π t₀ S₀ ω 0 = S₀ := by rfl

/-- One-step recurrence of `evolvingSetProcess`. -/
@[simp, grind =]
theorem evolvingSetProcess_succ [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t₀ : ℤ) (S₀ : Finset V) (ω : ℕ → ℝ) (k : ℕ) :
    evolvingSetProcess P π t₀ S₀ ω (k + 1) =
      evolvingSetStep P π (t₀ + k) (evolvingSetProcess P π t₀ S₀ ω k) (ω (k + 1)) := by rfl

/-- One-step uniform inclusion identity:
$\mathbb{P}_{U}(y \in \text{evolvingSetStep}\,S_0\,U)\,\pi_{t+1}(y) = Q_{t+1}(S_0, y)$. -/
lemma unitUniform_prob_mem_step [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (S₀ : Finset V) (y : V) :
    unitUniform.real {u : ℝ | y ∈ evolvingSetStep P π t S₀ u} * π (t + 1) y =
      stationaryFlowPt P π t S₀ y := by
  by_cases hpy : π (t + 1) y = 0
  · have hq0 : stationaryFlowPt P π t S₀ y = 0 :=
      le_antisymm ((stationaryFlowPt_le_pi hP hπ t S₀ y).trans_eq hpy)
        (stationaryFlowPt_nonneg hP hπ t S₀ y)
    rw [hpy, mul_zero, hq0]
  · have hpos : 0 < π (t + 1) y := lt_of_le_of_ne ((hπ (t + 1)).1.nonneg y) (Ne.symm hpy)
    rw [setOf_mem_evolvingSetStep,
      unitUniform_real_Iic (div_nonneg (stationaryFlowPt_nonneg hP hπ t S₀ y) hpos.le)
        ((div_le_one hpos).mpr (stationaryFlowPt_le_pi hP hπ t S₀ y))]
    exact div_mul_cancel₀ _ hpy

/-- One-step marginal inclusion probability for `evolvingSetProcess`:
$\mathbb{P}_{S_0, t}(y \in S_{t+1})\,\pi_{t+1}(y) = Q_{t+1}(S_0, y)$. -/
theorem evolvingSetProcess_prob_mem [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (S₀ : Finset V) (y : V) :
    evoMeasure.real {ω | y ∈ evolvingSetProcess P π t S₀ ω 1} * π (t + 1) y =
      stationaryFlowPt P π t S₀ y := by
  have hmp := measurePreserving_eval_evoMeasure 1
  have hpre : {ω : ℕ → ℝ | y ∈ evolvingSetProcess P π t S₀ ω 1} =
      (fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' {u : ℝ | y ∈ evolvingSetStep P π t S₀ u} := by ext ω; simp
  have hmset : NullMeasurableSet {u : ℝ | y ∈ evolvingSetStep P π t S₀ u} unitUniform := by
    rw [setOf_mem_evolvingSetStep]; exact measurableSet_Iic.nullMeasurableSet
  rw [hpre, measureReal_def, hmp.measure_preimage hmset, ← measureReal_def]
  exact unitUniform_prob_mem_step hP hπ t S₀ y

end EvolvingSetDef

/-! ### 3. Measurability, Step Mass, and Martingale Property -/

section MartingaleSection

variable {V : Type*}

/-- Measurability of the single-step fiber $\{u \in \mathbb{R} : S_{t+1}(u) = T\}$. -/
lemma measurableSet_evolvingSetStep_eq [Fintype V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (S T : Finset V) :
    MeasurableSet {u : ℝ | evolvingSetStep P π t S u = T} := by
  classical
  have heq :
      {u : ℝ | evolvingSetStep P π t S u = T} =
        (⋂ y ∈ T, Set.Iic (stationaryFlowPt P π t S y / π (t + 1) y)) ∩
          (⋂ y ∈ Tᶜ, (Set.Iic (stationaryFlowPt P π t S y / π (t + 1) y))ᶜ) := by
    ext u
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_evolvingSetStep_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_Iic, Set.mem_compl_iff, Finset.mem_compl]
    exact ⟨fun h ↦ ⟨fun y hy ↦ (h y).mpr hy, fun y hy hu ↦ hy ((h y).mp hu)⟩,
      fun ⟨h1, h2⟩ y ↦ ⟨fun hu ↦ by_contra fun hy ↦ h2 y hy hu, h1 y⟩⟩
  rw [heq]
  exact (Finset.measurableSet_biInter T fun _ _ ↦ measurableSet_Iic).inter
    (Finset.measurableSet_biInter Tᶜ fun _ _ ↦ measurableSet_Iic.compl)

private lemma measurable_pi_eval_evoFiltration (j : ℕ) :
    @Measurable (ℕ → ℝ) ℝ (evoFiltration j) inferInstance (fun ω ↦ ω j) := by
  have heq : (fun ω : ℕ → ℝ ↦ ω j) =
      (fun η : (Finset.Iic j) → ℝ ↦ η ⟨j, Finset.mem_Iic.mpr le_rfl⟩) ∘
        (Finset.Iic j).restrict := rfl
  rw [heq, evoFiltration_apply, Filtration.piFinset_eq_comap_restrict]
  exact (measurable_pi_apply (⟨j, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic j)).comp
    (comap_measurable _)

/-- $\mathcal{F}_k$-measurability of the event $\{S_{t_0 + k} = T\}$. -/
lemma measurableSet_evolvingSetProcess_eq [Fintype V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t₀ : ℤ) (S₀ : Finset V) (k : ℕ) (T : Finset V) :
    MeasurableSet[evoFiltration k] {ω | evolvingSetProcess P π t₀ S₀ ω k = T} := by
  classical
  induction k generalizing T with
  | zero => by_cases h : S₀ = T <;> simp [h]
  | succ k ih =>
    have hunion :
        {ω : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω (k + 1) = T} =
          ⋃ S ∈ (Finset.univ : Finset (Finset V)),
            {ω : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω k = S} ∩
              (fun ω : ℕ → ℝ ↦ ω (k + 1)) ⁻¹' {u : ℝ | evolvingSetStep P π (t₀ + k) S u = T} := by
      ext ω; simp [evolvingSetProcess_succ]
    rw [hunion]
    exact Finset.measurableSet_biUnion Finset.univ fun S _ ↦
      (evoFiltration.mono (Nat.le_succ k) _ (ih S)).inter
        ((measurable_pi_eval_evoFiltration (k + 1))
          (measurableSet_evolvingSetStep_eq P π (t₀ + k) S T))

/-- $\mathcal{F}_k$-measurability of $\{S_{t_0 + k} \in Q\}$ for any set $Q$ of subsets of $V$. -/
lemma measurableSet_evolvingSetProcess_pred [Fintype V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t₀ : ℤ) (S₀ : Finset V)
    (k : ℕ) (Q : Set (Finset V)) :
    MeasurableSet[evoFiltration k] {ω | evolvingSetProcess P π t₀ S₀ ω k ∈ Q} := by
  classical
  rw [show {ω : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω k ∈ Q} =
      ⋃ T ∈ Finset.univ.filter (fun T : Finset V ↦ T ∈ Q),
        {ω : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω k = T} from Set.ext fun ω ↦ by simp]
  exact Finset.measurableSet_biUnion _ fun T _ ↦ measurableSet_evolvingSetProcess_eq P π t₀ S₀ k T

/-- Strong $\mathcal{F}_k$-measurability of any real-valued functional of $S_{t_0 + k}$. -/
lemma stronglyMeasurable_comp_evolvingSetProcess [Fintype V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t₀ : ℤ) (S₀ : Finset V) (k : ℕ)
    (g : Finset V → ℝ) :
    StronglyMeasurable[evoFiltration k] (fun ω ↦ g (evolvingSetProcess P π t₀ S₀ ω k)) := by
  classical
  have hsum :
      (fun ω : ℕ → ℝ ↦ g (evolvingSetProcess P π t₀ S₀ ω k)) =
        fun ω ↦ ∑ T : Finset V,
          {ω' : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω' k = T}.indicator (fun _ ↦ g T) ω := by
    ext ω; symm
    rw [Finset.sum_eq_single (evolvingSetProcess P π t₀ S₀ ω k)]
    · rw [Set.indicator_of_mem rfl]
    · intro T _ hT
      exact Set.indicator_of_notMem
        (show ω ∉ {ω' : ℕ → ℝ | evolvingSetProcess P π t₀ S₀ ω' k = T} from fun h ↦ hT h.symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun T _ ↦
    stronglyMeasurable_const.indicator (measurableSet_evolvingSetProcess_eq P π t₀ S₀ k T)

/-- Integrability of $\sqrt{f}$ on a probability space for a measurable function bounded above by
a constant $C$. -/
lemma integrable_sqrt_sum_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f) (C : ℝ) (hC : ∀ a, f a ≤ C) :
    Integrable (fun a ↦ Real.sqrt (f a)) μ := by
  refine Integrable.of_bound hm.sqrt.aestronglyMeasurable (Real.sqrt C) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hC a)

private lemma indep_evoFiltration_eval_succ (k : ℕ) :
    Indep (evoFiltration k)
      (MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω (k + 1)) inferInstance) evoMeasure := by
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) evoMeasure :=
    iIndepFun_infinitePi (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.Iic k : Set ℕ) {k + 1} := by
    rw [Set.disjoint_singleton_right, Finset.mem_coe, Finset.mem_Iic]; omega
  have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint hind
    (fun i ↦ measurable_pi_apply i) hdisj
  have hle1 : evoFiltration k ≤
      TauCeti.Probability.blockSigma (fun i (ω : ℕ → ℝ) ↦ ω i) (Finset.Iic k : Set ℕ) := by
    rw [evoFiltration_apply, TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
    exact le_rfl
  have hle2 : MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω (k + 1)) inferInstance ≤
      TauCeti.Probability.blockSigma (fun i (ω : ℕ → ℝ) ↦ ω i) {k + 1} := by
    rw [TauCeti.Probability.blockSigma_def]
    exact le_iSup₂ (f := fun i (_ : i ∈ ({k + 1} : Set ℕ)) ↦
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω i) inferInstance) (k + 1) (Set.mem_singleton _)
  exact indep_of_indep_of_le hblocks hle1 hle2

private lemma integrable_comp_eval_succ (k : ℕ) {f : ℝ → ℝ}
    (hf : Measurable f) (hfint : Integrable f unitUniform) :
    Integrable (fun ω : ℕ → ℝ ↦ f (ω (k + 1))) evoMeasure := by
  have hmp := measurePreserving_eval_evoMeasure (k + 1)
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_pi_apply (k + 1)).aemeasurable).mp (hmp.map_eq.symm ▸ hfint)

private lemma integral_indicator_mul_eval_succ {k : ℕ} {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[evoFiltration k] A) {f : ℝ → ℝ} (hf : Measurable f)
    (hfint : Integrable f unitUniform) :
    ∫ ω, A.indicator (fun ω' ↦ f (ω' (k + 1))) ω ∂evoMeasure =
      evoMeasure.real A * ∫ u, f u ∂unitUniform := by
  have hmA : MeasurableSet A := evoFiltration.le k A hA
  have hindep : IndepFun (A.indicator (1 : (ℕ → ℝ) → ℝ)) (fun ω ↦ f (ω (k + 1))) evoMeasure :=
    (Indep.indicator_indepFun (1 : ℝ) hA (indep_evoFiltration_eval_succ k)).comp measurable_id hf
  have hprod : A.indicator (fun ω' : ℕ → ℝ ↦ f (ω' (k + 1))) =
      (A.indicator (1 : (ℕ → ℝ) → ℝ)) * (fun ω ↦ f (ω (k + 1))) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [hprod, ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hindep
    ((integrable_const 1).indicator hmA).aestronglyMeasurable
    (integrable_comp_eval_succ k hf hfint).aestronglyMeasurable,
    integral_indicator_one hmA, integral_comp_eval_evoMeasure (k + 1) hf]

/-- One-step target mass $\pi_{t+1}(\text{evolvingSetStep}\,P\,\pi\,t\,T\,u)$ as a function of
the uniform draw $u \in \mathbb{R}$. -/
noncomputable def stepMass [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (T : Finset V) (u : ℝ) : ℝ :=
  ∑ z ∈ evolvingSetStep P π t T u, π (t + 1) z

/-- Definitional unfolding of `stepMass`. -/
theorem stepMass_def [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (T : Finset V) (u : ℝ) :
    stepMass P π t T u = ∑ z ∈ evolvingSetStep P π t T u, π (t + 1) z := by rfl

private lemma stepMass_eq_sum_indicator [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (T : Finset V) (u : ℝ) :
    stepMass P π t T u =
      ∑ z : V, {u' : ℝ | u' ≤ stationaryFlowPt P π t T z / π (t + 1) z}.indicator
        (fun _ ↦ π (t + 1) z) u := by
  simp only [stepMass_def, evolvingSetStep_def, Finset.sum_filter, Set.indicator_apply,
    Set.mem_ofPred_eq]

/-- Integrability of `stepMass` under `unitUniform`. -/
lemma integrable_stepMass [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (T : Finset V) : Integrable (stepMass P π t T) unitUniform := by
  rw [funext (stepMass_eq_sum_indicator P π t T)]
  exact integrable_finsetSum Finset.univ fun z _ ↦ (integrable_const _).indicator measurableSet_Iic

/-- Measurability of `stepMass`. -/
lemma measurable_stepMass [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (T : Finset V) : Measurable (stepMass P π t T) := by
  rw [funext (stepMass_eq_sum_indicator P π t T)]
  exact Finset.measurable_sum Finset.univ fun z _ ↦ measurable_const.indicator measurableSet_Iic

/-- Expected one-step mass $\int \pi_{t+1}(S_{t+1}(u))\,du = \pi_t(S_0)$. -/
lemma integral_unitUniform_stepMass [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (S₀ : Finset V) :
    ∫ u : ℝ, stepMass P π t S₀ u ∂unitUniform = ∑ z ∈ S₀, π t z := by
  have heq : stepMass P π t S₀ =
      fun u ↦ ∑ z : V, {u' : ℝ | z ∈ evolvingSetStep P π t S₀ u'}.indicator
        (fun _ ↦ π (t + 1) z) u := by
    ext u; simp only [stepMass_def, evolvingSetStep_def, Finset.sum_filter, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.indicator_apply, Set.mem_ofPred_eq]
  have hmeas_z : ∀ z : V, MeasurableSet {u' : ℝ | z ∈ evolvingSetStep P π t S₀ u'} := fun z ↦ by
    rw [setOf_mem_evolvingSetStep]; exact measurableSet_Iic
  rw [heq, integral_finsetSum Finset.univ fun z _ ↦ (integrable_const _).indicator (hmeas_z z)]
  refine (Finset.sum_congr rfl fun z _ ↦ ?_).trans (stationaryFlowSet_univ_right hP π t S₀)
  rw [integral_indicator_const _ (hmeas_z z), smul_eq_mul]
  exact unitUniform_prob_mem_step hP hπ t S₀ z

/-- One-step martingale identity for `evolvingSetProcess`:
$\mathbb{E}_{S_0, t}[\pi_{t+1}(S_{t+1})] = \pi_t(S_0)$. -/
theorem MarkovMartProp [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (t : ℤ) (S₀ : Finset V) :
    ∫ ω, (∑ z ∈ evolvingSetProcess P π t S₀ ω 1, π (t + 1) z) ∂evoMeasure =
      ∑ z ∈ S₀, π t z := by
  have heq : (fun ω : ℕ → ℝ ↦ ∑ z ∈ evolvingSetProcess P π t S₀ ω 1, π (t + 1) z) =
      fun ω ↦ stepMass P π t S₀ (ω 1) := by
    ext ω; simp only [stepMass_def, evolvingSetProcess_succ, evolvingSetProcess_zero,
      Nat.cast_zero, Int.add_zero]
  rw [heq, integral_comp_eval_evoMeasure 1 (measurable_stepMass P π t S₀)]
  exact integral_unitUniform_stepMass hP hπ t S₀

/-- Conditional disintegration over the finite state $S_k$ of `evolvingSetProcess` for an
$\mathcal{F}_k$-measurable event $A$ and a measurable functional $F(S_k, \omega_{k+1})$. -/
lemma integral_indicator_comp_evolvingSet [Fintype V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (S₀ : Finset V) (k : ℕ)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet[evoFiltration k] A)
    (F : Finset V → ℝ → ℝ) (hFm : ∀ T, Measurable (F T))
    (hFi : ∀ T, Integrable (F T) unitUniform) :
    ∫ ω, A.indicator (fun ω' ↦ F (evolvingSetProcess P π 0 S₀ ω' k) (ω' (k + 1))) ω ∂evoMeasure =
      ∑ T : Finset V,
        evoMeasure.real (A ∩ {ω | evolvingSetProcess P π 0 S₀ ω k = T}) *
          ∫ u, F T u ∂unitUniform := by
  classical
  let S : (ℕ → ℝ) → Finset V := fun ω ↦ evolvingSetProcess P π 0 S₀ ω k
  have hsplit :
      A.indicator (fun ω' ↦ F (S ω') (ω' (k + 1))) =
        fun ω ↦ ∑ T : Finset V, (A ∩ {ω' | S ω' = T}).indicator
          (fun ω' ↦ F T (ω' (k + 1))) ω := by
    ext ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]; symm
      rw [Finset.sum_eq_single (S ω)]
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ {ω' | S ω' = S ω} from ⟨hω, rfl⟩)]
      · intro T _ hT
        exact Set.indicator_of_notMem
          (show ω ∉ A ∩ {ω' | S ω' = T} from fun ⟨_, h2⟩ ↦ hT h2.symm) _
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Set.indicator_of_notMem hω]; symm
      exact Finset.sum_eq_zero fun T _ ↦
        Set.indicator_of_notMem (show ω ∉ A ∩ {ω' | S ω' = T} from fun ⟨h1, _⟩ ↦ hω h1) _
  have hint_T : ∀ T : Finset V,
      Integrable ((A ∩ {ω' | S ω' = T}).indicator (fun ω' ↦ F T (ω' (k + 1)))) evoMeasure :=
    fun T ↦ (integrable_comp_eval_succ k (hFm T) (hFi T)).indicator
      (evoFiltration.le k _ (hA.inter (measurableSet_evolvingSetProcess_eq P π 0 S₀ k T)))
  rw [hsplit, integral_finsetSum Finset.univ fun T _ ↦ hint_T T]
  exact Finset.sum_congr rfl fun T _ ↦ integral_indicator_mul_eval_succ
    (hA.inter (measurableSet_evolvingSetProcess_eq P π 0 S₀ k T)) (hFm T) (hFi T)

/-- Martingale property of the evolving set measure: the process $k \mapsto \pi_k(S_k)$ is a
martingale under `evoMeasure` with respect to the canonical coordinate filtration
`evoFiltration`. -/
theorem MartProp [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (S₀ : Finset V) :
    Martingale (fun k : ℕ ↦ fun ω : ℕ → ℝ ↦ ∑ z ∈ evolvingSetProcess P π 0 S₀ ω k, π k z)
      evoFiltration evoMeasure := by
  let M : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ∑ z ∈ evolvingSetProcess P π 0 S₀ ω k, π k z
  have hadp : StronglyAdapted evoFiltration M := fun k ↦
    stronglyMeasurable_comp_evolvingSetProcess P π 0 S₀ k (fun T : Finset V ↦ ∑ z ∈ T, π k z)
  have hint : ∀ k : ℕ, Integrable (M k) evoMeasure := fun k ↦ by
    refine Integrable.of_bound
      ((hadp k).measurable.mono (evoFiltration.le k) le_rfl).aestronglyMeasurable
      (∑ z : V, |π k z|) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_univ_sum_of_nonneg fun z ↦ abs_nonneg (π k z))
  refine martingale_of_setIntegral_eq_succ hadp hint fun k A hA ↦ ?_
  have hmA : MeasurableSet A := evoFiltration.le k A hA
  rw [← integral_indicator hmA, ← integral_indicator hmA]
  have h1 :
      ∫ ω, A.indicator (M (k + 1)) ω ∂evoMeasure =
        ∑ T : Finset V, evoMeasure.real (A ∩ {ω | evolvingSetProcess P π 0 S₀ ω k = T}) *
          ∑ z ∈ T, π k z := by
    have heq : A.indicator (M (k + 1)) =
        A.indicator (fun ω' ↦ stepMass P π k (evolvingSetProcess P π 0 S₀ ω' k) (ω' (k + 1))) := by
      ext ω; simp [M, stepMass_def, evolvingSetProcess_succ]
    rw [heq, integral_indicator_comp_evolvingSet P π S₀ k hA (stepMass P π k)
      (measurable_stepMass P π k) (integrable_stepMass P π k)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_unitUniform_stepMass hP hπ k T]
  have h0 :
      ∫ ω, A.indicator (M k) ω ∂evoMeasure =
        ∑ T : Finset V, evoMeasure.real (A ∩ {ω | evolvingSetProcess P π 0 S₀ ω k = T}) *
          ∑ z ∈ T, π k z := by
    rw [integral_indicator_comp_evolvingSet P π S₀ k hA
      (fun T (_ : ℝ) ↦ ∑ z ∈ T, π k z) (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)]
    simp [measureReal_def, measure_univ]
  exact h0.trans h1.symm

end MartingaleSection

/-! ### 4. Positivity, Rate of Change, Minimum Mass, and Conductance Quantities -/

section AuxiliaryQuantities

variable {V : Type*}

/-- Positivity propagation from time $0$: for a lazy inhomogeneous chain with target distributions
$(\pi_t)_{t \in \mathbb{Z}}$, if $\pi_0(x) > 0$ for all $x \in V$, then $\pi_t(x) > 0$ for all
$t \ge 0$ and all $x \in V$. -/
theorem pi_pos_of_pi_zero_pos [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x) {t : ℤ} (ht : 0 ≤ t) (x : V) :
    0 < π t x := by
  have hinv := hasRankOneLimitAt_vecMul_inhomogTransition ht (hπ 0) (hπ t)
  rw [hinv, Matrix.vecMul, dotProduct]
  have hterm : π 0 x * inhomogTransition P 0 t x x ≤
      ∑ z : V, π 0 z * inhomogTransition P 0 t z x :=
    Finset.single_le_sum (fun z _ ↦ mul_nonneg ((hπ 0).1.nonneg z)
      ((isStochasticMatrix_inhomogTransition hP 0 t).nonneg z x)) (Finset.mem_univ x)
  have hpos : 0 < π 0 x * inhomogTransition P 0 t x x :=
    mul_pos (hpi0 x) (lt_of_lt_of_le (by positivity)
      (inhomogTransition_self_pow_half_le hP hlazy ht x))
  exact hpos.trans_le hterm

/-- Strict positivity at time $0$ deduced from past support under laziness: if every state
$x \in V$ has $\pi_s(x) > 0$ at some $s < 0$, then $\pi_0(x) > 0$ for all $x \in V$. -/
theorem pi_zero_pos_of_exists_neg [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hsupp : ∀ x : V, ∃ s < (0 : ℤ), 0 < π s x) (x : V) :
    0 < π 0 x :=
  hasRankOneLimitAt_pos_of_lazy hP hlazy hπ 0 hsupp le_rfl x

/-- Time-step rate of change between $\pi_{t-1}$ and $\pi_t$:
$g_t = \min_{z \in V} \frac{\pi_{t-1}(z)}{\pi_t(z)}$. -/
noncomputable def rateOfChange [Fintype V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) : ℝ :=
  let _ := P
  Finset.univ.inf' Finset.univ_nonempty fun z : V ↦ π (t - 1) z / π t z

/-- Definitional unfolding of `rateOfChange`. -/
theorem rateOfChange_def [Fintype V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) :
    rateOfChange P π t =
      Finset.univ.inf' Finset.univ_nonempty fun z : V ↦ π (t - 1) z / π t z := by rfl

/-- Pointwise upper bound $g_t \le \pi_{t-1}(z) / \pi_t(z)$. -/
lemma rateOfChange_le [Fintype V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (z : V) :
    rateOfChange P π t ≤ π (t - 1) z / π t z :=
  Finset.inf'_le (fun w : V ↦ π (t - 1) w / π t w) (Finset.mem_univ z)

/-- Strict positivity $0 < g_t$ for all $t \ge 1$ under laziness and positivity at time $0$. -/
theorem rateOfChange_pos [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x) {t : ℤ} (ht : 1 ≤ t) :
    0 < rateOfChange P π t := by
  rw [rateOfChange_def, Finset.lt_inf'_iff]
  exact fun z _ ↦ div_pos
    (pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t - 1) z)
    (pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 (by omega : 0 ≤ t) z)

/-- Upper bound $g_t \le 1$ for all $t \in \mathbb{Z}$. -/
theorem rateOfChange_le_one [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) :
    rateOfChange P π t ≤ 1 := by
  by_cases hzero : ∃ z : V, π t z = 0
  · obtain ⟨z, hz⟩ := hzero
    exact (rateOfChange_le P π t z).trans (by rw [hz, div_zero]; exact zero_le_one)
  · push Not at hzero
    by_contra! hgt
    have hlt : ∀ z : V, π t z < π (t - 1) z := fun z ↦
      (one_lt_div (lt_of_le_of_ne ((hπ t).1.nonneg z) (Ne.symm (hzero z)))).mp
        (hgt.trans_le (rateOfChange_le P π t z))
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ ↦ hlt z
    rw [(hπ t).1.sum_eq_one, (hπ (t - 1)).1.sum_eq_one] at hsum
    exact lt_irrefl 1 hsum

/-- Minimum mass of the target distribution $\pi_t$:
$\pi_t^{\mathrm{min}} = \min_{z \in V} \pi_t(z)$. -/
noncomputable def piMin [Fintype V] [Nonempty V] (π : ℤ → V → ℝ) (t : ℤ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun z : V ↦ π t z

/-- Definitional unfolding of `piMin`. -/
theorem piMin_def [Fintype V] [Nonempty V] (π : ℤ → V → ℝ) (t : ℤ) :
    piMin π t = Finset.univ.inf' Finset.univ_nonempty fun z : V ↦ π t z := by rfl

/-- Pointwise bound $\pi_t^{\mathrm{min}} \le \pi_t(z)$. -/
lemma piMin_le [Fintype V] [Nonempty V] (π : ℤ → V → ℝ) (t : ℤ) (z : V) :
    piMin π t ≤ π t z :=
  Finset.inf'_le (fun w : V ↦ π t w) (Finset.mem_univ z)

/-- Strict positivity $0 < \pi_t^{\mathrm{min}}$ for all $t \ge 0$ under laziness and positivity at
time $0$. -/
theorem piMin_pos [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    (hlazy : ∀ s x, (1 / 2 : ℝ) ≤ P s x x)
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hpi0 : ∀ x : V, 0 < π 0 x) {t : ℤ} (ht : 0 ≤ t) :
    0 < piMin π t := by
  rw [piMin_def, Finset.lt_inf'_iff]
  exact fun z _ ↦ pi_pos_of_pi_zero_pos hP hlazy hπ hpi0 ht z

/-- Lower bound $\pi_t^{\mathrm{min}} \le \pi_t(S)$ for any nonempty subset $S \subseteq V$. -/
lemma piMin_le_sum [Fintype V] [DecidableEq V] [Nonempty V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) {S : Finset V} (hS : S.Nonempty) :
    piMin π t ≤ ∑ z ∈ S, π t z := by
  obtain ⟨z, hz⟩ := hS
  exact (piMin_le π t z).trans (Finset.single_le_sum (fun w _ ↦ (hπ t).1.nonneg w) hz)

/-- Evolving set contraction rate $\psi_t(S)$:
$\psi_t(S) = 1 - \mathbb{E}_{S, t-1}\left[\sqrt{\frac{\pi_t(S_t)}{\pi_{t-1}(S)}}\right]$. -/
noncomputable def evoPsi [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) : ℝ :=
  1 - ∫ ω, Real.sqrt ((∑ z ∈ evolvingSetProcess P π (t - 1) S ω 1, π t z) /
    (∑ z ∈ S, π (t - 1) z)) ∂evoMeasure

/-- Definitional unfolding of `evoPsi`. -/
theorem evoPsi_def [Fintype V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) (S : Finset V) :
    evoPsi P π t S =
      1 - ∫ ω, Real.sqrt ((∑ z ∈ evolvingSetProcess P π (t - 1) S ω 1, π t z) /
        (∑ z ∈ S, π (t - 1) z)) ∂evoMeasure := by rfl

/-- Time-dependent conductance of $S \subseteq V$ at step $t$:
$\Phi_t(S) = \frac{Q_t(S, S^c) + Q_t(S^c, S)}{2\,\pi_{t-1}(S)}$. -/
noncomputable def evoPhi [Fintype V] [DecidableEq V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) : ℝ :=
  (stationaryFlowSet P π (t - 1) S Sᶜ + stationaryFlowSet P π (t - 1) Sᶜ S) /
    (2 * ∑ z ∈ S, π (t - 1) z)

/-- Definitional unfolding of `evoPhi`. -/
theorem evoPhi_def [Fintype V] [DecidableEq V] (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) (S : Finset V) :
    evoPhi P π t S =
      (stationaryFlowSet P π (t - 1) S Sᶜ + stationaryFlowSet P π (t - 1) Sᶜ S) /
        (2 * ∑ z ∈ S, π (t - 1) z) := by rfl

/-- Nonnegativity of time-dependent conductance $\Phi_t(S) \ge 0$. -/
lemma evoPhi_nonneg [Fintype V] [DecidableEq V] {P : ℤ → Matrix V V ℝ}
    (hP : ∀ u, IsStochasticMatrix (P u)) {π : ℤ → V → ℝ}
    (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) (S : Finset V) :
    0 ≤ evoPhi P π t S :=
  div_nonneg
    (add_nonneg (stationaryFlowSet_nonneg hP hπ (t - 1) S Sᶜ)
      (stationaryFlowSet_nonneg hP hπ (t - 1) Sᶜ S))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun z _ ↦ (hπ (t - 1)).1.nonneg z))

/-- Time-dependent bottleneck ratio at step $t$:
$\Phi_t^* = \inf \{\Phi_t(S) : S \subseteq V \text{ nonempty},\ \pi_{t-1}(S) \le 1/2\}$
(defaulting to $1$ when $|V| = 1$). -/
noncomputable def bottleneckRatio [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) : ℝ :=
  let valid := Finset.univ.filter fun S : Finset V ↦
    S.Nonempty ∧ ∑ z ∈ S, π (t - 1) z ≤ (1 / 2 : ℝ)
  if h : valid.Nonempty then valid.inf' h (fun S ↦ evoPhi P π t S) else 1

/-- Definitional unfolding of `bottleneckRatio`. -/
theorem bottleneckRatio_def [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℤ) :
    bottleneckRatio P π t =
      let valid := Finset.univ.filter fun S : Finset V ↦
        S.Nonempty ∧ ∑ z ∈ S, π (t - 1) z ≤ (1 / 2 : ℝ)
      if h : valid.Nonempty then valid.inf' h (fun S ↦ evoPhi P π t S) else 1 := by rfl

/-- Nonnegativity of the bottleneck ratio $\Phi_t^* \ge 0$. -/
lemma bottleneckRatio_nonneg [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} (hP : ∀ u, IsStochasticMatrix (P u))
    {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u)) (t : ℤ) :
    0 ≤ bottleneckRatio P π t := by
  rw [bottleneckRatio_def]; dsimp only
  split_ifs with h
  · rw [Finset.le_inf'_iff]; exact fun S _ ↦ evoPhi_nonneg hP hπ t S
  · exact zero_le_one

/-- Upper bound $\Phi_t^* \le \Phi_t(S)$ for any nonempty $S \subseteq V$ with
$\pi_{t-1}(S) \le 1/2$. -/
lemma bottleneckRatio_le_of_mem [Fintype V] [DecidableEq V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    (t : ℤ) {S : Finset V} (hS : S.Nonempty) (hpi : ∑ z ∈ S, π (t - 1) z ≤ (1 / 2 : ℝ)) :
    bottleneckRatio P π t ≤ evoPhi P π t S := by
  let valid := Finset.univ.filter fun T : Finset V ↦
    T.Nonempty ∧ ∑ z ∈ T, π (t - 1) z ≤ (1 / 2 : ℝ)
  have hmem : S ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS, hpi⟩
  rw [bottleneckRatio_def]; dsimp only; rw [dite_eq_left ⟨S, hmem⟩]
  exact Finset.inf'_le (fun T ↦ evoPhi P π t T) hmem

/-- When $|V| \ge 2$, there exists a nonempty subset $S \subseteq V$ with
$\pi_{t-1}(S) \le 1/2$. -/
lemma exists_nonempty_sum_le_half_of_two_le_card [Fintype V] [DecidableEq V]
    {P : ℤ → Matrix V V ℝ} {π : ℤ → V → ℝ} (hπ : ∀ u, HasRankOneLimitAt P u (π u))
    (hcard : 2 ≤ Fintype.card V) (t : ℤ) :
    ∃ S : Finset V, S.Nonempty ∧ ∑ z ∈ S, π (t - 1) z ≤ (1 / 2 : ℝ) := by
  by_cases hex : ∃ x : V, π (t - 1) x ≤ (1 / 2 : ℝ)
  · obtain ⟨x, hx⟩ := hex; exact ⟨{x}, Finset.singleton_nonempty x, by simpa using hx⟩
  · push Not at hex
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hsum2 : π (t - 1) x + π (t - 1) y ≤ ∑ z : V, π (t - 1) z := by
      rw [← Finset.sum_pair hxy]
      exact Finset.sum_le_univ_sum_of_nonneg fun z ↦ (hπ (t - 1)).1.nonneg z
    rw [(hπ (t - 1)).1.sum_eq_one] at hsum2
    linarith [hex x, hex y]

/-- Uniform bottleneck parameter over steps $1 \le s \le \max(t, 1)$:
$\Theta_t = \min_{1 \le s \le \max(t, 1)} \left(\frac{1}{2} \frac{g_s}{1 - \frac{1}{2} g_s}
\Phi_s^*\right)^2$. -/
noncomputable def thetaSeq [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℕ) : ℝ :=
  (Finset.Icc 1 (max t 1)).inf' (Finset.nonempty_Icc.mpr (le_max_right t 1)) fun s : ℕ ↦
    ((1 / 2 : ℝ) * (rateOfChange P π s / (1 - (1 / 2 : ℝ) * rateOfChange P π s)) *
      bottleneckRatio P π s) ^ 2

/-- Definitional unfolding of `thetaSeq`. -/
theorem thetaSeq_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ) (t : ℕ) :
    thetaSeq P π t =
      (Finset.Icc 1 (max t 1)).inf' (Finset.nonempty_Icc.mpr (le_max_right t 1)) fun s : ℕ ↦
        ((1 / 2 : ℝ) * (rateOfChange P π s / (1 - (1 / 2 : ℝ) * rateOfChange P π s)) *
          bottleneckRatio P π s) ^ 2 := by rfl

/-- Upper bound on `thetaSeq` by any individual step $s \in [1, t]$. -/
lemma thetaSeq_le_of_mem [Fintype V] [DecidableEq V] [Nonempty V]
    (P : ℤ → Matrix V V ℝ) (π : ℤ → V → ℝ)
    {t s : ℕ} (hs : s ∈ Finset.Icc 1 t) :
    thetaSeq P π t ≤
      ((1 / 2 : ℝ) * (rateOfChange P π s / (1 - (1 / 2 : ℝ) * rateOfChange P π s)) *
        bottleneckRatio P π s) ^ 2 :=
  Finset.inf'_le _ (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans (le_max_left t 1)⟩)

end AuxiliaryQuantities

end

end Papers.arxiv_2309_14790
