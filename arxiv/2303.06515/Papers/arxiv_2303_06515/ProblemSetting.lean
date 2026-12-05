module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Multistage Stochastic Optimization Problem Setting and Penalty Formulation

Formalizes Sections 2 and 6 (constraint penalization) of Dimitris Bertsimas and Kimberly Villalobos
Carballo, *"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.DisturbanceSeq`, `Papers.arxiv_2303_06515.PrefixDisturbance`,
  `Papers.arxiv_2303_06515.FullData`, `Papers.arxiv_2303_06515.PrefixData`,
  `Papers.arxiv_2303_06515.DecisionVec`: canonical multistage data prefixes and Euclidean decision
  vectors $\mathbb{R}^{r_1} \times \dots \times \mathbb{R}^{r_T}$.
* `Papers.arxiv_2303_06515.StandardRule`, `Papers.arxiv_2303_06515.AugmentedRule`,
  `Papers.arxiv_2303_06515.evalStandardRule`, `Papers.arxiv_2303_06515.evalAugmentedRule`,
  `Papers.arxiv_2303_06515.evalAtCovariate`: continuous non-anticipative decision rules
  $\hat{\mathcal{F}}$ and covariate-augmented continuous decision rules $\mathcal{F}$.
* `Papers.arxiv_2303_06515.condExpectedCost`,
  `Papers.arxiv_2303_06515.uncondExpectedCost`,
  `Papers.arxiv_2303_06515.uncondExpectedCost_eq_integral_condKernel`,
  `Papers.arxiv_2303_06515.isMinOn_condExpectedCost_of_isMinOn_uncondExpectedCost_of_discrete`
  and `..._of_continuous`:
  disintegration identity and equivalence between conditional problem `\eqref{main}` and
  unconditional problem `\eqref{main_unconditional}`.
* `Papers.arxiv_2303_06515.IsVecFeasible`, `Papers.arxiv_2303_06515.IsRuleFeasible`,
  `Papers.arxiv_2303_06515.constraintViolation`, `Papers.arxiv_2303_06515.penalizedLoss`:
  constrained problem `\eqref{constrained_version}` and penalty loss `\eqref{augmented_loss}`.

## Source correspondence

* Section 2 (`\label{sec:prob_setting}`, lines 229–250): `StandardRule`, `AugmentedRule`,
  `\eqref{main}` (`condExpectedCost`), `\eqref{main_unconditional}` (`uncondExpectedCost`), and
  disintegration optimality transfer.
* Section 6 (`\eqref{constrained_version}`, `\eqref{augmented_loss}`, lines 453–465):
  `IsVecFeasible`, `IsRuleFeasible`, `constraintViolation`, `penalizedLoss`.

## Formalization Notes

None in Section 2 or equations `\eqref{constrained_version}`–`\eqref{augmented_loss}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_06515

section Domains

/-- Full disturbance trajectory $\mathbf{w} = (\mathbf{w}_1, \dots, \mathbf{w}_T)$ indexed
0-based on `Fin T`. -/
abbrev DisturbanceSeq {T : ℕ} (W : Fin T → Type*) : Type _ :=
  ∀ t : Fin T, W t

/-- Disturbance prefix $\mathbf{w}_{1:t-1}$ observed prior to stage $t \in \mathrm{Fin}\;T$. -/
abbrev PrefixDisturbance {T : ℕ} (W : Fin T → Type*) (t : Fin T) : Type _ :=
  ∀ i : Fin t.1, W ⟨i.1, i.2.trans t.2⟩

/-- Joined covariate-disturbance data space
$\mathcal{Z} = \mathcal{X} \times \mathcal{W}_1 \times \dots \times \mathcal{W}_T$. -/
abbrev FullData (X : Type*) {T : ℕ} (W : Fin T → Type*) : Type _ :=
  X × DisturbanceSeq W

/-- Stage-$t$ prefix data space
$\mathcal{Z}_{0:t-1} = \mathcal{X} \times \mathcal{W}_1 \times \dots \times \mathcal{W}_{t-1}$. -/
abbrev PrefixData (X : Type*) {T : ℕ} (W : Fin T → Type*) (t : Fin T) : Type _ :=
  X × PrefixDisturbance W t

/-- Causal projection extracting $\mathbf{w}_{1:t-1}$ from a full disturbance path. -/
def prefixDistProj {T : ℕ} {W : Fin T → Type*} (t : Fin T) (w : DisturbanceSeq W) :
    PrefixDisturbance W t :=
  fun i ↦ w ⟨i.1, i.2.trans t.2⟩

theorem prefixDistProj_def {T : ℕ} {W : Fin T → Type*} (t : Fin T) (w : DisturbanceSeq W) :
    prefixDistProj t w = fun (i : Fin t.1) ↦ w ⟨i.1, i.2.trans t.2⟩ := by
  funext i; rw [prefixDistProj]

@[simp, grind =]
theorem prefixDistProj_apply {T : ℕ} {W : Fin T → Type*} (t : Fin T) (w : DisturbanceSeq W)
    (i : Fin t.1) : prefixDistProj t w i = w ⟨i.1, i.2.trans t.2⟩ := by
  rw [prefixDistProj_def]

@[fun_prop]
theorem continuous_prefixDistProj {T : ℕ} {W : Fin T → Type*} [∀ t, TopologicalSpace (W t)]
    (t : Fin T) : Continuous (prefixDistProj (W := W) t) := by
  rw [show prefixDistProj (W := W) t = fun w (i : Fin t.1) ↦ w ⟨i.1, i.2.trans t.2⟩ from
    funext (prefixDistProj_def t)]
  exact continuous_pi fun i ↦ continuous_apply (⟨i.1, i.2.trans t.2⟩ : Fin T)

@[fun_prop]
theorem measurable_prefixDistProj {T : ℕ} {W : Fin T → Type*} [∀ t, MeasurableSpace (W t)]
    (t : Fin T) : Measurable (prefixDistProj (W := W) t) := by
  rw [show prefixDistProj (W := W) t = fun w (i : Fin t.1) ↦ w ⟨i.1, i.2.trans t.2⟩ from
    funext (prefixDistProj_def t)]
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, i.2.trans t.2⟩ : Fin T)

/-- Causal projection $\mathbf{z} \mapsto \mathbf{z}_{0:t-1} = (\mathbf{x}, \mathbf{w}_{1:t-1})$.
-/
def prefixDataProj {X : Type*} {T : ℕ} {W : Fin T → Type*} (t : Fin T) (z : FullData X W) :
    PrefixData X W t :=
  (z.1, prefixDistProj t z.2)

theorem prefixDataProj_def {X : Type*} {T : ℕ} {W : Fin T → Type*} (t : Fin T) (z : FullData X W) :
    prefixDataProj t z = (z.1, prefixDistProj t z.2) := by
  rw [prefixDataProj]

@[simp, grind =]
theorem prefixDataProj_fst {X : Type*} {T : ℕ} {W : Fin T → Type*} (t : Fin T) (z : FullData X W) :
    (prefixDataProj t z).1 = z.1 := by
  rw [prefixDataProj_def]

@[simp, grind =]
theorem prefixDataProj_snd {X : Type*} {T : ℕ} {W : Fin T → Type*} (t : Fin T) (z : FullData X W) :
    (prefixDataProj t z).2 = prefixDistProj t z.2 := by
  rw [prefixDataProj_def]

@[fun_prop]
theorem continuous_prefixDataProj {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] (t : Fin T) :
    Continuous (prefixDataProj (X := X) (W := W) t) := by
  rw [show prefixDataProj (X := X) (W := W) t = fun z ↦ (z.1, prefixDistProj t z.2) from
    funext (prefixDataProj_def t)]
  exact continuous_fst.prodMk ((continuous_prefixDistProj t).comp continuous_snd)

@[fun_prop]
theorem measurable_prefixDataProj {X : Type*} {T : ℕ} {W : Fin T → Type*} [MeasurableSpace X]
    [∀ t, MeasurableSpace (W t)] (t : Fin T) :
    Measurable (prefixDataProj (X := X) (W := W) t) := by
  rw [show prefixDataProj (X := X) (W := W) t = fun z ↦ (z.1, prefixDistProj t z.2) from
    funext (prefixDataProj_def t)]
  exact measurable_fst.prodMk ((measurable_prefixDistProj t).comp measurable_snd)

end Domains

section DecisionRules

/-- Euclidean multistage decision vector $\mathbf{u} = (\mathbf{u}_1, \dots, \mathbf{u}_T)$ in
$\ell^2$-norm across stages $t \in \mathrm{Fin}\;T$ and coordinates $i \in \mathrm{Fin}\;(r\;t)$. -/
abbrev DecisionVec (T : ℕ) (r : Fin T → ℕ) : Type :=
  PiLp 2 (fun t : Fin T ↦ EuclideanSpace ℝ (Fin (r t)))

/-- Squared Euclidean norm formula $\sum_{t, i} u_{t,i}^2$ for `DecisionVec`. -/
theorem decisionVec_norm_sq {T : ℕ} {r : Fin T → ℕ} (v : DecisionVec T r) :
    ‖v‖ ^ 2 = ∑ t : Fin T, ∑ i : Fin (r t), (v t i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]

/-- Space $\hat{\mathcal{F}}$ of continuous standard decision rules
$\bar{\mathbf{u}}_t : \mathcal{W}_1 \times \dots \times \mathcal{W}_{t-1} \to \mathbb{R}^{r_t}$.
-/
abbrev StandardRule {T : ℕ} (W : Fin T → Type*) [∀ t, TopologicalSpace (W t)]
    (r : Fin T → ℕ) : Type _ :=
  (t : Fin T) → C(PrefixDisturbance W t, EuclideanSpace ℝ (Fin (r t)))

/-- Space $\mathcal{F}$ of continuous augmented decision rules
$\mathbf{u}_t : \mathcal{X} \times \mathcal{W}_1 \times \dots \times \mathcal{W}_{t-1} \to
\mathbb{R}^{r_t}$. -/
abbrev AugmentedRule (X : Type*) {T : ℕ} (W : Fin T → Type*) [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] (r : Fin T → ℕ) : Type _ :=
  (t : Fin T) → C(PrefixData X W t, EuclideanSpace ℝ (Fin (r t)))

/-- Evaluate a continuous standard decision rule $\bar{\mathbf{u}}$ on a disturbance sequence. -/
def evalStandardRule {T : ℕ} {W : Fin T → Type*} [∀ t, TopologicalSpace (W t)]
    {r : Fin T → ℕ} (uBar : StandardRule W r) (w : DisturbanceSeq W) : DecisionVec T r :=
  WithLp.toLp 2 fun t ↦ uBar t (prefixDistProj t w)

theorem evalStandardRule_def {T : ℕ} {W : Fin T → Type*} [∀ t, TopologicalSpace (W t)]
    {r : Fin T → ℕ} (uBar : StandardRule W r) (w : DisturbanceSeq W) :
    evalStandardRule uBar w = WithLp.toLp 2 fun t ↦ uBar t (prefixDistProj t w) := by
  rw [evalStandardRule]

@[simp, grind =]
theorem evalStandardRule_apply {T : ℕ} {W : Fin T → Type*} [∀ t, TopologicalSpace (W t)]
    {r : Fin T → ℕ} (uBar : StandardRule W r) (w : DisturbanceSeq W) (t : Fin T) :
    evalStandardRule uBar w t = uBar t (prefixDistProj t w) := by
  rw [evalStandardRule_def]

@[fun_prop]
theorem continuous_evalStandardRule {T : ℕ} {W : Fin T → Type*} [∀ t, TopologicalSpace (W t)]
    {r : Fin T → ℕ} (uBar : StandardRule W r) : Continuous (evalStandardRule uBar) := by
  rw [show evalStandardRule (W := W) uBar =
      fun w ↦ WithLp.toLp 2 fun t ↦ uBar t (prefixDistProj t w) from
    funext (evalStandardRule_def uBar)]
  exact (PiLp.continuous_toLp 2 (fun t ↦ EuclideanSpace ℝ (Fin (r t)))).comp
    (continuous_pi fun t ↦ (uBar t).continuous.comp (continuous_prefixDistProj t))

/-- Evaluate a continuous augmented decision rule $\mathbf{u}$ on $\mathbf{z} = (\mathbf{x},
\mathbf{w})$. -/
def evalAugmentedRule {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r)
    (z : FullData X W) : DecisionVec T r :=
  WithLp.toLp 2 fun t ↦ u t (prefixDataProj t z)

theorem evalAugmentedRule_def {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r)
    (z : FullData X W) :
    evalAugmentedRule u z = WithLp.toLp 2 fun t ↦ u t (prefixDataProj t z) := by
  rw [evalAugmentedRule]

@[simp, grind =]
theorem evalAugmentedRule_apply {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r)
    (z : FullData X W) (t : Fin T) :
    evalAugmentedRule u z t = u t (prefixDataProj t z) := by
  rw [evalAugmentedRule_def]

@[fun_prop]
theorem continuous_evalAugmentedRule {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r) :
    Continuous (evalAugmentedRule u) := by
  rw [show evalAugmentedRule (X := X) (W := W) u =
      fun z ↦ WithLp.toLp 2 fun t ↦ u t (prefixDataProj t z) from
    funext (evalAugmentedRule_def u)]
  exact (PiLp.continuous_toLp 2 (fun t ↦ EuclideanSpace ℝ (Fin (r t)))).comp
    (continuous_pi fun t ↦ (u t).continuous.comp (continuous_prefixDataProj t))

/-- Specialize an augmented decision rule $\mathbf{u} \in \mathcal{F}$ at fixed covariates
$\mathbf{x}_0$ to obtain a standard decision rule $\bar{\mathbf{u}}(\cdot) =
\mathbf{u}(\mathbf{x}_0, \cdot) \in \hat{\mathcal{F}}$. -/
def evalAtCovariate {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r) (x₀ : X) :
    StandardRule W r :=
  fun t ↦
    ⟨fun wPref ↦ u t (x₀, wPref), (u t).continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem evalAtCovariate_def {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r) (x₀ : X) :
    evalAtCovariate u x₀ = fun t ↦
      ⟨fun wPref ↦ u t (x₀, wPref),
        (u t).continuous.comp (continuous_const.prodMk continuous_id)⟩ := by
  funext t; rw [evalAtCovariate]

@[simp, grind =]
theorem evalAtCovariate_apply {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r) (x₀ : X)
    (t : Fin T) (wPref : PrefixDisturbance W t) :
    evalAtCovariate u x₀ t wPref = u t (x₀, wPref) := by
  rw [evalAtCovariate_def]; rfl

@[simp, grind =]
theorem evalStandardRule_evalAtCovariate {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (u : AugmentedRule X W r) (x₀ : X) (w : DisturbanceSeq W) :
    evalStandardRule (evalAtCovariate u x₀) w = evalAugmentedRule u (x₀, w) := by
  ext t i
  rw [evalStandardRule_apply, evalAugmentedRule_apply, evalAtCovariate_apply, prefixDataProj_def]

/-- Embed a standard decision rule into `AugmentedRule` as a rule constant in covariates. -/
def constInCovariate (X : Type*) {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (uBar : StandardRule W r) :
    AugmentedRule X W r :=
  fun t ↦ ⟨fun zPref ↦ uBar t zPref.2, (uBar t).continuous.comp continuous_snd⟩

theorem constInCovariate_def (X : Type*) {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (uBar : StandardRule W r) :
    constInCovariate X uBar =
      fun t ↦ ⟨fun zPref ↦ uBar t zPref.2, (uBar t).continuous.comp continuous_snd⟩ := by
  funext t; rw [constInCovariate]

@[simp, grind =]
theorem evalAtCovariate_constInCovariate {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (uBar : StandardRule W r) (x₀ : X) :
    evalAtCovariate (constInCovariate X uBar) x₀ = uBar := by
  ext t wPref i
  simp [evalAtCovariate_apply, constInCovariate_def]

/-- Replace an augmented rule at an isolated covariate point `x₀` by a standard rule `uBar`
when `X` carries the discrete topology. -/
def patchAtCovariate {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [DiscreteTopology X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (u : AugmentedRule X W r) (uBar : StandardRule W r) (x₀ : X) : AugmentedRule X W r :=
  fun t ↦
    ⟨fun p ↦ @ite _ (p.1 = x₀) (Classical.propDecidable _) (uBar t p.2) (u t p),
      continuous_iff_continuousAt.mpr fun p ↦ by
        classical
        by_cases hp : p.1 = x₀
        · have hop : IsOpen ({x₀} : Set X) := isOpen_discrete _
          have hev : (fun q : PrefixData X W t ↦
                if q.1 = x₀ then uBar t q.2 else u t q) =ᶠ[𝓝 p] fun q ↦ uBar t q.2 := by
            filter_upwards [(hop.preimage continuous_fst).mem_nhds hp] with q hq
            simp [Set.mem_preimage, Set.mem_singleton_iff] at hq
            simp [hq]
          exact ((uBar t).continuous.continuousAt.comp continuousAt_snd).congr hev.symm
        · have hcl : IsClosed ({x₀} : Set X) := isClosed_discrete _
          have hev : (fun q : PrefixData X W t ↦
                if q.1 = x₀ then uBar t q.2 else u t q) =ᶠ[𝓝 p] u t := by
            filter_upwards [(hcl.isOpen_compl.preimage continuous_fst).mem_nhds hp] with q hq
            simp [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hq
            simp [hq]
          exact (u t).continuous.continuousAt.congr hev.symm⟩

@[simp, grind =]
theorem evalAugmentedRule_patchAtCovariate_self {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [DiscreteTopology X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (u : AugmentedRule X W r) (uBar : StandardRule W r) (x₀ : X) (w : DisturbanceSeq W) :
    evalAugmentedRule (patchAtCovariate u uBar x₀) (x₀, w) = evalStandardRule uBar w := by
  ext t i
  simp [patchAtCovariate, evalAugmentedRule, evalStandardRule]

@[simp, grind =]
theorem evalAugmentedRule_patchAtCovariate_of_ne {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [DiscreteTopology X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (u : AugmentedRule X W r) (uBar : StandardRule W r) {x₀ x : X} (hx : x ≠ x₀)
    (w : DisturbanceSeq W) :
    evalAugmentedRule (patchAtCovariate u uBar x₀) (x, w) = evalAugmentedRule u (x, w) := by
  ext t i
  simp [patchAtCovariate, evalAugmentedRule, hx]

/-- Pointwise convex combination of an augmented rule with a standard rule modulated by a
continuous weight function $\chi : \mathcal{X} \to \mathbb{R}$. -/
def blendAugmentedRule {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r)
    (uBar : StandardRule W r) (χ : C(X, ℝ)) : AugmentedRule X W r :=
  fun t ↦
    ⟨fun p ↦ (1 - χ p.1) • u t p + χ p.1 • uBar t p.2,
      ((continuous_const.sub (χ.continuous.comp continuous_fst)).smul (u t).continuous).add
        ((χ.continuous.comp continuous_fst).smul ((uBar t).continuous.comp continuous_snd))⟩

theorem blendAugmentedRule_def {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (u : AugmentedRule X W r)
    (uBar : StandardRule W r) (χ : C(X, ℝ)) :
    blendAugmentedRule u uBar χ = fun t ↦
      ⟨fun p ↦ (1 - χ p.1) • u t p + χ p.1 • uBar t p.2,
        ((continuous_const.sub (χ.continuous.comp continuous_fst)).smul (u t).continuous).add
          ((χ.continuous.comp continuous_fst).smul ((uBar t).continuous.comp continuous_snd))⟩ := by
  funext t; rw [blendAugmentedRule]

@[simp, grind =]
theorem evalAugmentedRule_blendAugmentedRule {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ}
    (u : AugmentedRule X W r) (uBar : StandardRule W r) (χ : C(X, ℝ)) (z : FullData X W) :
    evalAugmentedRule (blendAugmentedRule u uBar χ) z =
      (1 - χ z.1) • evalAugmentedRule u z + χ z.1 • evalStandardRule uBar z.2 := by
  ext t i
  simp [blendAugmentedRule, evalAugmentedRule, evalStandardRule]

end DecisionRules

section ConstraintsAndPenalty

/-- Pointwise feasibility $g_q(\mathbf{v}) \le 0$ for $q \in \mathrm{Fin}\;Q$. -/
def IsVecFeasible {T Q : ℕ} {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) : Prop :=
  ∀ q : Fin Q, g q v ≤ 0

@[simp, grind =]
theorem isVecFeasible_iff {T Q : ℕ} {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) : IsVecFeasible g v ↔ ∀ q : Fin Q, g q v ≤ 0 := Iff.rfl

/-- Feasibility of an augmented decision rule `\eqref{constrained_version}` over all realizations
$\mathbf{z} \in \mathcal{Z}$. -/
def IsRuleFeasible {X : Type*} {T Q : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (u : AugmentedRule X W r) : Prop :=
  ∀ z : FullData X W, IsVecFeasible g (evalAugmentedRule u z)

@[simp, grind =]
theorem isRuleFeasible_iff {X : Type*} {T Q : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (u : AugmentedRule X W r) :
    IsRuleFeasible g u ↔ ∀ z : FullData X W, IsVecFeasible g (evalAugmentedRule u z) := Iff.rfl

/-- Convex combinations preserve `IsVecFeasible` when each constraint $g_q$ is convex. -/
theorem IsVecFeasible.convex_combo {T Q : ℕ} {r : Fin T → ℕ} {g : Fin Q → DecisionVec T r → ℝ}
    (hg : ∀ q, ConvexOn ℝ Set.univ (g q)) {v₁ v₂ : DecisionVec T r}
    (hv₁ : IsVecFeasible g v₁) (hv₂ : IsVecFeasible g v₂) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsVecFeasible g ((1 - θ) • v₁ + θ • v₂) := fun q ↦ by
  have hc := (hg q).2 (Set.mem_univ v₁) (Set.mem_univ v₂) (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hc
  exact hc.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ1) (hv₁ q))
    (mul_nonpos_of_nonneg_of_nonpos hθ0 (hv₂ q)))

/-- Sum of squared positive constraint violations
$\sum_{q=1}^Q \max(0, g_q(\mathbf{v}))^2$. -/
def constraintViolation {T Q : ℕ} {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) : ℝ :=
  ∑ q : Fin Q, max (0 : ℝ) (g q v) ^ 2

theorem constraintViolation_def {T Q : ℕ} {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) :
    constraintViolation g v = ∑ q : Fin Q, max (0 : ℝ) (g q v) ^ 2 := by
  rw [constraintViolation]

theorem constraintViolation_nonneg {T Q : ℕ} {r : Fin T → ℕ} (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) : 0 ≤ constraintViolation g v := by
  rw [constraintViolation_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem constraintViolation_eq_zero_iff {T Q : ℕ} {r : Fin T → ℕ}
    (g : Fin Q → DecisionVec T r → ℝ) (v : DecisionVec T r) :
    constraintViolation g v = 0 ↔ IsVecFeasible g v := by
  rw [constraintViolation_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, max_eq_left_iff, isVecFeasible_iff]

/-- Penalty loss `\eqref{augmented_loss}`:
$c^\psi(\mathbf{u}(\mathbf{z}), \mathbf{z}) = c(\mathbf{u}(\mathbf{z}), \mathbf{z}) +
\psi \sum_{q=1}^Q \max(0, g_q(\mathbf{u}(\mathbf{z})))^2$. -/
def penalizedLoss {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (g : Fin Q → DecisionVec T r → ℝ) (ψ : ℝ)
    (v : DecisionVec T r) (z : FullData X W) : ℝ :=
  c v z + ψ * constraintViolation g v

theorem penalizedLoss_def {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (g : Fin Q → DecisionVec T r → ℝ) (ψ : ℝ)
    (v : DecisionVec T r) (z : FullData X W) :
    penalizedLoss c g ψ v z = c v z + ψ * constraintViolation g v := by
  rw [penalizedLoss]

@[simp, grind =]
theorem penalizedLoss_zero {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (g : Fin Q → DecisionVec T r → ℝ)
    (v : DecisionVec T r) (z : FullData X W) :
    penalizedLoss c g 0 v z = c v z := by
  simp [penalizedLoss_def]

theorem penalizedLoss_eq_of_isVecFeasible {X : Type*} {T Q : ℕ} {W : Fin T → Type*}
    {r : Fin T → ℕ} {c : DecisionVec T r → FullData X W → ℝ} {g : Fin Q → DecisionVec T r → ℝ}
    {ψ : ℝ} {v : DecisionVec T r} (hv : IsVecFeasible g v) (z : FullData X W) :
    penalizedLoss c g ψ v z = c v z := by
  simp [penalizedLoss_def, (constraintViolation_eq_zero_iff g v).mpr hv]

theorem le_penalizedLoss {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (g : Fin Q → DecisionVec T r → ℝ) {ψ : ℝ}
    (hψ : 0 ≤ ψ) (v : DecisionVec T r) (z : FullData X W) :
    c v z ≤ penalizedLoss c g ψ v z := by
  rw [penalizedLoss_def]
  exact le_add_of_nonneg_right (mul_nonneg hψ (constraintViolation_nonneg g v))

/-- Convexity of `v ↦ penalizedLoss c g ψ v z` whenever `c (·) z` and each `g q` are convex and
`0 ≤ ψ`. -/
theorem convexOn_penalizedLoss {X : Type*} {T Q : ℕ} {W : Fin T → Type*} {r : Fin T → ℕ}
    {c : DecisionVec T r → FullData X W → ℝ} {g : Fin Q → DecisionVec T r → ℝ} {ψ : ℝ}
    (hψ : 0 ≤ ψ) (hc : ∀ z, ConvexOn ℝ Set.univ (fun v ↦ c v z))
    (hg : ∀ q, ConvexOn ℝ Set.univ (g q)) (z : FullData X W) :
    ConvexOn ℝ Set.univ (fun v ↦ penalizedLoss c g ψ v z) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [penalizedLoss_def, constraintViolation_def, smul_eq_mul]
  have hc_ineq := (hc z).2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
  simp only [smul_eq_mul] at hc_ineq
  have hg_ineq : ∑ q : Fin Q, max (0 : ℝ) (g q (a • v₁ + b • v₂)) ^ 2 ≤
      a * ∑ q : Fin Q, max (0 : ℝ) (g q v₁) ^ 2 + b * ∑ q : Fin Q, max (0 : ℝ) (g q v₂) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hgq := (hg q).2 (Set.mem_univ v₁) (Set.mem_univ v₂) ha hb hab
    simp only [smul_eq_mul] at hgq
    have hm_le : max (0 : ℝ) (g q (a • v₁ + b • v₂)) ≤
        a * max (0 : ℝ) (g q v₁) + b * max (0 : ℝ) (g q v₂) :=
      max_le (by positivity)
        (hgq.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
    have hsq1 : max (0 : ℝ) (g q (a • v₁ + b • v₂)) ^ 2 ≤
        (a * max (0 : ℝ) (g q v₁) + b * max (0 : ℝ) (g q v₂)) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hm_le 2
    have hsq2 : (a * max (0 : ℝ) (g q v₁) + b * max (0 : ℝ) (g q v₂)) ^ 2 ≤
        a * max (0 : ℝ) (g q v₁) ^ 2 + b * max (0 : ℝ) (g q v₂) ^ 2 := by
      have hdiff : a * max (0 : ℝ) (g q v₁) ^ 2 + b * max (0 : ℝ) (g q v₂) ^ 2 -
          (a * max (0 : ℝ) (g q v₁) + b * max (0 : ℝ) (g q v₂)) ^ 2 =
          a * b * (max (0 : ℝ) (g q v₁) - max (0 : ℝ) (g q v₂)) ^ 2 := by
        linear_combination -(a * max (0 : ℝ) (g q v₁) ^ 2 + b * max (0 : ℝ) (g q v₂) ^ 2) * hab
      have hnn : 0 ≤ a * b * (max (0 : ℝ) (g q v₁) - max (0 : ℝ) (g q v₂)) ^ 2 := by positivity
      linarith
    exact hsq1.trans hsq2
  linarith [mul_le_mul_of_nonneg_left hg_ineq hψ]

end ConstraintsAndPenalty

section ObjectivesAndEquivalence

/-- Conditional expected cost `\eqref{main}` given covariates $\mathbf{x}_0$ under conditional law
$\mu_{\mathbf{w} \mid \mathbf{x}_0}$: $\mathbb{E}_{\mathbf{w} \mid \mathbf{x}}[
c(\bar{\mathbf{u}}(\mathbf{w}), \mathbf{x}, \mathbf{w}) \mid \mathbf{x} = \mathbf{x}_0]$. -/
def condExpectedCost {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [∀ t, TopologicalSpace (W t)] [MeasurableSpace (DisturbanceSeq W)] {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ)
    (μ_cond : Measure (DisturbanceSeq W)) (x₀ : X) (uBar : StandardRule W r) : ℝ :=
  ∫ w, c (evalStandardRule uBar w) (x₀, w) ∂μ_cond

theorem condExpectedCost_def {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [∀ t, TopologicalSpace (W t)] [MeasurableSpace (DisturbanceSeq W)] {r : Fin T → ℕ}
    (c : DecisionVec T r → FullData X W → ℝ) (μ_cond : Measure (DisturbanceSeq W)) (x₀ : X)
    (uBar : StandardRule W r) :
    condExpectedCost c μ_cond x₀ uBar = ∫ w, c (evalStandardRule uBar w) (x₀, w) ∂μ_cond := by
  rw [condExpectedCost]

/-- Unconditional expected cost `\eqref{main_unconditional}` over $\mathbf{z} = (\mathbf{x},
\mathbf{w})$: $\mathbb{E}_{\mathbf{z}}[c(\mathbf{u}(\mathbf{z}), \mathbf{z})]$. -/
def uncondExpectedCost {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] [MeasurableSpace X] [MeasurableSpace (DisturbanceSeq W)]
    {r : Fin T → ℕ} (c : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W))
    (u : AugmentedRule X W r) : ℝ :=
  ∫ z, c (evalAugmentedRule u z) z ∂μ

theorem uncondExpectedCost_def {X : Type*} {T : ℕ} {W : Fin T → Type*} [TopologicalSpace X]
    [∀ t, TopologicalSpace (W t)] [MeasurableSpace X] [MeasurableSpace (DisturbanceSeq W)]
    {r : Fin T → ℕ} (c : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W))
    (u : AugmentedRule X W r) :
    uncondExpectedCost c μ u = ∫ z, c (evalAugmentedRule u z) z ∂μ := by
  rw [uncondExpectedCost]

/-- **Disintegration of the unconditional problem**: for any integrable augmented decision rule
$\mathbf{u} \in \mathcal{F}$, `uncondExpectedCost` equals the marginal integral over $\mathbf{x}$
of `condExpectedCost` under `μ.condKernel x`. -/
theorem uncondExpectedCost_eq_integral_condKernel {X : Type*} {T : ℕ} {W : Fin T → Type*}
    [TopologicalSpace X] [∀ t, TopologicalSpace (W t)] [MeasurableSpace X]
    [∀ t, MeasurableSpace (W t)] [StandardBorelSpace (DisturbanceSeq W)]
    [Nonempty (DisturbanceSeq W)] {r : Fin T → ℕ} (c : DecisionVec T r → FullData X W → ℝ)
    {μ : Measure (FullData X W)} [IsFiniteMeasure μ] {u : AugmentedRule X W r}
    (hint : Integrable (fun z ↦ c (evalAugmentedRule u z) z) μ) :
    uncondExpectedCost c μ u =
      ∫ x, condExpectedCost c (μ.condKernel x) x (evalAtCovariate u x) ∂μ.fst := by
  rw [uncondExpectedCost_def, ← Measure.integral_condKernel hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [condExpectedCost_def]

/-- Conditional optimality of `evalAtCovariate uStar x₀` for `\eqref{main}` under `μ.condKernel x₀`
when `uStar` minimizes `uncondExpectedCost` over `S` and `x₀` is a covariate atom
`μ.fst {x₀} ≠ 0` such that patching at `x₀` remains in `S`. -/
theorem isMinOn_condExpectedCost_of_isMinOn_uncondExpectedCost_of_discrete {X : Type*} {T : ℕ}
    {W : Fin T → Type*} [TopologicalSpace X] [DiscreteTopology X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace X] [∀ t, MeasurableSpace (W t)] [MeasurableSingletonClass X]
    [StandardBorelSpace (DisturbanceSeq W)] [Nonempty (DisturbanceSeq W)] {r : Fin T → ℕ}
    {c : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsFiniteMeasure μ]
    {S : Set (AugmentedRule X W r)} {uStar : AugmentedRule X W r}
    (hmin : IsMinOn (uncondExpectedCost c μ) S uStar)
    (hint : ∀ u ∈ S, Integrable (fun z ↦ c (evalAugmentedRule u z) z) μ)
    (huStar : uStar ∈ S) (x₀ : X) (hx₀ : μ.fst {x₀} ≠ 0)
    (Scond : Set (StandardRule W r))
    (hpatch : ∀ uBar ∈ Scond, patchAtCovariate uStar uBar x₀ ∈ S) :
    IsMinOn (condExpectedCost c (μ.condKernel x₀) x₀) Scond (evalAtCovariate uStar x₀) := by
  intro uBar huBar
  let uPatch := patchAtCovariate uStar uBar x₀
  have huPatch_mem : uPatch ∈ S := hpatch uBar huBar
  have hle : uncondExpectedCost c μ uStar ≤ uncondExpectedCost c μ uPatch := hmin huPatch_mem
  have hint1 := hint uStar huStar
  have hint2 := hint uPatch huPatch_mem
  rw [uncondExpectedCost_eq_integral_condKernel c hint1,
    uncondExpectedCost_eq_integral_condKernel c hint2] at hle
  have hf1_int : Integrable (fun x ↦ condExpectedCost c (μ.condKernel x) x
      (evalAtCovariate uStar x)) μ.fst := by
    simpa only [condExpectedCost_def, evalStandardRule_evalAtCovariate] using
      hint1.integral_condKernel
  have hf2_int : Integrable (fun x ↦ condExpectedCost c (μ.condKernel x) x
      (evalAtCovariate uPatch x)) μ.fst := by
    simpa only [condExpectedCost_def, evalStandardRule_evalAtCovariate] using
      hint2.integral_condKernel
  have hdiff_zero : ∀ x ≠ x₀,
      condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x) -
        condExpectedCost c (μ.condKernel x) x (evalAtCovariate uPatch x) = 0 := by
    intro x hx
    simp only [condExpectedCost_def, evalStandardRule_evalAtCovariate, uPatch,
      evalAugmentedRule_patchAtCovariate_of_ne uStar uBar hx, sub_self]
  have hdiff_le : ∫ x, (condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x) -
      condExpectedCost c (μ.condKernel x) x (evalAtCovariate uPatch x)) ∂μ.fst ≤ 0 := by
    rw [integral_sub hf1_int hf2_int]
    linarith
  have hset_eq : (∫ x, (condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x) -
        condExpectedCost c (μ.condKernel x) x (evalAtCovariate uPatch x)) ∂μ.fst) =
      ∫ x in ({x₀} : Set X), (condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x) -
        condExpectedCost c (μ.condKernel x) x (evalAtCovariate uPatch x)) ∂μ.fst :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hdiff_zero x (Set.mem_singleton_iff.not.mp hx)).symm
  have hconst_eq : (∫ x in ({x₀} : Set X),
        (condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x) -
          condExpectedCost c (μ.condKernel x) x (evalAtCovariate uPatch x)) ∂μ.fst) =
      ∫ _x in ({x₀} : Set X),
        (condExpectedCost c (μ.condKernel x₀) x₀ (evalAtCovariate uStar x₀) -
          condExpectedCost c (μ.condKernel x₀) x₀ (evalAtCovariate uPatch x₀)) ∂μ.fst :=
    setIntegral_congr_fun (MeasurableSet.singleton x₀) fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
  rw [hset_eq, hconst_eq, setIntegral_const, smul_eq_mul, Measure.real_def] at hdiff_le
  have hpos_mass : 0 < (μ.fst {x₀}).toReal :=
    ENNReal.toReal_pos hx₀ (measure_ne_top _ _)
  have hval_le : condExpectedCost c (μ.condKernel x₀) x₀ (evalAtCovariate uStar x₀) -
      condExpectedCost c (μ.condKernel x₀) x₀ (evalAtCovariate uPatch x₀) ≤ 0 :=
    nonpos_of_mul_nonpos_right hdiff_le hpos_mass
  have huPatch_eq : evalAtCovariate uPatch x₀ = uBar := by
    ext t wPref i
    simp [uPatch, patchAtCovariate, evalAtCovariate_apply]
  rw [huPatch_eq] at hval_le
  exact Set.mem_ofPred_eq.mpr (by linarith)

/-- Conditional optimality of `evalAtCovariate uStar x₀` for `\eqref{main}` on a metric covariate
space when `c` is convex in decisions, `x₀` belongs to the support of `μ.fst` (every ball
around `x₀` has positive marginal measure), and conditional expectations vary continuously at
`x₀`. -/
theorem isMinOn_condExpectedCost_of_isMinOn_uncondExpectedCost_of_continuous {X : Type*} {T : ℕ}
    {W : Fin T → Type*} [MetricSpace X] [∀ t, TopologicalSpace (W t)]
    [MeasurableSpace X] [OpensMeasurableSpace X] [∀ t, MeasurableSpace (W t)]
    [StandardBorelSpace (DisturbanceSeq W)] [Nonempty (DisturbanceSeq W)] {r : Fin T → ℕ}
    {c : DecisionVec T r → FullData X W → ℝ} {μ : Measure (FullData X W)} [IsFiniteMeasure μ]
    (hc_conv : ∀ z, ConvexOn ℝ Set.univ (fun v ↦ c v z))
    {S : Set (AugmentedRule X W r)} {uStar : AugmentedRule X W r}
    (hmin : IsMinOn (uncondExpectedCost c μ) S uStar)
    (hint : ∀ u ∈ S, Integrable (fun z ↦ c (evalAugmentedRule u z) z) μ)
    (huStar : uStar ∈ S) (x₀ : X) (hx₀_supp : ∀ δ > 0, 0 < μ.fst (Metric.ball x₀ δ))
    (Scond : Set (StandardRule W r))
    (hblend : ∀ (uBar : StandardRule W r) (χ : C(X, ℝ)),
      uBar ∈ Scond → (∀ x, χ x ∈ Icc (0 : ℝ) 1) → blendAugmentedRule uStar uBar χ ∈ S)
    (hconst_int : ∀ uBar ∈ Scond,
      Integrable (fun z ↦ c (evalStandardRule uBar z.2) z) μ)
    (hcont : ∀ uBar ∈ Scond, ContinuousAt
      (fun x ↦ condExpectedCost c (μ.condKernel x) x uBar -
        condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x)) x₀) :
    IsMinOn (condExpectedCost c (μ.condKernel x₀) x₀) Scond (evalAtCovariate uStar x₀) := by
  intro uBar huBar
  by_contra hlt
  simp only [Set.mem_ofPred_eq, not_le] at hlt
  set gdiff : X → ℝ := fun x ↦
    condExpectedCost c (μ.condKernel x) x uBar -
      condExpectedCost c (μ.condKernel x) x (evalAtCovariate uStar x)
  have hneg0 : gdiff x₀ < 0 := sub_lt_zero.mpr hlt
  have hnhds : {x | gdiff x < gdiff x₀ / 2} ∈ 𝓝 x₀ :=
    (hcont uBar huBar).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (show gdiff x₀ < gdiff x₀ / 2 by linarith))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let χ : C(X, ℝ) :=
    ⟨fun x ↦ max 0 (1 - dist x x₀ / δ),
      continuous_const.max
        (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ))⟩
  have hχ_bounds : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg hδ_pos.le))⟩
  let uBlend := blendAugmentedRule uStar uBar χ
  have huBlend_mem : uBlend ∈ S := hblend uBar χ huBar hχ_bounds
  have hint_star := hint uStar huStar
  have hint_blend := hint uBlend huBlend_mem
  have hint_const := hconst_int uBar huBar
  have hconv_pt : ∀ z : FullData X W,
      c (evalAugmentedRule uBlend z) z - c (evalAugmentedRule uStar z) z ≤
        χ z.1 * (c (evalStandardRule uBar z.2) z - c (evalAugmentedRule uStar z) z) := by
    intro z
    have hc2 := (hc_conv z).2 (Set.mem_univ (evalAugmentedRule uStar z))
      (Set.mem_univ (evalStandardRule uBar z.2))
      (sub_nonneg.mpr (hχ_bounds z.1).2) (hχ_bounds z.1).1 (by ring)
    simp only [smul_eq_mul, uBlend, evalAugmentedRule_blendAugmentedRule] at hc2 ⊢
    linarith
  have hdiff_int_z : Integrable (fun z ↦
      χ z.1 * (c (evalStandardRule uBar z.2) z - c (evalAugmentedRule uStar z) z)) μ := by
    have hbnd : Integrable
        (fun z ↦ |c (evalStandardRule uBar z.2) z - c (evalAugmentedRule uStar z) z|) μ :=
      (hint_const.sub hint_star).abs
    refine hbnd.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hχ_meas : Measurable (fun z : FullData X W ↦ χ z.1) :=
        χ.continuous.measurable.comp measurable_fst
      exact hχ_meas.aestronglyMeasurable.mul (hint_const.sub hint_star).1
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_bounds z.1).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ_bounds z.1).2
  have huncond_le : uncondExpectedCost c μ uBlend - uncondExpectedCost c μ uStar ≤
      ∫ z, χ z.1 * (c (evalStandardRule uBar z.2) z - c (evalAugmentedRule uStar z) z) ∂μ := by
    rw [uncondExpectedCost_def, uncondExpectedCost_def, ← integral_sub hint_blend hint_star]
    exact integral_mono (hint_blend.sub hint_star) hdiff_int_z hconv_pt
  rw [← Measure.integral_condKernel hdiff_int_z] at huncond_le
  have hae_cond : ∀ᵐ x ∂μ.fst,
      (∫ w, χ x * (c (evalStandardRule uBar w) (x, w) -
          c (evalAugmentedRule uStar (x, w)) (x, w)) ∂(μ.condKernel x)) =
        χ x * gdiff x := by
    filter_upwards [hint_const.condKernel_ae, hint_star.condKernel_ae] with x hx1 hx2
    rw [integral_const_mul, integral_sub hx1 hx2]
    rfl
  have hint_outer : Integrable (fun x ↦ ∫ w,
      χ x * (c (evalStandardRule uBar w) (x, w) -
        c (evalAugmentedRule uStar (x, w)) (x, w)) ∂(μ.condKernel x)) μ.fst :=
    hdiff_int_z.integral_condKernel
  have hint_prod : Integrable (fun x ↦ χ x * gdiff x) μ.fst :=
    hint_outer.congr hae_cond
  have houter_eq : (∫ x, ∫ w,
      χ x * (c (evalStandardRule uBar w) (x, w) -
        c (evalAugmentedRule uStar (x, w)) (x, w)) ∂(μ.condKernel x) ∂μ.fst) =
      ∫ x, χ x * gdiff x ∂μ.fst :=
    integral_congr_ae hae_cond
  rw [houter_eq] at huncond_le
  have hind_le : ∀ x, χ x * gdiff x ≤
      (Metric.ball x₀ (δ / 2)).indicator (fun _ ↦ gdiff x₀ / 4) x := by
    intro x
    by_cases hx_half : x ∈ Metric.ball x₀ (δ / 2)
    · have hx_ball : x ∈ Metric.ball x₀ δ :=
        Metric.ball_subset_ball (by linarith) hx_half
      have hx_diff : gdiff x < gdiff x₀ / 2 := hδ_ball hx_ball
      have hx_lt : dist x x₀ < δ / 2 := Metric.mem_ball.mp hx_half
      have hx_dist : dist x x₀ / δ < 1 / 2 := (div_lt_iff₀ hδ_pos).mpr (by linarith)
      have hx_chi : (1 / 2 : ℝ) ≤ χ x := by
        dsimp [χ]; exact le_max_of_le_right (by linarith)
      rw [Set.indicator_of_mem hx_half]
      nlinarith
    · rw [Set.indicator_of_notMem hx_half]
      by_cases hx_ball : x ∈ Metric.ball x₀ δ
      · have hx_diff : gdiff x < gdiff x₀ / 2 := hδ_ball hx_ball
        exact mul_nonpos_of_nonneg_of_nonpos (hχ_bounds x).1 (by linarith)
      · have hdist_ge : δ ≤ dist x x₀ := by
          simpa [Metric.mem_ball, not_lt] using hx_ball
        have hchi0 : χ x = 0 := by
          dsimp [χ]
          exact max_eq_left (sub_nonpos.mpr ((one_le_div hδ_pos).mpr hdist_ge))
        rw [hchi0, zero_mul]
  have hint_ind : Integrable
      ((Metric.ball x₀ (δ / 2)).indicator (fun _ ↦ gdiff x₀ / 4)) μ.fst :=
    (integrable_const _).indicator Metric.isOpen_ball.measurableSet
  have hint_strict : ∫ x, χ x * gdiff x ∂μ.fst ≤
      (gdiff x₀ / 4) * (μ.fst (Metric.ball x₀ (δ / 2))).toReal := by
    refine (integral_mono hint_prod hint_ind hind_le).trans_eq ?_
    rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_comm]
  have hmass_pos : 0 < (μ.fst (Metric.ball x₀ (δ / 2))).toReal :=
    ENNReal.toReal_pos (hx₀_supp (δ / 2) (half_pos hδ_pos)).ne' (measure_ne_top _ _)
  have hneg_val : (gdiff x₀ / 4) * (μ.fst (Metric.ball x₀ (δ / 2))).toReal < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hmass_pos
  have hge0 : 0 ≤ uncondExpectedCost c μ uBlend - uncondExpectedCost c μ uStar :=
    sub_nonneg.mpr (hmin huBlend_mem)
  linarith

end ObjectivesAndEquivalence

end Papers.arxiv_2303_06515
