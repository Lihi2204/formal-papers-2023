module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_12784.HellingerTesting
public import Papers.arxiv_2311_12784.Trimmed

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# Neighborhood Optimality Framework, Monotonicity, and Local Minimax Comparison

Formalization of Section 4, Appendix A, and Appendix C (`\label{def:lb}` through
`\label{def:admissibility}`) from Dang–Lee–Song–Valiant (`arXiv:2311.12784`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* `finiteMeanDistSet`, `atomlessFiniteMeanDistSet`, `deterministicEstimator`, `AchievesErrorLe`,
  `AchievesErrorLt`: finite-mean distribution classes and `(1 - δ)`-accuracy predicates.
* `NeighborhoodParetoBound`, `IsNeighborhoodOptimal`, `IndistinguishableAt`,
  `neighborhoodParetoBound_of_indistinguishable`.
* `NeighborhoodParetoBound.mono`, `IsNeighborhoodOptimal.mono`, `IsInstanceOptimal`,
  `IsAdmissible`, `no_instanceOptimal_estimator`,
  `isAdmissible_const`: monotonicity and interpolation between empty and full neighborhoods.
* `LocalMinimaxBound`, `IsLocallyMinimax`, `localMinimaxBound_of_singleton_neighborhoodParetoBound`,
  `exists_localMinimaxBound_not_neighborhoodParetoBound_gaussian`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The class `P_1` of all probability distributions on `ℝ` with a finite first moment. -/
def finiteMeanDistSet : Set (Measure ℝ) := {p | IsFiniteMeanDist p}

/-- Defining equation for `finiteMeanDistSet`. -/
theorem finiteMeanDistSet_def : finiteMeanDistSet = {p | IsFiniteMeanDist p} := by
  rw [finiteMeanDistSet]

/-- Membership characterization for `finiteMeanDistSet`. -/
@[simp, grind =] theorem mem_finiteMeanDistSet {p : Measure ℝ} :
    p ∈ finiteMeanDistSet ↔ IsFiniteMeanDist p := by rw [finiteMeanDistSet_def, mem_ofPred_eq]

/-- The class of all atomless probability distributions on `ℝ` with a finite first moment. -/
def atomlessFiniteMeanDistSet : Set (Measure ℝ) := {p | IsAtomlessFiniteMeanDist p}

/-- Defining equation for `atomlessFiniteMeanDistSet`. -/
theorem atomlessFiniteMeanDistSet_def :
    atomlessFiniteMeanDistSet = {p | IsAtomlessFiniteMeanDist p} := by
  rw [atomlessFiniteMeanDistSet]

/-- Membership characterization for `atomlessFiniteMeanDistSet`. -/
@[simp, grind =] theorem mem_atomlessFiniteMeanDistSet {p : Measure ℝ} :
    p ∈ atomlessFiniteMeanDistSet ↔ IsAtomlessFiniteMeanDist p := by
  rw [atomlessFiniteMeanDistSet_def, mem_ofPred_eq]

/-- Every atomless finite-mean distribution belongs to `finiteMeanDistSet`. -/
theorem atomlessFiniteMeanDistSet_subset_finiteMeanDistSet :
    atomlessFiniteMeanDistSet ⊆ finiteMeanDistSet := fun _ hp ↦ hp.toIsFiniteMeanDist

/-- Canonical embedding of a measurable deterministic estimator as a Markov kernel. -/
noncomputable def deterministicEstimator {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Kernel (Fin n → ℝ) ℝ := Kernel.deterministic f hf

/-- Defining equation for `deterministicEstimator`. -/
theorem deterministicEstimator_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    deterministicEstimator f hf = Kernel.deterministic f hf := by rw [deterministicEstimator]

/-- Pointwise evaluation of `deterministicEstimator`. -/
@[simp, grind =] theorem deterministicEstimator_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (x : Fin n → ℝ) :
    deterministicEstimator f hf x = Measure.dirac (f x) := by
  rw [deterministicEstimator_def, Kernel.deterministic_apply]

/-- A deterministic estimator is a Markov kernel. -/
instance isMarkovKernel_deterministicEstimator {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) : IsMarkovKernel (deterministicEstimator f hf) := by
  rw [deterministicEstimator_def]; infer_instance

/-- Composing a measure with `deterministicEstimator f hf` pushes the measure forward by `f`. -/
theorem deterministicEstimator_comp {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (μ : Measure (Fin n → ℝ)) : deterministicEstimator f hf ∘ₘ μ = μ.map f := by
  rw [deterministicEstimator_def, Measure.deterministic_comp_eq_map]

private lemma measurableSet_abs_sub_le (μ ε : ℝ) : MeasurableSet {x : ℝ | |x - μ| ≤ ε} :=
  (continuous_id.sub continuous_const |>.abs).measurable isClosed_Iic.measurableSet

private lemma measurableSet_abs_sub_lt (μ ε : ℝ) : MeasurableSet {x : ℝ | |x - μ| < ε} :=
  (continuous_id.sub continuous_const |>.abs).measurable measurableSet_Iio

/-- Estimator `κ` achieves error `≤ ε` with probability `≥ 1 - δ` over `n` i.i.d. samples. -/
def AchievesErrorLe {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) (p : Measure ℝ) (ε δ : ℝ) : Prop :=
  1 - δ ≤ (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | |x - distMean p| ≤ ε}

/-- Defining equation for `AchievesErrorLe`. -/
theorem achievesErrorLe_def {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) (p : Measure ℝ) (ε δ : ℝ) :
    AchievesErrorLe κ p ε δ =
      (1 - δ ≤ (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | |x - distMean p| ≤ ε}) := by
  rw [AchievesErrorLe]

/-- Estimator `κ` achieves error `< ε` with probability `≥ 1 - δ` over `n` i.i.d. samples. -/
def AchievesErrorLt {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) (p : Measure ℝ) (ε δ : ℝ) : Prop :=
  1 - δ ≤ (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | |x - distMean p| < ε}

/-- Defining equation for `AchievesErrorLt`. -/
theorem achievesErrorLt_def {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) (p : Measure ℝ) (ε δ : ℝ) :
    AchievesErrorLt κ p ε δ =
      (1 - δ ≤ (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | |x - distMean p| < ε}) := by
  rw [AchievesErrorLt]

/-- Failure-probability characterization of `AchievesErrorLe`. -/
theorem achievesErrorLe_iff_compl {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ]
    (p : Measure ℝ) [IsProbabilityMeasure p] (ε δ : ℝ) :
    AchievesErrorLe κ p ε δ ↔
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | ε < |x - distMean p|} ≤ δ := by
  rw [achievesErrorLe_def, show {x : ℝ | ε < |x - distMean p|} = {x | |x - distMean p| ≤ ε}ᶜ by
    ext x; simp, probReal_compl_eq_one_sub (measurableSet_abs_sub_le _ _)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Failure-probability characterization of `AchievesErrorLt`. -/
theorem achievesErrorLt_iff_compl {n : ℕ} (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ]
    (p : Measure ℝ) [IsProbabilityMeasure p] (ε δ : ℝ) :
    AchievesErrorLt κ p ε δ ↔
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {x | ε ≤ |x - distMean p|} ≤ δ := by
  rw [achievesErrorLt_def, show {x : ℝ | ε ≤ |x - distMean p|} = {x | |x - distMean p| < ε}ᶜ by
    ext x; simp, probReal_compl_eq_one_sub (measurableSet_abs_sub_lt _ _)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Evaluation of `AchievesErrorLe` on a deterministic measurable estimator. -/
theorem achievesErrorLe_deterministic {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (p : Measure ℝ) (ε δ : ℝ) :
    AchievesErrorLe (deterministicEstimator f hf) p ε δ ↔
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ p).real {x | |f x - distMean p| ≤ ε} := by
  rw [achievesErrorLe_def, deterministicEstimator_comp,
    map_measureReal_apply hf (measurableSet_abs_sub_le _ _)]; rfl

/-- Evaluation of `AchievesErrorLt` on a deterministic measurable estimator. -/
theorem achievesErrorLt_deterministic {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (p : Measure ℝ) (ε δ : ℝ) :
    AchievesErrorLt (deterministicEstimator f hf) p ε δ ↔
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ p).real {x | |f x - distMean p| < ε} := by
  rw [achievesErrorLt_def, deterministicEstimator_comp,
    map_measureReal_apply hf (measurableSet_abs_sub_lt _ _)]; rfl

/-- `AchievesErrorLe` is monotone in `ε` and `δ`. -/
theorem achievesErrorLe_mono {n : ℕ} {κ : Kernel (Fin n → ℝ) ℝ} [IsMarkovKernel κ]
    {p : Measure ℝ} [IsProbabilityMeasure p] {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h : AchievesErrorLe κ p ε₁ δ₁) (hε : ε₁ ≤ ε₂) (hδ : δ₁ ≤ δ₂) :
    AchievesErrorLe κ p ε₂ δ₂ := by
  rw [achievesErrorLe_def] at h ⊢
  linarith [measureReal_mono (μ := κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p))
    (show {x | |x - distMean p| ≤ ε₁} ⊆ {x | |x - distMean p| ≤ ε₂} from
      fun _ (hx : _ ≤ _) ↦ le_trans hx hε)]

/-- Strict accuracy `AchievesErrorLt` implies `AchievesErrorLe`. -/
theorem AchievesErrorLt.to_le {n : ℕ} {κ : Kernel (Fin n → ℝ) ℝ} [IsMarkovKernel κ]
    {p : Measure ℝ} [IsProbabilityMeasure p] {ε δ : ℝ} (h : AchievesErrorLt κ p ε δ) :
    AchievesErrorLe κ p ε δ := by
  rw [achievesErrorLt_def] at h; rw [achievesErrorLe_def]
  exact h.trans (measureReal_mono fun _ (hx : _ < _) ↦ le_of_lt hx)

/-- Constant estimator `fun _ ↦ β` achieves `AchievesErrorLe` when `|β - distMean p| ≤ ε`. -/
theorem achievesErrorLe_const {n : ℕ} (β : ℝ) {p : Measure ℝ} [IsProbabilityMeasure p]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (h : |β - distMean p| ≤ ε) :
    AchievesErrorLe (deterministicEstimator (fun (_ : Fin n → ℝ) ↦ β) measurable_const)
      p ε δ := by
  rw [achievesErrorLe_deterministic, show {x : Fin n → ℝ | |β - distMean p| ≤ ε} = univ by
    ext _; simp [h], probReal_univ]; linarith

/-- Constant estimator `fun _ ↦ β` achieves `AchievesErrorLt` when `|β - distMean p| < ε`. -/
theorem achievesErrorLt_const {n : ℕ} (β : ℝ) {p : Measure ℝ} [IsProbabilityMeasure p]
    {ε δ : ℝ} (hδ : 0 ≤ δ) (h : |β - distMean p| < ε) :
    AchievesErrorLt (deterministicEstimator (fun (_ : Fin n → ℝ) ↦ β) measurable_const)
      p ε δ := by
  rw [achievesErrorLt_deterministic, show {x : Fin n → ℝ | |β - distMean p| < ε} = univ by
    ext _; simp [h], probReal_univ]; linarith

/-- Definition `\label{def:lb}`: `ε` is a neighborhood Pareto bound for `D` wrt `N` at `(n, δ)`
if for every `p ∈ D`, no Markov kernel attains `≤ ε q` on `N p` and `< ε p` on `p`. -/
def NeighborhoodParetoBound (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ p ∈ D, ¬ ∃ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ ∧
    (∀ q ∈ N p, AchievesErrorLe κ q (ε q) δ) ∧ AchievesErrorLt κ p (ε p) δ

/-- Defining equation for `NeighborhoodParetoBound`. -/
theorem neighborhoodParetoBound_def (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    NeighborhoodParetoBound D N ε n δ =
      (∀ p ∈ D, ¬ ∃ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ ∧
        (∀ q ∈ N p, AchievesErrorLe κ q (ε q) δ) ∧ AchievesErrorLt κ p (ε p) δ) := by
  rw [NeighborhoodParetoBound]

/-- Universal characterization of `NeighborhoodParetoBound`. -/
theorem neighborhoodParetoBound_iff (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    NeighborhoodParetoBound D N ε n δ ↔
      ∀ p ∈ D, ∀ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ →
        (∀ q ∈ N p, AchievesErrorLe κ q (ε q) δ) → ¬ AchievesErrorLt κ p (ε p) δ := by
  rw [neighborhoodParetoBound_def]
  exact forall₂_congr fun _ _ ↦ by simp only [not_exists, not_and]

/-- Definition `\label{def:neighborhoodoptimality}`: `μhat` is `(κ, τ)`-neighborhood optimal for
`D` wrt `N` at `(n, δ)` if `1 < κ`, `1 < τ`, and some `ε ≥ 0` has
`min (ε ⌊n / τ⌋) (ε n)` a neighborhood Pareto bound while `μhat` attains `κ * ε` at `n` and
`⌊n / τ⌋`. -/
def IsNeighborhoodOptimal (D : Set (Measure ℝ)) (N : ℕ → ℝ → Measure ℝ → Set (Measure ℝ))
    (μhat : (m : ℕ) → Kernel (Fin m → ℝ) ℝ) (κ τ : ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  1 < κ ∧ 1 < τ ∧ ∃ ε : ℕ → Measure ℝ → ℝ, (∀ m p, 0 ≤ ε m p) ∧
    NeighborhoodParetoBound D (N n δ)
      (fun p ↦ min (ε (Nat.floor ((n : ℝ) / τ)) p) (ε n p)) n δ ∧
    (∀ p ∈ D, IsMarkovKernel (μhat n) ∧ AchievesErrorLe (μhat n) p (κ * ε n p) δ) ∧
    (∀ p ∈ D, IsMarkovKernel (μhat (Nat.floor ((n : ℝ) / τ))) ∧
      AchievesErrorLe (μhat (Nat.floor ((n : ℝ) / τ))) p
        (κ * ε (Nat.floor ((n : ℝ) / τ)) p) δ)

/-- Defining equation for `IsNeighborhoodOptimal`. -/
theorem isNeighborhoodOptimal_def (D : Set (Measure ℝ))
    (N : ℕ → ℝ → Measure ℝ → Set (Measure ℝ)) (μhat : (m : ℕ) → Kernel (Fin m → ℝ) ℝ)
    (κ τ : ℝ) (n : ℕ) (δ : ℝ) :
    IsNeighborhoodOptimal D N μhat κ τ n δ =
      (1 < κ ∧ 1 < τ ∧ ∃ ε : ℕ → Measure ℝ → ℝ, (∀ m p, 0 ≤ ε m p) ∧
        NeighborhoodParetoBound D (N n δ)
          (fun p ↦ min (ε (Nat.floor ((n : ℝ) / τ)) p) (ε n p)) n δ ∧
        (∀ p ∈ D, IsMarkovKernel (μhat n) ∧ AchievesErrorLe (μhat n) p (κ * ε n p) δ) ∧
        (∀ p ∈ D, IsMarkovKernel (μhat (Nat.floor ((n : ℝ) / τ))) ∧
          AchievesErrorLe (μhat (Nat.floor ((n : ℝ) / τ))) p
            (κ * ε (Nat.floor ((n : ℝ) / τ)) p) δ)) := by
  rw [IsNeighborhoodOptimal]

/-- Two distributions `p, q` are indistinguishable at `(n, δ)` if no binary Markov kernel has
both Type I and Type II errors at most `δ`. -/
def IndistinguishableAt (n : ℕ) (δ : ℝ) (p q : Measure ℝ) : Prop :=
  ∀ (κ : Kernel (Fin n → ℝ) Bool) [IsMarkovKernel κ],
    ¬ ((κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} ≤ δ ∧
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} ≤ δ)

/-- Defining equation for `IndistinguishableAt`. -/
theorem indistinguishableAt_def (n : ℕ) (δ : ℝ) (p q : Measure ℝ) :
    IndistinguishableAt n δ p q =
      (∀ (κ : Kernel (Fin n → ℝ) Bool) [IsMarkovKernel κ],
        ¬ ((κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} ≤ δ ∧
          (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} ≤ δ)) := by
  rw [IndistinguishableAt]

/-- Symmetry of `IndistinguishableAt`. -/
theorem indistinguishableAt_symm {n : ℕ} {δ : ℝ} {p q : Measure ℝ}
    (h : IndistinguishableAt n δ p q) : IndistinguishableAt n δ q p := by
  intro κ _ ⟨h1, h2⟩
  have hnot : Measurable (not : Bool → Bool) := fun _ _ ↦ trivial
  have := Kernel.IsMarkovKernel.map κ hnot
  have hmap (b₁ b₂ : Bool) (hb : b₁ = !b₂) (μ : Measure (Fin n → ℝ)) :
      ((κ.map not) ∘ₘ μ).real {b₁} = (κ ∘ₘ μ).real {b₂} := by
    rw [← Measure.map_comp _ _ hnot, map_measureReal_apply hnot (measurableSet_singleton _)]
    congr 1; ext b; rw [hb]; cases b <;> cases b₂ <;> simp
  exact h (κ.map not) ⟨by rwa [hmap false true rfl], by rwa [hmap true false rfl]⟩

/-- Logarithmic Hellinger closeness implies `IndistinguishableAt`. -/
theorem indistinguishableAt_of_hellinger_log {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hpos : 0 < 1 - InformationTheory.sqHellingerDist p q)
    (hlog : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      Real.log (1 - InformationTheory.sqHellingerDist p q)) :
    IndistinguishableAt n δ p q :=
  fun κ _ ↦ indistinguishable_of_hellinger_log p q hn hδ0 hδ1 hpos hlog κ

/-- Normalized product total-variation distance `< 1 - 2 * δ` implies `IndistinguishableAt`. -/
theorem indistinguishableAt_of_probTvDist_lt {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] {n : ℕ} {δ : ℝ}
    (htv : probTvDist (Measure.pi fun _ : Fin n ↦ p) (Measure.pi fun _ : Fin n ↦ q) <
      1 - 2 * δ) :
    IndistinguishableAt n δ p q := by
  intro κ _ ⟨h1, h2⟩
  set P := Measure.pi fun _ : Fin n ↦ p; set Q := Measure.pi fun _ : Fin n ↦ q
  have hcomp := probTvDist_comp_le κ (μ := P) (μ' := Q) (by simp)
  have habs := abs_measureReal_sub_le_probTvDist (κ ∘ₘ P) (κ ∘ₘ Q) (measurableSet_singleton true)
  have hp_compl := probReal_compl_eq_one_sub (μ := κ ∘ₘ P) (measurableSet_singleton true)
  rw [show ({true} : Set Bool)ᶜ = {false} by ext b; cases b <;> simp] at hp_compl
  linarith [(le_abs_self _).trans (habs.trans hcomp)]

private lemma not_achievesErrorLt_and_achievesErrorLe_of_indistinguishableAt {n : ℕ} {δ : ℝ}
    {p q : Measure ℝ} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {r₁ r₂ : ℝ}
    (hsep : r₁ + r₂ ≤ |distMean p - distMean q|) (hind : IndistinguishableAt n δ p q)
    {κ : Kernel (Fin n → ℝ) ℝ} [IsMarkovKernel κ]
    (hp_lt : AchievesErrorLt κ p r₁ δ) (hq_le : AchievesErrorLe κ q r₂ δ) : False := by
  let dec : ℝ → Bool := fun x ↦ if |x - distMean p| < r₁ then true else false
  have hdec : Measurable dec :=
    Measurable.ite (measurableSet_abs_sub_lt _ _) measurable_const measurable_const
  have := Kernel.IsMarkovKernel.map κ hdec
  have hfalse : ((κ.map dec) ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {false} ≤ δ := by
    rw [← Measure.map_comp _ _ hdec, map_measureReal_apply hdec (measurableSet_singleton false),
      show dec ⁻¹' {false} = {x : ℝ | r₁ ≤ |x - distMean p|} by ext x; simp [dec]]
    exact (achievesErrorLt_iff_compl κ p r₁ δ).mp hp_lt
  have htrue : ((κ.map dec) ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {true} ≤ δ := by
    rw [← Measure.map_comp _ _ hdec, map_measureReal_apply hdec (measurableSet_singleton true),
      show dec ⁻¹' {true} = {x : ℝ | |x - distMean p| < r₁} by ext x; simp [dec]]
    have hsub : {x : ℝ | |x - distMean p| < r₁} ⊆ {x : ℝ | r₂ < |x - distMean q|} := by
      intro x (hx : _ < _); by_contra hnot; simp only [mem_ofPred_eq, not_lt] at hnot
      have htri := abs_sub_le (distMean p) x (distMean q)
      rw [abs_sub_comm (distMean p) x] at htri; linarith
    exact (measureReal_mono hsub).trans ((achievesErrorLe_iff_compl κ q r₂ δ).mp hq_le)
  exact hind (κ.map dec) ⟨hfalse, htrue⟩

/-- Proposition `\label{prop:indistinguishability}`: indistinguishable neighbors `q ∈ N p` with
`|distMean p - distMean q| ≥ ε p + ε q` yield a neighborhood Pareto bound wrt `N`. -/
theorem neighborhoodParetoBound_of_indistinguishable {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) {N : Measure ℝ → Set (Measure ℝ)}
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ}
    (h : ∀ p ∈ D, ∃ q ∈ N p, IsProbabilityMeasure q ∧ q ≠ p ∧
      ε p + ε q ≤ |distMean p - distMean q| ∧ IndistinguishableAt n δ p q) :
    NeighborhoodParetoBound D N ε n δ := by
  intro p hp ⟨κ, _, hN, hp_lt⟩; have := hD p hp; obtain ⟨q, hqN, _, _, hsep, hind⟩ := h p hp
  exact not_achievesErrorLt_and_achievesErrorLe_of_indistinguishableAt hsep hind hp_lt (hN q hqN)

/-- Singleton-neighborhood strengthening for
`N*(p) = {q p}`. -/
theorem neighborhoodParetoBound_singleton_of_indistinguishable {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) (q : Measure ℝ → Measure ℝ)
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ}
    (h : ∀ p ∈ D, IsProbabilityMeasure (q p) ∧ q p ≠ p ∧
      ε p + ε (q p) ≤ |distMean p - distMean (q p)| ∧ IndistinguishableAt n δ p (q p)) :
    NeighborhoodParetoBound D (fun p ↦ {q p}) ε n δ :=
  neighborhoodParetoBound_of_indistinguishable hD fun p hp ↦
    let ⟨hq1, hq2, hq3, hq4⟩ := h p hp; ⟨q p, mem_singleton _, hq1, hq2, hq3, hq4⟩

/-- Hellinger-log criterion for `NeighborhoodParetoBound` combining `\label{fact:hellinger}` and
`\label{prop:indistinguishability}`. -/
theorem neighborhoodParetoBound_of_hellinger_log {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) {N : Measure ℝ → Set (Measure ℝ)}
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (h : ∀ p ∈ D, ∃ q ∈ N p, IsProbabilityMeasure q ∧ q ≠ p ∧
      ε p + ε q ≤ |distMean p - distMean q| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q)) :
    NeighborhoodParetoBound D N ε n δ :=
  neighborhoodParetoBound_of_indistinguishable hD fun p hp ↦
    let ⟨q, hqN, hq_prob, hne, hsep, hpos, hlog⟩ := h p hp
    have := hD p hp
    ⟨q, hqN, hq_prob, hne, hsep, indistinguishableAt_of_hellinger_log hn hδ0 hδ1 hpos hlog⟩

/-- Singleton-neighborhood Hellinger-log criterion for `NeighborhoodParetoBound`. -/
theorem neighborhoodParetoBound_singleton_of_hellinger_log {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) (q : Measure ℝ → Measure ℝ)
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (h : ∀ p ∈ D, IsProbabilityMeasure (q p) ∧ q p ≠ p ∧
      ε p + ε (q p) ≤ |distMean p - distMean (q p)| ∧
      0 < 1 - InformationTheory.sqHellingerDist p (q p) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p (q p))) :
    NeighborhoodParetoBound D (fun p ↦ {q p}) ε n δ :=
  neighborhoodParetoBound_of_hellinger_log hD hn hδ0 hδ1 fun p hp ↦
    let ⟨hq1, hq2, hq3, hq4, hq5⟩ := h p hp; ⟨q p, mem_singleton _, hq1, hq2, hq3, hq4, hq5⟩

/-- Proposition `\label{prop:lbmonotonic}`: upward monotonicity of `NeighborhoodParetoBound`. -/
theorem NeighborhoodParetoBound.mono {D : Set (Measure ℝ)} {N N' : Measure ℝ → Set (Measure ℝ)}
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ} (h : NeighborhoodParetoBound D N ε n δ)
    (hsub : ∀ p ∈ D, N p ⊆ N' p) : NeighborhoodParetoBound D N' ε n δ :=
  fun p hp ⟨κ, hκ, hN', hp_lt⟩ ↦ h p hp ⟨κ, hκ, fun q hq ↦ hN' q (hsub p hp hq), hp_lt⟩

/-- Proposition `\label{prop:nboptmonotonic}`: upward monotonicity of `IsNeighborhoodOptimal`. -/
theorem IsNeighborhoodOptimal.mono {D : Set (Measure ℝ)}
    {N N' : ℕ → ℝ → Measure ℝ → Set (Measure ℝ)}
    {μhat : (m : ℕ) → Kernel (Fin m → ℝ) ℝ} {κ τ : ℝ} {n : ℕ} {δ : ℝ}
    (h : IsNeighborhoodOptimal D N μhat κ τ n δ) (hsub : ∀ p ∈ D, N n δ p ⊆ N' n δ p) :
    IsNeighborhoodOptimal D N' μhat κ τ n δ :=
  let ⟨hκ, hτ, ε, hε0, hpb, hm1, hm2⟩ := h; ⟨hκ, hτ, ε, hε0, hpb.mono hsub, hm1, hm2⟩

/-- Definition `\label{def:instanceoptimality}`: `μhat` is `κ`-instance optimal over `D` at
`(n, δ)` if `1 < κ` and some `ε ≥ 0` is attained within `κ * ε` on `D` while no estimator
attains `< ε p` on any `p ∈ D`. -/
def IsInstanceOptimal (D : Set (Measure ℝ)) {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ)
    (κ δ : ℝ) : Prop :=
  1 < κ ∧ IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
    (∀ p ∈ D, AchievesErrorLe μhat p (κ * ε p) δ) ∧
    (∀ p ∈ D, ∀ (μhat' : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel μhat' →
      ¬ AchievesErrorLt μhat' p (ε p) δ)

/-- Defining equation for `IsInstanceOptimal`. -/
theorem isInstanceOptimal_def (D : Set (Measure ℝ)) {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ)
    (κ δ : ℝ) :
    IsInstanceOptimal D μhat κ δ =
      (1 < κ ∧ IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
        (∀ p ∈ D, AchievesErrorLe μhat p (κ * ε p) δ) ∧
        (∀ p ∈ D, ∀ (μhat' : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel μhat' →
          ¬ AchievesErrorLt μhat' p (ε p) δ)) := by
  rw [IsInstanceOptimal]

/-- Definition `\label{def:admissibility}`: `μhat` is admissible over `D` at `(n, δ)` if it
attains a nonnegative `ε` on `D` that cannot be matched everywhere on `D` and strictly improved
somewhere on `D`. -/
def IsAdmissible (D : Set (Measure ℝ)) {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ) (δ : ℝ) : Prop :=
  IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
    (∀ p ∈ D, AchievesErrorLe μhat p (ε p) δ) ∧
    ¬ ∃ (μhat' : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel μhat' ∧
      (∀ q ∈ D, AchievesErrorLe μhat' q (ε q) δ) ∧ ∃ p ∈ D, AchievesErrorLt μhat' p (ε p) δ

/-- Defining equation for `IsAdmissible`. -/
theorem isAdmissible_def (D : Set (Measure ℝ)) {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ) (δ : ℝ) :
    IsAdmissible D μhat δ =
      (IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
        (∀ p ∈ D, AchievesErrorLe μhat p (ε p) δ) ∧
        ¬ ∃ (μhat' : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel μhat' ∧
          (∀ q ∈ D, AchievesErrorLe μhat' q (ε q) δ) ∧
          ∃ p ∈ D, AchievesErrorLt μhat' p (ε p) δ) := by
  rw [IsAdmissible]

/-- Admissibility equals achieving a neighborhood Pareto bound wrt `fun _ ↦ D`. -/
theorem isAdmissible_iff_neighborhoodParetoBound_univ (D : Set (Measure ℝ))
    {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ) (δ : ℝ) :
    IsAdmissible D μhat δ ↔
      IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
        (∀ p ∈ D, AchievesErrorLe μhat p (ε p) δ) ∧
        NeighborhoodParetoBound D (fun _ ↦ D) ε n δ := by
  rw [isAdmissible_def]
  refine and_congr_right fun _ ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  rw [neighborhoodParetoBound_def]
  exact ⟨fun h p hp ⟨κ, hκ, hq, hp'⟩ ↦ h ⟨κ, hκ, hq, p, hp, hp'⟩,
    fun h ⟨κ, hκ, hq, p, hp, hp'⟩ ↦ h p hp ⟨κ, hκ, hq, hp'⟩⟩

/-- Empty-neighborhood Pareto bounds are necessarily identically zero on `D`. -/
theorem neighborhoodParetoBound_empty_iff {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) {ε : Measure ℝ → ℝ} (hε0 : ∀ p, 0 ≤ ε p)
    {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    NeighborhoodParetoBound D (fun _ ↦ ∅) ε n δ ↔ ∀ p ∈ D, ε p = 0 := by
  refine ⟨fun h p hp ↦ ?_, fun hzero p hp ⟨_, _, _, hlt⟩ ↦ ?_⟩
  · have := hD p hp; refine le_antisymm ?_ (hε0 p); by_contra hpos; push Not at hpos
    exact h p hp ⟨deterministicEstimator (fun _ ↦ distMean p) measurable_const,
      inferInstance, fun q hq ↦ absurd hq (notMem_empty q),
      achievesErrorLt_const (distMean p) hδ0 (by simpa using hpos)⟩
  · rw [hzero p hp, achievesErrorLt_def, show {x : ℝ | |x - distMean p| < 0} = ∅ by
      ext x; simp [not_lt_of_ge (abs_nonneg _)], measureReal_empty] at hlt
    linarith

private lemma pi_smul_pow_le {X : Type*} [MeasurableSpace X] :
    ∀ {n : ℕ} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ≥0∞},
      c ≠ ∞ → c • μ ≤ ν →
      c ^ n • (Measure.pi fun _ : Fin n ↦ μ) ≤ Measure.pi fun _ : Fin n ↦ ν
  | 0, _, _, _, _, _, _, _ => by
    simpa using ((Measure.pi_of_empty _).trans (Measure.pi_of_empty _).symm).le
  | n + 1, μ, ν, _, _, c, hc, hle => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0
    have hmq := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hprod := Measure.prod_mono hle (pi_smul_pow_le (n := n) hc hle)
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← pow_succ',
      ← hmp.map_eq, ← hmq.map_eq, ← Measure.map_smul _ (by fun_prop)] at hprod
    refine Measure.le_iff.mpr fun t ht ↦ ?_
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have h := hprod (e '' t)
    rwa [Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr ht),
      Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr ht),
      Set.preimage_image_eq _ e.injective] at h

private lemma probTvDist_le_one_sub_of_smul_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hle : ENNReal.ofReal c • μ ≤ ν) :
    probTvDist μ ν ≤ 1 - c := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    have hbound (A : Set X) : c * μ.real A ≤ ν.real A := by
      simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using
        ENNReal.toReal_mono (measure_ne_top ν A) (hle A)
    have h1 := hbound B; have h2 := hbound Bᶜ
    rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at h2
    exact abs_le.mpr ⟨by nlinarith [hc1, measureReal_nonneg (μ := μ) (s := B)],
      by nlinarith [hc1, measureReal_le_one (μ := μ) (s := B)]⟩
  · simp [hB, sub_nonneg.mpr hc1]

private lemma exists_alpha_nat_gt (n : ℕ) {δ : ℝ} (hδ1 : δ < 1) :
    ∃ (α : ℝ) (K : ℕ), 0 < α ∧ α < 1 ∧ δ < (1 - α) ^ n ∧
      1 < (K : ℝ) * (1 - δ / (1 - α) ^ n) := by
  let α : ℝ := min (1 / 2) ((1 - δ) / (2 * ((n : ℝ) + 1)))
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hα0 : 0 < α := lt_min (by norm_num) (div_pos (sub_pos.mpr hδ1) hden)
  have hα1 : α < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hn_lt : (n : ℝ) * α < 1 - δ := by
    have h1 : α ≤ (1 - δ) / (2 * ((n : ℝ) + 1)) := min_le_right _ _
    have h2 : (n : ℝ) / (2 * ((n : ℝ) + 1)) < 1 := by rw [div_lt_one hden]; linarith
    have h3 : (n : ℝ) * α ≤ ((n : ℝ) / (2 * ((n : ℝ) + 1))) * (1 - δ) := by
      calc (n : ℝ) * α ≤ (n : ℝ) * ((1 - δ) / (2 * ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
        _ = _ := by ring
    nlinarith [sub_pos.mpr hδ1]
  have hpow : δ < (1 - α) ^ n := by
    have h1 := one_add_mul_le_pow (a := -α) (by linarith) n
    rw [sub_eq_add_neg]; linarith [show 1 + (n : ℝ) * (-α) = 1 - (n : ℝ) * α by ring]
  have hc : 0 < (1 - α) ^ n := pow_pos (sub_pos.mpr hα1) n
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - δ / (1 - α) ^ n))
  exact ⟨α, K, hα0, hα1, hpow, (div_lt_iff₀ (sub_pos.mpr ((div_lt_one hc).mpr hpow))).mp hK⟩

private lemma isFiniteMeanDist_convex_add {p q : Measure ℝ}
    (hp : IsFiniteMeanDist p) (hq : IsFiniteMeanDist q) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsFiniteMeanDist (ENNReal.ofReal (1 - α) • p + ENNReal.ofReal α • q) := by
  have := hp.isProbabilityMeasure; have := hq.isProbabilityMeasure
  exact (isFiniteMeanDist_iff _).mpr ⟨⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]; simp⟩,
    (hp.integrable_id.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hq.integrable_id.smul_measure ENNReal.ofReal_ne_top)⟩

private lemma isAtomlessFiniteMeanDist_convex_add {p q : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) (hq : IsAtomlessFiniteMeanDist q)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsAtomlessFiniteMeanDist (ENNReal.ofReal (1 - α) • p + ENNReal.ofReal α • q) := by
  have := hp.nullSingletonClass; have := hq.nullSingletonClass
  have hf := isFiniteMeanDist_convex_add hp.toIsFiniteMeanDist hq.toIsFiniteMeanDist hα0 hα1
  exact (isAtomlessFiniteMeanDist_iff _).mpr
    ⟨hf.isProbabilityMeasure, ⟨fun x ↦ by simp [measure_singleton]⟩, hf.integrable_id⟩

private lemma distMean_convex_add {p q : Measure ℝ} (hp : Integrable id p) (hq : Integrable id q)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    distMean (ENNReal.ofReal a • p + ENNReal.ofReal b • q) = a * distMean p + b * distMean q := by
  have hp' : Integrable (fun x : ℝ ↦ x) p := hp; have hq' : Integrable (fun x : ℝ ↦ x) q := hq
  rw [distMean_def, integral_add_measure (hp'.smul_measure ENNReal.ofReal_ne_top)
      (hq'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  simp [distMean_def]

private lemma isAtomless_half_mix {p q : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    (hq : IsAtomlessFiniteMeanDist q) :
    IsAtomlessFiniteMeanDist (ENNReal.ofReal (1 / 2) • p + ENNReal.ofReal (1 / 2) • q) := by
  have h := isAtomlessFiniteMeanDist_convex_add hp hq (α := 1 / 2) (by norm_num) (by norm_num)
  rwa [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h

private lemma isAtomlessFiniteMeanDist_uniformMeasure (a b : ℝ) (hab : a < b) :
    IsAtomlessFiniteMeanDist (TauCeti.Probability.uniformMeasure a b) :=
  (isAtomlessFiniteMeanDist_iff _).mpr
    ⟨TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab,
      nullSingletonClass_uniformMeasure a b, TauCeti.Probability.integrable_uniformMeasure
        (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)⟩

private noncomputable def shiftedUniformMixture (α : ℝ) (k : ℕ) : Measure ℝ :=
  let m : ℝ := 1 / 2 + ((k : ℝ) + 1) / α
  ENNReal.ofReal (1 - α) • TauCeti.Probability.uniformMeasure 0 1 +
    ENNReal.ofReal α • TauCeti.Probability.uniformMeasure (m - 1) (m + 1)

private lemma isAtomlessFiniteMeanDist_shiftedUniformMixture {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (k : ℕ) : IsAtomlessFiniteMeanDist (shiftedUniformMixture α k) :=
  isAtomlessFiniteMeanDist_convex_add (isAtomlessFiniteMeanDist_uniformMeasure 0 1 one_pos)
    (isAtomlessFiniteMeanDist_uniformMeasure _ _ (by linarith)) hα0.le hα1.le

private lemma distMean_shiftedUniformMixture {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    distMean (shiftedUniformMixture α k) = 1 / 2 + ((k : ℝ) + 1) := by
  let m : ℝ := 1 / 2 + ((k : ℝ) + 1) / α
  have hp₀ := isAtomlessFiniteMeanDist_uniformMeasure 0 1 one_pos
  have hu := isAtomlessFiniteMeanDist_uniformMeasure (m - 1) (m + 1) (by linarith)
  have hu_mean : distMean (TauCeti.Probability.uniformMeasure (m - 1) (m + 1)) = m := by
    rw [distMean_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
  have hp_mean : distMean (TauCeti.Probability.uniformMeasure 0 1) = 1 / 2 := by
    rw [distMean_def, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; ring
  rw [shiftedUniformMixture, distMean_convex_add hp₀.integrable_id hu.integrable_id
      (sub_nonneg.mpr hα1.le) hα0.le, hp_mean, hu_mean]
  dsimp [m]; field_simp [hα0.ne']; ring

private lemma not_card_achievesErrorLe_zero {m : ℕ} {μhat : Kernel (Fin m → ℝ) ℝ}
    [IsMarkovKernel μhat] {δ α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {M : ℕ} {S : Finset (Fin M)}
    (hcard : 1 < (S.card : ℝ) * (1 - δ / (1 - α) ^ m))
    (hach : ∀ k ∈ S, AchievesErrorLe μhat (shiftedUniformMixture α k) 0 δ) : False := by
  set p₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have := (isAtomlessFiniteMeanDist_uniformMeasure 0 1 one_pos).isProbabilityMeasure
  set c : ℝ := (1 - α) ^ m; have hc_pos : 0 < c := pow_pos (sub_pos.mpr hα1) m
  have hsingle_ge : ∀ k ∈ S, 1 - δ / c ≤ (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ p₀)).real
      {distMean (shiftedUniformMixture α k)} := fun k hk ↦ by
    set q := shiftedUniformMixture α k
    have := (isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k).isProbabilityMeasure
    have hq_compl := (achievesErrorLe_iff_compl μhat q 0 δ).mp (hach k hk)
    rw [show {x : ℝ | 0 < |x - distMean q|} = ({distMean q} : Set ℝ)ᶜ by
      ext x; simp [abs_pos, sub_ne_zero]] at hq_compl
    have hle_q : ENNReal.ofReal (1 - α) • p₀ ≤ q := Measure.le_add_right le_rfl
    have hpi : ENNReal.ofReal c • (Measure.pi fun _ : Fin m ↦ p₀) ≤
        Measure.pi fun _ : Fin m ↦ q := by
      simpa [c, ENNReal.ofReal_pow (sub_nonneg.mpr hα1.le)] using
        pi_smul_pow_le (n := m) ENNReal.ofReal_ne_top hle_q
    have hsmul : (ENNReal.ofReal c • (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ p₀))) ({distMean q}ᶜ) ≤
        (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ q)) ({distMean q}ᶜ) := by
      rw [← Measure.comp_smul,
        Measure.bind_apply (measurableSet_singleton _).compl μhat.aemeasurable,
        Measure.bind_apply (measurableSet_singleton _).compl μhat.aemeasurable]
      exact lintegral_mono' hpi le_rfl
    have hcompl := ENNReal.toReal_mono (measure_ne_top _ _) hsmul
    simp only [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_pos.le]
      at hcompl
    change c * (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ p₀)).real {distMean q}ᶜ ≤
      (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ q)).real {distMean q}ᶜ at hcompl
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)] at hcompl
    linarith [(le_div_iff₀' hc_pos).mpr (hcompl.trans hq_compl)]
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin M))
      fun k ↦ ({distMean (shiftedUniformMixture α k)} : Set ℝ) := fun i _ j _ hij ↦ by
    dsimp [Function.onFun]; rw [disjoint_singleton]; intro heq
    rw [distMean_shiftedUniformMixture hα0 hα1 i, distMean_shiftedUniformMixture hα0 hα1 j] at heq
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith)))
  have hsum_le : (∑ k ∈ S, (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ p₀)).real
      {distMean (shiftedUniformMixture α k)}) ≤ 1 :=
    (measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _).symm.trans_le
      measureReal_le_one
  have hsum_ge : (S.card : ℝ) * (1 - δ / c) ≤ ∑ k ∈ S,
      (μhat ∘ₘ (Measure.pi fun _ : Fin m ↦ p₀)).real {distMean (shiftedUniformMixture α k)} := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hsingle_ge
  linarith

private lemma no_instanceOptimal_of_subset {D : Set (Measure ℝ)}
    (hD_atom : atomlessFiniteMeanDistSet ⊆ D) {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ)
    {κ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) : ¬ IsInstanceOptimal D μhat κ δ := by
  rintro ⟨_, _, ε, hε0, hach, hopt⟩
  obtain ⟨α, K, hα0, hα1, _, hK⟩ := exists_alpha_nat_gt n hδ1
  have hzero : ∀ k : ℕ, ε (shiftedUniformMixture α k) = 0 := fun k ↦ by
    have hq_atom := isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k
    have := hq_atom.isProbabilityMeasure; refine le_antisymm ?_ (hε0 _)
    by_contra hpos; push Not at hpos
    exact hopt _ (hD_atom (mem_atomlessFiniteMeanDistSet.mpr hq_atom))
      (deterministicEstimator (fun _ ↦ distMean (shiftedUniformMixture α k)) measurable_const)
      inferInstance (achievesErrorLt_const _ hδ0 (by simpa using hpos))
  refine not_card_achievesErrorLe_zero (μhat := μhat) hα0 hα1 (M := K) (S := Finset.univ)
    (by simpa using hK) fun k _ ↦ ?_
  simpa [hzero k, mul_zero] using hach _ (hD_atom (mem_atomlessFiniteMeanDistSet.mpr
    (isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k)))

/-- No estimator is `κ`-instance optimal over `atomlessFiniteMeanDistSet` for `0 ≤ δ < 1`. -/
theorem no_instanceOptimal_estimator_atomless {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ)
    {κ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsInstanceOptimal atomlessFiniteMeanDistSet μhat κ δ :=
  no_instanceOptimal_of_subset Subset.rfl μhat hδ0 hδ1

/-- No estimator is `κ`-instance optimal over `finiteMeanDistSet` for `0 ≤ δ < 1`. -/
theorem no_instanceOptimal_estimator {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ)
    {κ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsInstanceOptimal finiteMeanDistSet μhat κ δ :=
  no_instanceOptimal_of_subset atomlessFiniteMeanDistSet_subset_finiteMeanDistSet μhat hδ0 hδ1

/-- No estimator family is `(κ, τ)`-neighborhood optimal with respect to the empty neighborhood
over `atomlessFiniteMeanDistSet` when `0 ≤ δ < 1`. -/
theorem isNeighborhoodOptimal_empty_false {μhat : (m : ℕ) → Kernel (Fin m → ℝ) ℝ}
    {κ τ : ℝ} {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ IsNeighborhoodOptimal atomlessFiniteMeanDistSet (fun _ _ _ ↦ ∅) μhat κ τ n δ := by
  rintro ⟨_, hτ, ε, hε0, hpb, hm1, hm2⟩; set m₁ : ℕ := Nat.floor ((n : ℝ) / τ)
  have hzero : ∀ p ∈ atomlessFiniteMeanDistSet, min (ε m₁ p) (ε n p) = 0 :=
    (neighborhoodParetoBound_empty_iff
      (fun _ hp ↦ (mem_atomlessFiniteMeanDistSet.mp hp).isProbabilityMeasure)
      (fun p ↦ le_min (hε0 _ p) (hε0 _ p)) hδ0 hδ1).mp hpb
  have hm₁_le : m₁ ≤ n := Nat.cast_le.mp ((Nat.floor_le (div_nonneg (Nat.cast_nonneg n)
    (by linarith))).trans (div_le_self (Nat.cast_nonneg n) hτ.le))
  have := (hm1 _ isAtomlessFiniteMeanDist_uniformMeasure_zero_one).1
  have := (hm2 _ isAtomlessFiniteMeanDist_uniformMeasure_zero_one).1
  obtain ⟨α, K, hα0, hα1, hpow, hK1⟩ := exists_alpha_nat_gt n hδ1
  have hc_pos : 0 < (1 - α) ^ n := pow_pos (sub_pos.mpr hα1) n
  have hpow_le : (1 - α) ^ n ≤ (1 - α) ^ m₁ :=
    pow_le_pow_of_le_one (sub_nonneg.mpr hα1.le) (by linarith) hm₁_le
  have hpos_diff : 0 < 1 - δ / (1 - α) ^ n := sub_pos.mpr ((div_lt_one hc_pos).mpr hpow)
  classical
  let S₁ := Finset.univ.filter fun k : Fin (2 * K) ↦ ε m₁ (shiftedUniformMixture α k) = 0
  let S₂ := Finset.univ.filter fun k : Fin (2 * K) ↦ ε n (shiftedUniformMixture α k) = 0
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      S₁, S₂]
    have hk0 := hzero _ (isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k)
    exact (min_eq_iff.mp hk0).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hcards : 2 * K ≤ S₁.card + S₂.card :=
    (by simp : 2 * K = (Finset.univ : Finset (Fin (2 * K))).card).trans_le
      (hunion ▸ Finset.card_union_le S₁ S₂)
  rcases le_or_gt K S₁.card with hS₁ | hS₁
  · have hdiff_le : 1 - δ / (1 - α) ^ n ≤ 1 - δ / (1 - α) ^ m₁ := by
      linarith [div_le_div_of_nonneg_left hδ0 hc_pos hpow_le]
    refine not_card_achievesErrorLe_zero (μhat := μhat m₁) hα0 hα1
      (lt_of_lt_of_le hK1 (mul_le_mul (Nat.cast_le.mpr hS₁) hdiff_le hpos_diff.le
        (Nat.cast_nonneg _))) fun k hk ↦ ?_
    simpa [(Finset.mem_filter.mp hk).2, mul_zero] using
      (hm2 _ (isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k)).2
  · refine not_card_achievesErrorLe_zero (μhat := μhat n) hα0 hα1 (lt_of_lt_of_le hK1
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : K ≤ S₂.card)) hpos_diff.le))
      fun k hk ↦ ?_
    simpa [(Finset.mem_filter.mp hk).2, mul_zero] using
      (hm1 _ (isAtomlessFiniteMeanDist_shiftedUniformMixture hα0 hα1 k)).2

private lemma neighborhoodParetoBound_univ_const_of_subset {D : Set (Measure ℝ)}
    (hD_prob : ∀ p ∈ D, IsProbabilityMeasure p) (hD_int : ∀ p ∈ D, Integrable id p)
    (hD_mix : ∀ p ∈ D, ∀ {α m : ℝ}, 0 < α → α < 1 →
      ENNReal.ofReal (1 - α) • p +
        ENNReal.ofReal α • TauCeti.Probability.uniformMeasure (m - 1) (m + 1) ∈ D)
    (β : ℝ) {n : ℕ} {δ : ℝ} (hδ1 : δ < 1 / 2) :
    NeighborhoodParetoBound D (fun _ ↦ D) (fun p ↦ |β - distMean p|) n δ := by
  intro p hp ⟨κ, _, hN, hp_lt⟩; dsimp only at hN hp_lt; have := hD_prob p hp
  by_cases hmean : distMean p = β
  · simp_rw [achievesErrorLt_def, hmean, sub_self, abs_zero] at hp_lt
    rw [show {x : ℝ | |x - β| < 0} = ∅ by ext x; simp [not_lt_of_ge (abs_nonneg _)],
      measureReal_empty] at hp_lt
    linarith
  · obtain ⟨α, _, hα0, hα1, hpow, _⟩ := exists_alpha_nat_gt n (by linarith : 2 * δ < 1)
    set m : ℝ := (β - (1 - α) * distMean p) / α
    set q : Measure ℝ := ENNReal.ofReal (1 - α) • p +
      ENNReal.ofReal α • TauCeti.Probability.uniformMeasure (m - 1) (m + 1)
    have hqD : q ∈ D := hD_mix p hp hα0 hα1; have := hD_prob q hqD
    have hu_atom := isAtomlessFiniteMeanDist_uniformMeasure (m - 1) (m + 1) (by linarith)
    have hu_mean : distMean (TauCeti.Probability.uniformMeasure (m - 1) (m + 1)) = m := by
      rw [distMean_def, TauCeti.Probability.integral_id_uniformMeasure (by linarith)]; ring
    have hq_mean : distMean q = β := by
      rw [distMean_convex_add (hD_int p hp) hu_atom.integrable_id (sub_nonneg.mpr hα1.le) hα0.le,
        hu_mean]
      dsimp [m]; field_simp [hα0.ne']; ring
    have hq_le := hN q hqD; simp_rw [achievesErrorLe_def, hq_mean, sub_self, abs_zero] at hq_le
    rw [show {x : ℝ | |x - β| ≤ 0} = {β} by ext x; simp [sub_eq_zero]] at hq_le
    have hp_compl : (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {β} ≤ δ := by
      have hsub : {x : ℝ | |x - distMean p| < |β - distMean p|} ⊆ ({β} : Set ℝ)ᶜ := by
        intro x (hx : _ < _) hxβ; rw [mem_singleton_iff] at hxβ; subst hxβ; exact lt_irrefl _ hx
      rw [achievesErrorLt_def] at hp_lt
      have hle_compl := hp_lt.trans (measureReal_mono hsub)
      rw [probReal_compl_eq_one_sub (measurableSet_singleton β)] at hle_compl; linarith
    have hsmul_pi : ENNReal.ofReal ((1 - α) ^ n) • (Measure.pi fun _ : Fin n ↦ p) ≤
        Measure.pi fun _ : Fin n ↦ q := by
      simpa [ENNReal.ofReal_pow (sub_nonneg.mpr hα1.le)] using
        pi_smul_pow_le ENNReal.ofReal_ne_top (Measure.le_add_right le_rfl)
    have htv := probTvDist_le_one_sub_of_smul_le (pow_nonneg (sub_nonneg.mpr hα1.le) n)
      (pow_le_one₀ (sub_nonneg.mpr hα1.le) (by linarith)) hsmul_pi
    have hcomp := probTvDist_comp_le κ (μ := Measure.pi fun _ : Fin n ↦ p)
      (μ' := Measure.pi fun _ : Fin n ↦ q) (by simp)
    have habs := abs_measureReal_sub_le_probTvDist (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p))
      (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)) (measurableSet_singleton β)
    have hdiff : (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ q)).real {β} -
        (κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p)).real {β} ≤ 1 - (1 - α) ^ n :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact habs.trans (hcomp.trans htv))
    linarith

/-- For any hardcoded constant `β : ℝ`, `fun p ↦ |β - distMean p|` is a neighborhood Pareto bound
over `atomlessFiniteMeanDistSet` wrt `fun _ ↦ atomlessFiniteMeanDistSet` (`δ < 1 / 2`). -/
theorem neighborhoodParetoBound_univ_const_atomless (β : ℝ) {n : ℕ} {δ : ℝ} (hδ1 : δ < 1 / 2) :
    NeighborhoodParetoBound atomlessFiniteMeanDistSet (fun _ ↦ atomlessFiniteMeanDistSet)
      (fun p ↦ |β - distMean p|) n δ :=
  neighborhoodParetoBound_univ_const_of_subset
    (fun _ hp ↦ (mem_atomlessFiniteMeanDistSet.mp hp).isProbabilityMeasure)
    (fun _ hp ↦ (mem_atomlessFiniteMeanDistSet.mp hp).integrable_id)
    (fun _ hp _ m hα0 hα1 ↦ isAtomlessFiniteMeanDist_convex_add hp
      (isAtomlessFiniteMeanDist_uniformMeasure (m - 1) (m + 1) (by linarith)) hα0.le hα1.le) β hδ1

/-- For any hardcoded constant `β : ℝ`, `fun p ↦ |β - distMean p|` is a neighborhood Pareto bound
over `finiteMeanDistSet` wrt `fun _ ↦ finiteMeanDistSet` (`δ < 1 / 2`). -/
theorem neighborhoodParetoBound_univ_const (β : ℝ) {n : ℕ} {δ : ℝ} (hδ1 : δ < 1 / 2) :
    NeighborhoodParetoBound finiteMeanDistSet (fun _ ↦ finiteMeanDistSet)
      (fun p ↦ |β - distMean p|) n δ :=
  neighborhoodParetoBound_univ_const_of_subset
    (fun _ hp ↦ (mem_finiteMeanDistSet.mp hp).isProbabilityMeasure)
    (fun _ hp ↦ (mem_finiteMeanDistSet.mp hp).integrable_id)
    (fun _ hp _ m hα0 hα1 ↦ isFiniteMeanDist_convex_add hp
      (isAtomlessFiniteMeanDist_uniformMeasure (m - 1) (m + 1) (by linarith)).toIsFiniteMeanDist
      hα0.le hα1.le) β hδ1

/-- Any constant estimator `fun _ ↦ β` is admissible over `atomlessFiniteMeanDistSet`
(`0 ≤ δ < 1 / 2`). -/
theorem isAdmissible_const_atomless (β : ℝ) {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    IsAdmissible atomlessFiniteMeanDistSet
      (deterministicEstimator (fun (_ : Fin n → ℝ) ↦ β) measurable_const) δ := by
  rw [isAdmissible_iff_neighborhoodParetoBound_univ]
  refine ⟨inferInstance, fun p ↦ |β - distMean p|, fun _ ↦ abs_nonneg _, fun p hp ↦ ?_,
    neighborhoodParetoBound_univ_const_atomless β hδ1⟩
  have := (mem_atomlessFiniteMeanDistSet.mp hp).isProbabilityMeasure
  exact achievesErrorLe_const β hδ0 le_rfl

/-- Any constant estimator `fun _ ↦ β` is admissible over `finiteMeanDistSet` (`0 ≤ δ < 1 / 2`).
-/
theorem isAdmissible_const (β : ℝ) {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    IsAdmissible finiteMeanDistSet
      (deterministicEstimator (fun (_ : Fin n → ℝ) ↦ β) measurable_const) δ := by
  rw [isAdmissible_iff_neighborhoodParetoBound_univ]
  refine ⟨inferInstance, fun p ↦ |β - distMean p|, fun _ ↦ abs_nonneg _, fun p hp ↦ ?_,
    neighborhoodParetoBound_univ_const β hδ1⟩
  have := (mem_finiteMeanDistSet.mp hp).isProbabilityMeasure
  exact achievesErrorLe_const β hδ0 le_rfl

/-- Definition `\label{def:localminimaxlb}`: `ε` is a local minimax bound for `D` wrt `N` at
`(n, δ)` if for every `p ∈ D`, no Markov kernel attains error `< ε p` across `insert p (N p)`.
-/
def LocalMinimaxBound (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ p ∈ D, ¬ ∃ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ ∧
    ∀ q ∈ insert p (N p), AchievesErrorLt κ q (ε p) δ

/-- Defining equation for `LocalMinimaxBound`. -/
theorem localMinimaxBound_def (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    LocalMinimaxBound D N ε n δ =
      (∀ p ∈ D, ¬ ∃ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ ∧
        ∀ q ∈ insert p (N p), AchievesErrorLt κ q (ε p) δ) := by
  rw [LocalMinimaxBound]

/-- Expanded characterization of `LocalMinimaxBound`. -/
theorem localMinimaxBound_iff (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    (ε : Measure ℝ → ℝ) (n : ℕ) (δ : ℝ) :
    LocalMinimaxBound D N ε n δ ↔
      ∀ p ∈ D, ¬ ∃ (κ : Kernel (Fin n → ℝ) ℝ), IsMarkovKernel κ ∧
        AchievesErrorLt κ p (ε p) δ ∧ ∀ q ∈ N p, AchievesErrorLt κ q (ε p) δ := by
  rw [localMinimaxBound_def]
  exact forall₂_congr fun _ _ ↦ not_congr <| exists_congr fun _ ↦ and_congr_right fun _ ↦
    Set.forall_mem_insert

/-- Definition `\label{def:localminimax}`: `μhat` is `κ`-locally minimax for `D` wrt `N` at
`(n, δ)` if `1 < κ` and some `ε ≥ 0` is a local minimax bound attained within `κ * ε` by `μhat`.
-/
def IsLocallyMinimax (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ) (κ δ : ℝ) : Prop :=
  1 < κ ∧ IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
    LocalMinimaxBound D N ε n δ ∧ ∀ p ∈ D, AchievesErrorLe μhat p (κ * ε p) δ

/-- Defining equation for `IsLocallyMinimax`. -/
theorem isLocallyMinimax_def (D : Set (Measure ℝ)) (N : Measure ℝ → Set (Measure ℝ))
    {n : ℕ} (μhat : Kernel (Fin n → ℝ) ℝ) (κ δ : ℝ) :
    IsLocallyMinimax D N μhat κ δ =
      (1 < κ ∧ IsMarkovKernel μhat ∧ ∃ ε : Measure ℝ → ℝ, (∀ p, 0 ≤ ε p) ∧
        LocalMinimaxBound D N ε n δ ∧ ∀ p ∈ D, AchievesErrorLe μhat p (κ * ε p) δ) := by
  rw [IsLocallyMinimax]

/-- Upward monotonicity of `LocalMinimaxBound` under neighborhood inclusion. -/
theorem localMinimaxBound_mono {D : Set (Measure ℝ)} {N N' : Measure ℝ → Set (Measure ℝ)}
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ} (h : LocalMinimaxBound D N ε n δ)
    (hsub : ∀ p ∈ D, N p ⊆ N' p) : LocalMinimaxBound D N' ε n δ :=
  fun p hp ⟨κ, hκ, hN'⟩ ↦
    h p hp ⟨κ, hκ, fun q hq ↦ hN' q (Set.insert_subset_insert (hsub p hp) hq)⟩

/-- Upward monotonicity of `IsLocallyMinimax` under neighborhood inclusion. -/
theorem isLocallyMinimax_mono {D : Set (Measure ℝ)} {N N' : Measure ℝ → Set (Measure ℝ)}
    {n : ℕ} {μhat : Kernel (Fin n → ℝ) ℝ} {κ δ : ℝ}
    (h : IsLocallyMinimax D N μhat κ δ) (hsub : ∀ p ∈ D, N p ⊆ N' p) :
    IsLocallyMinimax D N' μhat κ δ :=
  let ⟨hκ, hmk, ε, hε0, hlmb, hach⟩ := h
  ⟨hκ, hmk, ε, hε0, localMinimaxBound_mono hlmb hsub, hach⟩

/-- Indistinguishability implies `LocalMinimaxBound`: indistinguishable neighbors `q ∈ N p` with
`2 * ε p ≤ |distMean p - distMean q|` yield a local minimax bound wrt `N`. -/
theorem localMinimaxBound_of_indistinguishable {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) {N : Measure ℝ → Set (Measure ℝ)}
    {ε : Measure ℝ → ℝ} {n : ℕ} {δ : ℝ}
    (h : ∀ p ∈ D, ∃ q ∈ N p, IsProbabilityMeasure q ∧
      2 * ε p ≤ |distMean p - distMean q| ∧ IndistinguishableAt n δ p q) :
    LocalMinimaxBound D N ε n δ := by
  intro p hp ⟨κ, _, hq⟩; have := hD p hp; obtain ⟨q, hqN, _, hsep, hind⟩ := h p hp
  exact not_achievesErrorLt_and_achievesErrorLe_of_indistinguishableAt (by linarith) hind
    (hq p (mem_insert p (N p))) (hq q (mem_insert_of_mem p hqN)).to_le

/-- Proposition `\label{prop:local_minimax_weak}`: for singleton neighborhoods `N*(p) = {q p}`,
a neighborhood Pareto bound `ε` yields the local minimax bound `(ε p + ε (q p)) / 2`. -/
theorem localMinimaxBound_of_singleton_neighborhoodParetoBound {D : Set (Measure ℝ)}
    (hD : ∀ p ∈ D, IsProbabilityMeasure p) (q : Measure ℝ → Measure ℝ)
    (hq_prob : ∀ p ∈ D, IsProbabilityMeasure (q p))
    {ε : Measure ℝ → ℝ} (hε_pos : ∀ p ∈ D, 0 < ε p) (hq_nonneg : ∀ p ∈ D, 0 ≤ ε (q p))
    {n : ℕ} {δ : ℝ} (hpb : NeighborhoodParetoBound D (fun p ↦ {q p}) ε n δ) :
    LocalMinimaxBound D (fun p ↦ {q p}) (fun p ↦ (1 / 2 : ℝ) * (ε p + ε (q p))) n δ := by
  intro p hp ⟨κ, _, hall⟩; have := hD p hp; have := hq_prob p hp
  by_cases hδ0 : δ < 0
  · have hp_lt := hall p (mem_insert p _); rw [achievesErrorLt_def] at hp_lt
    linarith [measureReal_le_one (μ := κ ∘ₘ (Measure.pi fun _ : Fin n ↦ p))
      (s := {x | |x - distMean p| < (1 / 2 : ℝ) * (ε p + ε (q p))})]
  · push Not at hδ0
    have hsep : ε p + ε (q p) ≤ |distMean p - distMean (q p)| := by
      by_contra hlt; push Not at hlt
      have hsum_pos : 0 < ε p + ε (q p) := add_pos_of_pos_of_nonneg (hε_pos p hp) (hq_nonneg p hp)
      set c : ℝ := (ε (q p) * distMean p + ε p * distMean (q p)) / (ε p + ε (q p))
      have hcp : |c - distMean p| < ε p := by
        rw [show c - distMean p = ε p * (distMean (q p) - distMean p) / (ε p + ε (q p)) by
          dsimp [c]; field_simp; ring, abs_div, abs_mul, abs_of_pos (hε_pos p hp),
          abs_of_pos hsum_pos, abs_sub_comm (distMean (q p)) (distMean p), div_lt_iff₀ hsum_pos]
        exact mul_lt_mul_of_pos_left hlt (hε_pos p hp)
      have hcq : |c - distMean (q p)| ≤ ε (q p) := by
        rw [show c - distMean (q p) = ε (q p) * (distMean p - distMean (q p)) / (ε p + ε (q p))
          by dsimp [c]; field_simp; ring, abs_div, abs_mul, abs_of_nonneg (hq_nonneg p hp),
          abs_of_pos hsum_pos, div_le_iff₀ hsum_pos]
        exact mul_le_mul_of_nonneg_left hlt.le (hq_nonneg p hp)
      exact hpb p hp ⟨deterministicEstimator (fun _ ↦ c) measurable_const, inferInstance,
        fun r hr ↦ by rw [mem_singleton_iff.mp hr]; exact achievesErrorLe_const c hδ0 hcq,
        achievesErrorLt_const c hδ0 hcp⟩
    have hp_lt := hall p (mem_insert p _)
    have hq_lt := hall (q p) (mem_insert_of_mem p (mem_singleton _))
    let rmap : ℝ → ℝ := fun x ↦
      if |x - distMean p| < (1 / 2 : ℝ) * (ε p + ε (q p)) then distMean p else distMean (q p)
    have hrmap : Measurable rmap :=
      Measurable.ite (measurableSet_abs_sub_lt _ _) measurable_const measurable_const
    refine hpb p hp ⟨κ.map rmap, Kernel.IsMarkovKernel.map κ hrmap, fun r hr ↦ ?_, ?_⟩
    · rw [mem_singleton_iff] at hr; subst hr
      rw [achievesErrorLe_def, ← Measure.map_comp _ _ hrmap,
        map_measureReal_apply hrmap (measurableSet_abs_sub_le _ _)]
      refine hq_lt.trans (measureReal_mono fun x (hx : _ < _) ↦ ?_)
      have hnot : ¬ (|x - distMean p| < (1 / 2 : ℝ) * (ε p + ε (q p))) := by
        have htri := abs_sub_le (distMean p) x (distMean (q p))
        rw [abs_sub_comm (distMean p) x] at htri; intro hxp; linarith
      change |rmap x - distMean (q p)| ≤ ε (q p); dsimp only [rmap]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_self, abs_zero]
      exact hq_nonneg p hp
    · rw [achievesErrorLt_def, ← Measure.map_comp _ _ hrmap,
        map_measureReal_apply hrmap (measurableSet_abs_sub_lt _ _)]
      refine hp_lt.trans (measureReal_mono fun x (hx : _ < _) ↦ ?_)
      change |rmap x - distMean p| < ε p; dsimp only [rmap]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, sub_self, abs_zero]
      exact hε_pos p hp

private lemma isAtomlessFiniteMeanDist_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsAtomlessFiniteMeanDist (gaussianReal m v) :=
  (isAtomlessFiniteMeanDist_iff _).mpr ⟨inferInstance, nullSingletonClass_gaussianReal hv,
    (memLp_id_gaussianReal 1).integrable le_rfl⟩

/-- Explicit Gaussian counterexample: over
`atomlessFiniteMeanDistSet` at `n = 1` and `δ = 1 / 8`, there exist a singleton neighborhood map
`N` inside `atomlessFiniteMeanDistSet` and a strictly positive `ε` (with `p = N(0, 1)`,
`q = N(1/2, 1) ∈ N(p)`, `ε(p) = 1/4`, `ε(q) = 10^6 / 2`) satisfying `LocalMinimaxBound` while
failing `NeighborhoodParetoBound`. -/
theorem exists_localMinimaxBound_not_neighborhoodParetoBound_gaussian :
    ∃ (N : Measure ℝ → Set (Measure ℝ)) (ε : Measure ℝ → ℝ),
      (∀ r ∈ atomlessFiniteMeanDistSet, N r ⊆ atomlessFiniteMeanDistSet ∧ (N r).Nonempty) ∧
      (∀ r, 0 < ε r) ∧
      (∃ q ∈ N (gaussianReal 0 1),
        distMean q = 1 / 2 ∧ ε (gaussianReal 0 1) = 1 / 4 ∧ ε q = 10 ^ 6 / 2) ∧
      LocalMinimaxBound atomlessFiniteMeanDistSet N ε 1 (1 / 8) ∧
      ¬ NeighborhoodParetoBound atomlessFiniteMeanDistSet N ε 1 (1 / 8) := by
  classical
  let p : Measure ℝ := gaussianReal 0 1; let q : Measure ℝ := gaussianReal (1 / 2) 1
  let tail : Measure ℝ := gaussianReal (1 / 2 + 2 * (10 : ℝ) ^ 6) 1
  let q' : Measure ℝ := ENNReal.ofReal (1 / 2) • q + ENNReal.ofReal (1 / 2) • tail
  let s : Measure ℝ → Measure ℝ := fun r ↦
    ENNReal.ofReal (1 / 2) • r + ENNReal.ofReal (1 / 2) • r.map (· + 2)
  let N : Measure ℝ → Set (Measure ℝ) := fun r ↦
    if r = p then {q} else if r = q then {q'} else {s r}
  let ε : Measure ℝ → ℝ := fun r ↦
    if r = p then 1 / 4 else if r = q then (10 : ℝ) ^ 6 / 2 else 1 / 2
  have hp_atom := isAtomlessFiniteMeanDist_gaussianReal 0 one_ne_zero
  have hq_atom := isAtomlessFiniteMeanDist_gaussianReal (1 / 2) one_ne_zero
  have htail_atom := isAtomlessFiniteMeanDist_gaussianReal (1 / 2 + 2 * (10 : ℝ) ^ 6) one_ne_zero
  have hq'_atom := isAtomless_half_mix hq_atom htail_atom
  have hp_mean : distMean p = 0 := by rw [distMean_def, integral_id_gaussianReal]
  have hq_mean : distMean q = 1 / 2 := by rw [distMean_def, integral_id_gaussianReal]
  have hq'_mean : distMean q' = 1 / 2 + (10 : ℝ) ^ 6 := by
    rw [show q' = ENNReal.ofReal (1 / 2) • q + ENNReal.ofReal (1 / 2) • tail from rfl,
      distMean_convex_add hq_atom.integrable_id htail_atom.integrable_id
        (by norm_num) (by norm_num), hq_mean, distMean_def, integral_id_gaussianReal]
    ring
  have hpq_ne : p ≠ q := fun h ↦ by have := gaussianReal_ext_iff.mp h; norm_num at this
  have hNp : N p = {q} := by dsimp [N]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hεp : ε p = 1 / 4 := by dsimp [ε]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hεq : ε q = (10 : ℝ) ^ 6 / 2 := by
    dsimp [ε]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq_ne.symm,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hs_atom : ∀ r, IsAtomlessFiniteMeanDist r → IsAtomlessFiniteMeanDist (s r) := fun r hr ↦
    isAtomless_half_mix hr (isAtomlessFiniteMeanDist_map_add_const hr 2)
  have hN_prop : ∀ r ∈ atomlessFiniteMeanDistSet,
      N r ⊆ atomlessFiniteMeanDistSet ∧ (N r).Nonempty := fun r hr ↦ by
    dsimp [N]; split_ifs
    · exact ⟨singleton_subset_iff.mpr (mem_atomlessFiniteMeanDistSet.mpr hq_atom), ⟨q, rfl⟩⟩
    · exact ⟨singleton_subset_iff.mpr (mem_atomlessFiniteMeanDistSet.mpr hq'_atom), ⟨q', rfl⟩⟩
    · exact ⟨singleton_subset_iff.mpr (mem_atomlessFiniteMeanDistSet.mpr
        (hs_atom r (mem_atomlessFiniteMeanDistSet.mp hr))), ⟨s r, rfl⟩⟩
  have hε_pos : ∀ r, 0 < ε r := fun r ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hind_pq : IndistinguishableAt 1 (1 / 8) p q := by
    have hkl : InformationTheory.klDiv p q = ENNReal.ofReal (1 / 8) := by
      rw [show (1 / 8 : ℝ) = (0 - 1 / 2) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) by norm_num]
      exact InformationTheory.klDiv_gaussianReal_same_var 0 (1 / 2) (v := 1) one_ne_zero
    have hhel_le : InformationTheory.hellingerSq p q ≤ 1 / 8 := by
      have h1 := InformationTheory.ofReal_hellingerSq_le_klDiv p q
      rwa [hkl, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
    have hsq_le : InformationTheory.sqHellingerDist p q ≤ 1 / 16 := by
      rw [sqHellingerDist_eq_half_hellingerSq]; linarith
    have hpow : (4 * (1 / 8 : ℝ)) ≤ (1 - InformationTheory.sqHellingerDist p q) ^ 2 := by
      nlinarith
    have hlog_pow := Real.log_le_log (by norm_num) hpow; rw [Real.log_pow] at hlog_pow
    exact indistinguishableAt_of_hellinger_log Nat.one_pos (by norm_num) (by norm_num)
      (by linarith) (by norm_num at hlog_pow ⊢; linarith)
  have hind_tv {a b : Measure ℝ} [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      (hle : ENNReal.ofReal (1 / 2) • a ≤ b) : IndistinguishableAt 1 (1 / 8) a b := by
    have hpi : ENNReal.ofReal (1 / 2) • (Measure.pi fun _ : Fin 1 ↦ a) ≤
        Measure.pi fun _ : Fin 1 ↦ b := by
      simpa using pi_smul_pow_le (n := 1) ENNReal.ofReal_ne_top hle
    exact indistinguishableAt_of_probTvDist_lt (lt_of_le_of_lt
      (probTvDist_le_one_sub_of_smul_le (c := 1 / 2) (by norm_num) (by norm_num) hpi)
      (by norm_num))
  have hlmb : LocalMinimaxBound atomlessFiniteMeanDistSet N ε 1 (1 / 8) := by
    refine localMinimaxBound_of_indistinguishable
      (fun _ hr ↦ (mem_atomlessFiniteMeanDistSet.mp hr).isProbabilityMeasure) fun r hr ↦ ?_
    have hr' := mem_atomlessFiniteMeanDistSet.mp hr
    dsimp [N, ε]; split_ifs with hrp hrq
    · subst hrp; refine ⟨q, mem_singleton _, hq_atom.isProbabilityMeasure, ?_, hind_pq⟩
      rw [hp_mean, hq_mean]; norm_num
    · subst hrq; have := hq_atom.isProbabilityMeasure; have := hq'_atom.isProbabilityMeasure
      refine ⟨q', mem_singleton _, hq'_atom.isProbabilityMeasure, ?_,
        hind_tv (Measure.le_add_right le_rfl)⟩
      rw [hq_mean, hq'_mean]; norm_num
    · have hsr := hs_atom r hr'
      have := hr'.isProbabilityMeasure; have := hsr.isProbabilityMeasure
      have hs_mean : distMean (s r) = distMean r + 1 := by
        rw [show s r = ENNReal.ofReal (1 / 2) • r + ENNReal.ofReal (1 / 2) • r.map (· + 2)
            from rfl, distMean_convex_add hr'.integrable_id
            (isAtomlessFiniteMeanDist_map_add_const hr' 2).integrable_id (by norm_num)
            (by norm_num), distMean_map_add_const hr'.integrable_id 2]
        ring
      refine ⟨s r, mem_singleton _, hsr.isProbabilityMeasure, ?_,
        hind_tv (Measure.le_add_right le_rfl)⟩
      rw [hs_mean]; norm_num
  have hnot_pb : ¬ NeighborhoodParetoBound atomlessFiniteMeanDistSet N ε 1 (1 / 8) := fun hpb ↦ by
    refine hpb p (mem_atomlessFiniteMeanDistSet.mpr hp_atom)
      ⟨deterministicEstimator (fun _ ↦ (0 : ℝ)) measurable_const, inferInstance, fun r hr ↦ ?_,
        by have := hp_atom.isProbabilityMeasure
           exact achievesErrorLt_const 0 (by norm_num) (by rw [hp_mean, hεp]; norm_num)⟩
    rw [hNp, mem_singleton_iff] at hr; subst hr; have := hq_atom.isProbabilityMeasure
    exact achievesErrorLe_const 0 (by norm_num) (by rw [hq_mean, hεq]; norm_num)
  exact ⟨N, ε, hN_prop, hε_pos, ⟨q, by rw [hNp]; exact mem_singleton q, hq_mean, hεp, hεq⟩,
    hlmb, hnot_pb⟩

end Papers.arxiv_2311_12784
