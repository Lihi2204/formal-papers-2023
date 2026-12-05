module
/- Source paper attribution (adapted work):
   Adapted from Georgii Veprev (https://arxiv.org/abs/2311.17580v1); copyright (c) 2023 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2311_17580/README.md. -/
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Measurable Semimetrics, $\varepsilon$-Entropy, and Petrov–Zatitskiy Averaging Lemmas

This module formalizes measurable, summable, and admissible semimetrics, their $\varepsilon$-entropy
invariants, cut semimetrics, the canonical bounded metric on a standard Borel space, and the
Petrov–Zatitskiy upper and lower averaging bounds for $\varepsilon$-entropy.

Given a measurable space $X$ with a measure $\mu$ and a measurable semimetric
$\rho : X \to X \to \mathbb{R}$, the $\varepsilon$-entropy $\mathbb{H}_\varepsilon(X, \mu, \rho)$ is
$\log_2 k$ for the least positive integer $k$ admitting a measurable decomposition
$X = X_0 \cup P_1 \cup \dots \cup P_k$ with $\mu(X_0) < \varepsilon$ and
$\mathrm{diam}_\rho(P_i) < \varepsilon$ for all $i$. When every $\varepsilon > 0$ admits such a
finite cover, $\rho$ is called admissible.

## Main declarations

- `MeasureTheory.IsMeasurableSemimetric`, `MeasureTheory.IsSummableSemimetric`,
  `MeasureTheory.IsAdmissibleSemimetric`: measurable, $L^1(\mu \times \mu)$-summable, and
  admissible semimetrics, closed under nonnegative linear combinations, finite averages, truncation,
  and measurable pullbacks.
- `MeasureTheory.semimetricDiam`, `MeasureTheory.IsEpsEntropyCover`,
  `MeasureTheory.exists_disjoint_isEpsEntropyCover`: extended-real diameter of a subset and finite
  measurable $\varepsilon$-entropy covers, including equivalence with pairwise disjoint measurable
  partitions.
- `MeasureTheory.minEpsEntropyCover`, `MeasureTheory.epsEntropy`,
  `MeasureTheory.epsEntropyENNReal`: minimal $\varepsilon$-cover size and $\varepsilon$-entropy in
  $\mathbb{R}$ and $[0, \infty]$, together with monotonicity, pullback and group-translation
  invariance, and perturbation bounds.
- `MeasureTheory.cutSemimetric`, `MeasureTheory.stdBorelMetric`: cut semimetrics of measurable maps
  and the canonical bounded measurable metric on a standard Borel space, with admissibility for
  countable measurable partitions and standard Borel probability spaces.
- `MeasureTheory.IsAdmissibleSemimetric.exists_full_measure_forall_le`: upgrade of an almost-surely
  bounded admissible semimetric on $\mu \times \mu$ to a pointwise bound on $S \times S$ for a
  measurable full-measure set $S$.
- `MeasureTheory.exists_epsEntropy_two_mul_sqrt_le_avg`,
  `MeasureTheory.epsEntropy_two_mul_sqrt_avg_le_two_mul_sum`: Petrov–Zatitskiy lower and upper
  averaging bounds for $\varepsilon$-entropy of finite averages of admissible semimetrics.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1.1 (`\label{section_scaling_entropy}`, lines 202–211):
  - Measurable and summable semimetrics (line 205): `MeasureTheory.IsMeasurableSemimetric`,
    `MeasureTheory.IsSummableSemimetric`.
  - $\varepsilon$-entropy and infinite fallback (lines 205–209):
    `MeasureTheory.semimetricDiam`, `MeasureTheory.IsEpsEntropyCover`,
    `MeasureTheory.minEpsEntropyCover`, `MeasureTheory.epsEntropy`,
    `MeasureTheory.epsEntropyENNReal`.
  - Admissible semimetrics, cut semimetrics of countable partitions, and bounded metrics on standard
    probability spaces (lines 210, 366, 414): `MeasureTheory.IsAdmissibleSemimetric`,
    `MeasureTheory.cutSemimetric`, `MeasureTheory.isAdmissibleSemimetric_cutSemimetric`,
    `MeasureTheory.stdBorelMetric`, `MeasureTheory.isAdmissibleSemimetric_stdBorelMetric`.
- Section 1.3 (`lines 268–286`):
  - Lemma 6 (`\label{lm_lowerbound}`, lines 270–276):
    `MeasureTheory.exists_epsEntropy_two_mul_sqrt_le_avg`.
  - Lemma 7 (`\label{lm_upperbound}`, lines 278–285):
    `MeasureTheory.epsEntropy_two_mul_sqrt_avg_le_two_mul_sum`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2311_17580

/-! ### Measurable and summable semimetrics -/

section Semimetric

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A real-valued function `ρ : X → X → ℝ` on a measurable space `X` is a measurable semimetric if
it is nonnegative, vanishes on the diagonal, is symmetric, satisfies the triangle inequality, and is
jointly measurable on `X × X`. -/
def IsMeasurableSemimetric (ρ : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
    (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧ Measurable (Function.uncurry ρ)

theorem isMeasurableSemimetric_def (ρ : X → X → ℝ) :
    IsMeasurableSemimetric ρ =
      ((∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
        (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧ Measurable (Function.uncurry ρ)) := by rfl

@[simp, grind =]
theorem isMeasurableSemimetric_iff {ρ : X → X → ℝ} :
    IsMeasurableSemimetric ρ ↔
      (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
        (∀ x y z, ρ x z ≤ ρ x y + ρ y z) ∧ Measurable (Function.uncurry ρ) := by rfl

namespace IsMeasurableSemimetric

variable {ρ ρ₁ ρ₂ : X → X → ℝ}

/-- A measurable semimetric takes nonnegative values everywhere. -/
theorem nonneg (hρ : IsMeasurableSemimetric ρ) (x y : X) : 0 ≤ ρ x y := hρ.1 x y

/-- A measurable semimetric vanishes on identical arguments. -/
theorem self (hρ : IsMeasurableSemimetric ρ) (x : X) : ρ x x = 0 := hρ.2.1 x

/-- A measurable semimetric is symmetric. -/
theorem symm (hρ : IsMeasurableSemimetric ρ) (x y : X) : ρ x y = ρ y x := hρ.2.2.1 x y

/-- A measurable semimetric satisfies the triangle inequality. -/
theorem triangle (hρ : IsMeasurableSemimetric ρ) (x y z : X) : ρ x z ≤ ρ x y + ρ y z :=
  hρ.2.2.2.1 x y z

/-- The uncurried form of a measurable semimetric is measurable on `X × X`. -/
theorem measurable_uncurry (hρ : IsMeasurableSemimetric ρ) : Measurable (Function.uncurry ρ) :=
  hρ.2.2.2.2

/-- A measurable semimetric is measurable in its first argument when the second is fixed. -/
theorem measurable_left (hρ : IsMeasurableSemimetric ρ) (y : X) : Measurable (fun x ↦ ρ x y) :=
  hρ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- A measurable semimetric is measurable in its second argument when the first is fixed. -/
theorem measurable_right (hρ : IsMeasurableSemimetric ρ) (x : X) : Measurable (fun y ↦ ρ x y) :=
  hρ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)

/-- The identically zero function is a measurable semimetric. -/
theorem zero : IsMeasurableSemimetric (fun (_ _ : X) ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num, measurable_const⟩

/-- The sum of two measurable semimetrics is a measurable semimetric. -/
theorem add (h₁ : IsMeasurableSemimetric ρ₁) (h₂ : IsMeasurableSemimetric ρ₂) :
    IsMeasurableSemimetric (fun x y ↦ ρ₁ x y + ρ₂ x y) := by
  refine ⟨fun x y ↦ add_nonneg (h₁.nonneg x y) (h₂.nonneg x y),
    fun x ↦ by simp [h₁.self, h₂.self], fun x y ↦ by simp [h₁.symm x y, h₂.symm x y],
    fun x y z ↦ by linarith [h₁.triangle x y z, h₂.triangle x y z], ?_⟩
  exact (h₁.measurable_uncurry.add h₂.measurable_uncurry :
    Measurable fun p : X × X ↦ Function.uncurry ρ₁ p + Function.uncurry ρ₂ p)

/-- Scaling a measurable semimetric by a nonnegative constant yields a measurable semimetric. -/
theorem const_mul (hρ : IsMeasurableSemimetric ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsMeasurableSemimetric (fun x y ↦ c * ρ x y) := by
  refine ⟨fun x y ↦ mul_nonneg hc (hρ.nonneg x y), fun x ↦ by simp [hρ.self],
    fun x y ↦ by simp [hρ.symm x y],
    fun x y z ↦ (mul_le_mul_of_nonneg_left (hρ.triangle x y z) hc).trans_eq (mul_add c _ _), ?_⟩
  change Measurable (fun p : X × X ↦ c * Function.uncurry ρ p)
  exact measurable_const.mul hρ.measurable_uncurry

/-- A finite sum of measurable semimetrics is a measurable semimetric. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {ρ : ι → X → X → ℝ}
    (hρ : ∀ i ∈ s, IsMeasurableSemimetric (ρ i)) :
    IsMeasurableSemimetric (fun x y ↦ ∑ i ∈ s, ρ i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsMeasurableSemimetric.zero
  | @insert a s ha ih =>
    have hsum := (hρ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hρ i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using hsum

/-- The uniform average of a finite family of measurable semimetrics over a `Finset` is a
measurable semimetric. -/
theorem finset_avg {ι : Type*} (s : Finset ι) {ρ : ι → X → X → ℝ}
    (hρ : ∀ i ∈ s, IsMeasurableSemimetric (ρ i)) :
    IsMeasurableSemimetric (fun x y ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ρ i x y) :=
  (finset_sum s hρ).const_mul (inv_nonneg.mpr (Nat.cast_nonneg s.card))

/-- The uniform average of `k` measurable semimetrics indexed by `Fin k` is a measurable
semimetric. -/
theorem fin_avg {k : ℕ} {ρ : Fin k → X → X → ℝ} (hρ : ∀ i, IsMeasurableSemimetric (ρ i)) :
    IsMeasurableSemimetric (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) :=
  (finset_sum Finset.univ fun i _ ↦ hρ i).const_mul (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Truncating a measurable semimetric at a nonnegative cap `C` yields a measurable semimetric. -/
theorem min_const (hρ : IsMeasurableSemimetric ρ) {C : ℝ} (hC : 0 ≤ C) :
    IsMeasurableSemimetric (fun x y ↦ min (ρ x y) C) := by
  refine ⟨fun x y ↦ le_min (hρ.nonneg x y) hC, fun x ↦ by simp [hρ.self, hC],
    fun x y ↦ by simp [hρ.symm x y], fun x y z ↦ ?_, ?_⟩
  · dsimp only
    have hxy : 0 ≤ min (ρ x y) C := le_min (hρ.nonneg x y) hC
    have hyz : 0 ≤ min (ρ y z) C := le_min (hρ.nonneg y z) hC
    rcases le_total (ρ x y) C with h₁ | h₁
    · rcases le_total (ρ y z) C with h₂ | h₂
      · rw [min_eq_left h₁, min_eq_left h₂]
        exact (min_le_left _ _).trans (hρ.triangle x y z)
      · rw [min_eq_right h₂]
        exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right h₁]
      exact (min_le_right _ _).trans (by linarith)
  · change Measurable (fun p : X × X ↦ min (Function.uncurry ρ p) C)
    exact hρ.measurable_uncurry.min measurable_const

/-- Pulling back a measurable semimetric along a measurable map yields a measurable semimetric. -/
theorem comp (hρ : IsMeasurableSemimetric ρ) {f : Y → X} (hf : Measurable f) :
    IsMeasurableSemimetric (fun x y ↦ ρ (f x) (f y)) := by
  refine ⟨fun x y ↦ hρ.nonneg (f x) (f y), fun x ↦ hρ.self (f x),
    fun x y ↦ hρ.symm (f x) (f y), fun x y z ↦ hρ.triangle (f x) (f y) (f z), ?_⟩
  change Measurable (Function.uncurry ρ ∘ Prod.map f f)
  exact hρ.measurable_uncurry.comp (hf.prodMap hf)

/-- Translating a measurable semimetric by a measurably acting element preserves measurability and
the semimetric axioms. -/
theorem comp_smul {G : Type*} [SMul G X] [MeasurableConstSMul G X]
    (hρ : IsMeasurableSemimetric ρ) (g : G) :
    IsMeasurableSemimetric (fun x y ↦ ρ (g • x) (g • y)) :=
  hρ.comp (measurable_const_smul g)

end IsMeasurableSemimetric

/-- A measurable semimetric `ρ` on `(X, μ)` is summable if it is integrable on `X × X` with respect
to the product measure `μ.prod μ`. -/
def IsSummableSemimetric (μ : Measure X) (ρ : X → X → ℝ) : Prop :=
  IsMeasurableSemimetric ρ ∧ Integrable (Function.uncurry ρ) (μ.prod μ)

theorem isSummableSemimetric_def (μ : Measure X) (ρ : X → X → ℝ) :
    IsSummableSemimetric μ ρ =
      (IsMeasurableSemimetric ρ ∧ Integrable (Function.uncurry ρ) (μ.prod μ)) := by rfl

@[simp, grind =]
theorem isSummableSemimetric_iff {μ : Measure X} {ρ : X → X → ℝ} :
    IsSummableSemimetric μ ρ ↔
      IsMeasurableSemimetric ρ ∧ Integrable (Function.uncurry ρ) (μ.prod μ) := by rfl

namespace IsSummableSemimetric

variable {μ : Measure X} {ρ ρ₁ ρ₂ : X → X → ℝ}

/-- A summable semimetric is a measurable semimetric. -/
theorem isMeasurableSemimetric (hρ : IsSummableSemimetric μ ρ) : IsMeasurableSemimetric ρ := hρ.1

/-- The uncurried form of a summable semimetric is integrable with respect to `μ.prod μ`. -/
theorem integrable_uncurry (hρ : IsSummableSemimetric μ ρ) :
    Integrable (Function.uncurry ρ) (μ.prod μ) := hρ.2

/-- The sum of two summable semimetrics is summable. -/
theorem add (h₁ : IsSummableSemimetric μ ρ₁) (h₂ : IsSummableSemimetric μ ρ₂) :
    IsSummableSemimetric μ (fun x y ↦ ρ₁ x y + ρ₂ x y) := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩

/-- Scaling a summable semimetric by a nonnegative constant preserves summability. -/
theorem const_mul (hρ : IsSummableSemimetric μ ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsSummableSemimetric μ (fun x y ↦ c * ρ x y) := ⟨hρ.1.const_mul hc, hρ.2.const_mul c⟩

end IsSummableSemimetric

/-- On a finite measure space, any measurable semimetric bounded almost everywhere on `X × X` is
summable. -/
theorem IsMeasurableSemimetric.isSummableSemimetric_of_ae_le {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : X → X → ℝ} (hρ : IsMeasurableSemimetric ρ) {C : ℝ}
    (hle : ∀ᵐ p ∂(μ.prod μ), ρ p.1 p.2 ≤ C) : IsSummableSemimetric μ ρ := by
  refine ⟨hρ, Integrable.of_bound hρ.measurable_uncurry.aestronglyMeasurable (max C 0) ?_⟩
  filter_upwards [hle] with p hp
  change ‖ρ p.1 p.2‖ ≤ max C 0
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ.nonneg p.1 p.2)]
  exact hp.trans (le_max_left C 0)

/-- On a finite measure space, any pointwise bounded measurable semimetric is summable. -/
theorem IsMeasurableSemimetric.isSummableSemimetric_of_le {μ : Measure X} [IsFiniteMeasure μ]
    {ρ : X → X → ℝ} (hρ : IsMeasurableSemimetric ρ) {C : ℝ} (hle : ∀ x y, ρ x y ≤ C) :
    IsSummableSemimetric μ ρ :=
  hρ.isSummableSemimetric_of_ae_le (Eventually.of_forall fun p ↦ hle p.1 p.2)

end Semimetric

/-! ### Semimetric diameter and finite $\varepsilon$-entropy covers -/

section Diam

variable {X Y : Type*}

/-- The extended-real diameter of a subset `A ⊆ X` with respect to `ρ : X → X → ℝ`. -/
noncomputable def semimetricDiam (ρ : X → X → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (ρ x y)

theorem semimetricDiam_def (ρ : X → X → ℝ) (A : Set X) :
    semimetricDiam ρ A = ⨆ x ∈ A, ⨆ y ∈ A, ENNReal.ofReal (ρ x y) := by rfl

@[simp] theorem semimetricDiam_empty (ρ : X → X → ℝ) : semimetricDiam ρ (∅ : Set X) = 0 := by
  simp [semimetricDiam]

@[simp] theorem semimetricDiam_singleton (ρ : X → X → ℝ) (x : X) :
    semimetricDiam ρ ({x} : Set X) = ENNReal.ofReal (ρ x x) := by simp [semimetricDiam]

/-- The diameter of a singleton under a measurable semimetric is zero. -/
theorem IsMeasurableSemimetric.semimetricDiam_singleton [MeasurableSpace X]
    {ρ : X → X → ℝ} (hρ : IsMeasurableSemimetric ρ) (x : X) :
    semimetricDiam ρ ({x} : Set X) = 0 := by simp [hρ.self]

/-- Subset monotonicity of `semimetricDiam`. -/
theorem semimetricDiam_mono {ρ : X → X → ℝ} {A B : Set X} (hAB : A ⊆ B) :
    semimetricDiam ρ A ≤ semimetricDiam ρ B := by
  simp only [semimetricDiam]
  exact iSup₂_mono' fun x hx ↦ ⟨x, hAB hx, iSup₂_mono' fun y hy ↦ ⟨y, hAB hy, le_rfl⟩⟩

/-- Pairwise distance between elements of `A` is bounded by `semimetricDiam ρ A`. -/
theorem ofReal_le_semimetricDiam {ρ : X → X → ℝ} {A : Set X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) :
    ENNReal.ofReal (ρ x y) ≤ semimetricDiam ρ A :=
  (le_biSup (fun z ↦ ENNReal.ofReal (ρ x z)) hy).trans
    (le_biSup (fun z ↦ ⨆ w ∈ A, ENNReal.ofReal (ρ z w)) hx)

@[simp]
theorem semimetricDiam_le_iff {ρ : X → X → ℝ} {A : Set X} {d : ℝ≥0∞} :
    semimetricDiam ρ A ≤ d ↔ ∀ x ∈ A, ∀ y ∈ A, ENNReal.ofReal (ρ x y) ≤ d := by
  simp [semimetricDiam]

/-- If `semimetricDiam ρ A < ENNReal.ofReal ε`, then every pair in `A` has distance `< ε`. -/
theorem lt_of_semimetricDiam_lt_ofReal {ρ : X → X → ℝ} {A : Set X} {ε : ℝ}
    (h : semimetricDiam ρ A < ENNReal.ofReal ε) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ρ x y < ε := by
  have hε : 0 < ε := ENNReal.ofReal_pos.mp (zero_le.trans_lt h)
  have hxy : ENNReal.ofReal (ρ x y) < ENNReal.ofReal ε :=
    (ofReal_le_semimetricDiam hx hy).trans_lt h
  rcases le_or_gt (ρ x y) 0 with hle | _
  · exact hle.trans_lt hε
  · exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hxy

/-- A uniform bound `ρ x y ≤ δ` with `δ < ε` and `0 < ε` implies
`semimetricDiam ρ A < ENNReal.ofReal ε`. -/
theorem semimetricDiam_lt_ofReal_of_forall_le {ρ : X → X → ℝ} {A : Set X} {δ ε : ℝ}
    (hε : 0 < ε) (hδε : δ < ε) (hle : ∀ x ∈ A, ∀ y ∈ A, ρ x y ≤ δ) :
    semimetricDiam ρ A < ENNReal.ofReal ε :=
  (semimetricDiam_le_iff.mpr fun x hx y hy ↦ ENNReal.ofReal_le_ofReal (hle x hx y hy)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε)

/-- Diameter of a pullback semimetric equals diameter of the image set. -/
theorem semimetricDiam_comp (ρ : Y → Y → ℝ) (f : X → Y) (A : Set X) :
    semimetricDiam (fun x y ↦ ρ (f x) (f y)) A = semimetricDiam ρ (f '' A) := by
  simp only [semimetricDiam, iSup_image]

/-- On a nonempty finite set `A`, `semimetricDiam ρ A` is attained at a pair of points in `A`. -/
theorem exists_mem_semimetricDiam_eq_of_finite (ρ : X → X → ℝ) {A : Set X}
    (hfin : A.Finite) (hne : A.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ A, semimetricDiam ρ A = ENNReal.ofReal (ρ x y) := by
  classical
  let s : Finset X := hfin.toFinset
  have hs : s.Nonempty := hfin.toFinset_nonempty.mpr hne
  obtain ⟨⟨x, y⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (s ×ˢ s) (fun p : X × X ↦ ENNReal.ofReal (ρ p.1 p.2)) (hs.product hs)
  rcases Finset.mem_product.mp hmem with ⟨hx, hy⟩
  have hxA : x ∈ A := hfin.mem_toFinset.mp hx
  have hyA : y ∈ A := hfin.mem_toFinset.mp hy
  refine ⟨x, hxA, y, hyA, le_antisymm ?_ (ofReal_le_semimetricDiam hxA hyA)⟩
  exact semimetricDiam_le_iff.mpr fun u hu v hv ↦
    hmax (u, v) (Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr hu, hfin.mem_toFinset.mpr hv⟩)

/-- On a finite set `A`, `semimetricDiam ρ A < ENNReal.ofReal ε` (for `0 < ε`) holds if and only if
every pair of points in `A` has distance strictly less than `ε`. -/
theorem semimetricDiam_lt_ofReal_iff_of_finite {ρ : X → X → ℝ} {A : Set X}
    (hfin : A.Finite) {ε : ℝ} (hε : 0 < ε) :
    semimetricDiam ρ A < ENNReal.ofReal ε ↔ ∀ x ∈ A, ∀ y ∈ A, ρ x y < ε := by
  refine ⟨fun h x hx y hy ↦ lt_of_semimetricDiam_lt_ofReal h hx hy, fun h ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [ENNReal.ofReal_pos.mpr hε]
  · obtain ⟨x, hx, y, hy, heq⟩ := exists_mem_semimetricDiam_eq_of_finite ρ hfin hne
    exact heq ▸ (ENNReal.ofReal_lt_ofReal_iff hε).mpr (h x hx y hy)

end Diam

/-! ### Finite $\varepsilon$-entropy covers, admissibility, and $\varepsilon$-entropy -/

section EpsEntropy

variable {X : Type*} [MeasurableSpace X]

/-- A positive integer `k` is an `ε`-entropy cover size for `(X, μ, ρ)` if `X` is covered by a
measurable exceptional set `X₀` with `μ X₀ < ENNReal.ofReal ε` together with `k` measurable sets of
`ρ`-diameter strictly less than `ε`. -/
def IsEpsEntropyCover (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (X₀ : Set X) (P : Fin k → Set X),
    MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
    μ X₀ < ENNReal.ofReal ε ∧ ∀ i, semimetricDiam ρ (P i) < ENNReal.ofReal ε

theorem isEpsEntropyCover_def (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) (k : ℕ) :
    IsEpsEntropyCover μ ρ ε k =
      (0 < k ∧ ∃ (X₀ : Set X) (P : Fin k → Set X),
        MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
        μ X₀ < ENNReal.ofReal ε ∧ ∀ i, semimetricDiam ρ (P i) < ENNReal.ofReal ε) := by rfl

@[simp, grind =] theorem isEpsEntropyCover_iff {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ} :
    IsEpsEntropyCover μ ρ ε k ↔
      0 < k ∧ ∃ (X₀ : Set X) (P : Fin k → Set X),
        MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
        μ X₀ < ENNReal.ofReal ε ∧ ∀ i, semimetricDiam ρ (P i) < ENNReal.ofReal ε := by rfl

/-- Any `IsEpsEntropyCover` forces `0 < k`. -/
theorem IsEpsEntropyCover.pos {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ}
    (h : IsEpsEntropyCover μ ρ ε k) : 0 < k := h.1

/-- Any `IsEpsEntropyCover` forces `0 < ε`. -/
theorem IsEpsEntropyCover.eps_pos {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ}
    (h : IsEpsEntropyCover μ ρ ε k) : 0 < ε := by
  obtain ⟨_, X₀, _, _, _, _, hμ, _⟩ := h
  exact ENNReal.ofReal_pos.mp (zero_le.trans_lt hμ)

/-- Every `ε`-entropy cover can be refined to a pairwise disjoint measurable partition
`X = X₀ ⊔ P₀ ⊔ ⋯ ⊔ P_{k-1}` with the same `X₀` and smaller cells `P' i ⊆ P i`. -/
theorem exists_disjoint_isEpsEntropyCover {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ}
    (h : IsEpsEntropyCover μ ρ ε k) :
    0 < k ∧ ∃ (X₀ : Set X) (P : Fin k → Set X),
      MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧
      Disjoint X₀ (⋃ i, P i) ∧ Pairwise (Disjoint on P) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
      μ X₀ < ENNReal.ofReal ε ∧ ∀ i, semimetricDiam ρ (P i) < ENNReal.ofReal ε := by
  classical
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμ, hdiam⟩ := h
  let P' : Fin k → Set X := fun i ↦ P i \ (X₀ ∪ ⋃ (j : Fin k) (_ : j < i), P j)
  refine ⟨hk, X₀, P', hX₀,
    fun i ↦ (hP i).diff (hX₀.union (MeasurableSet.iUnion fun j ↦
      MeasurableSet.iUnion fun _ ↦ hP j)),
    ?_, ?_, ?_, hμ, fun i ↦ (semimetricDiam_mono Set.sdiff_subset).trans_lt (hdiam i)⟩
  · rw [Set.disjoint_left]; intro x hx₀ hxU
    rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩; exact hxi.2 (Or.inl hx₀)
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩))
    · exact hij rfl
    · exact hxi.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩))
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx₀ : x ∈ X₀
    · exact Or.inl hx₀
    · have hxU : x ∈ ⋃ i, P i := (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ i, P i).resolve_left hx₀
      rcases Set.mem_iUnion.mp hxU with ⟨i₁, hxi₁⟩
      have hex : ∃ n : ℕ, ∃ hn : n < k, x ∈ P ⟨n, hn⟩ := ⟨i₁.1, i₁.2, hxi₁⟩
      obtain ⟨hn₀, hxn₀⟩ := Nat.find_spec hex
      refine Or.inr (Set.mem_iUnion.mpr ⟨⟨Nat.find hex, hn₀⟩, hxn₀, ?_⟩)
      rintro (hx₀' | hxlt)
      · exact hx₀ hx₀'
      · rcases Set.mem_iUnion₂.mp hxlt with ⟨j, hjlt, hxj⟩
        exact Nat.find_min hex hjlt ⟨j.2, hxj⟩

/-- Equivalence between `IsEpsEntropyCover` and existence of a pairwise disjoint cover. -/
theorem isEpsEntropyCover_iff_exists_disjoint {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ} :
    IsEpsEntropyCover μ ρ ε k ↔
      0 < k ∧ ∃ (X₀ : Set X) (P : Fin k → Set X),
        MeasurableSet X₀ ∧ (∀ i, MeasurableSet (P i)) ∧
        Disjoint X₀ (⋃ i, P i) ∧ Pairwise (Disjoint on P) ∧ X₀ ∪ (⋃ i, P i) = Set.univ ∧
        μ X₀ < ENNReal.ofReal ε ∧ ∀ i, semimetricDiam ρ (P i) < ENNReal.ofReal ε :=
  ⟨exists_disjoint_isEpsEntropyCover,
    fun ⟨hk, X₀, P, hX₀, hP, _, _, huniv, hμ, hdiam⟩ ↦ ⟨hk, X₀, P, hX₀, hP, huniv, hμ, hdiam⟩⟩

/-- Padding an `ε`-entropy cover with empty sets preserves `IsEpsEntropyCover` for larger `k`. -/
theorem IsEpsEntropyCover.mono_k {μ : Measure X} {ρ : X → X → ℝ}
    {ε : ℝ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : IsEpsEntropyCover μ ρ ε k₁) :
    IsEpsEntropyCover μ ρ ε k₂ := by
  have hε : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr h.eps_pos
  obtain ⟨hk₁, X₀, P, hX₀, hP, huniv, hμ, hdiam⟩ := h
  refine ⟨hk₁.trans_le hk, X₀, fun i ↦ if hi : i.1 < k₁ then P ⟨i.1, hi⟩ else ∅,
    hX₀, ?_, ?_, hμ, ?_⟩
  · intro i; dsimp only; split_ifs with hi
    · exact hP ⟨i.1, hi⟩
    · exact MeasurableSet.empty
  · have hU : (⋃ i : Fin k₂, if hi : i.1 < k₁ then P ⟨i.1, hi⟩ else ∅) = ⋃ j : Fin k₁, P j := by
      ext x; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨i, hx⟩ ↦ ?_, fun ⟨j, hxj⟩ ↦ ⟨⟨j.1, j.2.trans_le hk⟩, by simp [j.2, hxj]⟩⟩
      split_ifs at hx with hi
      · exact ⟨⟨i.1, hi⟩, hx⟩
      · exact False.elim hx
    rw [hU, huniv]
  · intro i; dsimp only; split_ifs with hi
    · exact hdiam ⟨i.1, hi⟩
    · simpa using hε

/-- Increasing `ε` preserves `IsEpsEntropyCover`. -/
theorem IsEpsEntropyCover.mono_eps {μ : Measure X} {ρ : X → X → ℝ}
    {ε₁ ε₂ : ℝ} {k : ℕ} (hε : ε₁ ≤ ε₂) (h : IsEpsEntropyCover μ ρ ε₁ k) :
    IsEpsEntropyCover μ ρ ε₂ k := by
  have hle : ENNReal.ofReal ε₁ ≤ ENNReal.ofReal ε₂ := ENNReal.ofReal_le_ofReal hε
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμ, hdiam⟩ := h
  exact ⟨hk, X₀, P, hX₀, hP, huniv, hμ.trans_le hle, fun i ↦ (hdiam i).trans_le hle⟩

/-- A measurable semimetric `ρ` on `(X, μ)` is admissible if it admits a finite `ε`-entropy cover
for every `ε > 0`. -/
def IsAdmissibleSemimetric (μ : Measure X) (ρ : X → X → ℝ) : Prop :=
  IsMeasurableSemimetric ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k

theorem isAdmissibleSemimetric_def (μ : Measure X) (ρ : X → X → ℝ) :
    IsAdmissibleSemimetric μ ρ =
      (IsMeasurableSemimetric ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k) := by rfl

@[simp, grind =] theorem isAdmissibleSemimetric_iff {μ : Measure X} {ρ : X → X → ℝ} :
    IsAdmissibleSemimetric μ ρ ↔
      IsMeasurableSemimetric ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k := by rfl

/-- An admissible semimetric is a measurable semimetric. -/
theorem IsAdmissibleSemimetric.isMeasurableSemimetric {μ : Measure X} {ρ : X → X → ℝ}
    (hρ : IsAdmissibleSemimetric μ ρ) : IsMeasurableSemimetric ρ := hρ.1

/-- An admissible semimetric admits a finite `ε`-entropy cover for every `ε > 0`. -/
theorem IsAdmissibleSemimetric.exists_isEpsEntropyCover {μ : Measure X} {ρ : X → X → ℝ}
    (hρ : IsAdmissibleSemimetric μ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k := hρ.2 ε hε

/-- The minimal number of cells `k` in an `ε`-entropy cover of `(X, μ, ρ)`, or `0` if no finite
cover exists. -/
noncomputable def minEpsEntropyCover (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) : ℕ :=
  by classical exact if h : ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k then Nat.find h else 0

theorem minEpsEntropyCover_def (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) :
    minEpsEntropyCover μ ρ ε =
      (by classical exact if h : ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k then Nat.find h else 0) := by
  rfl

/-- When a finite `ε`-cover exists, `minEpsEntropyCover μ ρ ε` realizes an `ε`-entropy cover. -/
theorem isEpsEntropyCover_minEpsEntropyCover {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ}
    (h : ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k) :
    IsEpsEntropyCover μ ρ ε (minEpsEntropyCover μ ρ ε) := by
  classical rw [minEpsEntropyCover_def]; simp only [h, ↓reduceDIte]; exact Nat.find_spec h

/-- When a finite `ε`-cover exists, `minEpsEntropyCover μ ρ ε` is strictly positive. -/
theorem minEpsEntropyCover_pos {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ}
    (h : ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k) : 0 < minEpsEntropyCover μ ρ ε :=
  (isEpsEntropyCover_minEpsEntropyCover h).pos

/-- Minimality of `minEpsEntropyCover` among all `ε`-entropy cover sizes. -/
theorem minEpsEntropyCover_le {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ} {k : ℕ}
    (hk : IsEpsEntropyCover μ ρ ε k) : minEpsEntropyCover μ ρ ε ≤ k := by
  classical
  have hex : ∃ m : ℕ, IsEpsEntropyCover μ ρ ε m := ⟨k, hk⟩
  rw [minEpsEntropyCover_def]; simp only [hex, ↓reduceDIte]; exact Nat.find_min' hex hk

/-- When a finite `ε`-cover exists, `minEpsEntropyCover μ ρ ε ≤ k` characterizes `ε`-entropy cover
sizes. -/
theorem minEpsEntropyCover_le_iff {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ}
    (hex : ∃ m : ℕ, IsEpsEntropyCover μ ρ ε m) {k : ℕ} :
    minEpsEntropyCover μ ρ ε ≤ k ↔ IsEpsEntropyCover μ ρ ε k :=
  ⟨fun hle ↦ (isEpsEntropyCover_minEpsEntropyCover hex).mono_k hle, minEpsEntropyCover_le⟩

/-- The real-valued `ε`-entropy `ℍ_ε(X, μ, ρ) = log₂ k` where `k = minEpsEntropyCover μ ρ ε`. -/
noncomputable def epsEntropy (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) : ℝ :=
  Real.logb 2 (minEpsEntropyCover μ ρ ε)

theorem epsEntropy_def (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) :
    epsEntropy μ ρ ε = Real.logb 2 (minEpsEntropyCover μ ρ ε) := by rfl

/-- The extended-real `ε`-entropy of `(X, μ, ρ)`, equal to `ENNReal.ofReal (epsEntropy μ ρ ε)` when
a finite `ε`-entropy cover exists and `⊤` otherwise. -/
noncomputable def epsEntropyENNReal (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) : ℝ≥0∞ := by
  classical
  exact if ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k then ENNReal.ofReal (epsEntropy μ ρ ε) else ⊤

theorem epsEntropyENNReal_def (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) :
    epsEntropyENNReal μ ρ ε = (by
      classical
      exact if ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k then ENNReal.ofReal (epsEntropy μ ρ ε)
        else ⊤) := by rfl

/-- For an admissible semimetric and `0 < ε`, `epsEntropyENNReal` agrees with `epsEntropy`. -/
theorem IsAdmissibleSemimetric.epsEntropyENNReal_eq_ofReal {μ : Measure X} {ρ : X → X → ℝ}
    (hρ : IsAdmissibleSemimetric μ ρ) {ε : ℝ} (hε : 0 < ε) :
    epsEntropyENNReal μ ρ ε = ENNReal.ofReal (epsEntropy μ ρ ε) := by
  classical simp only [epsEntropyENNReal_def, hρ.exists_isEpsEntropyCover hε, ↓reduceIte]

/-- When no finite `ε`-entropy cover exists, `epsEntropyENNReal` is `⊤`. -/
theorem epsEntropyENNReal_eq_top {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ}
    (h : ¬ ∃ k : ℕ, IsEpsEntropyCover μ ρ ε k) : epsEntropyENNReal μ ρ ε = ⊤ := by
  classical simp only [epsEntropyENNReal_def, h, ↓reduceIte]

/-- The real `ε`-entropy `epsEntropy μ ρ ε` is always nonnegative. -/
theorem epsEntropy_nonneg (μ : Measure X) (ρ : X → X → ℝ) (ε : ℝ) : 0 ≤ epsEntropy μ ρ ε := by
  rw [epsEntropy_def]
  rcases Nat.eq_zero_or_pos (minEpsEntropyCover μ ρ ε) with h0 | hpos
  · simp [h0]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)

/-- For an admissible semimetric, `0 < ε`, and `0 < k`, `epsEntropy μ ρ ε ≤ log₂ k` holds if and
only if `k` is an `ε`-entropy cover size. -/
theorem epsEntropy_le_logb_iff {μ : Measure X} {ρ : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ρ) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    epsEntropy μ ρ ε ≤ Real.logb 2 k ↔ IsEpsEntropyCover μ ρ ε k := by
  have hex := hadm.exists_isEpsEntropyCover hε
  have hm : 0 < (minEpsEntropyCover μ ρ ε : ℝ) := Nat.cast_pos.mpr (minEpsEntropyCover_pos hex)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [epsEntropy_def, Real.logb_le_logb (by norm_num) hm hk', Nat.cast_le,
    minEpsEntropyCover_le_iff hex]

/-- For an admissible semimetric, `0 < ε`, and `0 < k`, `log₂ k ≤ epsEntropy μ ρ ε` holds if and
only if every `ε`-entropy cover has at least `k` cells. -/
theorem logb_le_epsEntropy_iff {μ : Measure X} {ρ : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ρ) {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    Real.logb 2 k ≤ epsEntropy μ ρ ε ↔ ∀ m : ℕ, IsEpsEntropyCover μ ρ ε m → k ≤ m := by
  have hex := hadm.exists_isEpsEntropyCover hε
  have hm : 0 < (minEpsEntropyCover μ ρ ε : ℝ) := Nat.cast_pos.mpr (minEpsEntropyCover_pos hex)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [epsEntropy_def, Real.logb_le_logb (by norm_num) hk' hm, Nat.cast_le]
  exact ⟨fun h m hmCov ↦ h.trans (minEpsEntropyCover_le hmCov),
    fun h ↦ h _ (isEpsEntropyCover_minEpsEntropyCover hex)⟩

/-- If `0 < epsEntropy μ ρ ε`, then `minEpsEntropyCover μ ρ ε` is at least `2`. -/
theorem two_le_minEpsEntropyCover_of_epsEntropy_pos {μ : Measure X} {ρ : X → X → ℝ} {ε : ℝ}
    (hpos : 0 < epsEntropy μ ρ ε) : 2 ≤ minEpsEntropyCover μ ρ ε := by
  rw [epsEntropy_def] at hpos
  generalize minEpsEntropyCover μ ρ ε = n at hpos
  rcases n with _ | _ | n; · simp at hpos
  · simp at hpos
  · omega

/-- On a probability space, for `1 < ε` the entire space is absorbed into the exceptional set
`X₀ = univ`, giving `epsEntropy μ ρ ε = 0`. -/
theorem epsEntropy_eq_zero_of_one_lt (μ : Measure X) [IsProbabilityMeasure μ]
    (ρ : X → X → ℝ) {ε : ℝ} (hε : 1 < ε) : epsEntropy μ ρ ε = 0 := by
  have hcov : IsEpsEntropyCover μ ρ ε 1 := by
    refine ⟨Nat.one_pos, Set.univ, fun _ ↦ ∅, MeasurableSet.univ, fun _ ↦ MeasurableSet.empty,
      by simp, ?_, fun _ ↦ by simpa using ENNReal.ofReal_pos.mpr (zero_lt_one.trans hε)⟩
    rw [measure_univ, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hε)).mpr hε
  have heq : minEpsEntropyCover μ ρ ε = 1 :=
    Nat.le_antisymm (minEpsEntropyCover_le hcov) (minEpsEntropyCover_pos ⟨1, hcov⟩)
  simp [epsEntropy_def, heq]

/-- Antitonicity of `epsEntropy` in `ε` for an admissible semimetric on `(0, ∞)`. -/
theorem epsEntropy_anti {μ : Measure X} {ρ : X → X → ℝ}
    (hadm : IsAdmissibleSemimetric μ ρ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    epsEntropy μ ρ ε₂ ≤ epsEntropy μ ρ ε₁ := by
  have hex₁ := hadm.exists_isEpsEntropyCover hε₁
  have hex₂ := hadm.exists_isEpsEntropyCover (hε₁.trans_le hε)
  have hcov₂ := (isEpsEntropyCover_minEpsEntropyCover hex₁).mono_eps hε
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (minEpsEntropyCover_pos hex₂)) (Nat.cast_le.mpr (minEpsEntropyCover_le hcov₂))

private lemma isEpsEntropyCover_of_pullback {Y : Type*} [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y} (he : MeasurePreserving e μ ν)
    (ρ : Y → Y → ℝ) {ε : ℝ} {k : ℕ} (h : IsEpsEntropyCover μ (fun x y ↦ ρ (e x) (e y)) ε k) :
    IsEpsEntropyCover ν ρ ε k := by
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμ, hdiam⟩ := h
  refine ⟨hk, e.symm ⁻¹' X₀, fun i ↦ e.symm ⁻¹' P i, e.symm.measurable hX₀,
    fun i ↦ e.symm.measurable (hP i), ?_, he.symm.measure_preimage hX₀.nullMeasurableSet ▸ hμ, ?_⟩
  · rw [← Set.preimage_iUnion, ← Set.preimage_union, huniv, Set.preimage_univ]
  · intro i; dsimp only; rw [← e.image_eq_preimage_symm (P i), ← semimetricDiam_comp]; exact hdiam i

/-- Measure-preserving measurable equivalences preserve `IsEpsEntropyCover` under semimetric
pullback. -/
theorem isEpsEntropyCover_pullback_iff {Y : Type*} [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) (ρ : Y → Y → ℝ) (ε : ℝ) (k : ℕ) :
    IsEpsEntropyCover μ (fun x y ↦ ρ (e x) (e y)) ε k ↔ IsEpsEntropyCover ν ρ ε k := by
  refine ⟨isEpsEntropyCover_of_pullback e he ρ, fun h ↦ ?_⟩
  have h' : IsEpsEntropyCover ν
      (fun x y ↦ (fun u v ↦ ρ (e u) (e v)) (e.symm x) (e.symm y)) ε k := by
    simpa [e.apply_symm_apply] using h
  exact isEpsEntropyCover_of_pullback e.symm he.symm (fun u v ↦ ρ (e u) (e v)) h'

/-- Invariance of `epsEntropy` under pullback along a measure-preserving `MeasurableEquiv`. -/
theorem epsEntropy_pullback_eq {Y : Type*} [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    (he : MeasurePreserving e μ ν) (ρ : Y → Y → ℝ) (ε : ℝ) :
    epsEntropy μ (fun x y ↦ ρ (e x) (e y)) ε = epsEntropy ν ρ ε := by
  have hiff := isEpsEntropyCover_pullback_iff e he ρ ε
  have hmin : minEpsEntropyCover μ (fun x y ↦ ρ (e x) (e y)) ε = minEpsEntropyCover ν ρ ε := by
    by_cases hex : ∃ k : ℕ, IsEpsEntropyCover ν ρ ε k
    · obtain ⟨k₀, hk₀⟩ := hex
      have hex' : ∃ k : ℕ, IsEpsEntropyCover μ (fun x y ↦ ρ (e x) (e y)) ε k :=
        ⟨k₀, (hiff k₀).mpr hk₀⟩
      exact le_antisymm
        (minEpsEntropyCover_le ((hiff _).mpr (isEpsEntropyCover_minEpsEntropyCover ⟨k₀, hk₀⟩)))
        (minEpsEntropyCover_le ((hiff _).mp (isEpsEntropyCover_minEpsEntropyCover hex')))
    · have hex' : ¬ ∃ k : ℕ, IsEpsEntropyCover μ (fun x y ↦ ρ (e x) (e y)) ε k :=
        fun ⟨k, hk⟩ ↦ hex ⟨k, (hiff k).mp hk⟩
      classical
      simp only [minEpsEntropyCover_def, hex, hex', ↓reduceDIte]
  simp [epsEntropy_def, hmin]

/-- Invariance of `epsEntropy` under translation of the semimetric by an element of a
measure-preserving group action. -/
theorem epsEntropy_comp_smul_eq {G : Type*} [Group G] [MulAction G X]
    [MeasurableConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    (ρ : X → X → ℝ) (g : G) (ε : ℝ) :
    epsEntropy μ (fun x y ↦ ρ (g • x) (g • y)) ε = epsEntropy μ ρ ε :=
  epsEntropy_pullback_eq (MeasurableEquiv.smul g) (measurePreserving_smul g μ) ρ ε

/-- Cover-level perturbation principle: if `ρ₁ x y ≤ c * ρ₂ x y + δ₁` on a measurable set `S`
whose complement has measure at most `δ₀`, then any `ε`-cover for `ρ₂` yields an `ε'`-cover of the
same size for `ρ₁` whenever `c * ε + δ₁ ≤ ε'` and `ε + δ₀ ≤ ε'`. -/
theorem IsEpsEntropyCover.of_perturbation {μ : Measure X} {ρ₁ ρ₂ : X → X → ℝ} {S : Set X}
    (hS : MeasurableSet S) {δ₀ c δ₁ ε ε' : ℝ} (hδ₀ : 0 ≤ δ₀) (hc : 0 < c) (hδ₁ : 0 ≤ δ₁)
    (hμS : μ Sᶜ ≤ ENNReal.ofReal δ₀)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ρ₁ x y ≤ c * ρ₂ x y + δ₁)
    (hcε : c * ε + δ₁ ≤ ε') (hεδ : ε + δ₀ ≤ ε') {k : ℕ}
    (hcov : IsEpsEntropyCover μ ρ₂ ε k) :
    IsEpsEntropyCover μ ρ₁ ε' k := by
  have hε : 0 < ε := hcov.eps_pos
  have hε' : 0 < ε' := (add_pos_of_pos_of_nonneg (mul_pos hc hε) hδ₁).trans_le hcε
  obtain ⟨hk, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := hcov
  refine ⟨hk, X₀ ∪ Sᶜ, fun i ↦ P i ∩ S, hX₀.union hS.compl, fun i ↦ (hP i).inter hS, ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hxS : x ∈ S
    · rcases (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ i, P i) with hx₀ | hxP
      · exact Or.inl (Or.inl hx₀)
      · rcases Set.mem_iUnion.mp hxP with ⟨i, hxi⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hxi, hxS⟩)
    · exact Or.inl (Or.inr hxS)
  · have hS_fin : μ Sᶜ ≠ ⊤ := (hμS.trans_lt ENNReal.ofReal_lt_top).ne
    calc μ (X₀ ∪ Sᶜ) ≤ μ X₀ + μ Sᶜ := measure_union_le X₀ Sᶜ
      _ < ENNReal.ofReal ε + ENNReal.ofReal δ₀ := ENNReal.add_lt_add_of_lt_of_le hS_fin hμX₀ hμS
      _ = ENNReal.ofReal (ε + δ₀) := (ENNReal.ofReal_add hε.le hδ₀).symm
      _ ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal hεδ
  · intro i
    have hlt := hdiam i
    have hne : semimetricDiam ρ₂ (P i) ≠ ⊤ := (hlt.trans_le le_top).ne
    let d : ℝ := (semimetricDiam ρ₂ (P i)).toReal
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdeq : ENNReal.ofReal d = semimetricDiam ρ₂ (P i) := ENNReal.ofReal_toReal hne
    have hdlt : d < ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp (hdeq.symm ▸ hlt)
    refine semimetricDiam_lt_ofReal_of_forall_le (δ := c * d + δ₁) hε'
      (by linarith [mul_lt_mul_of_pos_left hdlt hc]) ?_
    rintro x ⟨hxP, hxS⟩ y ⟨hyP, hyS⟩
    have hxy : ENNReal.ofReal (ρ₂ x y) ≤ ENNReal.ofReal d := hdeq ▸ ofReal_le_semimetricDiam hxP hyP
    have hxy' : ρ₂ x y ≤ d := by
      rcases le_or_gt (ρ₂ x y) 0 with hle | _
      · exact hle.trans hd0
      · exact (ENNReal.ofReal_le_ofReal_iff hd0).mp hxy
    linarith [hbound x hxS y hyS, mul_le_mul_of_nonneg_left hxy' hc.le]

/-- Perturbation bound for `epsEntropy`: if `ρ₁ ≤ c * ρ₂ + δ₁` on a measurable set `S` with
`μ Sᶜ ≤ ENNReal.ofReal δ₀`, then `epsEntropy μ ρ₁ ε' ≤ epsEntropy μ ρ₂ ε` for `c * ε + δ₁ ≤ ε'` and
`ε + δ₀ ≤ ε'`. -/
theorem epsEntropy_le_of_perturbation {μ : Measure X} {ρ₁ ρ₂ : X → X → ℝ}
    (hadm₁ : IsAdmissibleSemimetric μ ρ₁) (hadm₂ : IsAdmissibleSemimetric μ ρ₂)
    {S : Set X} (hS : MeasurableSet S) {δ₀ c δ₁ ε ε' : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hc : 0 < c) (hδ₁ : 0 ≤ δ₁) (hε : 0 < ε)
    (hμS : μ Sᶜ ≤ ENNReal.ofReal δ₀)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, ρ₁ x y ≤ c * ρ₂ x y + δ₁)
    (hcε : c * ε + δ₁ ≤ ε') (hεδ : ε + δ₀ ≤ ε') :
    epsEntropy μ ρ₁ ε' ≤ epsEntropy μ ρ₂ ε := by
  have hε' : 0 < ε' := (add_pos_of_pos_of_nonneg (mul_pos hc hε) hδ₁).trans_le hcε
  have hex₂ := hadm₂.exists_isEpsEntropyCover hε
  exact (epsEntropy_le_logb_iff hadm₁ hε' (minEpsEntropyCover_pos hex₂)).mpr
    ((isEpsEntropyCover_minEpsEntropyCover hex₂).of_perturbation hS hδ₀ hc hδ₁ hμS hbound hcε hεδ)

end EpsEntropy

/-! ### Cut semimetrics and canonical standard Borel metric -/

section CutAndStdBorel

/-- The `{0, 1}`-valued cut semimetric associated with a partition map `ξ : X → α`, equal to `0` on
pairs in the same fiber of `ξ` and `1` otherwise. -/
noncomputable def cutSemimetric {X α : Type*} (ξ : X → α) (x y : X) : ℝ :=
  by classical exact if ξ x = ξ y then 0 else 1

theorem cutSemimetric_def {X α : Type*} (ξ : X → α) (x y : X) :
    cutSemimetric ξ x y = (by classical exact if ξ x = ξ y then 0 else 1) := by rfl

@[simp, grind =] theorem cutSemimetric_self {X α : Type*} (ξ : X → α) (x : X) :
    cutSemimetric ξ x x = 0 := by classical simp [cutSemimetric_def]

theorem cutSemimetric_symm {X α : Type*} (ξ : X → α) (x y : X) :
    cutSemimetric ξ x y = cutSemimetric ξ y x := by classical simp [cutSemimetric_def, eq_comm]

theorem cutSemimetric_nonneg {X α : Type*} (ξ : X → α) (x y : X) : 0 ≤ cutSemimetric ξ x y := by
  classical rw [cutSemimetric_def]; split_ifs <;> norm_num

theorem cutSemimetric_le_one {X α : Type*} (ξ : X → α) (x y : X) : cutSemimetric ξ x y ≤ 1 := by
  classical rw [cutSemimetric_def]; split_ifs <;> norm_num

@[simp, grind =] theorem cutSemimetric_eq_zero_iff {X α : Type*} {ξ : X → α} {x y : X} :
    cutSemimetric ξ x y = 0 ↔ ξ x = ξ y := by
  classical rw [cutSemimetric_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem cutSemimetric_eq_one_iff {X α : Type*} {ξ : X → α} {x y : X} :
    cutSemimetric ξ x y = 1 ↔ ξ x ≠ ξ y := by
  classical rw [cutSemimetric_def]; split_ifs with h <;> simp [h]

/-- Triangle inequality for `cutSemimetric`. -/
theorem cutSemimetric_triangle {X α : Type*} (ξ : X → α) (x y z : X) :
    cutSemimetric ξ x z ≤ cutSemimetric ξ x y + cutSemimetric ξ y z := by
  by_cases hxz : ξ x = ξ z
  · rw [cutSemimetric_eq_zero_iff.mpr hxz]
    exact add_nonneg (cutSemimetric_nonneg ξ x y) (cutSemimetric_nonneg ξ y z)
  · have hne : ξ x ≠ ξ y ∨ ξ y ≠ ξ z := by
      by_contra h; push Not at h; exact hxz (h.1.trans h.2)
    rw [cutSemimetric_eq_one_iff.mpr hxz]
    rcases hne with hxy | hyz
    · linarith [cutSemimetric_eq_one_iff.mpr hxy, cutSemimetric_nonneg ξ y z]
    · linarith [cutSemimetric_eq_one_iff.mpr hyz, cutSemimetric_nonneg ξ x y]

/-- If `α` has measurable diagonal and `ξ : X → α` is measurable, `cutSemimetric ξ` is a measurable
semimetric. -/
theorem isMeasurableSemimetric_cutSemimetric {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] [MeasurableEq α] {ξ : X → α} (hξ : Measurable ξ) :
    IsMeasurableSemimetric (cutSemimetric ξ) := by
  refine ⟨cutSemimetric_nonneg ξ, cutSemimetric_self ξ, cutSemimetric_symm ξ,
    cutSemimetric_triangle ξ, ?_⟩
  have hD : MeasurableSet {p : X × X | ξ p.1 = ξ p.2} :=
    measurableSet_eq_fun (hξ.comp measurable_fst) (hξ.comp measurable_snd)
  have heq : Function.uncurry (cutSemimetric ξ) =
      ({p : X × X | ξ p.1 = ξ p.2}ᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
    classical ext ⟨x, y⟩; simp [Function.uncurry, cutSemimetric_def, Set.indicator]
  exact heq ▸ measurable_const.indicator hD.compl

/-- On a finite measure space, `cutSemimetric ξ` is summable for any measurable `ξ : X → α` into a
space with measurable diagonal. -/
theorem isSummableSemimetric_cutSemimetric {X α : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [MeasurableSpace α] [MeasurableEq α]
    {ξ : X → α} (hξ : Measurable ξ) :
    IsSummableSemimetric μ (cutSemimetric ξ) :=
  (isMeasurableSemimetric_cutSemimetric hξ).isSummableSemimetric_of_le (cutSemimetric_le_one ξ)

/-- For a measurable map `ξ : X → α` into a countable measurable space with measurable singletons,
`cutSemimetric ξ` is admissible on any probability space. -/
theorem isAdmissibleSemimetric_cutSemimetric {X α : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ξ : X → α} (hξ : Measurable ξ) :
    IsAdmissibleSemimetric μ (cutSemimetric ξ) := by
  refine ⟨isMeasurableSemimetric_cutSemimetric hξ, fun ε hε ↦ ?_⟩
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  rcases isEmpty_or_nonempty α with hempty | hne
  · have hXempty : IsEmpty X := Function.isEmpty ξ
    refine ⟨1, Nat.one_pos, ∅, fun _ ↦ ∅, MeasurableSet.empty, fun _ ↦ MeasurableSet.empty,
      by ext x; exact False.elim (hXempty.false x), by simpa using hε', fun _ ↦ by simpa using hε'⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat α
    let C : ℕ → Set X := fun n ↦ ξ ⁻¹' {f n}
    have hC : ∀ n, MeasurableSet (C n) := fun n ↦ hξ (measurableSet_singleton (f n))
    let T : ℕ → Set X := fun N ↦ (⋃ n < N, C n)ᶜ
    have hT_meas : ∀ N, MeasurableSet (T N) := fun N ↦
      (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hC n).compl
    have hT_anti : Antitone T := fun m n hmn ↦ Set.compl_subset_compl.mpr fun x hx ↦ by
      rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
      exact Set.mem_iUnion₂.mpr ⟨i, lt_of_lt_of_le hi hmn, hxi⟩
    have hT_inter : (⋂ N : ℕ, T N) = ∅ := by
      ext x
      simp only [T, Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_empty_iff_false,
        iff_false, not_forall, Classical.not_not]
      obtain ⟨n, hn⟩ := hf (ξ x)
      exact ⟨n + 1, n, Nat.lt_succ_self n, hn.symm⟩
    have hT_tendsto : Tendsto (fun N ↦ μ (T N)) atTop (nhds 0) := by
      rw [← measure_empty (μ := μ), ← hT_inter]
      exact tendsto_measure_iInter_atTop (fun N ↦ (hT_meas N).nullMeasurableSet) hT_anti
        ⟨0, measure_ne_top μ _⟩
    obtain ⟨N, hN⟩ := (hT_tendsto.eventually (gt_mem_nhds hε')).exists
    let k : ℕ := max N 1
    refine ⟨k, lt_of_lt_of_le Nat.one_pos (le_max_right N 1), T k, fun i ↦ C i.1,
      hT_meas k, fun i ↦ hC i.1, ?_, (measure_mono (hT_anti (le_max_left N 1))).trans_lt hN, ?_⟩
    · have hU : (⋃ i : Fin k, C i.1) = ⋃ n < k, C n := by
        ext x; simp only [Set.mem_iUnion]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨n, hn, hxn⟩ ↦ ⟨⟨n, hn⟩, hxn⟩⟩
      exact hU ▸ Set.compl_union_self _
    · intro i
      refine semimetricDiam_lt_ofReal_of_forall_le hε hε fun x hx y hy ↦ ?_
      simp [cutSemimetric_eq_zero_iff.mpr (hx.trans hy.symm)]

/-- The canonical `[0, 1]`-valued measurable metric on a standard Borel space `X`, obtained by
pulling back the truncated Euclidean distance along `MeasureTheory.embeddingReal X`. -/
noncomputable def stdBorelMetric (X : Type*) [MeasurableSpace X] [StandardBorelSpace X]
    (x y : X) : ℝ :=
  min |embeddingReal X x - embeddingReal X y| 1

theorem stdBorelMetric_def (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (x y : X) :
    stdBorelMetric X x y = min |embeddingReal X x - embeddingReal X y| 1 := by rfl

/-- Nonnegativity of `stdBorelMetric`. -/
theorem stdBorelMetric_nonneg (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (x y : X) :
    0 ≤ stdBorelMetric X x y := le_min (abs_nonneg _) zero_le_one

/-- Upper bound `stdBorelMetric X x y ≤ 1`. -/
theorem stdBorelMetric_le_one (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (x y : X) :
    stdBorelMetric X x y ≤ 1 := min_le_right _ _

@[simp, grind =] theorem stdBorelMetric_self (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] (x : X) : stdBorelMetric X x x = 0 := by simp [stdBorelMetric_def]

theorem stdBorelMetric_symm (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (x y : X) :
    stdBorelMetric X x y = stdBorelMetric X y x := by simp [stdBorelMetric_def, abs_sub_comm]

@[simp, grind =] theorem stdBorelMetric_eq_zero_iff {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {x y : X} : stdBorelMetric X x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ stdBorelMetric_self X x⟩
  rw [stdBorelMetric_def] at h
  have habs : |embeddingReal X x - embeddingReal X y| = 0 := by
    rcases min_cases |embeddingReal X x - embeddingReal X y| 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact le_antisymm (hmin ▸ h.le) (abs_nonneg _)
    · linarith
  exact (measurableEmbedding_embeddingReal X).injective (sub_eq_zero.mp (abs_eq_zero.mp habs))

@[simp, grind =] theorem stdBorelMetric_pos_iff {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {x y : X} : 0 < stdBorelMetric X x y ↔ x ≠ y := by
  rw [lt_iff_le_and_ne, and_iff_right (stdBorelMetric_nonneg X x y), ne_comm, Ne,
    stdBorelMetric_eq_zero_iff]

/-- The canonical metric `stdBorelMetric X` on a standard Borel space is a measurable semimetric. -/
theorem isMeasurableSemimetric_stdBorelMetric (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] : IsMeasurableSemimetric (stdBorelMetric X) := by
  have hreal : IsMeasurableSemimetric (fun a b : ℝ ↦ |a - b|) := by
    refine ⟨fun a b ↦ abs_nonneg _, fun a ↦ by simp, fun a b ↦ abs_sub_comm a b,
      fun a b c ↦ abs_sub_le a b c, ?_⟩
    change Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
    exact continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)
  exact (hreal.comp (measurable_embeddingReal X)).min_const zero_le_one

/-- On a standard Borel probability space, `stdBorelMetric X` is summable. -/
theorem isSummableSemimetric_stdBorelMetric {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsSummableSemimetric μ (stdBorelMetric X) :=
  (isMeasurableSemimetric_stdBorelMetric X).isSummableSemimetric_of_le (stdBorelMetric_le_one X)

/-- On a standard Borel probability space, `stdBorelMetric X` is an admissible semimetric. -/
theorem isAdmissibleSemimetric_stdBorelMetric {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsAdmissibleSemimetric μ (stdBorelMetric X) := by
  refine ⟨isMeasurableSemimetric_stdBorelMetric X, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let ξ : X → ℤ := fun x ↦ ⌊embeddingReal X x / δ⌋
  have hξ : Measurable ξ := Int.measurable_floor.comp ((measurable_embeddingReal X).div_const δ)
  obtain ⟨k, hk, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ :=
    (isAdmissibleSemimetric_cutSemimetric μ hξ).exists_isEpsEntropyCover (lt_min hε zero_lt_one)
  refine ⟨k, hk, X₀, P, hX₀, hP, huniv,
    hμX₀.trans_le (ENNReal.ofReal_le_ofReal (min_le_left ε 1)), fun i ↦ ?_⟩
  refine semimetricDiam_lt_ofReal_of_forall_le hε (half_lt_self hε) fun x hx y hy ↦ ?_
  have hcut_lt : cutSemimetric ξ x y < 1 :=
    (lt_of_semimetricDiam_lt_ofReal (hdiam i) hx hy).trans_le (min_le_right ε 1)
  have hξ_eq : ξ x = ξ y := by
    by_contra hne
    exact lt_irrefl 1 (cutSemimetric_eq_one_iff.mpr hne ▸ hcut_lt)
  have hx_lo : (ξ x : ℝ) ≤ embeddingReal X x / δ := Int.floor_le _
  have hx_hi : embeddingReal X x / δ < (ξ x : ℝ) + 1 := Int.lt_floor_add_one _
  have hy_lo : (ξ x : ℝ) ≤ embeddingReal X y / δ := hξ_eq ▸ Int.floor_le _
  have hy_hi : embeddingReal X y / δ < (ξ x : ℝ) + 1 := hξ_eq ▸ Int.lt_floor_add_one _
  have hdiv_abs : |embeddingReal X x / δ - embeddingReal X y / δ| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : embeddingReal X x - embeddingReal X y =
      (embeddingReal X x / δ - embeddingReal X y / δ) * δ := by field_simp [hδ.ne']
  have hreal_abs : |embeddingReal X x - embeddingReal X y| ≤ δ := by
    rw [heq, abs_mul, abs_of_pos hδ]
    linarith [mul_le_mul_of_nonneg_right hdiv_abs hδ.le]
  exact (min_le_left _ _).trans hreal_abs

end CutAndStdBorel

/-! ### Full-measure upgrade and Petrov–Zatitskiy averaging bounds -/

section AveragingLemmas

/-- Any admissible semimetric on `(X, μ)` covers `X` up to a measure-zero set by countably many
measurable cells of positive `μ`-measure and diameter strictly less than `η`. -/
private lemma exists_countable_pos_cover_of_admissible {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ρ : X → X → ℝ} (hρ : IsAdmissibleSemimetric μ ρ) {η : ℝ} (hη : 0 < η) :
    ∃ V : Set X, MeasurableSet V ∧ μ Vᶜ = 0 ∧
      ∀ y ∈ V, ∃ C : Set X, MeasurableSet C ∧ y ∈ C ∧ 0 < μ C ∧
        semimetricDiam ρ C < ENNReal.ofReal η := by
  obtain ⟨k, hk_cov⟩ := Classical.axiomOfChoice fun j : ℕ ↦
    hρ.exists_isEpsEntropyCover (lt_min hη (one_div_pos.mpr (Nat.cast_add_one_pos j)))
  obtain ⟨X₀, hpack⟩ := Classical.axiomOfChoice fun j : ℕ ↦ (hk_cov j).2
  obtain ⟨P, hP_spec⟩ := Classical.axiomOfChoice hpack
  let U : Set X := ⋃ (j : ℕ) (i : Fin (k j)), P j i
  have hU_compl_zero : μ Uᶜ = 0 := by
    have hle_j : ∀ j : ℕ, μ Uᶜ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := fun j ↦ by
      have hsub : Uᶜ ⊆ X₀ j := fun x hxU ↦
        ((hP_spec j).2.2.1 ▸ Set.mem_univ x : x ∈ X₀ j ∪ ⋃ i, P j i).resolve_right fun hxP ↦ by
          rcases Set.mem_iUnion.mp hxP with ⟨i, hxi⟩
          exact hxU (Set.mem_iUnion₂.mpr ⟨j, i, hxi⟩)
      exact (measure_mono hsub).trans
        (((hP_spec j).2.2.2.1).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    have htend : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_antisymm (ge_of_tendsto' htend hle_j) zero_le
  let V : Set X := ⋃ (j : ℕ) (i : Fin (k j)) (_ : 0 < μ (P j i)), P j i
  have hV_meas : MeasurableSet V :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ (hP_spec j).2.1 i
  have hV_compl_zero : μ Vᶜ = 0 := by
    have hsub : Vᶜ ⊆ Uᶜ ∪ ⋃ (j : ℕ) (i : Fin (k j)) (_ : μ (P j i) = 0), P j i := fun x hxV ↦ by
      by_cases hxU : x ∈ U
      · rcases Set.mem_iUnion₂.mp hxU with ⟨j, i, hxji⟩
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨j, i, Set.mem_iUnion.mpr ⟨?_, hxji⟩⟩)
        by_contra hne0
        exact hxV (Set.mem_iUnion₂.mpr ⟨j, i, Set.mem_iUnion.mpr ⟨pos_iff_ne_zero.mpr hne0, hxji⟩⟩)
      · exact Or.inl hxU
    have hnull : μ (⋃ (j : ℕ) (i : Fin (k j)) (_ : μ (P j i) = 0), P j i) = 0 :=
      measure_iUnion_null fun j ↦ measure_iUnion_null fun i ↦ measure_iUnion_null fun h0 ↦ h0
    exact measure_mono_null hsub (measure_union_null hU_compl_zero hnull)
  refine ⟨V, hV_meas, hV_compl_zero, fun y hy ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨j, i, hy'⟩
  rcases Set.mem_iUnion.mp hy' with ⟨hpos, hyP⟩
  exact ⟨P j i, (hP_spec j).2.1 i, hyP, hpos,
    ((hP_spec j).2.2.2.2 i).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

/-- If an admissible semimetric `ρ` on a probability space `(X, μ)` satisfies `ρ x y ≤ C` for
`(μ.prod μ)`-almost every `(x, y)`, then there exists a measurable set `S` of full measure such that
`ρ x y ≤ C` holds for all `x, y ∈ S`. -/
theorem IsAdmissibleSemimetric.exists_full_measure_forall_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ρ : X → X → ℝ}
    (hρ : IsAdmissibleSemimetric μ ρ) {C : ℝ} (h_ae : ∀ᵐ p ∂(μ.prod μ), ρ p.1 p.2 ≤ C) :
    ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ∀ x ∈ S, ∀ y ∈ S, ρ x y ≤ C := by
  have h_ae₂ : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ρ x y ≤ C := Measure.ae_ae_of_ae_prod h_ae
  let G : Set X := (toMeasurable μ {x : X | ¬ ∀ᵐ y ∂μ, ρ x y ≤ C})ᶜ
  have hG_meas : MeasurableSet G := (measurableSet_toMeasurable μ _).compl
  have hG_compl : μ Gᶜ = 0 := by rw [compl_compl, measure_toMeasurable]; exact ae_iff.mp h_ae₂
  obtain ⟨V, hV_spec⟩ := Classical.axiomOfChoice fun n : ℕ ↦
    exists_countable_pos_cover_of_admissible hρ (one_div_pos.mpr (Nat.cast_add_one_pos n))
  let S : Set X := G ∩ ⋂ n : ℕ, V n
  have hS_meas : MeasurableSet S := hG_meas.inter (MeasurableSet.iInter fun n ↦ (hV_spec n).1)
  have hS_compl : μ Sᶜ = 0 := by
    have hcomp : Sᶜ = Gᶜ ∪ ⋃ n : ℕ, (V n)ᶜ := by simp [S, Set.compl_iInter]
    exact hcomp ▸ measure_union_null hG_compl (measure_iUnion_null fun n ↦ (hV_spec n).2.1)
  refine ⟨S, hS_meas, hS_compl, fun x hx y hy ↦ ?_⟩
  have hxG : ∀ᵐ z ∂μ, ρ x z ≤ C := by
    by_contra hnot; exact hx.1 (subset_toMeasurable μ _ hnot)
  have hle_n : ∀ n : ℕ, ρ x y ≤ C + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨B, _, hyB, hμB, hdiamB⟩ := (hV_spec n).2.2 y (Set.mem_iInter.mp hy.2 n)
    have hex_z : ∃ z ∈ B, ρ x z ≤ C := by
      by_contra hnone
      push Not at hnone
      exact hμB.ne' (measure_mono_null (fun z hz ↦ not_le.mpr (hnone z hz)) (ae_iff.mp hxG))
    obtain ⟨z, hzB, hxz⟩ := hex_z
    linarith [hρ.isMeasurableSemimetric.triangle x z y,
      lt_of_semimetricDiam_lt_ofReal hdiamB hzB hyB]
  by_contra hgt
  push Not at hgt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
  linarith [hle_n n]

/-- Common full-measure upgrade for a finite family of admissible semimetrics bounded almost
everywhere by `C`. -/
private lemma exists_full_measure_forall_fin_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℕ} {ρ : Fin k → X → X → ℝ}
    (hadm : ∀ i, IsAdmissibleSemimetric μ (ρ i)) {C : ℝ}
    (hle : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρ i p.1 p.2 ≤ C) :
    ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ ∀ i : Fin k, ∀ x ∈ S, ∀ y ∈ S, ρ i x y ≤ C := by
  obtain ⟨S, hS⟩ := Classical.axiomOfChoice fun i : Fin k ↦
    (hadm i).exists_full_measure_forall_le (hle i)
  refine ⟨⋂ i : Fin k, S i, MeasurableSet.iInter fun i ↦ (hS i).1, ?_, fun i x hx y hy ↦
    (hS i).2.2 x (Set.mem_iInter.mp hx i) y (Set.mem_iInter.mp hy i)⟩
  rw [Set.compl_iInter]
  exact measure_iUnion_null fun i ↦ (hS i).2.1

/-- Product-cover construction for the uniform average of `k` semimetrics given opaque cover sizes
`m : Fin k → ℕ`. -/
private lemma exists_isEpsEntropyCover_fin_avg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : ℕ} (hk : 0 < k) {ρ : Fin k → X → X → ℝ} {ε : ℝ} (hε : 0 < ε) {m : Fin k → ℕ}
    (hm : ∀ i, IsEpsEntropyCover μ (ρ i) (ε / k) (m i)) :
    ∃ M : ℕ, IsEpsEntropyCover μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) ε M := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨X₀, hpack⟩ := Classical.axiomOfChoice fun i : Fin k ↦ (hm i).2
  obtain ⟨P, hP_spec⟩ := Classical.axiomOfChoice hpack
  let ev := Fintype.equivFin (∀ i : Fin k, Fin (m i))
  have hcard_pos : 0 < Fintype.card (∀ i : Fin k, Fin (m i)) := by
    have : Nonempty (∀ i : Fin k, Fin (m i)) := ⟨fun i ↦ ⟨0, (hm i).pos⟩⟩
    exact Fintype.card_pos
  refine ⟨Fintype.card (∀ i : Fin k, Fin (m i)), hcard_pos, ⋃ i : Fin k, X₀ i,
    fun c ↦ ⋂ i : Fin k, P i (ev.symm c i),
    MeasurableSet.iUnion fun i ↦ (hP_spec i).1,
    fun c ↦ MeasurableSet.iInter fun i ↦ (hP_spec i).2.1 (ev.symm c i), ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx0 : x ∈ ⋃ i : Fin k, X₀ i
    · exact Or.inl hx0
    · obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun i : Fin k ↦
        Set.mem_iUnion.mp (((hP_spec i).2.2.1 ▸ Set.mem_univ x : x ∈ X₀ i ∪ ⋃ a, P i a).resolve_left
          fun hxi ↦ hx0 (Set.mem_iUnion.mpr ⟨i, hxi⟩))
      exact Or.inr (Set.mem_iUnion.mpr ⟨ev f,
        by simpa [ev.symm_apply_apply] using Set.mem_iInter.mpr hf⟩)
  · have hμ_i : ∀ i : Fin k, μ (X₀ i) < ENNReal.ofReal (ε / k) := fun i ↦ (hP_spec i).2.2.2.1
    have hfin_sum : (∑ i : Fin k, μ (X₀ i)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ ((hμ_i i).trans_le le_top).ne
    have hfin_rhs : (∑ _i : Fin k, ENNReal.ofReal (ε / k)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
    have hsum_lt : (∑ i : Fin k, μ (X₀ i)) < ∑ _i : Fin k, ENNReal.ofReal (ε / k) := by
      rw [← ENNReal.toReal_lt_toReal hfin_sum hfin_rhs,
        ENNReal.toReal_sum (fun i _ ↦ ((hμ_i i).trans_le le_top).ne),
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
      exact Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i _ ↦
        (ENNReal.toReal_lt_toReal ((hμ_i i).trans_le le_top).ne ENNReal.ofReal_ne_top).mpr (hμ_i i)
    calc μ (⋃ i : Fin k, X₀ i) ≤ ∑ i : Fin k, μ (X₀ i) := measure_iUnion_fintype_le μ X₀
      _ < ∑ _i : Fin k, ENNReal.ofReal (ε / k) := hsum_lt
      _ = k * ENNReal.ofReal (ε / k) := by simp
      _ = ENNReal.ofReal (k * (ε / k)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ ε hk_pos.ne']
  · intro c
    let f := ev.symm c
    have hdiam_i : ∀ i : Fin k, semimetricDiam (ρ i) (P i (f i)) < ENNReal.ofReal ε := fun i ↦
      ((hP_spec i).2.2.2.2 (f i)).trans_le
        (ENNReal.ofReal_le_ofReal (div_le_self hε.le (by exact_mod_cast hk)))
    have hd_lt : ∀ i : Fin k, (semimetricDiam (ρ i) (P i (f i))).toReal < ε := fun i ↦
      (ENNReal.ofReal_lt_ofReal_iff hε).mp
        ((ENNReal.ofReal_toReal ((hdiam_i i).trans_le le_top).ne).symm ▸ hdiam_i i)
    have hsum : (∑ i : Fin k, (semimetricDiam (ρ i) (P i (f i))).toReal) < (k : ℝ) * ε := by
      simpa using Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        fun i _ ↦ hd_lt i
    have hbound_lt : (k : ℝ)⁻¹ * (∑ i : Fin k, (semimetricDiam (ρ i) (P i (f i))).toReal) < ε :=
      (mul_lt_mul_of_pos_left hsum (inv_pos.mpr hk_pos)).trans_eq
        (inv_mul_cancel_left₀ hk_pos.ne' ε)
    refine semimetricDiam_lt_ofReal_of_forall_le hε hbound_lt fun x hx y hy ↦ ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hk_pos.le)
    have hne : semimetricDiam (ρ i) (P i (f i)) ≠ ⊤ := ((hdiam_i i).trans_le le_top).ne
    refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
    rw [ENNReal.ofReal_toReal hne]
    exact ofReal_le_semimetricDiam (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i)

/-- The uniform average of a finite family of admissible semimetrics is admissible. -/
theorem IsAdmissibleSemimetric.fin_avg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : ℕ} (hk : 0 < k) {ρ : Fin k → X → X → ℝ}
    (hadm : ∀ i, IsAdmissibleSemimetric μ (ρ i)) :
    IsAdmissibleSemimetric μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) := by
  refine ⟨IsMeasurableSemimetric.fin_avg fun i ↦ (hadm i).isMeasurableSemimetric, fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice fun i : Fin k ↦
    (hadm i).exists_isEpsEntropyCover (div_pos hε (Nat.cast_pos.mpr hk))
  exact exists_isEpsEntropyCover_fin_avg hk hε hm

private lemma ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (h : a * b ≤ a * c) : b ≤ c := by
  calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * c) := by gcongr
    _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

private lemma markov_sum_bad_cell_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {k : ℕ} (hk : 0 < k) (ρ : Fin k → X → X → ℝ)
    (hmeas : ∀ i, IsMeasurableSemimetric (ρ i)) {A : Set X} {c : X}
    {r ε : ℝ} (havg : ∀ y ∈ A, (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i c y ≤ ε) :
    ENNReal.ofReal r * (∑ i : Fin k, μ {y ∈ A | r ≤ ρ i c y}) ≤
      ENNReal.ofReal ((k : ℝ) * ε) * μ A := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmarkov_i : ∀ i : Fin k, ENNReal.ofReal r * μ {y ∈ A | r ≤ ρ i c y} ≤
      ∫⁻ y in A, ENNReal.ofReal (ρ i c y) ∂μ := fun i ↦ by
    have hf : Measurable (fun y ↦ ENNReal.ofReal (ρ i c y)) :=
      ((hmeas i).measurable_right c).ennreal_ofReal
    have hm := mul_meas_ge_le_lintegral (μ := μ.restrict A) hf (ENNReal.ofReal r)
    have hset : (μ.restrict A) {y | ENNReal.ofReal r ≤ ENNReal.ofReal (ρ i c y)} =
        μ {y ∈ A | r ≤ ρ i c y} := by
      have hset_m : MeasurableSet {y : X | ENNReal.ofReal r ≤ ENNReal.ofReal (ρ i c y)} :=
        hf measurableSet_Ici
      rw [Measure.restrict_apply hset_m]; congr 1; ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₂, (ENNReal.ofReal_le_ofReal_iff ((hmeas i).nonneg c y)).mp h₁⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨ENNReal.ofReal_le_ofReal h₂, h₁⟩⟩
    rwa [hset] at hm
  calc ENNReal.ofReal r * ∑ i : Fin k, μ {y ∈ A | r ≤ ρ i c y}
    _ = ∑ i : Fin k, ENNReal.ofReal r * μ {y ∈ A | r ≤ ρ i c y} := Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin k, ∫⁻ y in A, ENNReal.ofReal (ρ i c y) ∂μ :=
      Finset.sum_le_sum fun i _ ↦ hmarkov_i i
    _ = ∫⁻ y in A, (∑ i : Fin k, ENNReal.ofReal (ρ i c y)) ∂μ :=
      (lintegral_finsetSum _ fun i _ ↦ ((hmeas i).measurable_right c).ennreal_ofReal).symm
    _ ≤ ∫⁻ _y in A, ENNReal.ofReal ((k : ℝ) * ε) ∂μ := by
      refine setLIntegral_mono measurable_const fun y hyA ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hmeas i).nonneg c y]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle := mul_le_mul_of_nonneg_left (havg y hyA) hk_pos.le
      rwa [mul_inv_cancel_left₀ hk_pos.ne'] at hle
    _ = ENNReal.ofReal ((k : ℝ) * ε) * μ A := by simp

/-- Cover-level core of Petrov–Zatitskiy Lemma 6 with an opaque cover size `N : ℕ`. -/
private lemma exists_fin_isEpsEntropyCover_of_avg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {k N : ℕ} (hk : 0 < k)
    (ρ : Fin k → X → X → ℝ) (hadm : ∀ i, IsAdmissibleSemimetric μ (ρ i))
    {S : Set X} (hS_meas : MeasurableSet S) (hS_compl : μ Sᶜ = 0)
    (hS_le : ∀ i : Fin k, ∀ x ∈ S, ∀ y ∈ S, ρ i x y ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcov : IsEpsEntropyCover μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) ε N) :
    ∃ m : Fin k, IsEpsEntropyCover μ (ρ m) (2 * Real.sqrt ε) N := by
  classical
  obtain ⟨hN_pos, X₀, P, hX₀, hP, _, hP_disj, huniv, hμX₀, hdiam⟩ :=
    exists_disjoint_isEpsEntropyCover hcov
  let X₀' : Set X := X₀ ∪ Sᶜ
  let Q : Fin N → Set X := fun j ↦ P j ∩ S
  have hQ_meas : ∀ j, MeasurableSet (Q j) := fun j ↦ (hP j).inter hS_meas
  have hQ_disj : Pairwise (Disjoint on Q) := fun i j hij ↦
    (hP_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hμX₀' : μ X₀' < ENNReal.ofReal ε :=
    (measure_union_le X₀ Sᶜ).trans_lt (by simpa [hS_compl] using hμX₀)
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε0
  have hs_lt_one : s < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hε0.le hε1
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε0.le
  let r : ℝ := s * (1 + s) / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt_s : r < s := by
    change s * (1 + s) / 2 < s
    linarith [mul_lt_mul_of_pos_left (show 1 + s < 2 by linarith) hs_pos]
  have h2s_pos : 0 < 2 * s := by positivity
  let Bad : Fin k → Fin N → Set X := fun i j ↦
    if hne : (Q j).Nonempty then {y ∈ Q j | r ≤ ρ i hne.some y} else ∅
  let Good : Fin k → Fin N → Set X := fun i j ↦
    if hne : (Q j).Nonempty then {y ∈ Q j | ρ i hne.some y < r} else ∅
  have hBad_meas : ∀ i j, MeasurableSet (Bad i j) := fun i j ↦ by
    dsimp only [Bad]; split_ifs with hne
    · exact (hQ_meas j).inter (((hadm i).isMeasurableSemimetric.measurable_right hne.some)
        measurableSet_Ici)
    · exact MeasurableSet.empty
  have hGood_meas : ∀ i j, MeasurableSet (Good i j) := fun i j ↦ by
    dsimp only [Good]; split_ifs with hne
    · exact (hQ_meas j).inter (((hadm i).isMeasurableSemimetric.measurable_right hne.some)
        measurableSet_Iio)
    · exact MeasurableSet.empty
  have hQ_split : ∀ i j, Q j = Bad i j ∪ Good i j := fun i j ↦ by
    dsimp only [Bad, Good]; split_ifs with hne
    · ext y; simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy ↦ (le_or_gt r (ρ i hne.some y)).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.empty_union]
  have hmarkov_j : ∀ j : Fin N,
      ENNReal.ofReal r * (∑ i : Fin k, μ (Bad i j)) ≤
        ENNReal.ofReal ((k : ℝ) * ε) * μ (Q j) := fun j ↦ by
    dsimp only [Bad]; split_ifs with hne
    · refine markov_sum_bad_cell_le μ hk ρ (fun i ↦ (hadm i).isMeasurableSemimetric)
        fun y hyQ ↦ ?_
      have h1 : ρ ⟨0, hk⟩ hne.some y ≤ 1 := hS_le ⟨0, hk⟩ hne.some hne.some_mem.2 y hyQ.2
      linarith [lt_of_semimetricDiam_lt_ofReal (hdiam j) hne.some_mem.1 hyQ.1]
    · simp
  obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin k ↦ ∑ j : Fin N, μ (Bad i j)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
  have hQ_sum_le : (∑ j : Fin N, μ (Q j)) ≤ 1 :=
    (measure_biUnion_finset (fun i _ j _ hij ↦ hQ_disj hij) (fun j _ ↦ hQ_meas j)).symm.le.trans
      ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
  have hm_bound : (∑ j : Fin N, μ (Bad m j)) ≤ ENNReal.ofReal (ε / r) := by
    have h1 : ((k : ℝ≥0∞) * ENNReal.ofReal r) * (∑ j : Fin N, μ (Bad m j)) ≤
        ENNReal.ofReal ((k : ℝ) * ε) := by
      calc ((k : ℝ≥0∞) * ENNReal.ofReal r) * ∑ j : Fin N, μ (Bad m j)
        _ = ENNReal.ofReal r * ((k : ℝ≥0∞) * ∑ j : Fin N, μ (Bad m j)) := by
          rw [mul_comm (k : ℝ≥0∞), mul_assoc]
        _ = ENNReal.ofReal r * ∑ _i : Fin k, ∑ j : Fin N, μ (Bad m j) := by simp
        _ ≤ ENNReal.ofReal r * ∑ i : Fin k, ∑ j : Fin N, μ (Bad i j) := by
          gcongr ENNReal.ofReal r * ?_; exact Finset.sum_le_sum fun i hi ↦ hm_min i hi
        _ = ∑ j : Fin N, ENNReal.ofReal r * ∑ i : Fin k, μ (Bad i j) := by
          rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ j : Fin N, ENNReal.ofReal ((k : ℝ) * ε) * μ (Q j) :=
          Finset.sum_le_sum fun j _ ↦ hmarkov_j j
        _ = ENNReal.ofReal ((k : ℝ) * ε) * ∑ j : Fin N, μ (Q j) := (Finset.mul_sum _ _ _).symm
        _ ≤ ENNReal.ofReal ((k : ℝ) * ε) * 1 := by gcongr
        _ = ENNReal.ofReal ((k : ℝ) * ε) := mul_one _
    have hrhs : ((k : ℝ≥0∞) * ENNReal.ofReal r) * ENNReal.ofReal (ε / r) =
        ENNReal.ofReal ((k : ℝ) * ε) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) hr_pos.le)]
      congr 1; field_simp [hr_pos.ne']
    have hc_ne0 : (k : ℝ≥0∞) * ENNReal.ofReal r ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hc_netop : (k : ℝ≥0∞) * ENNReal.ofReal r ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
    exact ennreal_le_of_mul_le_mul_left hc_ne0 hc_netop (hrhs.symm ▸ h1)
  refine ⟨m, hN_pos, X₀' ∪ ⋃ j : Fin N, Bad m j, fun j ↦ Good m j,
    (hX₀.union hS_meas.compl).union (MeasurableSet.iUnion fun j ↦ hBad_meas m j),
    fun j ↦ hGood_meas m j, ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hxS : x ∈ S
    · rcases (huniv ▸ Set.mem_univ x : x ∈ X₀ ∪ ⋃ j, P j) with hx0 | hxP
      · exact Or.inl (Or.inl (Or.inl hx0))
      · rcases Set.mem_iUnion.mp hxP with ⟨j, hxj⟩
        have hxQ : x ∈ Q j := ⟨hxj, hxS⟩
        rw [hQ_split m j] at hxQ
        exact hxQ.imp (fun hB ↦ Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩))
          (fun hG ↦ Set.mem_iUnion.mpr ⟨j, hG⟩)
    · exact Or.inl (Or.inl (Or.inr hxS))
  · have hsum_fin : μ (⋃ j : Fin N, Bad m j) ≤ ENNReal.ofReal (ε / r) :=
      (measure_iUnion_fintype_le μ (Bad m)).trans hm_bound
    have hfin_bad : μ (⋃ j : Fin N, Bad m j) ≠ ⊤ := (hsum_fin.trans_lt ENNReal.ofReal_lt_top).ne
    have hnum_lt : ε + ε / r < 2 * s := by
      have hmul : (ε + ε / r) * r < (2 * s) * r := by
        have h1 : (ε + ε / r) * r = s ^ 2 * (1 + r) := by
          rw [← hs_sq]; field_simp [hr_pos.ne']; ring
        have h2 : (2 * s) * r = s ^ 2 * (1 + s) := by dsimp [r]; ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hs_pos)
      exact lt_of_mul_lt_mul_right hmul hr_pos.le
    calc μ (X₀' ∪ ⋃ j : Fin N, Bad m j)
      _ ≤ μ X₀' + μ (⋃ j : Fin N, Bad m j) := measure_union_le _ _
      _ < ENNReal.ofReal ε + ENNReal.ofReal (ε / r) :=
        ENNReal.add_lt_add_of_lt_of_le hfin_bad hμX₀' hsum_fin
      _ = ENNReal.ofReal (ε + ε / r) :=
        (ENNReal.ofReal_add hε0.le (div_nonneg hε0.le hr_pos.le)).symm
      _ < ENNReal.ofReal (2 * s) := (ENNReal.ofReal_lt_ofReal_iff h2s_pos).mpr hnum_lt
  · intro j
    dsimp only [Good]; split_ifs with hne
    · refine semimetricDiam_lt_ofReal_of_forall_le (δ := 2 * r) h2s_pos (by linarith)
        fun u hu v hv ↦ ?_
      linarith [(hadm m).isMeasurableSemimetric.triangle u hne.some v,
        (hadm m).isMeasurableSemimetric.symm u hne.some, hu.2, hv.2]
    · rw [semimetricDiam_empty]
      exact ENNReal.ofReal_pos.mpr h2s_pos

/-- Petrov–Zatitskiy lower averaging bound for `ε`-entropy: if `ρ₀, …, ρ_{k-1}` are admissible
semimetrics on a probability space `(X, μ)` bounded almost everywhere by `1`, then for every
`ε ∈ (0, 1)` at least one `ρ m` has `(2 * √ε)`-entropy bounded above by the `ε`-entropy of their
uniform average. -/
theorem exists_epsEntropy_two_mul_sqrt_le_avg
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (ρ : Fin k → X → X → ℝ)
    (hadm : ∀ i, IsAdmissibleSemimetric μ (ρ i))
    (hle : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρ i p.1 p.2 ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ∃ m : Fin k,
      epsEntropy μ (ρ m) (2 * Real.sqrt ε) ≤
        epsEntropy μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) ε := by
  rcases hε with ⟨hε0, hε1⟩
  have hadm_avg := IsAdmissibleSemimetric.fin_avg hk hadm
  obtain ⟨S, hS_meas, hS_compl, hS_le⟩ := exists_full_measure_forall_fin_le hadm hle
  have hex := hadm_avg.exists_isEpsEntropyCover hε0
  obtain ⟨m, hm_cov⟩ := exists_fin_isEpsEntropyCover_of_avg μ hk ρ hadm hS_meas hS_compl hS_le
    hε0 hε1 (isEpsEntropyCover_minEpsEntropyCover hex)
  refine ⟨m, ?_⟩
  rw [epsEntropy_def μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) ε]
  exact (epsEntropy_le_logb_iff (hadm m) (mul_pos zero_lt_two (Real.sqrt_pos.mpr hε0))
    (minEpsEntropyCover_pos hex)).mpr hm_cov

/-- Cover-level core of Petrov–Zatitskiy Lemma 7 with opaque cover sizes `m : Fin k → ℕ`. -/
private lemma isEpsEntropyCover_avg_option_prod {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {k : ℕ} (hk : 0 < k) (ρ : Fin k → X → X → ℝ)
    {S : Set X} (hS_meas : MeasurableSet S) (hS_compl : μ Sᶜ = 0)
    (hS_le : ∀ i : Fin k, ∀ x ∈ S, ∀ y ∈ S, ρ i x y ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {m : Fin k → ℕ}
    (hm_cov : ∀ i, IsEpsEntropyCover μ (ρ i) ε (m i)) :
    IsEpsEntropyCover μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y)
      (2 * Real.sqrt ε) (∏ i : Fin k, (m i + 1)) := by
  classical
  obtain ⟨X₀, hpack⟩ := Classical.axiomOfChoice fun i : Fin k ↦ (hm_cov i).2
  obtain ⟨P, hP_spec⟩ := Classical.axiomOfChoice hpack
  let cell : ∀ i : Fin k, Option (Fin (m i)) → Set X
    | i, none => X₀ i
    | i, some a => P i a
  have hcell_meas : ∀ i o, MeasurableSet (cell i o) := fun i o ↦ by
    cases o with | none => exact (hP_spec i).1 | some a => exact (hP_spec i).2.1 a
  let s : ℝ := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε0
  have hs_lt_one : s < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hε0.le hε1
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε0.le
  have h2s_pos : 0 < 2 * s := by positivity
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let badInd : X → ℝ≥0∞ := fun x ↦ ∑ i : Fin k, (X₀ i).indicator 1 x
  have hbadInd_meas : Measurable badInd :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hP_spec i).1
  let E : Set X := {x : X | ENNReal.ofReal (s * k) ≤ badInd x}
  have hE_meas : MeasurableSet E := hbadInd_meas measurableSet_Ici
  have hμE_le : μ E ≤ ENNReal.ofReal s := by
    have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hbadInd_meas (ENNReal.ofReal (s * k))
    have hlint : ∫⁻ x, badInd x ∂μ ≤ ENNReal.ofReal ((k : ℝ) * ε) := by
      calc ∫⁻ x, badInd x ∂μ
        _ = ∑ i : Fin k, ∫⁻ x, (X₀ i).indicator 1 x ∂μ :=
          lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.indicator (hP_spec i).1
        _ = ∑ i : Fin k, μ (X₀ i) :=
          Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hP_spec i).1
        _ ≤ ∑ _i : Fin k, ENNReal.ofReal ε := Finset.sum_le_sum fun i _ ↦ (hP_spec i).2.2.2.1.le
        _ = (k : ℝ≥0∞) * ENNReal.ofReal ε := by simp
        _ = ENNReal.ofReal ((k : ℝ) * ε) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    have hprod_eq : ENNReal.ofReal ((k : ℝ) * ε) =
        ENNReal.ofReal (s * k) * ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_mul (mul_nonneg hs_pos.le (Nat.cast_nonneg k))]
      congr 1; rw [← hs_sq]; ring
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (mul_pos hs_pos hk_pos)).ne'
      ENNReal.ofReal_ne_top (hmarkov.trans (hprod_eq ▸ hlint))
  have hcard_eq : Fintype.card (∀ i : Fin k, Option (Fin (m i))) = ∏ i : Fin k, (m i + 1) := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_option, Fintype.card_fin]
  let ev : (∀ i : Fin k, Option (Fin (m i))) ≃ Fin (∏ i : Fin k, (m i + 1)) :=
    Fintype.equivFinOfCardEq hcard_eq
  have hM_pos : 0 < ∏ i : Fin k, (m i + 1) := Finset.prod_pos fun i _ ↦ Nat.succ_pos (m i)
  let X₀_new : Set X := Sᶜ ∪ E
  let D : (∀ i : Fin k, Option (Fin (m i))) → Set X :=
    fun f ↦ (⋂ i : Fin k, cell i (f i)) \ X₀_new
  refine ⟨hM_pos, X₀_new, fun c ↦ D (ev.symm c), hS_meas.compl.union hE_meas,
    fun c ↦ (MeasurableSet.iInter fun i ↦ hcell_meas i (ev.symm c i)).diff
      (hS_meas.compl.union hE_meas), ?_, ?_, ?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    by_cases hx0 : x ∈ X₀_new
    · exact Or.inl hx0
    · have hall : ∀ i : Fin k, ∃ o : Option (Fin (m i)), x ∈ cell i o := fun i ↦ by
        by_cases hxi : x ∈ X₀ i
        · exact ⟨none, hxi⟩
        · obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp
            (((hP_spec i).2.2.1 ▸ Set.mem_univ x : x ∈ X₀ i ∪ ⋃ a, P i a).resolve_left hxi)
          exact ⟨some a, hxa⟩
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice hall
      exact Or.inr (Set.mem_iUnion.mpr ⟨ev f,
        by simpa [D, ev.symm_apply_apply, hx0] using Set.mem_iInter.mpr hf⟩)
  · calc μ X₀_new ≤ μ Sᶜ + μ E := measure_union_le Sᶜ E
      _ = μ E := by simp [hS_compl]
      _ ≤ ENNReal.ofReal s := hμE_le
      _ < ENNReal.ofReal (2 * s) := (ENNReal.ofReal_lt_ofReal_iff h2s_pos).mpr (by linarith)
  · intro c
    dsimp only
    let f := ev.symm c
    rcases (D f).eq_empty_or_nonempty with hempty | ⟨w, hwC, hw0⟩
    · rw [hempty, semimetricDiam_empty]
      exact ENNReal.ofReal_pos.mpr h2s_pos
    · have hwE : ¬ ENNReal.ofReal (s * k) ≤ badInd w := fun hE ↦ hw0 (Or.inr hE)
      let Nset : Finset (Fin k) := Finset.univ.filter fun i ↦ f i = none
      have hNset_card : (Nset.card : ℝ) < s * k := by
        have hle_ind : ENNReal.ofReal (Nset.card : ℝ) ≤ badInd w := by
          have h1 : ENNReal.ofReal (Nset.card : ℝ) = ∑ _i ∈ Nset, (1 : ℝ≥0∞) := by simp
          rw [h1]
          refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le)
          have hfi : f i = none := (Finset.mem_filter.mp hi).2
          have hw_i : w ∈ X₀ i := by
            have hwi : w ∈ cell i (f i) := Set.mem_iInter.mp hwC i
            rw [hfi] at hwi; exact hwi
          simp [hw_i]
        by_contra hge
        push Not at hge
        exact hwE ((ENNReal.ofReal_le_ofReal hge).trans hle_ind)
      have hε_lt_s : ε < s := by
        calc ε = s * s := by rw [← hs_sq, sq]
          _ < 1 * s := mul_lt_mul_of_pos_right hs_lt_one hs_pos
          _ = s := one_mul s
      refine semimetricDiam_lt_ofReal_of_forall_le (δ := s + ε) h2s_pos (by linarith)
        fun x hx y hy ↦ ?_
      have hxS : x ∈ S := by by_contra hnot; exact hx.2 (Or.inl hnot)
      have hyS : y ∈ S := by by_contra hnot; exact hy.2 (Or.inl hnot)
      have hsplit := (Finset.sum_add_sum_compl Nset (fun i ↦ ρ i x y)).symm
      have hsum1 : ∑ i ∈ Nset, ρ i x y ≤ (Nset.card : ℝ) := by
        simpa using Finset.sum_le_sum fun i _ ↦ hS_le i x hxS y hyS
      have hsum2 : ∑ i ∈ Nsetᶜ, ρ i x y ≤ (k : ℝ) * ε := by
        calc ∑ i ∈ Nsetᶜ, ρ i x y
          _ ≤ ∑ _i ∈ Nsetᶜ, ε := Finset.sum_le_sum fun i hi ↦ by
            have hne_none : f i ≠ none := by simpa [Nset] using hi
            cases hfi : f i with
            | none => exact False.elim (hne_none hfi)
            | some a =>
              have hx_a : x ∈ P i a := by
                have hxi : x ∈ cell i (f i) := Set.mem_iInter.mp hx.1 i
                rw [hfi] at hxi; exact hxi
              have hy_a : y ∈ P i a := by
                have hyi : y ∈ cell i (f i) := Set.mem_iInter.mp hy.1 i
                rw [hfi] at hyi; exact hyi
              exact (lt_of_semimetricDiam_lt_ofReal ((hP_spec i).2.2.2.2 a) hx_a hy_a).le
          _ = (Nsetᶜ.card : ℝ) * ε := by simp
          _ ≤ (k : ℝ) * ε := by
            have hcard_le : (Nsetᶜ.card : ℝ) ≤ k := by
              exact_mod_cast (Finset.card_le_univ Nsetᶜ).trans (by simp)
            exact mul_le_mul_of_nonneg_right hcard_le hε0.le
      calc (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y
        _ = (k : ℝ)⁻¹ * (∑ i ∈ Nset, ρ i x y + ∑ i ∈ Nsetᶜ, ρ i x y) := by rw [hsplit]
        _ ≤ (k : ℝ)⁻¹ * (s * k + (k : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)
        _ = s + ε := by field_simp [hk_pos.ne']

/-- Petrov–Zatitskiy upper averaging bound for `ε`-entropy: if `ρ₀, …, ρ_{k-1}` are admissible
semimetrics on a probability space `(X, μ)` bounded almost everywhere by `1` and satisfying
`0 < epsEntropy μ (ρ i) ε` for `ε ∈ (0, 1)`, then the `(2 * √ε)`-entropy of their uniform average
is at most twice the sum of their `ε`-entropies. -/
theorem epsEntropy_two_mul_sqrt_avg_le_two_mul_sum
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) (ρ : Fin k → X → X → ℝ)
    (hadm : ∀ i, IsAdmissibleSemimetric μ (ρ i))
    (hle : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρ i p.1 p.2 ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hpos : ∀ i, 0 < epsEntropy μ (ρ i) ε) :
    epsEntropy μ (fun x y ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, ρ i x y) (2 * Real.sqrt ε) ≤
      2 * ∑ i : Fin k, epsEntropy μ (ρ i) ε := by
  rcases hε with ⟨hε0, hε1⟩
  have hadm_avg := IsAdmissibleSemimetric.fin_avg hk hadm
  obtain ⟨S, hS_meas, hS_compl, hS_le⟩ := exists_full_measure_forall_fin_le hadm hle
  obtain ⟨m, hm_eq⟩ : ∃ m : Fin k → ℕ, ∀ i, m i = minEpsEntropyCover μ (ρ i) ε := ⟨_, fun _ ↦ rfl⟩
  have hm_two : ∀ i, 2 ≤ m i := fun i ↦
    hm_eq i ▸ two_le_minEpsEntropyCover_of_epsEntropy_pos (hpos i)
  have hm_cov : ∀ i, IsEpsEntropyCover μ (ρ i) ε (m i) := fun i ↦
    hm_eq i ▸ isEpsEntropyCover_minEpsEntropyCover ((hadm i).exists_isEpsEntropyCover hε0)
  have hcov_avg := isEpsEntropyCover_avg_option_prod μ hk ρ hS_meas hS_compl hS_le hε0 hε1 hm_cov
  have hM_pos : 0 < ∏ i : Fin k, (m i + 1) := Finset.prod_pos fun i _ ↦ Nat.succ_pos _
  have hent_le := (epsEntropy_le_logb_iff hadm_avg (mul_pos zero_lt_two (Real.sqrt_pos.mpr hε0))
    hM_pos).mpr hcov_avg
  have hcard_le : (∏ i : Fin k, (m i + 1)) ≤ (∏ i : Fin k, m i) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    calc m i + 1 ≤ m i + m i := Nat.add_le_add_left (by have := hm_two i; omega) (m i)
      _ = 2 * m i := (two_mul (m i)).symm
      _ ≤ m i * m i := Nat.mul_le_mul_right (m i) (hm_two i)
      _ = m i ^ 2 := (sq (m i)).symm
  have hlog_le : Real.logb 2 (∏ i : Fin k, (m i + 1) : ℕ) ≤
      Real.logb 2 (((∏ i : Fin k, m i) ^ 2 : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hM_pos) (Nat.cast_le.mpr hcard_le)
  have hlog_eq : Real.logb 2 (((∏ i : Fin k, m i) ^ 2 : ℕ) : ℝ) =
      2 * ∑ i : Fin k, epsEntropy μ (ρ i) ε := by
    push_cast
    rw [Real.logb, Real.log_pow, Real.log_prod (fun i _ ↦ Nat.cast_ne_zero.mpr
      (lt_of_lt_of_le (by norm_num) (hm_two i)).ne'), mul_div_assoc, Finset.sum_div]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [epsEntropy_def, ← hm_eq i, Real.logb]
  exact (hent_le.trans hlog_le).trans_eq hlog_eq

end AveragingLemmas

end Papers.arxiv_2311_17580
