module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Ciszewski, Jakob Söhl, Ton Leenen,
   Bart van Trigt, Geurt Jongbloed, "Testing for no effect in regression problems: a permutation
   approach", arXiv:2305.02685 (v1), https://arxiv.org/abs/2305.02685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.PermutationTest
public import Papers.arxiv_2305_02685.PermutationInvariance
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Exchangeability.Symmetrization
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Permutation Test Procedure, Quantiles, Level Validity, and Small-Sample Exceedance

Formalizes the permutation test algorithm, quantile rejection rule, finite-sample Type-I error
bounds, and small-sample permutation exceedance phenomenon of Section 2.1–2.2 (`lines 160–167`
and `350–386`) of Ciszewski, Söhl, Leenen, van Trigt, and Jongbloed (`arXiv:2305.02685v1`):

- **Response-permutation action**: `permResponse` reindexes the response vector `y : Fin n → ℝ`
  by `τ : Equiv.Perm (Fin n)` while keeping predictors `x : Fin n → 𝒳` fixed, inducing a scoped
  `MulAction` of `DomMulAct (Equiv.Perm (Fin n))` on `(Fin n → 𝒳) × (Fin n → ℝ)`.
- **Exact and Monte Carlo permutation null distributions & quantiles**: `permRSquaredStat`,
  `exactPermRSquaredMeasure`, `mcPermRSquaredMeasure`, `exactPermQuantile`, and `mcPermQuantile`
  defined via `MeasureTheory.Measure.quantile` (`TauCeti.Probability.Quantile`), together with
  exact characterizations (`exactPermQuantile_le_iff_strictTail_le`,
  `mcPermQuantile_le_iff_strictTail_le`, `randomizationPValue_le_of_exactPermQuantile_lt`)
  connecting the paper's rejection rule $r_0^2 > q_{1-\alpha}$ (Step 3) to upper-tail permutation
  $p$-values (`ProbabilityTheory.randomizedPValue` and `ProbabilityTheory.randomizationPValue`
  from `PaperLib.Statistics.Resampling.PermutationTest`).
- **Finite-sample Type-I error control ($\le \alpha$)**: Exact permutation test level validity
  (`measureReal_permRSquared_randomizationPValue_le`, `measureReal_permRSquared_quantile_reject_le`,
  `measureReal_iid_permRSquared_quantile_reject_le`,
  `measureReal_iid_permRSquared_randomizationPValue_le_of_evalFactor`,
  `measureReal_iid_permRSquared_quantile_reject_le_of_evalFactor`) and $+1$-adjusted Monte Carlo
  permutation test level validity (`measureReal_prod_permRSquared_monteCarloPValue_le`,
  `measureReal_iid_prod_permRSquared_monteCarloPValue_le_of_evalFactor`) under both $Y \perp X$ and
  $H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ for $\mathcal{F}$-evaluation-factorizing estimators.
- **Small-sample permutation exceedance phenomenon**: `exists_smallSample_permRSquared_gt`
  exhibits a concrete nonlinear regression sample ($n = 3$, $Y = X^2$) where an affine empirical
  risk minimizer attains $R^2 = 0$ on the original pairing $(x, y)$ yet strictly positive
  $R^2 = 3/4 > 0$ on a permuted pairing $(x, y \circ \tau)$.

## Source correspondence

- `main.tex` (`arXiv:2305.02685v1`):
  - Section 2.2, Steps 1–3 (`lines 350–355`): `permResponse`, `permRSquaredStat`,
    `exactPermRSquaredMeasure`, `mcPermRSquaredMeasure`, `exactPermQuantile`, `mcPermQuantile`,
    `exactPermQuantile_le_iff_strictTail_le`, `mcPermQuantile_le_iff_strictTail_le`,
    `randomizationPValue_le_of_exactPermQuantile_lt`,
    `measureReal_permRSquared_randomizationPValue_le`,
    `measureReal_permRSquared_quantile_reject_le`,
    `measureReal_iid_permRSquared_quantile_reject_le`,
    `isGroupInvariantLaw_iid_evalDataset`,
    `measureReal_iid_permRSquared_randomizationPValue_le_of_evalFactor`,
    `measureReal_iid_permRSquared_quantile_reject_le_of_evalFactor`,
    `measureReal_prod_permRSquared_monteCarloPValue_le`,
    `measureReal_iid_prod_permRSquared_monteCarloPValue_le_of_evalFactor`.
  - Sections 2.1 and 2.2 (`lines 160–167`, `378–386`): `exists_smallSample_permRSquared_gt`.

## Formalization Notes

None for the test procedure, quantile equivalence, level validity, or small-sample exceedance
results in this module. See `README.md#formalization-notes` and
`PermutationCounterexample.lean` for the conditioning discrepancy in Propositions 1 and 2.
-/

public section

namespace Papers.arxiv_2305_02685

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-! ### 1. Response-Permutation Group Action and $R^2$ Test Statistic -/

section ResponsePermutationAction

variable {𝒳 : Type*} {n : ℕ}

/-- Action of a response permutation $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ on a dataset
$(x, y) \in \mathcal{X}^n \times \mathbb{R}^n$, preserving predictors $x$ and reindexing responses
to $i \mapsto y_{\tau(i)}$. -/
@[expose, nolint defsWithUnderscore]
def permResponse (τ : Equiv.Perm (Fin n)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    (Fin n → 𝒳) × (Fin n → ℝ) :=
  (x, fun i ↦ y (τ i))

lemma permResponse_def (τ : Equiv.Perm (Fin n)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    permResponse τ x y = (x, fun i ↦ y (τ i)) :=
  rfl

@[simp, grind =]
lemma permResponse_fst (τ : Equiv.Perm (Fin n)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    (permResponse τ x y).1 = x :=
  rfl

@[simp, grind =]
lemma permResponse_snd (τ : Equiv.Perm (Fin n)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    (permResponse τ x y).2 = fun i ↦ y (τ i) :=
  rfl

/-- Applying the identity permutation leaves $(x, y)$ unchanged. -/
@[simp]
theorem permResponse_one (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    permResponse (1 : Equiv.Perm (Fin n)) x y = (x, y) :=
  rfl

/-- Composition of response permutations satisfies
$\mathrm{permResponse}(\tau_1 \tau_2, x, y) =
\mathrm{permResponse}(\tau_2, \mathrm{permResponse}(\tau_1, x, y))$. -/
theorem permResponse_mul (τ₁ τ₂ : Equiv.Perm (Fin n)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    permResponse (τ₁ * τ₂) x y =
      permResponse τ₂ (permResponse τ₁ x y).1 (permResponse τ₁ x y).2 :=
  rfl

/-- Scoped right-reindexing `SMul` of `DomMulAct (Equiv.Perm (Fin n))` on dataset pairs
`(Fin n → 𝒳) × (Fin n → ℝ)` acting solely on the response vector (overriding componentwise
`Prod.instSMul`). -/
@[nolint defsWithUnderscore]
scoped instance (priority := high) instSMulDomMulActDataset :
    SMul (DomMulAct (Equiv.Perm (Fin n))) ((Fin n → 𝒳) × (Fin n → ℝ)) where
  smul g xy := permResponse (DomMulAct.mk.symm g) xy.1 xy.2

/-- Scoped right-reindexing `MulAction` of `DomMulAct (Equiv.Perm (Fin n))` on dataset pairs
`(Fin n → 𝒳) × (Fin n → ℝ)` acting solely on the response vector. -/
@[nolint defsWithUnderscore]
scoped instance (priority := high) instMulActionDomMulActDataset :
    MulAction (DomMulAct (Equiv.Perm (Fin n))) ((Fin n → 𝒳) × (Fin n → ℝ)) where
  one_smul xy := permResponse_one xy.1 xy.2
  mul_smul _ _ _ := rfl

@[simp, grind =]
lemma domMulAct_smul_dataset (g : DomMulAct (Equiv.Perm (Fin n)))
    (xy : (Fin n → 𝒳) × (Fin n → ℝ)) :
    g • xy = permResponse (DomMulAct.mk.symm g) xy.1 xy.2 :=
  rfl

/-- Scoped measurability of `g • ·` on `(Fin n → 𝒳) × (Fin n → ℝ)`. -/
scoped instance instMeasurableConstSMulDomMulActDataset [MeasurableSpace 𝒳] :
    MeasurableConstSMul (DomMulAct (Equiv.Perm (Fin n))) ((Fin n → 𝒳) × (Fin n → ℝ)) where
  measurable_const_smul g :=
    measurable_id.prodMap (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (DomMulAct.mk.symm g i))

/-- Sample $R^2$ test statistic $T(x, y) = R^2(\hat{f}(x, y); x, y)$ evaluated on a dataset
$(x, y)$ with refitted estimator $\hat{f}(x, y)$ (Steps 1–2 of Section 2.2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def permRSquaredStat (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (xy : (Fin n → 𝒳) × (Fin n → ℝ)) : ℝ :=
  sampleRSquared (fHat xy.1 xy.2) xy.1 xy.2

lemma permRSquaredStat_def (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (xy : (Fin n → 𝒳) × (Fin n → ℝ)) :
    permRSquaredStat fHat xy = sampleRSquared (fHat xy.1 xy.2) xy.1 xy.2 :=
  rfl

@[simp, grind =]
lemma permRSquaredStat_apply (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    permRSquaredStat fHat (x, y) = sampleRSquared (fHat x y) x y :=
  rfl

/-- Measurability of `permRSquaredStat fHat` whenever the fitted prediction vector
`(x, y) ↦ (fun i ↦ fHat x y (x i))` is measurable. -/
theorem measurable_permRSquaredStat [MeasurableSpace 𝒳]
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i))) :
    Measurable (permRSquaredStat fHat) := by
  have heq : permRSquaredStat fHat =
      (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ Statistics.varianceAccountedFor q.1 q.2) ∘
        fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ (fun i ↦ fHat p.1 p.2 (p.1 i), p.2) := by
    ext p
    exact sampleRSquared_eq_varianceAccountedFor (fHat p.1 p.2) p.1 p.2
  rw [heq]
  exact measurable_varianceAccountedFor.comp (hfHat.prodMk measurable_snd)

end ResponsePermutationAction

/-! ### 2. Exact and Monte Carlo Permutation Null Distributions and Quantiles -/

section PermutationNullDistributions

variable {𝒳 : Type*} {n : ℕ}

/-- Exact permutation null distribution of $R^2$ obtained by pushing forward the uniform
distribution on $\mathrm{Perm}(\mathrm{Fin}\,n)$ along
$\tau \mapsto R^2(\hat{f}(x, y_\tau); x, y_\tau)$ (Section 2.2, `lines 359–361`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactPermRSquaredMeasure (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) : Measure ℝ :=
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
    fun τ ↦ permRSquaredStat fHat (permResponse τ x y)

lemma exactPermRSquaredMeasure_def (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    exactPermRSquaredMeasure fHat x y =
      let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        fun τ ↦ permRSquaredStat fHat (permResponse τ x y) :=
  rfl

/-- Monte Carlo permutation null distribution of $R^2$ obtained from $B$ permutations
$\tau_0, \dots, \tau_{B-1} \in \mathrm{Perm}(\mathrm{Fin}\,n)$ (Section 2.2, Step 2). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mcPermRSquaredMeasure {B : ℕ} (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (τs : Fin B → Equiv.Perm (Fin n)) : Measure ℝ :=
  (uniformOn (Set.univ : Set (Fin B))).map
    fun b ↦ permRSquaredStat fHat (permResponse (τs b) x y)

lemma mcPermRSquaredMeasure_def {B : ℕ} (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (τs : Fin B → Equiv.Perm (Fin n)) :
    mcPermRSquaredMeasure fHat x y τs =
      (uniformOn (Set.univ : Set (Fin B))).map
        fun b ↦ permRSquaredStat fHat (permResponse (τs b) x y) :=
  rfl

/-- The exact permutation null distribution of $R^2$ is a probability measure. -/
instance isProbabilityMeasure_exactPermRSquaredMeasure
    (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    IsProbabilityMeasure (exactPermRSquaredMeasure fHat x y) := by
  rw [exactPermRSquaredMeasure_def]
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- For any $B \ge 1$ (`[NeZero B]`), the Monte Carlo permutation null distribution of $R^2$ is a
probability measure. -/
instance isProbabilityMeasure_mcPermRSquaredMeasure {B : ℕ} [NeZero B]
    (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (τs : Fin B → Equiv.Perm (Fin n)) :
    IsProbabilityMeasure (mcPermRSquaredMeasure fHat x y τs) := by
  rw [mcPermRSquaredMeasure_def]
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin B))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine ⟨?_⟩
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- Quantile $q_t$ of the exact permutation null distribution of $R^2$ (Step 3 of Section 2.2,
with $t = 1 - \alpha$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def exactPermQuantile (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  (exactPermRSquaredMeasure fHat x y).quantile t

lemma exactPermQuantile_def (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (t : ℝ) :
    exactPermQuantile fHat x y t = (exactPermRSquaredMeasure fHat x y).quantile t :=
  rfl

/-- Quantile $q_t$ of the Monte Carlo permutation null distribution of $R^2$ (Step 3 of Section 2.2,
with $t = 1 - \alpha$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mcPermQuantile {B : ℕ} (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (τs : Fin B → Equiv.Perm (Fin n)) (t : ℝ) : ℝ :=
  (mcPermRSquaredMeasure fHat x y τs).quantile t

lemma mcPermQuantile_def {B : ℕ} (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ))
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (τs : Fin B → Equiv.Perm (Fin n)) (t : ℝ) :
    mcPermQuantile fHat x y τs t = (mcPermRSquaredMeasure fHat x y τs).quantile t :=
  rfl

private lemma one_sub_card_le_div_card {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (r₀ : ℝ) :
    1 - ((Finset.univ.filter fun i : ι ↦ f i ≤ r₀).card : ℝ) / (Fintype.card ι : ℝ) =
      ((Finset.univ.filter fun i : ι ↦ r₀ < f i).card : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hsum : (Finset.univ.filter fun i : ι ↦ f i ≤ r₀).card +
      (Finset.univ.filter fun i : ι ↦ r₀ < f i).card = Fintype.card ι := by
    simpa [not_le] using
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : ι ↦ f i ≤ r₀))
  have hsumR : ((Finset.univ.filter fun i : ι ↦ f i ≤ r₀).card : ℝ) +
      ((Finset.univ.filter fun i : ι ↦ r₀ < f i).card : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hsum
  rw [one_sub_div hcard_pos.ne']
  congr 1
  linarith

/-- **Quantile–$p$-value equivalence (Exact Permutation Test, Step 3)**:
For any $\alpha \in (0, 1)$, the $(1 - \alpha)$ quantile $q_{1-\alpha}$ of the exact permutation
distribution is at most the observed statistic $r_0^2$ if and only if the strict upper-tail
permutation $p$-value `randomizedPValue ... 0` is at most $\alpha$. -/
theorem exactPermQuantile_le_iff_strictTail_le
    (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    exactPermQuantile fHat x y (1 - α) ≤ permRSquaredStat fHat (x, y) ↔
      randomizedPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat) (x, y) 0 ≤ α := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [exactPermQuantile_def,
    MeasureTheory.Measure.quantile_le_iff _ (sub_pos.2 hα1) (sub_lt_self 1 hα0),
    exactPermRSquaredMeasure_def, TauCeti.Probability.cdf_map_uniformOn_univ]
  have hsub : 1 - α ≤
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (permResponse τ x y) ≤ permRSquaredStat fHat (x, y)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ↔
      1 - ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (permResponse τ x y) ≤ permRSquaredStat fHat (x, y)).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ α := by
    constructor <;> intro h <;> linarith
  rw [hsub, one_sub_card_le_div_card, randomizedPValue_zero, orbitGtCount_def]
  have hcard : (Fintype.card (DomMulAct (Equiv.Perm (Fin n))) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_congr DomMulAct.mk.symm
  have hcard_gt : ((Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin n)) ↦
      permRSquaredStat fHat (x, y) < permRSquaredStat fHat (g • (x, y))).card : ℝ) =
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (x, y) < permRSquaredStat fHat (permResponse τ x y)).card : ℝ) := by
    exact_mod_cast Finset.card_bij (fun g _ ↦ DomMulAct.mk.symm g)
      (fun g hg ↦ by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, domMulAct_smul_dataset] using hg)
      (fun _ _ _ _ h ↦ DomMulAct.mk.symm.injective h)
      (fun τ hτ ↦ ⟨DomMulAct.mk τ, by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, domMulAct_smul_dataset,
          DomMulAct.mk.symm_apply_apply] using hτ,
        DomMulAct.mk.symm_apply_apply τ⟩)
  rw [hcard, hcard_gt]

/-- **Quantile–$p$-value equivalence (Monte Carlo Permutation Test, Step 3)**:
For any $\alpha \in (0, 1)$ and $B \ge 1$ (`[NeZero B]`), $q_{1-\alpha} \le r_0^2$ holds for the
Monte Carlo empirical distribution of $R^2$ over $(\tau_0, \dots, \tau_{B-1})$ if and only if
the fraction of draws with strictly larger $R^2$ is at most $\alpha$. -/
theorem mcPermQuantile_le_iff_strictTail_le {B : ℕ} [NeZero B]
    (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (τs : Fin B → Equiv.Perm (Fin n)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    mcPermQuantile fHat x y τs (1 - α) ≤ permRSquaredStat fHat (x, y) ↔
      ((Finset.univ.filter fun b : Fin B ↦
        permRSquaredStat fHat (x, y) < permRSquaredStat fHat (permResponse (τs b) x y)).card : ℝ) /
        (B : ℝ) ≤ α := by
  classical
  rw [mcPermQuantile_def,
    MeasureTheory.Measure.quantile_le_iff _ (sub_pos.2 hα1) (sub_lt_self 1 hα0),
    mcPermRSquaredMeasure_def, TauCeti.Probability.cdf_map_uniformOn_univ]
  have hsub : 1 - α ≤
      ((Finset.univ.filter fun b : Fin B ↦
        permRSquaredStat fHat (permResponse (τs b) x y) ≤
          permRSquaredStat fHat (x, y)).card : ℝ) /
      (Fintype.card (Fin B) : ℝ) ↔
      1 - ((Finset.univ.filter fun b : Fin B ↦
        permRSquaredStat fHat (permResponse (τs b) x y) ≤
          permRSquaredStat fHat (x, y)).card : ℝ) /
      (Fintype.card (Fin B) : ℝ) ≤ α := by
    constructor <;> intro h <;> linarith
  rw [hsub, one_sub_card_le_div_card, Fintype.card_fin]

/-- Strict rejection by the exact $(1 - \alpha)$ quantile rule ($q_{1-\alpha} < r_0^2$) implies
that the inclusive upper-tail permutation $p$-value is at most $\alpha$. -/
theorem randomizationPValue_le_of_exactPermQuantile_lt
    (fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hrej : exactPermQuantile fHat x y (1 - α) < permRSquaredStat fHat (x, y)) :
    randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat) (x, y) ≤ α := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [exactPermQuantile_def, MeasureTheory.Measure.quantile_def] at hrej
  obtain ⟨z, hz_mem, hz_lt⟩ := (csInf_lt_iff
    (MeasureTheory.Measure.bddBelow_setOf_le_cdf _ (sub_pos.2 hα1))
    (MeasureTheory.Measure.nonempty_setOf_le_cdf _ (sub_lt_self 1 hα0))).1 hrej
  rw [Set.mem_ofPred_eq, exactPermRSquaredMeasure_def,
    TauCeti.Probability.cdf_map_uniformOn_univ] at hz_mem
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hsub_le : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
      permRSquaredStat fHat (permResponse τ x y) ≤ z).card : ℝ) ≤
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (permResponse τ x y) < permRSquaredStat fHat (x, y)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun τ hτ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact hτ.trans_lt hz_lt
  have hsum : (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
      permRSquaredStat fHat (permResponse τ x y) < permRSquaredStat fHat (x, y)).card +
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (permResponse τ x y)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (permResponse τ x y) < permRSquaredStat fHat (x, y))
    simpa only [not_lt, Finset.card_univ] using h
  have hsumR : ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
      permRSquaredStat fHat (permResponse τ x y) < permRSquaredStat fHat (x, y)).card : ℝ) +
      ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (permResponse τ x y)).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hsum
  rw [randomizationPValue_def, orbitGeCount_def]
  have hcard_dom : (Fintype.card (DomMulAct (Equiv.Perm (Fin n))) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_congr DomMulAct.mk.symm
  have horb_card : (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin n)) ↦
      permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (g • (x, y))).card =
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦
        permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (permResponse τ x y)).card := by
    refine Finset.card_bij (fun g _ ↦ DomMulAct.mk.symm g)
      (fun g hg ↦ by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, domMulAct_smul_dataset] using hg)
      (fun _ _ _ _ h ↦ DomMulAct.mk.symm.injective h)
      (fun τ hτ ↦ ⟨DomMulAct.mk τ, by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, domMulAct_smul_dataset,
          DomMulAct.mk.symm_apply_apply] using hτ,
        DomMulAct.mk.symm_apply_apply τ⟩)
  rw [← hcard_dom] at hcard_pos hz_mem
  rw [horb_card]
  rw [le_div_iff₀ hcard_pos] at hz_mem
  rw [div_le_iff₀ hcard_pos]
  nlinarith

end PermutationNullDistributions

/-! ### 3. Finite-Sample Type-I Error Control ($\le \alpha$) -/

section TypeIErrorControl

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {n : ℕ}

/-- **Exact Permutation Test Level Validity ($p$-value form)**: Under any response-permutation
invariant probability law $P$ on $\mathcal{X}^n \times \mathbb{R}^n$, the inclusive upper-tail
permutation $p$-value of $R^2$ satisfies $P(p_{\mathrm{perm}} \le \alpha) \le \alpha$ for all
$\alpha \ge 0$. -/
theorem measureReal_permRSquared_randomizationPValue_le
    {P : Measure ((Fin n → 𝒳) × (Fin n → ℝ))} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i)))
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {xy | randomizationPValue (DomMulAct (Equiv.Perm (Fin n)))
      (permRSquaredStat fHat) xy ≤ α} ≤ α :=
  measureReal_randomizationPValue_le (DomMulAct (Equiv.Perm (Fin n))) hP
    (measurable_permRSquaredStat hfHat) hα

/-- **Exact Permutation Test Level Validity (Quantile Rule Form, Step 3)**: For any
$\alpha \in (0, 1)$, under any response-permutation invariant probability law $P$, the quantile
rejection event $\{r_0^2 > q_{1-\alpha}\}$ has probability at most $\alpha$. -/
theorem measureReal_permRSquared_quantile_reject_le
    {P : Measure ((Fin n → 𝒳) × (Fin n → ℝ))} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    P.real {xy | exactPermQuantile fHat xy.1 xy.2 (1 - α) < permRSquaredStat fHat xy} ≤ α := by
  refine (measureReal_mono ?_).trans
    (measureReal_permRSquared_randomizationPValue_le hP hfHat hα0.le)
  intro xy hxy
  exact randomizationPValue_le_of_exactPermQuantile_lt fHat xy.1 xy.2 hα0 hα1 hxy

/-- **$+1$-Adjusted Monte Carlo Permutation Test Level Validity**: Under any response-permutation
invariant probability law $P$ and $B$ independent uniform draws $\tau_0, \dots, \tau_{B-1}$ from
$\mathrm{Perm}(\mathrm{Fin}\,n)$, the Monte Carlo permutation $p$-value satisfies
$(P \otimes U^{\otimes B})(p_{\mathrm{MC}} \le \alpha) \le \alpha$ for all $\alpha \ge 0$. -/
theorem measureReal_prod_permRSquared_monteCarloPValue_le {B : ℕ}
    {P : Measure ((Fin n → 𝒳) × (Fin n → ℝ))} [IsProbabilityMeasure P]
    (hP : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) P)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i)))
    {α : ℝ} (hα : 0 ≤ α) :
    let : MeasurableSpace (DomMulAct (Equiv.Perm (Fin n))) := ⊤
    (P.prod (Measure.pi fun _ : Fin B ↦
      uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin n)))))).real
      {p : ((Fin n → 𝒳) × (Fin n → ℝ)) × (Fin B → DomMulAct (Equiv.Perm (Fin n))) |
        monteCarloPValue (permRSquaredStat fHat) p.1 p.2 ≤ α} ≤ α := by
  let : MeasurableSpace (DomMulAct (Equiv.Perm (Fin n))) := ⊤
  have : MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin n))) := ⟨fun _ ↦ trivial⟩
  exact measureReal_prod_monteCarloPValue_le hP (measurable_permRSquaredStat hfHat) hα

/-- Under an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ with $Y \perp X$, the joint law of
$(X, Y)$ is invariant under response permutations `DomMulAct (Equiv.Perm (Fin n))`. -/
theorem isGroupInvariantLaw_iid_dataset {Ω : Type*} [MeasurableSpace Ω]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) Prod.fst ν) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n)))
      (μ.map fun ω ↦ (fun i ↦ (Z i ω).1, fun i ↦ (Z i ω).2)) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  intro g
  let τ := DomMulAct.mk.symm g
  have hX_meas : Measurable (fun ω (i : Fin n) ↦ (Z i ω).1) :=
    measurable_pi_iff.2 fun i ↦ measurable_fst.comp (hZ.measurable i)
  have hY_meas : Measurable (fun ω (i : Fin n) ↦ (Z i ω).2) :=
    measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable i)
  have hYτ_meas : Measurable (fun ω (i : Fin n) ↦ (Z (τ i) ω).2) :=
    measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable (τ i))
  have hIndepUV := indepFun_responseVec_of_isIIDSample hZ Prod.fst measurable_fst hIndep
  have hExch : IsExchangeable (fun ω i ↦ (Z i ω).2) μ :=
    IsExchangeable.of_iIndepFun_of_identDistrib
      (hZ.iIndepFun.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
      (fun i j ↦ (hZ.identDistrib i j).comp measurable_snd)
  have hpair := hExch.map_comp_perm_prod_eq hY_meas.aemeasurable hX_meas.aemeasurable hIndepUV τ
  have hswap := congrArg (Measure.map Prod.swap) hpair
  rw [Measure.map_map measurable_swap (hYτ_meas.prodMk hX_meas),
    Measure.map_map measurable_swap (hY_meas.prodMk hX_meas)] at hswap
  rw [Measure.map_map (measurable_const_smul g) (hX_meas.prodMk hY_meas)]
  exact hswap

/-- **End-to-End Level Validity on i.i.d. Samples (Step 3)**: For an i.i.d. sample
$(X_1, Y_1), \dots, (X_n, Y_n)$ with $Y \perp X$ and any $\alpha \in (0, 1)$, the probability
that the observed $R^2$ exceeds the $(1 - \alpha)$ permutation quantile is at most $\alpha$. -/
theorem measureReal_iid_permRSquared_quantile_reject_le {Ω : Type*} [MeasurableSpace Ω]
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) Prod.fst ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    (hfHat : Measurable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ fun i ↦ fHat p.1 p.2 (p.1 i)))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real {ω | exactPermQuantile fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) (1 - α) <
      sampleRSquared (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)} ≤ α := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  let S : Ω → (Fin n → 𝒳) × (Fin n → ℝ) := fun ω ↦ (fun i ↦ (Z i ω).1, fun i ↦ (Z i ω).2)
  have hS : Measurable S :=
    (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (hZ.measurable i)).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable i))
  have : IsProbabilityMeasure (μ.map S) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let R : Set ((Fin n → 𝒳) × (Fin n → ℝ)) :=
    {xy | exactPermQuantile fHat xy.1 xy.2 (1 - α) < permRSquaredStat fHat xy}
  have hR_eq : {ω | exactPermQuantile fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) (1 - α) <
      sampleRSquared (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)} = S ⁻¹' R :=
    rfl
  rw [hR_eq]
  have hle : μ.real (S ⁻¹' R) ≤ (μ.map S).real R := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hS.aemeasurable R)
  exact hle.trans (measureReal_permRSquared_quantile_reject_le
    (isGroupInvariantLaw_iid_dataset hZ hIndep) hfHat hα0 hα1)

private lemma isGroupInvariantLaw_iid_feature {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 × ℝ → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) φ ν) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n)))
      (μ.map fun ω ↦ (fun i ↦ φ (Z i ω), fun i ↦ (Z i ω).2)) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  intro g
  let τ := DomMulAct.mk.symm g
  have hΦ_meas : Measurable (fun ω (i : Fin n) ↦ φ (Z i ω)) :=
    measurable_pi_iff.2 fun i ↦ hφ.comp (hZ.measurable i)
  have hY_meas : Measurable (fun ω (i : Fin n) ↦ (Z i ω).2) :=
    measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable i)
  have hYτ_meas : Measurable (fun ω (i : Fin n) ↦ (Z (τ i) ω).2) :=
    measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable (τ i))
  have hIndepUV := indepFun_responseVec_of_isIIDSample hZ φ hφ hIndep
  have hExch : IsExchangeable (fun ω i ↦ (Z i ω).2) μ :=
    IsExchangeable.of_iIndepFun_of_identDistrib
      (hZ.iIndepFun.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd))
      (fun i j ↦ (hZ.identDistrib i j).comp measurable_snd)
  have hpair := hExch.map_comp_perm_prod_eq hY_meas.aemeasurable hΦ_meas.aemeasurable hIndepUV τ
  have hswap := congrArg (Measure.map Prod.swap) hpair
  rw [Measure.map_map measurable_swap (hYτ_meas.prodMk hΦ_meas),
    Measure.map_map measurable_swap (hY_meas.prodMk hΦ_meas)] at hswap
  rw [Measure.map_map (measurable_const_smul g) (hΦ_meas.prodMk hY_meas)]
  exact hswap

/-- Under an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ satisfying $H_0 : Y \perp
(f(X))_{f \in \mathcal{F}}$, the joint law of the $\mathcal{F}$-evaluation matrix and responses
$\big((f(X_i))_{f \in \mathcal{F}}, Y_i\big)_{i=1}^n$ is invariant under response permutations
`DomMulAct (Equiv.Perm (Fin n))`. -/
theorem isGroupInvariantLaw_iid_evalDataset {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ f ∈ ℱ, Measurable f)
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν) :
    IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n)))
      (μ.map fun ω ↦ (fun i ↦ evalFamily ℱ (Z i ω).1, fun i ↦ (Z i ω).2)) :=
  isGroupInvariantLaw_iid_feature hZ (fun p ↦ evalFamily ℱ p.1)
    ((measurable_pi_iff.2 fun f : ℱ ↦ hℱ f.1 f.2).comp measurable_fst) hH0

omit [MeasurableSpace 𝒳] in
private noncomputable def featureRSquaredStat {β : Type*}
    (predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ))
    (p : (Fin n → β) × (Fin n → ℝ)) : ℝ :=
  Statistics.varianceAccountedFor (predVec p.1 p.2) p.2

omit [MeasurableSpace 𝒳] in
private lemma featureRSquaredStat_def {β : Type*}
    (predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ))
    (p : (Fin n → β) × (Fin n → ℝ)) :
    featureRSquaredStat predVec p = Statistics.varianceAccountedFor (predVec p.1 p.2) p.2 :=
  rfl

omit [MeasurableSpace 𝒳] in
private lemma permRSquaredStat_eq_featureStat {β : Type*} (φ : 𝒳 → β)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ φ (x i)) y')
    (g : DomMulAct (Equiv.Perm (Fin n))) (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    permRSquaredStat fHat (g • (x, y)) =
      featureRSquaredStat predVec (g • (fun i ↦ φ (x i), y)) := by
  rw [featureRSquaredStat_def, domMulAct_smul_dataset, permResponse_def, permRSquaredStat_apply,
    sampleRSquared_eq_varianceAccountedFor, hfactor, domMulAct_smul_dataset, permResponse_def]

omit [MeasurableSpace 𝒳] in
private lemma randomizationPValue_permRSquaredStat_eq_featureStat {β : Type*} (φ : 𝒳 → β)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ φ (x i)) y')
    (x : Fin n → 𝒳) (y : Fin n → ℝ) :
    randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat) (x, y) =
      randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (featureRSquaredStat predVec)
        (fun i ↦ φ (x i), y) := by
  classical
  rw [randomizationPValue_def, randomizationPValue_def, orbitGeCount_def, orbitGeCount_def]
  have h1 : permRSquaredStat fHat (x, y) = featureRSquaredStat predVec (fun i ↦ φ (x i), y) := by
    have h := permRSquaredStat_eq_featureStat φ hfactor 1 x y
    rwa [one_smul, one_smul] at h
  have hcard : (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin n)) ↦
      permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (g • (x, y))).card =
      (Finset.univ.filter fun g : DomMulAct (Equiv.Perm (Fin n)) ↦
        featureRSquaredStat predVec (fun i ↦ φ (x i), y) ≤
          featureRSquaredStat predVec (g • (fun i ↦ φ (x i), y))).card := by
    refine congrArg Finset.card (Finset.filter_congr fun g _ ↦ ?_)
    rw [h1, permRSquaredStat_eq_featureStat φ hfactor g x y]
  exact congrArg (fun c : ℕ ↦ (c : ℝ) / (Fintype.card (DomMulAct (Equiv.Perm (Fin n))) : ℝ))
    hcard

omit [MeasurableSpace 𝒳] in
private lemma monteCarloPValue_permRSquaredStat_eq_featureStat {B : ℕ} {β : Type*} (φ : 𝒳 → β)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ φ (x i)) y')
    (x : Fin n → 𝒳) (y : Fin n → ℝ) (gs : Fin B → DomMulAct (Equiv.Perm (Fin n))) :
    monteCarloPValue (permRSquaredStat fHat) (x, y) gs =
      monteCarloPValue (featureRSquaredStat predVec) (fun i ↦ φ (x i), y) gs := by
  classical
  rw [monteCarloPValue_def, monteCarloPValue_def]
  have h1 : permRSquaredStat fHat (x, y) = featureRSquaredStat predVec (fun i ↦ φ (x i), y) := by
    have h := permRSquaredStat_eq_featureStat φ hfactor 1 x y
    rwa [one_smul, one_smul] at h
  have hcard : (Finset.univ.filter fun b : Fin B ↦
      permRSquaredStat fHat (x, y) ≤ permRSquaredStat fHat (gs b • (x, y))).card =
      (Finset.univ.filter fun b : Fin B ↦
        featureRSquaredStat predVec (fun i ↦ φ (x i), y) ≤
          featureRSquaredStat predVec (gs b • (fun i ↦ φ (x i), y))).card := by
    refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
    rw [h1, permRSquaredStat_eq_featureStat φ hfactor (gs b) x y]
  exact congrArg (fun c : ℕ ↦ ((1 + c : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) hcard

private lemma measurable_featureRSquaredStat {β : Type*} [MeasurableSpace β]
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → β) × (Fin n → ℝ) ↦ predVec p.1 p.2)) :
    Measurable (featureRSquaredStat predVec) := by
  have heq : featureRSquaredStat predVec =
      (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ Statistics.varianceAccountedFor q.1 q.2) ∘
        fun p : (Fin n → β) × (Fin n → ℝ) ↦ (predVec p.1 p.2, p.2) := rfl
  rw [heq]
  exact measurable_varianceAccountedFor.comp (hpred.prodMk measurable_snd)

private lemma measureReal_iid_feature_randomizationPValue_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) (φ ∘ Prod.fst) ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → β) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ φ (x i)) y')
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat)
      (fun i ↦ (Z i ω).1, fun i ↦ (Z i ω).2) ≤ α} ≤ α := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  let S : Ω → (Fin n → β) × (Fin n → ℝ) := fun ω ↦ (fun i ↦ φ (Z i ω).1, fun i ↦ (Z i ω).2)
  have hS : Measurable S :=
    (measurable_pi_iff.2 fun i ↦ (hφ.comp measurable_fst).comp (hZ.measurable i)).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable i))
  have : IsProbabilityMeasure (μ.map S) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let R : Set ((Fin n → β) × (Fin n → ℝ)) :=
    {p | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (featureRSquaredStat predVec) p ≤ α}
  have hR_eq : {ω | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat)
      (fun i ↦ (Z i ω).1, fun i ↦ (Z i ω).2) ≤ α} = S ⁻¹' R := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, R, S,
      randomizationPValue_permRSquaredStat_eq_featureStat φ hfactor]
  rw [hR_eq]
  have hle : μ.real (S ⁻¹' R) ≤ (μ.map S).real R := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hS.aemeasurable R)
  have hInv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (μ.map S) :=
    isGroupInvariantLaw_iid_feature hZ (φ ∘ Prod.fst) (hφ.comp measurable_fst) hIndep
  exact hle.trans (measureReal_randomizationPValue_le (DomMulAct (Equiv.Perm (Fin n))) hInv
    (measurable_featureRSquaredStat hpred) hα)

private lemma measureReal_iid_prod_feature_monteCarloPValue_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {B : ℕ} {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (φ : 𝒳 → β) (hφ : Measurable φ)
    (hIndep : IndepFun (Prod.snd : 𝒳 × ℝ → ℝ) (φ ∘ Prod.fst) ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → β) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → β) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ φ (x i)) y')
    {α : ℝ} (hα : 0 ≤ α) :
    let : MeasurableSpace (DomMulAct (Equiv.Perm (Fin n))) := ⊤
    (μ.prod (Measure.pi fun _ : Fin B ↦
      uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin n)))))).real
      {p : Ω × (Fin B → DomMulAct (Equiv.Perm (Fin n))) |
        monteCarloPValue (permRSquaredStat fHat)
          (fun i ↦ (Z i p.1).1, fun i ↦ (Z i p.1).2) p.2 ≤ α} ≤ α := by
  let : MeasurableSpace (DomMulAct (Equiv.Perm (Fin n))) := ⊤
  have : MeasurableSingletonClass (DomMulAct (Equiv.Perm (Fin n))) := ⟨fun _ ↦ trivial⟩
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  let U : Measure (Fin B → DomMulAct (Equiv.Perm (Fin n))) :=
    Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin n))))
  have : ∀ _ : Fin B, IsProbabilityMeasure
      (uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin n))))) := fun _ ↦
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure U := inferInstance
  let S : Ω → (Fin n → β) × (Fin n → ℝ) := fun ω ↦ (fun i ↦ φ (Z i ω).1, fun i ↦ (Z i ω).2)
  have hS : Measurable S :=
    (measurable_pi_iff.2 fun i ↦ (hφ.comp measurable_fst).comp (hZ.measurable i)).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (hZ.measurable i))
  have : IsProbabilityMeasure (μ.map S) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hS MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let R : Set (((Fin n → β) × (Fin n → ℝ)) × (Fin B → DomMulAct (Equiv.Perm (Fin n)))) :=
    {p | monteCarloPValue (featureRSquaredStat predVec) p.1 p.2 ≤ α}
  have hR_eq : {p : Ω × (Fin B → DomMulAct (Equiv.Perm (Fin n))) |
      monteCarloPValue (permRSquaredStat fHat)
        (fun i ↦ (Z i p.1).1, fun i ↦ (Z i p.1).2) p.2 ≤ α} =
      (Prod.map S id) ⁻¹' R := by
    ext ⟨ω, gs⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, id_eq, R, S,
      monteCarloPValue_permRSquaredStat_eq_featureStat φ hfactor]
  rw [hR_eq]
  have hmap_prod : (μ.prod U).map (Prod.map S id) = (μ.map S).prod U := by
    rw [← Measure.map_prod_map μ U hS measurable_id, Measure.map_id]
  have hle : (μ.prod U).real ((Prod.map S id) ⁻¹' R) ≤ ((μ.map S).prod U).real R := by
    rw [← hmap_prod, Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply (hS.prodMap measurable_id).aemeasurable R)
  have hInv : IsGroupInvariantLaw (DomMulAct (Equiv.Perm (Fin n))) (μ.map S) :=
    isGroupInvariantLaw_iid_feature hZ (φ ∘ Prod.fst) (hφ.comp measurable_fst) hIndep
  exact hle.trans
    (measureReal_prod_monteCarloPValue_le hInv (measurable_featureRSquaredStat hpred) hα)

/-- **End-to-End Level Validity under $H_0$ ($p$-value form, $\mathcal{F}$-Factorizing
Estimator)**: For an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ satisfying
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$ and any estimator $\hat{f}$ whose fitted predictions
factor measurably through $(f(X_i))_{i, f}$ and $y$, the exact permutation $p$-value satisfies
$P(p_{\mathrm{perm}} \le \alpha) \le \alpha$ for all $\alpha \ge 0$. -/
theorem measureReal_iid_permRSquared_randomizationPValue_le_of_evalFactor
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ f ∈ ℱ, Measurable f)
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ evalFamily ℱ (x i)) y')
    {α : ℝ} (hα : 0 ≤ α) :
    μ.real {ω | randomizationPValue (DomMulAct (Equiv.Perm (Fin n))) (permRSquaredStat fHat)
      (fun i ↦ (Z i ω).1, fun i ↦ (Z i ω).2) ≤ α} ≤ α :=
  measureReal_iid_feature_randomizationPValue_le hZ (evalFamily ℱ)
    (measurable_pi_iff.2 fun f : ℱ ↦ hℱ f.1 f.2) hH0 hpred hfactor hα

/-- **End-to-End Level Validity under $H_0$ (Step 3 Quantile Rule, $\mathcal{F}$-Factorizing
Estimator)**: For an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ satisfying
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, any estimator $\hat{f}$ whose fitted predictions
factor measurably through $(f(X_i))_{i, f}$ and $y$, and any $\alpha \in (0, 1)$, the probability
that the observed $R^2$ exceeds the $(1 - \alpha)$ permutation quantile is at most $\alpha$. -/
theorem measureReal_iid_permRSquared_quantile_reject_le_of_evalFactor
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ f ∈ ℱ, Measurable f)
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ evalFamily ℱ (x i)) y')
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    μ.real {ω | exactPermQuantile fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2) (1 - α) <
      sampleRSquared (fHat (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2))
        (fun i ↦ (Z i ω).1) (fun i ↦ (Z i ω).2)} ≤ α := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure_left
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans
    (measureReal_iid_permRSquared_randomizationPValue_le_of_evalFactor
      hℱ hZ hH0 hpred hfactor hα0.le)
  exact randomizationPValue_le_of_exactPermQuantile_lt fHat _ _ hα0 hα1 hω

/-- **End-to-End Monte Carlo Level Validity under $H_0$ ($\mathcal{F}$-Factorizing Estimator)**:
For an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ satisfying
$H_0 : Y \perp (f(X))_{f \in \mathcal{F}}$, $B$ independent uniform draws from
$\mathrm{Perm}(\mathrm{Fin}\,n)$, and any estimator $\hat{f}$ whose fitted predictions factor
through $(f(X_i))_{i, f}$ and $y$, the $+1$-adjusted Monte Carlo permutation $p$-value
satisfies $(\mu \otimes U^{\otimes B})(p_{\mathrm{MC}} \le \alpha) \le \alpha$ for all
$\alpha \ge 0$. -/
theorem measureReal_iid_prod_permRSquared_monteCarloPValue_le_of_evalFactor
    {Ω : Type*} [MeasurableSpace Ω] {B : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : ∀ f ∈ ℱ, Measurable f)
    {Z : Fin n → Ω → 𝒳 × ℝ} {ν : Measure (𝒳 × ℝ)} {μ : Measure Ω}
    (hZ : IsIIDSample Z ν μ) (hH0 : RegressionNullHypothesis ℱ Prod.fst Prod.snd ν)
    {fHat : (Fin n → 𝒳) → (Fin n → ℝ) → (𝒳 → ℝ)}
    {predVec : (Fin n → (ℱ → ℝ)) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hpred : Measurable (fun p : (Fin n → (ℱ → ℝ)) × (Fin n → ℝ) ↦ predVec p.1 p.2))
    (hfactor : ∀ x y', (fun i ↦ fHat x y' (x i)) = predVec (fun i ↦ evalFamily ℱ (x i)) y')
    {α : ℝ} (hα : 0 ≤ α) :
    let : MeasurableSpace (DomMulAct (Equiv.Perm (Fin n))) := ⊤
    (μ.prod (Measure.pi fun _ : Fin B ↦
      uniformOn (Set.univ : Set (DomMulAct (Equiv.Perm (Fin n)))))).real
      {p : Ω × (Fin B → DomMulAct (Equiv.Perm (Fin n))) |
        monteCarloPValue (permRSquaredStat fHat)
          (fun i ↦ (Z i p.1).1, fun i ↦ (Z i p.1).2) p.2 ≤ α} ≤ α :=
  measureReal_iid_prod_feature_monteCarloPValue_le hZ (evalFamily ℱ)
    (measurable_pi_iff.2 fun f : ℱ ↦ hℱ f.1 f.2) hH0 hpred hfactor hα

end TypeIErrorControl

/-! ### 4. Small-Sample Permutation Exceedance Phenomenon -/

section SmallSampleExceedance

private lemma sum_fin_three (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

/-- **Small-sample permutation exceedance (`lines 160–167`, `378–386`)**:
Even when $Y = X^2$ is a deterministic nonlinear function of $X$ on a small sample ($n = 3$,
$x = (-1, 0, 1)$, $y = (1, 0, 1)$), an empirical quadratic risk minimizer $\hat{f}_0$ over affine
predictors $\mathcal{F}_{\mathrm{aff}} = \{u \mapsto a u + b\}$ achieves $R^2(\hat{f}_0; x, y) = 0$
on the original pairing, whereas permuting the responses by $\tau = \mathrm{swap}(0, 1)$ yields
$y_\tau = (0, 1, 1)$ and an affine empirical risk minimizer $\hat{f}_\tau$ achieving strictly
higher $R^2(\hat{f}_\tau; x, y_\tau) = 3/4 > 0$. -/
theorem exists_smallSample_permRSquared_gt :
    let ℱaff : Set (ℝ → ℝ) := {g | ∃ a b : ℝ, g = fun u ↦ a * u + b}
    ∃ (x y : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)) (fHat₀ fHatτ : ℝ → ℝ),
      (∀ i : Fin 3, y i = (x i) ^ 2) ∧
      IsEmpiricalRiskMinimizer ℱaff quadraticLoss x y fHat₀ ∧
      IsEmpiricalRiskMinimizer ℱaff quadraticLoss x (fun i ↦ y (τ i)) fHatτ ∧
      sampleRSquared fHat₀ x y = 0 ∧
      sampleRSquared fHatτ x (fun i ↦ y (τ i)) = 3 / 4 ∧
      sampleRSquared fHat₀ x y < sampleRSquared fHatτ x (fun i ↦ y (τ i)) := by
  intro ℱaff
  let x : Fin 3 → ℝ := ![-1, 0, 1]
  let y : Fin 3 → ℝ := ![1, 0, 1]
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let fHat₀ : ℝ → ℝ := fun _ ↦ (2 / 3 : ℝ)
  let fHatτ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u + (2 / 3 : ℝ)
  have h0 : sampleRSquared fHat₀ x y = 0 := by
    rw [sampleRSquared_def, Statistics.sampleMean_def, sum_fin_three, sum_fin_three, sum_fin_three]
    simp only [fHat₀, y, Fintype.card_fin, Nat.cast_ofNat, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hτ : sampleRSquared fHatτ x (fun i ↦ y (τ i)) = 3 / 4 := by
    rw [sampleRSquared_def, Statistics.sampleMean_def, sum_fin_three, sum_fin_three, sum_fin_three]
    simp only [fHatτ, x, y, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      Fintype.card_fin, Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  refine ⟨x, y, τ, fHat₀, fHatτ, ?_, ⟨⟨0, 2 / 3, by ext u; simp [fHat₀]⟩, ?_⟩,
    ⟨⟨1 / 2, 2 / 3, rfl⟩, ?_⟩, h0, hτ, by rw [h0, hτ]; norm_num⟩
  · intro i
    fin_cases i <;> simp [x, y]
  · rintro _ ⟨a, b, rfl⟩
    simp only [empiricalRisk_def, sum_fin_three, quadraticLoss_def, fHat₀, x, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    nlinarith [sq_nonneg a, sq_nonneg (b - 2 / 3)]
  · rintro _ ⟨a, b, rfl⟩
    simp only [empiricalRisk_def, sum_fin_three, quadraticLoss_def, fHatτ, x, y, τ,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 2 / 3)]

end SmallSampleExceedance

end Papers.arxiv_2305_02685
