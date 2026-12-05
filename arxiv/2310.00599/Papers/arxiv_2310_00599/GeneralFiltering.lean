module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Kon Kam King, Andrea Pandolfi,
   Marco Piretto, Matteo Ruggiero, "Approximate filtering via discrete dual processes",
   arXiv:2310.00599, https://arxiv.org/abs/2310.00599, DOI:
   https://doi.org/10.1016/j.spa.2023.104268. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00599.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Countable-Mixture Propagation, Bayes Update, and Dual Particle Approximation

Countable-mixture forward propagation, Bayesian update closure, finite-support propagation closure
for pure-death and finite-transition duals, and dual-space particle predictive approximations from
Guillaume Kon Kam King, Andrea Pandolfi, Marco Piretto, and Matteo Ruggiero, *Approximate
filtering via discrete dual processes* (`arXiv:2310.00599`, Sections 2, 3, and 6), proved under
standard Lean axioms.

## Main declarations

* `dualityMixture`: countable mixture $\sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{m}}
  g(x, \mathbf{m}, \theta)$ of duality-family densities.
* `propWeights`: forward-propagated weights
  $w'_{\mathbf{n}}(t) = \sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{m}}
  p_{\mathbf{m}, \mathbf{n}}(t; \theta)$.
* `updateRawWeights`, `pushedUpdateWeights`: pre-pushforward Bayes update weights
  $\hat{w}_{\mathbf{m}, \theta}(y)$ and fiber-summed updated weights over $t(y, \mathbf{n}) =
  \mathbf{m}$.
* `propOp_dualityMixture`, `prop_prop_and_update`, `updateOp_dualityMixture_pushed`: countable-
  mixture closure under the propagation operator $\psi_t$ and the Bayes update operator $\phi_y$.
* `propWeights_eq_zero_of_notMem_biUnion`, `propOp_sum_dualityFamilyDensity_eq_sum_biUnion`,
  `propOp_sum_dualityFamilyDensity_eq_sum_biUnion_Iic`: finite-support mixture propagation closure
  when dual transitions from each active state stay within a finite set (such as downward-closed
  pure-death processes).
* `dualParticleMixture`, `integral_dualParticleMixture`, `dualParticle_single_unbiased`,
  `dualParticleMixture_unbiased`, `dualParticleMixture_pred_unbiased`: empirical $N$-particle
  dual-space mixture density and single-particle / $N$-particle unbiasedness of the dual
  predictive estimator.

## Source correspondence

- `23.11.25_proofs.tex` (`arXiv:2310.00599`, Sections 2, 3, and 6):
  - Proposition `\ref{prop:prop&update}` (L290–370), `\eqref{forward propagation}` (L293–295),
    `\eqref{weights rearrangement after propagation}` (L299), `\eqref{update operation}`
    (L305–307): `dualityMixture`, `propWeights`, `updateRawWeights`, `propOp_dualityMixture`,
    `prop_prop_and_update`.
  - Finite-sum reduction for downward-closed / pure-death duals (L372):
    `propWeights_eq_zero_of_notMem_biUnion`, `propOp_sum_dualityFamilyDensity_eq_sum_biUnion`,
    `propOp_dualityMixture_eq_sum_biUnion`, `propOp_sum_dualityFamilyDensity_eq_sum_biUnion_Iic`.
  - Fiber-pushed update weights in `\eqref{filtering in thm}` (L429–436):
    `pushedUpdateWeights`, `updateOp_dualityMixture_pushed`.
  - Dual-space particle approximation and predictive propagation scheme (Section 6, L998–1013):
    `dualParticleMixture`, `dualParticleMixture_nonneg`, `integral_dualParticleMixture`,
    `dualParticle_single_unbiased`, `dualParticleMixture_unbiased`,
    `dualParticleMixture_pred_unbiased`.

## Formalization Notes

- In `\eqref{weights rearrangement after propagation}` (L299), the display writes $w_{\mathbf{n}}$
  inside $\sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{n}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$;
  `propWeights` uses the intended summand $w_{\mathbf{m}} p_{\mathbf{m}, \mathbf{n}}(t; \theta)$
  from the proof at L341 and `\eqref{prediction in thm}` at L424.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2310_00599

/-! ### Countable duality mixtures and propagated/updated weights -/

section MixtureWeights

variable {X Y M Θ : Type*}

/-- Countable mixture $\sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{m}} g(x, \mathbf{m}, \theta)$
of duality-family component densities. -/
def dualityMixture (h : X → M → Θ → ℝ) (π : X → ℝ) (w : M → ℝ) (θ : Θ) (x : X) : ℝ :=
  ∑' m, w m * dualityFamilyDensity h π x m θ

/-- Definitional equality for `dualityMixture`. -/
lemma dualityMixture_def (h : X → M → Θ → ℝ) (π : X → ℝ) (w : M → ℝ) (θ : Θ) :
    dualityMixture h π w θ = fun x ↦ ∑' m, w m * dualityFamilyDensity h π x m θ := by rfl

/-- Pointwise evaluation of `dualityMixture`. -/
@[simp, grind =] lemma dualityMixture_apply (h : X → M → Θ → ℝ) (π : X → ℝ) (w : M → ℝ)
    (θ : Θ) (x : X) :
    dualityMixture h π w θ x = ∑' m, w m * dualityFamilyDensity h π x m θ := by rfl

/-- Vanishing of `dualityMixture` wherever the invariant density `π` vanishes. -/
lemma dualityMixture_eq_zero_of_pi_eq_zero (h : X → M → Θ → ℝ) {π : X → ℝ} (w : M → ℝ)
    (θ : Θ) {x : X} (hπ : π x = 0) :
    dualityMixture h π w θ x = 0 := by
  simp [hπ]

/-- Forward-propagated mixture weights
$w'_{\mathbf{n}}(t) = \sum_{\mathbf{m} \in \mathcal{M}} w_{\mathbf{m}}
p_{\mathbf{m}, \mathbf{n}}(t; \theta)$ under discrete dual transition probabilities. -/
def propWeights (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ) (w : M → ℝ) (n : M) : ℝ :=
  ∑' m, w m * pDual t θ m n

/-- Definitional equality for `propWeights`. -/
lemma propWeights_def (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ) (w : M → ℝ) :
    propWeights pDual t θ w = fun n ↦ ∑' m, w m * pDual t θ m n := by rfl

/-- Pointwise evaluation of `propWeights`. -/
@[simp, grind =] lemma propWeights_apply (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ)
    (w : M → ℝ) (n : M) :
    propWeights pDual t θ w n = ∑' m, w m * pDual t θ m n := by rfl

/-- Raw normalized Bayes-updated weights
$\hat{w}_{\mathbf{m}, \theta}(y) = \frac{w_{\mathbf{m}} \mu_{\mathbf{m}, \theta}(y)}
{\sum_{\mathbf{n}} w_{\mathbf{n}} \mu_{\mathbf{n}, \theta}(y)}$ before re-indexing by $t(y, \cdot)$.
-/
def updateRawWeights [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (y : Y) (θ : Θ) (w : M → ℝ) (m : M) : ℝ :=
  (w m * componentMarginal μX f h π m θ y) /
    ∑' n, w n * componentMarginal μX f h π n θ y

/-- Definitional equality for `updateRawWeights`. -/
lemma updateRawWeights_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (y : Y) (θ : Θ) (w : M → ℝ) :
    updateRawWeights μX f h π y θ w = fun m ↦
      (w m * componentMarginal μX f h π m θ y) /
        ∑' n, w n * componentMarginal μX f h π n θ y := by rfl

/-- Pointwise evaluation of `updateRawWeights`. -/
@[simp, grind =] lemma updateRawWeights_apply [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (y : Y) (θ : Θ) (w : M → ℝ) (m : M) :
    updateRawWeights μX f h π y θ w m =
      (w m * componentMarginal μX f h π m θ y) /
        ∑' n, w n * componentMarginal μX f h π n θ y := by rfl

/-- Fiber-summed Bayes-updated weights collecting all pre-indices $\mathbf{n} \in \mathcal{M}$
with $t(y, \mathbf{n}) = \mathbf{m}$. -/
def pushedUpdateWeights [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (tMap : Y → M → M) (y : Y) (θ : Θ)
    (w : M → ℝ) (m : M) : ℝ :=
  (∑' n, (tMap y ⁻¹' {m}).indicator
    (fun k ↦ w k * componentMarginal μX f h π k θ y) n) /
    ∑' n, w n * componentMarginal μX f h π n θ y

/-- Definitional equality for `pushedUpdateWeights`. -/
lemma pushedUpdateWeights_def [MeasurableSpace X] (μX : Measure X) (f : X → Y → ℝ)
    (h : X → M → Θ → ℝ) (π : X → ℝ) (tMap : Y → M → M) (y : Y) (θ : Θ) (w : M → ℝ) :
    pushedUpdateWeights μX f h π tMap y θ w = fun m ↦
      (∑' n, (tMap y ⁻¹' {m}).indicator
        (fun k ↦ w k * componentMarginal μX f h π k θ y) n) /
        ∑' n, w n * componentMarginal μX f h π n θ y := by rfl

/-- Pointwise evaluation of `pushedUpdateWeights`. -/
@[simp, grind =] lemma pushedUpdateWeights_apply [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (tMap : Y → M → M) (y : Y) (θ : Θ)
    (w : M → ℝ) (m : M) :
    pushedUpdateWeights μX f h π tMap y θ w m =
      (∑' n, (tMap y ⁻¹' {m}).indicator
        (fun k ↦ w k * componentMarginal μX f h π k θ y) n) /
        ∑' n, w n * componentMarginal μX f h π n θ y := by rfl

/-- Fiberwise relation between `pushedUpdateWeights` and `updateRawWeights`. -/
lemma pushedUpdateWeights_eq_tsum_updateRawWeights [MeasurableSpace X] (μX : Measure X)
    (f : X → Y → ℝ) (h : X → M → Θ → ℝ) (π : X → ℝ) (tMap : Y → M → M) (y : Y) (θ : Θ)
    (w : M → ℝ) (m : M) :
    pushedUpdateWeights μX f h π tMap y θ w m =
      ∑' n, (tMap y ⁻¹' {m}).indicator (updateRawWeights μX f h π y θ w) n := by
  classical
  rw [pushedUpdateWeights_apply, ← tsum_div_const]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n ∈ tMap y ⁻¹' {m}
  · simp [hn, updateRawWeights_apply]
  · simp [hn]

/-- Reduction of `dualityMixture` to a finite sum when `w` vanishes outside `S`. -/
lemma dualityMixture_eq_sum_of_support (h : X → M → Θ → ℝ) (π : X → ℝ)
    {w : M → ℝ} {S : Finset M} (hw_supp : ∀ m, m ∉ S → w m = 0) (θ : Θ) (x : X) :
    dualityMixture h π w θ x = ∑ m ∈ S, w m * dualityFamilyDensity h π x m θ := by
  rw [dualityMixture_apply]
  exact tsum_eq_sum fun m hm ↦ by rw [hw_supp m hm, zero_mul]

/-- Reduction of `propWeights` to a finite sum when `w` vanishes outside `S`. -/
lemma propWeights_eq_sum_of_support (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ)
    {w : M → ℝ} {S : Finset M} (hw_supp : ∀ m, m ∉ S → w m = 0) (n : M) :
    propWeights pDual t θ w n = ∑ m ∈ S, w m * pDual t θ m n := by
  rw [propWeights_apply]
  exact tsum_eq_sum fun m hm ↦ by rw [hw_supp m hm, zero_mul]

/-- When `w` is supported on `S` and dual transitions from each `m ∈ S` vanish outside `B m`,
`propWeights pDual t θ w` vanishes outside `S.biUnion B`. -/
lemma propWeights_eq_zero_of_notMem_biUnion [DecidableEq M]
    (pDual : ℝ → Θ → M → M → ℝ) (t : ℝ) (θ : Θ) {w : M → ℝ}
    {S : Finset M} {B : M → Finset M}
    (hw_supp : ∀ m, m ∉ S → w m = 0)
    (hp_supp : ∀ m ∈ S, ∀ n, n ∉ B m → pDual t θ m n = 0)
    {n : M} (hn : n ∉ S.biUnion B) :
    propWeights pDual t θ w n = 0 := by
  rw [propWeights_eq_sum_of_support pDual t θ hw_supp]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hnB : n ∉ B m := fun hB ↦ hn (Finset.mem_biUnion.mpr ⟨m, hm, hB⟩)
  rw [hp_supp m hm n hnB, mul_zero]

/-- Empirical dual-space $N$-particle mixture density
$\hat{\nu}(x) = N^{-1} \sum_{r=1}^N g(x, \mathbf{m}^{(r)}, \theta)$
indexed by dual particles $\mathbf{m}^{(1)}, \dots, \mathbf{m}^{(N)} \in \mathcal{M}$. -/
def dualParticleMixture (h : X → M → Θ → ℝ) (π : X → ℝ) {N : ℕ}
    (particles : Fin N → M) (θ : Θ) (x : X) : ℝ :=
  (N : ℝ)⁻¹ * ∑ r : Fin N, dualityFamilyDensity h π x (particles r) θ

/-- Definitional equality for `dualParticleMixture`. -/
lemma dualParticleMixture_def (h : X → M → Θ → ℝ) (π : X → ℝ) {N : ℕ}
    (particles : Fin N → M) (θ : Θ) :
    dualParticleMixture h π particles θ =
      fun x ↦ (N : ℝ)⁻¹ * ∑ r : Fin N, dualityFamilyDensity h π x (particles r) θ := by rfl

/-- Pointwise evaluation of `dualParticleMixture`. -/
@[simp, grind =] lemma dualParticleMixture_apply (h : X → M → Θ → ℝ) (π : X → ℝ) {N : ℕ}
    (particles : Fin N → M) (θ : Θ) (x : X) :
    dualParticleMixture h π particles θ x =
      (N : ℝ)⁻¹ * ∑ r : Fin N, dualityFamilyDensity h π x (particles r) θ := by rfl

end MixtureWeights

/-! ### Weight conservation, integrability, and propagation/update closure -/

section CoreTheory

variable {X Y M Θ : Type*} [MeasurableSpace X]
  {μX : Measure X} {dom : Set X} {π : X → ℝ} {P : ℝ → X → X → ℝ}
  {f : X → Y → ℝ} {h : X → M → Θ → ℝ} {origin : M}
  {tMap : Y → M → M} {TMap : Y → Θ → Θ}
  {ΘFlow : ℝ → Θ → Θ} {pDual : ℝ → Θ → M → M → ℝ}

private lemma summable_of_tsum_ofReal_ne_top {α : Type*} {g : α → ℝ}
    (hg_nn : ∀ a, 0 ≤ g a) (hne : ∑' a, ENNReal.ofReal (g a) ≠ ⊤) :
    Summable g := by
  have hfn : (fun a ↦ (ENNReal.ofReal (g a)).toReal) = g :=
    funext fun a ↦ ENNReal.toReal_ofReal (hg_nn a)
  exact hfn ▸ ENNReal.summable_toReal hne

private lemma tsum_eq_toReal_tsum_ofReal {α : Type*} {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) :
    ∑' a, g a = (∑' a, ENNReal.ofReal (g a)).toReal := by
  by_cases hg : Summable g
  · rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn hg, ENNReal.toReal_ofReal (tsum_nonneg hg_nn)]
  · have htop : ∑' a, ENNReal.ofReal (g a) = ⊤ :=
      not_ne_iff.mp fun hne ↦ hg (summable_of_tsum_ofReal_ne_top hg_nn hne)
    rw [tsum_eq_zero_of_not_summable hg, htop, ENNReal.toReal_top]

private lemma integrable_of_nonneg_of_lintegral_ne_top {g : X → ℝ}
    (hmeas : AEMeasurable g μX) (hnn : ∀ x, 0 ≤ g x)
    (hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μX ≠ ⊤) :
    Integrable g μX :=
  (integrable_toReal_of_lintegral_ne_top hmeas.ennreal_ofReal hfin).congr
    (Filter.Eventually.of_forall fun x ↦ ENNReal.toReal_ofReal (hnn x))

private lemma integral_eq_toReal_lintegral_ofReal {g : X → ℝ}
    (hmeas : AEMeasurable g μX) (hnn : ∀ x, 0 ≤ g x) :
    ∫ x, g x ∂μX = (∫⁻ x, ENNReal.ofReal (g x) ∂μX).toReal := by
  by_cases hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μX = ⊤
  · rw [hfin, ENNReal.toReal_top]
    refine integral_undef fun hint ↦ ?_
    have htop := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
    rw [hfin] at htop
    exact ENNReal.ofReal_ne_top htop
  · have hint := integrable_of_nonneg_of_lintegral_ne_top hmeas hnn hfin
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]

/-- Nonnegativity of propagated weights for `t ≥ 0` and nonnegative input weights. -/
lemma propWeights_nonneg (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (n : M) :
    0 ≤ propWeights pDual t θ w n :=
  tsum_nonneg fun m ↦ mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht θ m n)

/-- Summability of the summand defining `propWeights` at each target state `n`. -/
lemma summable_mul_pDual (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (n : M) :
    Summable (fun m ↦ w m * pDual t θ m n) := by
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht θ m n)) (fun m ↦ ?_) hw_sum
  refine mul_le_of_le_one_right (hw_nonneg m) ?_
  rw [← h3.tsum_pDual t ht θ m]
  exact (h3.summable_pDual t ht θ m).le_tsum n fun k _ ↦ h3.nonneg_pDual t ht θ m k

private lemma tsum_ofReal_propWeights (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) :
    ∑' n, ENNReal.ofReal (propWeights pDual t θ w n) = ENNReal.ofReal (∑' m, w m) := by
  have hterm : ∀ n, ENNReal.ofReal (propWeights pDual t θ w n) =
      ∑' m, ENNReal.ofReal (w m * pDual t θ m n) := fun n ↦ by
    rw [propWeights_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht θ m n))
      (summable_mul_pDual h3 ht θ hw_nonneg hw_sum n)]
  simp_rw [hterm]
  rw [tsum_comm]
  have hinner : ∀ m, (∑' n, ENNReal.ofReal (w m * pDual t θ m n)) = ENNReal.ofReal (w m) := by
    intro m
    simp_rw [ENNReal.ofReal_mul (hw_nonneg m), ENNReal.tsum_mul_left,
      ← ENNReal.ofReal_tsum_of_nonneg (h3.nonneg_pDual t ht θ m) (h3.summable_pDual t ht θ m),
      h3.tsum_pDual t ht θ m, ENNReal.ofReal_one, mul_one]
  simp_rw [hinner, ← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum]

/-- Summability of `propWeights` whenever `w` is nonnegative and summable. -/
lemma summable_propWeights (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) :
    Summable (propWeights pDual t θ w) := by
  refine summable_of_tsum_ofReal_ne_top (propWeights_nonneg h3 ht θ hw_nonneg) ?_
  rw [tsum_ofReal_propWeights h3 ht θ hw_nonneg hw_sum]
  exact ENNReal.ofReal_ne_top

/-- Total mass conservation $\sum_{\mathbf{n}} w'_{\mathbf{n}}(t) = \sum_{\mathbf{m}}
w_{\mathbf{m}}$ for propagated weights. -/
lemma tsum_propWeights_eq (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) :
    ∑' n, propWeights pDual t θ w n = ∑' m, w m := by
  rw [tsum_eq_toReal_tsum_ofReal (propWeights_nonneg h3 ht θ hw_nonneg),
    tsum_ofReal_propWeights h3 ht θ hw_nonneg hw_sum,
    ENNReal.toReal_ofReal (tsum_nonneg hw_nonneg)]

/-- Unit total mass $\sum_{\mathbf{n}} w'_{\mathbf{n}}(t) = 1$ for normalized nonnegative weights.
-/
lemma tsum_propWeights (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (hw_one : ∑' m, w m = 1) :
    ∑' n, propWeights pDual t θ w n = 1 := by
  rw [tsum_propWeights_eq h3 ht θ hw_nonneg hw_sum, hw_one]

/-- Nonnegativity of `dualityMixture` under `IsIntegrableConjugateDualityFamily`. -/
lemma dualityMixture_nonneg_of_integrable (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (θ : Θ) (x : X) :
    0 ≤ dualityMixture h π w θ x :=
  tsum_nonneg fun m ↦
    mul_nonneg (hw_nonneg m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)

/-- Nonnegativity of `dualityMixture` for nonnegative weights. -/
lemma dualityMixture_nonneg (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (θ : Θ) (x : X) :
    0 ≤ dualityMixture h π w θ x :=
  dualityMixture_nonneg_of_integrable h1 (h2.toIntegrable h1) hw_nonneg θ x

/-- Vanishing of `dualityMixture` outside `dom`. -/
lemma dualityMixture_eq_zero_of_notMem (h1 : IsReversibleSignalDensity μX dom π P)
    (h : X → M → Θ → ℝ) (w : M → ℝ) (θ : Θ) {x : X} (hx : x ∉ dom) :
    dualityMixture h π w θ x = 0 :=
  dualityMixture_eq_zero_of_pi_eq_zero h w θ (h1.pi_eq_zero_of_notMem x hx)

private lemma lintegral_tsum_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    ∫⁻ x, ∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ) ∂μX =
      ENNReal.ofReal (∑' m, w m) := by
  have hmeas : ∀ m, Measurable (fun x ↦
      ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ)) := fun m ↦ by
    simp_rw [dualityFamilyDensity_apply]
    exact (((h2.measurable_h m θ).mul h1.measurable_pi).const_mul (w m)).ennreal_ofReal
  rw [lintegral_tsum fun m ↦ (hmeas m).aemeasurable]
  have hterm : ∀ m, ∫⁻ x, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ) ∂μX =
      ENNReal.ofReal (w m) := fun m ↦ by
    have hint : Integrable (fun x ↦ w m * dualityFamilyDensity h π x m θ) μX := by
      simp_rw [dualityFamilyDensity_apply]
      exact (h2.integrable_g m θ).const_mul (w m)
    have hnn : 0 ≤ᵐ[μX] fun x ↦ w m * dualityFamilyDensity h π x m θ :=
      Filter.Eventually.of_forall fun x ↦
        mul_nonneg (hw_nonneg m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    simp_rw [dualityFamilyDensity_apply, integral_const_mul, h2.integral_g m θ, mul_one]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum]

/-- Almost-everywhere summability of a countable duality mixture under
`IsIntegrableConjugateDualityFamily`. -/
lemma ae_summable_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    ∀ᵐ x ∂μX, Summable (fun m ↦ w m * dualityFamilyDensity h π x m θ) := by
  have hmeas : Measurable (fun x ↦
      ∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ)) := by
    refine Measurable.tsum fun m ↦ ?_
    simp_rw [dualityFamilyDensity_apply]
    exact (((h2.measurable_h m θ).mul h1.measurable_pi).const_mul (w m)).ennreal_ofReal
  have hfin : ∫⁻ x, ∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ) ∂μX ≠ ⊤ := by
    rw [lintegral_tsum_dualityMixture h1 h2 hw_nonneg hw_sum θ]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top hmeas hfin] with x hx
  exact summable_of_tsum_ofReal_ne_top
    (fun m ↦ mul_nonneg (hw_nonneg m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ))
    hx.ne

/-- Almost-everywhere summability of a countable duality mixture. -/
lemma ae_summable_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    ∀ᵐ x ∂μX, Summable (fun m ↦ w m * dualityFamilyDensity h π x m θ) :=
  ae_summable_dualityMixture_of_integrable h1 (h2.toIntegrable h1) hw_nonneg hw_sum θ

/-- Integrability of a countable duality mixture under `IsIntegrableConjugateDualityFamily`. -/
lemma integrable_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    Integrable (dualityMixture h π w θ) μX := by
  let F : X → ℝ≥0∞ := fun x ↦ ∑' m, ENNReal.ofReal (w m * dualityFamilyDensity h π x m θ)
  have hmeasF : Measurable F := by
    refine Measurable.tsum fun m ↦ ?_
    simp_rw [dualityFamilyDensity_apply]
    exact (((h2.measurable_h m θ).mul h1.measurable_pi).const_mul (w m)).ennreal_ofReal
  have hfin : ∫⁻ x, F x ∂μX ≠ ⊤ := by
    rw [lintegral_tsum_dualityMixture h1 h2 hw_nonneg hw_sum θ]
    exact ENNReal.ofReal_ne_top
  refine (integrable_toReal_of_lintegral_ne_top hmeasF.aemeasurable hfin).congr
    (Filter.Eventually.of_forall fun x ↦ (tsum_eq_toReal_tsum_ofReal fun m ↦
      mul_nonneg (hw_nonneg m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)).symm)

/-- Integrability of a countable duality mixture. -/
lemma integrable_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    Integrable (dualityMixture h π w θ) μX :=
  integrable_dualityMixture_of_integrable h1 (h2.toIntegrable h1) hw_nonneg hw_sum θ

/-- Integral of `dualityMixture` equals the total weight sum under
`IsIntegrableConjugateDualityFamily`. -/
lemma integral_dualityMixture_eq_tsum_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (θ : Θ) :
    ∫ x, dualityMixture h π w θ x ∂μX = ∑' m, w m := by
  have hint := integrable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ
  rw [integral_eq_toReal_lintegral_ofReal hint.aemeasurable
    (dualityMixture_nonneg_of_integrable h1 h2 hw_nonneg θ)]
  have hL : ∫⁻ x, ENNReal.ofReal (dualityMixture h π w θ x) ∂μX =
      ENNReal.ofReal (∑' m, w m) := by
    rw [← lintegral_tsum_dualityMixture h1 h2 hw_nonneg hw_sum θ]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ] with x hx
    rw [dualityMixture_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (hw_nonneg m) (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ))
      hx]
  rw [hL, ENNReal.toReal_ofReal (tsum_nonneg hw_nonneg)]

/-- Unit integral of a normalized countable duality mixture under
`IsIntegrableConjugateDualityFamily`. -/
lemma integral_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (hw_one : ∑' m, w m = 1) (θ : Θ) :
    ∫ x, dualityMixture h π w θ x ∂μX = 1 := by
  rw [integral_dualityMixture_eq_tsum_of_integrable h1 h2 hw_nonneg hw_sum θ, hw_one]

/-- Unit integral of a normalized countable duality mixture. -/
lemma integral_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (hw_one : ∑' m, w m = 1) (θ : Θ) :
    ∫ x, dualityMixture h π w θ x ∂μX = 1 :=
  integral_dualityMixture_of_integrable h1 (h2.toIntegrable h1) hw_nonneg hw_sum hw_one θ

private lemma integrable_dualityFamilyDensity_mul_trans
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) (m : M) (θ : Θ) (x' : X) :
    Integrable (fun x ↦ dualityFamilyDensity h π x m θ * P t x x') μX := by
  by_cases hx' : x' ∈ dom
  · have hrev : (fun x ↦ dualityFamilyDensity h π x m θ * P t x x') =
        fun x ↦ π x' * (h x m θ * P t x' x) := by
      ext x
      rw [dualityFamilyDensity_apply]
      calc (h x m θ * π x) * P t x x' = h x m θ * (π x * P t x x') := by ring
        _ = h x m θ * (π x' * P t x' x) := by rw [h1.reversible_everywhere ht x x']
        _ = π x' * (h x m θ * P t x' x) := by ring
    rw [hrev]
    exact (h3.integrable_h_mul_trans t ht x' hx' m θ).const_mul (π x')
  · simp [h1.trans_eq_zero_of_notMem t ht _ x' hx']

private lemma summable_pDual_mul_dualityFamilyDensity
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) (m : M) (θ : Θ) (x' : X) :
    Summable (fun n ↦ pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) := by
  by_cases hx' : x' ∈ dom
  · simp_rw [dualityFamilyDensity_apply, ← mul_assoc]
    exact (h3.summable_pDual_mul_h t ht x' hx' m θ).mul_right (π x')
  · simp [h1.pi_eq_zero_of_notMem x' hx']

private lemma lintegral_propOp_dualityMixture_eq [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    ∫⁻ x, ENNReal.ofReal (dualityMixture h π w θ x * P t x x') ∂μX =
      ∑' n, ENNReal.ofReal
        (propWeights pDual t θ w n * dualityFamilyDensity h π x' n (ΘFlow t θ)) := by
  have hP_meas : Measurable (fun x ↦ P t x x') :=
    (h1.measurable_trans t ht).comp (measurable_id.prodMk measurable_const)
  have hcongr : (∫⁻ x, ENNReal.ofReal (dualityMixture h π w θ x * P t x x') ∂μX) =
      ∫⁻ x, ∑' m, ENNReal.ofReal
        (w m * (dualityFamilyDensity h π x m θ * P t x x')) ∂μX := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ] with x hx
    rw [dualityMixture_apply, ← tsum_mul_right,
      ENNReal.ofReal_tsum_of_nonneg
        (fun m ↦ mul_nonneg (mul_nonneg (hw_nonneg m)
          (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)) (h1.nonneg_trans t ht x x'))
        (hx.mul_right (P t x x'))]
    exact tsum_congr fun m ↦ by rw [mul_assoc]
  rw [hcongr, lintegral_tsum]
  · have hterm : ∀ m, ∫⁻ x, ENNReal.ofReal
        (w m * (dualityFamilyDensity h π x m θ * P t x x')) ∂μX =
        ∑' n, ENNReal.ofReal (w m * pDual t θ m n *
          dualityFamilyDensity h π x' n (ΘFlow t θ)) := fun m ↦ by
      have hint := (integrable_dualityFamilyDensity_mul_trans h1 h3 ht m θ x').const_mul (w m)
      have hnn : 0 ≤ᵐ[μX] fun x ↦ w m * (dualityFamilyDensity h π x m θ * P t x x') :=
        Filter.Eventually.of_forall fun x ↦ mul_nonneg (hw_nonneg m)
          (mul_nonneg (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ)
            (h1.nonneg_trans t ht x x'))
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
        ← propOp_apply, propOp_dualityFamilyDensity h1 h3 ht m θ x']
      have hsum_n := summable_pDual_mul_dualityFamilyDensity h1 h3 ht m θ x'
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ mul_nonneg (hw_nonneg m) (mul_nonneg (h3.nonneg_pDual t ht.le θ m n)
          (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))))
        (hsum_n.mul_left (w m))]
      exact tsum_congr fun n ↦ by rw [mul_assoc]
    simp_rw [hterm]
    rw [tsum_comm]
    refine tsum_congr fun n ↦ ?_
    have hsum_m := (summable_mul_pDual h3 ht.le θ hw_nonneg hw_sum n).mul_right
      (dualityFamilyDensity h π x' n (ΘFlow t θ))
    rw [propWeights_apply, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht.le θ m n))
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))) hsum_m]
  · intro m
    simp_rw [dualityFamilyDensity_apply]
    exact ((((h2.measurable_h m θ).mul h1.measurable_pi).mul hP_meas).const_mul
      (w m)).ennreal_ofReal.aemeasurable

/-- Forward propagation identity $\psi_t(\sum_{\mathbf{m}} w_{\mathbf{m}} g(\cdot, \mathbf{m},
\theta))(x') = \sum_{\mathbf{n}} w'_{\mathbf{n}}(t) g(x', \mathbf{n}, \Theta_t(\theta))$ for all
`x' : X` under `IsIntegrableConjugateDualityFamily`. -/
theorem propOp_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    propOp μX P t (dualityMixture h π w θ) x' =
      dualityMixture h π (propWeights pDual t θ w) (ΘFlow t θ) x' := by
  have hP_meas : Measurable (fun x ↦ P t x x') :=
    (h1.measurable_trans t ht).comp (measurable_id.prodMk measurable_const)
  have hae_m : AEMeasurable (fun x ↦ dualityMixture h π w θ x * P t x x') μX :=
    (integrable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ).aemeasurable.mul
      hP_meas.aemeasurable
  rw [propOp_apply, integral_eq_toReal_lintegral_ofReal hae_m (fun x ↦
      mul_nonneg (dualityMixture_nonneg_of_integrable h1 h2 hw_nonneg θ x)
        (h1.nonneg_trans t ht x x')),
    lintegral_propOp_dualityMixture_eq h1 h2 h3 ht hw_nonneg hw_sum θ x',
    dualityMixture_apply, tsum_eq_toReal_tsum_ofReal (fun n ↦
      mul_nonneg (propWeights_nonneg h3 ht.le θ hw_nonneg n)
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ)))]

/-- Forward propagation identity $\psi_t(\sum_{\mathbf{m}} w_{\mathbf{m}} g(\cdot, \mathbf{m},
\theta))(x') = \sum_{\mathbf{n}} w'_{\mathbf{n}}(t) g(x', \mathbf{n}, \Theta_t(\theta))$ for all
`x' : X`. -/
theorem propOp_dualityMixture [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    propOp μX P t (dualityMixture h π w θ) x' =
      dualityMixture h π (propWeights pDual t θ w) (ΘFlow t θ) x' :=
  propOp_dualityMixture_of_integrable h1 (h2.toIntegrable h1) h3 ht hw_nonneg hw_sum θ x'

/-- Almost-everywhere summability and integrability of the propagated mixture at `x'` under
`IsIntegrableConjugateDualityFamily`. -/
lemma ae_summable_and_integrable_propOp_dualityMixture_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) :
    ∀ᵐ x' ∂μX,
      Summable (fun n ↦ propWeights pDual t θ w n *
        dualityFamilyDensity h π x' n (ΘFlow t θ)) ∧
      Integrable (fun x ↦ dualityMixture h π w θ x * P t x x') μX := by
  filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2
    (propWeights_nonneg h3 ht.le θ hw_nonneg)
    (summable_propWeights h3 ht.le θ hw_nonneg hw_sum) (ΘFlow t θ)] with x' hx'
  refine ⟨hx', integrable_of_nonneg_of_lintegral_ne_top
    ((integrable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ).aemeasurable.mul
      ((h1.measurable_trans t ht).comp (measurable_id.prodMk measurable_const)).aemeasurable)
    (fun x ↦ mul_nonneg (dualityMixture_nonneg_of_integrable h1 h2 hw_nonneg θ x)
      (h1.nonneg_trans t ht x x')) ?_⟩
  rw [lintegral_propOp_dualityMixture_eq h1 h2 h3 ht hw_nonneg hw_sum θ x',
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (propWeights_nonneg h3 ht.le θ hw_nonneg n)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))) hx']
  exact ENNReal.ofReal_ne_top

/-- Pointwise conjugacy identity $f_x(y) g(x, \mathbf{m}, \theta) =
\mu_{\mathbf{m}, \theta}(y) g(x, t(y, \mathbf{m}), T(y, \theta))$ on all of `X` under
`IsIntegrableConjugateDualityFamily`. -/
lemma mul_dualityFamilyDensity_eq_of_integrable
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (y : Y) (m : M) (θ : Θ) (x : X) :
    f x y * dualityFamilyDensity h π x m θ =
      componentMarginal μX f h π m θ y *
        dualityFamilyDensity h π x (tMap y m) (TMap y θ) := by
  by_cases hx : x ∈ dom
  · simpa [dualityFamilyDensity_apply, componentMarginal_apply] using h2.conjugate y m θ x hx
  · simp [h1.pi_eq_zero_of_notMem x hx]

/-- Decomposition of the mixture marginal likelihood into the weighted sum of component marginals
under `IsIntegrableConjugateDualityFamily`. -/
lemma summable_and_tsum_componentMarginal_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (θ : Θ) {y : Y} (hmarg : 0 < marginalLikelihood μX f (dualityMixture h π w θ) y) :
    Summable (fun n ↦ w n * componentMarginal μX f h π n θ y) ∧
      ∑' n, w n * componentMarginal μX f h π n θ y =
        marginalLikelihood μX f (dualityMixture h π w θ) y := by
  have hint_marg : Integrable (fun x ↦ f x y * dualityMixture h π w θ x) μX := by
    by_contra hnot
    rw [marginalLikelihood_apply, integral_undef hnot] at hmarg
    exact lt_irrefl 0 hmarg
  have hnn_lhs : ∀ x, 0 ≤ f x y * dualityMixture h π w θ x := fun x ↦ by
    by_cases hx : x ∈ dom
    · exact mul_nonneg (h2.nonneg_f x hx y)
        (dualityMixture_nonneg_of_integrable h1 h2 hw_nonneg θ x)
    · rw [dualityMixture_eq_zero_of_notMem h1 h w θ hx, mul_zero]
  have hL : ENNReal.ofReal (marginalLikelihood μX f (dualityMixture h π w θ) y) =
      ∑' n, ENNReal.ofReal (w n * componentMarginal μX f h π n θ y) := by
    rw [marginalLikelihood_apply,
      ofReal_integral_eq_lintegral_ofReal hint_marg (Filter.Eventually.of_forall hnn_lhs)]
    have hcongr : (∫⁻ x, ENNReal.ofReal (f x y * dualityMixture h π w θ x) ∂μX) =
        ∫⁻ x, ∑' n, ENNReal.ofReal
          (w n * (f x y * dualityFamilyDensity h π x n θ)) ∂μX := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2 hw_nonneg hw_sum θ] with x hx
      by_cases hx_dom : x ∈ dom
      · rw [dualityMixture_apply, ← tsum_mul_left,
          ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (h2.nonneg_f x hx_dom y) (mul_nonneg (hw_nonneg n)
              (dualityFamilyDensity_nonneg_of_integrable h1 h2 x n θ)))
            (hx.mul_left (f x y))]
        exact tsum_congr fun n ↦ by ring_nf
      · simp [h1.pi_eq_zero_of_notMem x hx_dom]
    rw [hcongr, lintegral_tsum]
    · refine tsum_congr fun n ↦ ?_
      have hint_n : Integrable (fun x ↦ w n * (f x y * dualityFamilyDensity h π x n θ)) μX := by
        simp_rw [dualityFamilyDensity_apply]
        exact (h2.integrable_f_mul_g y n θ).const_mul (w n)
      have hnn_n : 0 ≤ᵐ[μX] fun x ↦ w n * (f x y * dualityFamilyDensity h π x n θ) :=
        Filter.Eventually.of_forall fun x ↦ by
          by_cases hx_dom : x ∈ dom
          · exact mul_nonneg (hw_nonneg n) (mul_nonneg (h2.nonneg_f x hx_dom y)
              (dualityFamilyDensity_nonneg_of_integrable h1 h2 x n θ))
          · simp [h1.pi_eq_zero_of_notMem x hx_dom]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n, integral_const_mul]
      simp [componentMarginal_apply, dualityFamilyDensity_apply]
    · intro n
      simp_rw [dualityFamilyDensity_apply]
      exact (((h2.measurable_f y).mul ((h2.measurable_h n θ).mul h1.measurable_pi)).const_mul
        (w n)).ennreal_ofReal.aemeasurable
  have hnn_term : ∀ n, 0 ≤ w n * componentMarginal μX f h π n θ y := fun n ↦
    mul_nonneg (hw_nonneg n) (componentMarginal_nonneg_of_integrable h1 h2 n θ y)
  refine ⟨summable_of_tsum_ofReal_ne_top hnn_term (hL ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [tsum_eq_toReal_tsum_ofReal hnn_term, ← hL, ENNReal.toReal_ofReal hmarg.le]

/-- Normalization and Bayes update closure on countable duality mixtures under
`IsIntegrableConjugateDualityFamily`. -/
theorem prop_prop_and_update_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (hw_one : ∑' m, w m = 1) (θ : Θ) :
    (∀ {t : ℝ}, 0 < t →
      (∀ n, 0 ≤ propWeights pDual t θ w n) ∧
      Summable (propWeights pDual t θ w) ∧
      (∑' n, propWeights pDual t θ w n = 1) ∧
      ∀ x' : X, propOp μX P t (dualityMixture h π w θ) x' =
        dualityMixture h π (propWeights pDual t θ w) (ΘFlow t θ) x') ∧
    (∀ {y : Y}, 0 < marginalLikelihood μX f (dualityMixture h π w θ) y →
      Summable (fun n ↦ w n * componentMarginal μX f h π n θ y) ∧
      (∑' n, w n * componentMarginal μX f h π n θ y =
        marginalLikelihood μX f (dualityMixture h π w θ) y) ∧
      (∀ m, 0 ≤ updateRawWeights μX f h π y θ w m) ∧
      Summable (updateRawWeights μX f h π y θ w) ∧
      (∑' m, updateRawWeights μX f h π y θ w m = 1) ∧
      ∀ x : X, updateOp μX f y (dualityMixture h π w θ) x =
        ∑' m, updateRawWeights μX f h π y θ w m *
          dualityFamilyDensity h π x (tMap y m) (TMap y θ)) := by
  refine ⟨fun {t} ht ↦ ⟨propWeights_nonneg h3 ht.le θ hw_nonneg,
    summable_propWeights h3 ht.le θ hw_nonneg hw_sum,
    tsum_propWeights h3 ht.le θ hw_nonneg hw_sum hw_one,
    propOp_dualityMixture_of_integrable h1 h2 h3 ht hw_nonneg hw_sum θ⟩, ?_⟩
  intro y hmarg
  obtain ⟨hsum_cm, htsum_cm⟩ :=
    summable_and_tsum_componentMarginal_of_integrable h1 h2 hw_nonneg hw_sum θ hmarg
  have hraw_nn : ∀ m, 0 ≤ updateRawWeights μX f h π y θ w m := fun m ↦ by
    rw [updateRawWeights_apply, htsum_cm]
    exact div_nonneg (mul_nonneg (hw_nonneg m)
      (componentMarginal_nonneg_of_integrable h1 h2 m θ y)) hmarg.le
  have hraw_sum : Summable (updateRawWeights μX f h π y θ w) := hsum_cm.div_const _
  have hraw_one : ∑' m, updateRawWeights μX f h π y θ w m = 1 := by
    simp_rw [updateRawWeights_apply, tsum_div_const, htsum_cm, div_self hmarg.ne']
  refine ⟨hsum_cm, htsum_cm, hraw_nn, hraw_sum, hraw_one, fun x ↦ ?_⟩
  rw [updateOp_apply, dualityMixture_apply]
  have hpoint : ∀ m, updateRawWeights μX f h π y θ w m *
      dualityFamilyDensity h π x (tMap y m) (TMap y θ) =
      (f x y / marginalLikelihood μX f (dualityMixture h π w θ) y) *
        (w m * dualityFamilyDensity h π x m θ) := fun m ↦ by
    rw [updateRawWeights_apply, htsum_cm, div_mul_eq_mul_div, mul_assoc,
      ← mul_dualityFamilyDensity_eq_of_integrable h1 h2 y m θ x]
    ring
  simp_rw [hpoint, tsum_mul_left]
  ring

/-- Countable-mixture closure under forward propagation $\psi_t$ and Bayesian update $\phi_y$. -/
theorem prop_prop_and_update [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (hw_one : ∑' m, w m = 1) (θ : Θ) :
    (∀ {t : ℝ}, 0 < t →
      (∀ n, 0 ≤ propWeights pDual t θ w n) ∧
      Summable (propWeights pDual t θ w) ∧
      (∑' n, propWeights pDual t θ w n = 1) ∧
      ∀ x' : X, propOp μX P t (dualityMixture h π w θ) x' =
        dualityMixture h π (propWeights pDual t θ w) (ΘFlow t θ) x') ∧
    (∀ {y : Y}, 0 < marginalLikelihood μX f (dualityMixture h π w θ) y →
      Summable (fun n ↦ w n * componentMarginal μX f h π n θ y) ∧
      (∑' n, w n * componentMarginal μX f h π n θ y =
        marginalLikelihood μX f (dualityMixture h π w θ) y) ∧
      (∀ m, 0 ≤ updateRawWeights μX f h π y θ w m) ∧
      Summable (updateRawWeights μX f h π y θ w) ∧
      (∑' m, updateRawWeights μX f h π y θ w m = 1) ∧
      ∀ x : X, updateOp μX f y (dualityMixture h π w θ) x =
        ∑' m, updateRawWeights μX f h π y θ w m *
          dualityFamilyDensity h π x (tMap y m) (TMap y θ)) :=
  prop_prop_and_update_of_integrable h1 (h2.toIntegrable h1) h3 hw_nonneg hw_sum hw_one θ

/-- Fiber-pushed weight normalization and exact mixture update identity for all `x : X` under
`IsIntegrableConjugateDualityFamily`. -/
theorem updateOp_dualityMixture_pushed_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (θ : Θ) {y : Y} (hmarg : 0 < marginalLikelihood μX f (dualityMixture h π w θ) y) :
    (∀ m, 0 ≤ pushedUpdateWeights μX f h π tMap y θ w m) ∧
    Summable (pushedUpdateWeights μX f h π tMap y θ w) ∧
    (∑' m, pushedUpdateWeights μX f h π tMap y θ w m = 1) ∧
    ∀ x : X, updateOp μX f y (dualityMixture h π w θ) x =
      dualityMixture h π (pushedUpdateWeights μX f h π tMap y θ w) (TMap y θ) x := by
  classical
  obtain ⟨hsum_cm, htsum_cm⟩ :=
    summable_and_tsum_componentMarginal_of_integrable h1 h2 hw_nonneg hw_sum θ hmarg
  have hu_nn : ∀ n, 0 ≤ updateRawWeights μX f h π y θ w n := fun n ↦ by
    rw [updateRawWeights_apply, htsum_cm]
    exact div_nonneg (mul_nonneg (hw_nonneg n)
      (componentMarginal_nonneg_of_integrable h1 h2 n θ y)) hmarg.le
  have hu_sum : Summable (updateRawWeights μX f h π y θ w) := hsum_cm.div_const _
  have hu_one : ∑' n, updateRawWeights μX f h π y θ w n = 1 := by
    simp_rw [updateRawWeights_apply, tsum_div_const, htsum_cm, div_self hmarg.ne']
  have hfib_nn : ∀ m n, 0 ≤
      (tMap y ⁻¹' {m}).indicator (updateRawWeights μX f h π y θ w) n := fun m n ↦
    Set.indicator_nonneg (fun k _ ↦ hu_nn k) n
  have hfib_sum : ∀ m, Summable
      ((tMap y ⁻¹' {m}).indicator (updateRawWeights μX f h π y θ w)) := fun m ↦
    Summable.of_nonneg_of_le (hfib_nn m)
      (fun n ↦ Set.indicator_le_self' (fun k _ ↦ hu_nn k) n) hu_sum
  have hpush_nn : ∀ m, 0 ≤ pushedUpdateWeights μX f h π tMap y θ w m := fun m ↦ by
    rw [pushedUpdateWeights_eq_tsum_updateRawWeights]
    exact tsum_nonneg (hfib_nn m)
  have htsum_ofReal : ∑' m, ENNReal.ofReal (pushedUpdateWeights μX f h π tMap y θ w m) = 1 := by
    have hterm : ∀ m, ENNReal.ofReal (pushedUpdateWeights μX f h π tMap y θ w m) =
        ∑' n, if m = tMap y n then ENNReal.ofReal (updateRawWeights μX f h π y θ w n) else 0 := by
      intro m
      rw [pushedUpdateWeights_eq_tsum_updateRawWeights,
        ENNReal.ofReal_tsum_of_nonneg (hfib_nn m) (hfib_sum m)]
      refine tsum_congr fun n ↦ ?_
      split_ifs with htn
      · have hmem : n ∈ tMap y ⁻¹' {m} := by simp [htn]
        rw [Set.indicator_of_mem hmem]
      · have hmem : n ∉ tMap y ⁻¹' {m} := fun h ↦ htn (by simpa [eq_comm] using h)
        rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
    simp_rw [hterm]
    rw [tsum_comm]
    have hinner : ∀ n, (∑' m, if m = tMap y n then
        ENNReal.ofReal (updateRawWeights μX f h π y θ w n) else 0) =
        ENNReal.ofReal (updateRawWeights μX f h π y θ w n) :=
      fun n ↦ tsum_ite_eq (tMap y n) (fun _ ↦ _)
    simp_rw [hinner, ← ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum, hu_one, ENNReal.ofReal_one]
  have hpush_sum : Summable (pushedUpdateWeights μX f h π tMap y θ w) :=
    summable_of_tsum_ofReal_ne_top hpush_nn (htsum_ofReal ▸ ENNReal.one_ne_top)
  have hpush_one : ∑' m, pushedUpdateWeights μX f h π tMap y θ w m = 1 := by
    rw [tsum_eq_toReal_tsum_ofReal hpush_nn, htsum_ofReal, ENNReal.toReal_one]
  refine ⟨hpush_nn, hpush_sum, hpush_one, fun x ↦ ?_⟩
  have hraw_eq : updateOp μX f y (dualityMixture h π w θ) x =
      ∑' n, updateRawWeights μX f h π y θ w n *
        dualityFamilyDensity h π x (tMap y n) (TMap y θ) := by
    rw [updateOp_apply, dualityMixture_apply]
    have hpoint : ∀ n, updateRawWeights μX f h π y θ w n *
        dualityFamilyDensity h π x (tMap y n) (TMap y θ) =
        (f x y / marginalLikelihood μX f (dualityMixture h π w θ) y) *
          (w n * dualityFamilyDensity h π x n θ) := fun n ↦ by
      rw [updateRawWeights_apply, htsum_cm, div_mul_eq_mul_div, mul_assoc,
        ← mul_dualityFamilyDensity_eq_of_integrable h1 h2 y n θ x]
      ring
    simp_rw [hpoint, tsum_mul_left]
    ring
  rw [hraw_eq, dualityMixture_apply,
    tsum_eq_toReal_tsum_ofReal (fun n ↦ mul_nonneg (hu_nn n)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x (tMap y n) (TMap y θ))),
    tsum_eq_toReal_tsum_ofReal (fun m ↦ mul_nonneg (hpush_nn m)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m (TMap y θ)))]
  congr 1
  have hterm : ∀ m, ENNReal.ofReal (pushedUpdateWeights μX f h π tMap y θ w m *
      dualityFamilyDensity h π x m (TMap y θ)) =
      ∑' n, if m = tMap y n then ENNReal.ofReal (updateRawWeights μX f h π y θ w n *
        dualityFamilyDensity h π x (tMap y n) (TMap y θ)) else 0 := fun m ↦ by
    rw [ENNReal.ofReal_mul (hpush_nn m), pushedUpdateWeights_eq_tsum_updateRawWeights,
      ENNReal.ofReal_tsum_of_nonneg (hfib_nn m) (hfib_sum m), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun n ↦ ?_
    split_ifs with htn
    · have hmem : n ∈ tMap y ⁻¹' {m} := by simp [htn]
      rw [Set.indicator_of_mem hmem, ← htn, ENNReal.ofReal_mul (hu_nn n)]
    · have hmem : n ∉ tMap y ⁻¹' {m} := fun h ↦ htn (by simpa [eq_comm] using h)
      rw [Set.indicator_of_notMem hmem, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hterm]
  rw [tsum_comm]
  exact tsum_congr fun n ↦ (tsum_ite_eq (tMap y n) (fun _ ↦ _)).symm

/-- Fiber-pushed weight normalization and exact mixture update identity for all `x : X`. -/
theorem updateOp_dualityMixture_pushed [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w)
    (θ : Θ) {y : Y} (hmarg : 0 < marginalLikelihood μX f (dualityMixture h π w θ) y) :
    (∀ m, 0 ≤ pushedUpdateWeights μX f h π tMap y θ w m) ∧
    Summable (pushedUpdateWeights μX f h π tMap y θ w) ∧
    (∑' m, pushedUpdateWeights μX f h π tMap y θ w m = 1) ∧
    ∀ x : X, updateOp μX f y (dualityMixture h π w θ) x =
      dualityMixture h π (pushedUpdateWeights μX f h π tMap y θ w) (TMap y θ) x :=
  updateOp_dualityMixture_pushed_of_integrable h1 (h2.toIntegrable h1) hw_nonneg hw_sum θ hmarg

/-! ### Finite-support and downward-closed mixture propagation closure -/

/-- Finite-support mixture propagation identity: when dual transitions from each `m ∈ S` vanish
outside `B m`, forward propagation of a finite `S`-mixture produces a finite `S.biUnion B`-mixture
with weights `∑ m ∈ S, w m * pDual t θ m n`. -/
theorem propOp_sum_dualityFamilyDensity_eq_sum_biUnion [DecidableEq M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) (w : M → ℝ) (θ : Θ)
    (S : Finset M) (B : M → Finset M)
    (hp_supp : ∀ m ∈ S, ∀ n, n ∉ B m → pDual t θ m n = 0) (x' : X) :
    propOp μX P t (fun x ↦ ∑ m ∈ S, w m * dualityFamilyDensity h π x m θ) x' =
      ∑ n ∈ S.biUnion B,
        (∑ m ∈ S, w m * pDual t θ m n) * dualityFamilyDensity h π x' n (ΘFlow t θ) := by
  rw [propOp_apply]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S fun m _ ↦ by
    simp_rw [mul_assoc]
    exact (integrable_dualityFamilyDensity_mul_trans h1 h3 ht m θ x').const_mul (w m)]
  have hterm : ∀ m ∈ S,
      (∫ x, w m * dualityFamilyDensity h π x m θ * P t x x' ∂μX) =
        ∑ n ∈ S.biUnion B,
          (w m * pDual t θ m n) * dualityFamilyDensity h π x' n (ΘFlow t θ) := by
    intro m hm
    simp_rw [mul_assoc]
    rw [integral_const_mul, ← propOp_apply, propOp_dualityFamilyDensity h1 h3 ht m θ x',
      tsum_eq_sum fun n hn ↦ by
        have hnB : n ∉ B m := fun hB ↦ hn (Finset.mem_biUnion.mpr ⟨m, hm, hB⟩)
        rw [hp_supp m hm n hnB, zero_mul],
      Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]

/-- Finite-support propagation closure for `dualityMixture` and `propWeights`. -/
theorem propOp_dualityMixture_eq_sum_biUnion [DecidableEq M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (θ : Θ)
    {S : Finset M} {B : M → Finset M}
    (hw_supp : ∀ m, m ∉ S → w m = 0)
    (hp_supp : ∀ m ∈ S, ∀ n, n ∉ B m → pDual t θ m n = 0) (x' : X) :
    propOp μX P t (dualityMixture h π w θ) x' =
      ∑ n ∈ S.biUnion B,
        propWeights pDual t θ w n * dualityFamilyDensity h π x' n (ΘFlow t θ) := by
  have hmix : dualityMixture h π w θ = fun x ↦ ∑ m ∈ S, w m * dualityFamilyDensity h π x m θ :=
    funext (dualityMixture_eq_sum_of_support h π hw_supp θ)
  rw [hmix, propOp_sum_dualityFamilyDensity_eq_sum_biUnion h1 h3 ht w θ S B hp_supp x']
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [propWeights_eq_sum_of_support pDual t θ hw_supp n]

/-- Pure-death / downward-closed finite-sum propagation reduction: when dual transitions give
nonzero mass only to states `n ≤ m` in a locally finite lower-bounded preorder, forward
propagation of a finite `S`-mixture reduces to a finite sum over `S.biUnion Finset.Iic`. -/
theorem propOp_sum_dualityFamilyDensity_eq_sum_biUnion_Iic
    [Preorder M] [LocallyFiniteOrderBot M] [DecidableEq M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) (w : M → ℝ) (θ : Θ) (S : Finset M)
    (hp_down : ∀ m ∈ S, ∀ n, ¬ n ≤ m → pDual t θ m n = 0) (x' : X) :
    propOp μX P t (fun x ↦ ∑ m ∈ S, w m * dualityFamilyDensity h π x m θ) x' =
      ∑ n ∈ S.biUnion Finset.Iic,
        (∑ m ∈ S, w m * pDual t θ m n) * dualityFamilyDensity h π x' n (ΘFlow t θ) :=
  propOp_sum_dualityFamilyDensity_eq_sum_biUnion h1 h3 ht w θ S Finset.Iic
    (fun m hm n hn ↦ hp_down m hm n (by simpa using hn)) x'

/-! ### Dual-space particle predictive estimator and unbiasedness -/

/-- Pointwise nonnegativity of `dualParticleMixture` under `IsIntegrableConjugateDualityFamily`. -/
lemma dualParticleMixture_nonneg_of_integrable
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (particles : Fin N → M) (θ : Θ) (x : X) :
    0 ≤ dualParticleMixture h π particles θ x := by
  rw [dualParticleMixture_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun r _ ↦ dualityFamilyDensity_nonneg_of_integrable h1 h2 x (particles r) θ)

/-- Pointwise nonnegativity of `dualParticleMixture`. -/
lemma dualParticleMixture_nonneg
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (particles : Fin N → M) (θ : Θ) (x : X) :
    0 ≤ dualParticleMixture h π particles θ x :=
  dualParticleMixture_nonneg_of_integrable h1 (h2.toIntegrable h1) particles θ x

/-- Integrability of `dualParticleMixture` against `μX` under
`IsIntegrableConjugateDualityFamily`. -/
lemma integrable_dualParticleMixture_of_integrable
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (particles : Fin N → M) (θ : Θ) :
    Integrable (dualParticleMixture h π particles θ) μX := by
  rw [dualParticleMixture_def]
  refine (integrable_finsetSum Finset.univ fun r _ ↦ ?_).const_mul (N : ℝ)⁻¹
  simp_rw [dualityFamilyDensity_apply]
  exact h2.integrable_g (particles r) θ

/-- Integrability of `dualParticleMixture` against `μX`. -/
lemma integrable_dualParticleMixture
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (particles : Fin N → M) (θ : Θ) :
    Integrable (dualParticleMixture h π particles θ) μX :=
  integrable_dualParticleMixture_of_integrable (h2.toIntegrable h1) particles θ

/-- Unit total mass $\int_{\mathcal{X}} \hat{\nu}(x)\,\mathrm{d}\mu_{\mathcal{X}}(x) = 1$ of
`dualParticleMixture` for `0 < N` under `IsIntegrableConjugateDualityFamily`. -/
theorem integral_dualParticleMixture_of_integrable
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (hN : 0 < N) (particles : Fin N → M) (θ : Θ) :
    ∫ x, dualParticleMixture h π particles θ x ∂μX = 1 := by
  rw [dualParticleMixture_def]
  simp_rw [integral_const_mul]
  rw [integral_finsetSum Finset.univ fun r _ ↦ by
      simp_rw [dualityFamilyDensity_apply]
      exact h2.integrable_g (particles r) θ]
  have hterm : ∀ r : Fin N, ∫ x, dualityFamilyDensity h π x (particles r) θ ∂μX = 1 := fun r ↦ by
    simp_rw [dualityFamilyDensity_apply]
    exact h2.integral_g (particles r) θ
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Unit total mass $\int_{\mathcal{X}} \hat{\nu}(x)\,\mathrm{d}\mu_{\mathcal{X}}(x) = 1$ of
`dualParticleMixture` for `0 < N`. -/
theorem integral_dualParticleMixture
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {N : ℕ} (hN : 0 < N) (particles : Fin N → M) (θ : Θ) :
    ∫ x, dualParticleMixture h π particles θ x ∂μX = 1 :=
  integral_dualParticleMixture_of_integrable (h2.toIntegrable h1) hN particles θ

private lemma ofReal_dualParticle_single_tsum_eq
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    ∑' m, ENNReal.ofReal
        (w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) =
      ∑' n, ENNReal.ofReal
        (propWeights pDual t θ w n * dualityFamilyDensity h π x' n (ΘFlow t θ)) := by
  have hterm : ∀ m, ENNReal.ofReal
      (w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) =
      ∑' n, ENNReal.ofReal
        (w m * pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) := fun m ↦ by
    have hsum_n := summable_pDual_mul_dualityFamilyDensity h1 h3 ht m θ x'
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (hw_nonneg m) (mul_nonneg (h3.nonneg_pDual t ht.le θ m n)
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))))
      (hsum_n.mul_left (w m))]
    exact tsum_congr fun n ↦ by rw [mul_assoc]
  simp_rw [hterm]
  rw [tsum_comm]
  refine tsum_congr fun n ↦ ?_
  have hsum_m := (summable_mul_pDual h3 ht.le θ hw_nonneg hw_sum n).mul_right
    (dualityFamilyDensity h π x' n (ΘFlow t θ))
  rw [propWeights_apply, ← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht.le θ m n))
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))) hsum_m]

/-- Almost-everywhere summability of the single-particle two-stage dual expectation series under
`IsIntegrableConjugateDualityFamily`. -/
lemma ae_summable_dualParticle_single_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) :
    ∀ᵐ x' ∂μX, Summable (fun m ↦
      w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) := by
  filter_upwards [ae_summable_dualityMixture_of_integrable h1 h2
    (propWeights_nonneg h3 ht.le θ hw_nonneg)
    (summable_propWeights h3 ht.le θ hw_nonneg hw_sum) (ΘFlow t θ)] with x' hx'
  refine summable_of_tsum_ofReal_ne_top (fun m ↦ mul_nonneg (hw_nonneg m)
    (tsum_nonneg fun n ↦ mul_nonneg (h3.nonneg_pDual t ht.le θ m n)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ)))) ?_
  rw [ofReal_dualParticle_single_tsum_eq h1 h2 h3 ht hw_nonneg hw_sum θ x',
    ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (propWeights_nonneg h3 ht.le θ hw_nonneg n)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))) hx']
  exact ENNReal.ofReal_ne_top

/-- Almost-everywhere summability of the single-particle two-stage dual expectation series. -/
lemma ae_summable_dualParticle_single [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) :
    ∀ᵐ x' ∂μX, Summable (fun m ↦
      w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) :=
  ae_summable_dualParticle_single_of_integrable h1 (h2.toIntegrable h1) h3 ht hw_nonneg hw_sum θ

/-- Single-particle predictive unbiasedness under `IsIntegrableConjugateDualityFamily`: drawing
$\mathbf{m} \sim w$ and propagating $\mathbf{n} \sim p_{\mathbf{m}, \cdot}(t; \theta)$ yields an
unbiased estimator $g(x', \mathbf{n}, \Theta_t(\theta))$ of $\psi_t(\sum_{\mathbf{m}}
w_{\mathbf{m}} g(\cdot, \mathbf{m}, \theta))(x')$. -/
theorem dualParticle_single_unbiased_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    (∑' m, w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) =
      propOp μX P t (dualityMixture h π w θ) x' := by
  rw [propOp_dualityMixture_of_integrable h1 h2 h3 ht hw_nonneg hw_sum θ x',
    dualityMixture_apply,
    tsum_eq_toReal_tsum_ofReal (fun m ↦ mul_nonneg (hw_nonneg m)
      (tsum_nonneg fun n ↦ mul_nonneg (h3.nonneg_pDual t ht.le θ m n)
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ)))),
    tsum_eq_toReal_tsum_ofReal (fun n ↦ mul_nonneg (propWeights_nonneg h3 ht.le θ hw_nonneg n)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ))),
    ofReal_dualParticle_single_tsum_eq h1 h2 h3 ht hw_nonneg hw_sum θ x']

/-- Single-particle predictive unbiasedness: drawing $\mathbf{m} \sim w$ and propagating
$\mathbf{n} \sim p_{\mathbf{m}, \cdot}(t; \theta)$ yields an unbiased estimator
$g(x', \mathbf{n}, \Theta_t(\theta))$ of $\psi_t(\sum_{\mathbf{m}} w_{\mathbf{m}}
g(\cdot, \mathbf{m}, \theta))(x')$. -/
theorem dualParticle_single_unbiased [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (θ : Θ) (x' : X) :
    (∑' m, w m * ∑' n, pDual t θ m n * dualityFamilyDensity h π x' n (ΘFlow t θ)) =
      propOp μX P t (dualityMixture h π w θ) x' :=
  dualParticle_single_unbiased_of_integrable h1 (h2.toIntegrable h1) h3 ht hw_nonneg hw_sum θ x'

private lemma tsum_fin_ofReal_prod_eq_one_gen :
    ∀ {N : ℕ} {q : Fin N → M → ℝ},
      (∀ r m, 0 ≤ q r m) → (∀ r, Summable (q r)) → (∀ r, ∑' m, q r m = 1) →
      ∑' v : Fin N → M, ∏ r : Fin N, ENNReal.ofReal (q r (v r)) = 1
  | 0, _, _, _, _ => by simp
  | N + 1, q, hq_nn, hq_sum, hq_one => by
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ M)).tsum_eq, tsum_prod']
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left,
      tsum_fin_ofReal_prod_eq_one_gen (q := fun r ↦ q r.succ)
        (fun r ↦ hq_nn r.succ) (fun r ↦ hq_sum r.succ) (fun r ↦ hq_one r.succ),
      mul_one, ← ENNReal.ofReal_tsum_of_nonneg (hq_nn 0) (hq_sum 0), hq_one 0, ENNReal.ofReal_one]

private lemma tsum_fin_ofReal_prod_coord_gen (φ : M → ℝ≥0∞) :
    ∀ {N : ℕ} {q : Fin N → M → ℝ},
      (∀ r m, 0 ≤ q r m) → (∀ r, Summable (q r)) → (∀ r, ∑' m, q r m = 1) →
      ∀ r₀ : Fin N,
        (∑' v : Fin N → M, (∏ r : Fin N, ENNReal.ofReal (q r (v r))) * φ (v r₀)) =
          ∑' m : M, ENNReal.ofReal (q r₀ m) * φ m
  | 0, _, _, _, _, r₀ => Fin.elim0 r₀
  | N + 1, q, hq_nn, hq_sum, hq_one, r₀ => by
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ M)).tsum_eq, tsum_prod']
    refine Fin.cases ?_ (fun r ↦ ?_) r₀
    · have hrearr : ∀ (m : M) (v : Fin N → M),
          (∏ i : Fin (N + 1), ENNReal.ofReal (q i (Fin.consEquiv (fun _ ↦ M) (m, v) i))) *
            φ (Fin.consEquiv (fun _ ↦ M) (m, v) 0) =
          (ENNReal.ofReal (q 0 m) * φ m) * ∏ i : Fin N, ENNReal.ofReal (q i.succ (v i)) := by
        intro m v
        rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        ring
      simp_rw [hrearr, ENNReal.tsum_mul_left,
        tsum_fin_ofReal_prod_eq_one_gen (q := fun i ↦ q i.succ)
          (fun i ↦ hq_nn i.succ) (fun i ↦ hq_sum i.succ) (fun i ↦ hq_one i.succ),
        mul_one]
    · have hrearr : ∀ (m : M) (v : Fin N → M),
          (∏ i : Fin (N + 1), ENNReal.ofReal (q i (Fin.consEquiv (fun _ ↦ M) (m, v) i))) *
            φ (Fin.consEquiv (fun _ ↦ M) (m, v) r.succ) =
          ENNReal.ofReal (q 0 m) * ((∏ i : Fin N, ENNReal.ofReal (q i.succ (v i))) * φ (v r)) := by
        intro m v
        rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        ring
      simp_rw [hrearr, ENNReal.tsum_mul_left,
        tsum_fin_ofReal_prod_coord_gen φ (q := fun i ↦ q i.succ)
          (fun i ↦ hq_nn i.succ) (fun i ↦ hq_sum i.succ) (fun i ↦ hq_one i.succ) r,
        ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (hq_nn 0) (hq_sum 0), hq_one 0,
        ENNReal.ofReal_one, one_mul]

private lemma tsum_fin_twoStage_eq_prod_propWeights
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 ≤ t) (θ : Θ) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) :
    ∀ (N : ℕ) (nVec : Fin N → M),
      (∑' mVec : Fin N → M,
        ∏ r : Fin N, ENNReal.ofReal (w (mVec r) * pDual t θ (mVec r) (nVec r))) =
      ∏ r : Fin N, ENNReal.ofReal (propWeights pDual t θ w (nVec r))
  | 0, _ => by simp
  | N + 1, nVec => by
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) ↦ M)).tsum_eq, tsum_prod']
    simp_rw [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left,
      tsum_fin_twoStage_eq_prod_propWeights h3 ht θ hw_nonneg hw_sum N (fun r ↦ nVec r.succ),
      ENNReal.tsum_mul_right]
    rw [propWeights_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ mul_nonneg (hw_nonneg m) (h3.nonneg_pDual t ht θ m (nVec 0)))
      (summable_mul_pDual h3 ht θ hw_nonneg hw_sum (nVec 0))]

/-- Direct $N$-particle mixture unbiasedness under `IsIntegrableConjugateDualityFamily`: drawing
$\mathbf{m}^{(1)}, \dots, \mathbf{m}^{(N)}$ independently from a normalized weight distribution
$w$ makes `dualParticleMixture` an unbiased estimator of `dualityMixture`. -/
theorem dualParticleMixture_unbiased_of_integrable
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (hw_one : ∑' m, w m = 1)
    {N : ℕ} (hN : 0 < N) (θ : Θ) (x : X) :
    (∑' mVec : Fin N → M,
      (∏ r : Fin N, w (mVec r)) * dualParticleMixture h π mVec θ x) =
      dualityMixture h π w θ x := by
  rw [tsum_eq_toReal_tsum_ofReal (fun mVec ↦ mul_nonneg
      (Finset.prod_nonneg fun r _ ↦ hw_nonneg (mVec r))
      (dualParticleMixture_nonneg_of_integrable h1 h2 mVec θ x)),
    dualityMixture_apply,
    tsum_eq_toReal_tsum_ofReal (fun m ↦ mul_nonneg (hw_nonneg m)
      (dualityFamilyDensity_nonneg_of_integrable h1 h2 x m θ))]
  congr 1
  have hterm : ∀ mVec : Fin N → M,
      ENNReal.ofReal ((∏ r : Fin N, w (mVec r)) * dualParticleMixture h π mVec θ x) =
        ENNReal.ofReal (N : ℝ)⁻¹ * ∑ r₀ : Fin N,
          (∏ r : Fin N, ENNReal.ofReal (w (mVec r))) *
            ENNReal.ofReal (dualityFamilyDensity h π x (mVec r₀) θ) := fun mVec ↦ by
    rw [dualParticleMixture_apply, ← mul_assoc, mul_comm (∏ r : Fin N, w (mVec r)) (N : ℝ)⁻¹,
      mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)), Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun r₀ _ ↦ mul_nonneg
        (Finset.prod_nonneg fun r _ ↦ hw_nonneg (mVec r))
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x (mVec r₀) θ)]
    congr 1
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ ↦ hw_nonneg (mVec r)),
      ENNReal.ofReal_prod_of_nonneg fun r _ ↦ hw_nonneg (mVec r)]
  simp_rw [hterm, ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (f := fun (r₀ : Fin N) (mVec : Fin N → M) ↦
      (∏ r : Fin N, ENNReal.ofReal (w (mVec r))) *
        ENNReal.ofReal (dualityFamilyDensity h π x (mVec r₀) θ))
      (fun _ _ ↦ CompleteLattice.summable),
    tsum_fin_ofReal_prod_coord_gen (fun m ↦ ENNReal.ofReal (dualityFamilyDensity h π x m θ))
      (q := fun _ ↦ w) (fun _ ↦ hw_nonneg) (fun _ ↦ hw_sum) (fun _ ↦ hw_one),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hcancel : ENNReal.ofReal (N : ℝ)⁻¹ * (N : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), ENNReal.ofReal_one]
  rw [hcancel, one_mul]
  exact tsum_congr fun m ↦ (ENNReal.ofReal_mul (hw_nonneg m)).symm

/-- Direct $N$-particle mixture unbiasedness: drawing $\mathbf{m}^{(1)}, \dots, \mathbf{m}^{(N)}$
independently from a normalized weight distribution $w$ makes `dualParticleMixture` an unbiased
estimator of `dualityMixture`. -/
theorem dualParticleMixture_unbiased
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m) (hw_sum : Summable w) (hw_one : ∑' m, w m = 1)
    {N : ℕ} (hN : 0 < N) (θ : Θ) (x : X) :
    (∑' mVec : Fin N → M,
      (∏ r : Fin N, w (mVec r)) * dualParticleMixture h π mVec θ x) =
      dualityMixture h π w θ x :=
  dualParticleMixture_unbiased_of_integrable h1 (h2.toIntegrable h1) hw_nonneg hw_sum hw_one
    hN θ x

/-- Two-stage $N$-particle predictive unbiasedness under `IsIntegrableConjugateDualityFamily`:
sampling $\mathbf{m}^{(r)} \overset{\mathrm{iid}}{\sim} w$ and propagating
$\mathbf{n}^{(r)} \sim p_{\mathbf{m}^{(r)}, \cdot}(t; \theta)$ yields an unbiased estimator
`dualParticleMixture h π nVec (ΘFlow t θ) x'` of $\psi_t(\sum_{\mathbf{m}} w_{\mathbf{m}}
g(\cdot, \mathbf{m}, \theta))(x')$. -/
theorem dualParticleMixture_pred_unbiased_of_integrable [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsIntegrableConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (hw_one : ∑' m, w m = 1)
    {N : ℕ} (hN : 0 < N) (θ : Θ) (x' : X) :
    (∑' mVec : Fin N → M, ∑' nVec : Fin N → M,
      (∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
        dualParticleMixture h π nVec (ΘFlow t θ) x') =
      propOp μX P t (dualityMixture h π w θ) x' := by
  have hwP_nn := propWeights_nonneg h3 ht.le θ hw_nonneg
  have hwP_sum := summable_propWeights h3 ht.le θ hw_nonneg hw_sum
  have hwP_one := tsum_propWeights h3 ht.le θ hw_nonneg hw_sum hw_one
  rw [propOp_dualityMixture_of_integrable h1 h2 h3 ht hw_nonneg hw_sum θ x',
    ← dualParticleMixture_unbiased_of_integrable h1 h2 hwP_nn hwP_sum hwP_one hN (ΘFlow t θ) x']
  have hprod_nn : ∀ (mVec nVec : Fin N → M),
      0 ≤ ∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r) := fun mVec nVec ↦
    Finset.prod_nonneg fun r _ ↦
      mul_nonneg (hw_nonneg (mVec r)) (h3.nonneg_pDual t ht.le θ (mVec r) (nVec r))
  have hdpm_nn : ∀ nVec : Fin N → M, 0 ≤ dualParticleMixture h π nVec (ΘFlow t θ) x' :=
    fun nVec ↦ dualParticleMixture_nonneg_of_integrable h1 h2 nVec (ΘFlow t θ) x'
  rw [tsum_eq_toReal_tsum_ofReal (fun mVec ↦ tsum_nonneg fun nVec ↦
      mul_nonneg (hprod_nn mVec nVec) (hdpm_nn nVec)),
    tsum_eq_toReal_tsum_ofReal (fun nVec ↦ mul_nonneg
      (Finset.prod_nonneg fun r _ ↦ hwP_nn (nVec r)) (hdpm_nn nVec))]
  congr 1
  have hinner_sum : ∀ mVec : Fin N → M,
      Summable (fun nVec : Fin N → M ↦
        (∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
          dualParticleMixture h π nVec (ΘFlow t θ) x') := fun mVec ↦ by
    refine summable_of_tsum_ofReal_ne_top (fun nVec ↦ mul_nonneg (hprod_nn mVec nVec)
      (hdpm_nn nVec)) ?_
    have hle : ∀ nVec : Fin N → M,
        ENNReal.ofReal ((∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
          dualParticleMixture h π nVec (ΘFlow t θ) x') =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∏ r : Fin N, w (mVec r)) *
          ∑ r₀ : Fin N, (∏ r : Fin N, ENNReal.ofReal (pDual t θ (mVec r) (nVec r))) *
            ENNReal.ofReal (dualityFamilyDensity h π x' (nVec r₀) (ΘFlow t θ)) := fun nVec ↦ by
      have hre : (∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
          dualParticleMixture h π nVec (ΘFlow t θ) x' =
          ((N : ℝ)⁻¹ * ∏ r : Fin N, w (mVec r)) *
            ((∏ r : Fin N, pDual t θ (mVec r) (nVec r)) *
              ∑ r₀ : Fin N, dualityFamilyDensity h π x' (nVec r₀) (ΘFlow t θ)) := by
        rw [dualParticleMixture_apply, Finset.prod_mul_distrib]
        ring
      rw [hre, ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
          (Finset.prod_nonneg fun r _ ↦ hw_nonneg (mVec r))),
        Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun r₀ _ ↦ mul_nonneg
          (Finset.prod_nonneg fun r _ ↦ h3.nonneg_pDual t ht.le θ (mVec r) (nVec r))
          (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' (nVec r₀) (ΘFlow t θ))]
      congr 1
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ ↦
          h3.nonneg_pDual t ht.le θ (mVec r) (nVec r)),
        ENNReal.ofReal_prod_of_nonneg fun r _ ↦ h3.nonneg_pDual t ht.le θ (mVec r) (nVec r)]
    simp_rw [hle, ENNReal.tsum_mul_left,
      Summable.tsum_finsetSum (f := fun (r₀ : Fin N) (nVec : Fin N → M) ↦
        (∏ r : Fin N, ENNReal.ofReal (pDual t θ (mVec r) (nVec r))) *
          ENNReal.ofReal (dualityFamilyDensity h π x' (nVec r₀) (ΘFlow t θ)))
        (fun _ _ ↦ CompleteLattice.summable),
      tsum_fin_ofReal_prod_coord_gen
        (fun n ↦ ENNReal.ofReal (dualityFamilyDensity h π x' n (ΘFlow t θ)))
        (q := fun r ↦ pDual t θ (mVec r))
        (fun r ↦ h3.nonneg_pDual t ht.le θ (mVec r))
        (fun r ↦ h3.summable_pDual t ht.le θ (mVec r))
        (fun r ↦ h3.tsum_pDual t ht.le θ (mVec r))]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun r₀ _ ↦ ?_)
    have hmul_eq : (fun n : M ↦ ENNReal.ofReal (pDual t θ (mVec r₀) n) *
        ENNReal.ofReal (dualityFamilyDensity h π x' n (ΘFlow t θ))) =
        fun n : M ↦ ENNReal.ofReal
          (pDual t θ (mVec r₀) n * dualityFamilyDensity h π x' n (ΘFlow t θ)) :=
      funext fun n ↦ (ENNReal.ofReal_mul (h3.nonneg_pDual t ht.le θ (mVec r₀) n)).symm
    rw [hmul_eq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (h3.nonneg_pDual t ht.le θ (mVec r₀) n)
        (dualityFamilyDensity_nonneg_of_integrable h1 h2 x' n (ΘFlow t θ)))
      (summable_pDual_mul_dualityFamilyDensity h1 h3 ht (mVec r₀) θ x')]
    exact ENNReal.ofReal_ne_top
  have hstep : ∀ mVec : Fin N → M,
      ENNReal.ofReal (∑' nVec : Fin N → M,
        (∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
          dualParticleMixture h π nVec (ΘFlow t θ) x') =
      ∑' nVec : Fin N → M,
        (∏ r : Fin N, ENNReal.ofReal (w (mVec r) * pDual t θ (mVec r) (nVec r))) *
          ENNReal.ofReal (dualParticleMixture h π nVec (ΘFlow t θ) x') := fun mVec ↦ by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun nVec ↦ mul_nonneg (hprod_nn mVec nVec) (hdpm_nn nVec)) (hinner_sum mVec)]
    refine tsum_congr fun nVec ↦ ?_
    rw [ENNReal.ofReal_mul (hprod_nn mVec nVec), ENNReal.ofReal_prod_of_nonneg
      fun r _ ↦ mul_nonneg (hw_nonneg (mVec r)) (h3.nonneg_pDual t ht.le θ (mVec r) (nVec r))]
  simp_rw [hstep]
  rw [tsum_comm]
  refine tsum_congr fun nVec ↦ ?_
  rw [ENNReal.tsum_mul_right,
    tsum_fin_twoStage_eq_prod_propWeights h3 ht.le θ hw_nonneg hw_sum N nVec,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun r _ ↦ hwP_nn (nVec r)),
    ENNReal.ofReal_prod_of_nonneg fun r _ ↦ hwP_nn (nVec r)]

/-- Two-stage $N$-particle predictive unbiasedness: sampling
$\mathbf{m}^{(r)} \overset{\mathrm{iid}}{\sim} w$ and propagating
$\mathbf{n}^{(r)} \sim p_{\mathbf{m}^{(r)}, \cdot}(t; \theta)$ yields an unbiased estimator
`dualParticleMixture h π nVec (ΘFlow t θ) x'` of $\psi_t(\sum_{\mathbf{m}} w_{\mathbf{m}}
g(\cdot, \mathbf{m}, \theta))(x')$. -/
theorem dualParticleMixture_pred_unbiased [Countable M]
    (h1 : IsReversibleSignalDensity μX dom π P)
    (h2 : IsConjugateDualityFamily μX dom π f h origin tMap TMap)
    (h3 : IsDiscreteDualProcess μX dom P h ΘFlow pDual)
    {t : ℝ} (ht : 0 < t) {w : M → ℝ} (hw_nonneg : ∀ m, 0 ≤ w m)
    (hw_sum : Summable w) (hw_one : ∑' m, w m = 1)
    {N : ℕ} (hN : 0 < N) (θ : Θ) (x' : X) :
    (∑' mVec : Fin N → M, ∑' nVec : Fin N → M,
      (∏ r : Fin N, w (mVec r) * pDual t θ (mVec r) (nVec r)) *
        dualParticleMixture h π nVec (ΘFlow t θ) x') =
      propOp μX P t (dualityMixture h π w θ) x' :=
  dualParticleMixture_pred_unbiased_of_integrable h1 (h2.toIntegrable h1) h3 ht hw_nonneg
    hw_sum hw_one hN θ x'

end CoreTheory

end Papers.arxiv_2310_00599

end
