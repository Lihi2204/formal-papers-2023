module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12652.StochasticIterates
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inductive Measurability and Square-Integrability for Algorithm 2 (FedDRO)

Establishes inductive `StronglyMeasurable` and $L^2$-`Integrable` regularity for all client and
client-averaged iterates, composite objective values and gradients, inner-embedding tracking errors,
client drifts, and conditional/stochastic compositional gradients of Algorithm 2 (`FedDRO`) under
`StochLipAssump` and `BoundedVarAssump` (Sec. 4.2 and App. G of arXiv:2311.12652v1) under standard
Lean axioms.

## Main declarations

* `stronglyMeasurable_clientAverage`, `integrable_inner_of_sq`, `integrable_norm_add_sq`,
  `integrable_norm_sub_sq`, `integrable_norm_smul_sq`, `integrable_norm_clientAverage_sq`,
  `integrable_of_norm_sq`, `integral_norm_add_sq_le`, `integral_norm_sub_mean_sq_le`,
  `measurable_pi_apply₂`, `integrable_pi_apply₂`, `integral_pi_apply₂`: $L^2$-integrability and
  iterated `Measure.pi` evaluation helpers.
* `fedDROXNextPair`, `fedDROXNextPair_def`, `fedDROX_succ_eq_nextPair`,
  `integrable_fedDROStepMeasure_h`, `integrable_fedDROStepMeasure_g`,
  `integral_fedDROStepMeasure_h`, `integral_fedDROStepMeasure_g`: pre-embedding step transition and
  single-step product-measure expectation projections.
* `stronglyMeasurable_fedDROX`, `stronglyMeasurable_fedDROY`, `stronglyMeasurable_fedDROBarX`,
  `stronglyMeasurable_fedDROBarY`, `integrable_norm_fedDROX_sq`, `integrable_norm_fedDROY_sq`,
  `integrable_norm_fedDROBarX_sq`, `integrable_norm_fedDROBarY_sq`,
  `integrable_fedCompositeObj_barX`, `integrable_norm_grad_fedCompositeObj_sq`,
  `integrable_norm_tracking_sq`, `integrable_norm_drift_sq`, `stronglyMeasurable_fedDROGradPhiCond`,
  `integrable_norm_gradPhiCond_sq`, `integrable_norm_gradPhiCond_avg_sq`,
  `stronglyMeasurable_fedDROGradPhiStoch`, `integrable_norm_gradPhiStoch_sq`,
  `integrable_norm_gradPhiStoch_avg_sq`, `integrable_norm_gradPhiStoch_sub_avg_sq`.

## Source correspondence

* Sec. 4.2, Alg. 2, Eqs. (6)–(7), & App. G, Eq. (18), Lemmas G.3–G.5.
* Source discrepancies: None in this module.
-/

@[expose] public section

open MeasureTheory TopologicalSpace
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

universe u₁ u₂

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure

/-! ## Inductive `StronglyMeasurable` and `L^2` Regularity -/

private lemma sm_uncurry {Ω α β ι : Type*} [TopologicalSpace ι] [MeasurableSpace ι]
    [BorelSpace ι] [PseudoMetrizableSpace ι] [TopologicalSpace β]
    [MeasurableSpace Ω] [MeasurableSpace α] {u : ι → α → β}
    (hu : StronglyMeasurable (Function.uncurry u)) {X : Ω → ι} (hX : StronglyMeasurable X)
    {Y : Ω → α} (hY : Measurable Y) : StronglyMeasurable (fun ω ↦ u (X ω) (Y ω)) :=
  hu.comp_measurable (hX.measurable.prodMk hY)
private lemma sm_clm {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : Ω → (E →L[ℝ] F)} {v : Ω → E}
    (hL : StronglyMeasurable L) (hv : StronglyMeasurable v) :
    StronglyMeasurable (fun ω ↦ L ω (v ω)) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_stronglyMeasurable
    (hL.prodMk hv)
/-- Strong measurability of `clientAverage` applied to strongly measurable functions. -/
theorem stronglyMeasurable_clientAverage {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {v : Fin n → Ω → E} (hv : ∀ i, StronglyMeasurable (v i)) :
    StronglyMeasurable (fun ω ↦ clientAverage (fun i ↦ v i ω)) := by
  simp_rw [clientAverage_def]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hv i).const_smul (n : ℝ)⁻¹

section IntSqHelpers
variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
private lemma int_sq_le_aff [IsFiniteMeasure μ] {u : Ω → E} {v : Ω → ℝ} {C A : ℝ}
    (hu : StronglyMeasurable u) (hv : Integrable v μ) (hle : ∀ ω, ‖u ω‖ ^ 2 ≤ C + A * v ω) :
    Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ :=
  ((integrable_const C).add (hv.const_mul A)).mono' (hu.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
/-- Integrability of the real inner product of two strongly measurable square-integrable maps. -/
theorem integrable_inner_of_sq [InnerProductSpace ℝ E] {u v : Ω → E} (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) : Integrable (fun ω ↦ inner ℝ (u ω) (v ω)) μ :=
  (hu2.add hv2).mono' (hu.inner hv).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
    have hcs := abs_real_inner_le_norm (u ω) (v ω); rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
    linarith [sq_nonneg (‖u ω‖ - ‖v ω‖), sq_nonneg ‖u ω‖, sq_nonneg ‖v ω‖])
/-- Square-integrability of the sum of two strongly measurable square-integrable maps. -/
theorem integrable_norm_add_sq {u v : Ω → E} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖u ω + v ω‖ ^ 2) μ :=
  ((hu2.add hv2).const_mul 2).mono' ((hu.add hv).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_add_sq_le_two_mul (u ω) (v ω))
/-- Square-integrability of the difference of two strongly measurable square-integrable maps. -/
theorem integrable_norm_sub_sq {u v : Ω → E} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖u ω - v ω‖ ^ 2) μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, norm_neg] using
    integrable_norm_add_sq hu hv.neg hu2 (by simpa only [Pi.neg_apply, norm_neg] using hv2)
/-- Square-integrability under real scalar multiplication. -/
theorem integrable_norm_smul_sq [NormedSpace ℝ E] (c : ℝ) {u : Ω → E}
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) : Integrable (fun ω ↦ ‖c • u ω‖ ^ 2) μ := by
  simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hu2.const_mul (c ^ 2)
/-- Square-integrability of `clientAverage` of strongly measurable square-integrable functions. -/
theorem integrable_norm_clientAverage_sq [NormedSpace ℝ E] {n : ℕ} {v : Fin n → Ω → E}
    (hvm : ∀ i, StronglyMeasurable (v i)) (hv2 : ∀ i, Integrable (fun ω ↦ ‖v i ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖clientAverage (fun i ↦ v i ω)‖ ^ 2) μ :=
  ((integrable_finsetSum Finset.univ fun i _ ↦ hv2 i).const_mul (n : ℝ)⁻¹).mono'
    ((stronglyMeasurable_clientAverage hvm).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_clientAverage_sq_le (fun i ↦ v i ω))
/-- On a finite measure space, strong measurability and square-integrability imply integrability. -/
theorem integrable_of_norm_sq [IsFiniteMeasure μ] {u : Ω → E} (hu : StronglyMeasurable u)
    (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) : Integrable u μ :=
  ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mpr hu2).integrable one_le_two
private lemma integral_sq_le_aff [IsProbabilityMeasure μ] {u : Ω → E} {v : Ω → ℝ} {A B : ℝ}
    (hu : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ) (hv : Integrable v μ)
    (hpt : ∀ ω, ‖u ω‖ ^ 2 ≤ A * v ω + B) : (∫ ω, ‖u ω‖ ^ 2 ∂μ) ≤ A * (∫ ω, v ω ∂μ) + B := by
  have hle : (∫ ω, ‖u ω‖ ^ 2 ∂μ) ≤ ∫ ω, (A * v ω + B) ∂μ :=
    integral_mono hu ((hv.const_mul A).add (integrable_const B)) hpt
  rwa [integral_add (hv.const_mul A) (integrable_const B), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hle
/-- Expectation bound $\mathbb{E}\|u + v\|^2 \le 2\mathbb{E}\|u\|^2 + 2\mathbb{E}\|v\|^2$. -/
theorem integral_norm_add_sq_le {u v : Ω → E} (hu : StronglyMeasurable u)
    (hv : StronglyMeasurable v) (hu2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    (∫ ω, ‖u ω + v ω‖ ^ 2 ∂μ) ≤ 2 * (∫ ω, ‖u ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖v ω‖ ^ 2 ∂μ) := by
  have hle : (∫ ω, ‖u ω + v ω‖ ^ 2 ∂μ) ≤ ∫ ω, (2 * ‖u ω‖ ^ 2 + 2 * ‖v ω‖ ^ 2) ∂μ :=
    integral_mono (integrable_norm_add_sq hu hv hu2 hv2) ((hu2.const_mul 2).add (hv2.const_mul 2))
      fun ω ↦ by linarith [norm_add_sq_le_two_mul (u ω) (v ω)]
  rwa [integral_add (hu2.const_mul 2) (hv2.const_mul 2), integral_const_mul,
    integral_const_mul] at hle
/-- Variance bound $\mathbb{E}\|\mathbb{E}[Z] - Z\|^2 \le \mathbb{E}\|Z\|^2$ on a probability
space. -/
theorem integral_norm_sub_mean_sq_le [IsProbabilityMeasure μ] [InnerProductSpace ℝ E]
    [CompleteSpace E] {Z : Ω → E} {mZ : E} (hm : StronglyMeasurable Z)
    (h2 : Integrable (fun a ↦ ‖Z a‖ ^ 2) μ) (hmean : (∫ a, Z a ∂μ) = mZ) :
    (∫ a, ‖mZ - Z a‖ ^ 2 ∂μ) ≤ ∫ a, ‖Z a‖ ^ 2 ∂μ := by
  have hci : Integrable (fun a ↦ 2 * inner ℝ mZ (Z a)) μ :=
    (integrable_inner_of_sq (u := fun _ ↦ mZ) stronglyMeasurable_const hm (integrable_const _)
      h2).const_mul 2
  have hsub : Integrable (fun a ↦ ‖Z a‖ ^ 2 - 2 * inner ℝ mZ (Z a)) μ := h2.sub hci
  simp_rw [show ∀ a, ‖mZ - Z a‖ ^ 2 = (‖Z a‖ ^ 2 - 2 * inner ℝ mZ (Z a)) + ‖mZ‖ ^ 2 from
    fun a ↦ by rw [norm_sub_rev, norm_sub_sq_real, real_inner_comm]]
  rw [integral_add hsub (integrable_const _), integral_sub h2 hci, integral_const_mul,
    integral_inner (integrable_of_norm_sq hm h2), hmean, real_inner_self_eq_norm_sq,
    integral_const, probReal_univ, one_smul]; linarith [sq_nonneg ‖mZ‖]
end IntSqHelpers

/-- Measurability of two-index coordinate evaluation `ξ ↦ ξ k i` on `Fin K → Fin b → α`. -/
theorem measurable_pi_apply₂ {α : Type*} [MeasurableSpace α] {K b : ℕ} (k : Fin K) (i : Fin b) :
    Measurable (fun ξ : Fin K → Fin b → α ↦ ξ k i) :=
  (measurable_pi_apply i).comp (measurable_pi_apply k)
/-- Integrability of `ξ ↦ φ (ξ k i)` under an iterated finite product of probability measures. -/
theorem integrable_pi_apply₂ {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {K b : ℕ}
    {μ : Fin K → Measure α} [∀ k, IsProbabilityMeasure (μ k)] {φ : α → E} (k : Fin K) (i : Fin b)
    (hφ : Integrable φ (μ k)) : Integrable (fun ξ : Fin K → Fin b → α ↦ φ (ξ k i))
      (Measure.pi fun m ↦ Measure.pi fun _ : Fin b ↦ μ m) :=
  integrable_comp_eval (μ := fun m ↦ Measure.pi fun _ : Fin b ↦ μ m) (i := k)
    (integrable_comp_eval (μ := fun _ : Fin b ↦ μ k) (i := i) hφ)
/-- Expectation of `ξ ↦ φ (ξ k i)` under an iterated finite product of probability measures. -/
theorem integral_pi_apply₂ {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K b : ℕ} {μ : Fin K → Measure α} [∀ k, IsProbabilityMeasure (μ k)]
    {φ : α → E} (k : Fin K) (i : Fin b) (hφ : StronglyMeasurable φ) :
    (∫ ξ : Fin K → Fin b → α, φ (ξ k i) ∂(Measure.pi fun m ↦ Measure.pi fun _ : Fin b ↦ μ m)) =
      ∫ a, φ a ∂(μ k) :=
  (integral_comp_eval (μ := fun m ↦ Measure.pi fun _ : Fin b ↦ μ m) (i := k)
    (hφ.comp_measurable (measurable_pi_apply i)).aestronglyMeasurable).trans
    (integral_comp_eval (μ := fun _ : Fin b ↦ μ k) (i := i) hφ.aestronglyMeasurable)
private lemma norm_sq_lip {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {φ : E → F} {L : ℝ} (hL : ∀ x, ‖φ x - φ 0‖ ≤ L * ‖x‖) (x : E) :
    ‖φ x‖ ^ 2 ≤ 2 * ‖φ 0‖ ^ 2 + 2 * L ^ 2 * ‖x‖ ^ 2 := by
  have h1 := norm_add_sq_le_two_mul (φ x - φ 0) (φ 0); rw [sub_add_cancel] at h1
  have h2 : ‖φ x - φ 0‖ ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
  linarith
private lemma int_sq_prod_slice {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {τ : Measure β} [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
    [NormedAddCommGroup E] {F : α × β → E} {v : α → ℝ} {C A : ℝ} (hFm : StronglyMeasurable F)
    (hv : Integrable v ν) (hsec : ∀ p, Integrable (fun s ↦ ‖F (p, s)‖ ^ 2) τ)
    (hbd : ∀ p, (∫ s, ‖F (p, s)‖ ^ 2 ∂τ) ≤ C + A * v p) :
    Integrable (fun q ↦ ‖F q‖ ^ 2) (ν.prod τ) := by
  have hm2 : StronglyMeasurable (fun q ↦ ‖F q‖ ^ 2) := hFm.norm.pow 2
  rw [integrable_prod_iff hm2.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hsec, ((integrable_const C).add (hv.const_mul A)).mono'
    (hm2.norm.integral_prod_right').aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbd p

section FedDROProcess
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} {f : ℝ^d_g → ℝ}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)} {η β : ℕ → ℝ} {I : ℕ}
  {x₀ : ℝ^d} {y₀ : ℝ^d_g}
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
local notation "S_" => FedDROStepSpace K b_h b_g Ω_h Ω_g
local notation "BH_" => FedDROBatchHSpace K b_h Ω_h
local notation "BG_" => FedDROBatchGSpace K b_g Ω_g
local notation "X_" =>
  fedDROX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "Y_" =>
  fedDROY (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bX_" =>
  fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bY_" =>
  fedDROBarY (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "gS_" =>
  fedDROGradPhiStoch (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀

/-- Next-round parameter iterate $x^{t+1}$ viewed on history and gradient batches before sampling
the independent embedding batch $\zeta_{\mathrm{emb}}$. -/
noncomputable def fedDROXNextPair (t : ℕ) (p : H_ t × (BH_ × BG_)) : Fin K → ℝ^d :=
  let gGrad : Fin K → ℝ^d := fun k ↦ localStochGrad (fun i ↦ gradHStoch k (X_ t p.1 k) (p.2.1 k i))
    (fun j ↦ adjJacGStoch k (X_ t p.1 k) (p.2.2 k j)) (gradient f (bY_ t p.1))
  let xRaw : Fin K → ℝ^d := fun k ↦ X_ t p.1 k - η t • gGrad k
  if (t + 1) % I = 0 then fun _ ↦ clientAverage xRaw else xRaw
local notation "XN_" =>
  fedDROXNextPair (b_h := b_h) (b_g := b_g) (f := f) (gradHStoch := gradHStoch) (gStoch := gStoch)
    (adjJacGStoch := adjJacGStoch) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
/-- Unfolding lemma for `fedDROXNextPair`. -/
theorem fedDROXNextPair_def (t : ℕ) (p : H_ t × (BH_ × BG_)) :
    XN_ t p =
      let gGrad : Fin K → ℝ^d := fun k ↦
        localStochGrad (fun i ↦ gradHStoch k (X_ t p.1 k) (p.2.1 k i))
          (fun j ↦ adjJacGStoch k (X_ t p.1 k) (p.2.2 k j)) (gradient f (bY_ t p.1))
      let xRaw : Fin K → ℝ^d := fun k ↦ X_ t p.1 k - η t • gGrad k
      if (t + 1) % I = 0 then fun _ ↦ clientAverage xRaw else xRaw := rfl
/-- Factorization of `fedDROX (t + 1)` through `fedDROXNextPair` on `(ω'.1, ω'.2.1)`. -/
theorem fedDROX_succ_eq_nextPair (t : ℕ) (ω' : H_ (t + 1)) :
    X_ (t + 1) ω' = XN_ t (ω'.1, ω'.2.1) := by rcases ω' with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rfl

section Regularity
variable [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
  {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g} {L_f L_h L_g B_f B_g σ_h σ_g : ℝ}
local notation "μH_" => fedDROHistMeasure b_h b_g μ_h μ_g
local notation "μS_" => fedDROStepMeasure b_h b_g μ_h μ_g
local notation "μBH_" => fedDROBatchHMeasure b_h μ_h
local notation "μBG_" => fedDROBatchGMeasure b_g μ_g
local notation "gC_" =>
  fedDROGradPhiCond (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ h g

/-- Pulling back an integrable map on client $k$'s $\Omega_h$ sample to `fedDROStepMeasure`. -/
theorem integrable_fedDROStepMeasure_h {E : Type*} [NormedAddCommGroup E] (k : Fin K) (i : Fin b_h)
    {φ : Ω_h → E} (hφ : Integrable φ (μ_h k)) : Integrable (fun s : S_ ↦ φ (s.1.1 k i)) μS_ := by
  rw [fedDROStepMeasure_def]
  exact (((by rw [fedDROBatchHMeasure_def]; exact integrable_pi_apply₂ k i hφ :
    Integrable (fun ξ : BH_ ↦ φ (ξ k i)) μBH_).comp_fst μBG_).comp_fst μBG_)
/-- Pulling back an integrable map on client $k$'s $\Omega_g$ sample to `fedDROStepMeasure`. -/
theorem integrable_fedDROStepMeasure_g {E : Type*} [NormedAddCommGroup E] (k : Fin K) (j : Fin b_g)
    {φ : Ω_g → E} (hφ : Integrable φ (μ_g k)) : Integrable (fun s : S_ ↦ φ (s.1.2 k j)) μS_ := by
  rw [fedDROStepMeasure_def]
  exact (((by rw [fedDROBatchGMeasure_def]; exact integrable_pi_apply₂ k j hφ :
    Integrable (fun ζ : BG_ ↦ φ (ζ k j)) μBG_).comp_snd μBH_).comp_fst μBG_)
/-- Expectation on `fedDROStepMeasure` of a function of client $k$'s $i$-th $\Omega_h$ sample. -/
theorem integral_fedDROStepMeasure_h {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin K) (i : Fin b_h) {φ : Ω_h → E} (hφ : StronglyMeasurable φ) :
    (∫ s : S_, φ (s.1.1 k i) ∂μS_) = ∫ a, φ a ∂(μ_h k) := by
  rw [fedDROStepMeasure_def, integral_fun_fst (ν := μBG_) (fun r : BH_ × BG_ ↦ φ (r.1 k i)),
    probReal_univ, one_smul, integral_fun_fst (ν := μBG_) (fun ξ : BH_ ↦ φ (ξ k i)),
    probReal_univ, one_smul, fedDROBatchHMeasure_def]; exact integral_pi_apply₂ k i hφ
/-- Expectation on `fedDROStepMeasure` of a function of client $k$'s $j$-th $\Omega_g$ sample. -/
theorem integral_fedDROStepMeasure_g {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : Fin K) (j : Fin b_g) {φ : Ω_g → E} (hφ : StronglyMeasurable φ) :
    (∫ s : S_, φ (s.1.2 k j) ∂μS_) = ∫ a, φ a ∂(μ_g k) := by
  rw [fedDROStepMeasure_def, integral_fun_fst (ν := μBG_) (fun r : BH_ × BG_ ↦ φ (r.2 k j)),
    probReal_univ, one_smul, integral_fun_snd (μ := μBH_) (fun ζ : BG_ ↦ φ (ζ k j)),
    probReal_univ, one_smul, fedDROBatchGMeasure_def]; exact integral_pi_apply₂ k j hφ

private lemma int_sq_stoch_lip_coord {α β γ E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {ν : Measure α} {τ : Measure β} {ρ : Measure γ} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure τ] [IsProbabilityMeasure ρ] [NormedAddCommGroup E] {u : ℝ^d → γ → E}
    {m : ℝ^d → E} {X : α → ℝ^d} {π : β → γ} {L σ : ℝ}
    (hu_m : StronglyMeasurable (Function.uncurry u))
    (hvar_i : ∀ x, Integrable (fun a ↦ ‖u x a - m x‖ ^ 2) ρ)
    (hvar_b : ∀ x, (∫ a, ‖u x a - m x‖ ^ 2 ∂ρ) ≤ σ ^ 2) (hmL : ∀ x, ‖m x - m 0‖ ≤ L * ‖x‖)
    (hmX : StronglyMeasurable X) (hiX : Integrable (fun p ↦ ‖X p‖ ^ 2) ν) (hπm : Measurable π)
    (hπi : ∀ {φ : γ → ℝ}, Integrable φ ρ → Integrable (fun s ↦ φ (π s)) τ)
    (hπI : ∀ {φ : γ → ℝ}, StronglyMeasurable φ → (∫ s, φ (π s) ∂τ) = ∫ a, φ a ∂ρ) :
    Integrable (fun q : α × β ↦ ‖u (X q.1) (π q.2)‖ ^ 2) (ν.prod τ) := by
  have hu_s : ∀ x, StronglyMeasurable (u x) := fun x ↦ hu_m.comp_measurable measurable_prodMk_left
  have hpt : ∀ x a, ‖u x a‖ ^ 2 ≤ 2 * ‖u x a - m x‖ ^ 2 + 2 * ‖m x‖ ^ 2 := fun x a ↦ by
    have h1 := norm_add_sq_le_two_mul (u x a - m x) (m x); rw [sub_add_cancel] at h1; linarith
  have hbase : ∀ x, Integrable (fun a ↦ ‖u x a‖ ^ 2) ρ := fun x ↦
    int_sq_le_aff (hu_s x) (hvar_i x) (C := 2 * ‖m x‖ ^ 2) (A := 2) fun a ↦ by linarith [hpt x a]
  refine int_sq_prod_slice (sm_uncurry hu_m (hmX.comp_measurable measurable_fst)
      (hπm.comp measurable_snd)) hiX (C := 2 * σ ^ 2 + 4 * ‖m 0‖ ^ 2) (A := 4 * L ^ 2)
    (fun p ↦ hπi (hbase (X p))) fun p ↦ ?_
  dsimp only; rw [hπI (φ := fun a ↦ ‖u (X p) a‖ ^ 2) ((hu_s (X p)).norm.pow 2)]
  linarith [integral_sq_le_aff (hbase (X p)) (hvar_i (X p)) (hpt (X p)), norm_sq_lip hmL (X p),
    hvar_b (X p)]

private lemma int_sq_adjJac_step {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    {X : α → ℝ^d} {Y : α → ℝ^d_g} (hmX : StronglyMeasurable X) (hmY : StronglyMeasurable Y)
    (k : Fin K) (j : Fin b_g) :
    Integrable (fun q : α × S_ ↦ ‖adjJacGStoch k (X q.1) (q.2.1.2 k j) (gradient f (Y q.1))‖ ^ 2)
      (ν.prod μS_) := by
  have hpt : ∀ p a, ‖adjJacGStoch k (X p) a (gradient f (Y p))‖ ^ 2 ≤
      2 * B_f ^ 2 * ‖adjJacGStoch k (X p) a - adjointJacobian (g k) (X p)‖ ^ 2 +
        2 * B_f ^ 2 * B_g ^ 2 := fun p a ↦ by
    have h1 := (ContinuousLinearMap.le_opNorm (adjJacGStoch k (X p) a) (gradient f (Y p))).trans
      (mul_le_mul_of_nonneg_left
        (norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 (Y p)) (norm_nonneg _))
    have h2 : ‖adjJacGStoch k (X p) a (gradient f (Y p))‖ ^ 2 ≤
        B_f ^ 2 * ‖adjJacGStoch k (X p) a‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, mul_pow ‖adjJacGStoch k (X p) a‖ B_f 2]
    have h3 := norm_add_sq_le_two_mul
      (adjJacGStoch k (X p) a - adjointJacobian (g k) (X p)) (adjointJacobian (g k) (X p))
    rw [sub_add_cancel] at h3
    have h4 : ‖adjointJacobian (g k) (X p)‖ ^ 2 ≤ B_g ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_adjointJacobian_le_of_lipschitz (g k) B_g (hLip.lip_g k).1.le (hLip.lip_g k).2 _) 2
    nlinarith [sq_nonneg B_f]
  have hmSlice : ∀ p, StronglyMeasurable (fun a ↦ adjJacGStoch k (X p) a (gradient f (Y p))) :=
    fun p ↦ (ContinuousLinearMap.apply ℝ _ (gradient f (Y p))).continuous.comp_stronglyMeasurable
      (hVar.meas_adjJac_g k (X p))
  have hbase : ∀ p, Integrable (fun a ↦ ‖adjJacGStoch k (X p) a (gradient f (Y p))‖ ^ 2) (μ_g k) :=
    fun p ↦ int_sq_le_aff (hmSlice p) (hVar.int_var_adjJac_g k (X p))
      (C := 2 * B_f ^ 2 * B_g ^ 2) (A := 2 * B_f ^ 2) fun a ↦ by linarith [hpt p a]
  refine int_sq_prod_slice (sm_clm (sm_uncurry (hVar.joint_meas_adjJac_g k)
      (hmX.comp_measurable measurable_fst)
      ((measurable_pi_apply₂ k j).comp (measurable_snd.comp (measurable_fst.comp measurable_snd))))
      ((hLip.smooth_f.continuous_gradient.comp_stronglyMeasurable hmY).comp_measurable
        measurable_fst)) (integrable_const (0 : ℝ))
    (C := 2 * B_f ^ 2 * σ_g ^ 2 + 2 * B_f ^ 2 * B_g ^ 2) (A := 0)
    (fun p ↦ integrable_fedDROStepMeasure_g k j (hbase p)) fun p ↦ ?_
  dsimp only; rw [integral_fedDROStepMeasure_g k j
    (φ := fun a ↦ ‖adjJacGStoch k (X p) a (gradient f (Y p))‖ ^ 2) ((hmSlice p).norm.pow 2)]
  nlinarith [integral_sq_le_aff (hbase p) (hVar.int_var_adjJac_g k (X p)) (hpt p),
    hVar.var_adjJac_g k (X p), sq_nonneg B_f]

omit [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma sm_fedDROXNextPair (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) (t : ℕ)
    (hmX : ∀ k, StronglyMeasurable (fun ω ↦ X_ t ω k))
    (hmY : ∀ k, StronglyMeasurable (fun ω ↦ Y_ t ω k)) (k : Fin K) :
    StronglyMeasurable (fun p ↦ XN_ t p k) := by
  have hmGradFY : StronglyMeasurable (fun p : H_ t × (BH_ × BG_) ↦ gradient f (bY_ t p.1)) :=
    (hLip.smooth_f.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_clientAverage hmY)).comp_measurable measurable_fst
  have hmRaw : ∀ m, StronglyMeasurable (fun p : H_ t × (BH_ × BG_) ↦
      X_ t p.1 m - η t • localStochGrad (fun i ↦ gradHStoch m (X_ t p.1 m) (p.2.1 m i))
        (fun j ↦ adjJacGStoch m (X_ t p.1 m) (p.2.2 m j)) (gradient f (bY_ t p.1))) := fun m ↦ by
    simp_rw [localStochGrad_def]
    exact ((hmX m).comp_measurable measurable_fst).sub
      (((stronglyMeasurable_clientAverage fun i ↦ sm_uncurry (hVar.joint_meas_grad_h m)
            ((hmX m).comp_measurable measurable_fst)
            ((measurable_pi_apply₂ m i).comp (measurable_fst.comp measurable_snd))).add
        (stronglyMeasurable_clientAverage fun j ↦ sm_clm
            (sm_uncurry (hVar.joint_meas_adjJac_g m)
              ((hmX m).comp_measurable measurable_fst)
              ((measurable_pi_apply₂ m j).comp (measurable_snd.comp measurable_snd)))
            hmGradFY)).const_smul (η t))
  simp_rw [fedDROXNextPair_def]; split_ifs; · exact stronglyMeasurable_clientAverage hmRaw
  · exact hmRaw k

private lemma sm_and_int_sq_gradPhiStoch_of_prev (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) (t : ℕ)
    (hmX : ∀ k, StronglyMeasurable (fun ω ↦ X_ t ω k))
    (hmY : ∀ k, StronglyMeasurable (fun ω ↦ Y_ t ω k))
    (hiX : ∀ k, Integrable (fun ω ↦ ‖X_ t ω k‖ ^ 2) (μH_ t)) (k : Fin K) :
    StronglyMeasurable (fun ω' ↦ gS_ t ω' k) ∧
    Integrable (fun ω' ↦ ‖gS_ t ω' k‖ ^ 2) (μH_ (t + 1)) := by
  have hmbY := stronglyMeasurable_clientAverage hmY
  have hmGH : ∀ i, StronglyMeasurable (fun ω' : H_ (t + 1) ↦
      gradHStoch k (X_ t ω'.1 k) (ω'.2.1.1 k i)) := fun i ↦
    sm_uncurry (hVar.joint_meas_grad_h k) ((hmX k).comp_measurable measurable_fst)
      ((measurable_pi_apply₂ k i).comp (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have hmAGv : ∀ j, StronglyMeasurable (fun ω' : H_ (t + 1) ↦
      adjJacGStoch k (X_ t ω'.1 k) (ω'.2.1.2 k j) (gradient f (bY_ t ω'.1))) := fun j ↦
    sm_clm (sm_uncurry (hVar.joint_meas_adjJac_g k)
        ((hmX k).comp_measurable measurable_fst)
        ((measurable_pi_apply₂ k j).comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd))))
      ((hLip.smooth_f.continuous_gradient.comp_stronglyMeasurable hmbY).comp_measurable
        measurable_fst)
  simp_rw [fedDROGradPhiStoch_def, localStochGrad_def]
  exact ⟨(stronglyMeasurable_clientAverage hmGH).add (stronglyMeasurable_clientAverage hmAGv),
    integrable_norm_add_sq (stronglyMeasurable_clientAverage hmGH)
      (stronglyMeasurable_clientAverage hmAGv)
      (integrable_norm_clientAverage_sq hmGH fun i ↦ by
        rw [fedDROHistMeasure_succ]
        exact int_sq_stoch_lip_coord (ν := μH_ t) (τ := μS_) (ρ := μ_h k) (u := gradHStoch k)
          (m := gradient (h k)) (X := fun ω ↦ X_ t ω k) (π := fun s : S_ ↦ s.1.1 k i) (L := L_h)
          (σ := σ_h) (hVar.joint_meas_grad_h k) (hVar.int_var_grad_h k)
          (hVar.var_grad_h k) (fun x ↦ by simpa only [sub_zero] using (hLip.smooth_h k).2.2 x 0)
          (hmX k) (hiX k) ((measurable_pi_apply₂ k i).comp (measurable_fst.comp measurable_fst))
          (integrable_fedDROStepMeasure_h k i) (integral_fedDROStepMeasure_h k i))
      (integrable_norm_clientAverage_sq hmAGv fun j ↦ by
        rw [fedDROHistMeasure_succ]; exact int_sq_adjJac_step hLip hVar (hmX k) hmbY k j)⟩

private theorem sm_and_int_sq_fedDROIterates
    (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) :
    ∀ t : ℕ, (∀ k, StronglyMeasurable (fun ω ↦ X_ t ω k)) ∧
      (∀ k, StronglyMeasurable (fun ω ↦ Y_ t ω k)) ∧
      (∀ k, Integrable (fun ω ↦ ‖X_ t ω k‖ ^ 2) (μH_ t)) ∧
      (∀ k, Integrable (fun ω ↦ ‖Y_ t ω k‖ ^ 2) (μH_ t))
  | 0 => by
    have := isProbabilityMeasure_fedDROHistMeasure b_h b_g μ_h μ_g 0
    exact ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ by simp only [fedDROX_zero]; exact integrable_const _,
      fun _ ↦ by simp only [fedDROY_zero]; exact integrable_const _⟩
  | t + 1 => by
    obtain ⟨hmX, hmY, hiX, hiY⟩ := sm_and_int_sq_fedDROIterates hSLip hVar t
    have hLip := hSLip.toLipAssump hVar
    have hGS := fun k ↦ sm_and_int_sq_gradPhiStoch_of_prev hLip hVar t hmX hmY hiX k
    have hmXRaw : ∀ k, StronglyMeasurable (fun ω' : H_ (t + 1) ↦ X_ t ω'.1 k - η t • gS_ t ω' k) :=
      fun k ↦ ((hmX k).comp_measurable measurable_fst).sub ((hGS k).1.const_smul (η t))
    have hiXRaw : ∀ k, Integrable (fun ω' : H_ (t + 1) ↦
        ‖X_ t ω'.1 k - η t • gS_ t ω' k‖ ^ 2) (μH_ (t + 1)) := fun k ↦
      integrable_norm_sub_sq ((hmX k).comp_measurable measurable_fst) ((hGS k).1.const_smul (η t))
        (by rw [fedDROHistMeasure_succ]; exact (hiX k).comp_fst _)
        (integrable_norm_smul_sq (η t) (hGS k).2)
    have hmXPair := sm_fedDROXNextPair (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hLip hVar
      t hmX hmY
    have hmX' : ∀ k, StronglyMeasurable (fun ω' ↦ X_ (t + 1) ω' k) := fun k ↦ by
      simp_rw [fedDROX_succ_eq_nextPair]
      exact (hmXPair k).comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hiX' : ∀ k, Integrable (fun ω' ↦ ‖X_ (t + 1) ω' k‖ ^ 2) (μH_ (t + 1)) := fun k ↦ by
      by_cases hsync : (t + 1) % I = 0
      · rw [show (fun ω' ↦ ‖X_ (t + 1) ω' k‖ ^ 2) =
            fun ω' ↦ ‖clientAverage (fun m ↦ X_ t ω'.1 m - η t • gS_ t ω' m)‖ ^ 2 from
          funext fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ by
            change ‖(if (t + 1) % I = 0 then fun _ ↦ clientAverage _ else _) k‖ ^ 2 = _
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hsync h]; rfl]
        exact integrable_norm_clientAverage_sq hmXRaw hiXRaw
      · simp_rw [fedDROX_succ_not_sync t hsync]; exact hiXRaw k
    have hmGPrev : ∀ k j, StronglyMeasurable
        (fun ω' : H_ (t + 1) ↦ gStoch k (X_ t ω'.1 k) (ω'.2.2 k j)) := fun k j ↦
      sm_uncurry (hVar.joint_meas_g k) ((hmX k).comp_measurable measurable_fst)
        ((measurable_pi_apply₂ k j).comp (measurable_snd.comp measurable_snd))
    have hmGCurr : ∀ k j, StronglyMeasurable
        (fun ω' : H_ (t + 1) ↦ gStoch k (X_ (t + 1) ω' k) (ω'.2.2 k j)) := fun k j ↦
      sm_uncurry (hVar.joint_meas_g k) (hmX' k)
        ((measurable_pi_apply₂ k j).comp (measurable_snd.comp measurable_snd))
    have hmY' : ∀ k, StronglyMeasurable (fun ω' ↦ Y_ (t + 1) ω' k) := fun k ↦ by
      simp_rw [fedDROY_succ, localEmbeddingUpdate_def]
      exact ((((hmY k).comp_measurable measurable_fst).sub
        (stronglyMeasurable_clientAverage (hmGPrev k))).const_smul (1 - β (t + 1))).add
        (stronglyMeasurable_clientAverage (hmGCurr k))
    let νGrad := (μH_ t).prod ((μBH_).prod μBG_)
    let hmp := measurePreserving_prodAssoc (μH_ t) ((μBH_).prod μBG_) μBG_
    have hiGOfPair : ∀ (Z : (H_ t × (BH_ × BG_)) → ℝ^d) (k : Fin K) (j : Fin b_g),
        StronglyMeasurable Z → Integrable (fun p ↦ ‖Z p‖ ^ 2) νGrad →
        Integrable (fun ω' : H_ (t + 1) ↦ ‖gStoch k (Z (ω'.1, ω'.2.1)) (ω'.2.2 k j)‖ ^ 2)
          (μH_ (t + 1)) := fun Z k j hmZ hiZ ↦ by
      rw [fedDROHistMeasure_succ, fedDROStepMeasure_def]
      exact (hmp.symm.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr
        (int_sq_stoch_lip_coord (ν := νGrad) (τ := μBG_) (ρ := μ_g k)
          (u := gStoch k) (m := g k) (X := Z) (π := fun ζ : BG_ ↦ ζ k j) (L := B_g) (σ := σ_g)
          (hVar.joint_meas_g k) (hVar.int_var_g k) (hVar.var_g k)
          (fun x ↦ by simpa only [sub_zero] using (hLip.lip_g k).2 x 0) hmZ hiZ
          (measurable_pi_apply₂ k j)
          (fun hφ ↦ by rw [fedDROBatchGMeasure_def]; exact integrable_pi_apply₂ k j hφ)
          (fun hφ ↦ by rw [fedDROBatchGMeasure_def]; exact integral_pi_apply₂ k j hφ))
    refine ⟨hmX', hmY', hiX', fun k ↦ ?_⟩
    have hiGCurr : ∀ j, Integrable (fun ω' : H_ (t + 1) ↦
        ‖gStoch k (X_ (t + 1) ω' k) (ω'.2.2 k j)‖ ^ 2) (μH_ (t + 1)) := fun j ↦ by
      have hiX'_k := hiX' k; rw [fedDROHistMeasure_succ, fedDROStepMeasure_def] at hiX'_k
      have hiZ : Integrable (fun p ↦ ‖XN_ t p k‖ ^ 2) νGrad :=
        ((hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr (by
          simpa only [fedDROX_succ_eq_nextPair] using hiX'_k)).of_comp_fst
          (IsProbabilityMeasure.ne_zero _)
      simp_rw [fedDROX_succ_eq_nextPair]; exact hiGOfPair (fun p ↦ XN_ t p k) k j (hmXPair k) hiZ
    simp_rw [fedDROY_succ, localEmbeddingUpdate_def]
    exact integrable_norm_add_sq ((((hmY k).comp_measurable measurable_fst).sub
        (stronglyMeasurable_clientAverage (hmGPrev k))).const_smul (1 - β (t + 1)))
      (stronglyMeasurable_clientAverage (hmGCurr k))
      (integrable_norm_smul_sq (1 - β (t + 1)) (integrable_norm_sub_sq
        ((hmY k).comp_measurable measurable_fst) (stronglyMeasurable_clientAverage (hmGPrev k))
        (by rw [fedDROHistMeasure_succ]; exact (hiY k).comp_fst _)
        (integrable_norm_clientAverage_sq (hmGPrev k) fun j ↦
          hiGOfPair (fun p ↦ X_ t p.1 k) k j ((hmX k).comp_measurable measurable_fst)
            ((hiX k).comp_fst _))))
      (integrable_norm_clientAverage_sq (hmGCurr k) hiGCurr)

section AssumedRegularity
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
  (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
include hSLip hVar
/-- Every client iterate `fedDROX ... t · k` is strongly measurable. -/
theorem stronglyMeasurable_fedDROX (t : ℕ) (k : Fin K) : StronglyMeasurable (fun ω ↦ X_ t ω k) :=
  (sm_and_int_sq_fedDROIterates hSLip hVar t).1 k
/-- Every client embedding iterate `fedDROY ... t · k` is strongly measurable. -/
theorem stronglyMeasurable_fedDROY (t : ℕ) (k : Fin K) : StronglyMeasurable (fun ω ↦ Y_ t ω k) :=
  (sm_and_int_sq_fedDROIterates hSLip hVar t).2.1 k
/-- The client-averaged iterate `fedDROBarX ... t` is strongly measurable. -/
theorem stronglyMeasurable_fedDROBarX (t : ℕ) : StronglyMeasurable (bX_ t) :=
  stronglyMeasurable_clientAverage fun k ↦ stronglyMeasurable_fedDROX hSLip hVar t k
/-- The client-averaged embedding `fedDROBarY ... t` is strongly measurable. -/
theorem stronglyMeasurable_fedDROBarY (t : ℕ) : StronglyMeasurable (bY_ t) :=
  stronglyMeasurable_clientAverage fun k ↦ stronglyMeasurable_fedDROY hSLip hVar t k
/-- Every client iterate `fedDROX ... t · k` is square-integrable on `fedDROHistMeasure`. -/
theorem integrable_norm_fedDROX_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω ↦ ‖X_ t ω k‖ ^ 2) (μH_ t) :=
  (sm_and_int_sq_fedDROIterates hSLip hVar t).2.2.1 k
/-- Every client embedding `fedDROY ... t · k` is square-integrable on `fedDROHistMeasure`. -/
theorem integrable_norm_fedDROY_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω ↦ ‖Y_ t ω k‖ ^ 2) (μH_ t) :=
  (sm_and_int_sq_fedDROIterates hSLip hVar t).2.2.2 k
/-- The client-averaged iterate `fedDROBarX ... t` is square-integrable on `fedDROHistMeasure`. -/
theorem integrable_norm_fedDROBarX_sq (t : ℕ) : Integrable (fun ω ↦ ‖bX_ t ω‖ ^ 2) (μH_ t) :=
  integrable_norm_clientAverage_sq (stronglyMeasurable_fedDROX hSLip hVar t)
    (integrable_norm_fedDROX_sq hSLip hVar t)
/-- The client-averaged embedding `fedDROBarY ... t` is square-integrable on `fedDROHistMeasure`. -/
theorem integrable_norm_fedDROBarY_sq (t : ℕ) : Integrable (fun ω ↦ ‖bY_ t ω‖ ^ 2) (μH_ t) :=
  integrable_norm_clientAverage_sq (stronglyMeasurable_fedDROY hSLip hVar t)
    (integrable_norm_fedDROY_sq hSLip hVar t)
/-- The composite objective $\Phi(\bar{x}^t)$ is integrable on `fedDROHistMeasure`. -/
theorem integrable_fedCompositeObj_barX (hK : 0 < K) (t : ℕ) :
    Integrable (fun ω ↦ fedCompositeObj h f g (bX_ t ω)) (μH_ t) := by
  have hPhi := isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)
  exact ((integrable_const _).add ((integrable_norm_fedDROBarX_sq hSLip hVar t).const_mul _)).mono'
    (hPhi.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_fedDROBarX hSLip hVar t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ hPhi.norm_le_quad _)
/-- The squared objective gradient norm $\|\nabla \Phi(\bar{x}^t)\|^2$ is integrable. -/
theorem integrable_norm_grad_fedCompositeObj_sq (hK : 0 < K) (t : ℕ) :
    Integrable (fun ω ↦ ‖gradient (fedCompositeObj h f g) (bX_ t ω)‖ ^ 2) (μH_ t) := by
  have hPhi := isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)
  exact int_sq_le_aff (hPhi.continuous_gradient.comp_stronglyMeasurable
      (stronglyMeasurable_fedDROBarX hSLip hVar t)) (integrable_norm_fedDROBarX_sq hSLip hVar t)
    (C := 2 * ‖gradient (fedCompositeObj h f g) 0‖ ^ 2)
    (A := 2 * phiSmoothConst L_h B_f L_g B_g L_f ^ 2) fun ω ↦
      norm_sq_lip (fun x ↦ by simpa only [sub_zero] using hPhi.2.2 x 0) _
/-- The squared tracking error $\|\bar{y}^t - \frac{1}{K}\sum_k g_k(x_k^t)\|^2$ is integrable. -/
theorem integrable_norm_tracking_sq (t : ℕ) :
    Integrable (fun ω ↦ ‖bY_ t ω - clientAverage (fun k ↦ g k (X_ t ω k))‖ ^ 2) (μH_ t) := by
  have hLip := hSLip.toLipAssump hVar
  have hmg : ∀ k, StronglyMeasurable (fun ω ↦ g k (X_ t ω k)) := fun k ↦
    (hLip.lip_g k).continuous.comp_stronglyMeasurable (stronglyMeasurable_fedDROX hSLip hVar t k)
  exact integrable_norm_sub_sq (stronglyMeasurable_fedDROBarY hSLip hVar t)
    (stronglyMeasurable_clientAverage hmg) (integrable_norm_fedDROBarY_sq hSLip hVar t)
    (integrable_norm_clientAverage_sq hmg fun k ↦ int_sq_le_aff (hmg k)
      (integrable_norm_fedDROX_sq hSLip hVar t k) (C := 2 * ‖g k 0‖ ^ 2) (A := 2 * B_g ^ 2)
      fun ω ↦ norm_sq_lip (fun x ↦ by simpa only [sub_zero] using (hLip.lip_g k).2 x 0) _)
/-- The squared client drift $\|x_k^t - \bar{x}^t\|^2$ is integrable. -/
theorem integrable_norm_drift_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω ↦ ‖X_ t ω k - bX_ t ω‖ ^ 2) (μH_ t) :=
  integrable_norm_sub_sq (stronglyMeasurable_fedDROX hSLip hVar t k)
    (stronglyMeasurable_fedDROBarX hSLip hVar t)
    (integrable_norm_fedDROX_sq hSLip hVar t k) (integrable_norm_fedDROBarX_sq hSLip hVar t)
/-- Strong measurability of `fedDROGradPhiCond ... t · k`. -/
theorem stronglyMeasurable_fedDROGradPhiCond (t : ℕ) (k : Fin K) :
    StronglyMeasurable (fun ω ↦ gC_ t ω k) := by
  have hLip := hSLip.toLipAssump hVar
  have hmX := stronglyMeasurable_fedDROX (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) hSLip hVar t k
  have hmbY := stronglyMeasurable_fedDROBarY (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) hSLip hVar t
  simp_rw [fedDROGradPhiCond_def, expectedLocalGrad_def]
  exact ((hLip.smooth_h k).continuous_gradient.comp_stronglyMeasurable hmX).add
    (sm_clm ((hLip.smooth_g k).continuous_adjointJacobian.comp_stronglyMeasurable hmX)
      (hLip.smooth_f.continuous_gradient.comp_stronglyMeasurable hmbY))
/-- Square-integrability of `fedDROGradPhiCond ... t · k`. -/
theorem integrable_norm_gradPhiCond_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω ↦ ‖gC_ t ω k‖ ^ 2) (μH_ t) := by
  have hLip := hSLip.toLipAssump hVar
  refine int_sq_le_aff (stronglyMeasurable_fedDROGradPhiCond hSLip hVar t k)
    (integrable_norm_fedDROX_sq hSLip hVar t k)
    (C := 4 * ‖gradient (h k) 0‖ ^ 2 + 2 * B_g ^ 2 * B_f ^ 2) (A := 4 * L_h ^ 2) fun ω ↦ by
      rw [fedDROGradPhiCond_def, expectedLocalGrad_def]
      have h5 := (norm_adjointJacobian_apply_le_of_lipschitz (g k) B_g (hLip.lip_g k).1.le
        (hLip.lip_g k).2 (X_ t ω k) (gradient f (bY_ t ω))).trans (mul_le_mul_of_nonneg_left
          (norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 _) (hLip.lip_g k).1.le)
      have h6 : ‖adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω))‖ ^ 2 ≤ B_g ^ 2 * B_f ^ 2 :=
        by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h5 2
      linarith [norm_add_sq_le_two_mul (gradient (h k) (X_ t ω k))
        (adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω))),
        norm_sq_lip (fun z ↦ by simpa only [sub_zero] using (hLip.smooth_h k).2.2 z 0) (X_ t ω k)]
/-- Square-integrability of the client-averaged conditional gradient. -/
theorem integrable_norm_gradPhiCond_avg_sq (t : ℕ) :
    Integrable (fun ω ↦ ‖clientAverage (gC_ t ω)‖ ^ 2) (μH_ t) :=
  integrable_norm_clientAverage_sq (stronglyMeasurable_fedDROGradPhiCond hSLip hVar t)
    (integrable_norm_gradPhiCond_sq hSLip hVar t)
/-- Strong measurability of `fedDROGradPhiStoch ... t · k`. -/
theorem stronglyMeasurable_fedDROGradPhiStoch (t : ℕ) (k : Fin K) :
    StronglyMeasurable (fun ω' ↦ gS_ t ω' k) :=
  (sm_and_int_sq_gradPhiStoch_of_prev (hSLip.toLipAssump hVar) hVar t
    (stronglyMeasurable_fedDROX hSLip hVar t) (stronglyMeasurable_fedDROY hSLip hVar t)
    (integrable_norm_fedDROX_sq hSLip hVar t) k).1
/-- Square-integrability of `fedDROGradPhiStoch ... t · k`. -/
theorem integrable_norm_gradPhiStoch_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω' ↦ ‖gS_ t ω' k‖ ^ 2) (μH_ (t + 1)) :=
  (sm_and_int_sq_gradPhiStoch_of_prev (hSLip.toLipAssump hVar) hVar t
    (stronglyMeasurable_fedDROX hSLip hVar t) (stronglyMeasurable_fedDROY hSLip hVar t)
    (integrable_norm_fedDROX_sq hSLip hVar t) k).2
/-- Square-integrability of the client-averaged stochastic gradient. -/
theorem integrable_norm_gradPhiStoch_avg_sq (t : ℕ) :
    Integrable (fun ω' ↦ ‖clientAverage (gS_ t ω')‖ ^ 2) (μH_ (t + 1)) :=
  integrable_norm_clientAverage_sq (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t)
    (integrable_norm_gradPhiStoch_sq hSLip hVar t)
/-- Square-integrability of the centered stochastic gradient deviation from client average. -/
theorem integrable_norm_gradPhiStoch_sub_avg_sq (t : ℕ) (k : Fin K) :
    Integrable (fun ω' ↦ ‖gS_ t ω' k - clientAverage (gS_ t ω')‖ ^ 2) (μH_ (t + 1)) :=
  integrable_norm_sub_sq (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t k)
    (stronglyMeasurable_clientAverage (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t))
    (integrable_norm_gradPhiStoch_sq hSLip hVar t k)
    (integrable_norm_gradPhiStoch_avg_sq hSLip hVar t)
end AssumedRegularity
end Regularity
end FedDROProcess
end Papers.arxiv_2311_12652
