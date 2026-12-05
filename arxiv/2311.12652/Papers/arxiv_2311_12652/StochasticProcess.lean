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

public import Papers.arxiv_2311_12652.StochasticRegularity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measure-Theoretic Stochastic Process for Algorithm 2 (FedDRO)

Proves conditional unbiasedness, cross-client/minibatch $L^2$ orthogonality, per-client and
client-averaged minibatch variance bounds, and the one-step inner-embedding tracking recursion for
Algorithm 2 (`FedDRO`) under `StochLipAssump` and `BoundedVarAssump` (Sec. 4.2 and App. G of
arXiv:2311.12652v1) under standard Lean axioms, re-exporting `StochasticIterates` and
`StochasticRegularity`.

## Main declarations & source correspondence

* Sec. 4.2, Alg. 2, Eqs. (6)–(7), & App. G, Lemmas G.3–G.5:
  `integral_inner_grad_gradPhiStoch_eq_cond`, `integral_norm_gradPhiStoch_sub_cond_sq_le_one`,
  `integral_norm_avg_gradPhiStoch_sub_cond_sq_le`, `integral_y_tracking_succ_bound`.
* Source discrepancies: None in this module.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

universe u₁ u₂
local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure

/-! ## Conditional Expectation, Orthogonality, and Minibatch Variance -/

private lemma integral_inner_pi_zero {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m : ℕ} {i j : ι} (hij : i ≠ j) {u : α i → ℝ^m} {v : α j → ℝ^m} (hu : Integrable u (μ i))
    (hv : Integrable v (μ j)) (hu0 : (∫ a, u a ∂(μ i)) = 0) :
    (∫ ξ : ∀ k, α k, inner ℝ (u (ξ i)) (v (ξ j)) ∂(Measure.pi μ)) = 0 := by
  classical
  let g (r : Fin m) : ∀ k, α k → ℝ := fun k x ↦
    if hk : k = i then u (hk ▸ x) r else if hk' : k = j then v (hk' ▸ x) r else 1
  have hprod : ∀ r (ξ : ∀ k, α k), v (ξ j) r * u (ξ i) r = ∏ k, g r k (ξ k) := fun r ξ ↦ by
    have hj : j ∈ Finset.univ \ ({i} : Finset ι) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hij.symm⟩
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ) (f := fun k ↦ g r k (ξ k)) i
          (fun h ↦ absurd (Finset.mem_univ i) h),
        Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ \ {i}) (f := fun k ↦ g r k (ξ k))
          j (fun h ↦ absurd hj h),
        Finset.prod_eq_one fun k hk ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk; simp [g, hk.1.2, hk.2],
        mul_one]; simp [g, hij.symm, mul_comm]
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum Finset.univ fun r _ ↦ by
    simp_rw [hprod r]; refine MeasureTheory.Integrable.fintype_prod_dep (μ := μ) fun k ↦ ?_
    dsimp [g]; split_ifs with hk hk'
    · subst hk; exact (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp hu
    · subst hk'; exact (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp hv
    · exact integrable_const 1]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp_rw [hprod r, integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [show g r i = fun a ↦ u a r from funext fun a ↦ by simp [g]]
  have := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hu
  rwa [hu0, map_zero] at this
private lemma integral_sq_pi_avg {α : Type*} [MeasurableSpace α] {n m : ℕ} (hn : 0 < n)
    {μ : Fin n → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {φ : Fin n → α → ℝ^m}
    (hm : ∀ i, StronglyMeasurable (φ i)) (h2 : ∀ i, Integrable (fun a ↦ ‖φ i a‖ ^ 2) (μ i))
    (h0 : ∀ i, (∫ a, φ i a ∂(μ i)) = 0) :
    (∫ ξ : Fin n → α, ‖clientAverage (fun i ↦ φ i (ξ i))‖ ^ 2 ∂(Measure.pi μ)) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∫ a, ‖φ i a‖ ^ 2 ∂(μ i) := by
  have hIntInner : ∀ i j : Fin n, Integrable (fun ξ : Fin n → α ↦ inner ℝ (φ i (ξ i)) (φ j (ξ j)))
      (Measure.pi μ) := fun i j ↦ integrable_inner_of_sq
    ((hm i).comp_measurable (measurable_pi_apply i))
    ((hm j).comp_measurable (measurable_pi_apply j)) (integrable_comp_eval (μ := μ) (i := i) (h2 i))
    (integrable_comp_eval (μ := μ) (i := j) (h2 j))
  simp_rw [show ∀ ξ : Fin n → α, ‖clientAverage (fun i ↦ φ i (ξ i))‖ ^ 2 =
    ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, inner ℝ (φ i (ξ i)) (φ j (ξ j)) from fun ξ ↦ by
      rw [clientAverage_def, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)), mul_pow, inv_pow,
        ← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hIntInner i j]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hIntInner i j, Finset.sum_eq_single i
    (fun j _ hji ↦ integral_inner_pi_zero hji.symm (integrable_of_norm_sq (hm i) (h2 i))
      (integrable_of_norm_sq (hm j) (h2 j)) (h0 i)) (by simp)]
  simp_rw [real_inner_self_eq_norm_sq]
  exact integral_comp_eval (μ := μ) (i := i) ((hm i).norm.pow 2).aestronglyMeasurable
section BatchAvg
variable {α : Type*} [MeasurableSpace α] {K b m : ℕ} {μ : Fin K → Measure α}
  [∀ k, IsProbabilityMeasure (μ k)]
private lemma batch_avg_props {φ : Fin K → α → ℝ^m} (hm : ∀ k, StronglyMeasurable (φ k))
    (h2 : ∀ k, Integrable (fun a ↦ ‖φ k a‖ ^ 2) (μ k)) (h0 : ∀ k, (∫ a, φ k a ∂(μ k)) = 0) :
    let w : (Fin K → Fin b → α) → ℝ^m :=
      fun ξ ↦ clientAverage (fun k ↦ clientAverage (fun i ↦ φ k (ξ k i)))
    let μB := Measure.pi fun k ↦ Measure.pi fun _ : Fin b ↦ μ k
    StronglyMeasurable w ∧ Integrable (fun ξ ↦ ‖w ξ‖ ^ 2) μB ∧ (∫ ξ, w ξ ∂μB) = 0 := by
  intro w μB; have h1 := fun k ↦ integrable_of_norm_sq (hm k) (h2 k)
  refine ⟨stronglyMeasurable_clientAverage fun k ↦ stronglyMeasurable_clientAverage fun i ↦
      (hm k).comp_measurable (measurable_pi_apply₂ k i),
    integrable_norm_clientAverage_sq
      (fun k ↦ stronglyMeasurable_clientAverage fun i ↦
        (hm k).comp_measurable (measurable_pi_apply₂ k i))
      (fun k ↦ integrable_norm_clientAverage_sq
        (fun i ↦ (hm k).comp_measurable (measurable_pi_apply₂ k i))
        fun i ↦ integrable_pi_apply₂ k i (h2 k)), ?_⟩
  have hkI : ∀ k : Fin K, Integrable (fun ξ : Fin K → Fin b → α ↦ (b : ℝ)⁻¹ •
      ∑ i : Fin b, φ k (ξ k i)) μB :=
    fun k ↦ (integrable_finsetSum Finset.univ fun i _ ↦ integrable_pi_apply₂ k i (h1 k)).smul
      (b : ℝ)⁻¹
  have hk0 : ∀ k : Fin K, (∫ ξ : Fin K → Fin b → α, (b : ℝ)⁻¹ • ∑ i : Fin b, φ k (ξ k i) ∂μB) =
      0 := fun k ↦ by
    rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ integrable_pi_apply₂ k i (h1 k)]
    simp [integral_pi_apply₂ k _ (hm k), h0 k]
  simp_rw [w, clientAverage_def]; rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hkI k]
  simp [hk0]
private lemma integral_sq_batch_avg (hK : 0 < K) (hb : 0 < b) {φ : Fin K → α → ℝ^m}
    (hm : ∀ k, StronglyMeasurable (φ k)) (h2 : ∀ k, Integrable (fun a ↦ ‖φ k a‖ ^ 2) (μ k))
    (h0 : ∀ k, (∫ a, φ k a ∂(μ k)) = 0) :
    (∫ ξ : Fin K → Fin b → α, ‖clientAverage (fun k ↦ clientAverage (fun i ↦ φ k (ξ k i)))‖ ^ 2
        ∂(Measure.pi fun k ↦ Measure.pi fun _ : Fin b ↦ μ k)) =
      ((K : ℝ) ^ 2 * (b : ℝ))⁻¹ * ∑ k : Fin K, ∫ a, ‖φ k a‖ ^ 2 ∂(μ k) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let ψ : Fin K → (Fin b → α) → ℝ^m := fun k s ↦ clientAverage (fun i ↦ φ k (s i))
  have hvarψ : ∀ k, (∫ s, ‖ψ k s‖ ^ 2 ∂(Measure.pi fun _ : Fin b ↦ μ k)) =
      (b : ℝ)⁻¹ * ∫ a, ‖φ k a‖ ^ 2 ∂(μ k) := fun k ↦ by
    dsimp only [ψ]; rw [integral_sq_pi_avg hb (fun _ ↦ hm k) (fun _ ↦ h2 k) (fun _ ↦ h0 k)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hb_ne]
  rw [integral_sq_pi_avg hK (φ := ψ)
      (fun k ↦ stronglyMeasurable_clientAverage fun i ↦
        (hm k).comp_measurable (measurable_pi_apply i))
      (fun k ↦ integrable_norm_clientAverage_sq
        (fun i ↦ (hm k).comp_measurable (measurable_pi_apply i))
        fun i ↦ integrable_comp_eval (μ := fun _ : Fin b ↦ μ k) (i := i) (h2 k))
      (fun k ↦ by
        simp_rw [ψ, clientAverage_def]
        rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦
          integrable_comp_eval (μ := fun _ : Fin b ↦ μ k) (i := i)
            (integrable_of_norm_sq (hm k) (h2 k))]
        have hi : ∀ i : Fin b, (∫ s : Fin b → α, φ k (s i) ∂(Measure.pi fun _ : Fin b ↦ μ k)) = 0 :=
          fun i ↦ (integral_comp_eval (μ := fun _ : Fin b ↦ μ k) (i := i)
            (hm k).aestronglyMeasurable).trans (h0 k)
        simp [hi])]
  simp_rw [hvarψ, ← Finset.mul_sum]; field_simp [Nat.cast_ne_zero.mpr hK.ne', hb_ne]
private lemma integral_sq_batch_avg_le (hK : 0 < K) (hb : 0 < b) {φ : Fin K → α → ℝ^m} {C : ℝ}
    (hm : ∀ k, StronglyMeasurable (φ k)) (h2 : ∀ k, Integrable (fun a ↦ ‖φ k a‖ ^ 2) (μ k))
    (h0 : ∀ k, (∫ a, φ k a ∂(μ k)) = 0) (hbd : ∀ k, (∫ a, ‖φ k a‖ ^ 2 ∂(μ k)) ≤ C) :
    (∫ ξ : Fin K → Fin b → α, ‖clientAverage (fun k ↦ clientAverage (fun i ↦ φ k (ξ k i)))‖ ^ 2
        ∂(Measure.pi fun k ↦ Measure.pi fun _ : Fin b ↦ μ k)) ≤ C / ((K : ℝ) * (b : ℝ)) := by
  rw [integral_sq_batch_avg hK hb hm h2 h0]
  calc _ ≤ ((K : ℝ) ^ 2 * (b : ℝ))⁻¹ * ∑ _k : Fin K, C := by gcongr; exact hbd _
    _ = C / ((K : ℝ) * (b : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [Nat.cast_ne_zero.mpr hK.ne', Nat.cast_ne_zero.mpr hb.ne']
private lemma integral_sq_one_client_le (hb : 0 < b) (k : Fin K) {φ : α → ℝ^m} {C : ℝ}
    (hm : StronglyMeasurable φ) (h2 : Integrable (fun a ↦ ‖φ a‖ ^ 2) (μ k))
    (h0 : (∫ a, φ a ∂(μ k)) = 0) (hbd : (∫ a, ‖φ a‖ ^ 2 ∂(μ k)) ≤ C) :
    (∫ ξ : Fin K → Fin b → α, ‖clientAverage (fun i ↦ φ (ξ k i))‖ ^ 2
        ∂(Measure.pi fun m ↦ Measure.pi fun _ : Fin b ↦ μ m)) ≤ C / (b : ℝ) := by
  rw [integral_comp_eval (μ := fun m ↦ Measure.pi fun _ : Fin b ↦ μ m) (i := k)
      (f := fun s : Fin b → α ↦ ‖clientAverage (fun i ↦ φ (s i))‖ ^ 2)
      ((stronglyMeasurable_clientAverage fun i ↦
        hm.comp_measurable (measurable_pi_apply i)).norm.pow 2).aestronglyMeasurable,
    integral_sq_pi_avg hb (fun _ ↦ hm) (fun _ ↦ h2) (fun _ ↦ h0)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ ((b : ℝ) ^ 2)⁻¹ * ((b : ℝ) * C) := by gcongr
    _ = C / (b : ℝ) := by field_simp [Nat.cast_ne_zero.mpr hb.ne']
end BatchAvg
private lemma integral_sq_add_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {m : ℕ}
    {u : α → ℝ^m} {v : β → ℝ^m} (hu : StronglyMeasurable u) (hv : StronglyMeasurable v)
    (hu2 : Integrable (fun a ↦ ‖u a‖ ^ 2) μ) (hv2 : Integrable (fun b ↦ ‖v b‖ ^ 2) ν)
    (hv0 : (∫ b, v b ∂ν) = 0) :
    (∫ q : α × β, ‖u q.1 + v q.2‖ ^ 2 ∂(μ.prod ν)) = (∫ a, ‖u a‖ ^ 2 ∂μ) + ∫ b, ‖v b‖ ^ 2 ∂ν := by
  have hint : Integrable (fun q : α × β ↦ inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    integrable_inner_of_sq (hu.comp_measurable measurable_fst) (hv.comp_measurable measurable_snd)
      (hu2.comp_fst ν) (hv2.comp_snd μ)
  have hci : Integrable (fun q : α × β ↦ 2 * inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    hint.const_mul 2
  have h1 : Integrable (fun q : α × β ↦ ‖u q.1‖ ^ 2 + 2 * inner ℝ (u q.1) (v q.2)) (μ.prod ν) :=
    (hu2.comp_fst ν).add hci
  have hcross : (∫ q : α × β, inner ℝ (u q.1) (v q.2) ∂(μ.prod ν)) = 0 := by
    rw [integral_prod _ hint]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun a ↦ by
      change (∫ b : β, inner ℝ (u a) (v b) ∂ν) = 0
      rw [integral_inner (integrable_of_norm_sq hv hv2), hv0, inner_zero_right])
  simp_rw [norm_add_sq_real]
  rw [integral_add h1 (hv2.comp_snd μ), integral_add (hu2.comp_fst ν) hci, integral_const_mul,
    hcross, mul_zero, add_zero, integral_fun_fst (μ := μ) (ν := ν) (fun a ↦ ‖u a‖ ^ 2),
    probReal_univ, one_smul, integral_fun_snd (μ := μ) (ν := ν) (fun b ↦ ‖v b‖ ^ 2),
    probReal_univ, one_smul]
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
local notation "XN_" =>
  fedDROXNextPair (b_h := b_h) (b_g := b_g) (f := f) (gradHStoch := gradHStoch) (gStoch := gStoch)
    (adjJacGStoch := adjJacGStoch) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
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

omit [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma delta_gradH_props
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : ℝ^d) :
    let δH : Ω_h → ℝ^d := fun a ↦ gradHStoch k x a - gradient (h k) x
    StronglyMeasurable δH ∧ Integrable (fun a ↦ ‖δH a‖ ^ 2) (μ_h k) ∧
      (∫ a, δH a ∂(μ_h k)) = 0 ∧ (∫ a, ‖δH a‖ ^ 2 ∂(μ_h k)) ≤ σ_h ^ 2 :=
  ⟨(hVar.meas_grad_h k x).sub stronglyMeasurable_const, hVar.int_var_grad_h k x, by
    rw [integral_sub (hVar.integrable_gradHStoch k x) (integrable_const _), hVar.unbiased_grad_h,
      integral_const, probReal_univ, one_smul, sub_self], hVar.var_grad_h k x⟩

omit [∀ k, IsProbabilityMeasure (μ_h k)] in
private lemma delta_adjJac_props (hLip : LipAssump h f g L_f L_h L_g B_f B_g)
    (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
    (k : Fin K) (x : ℝ^d) (y : ℝ^d_g) :
    let δG : Ω_g → ℝ^d :=
      fun a ↦ adjJacGStoch k x a (gradient f y) - adjointJacobian (g k) x (gradient f y)
    StronglyMeasurable δG ∧ Integrable (fun a ↦ ‖δG a‖ ^ 2) (μ_g k) ∧
      (∫ a, δG a ∂(μ_g k)) = 0 ∧ (∫ a, ‖δG a‖ ^ 2 ∂(μ_g k)) ≤ B_f ^ 2 * σ_g ^ 2 := by
  intro δG
  have hm : StronglyMeasurable δG :=
    ((ContinuousLinearMap.apply ℝ _ (gradient f y)).continuous.comp_stronglyMeasurable
      (hVar.meas_adjJac_g k x)).sub stronglyMeasurable_const
  have hpt : ∀ a : Ω_g, ‖δG a‖ ^ 2 ≤
      B_f ^ 2 * ‖adjJacGStoch k x a - adjointJacobian (g k) x‖ ^ 2 := fun a ↦ by
    set L : ℝ^d_g →L[ℝ] ℝ^d := adjJacGStoch k x a - adjointJacobian (g k) x
    have h1 := (ContinuousLinearMap.le_opNorm L (gradient f y)).trans (mul_le_mul_of_nonneg_left
      (norm_gradient_le_of_lipschitz f B_f hLip.lip_f.1.le hLip.lip_f.2 y) (norm_nonneg L))
    rw [show δG a = L (gradient f y) by simp [δG, L]]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, mul_pow ‖L‖ B_f 2]
  have h2 : Integrable (fun a ↦ ‖δG a‖ ^ 2) (μ_g k) :=
    ((hVar.int_var_adjJac_g k x).const_mul (B_f ^ 2)).mono' (hm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt a)
  refine ⟨hm, h2, ?_, ?_⟩
  · have hIntA : Integrable (fun a ↦ adjJacGStoch k x a (gradient f y)) (μ_g k) :=
      (ContinuousLinearMap.apply ℝ _ (gradient f y)).integrable_comp
        (hVar.integrable_adjJacGStoch k x)
    dsimp only [δG]; rw [integral_sub hIntA (integrable_const _), hVar.unbiased_comp,
      integral_const, probReal_univ, one_smul, sub_self]
  · have hle := integral_mono h2 ((hVar.int_var_adjJac_g k x).const_mul (B_f ^ 2)) hpt
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left (hVar.var_adjJac_g k x) (sq_nonneg _))

omit [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] in
private lemma gradPhiStoch_sub_cond_eq (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ) (ω : H_ t)
    (s : S_) (k : Fin K) :
    gS_ t (ω, s) k - gC_ t ω k =
      clientAverage (fun i ↦ gradHStoch k (X_ t ω k) (s.1.1 k i) - gradient (h k) (X_ t ω k)) +
      clientAverage (fun j ↦ adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω)) -
        adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω))) := by
  rw [fedDROGradPhiStoch_def, localStochGrad_def, fedDROGradPhiCond_def, expectedLocalGrad_def,
    clientAverage_sub, clientAverage_const hb_h, clientAverage_sub, clientAverage_const hb_g]; abel

section Section5Main
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g)
  (hVar : BoundedVarAssump μ_h μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
include hSLip hVar
/-- Conditional unbiasedness of the averaged stochastic gradient in inner product (Lemma G.3). -/
theorem integral_inner_grad_gradPhiStoch_eq_cond (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g)
    (t : ℕ) :
    (∫ ω', inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω'.1)) (clientAverage (gS_ t ω'))
        ∂(μH_ (t + 1))) =
      ∫ ω, inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω)) (clientAverage (gC_ t ω))
        ∂(μH_ t) := by
  have hPhi := isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)
  have hint : Integrable (fun ω' : H_ (t + 1) ↦
      inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω'.1)) (clientAverage (gS_ t ω')))
      (μH_ (t + 1)) := integrable_inner_of_sq ((hPhi.continuous_gradient.comp_stronglyMeasurable
        (stronglyMeasurable_fedDROBarX (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
          (x₀ := x₀) (y₀ := y₀) hSLip hVar t)).comp_measurable measurable_fst)
      (stronglyMeasurable_clientAverage (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t))
      (by rw [fedDROHistMeasure_succ]
          exact (integrable_norm_grad_fedCompositeObj_sq hSLip hVar hK t).comp_fst _)
      (integrable_norm_gradPhiStoch_avg_sq hSLip hVar t)
  rw [fedDROHistMeasure_succ, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hIntGH : ∀ k i, Integrable (fun s : S_ ↦ gradHStoch k (X_ t ω k) (s.1.1 k i)) μS_ :=
    fun k i ↦ integrable_fedDROStepMeasure_h k i (hVar.integrable_gradHStoch k (X_ t ω k))
  have hIntAG : ∀ k j, Integrable
      (fun s : S_ ↦ adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω))) μS_ :=
    fun k j ↦ integrable_fedDROStepMeasure_g k j
      ((ContinuousLinearMap.apply ℝ _ (gradient f (bY_ t ω))).integrable_comp
        (hVar.integrable_adjJacGStoch k (X_ t ω k)))
  have hIntHAvg : ∀ k, Integrable
      (fun s : S_ ↦ (b_h : ℝ)⁻¹ • ∑ i : Fin b_h, gradHStoch k (X_ t ω k) (s.1.1 k i)) μS_ :=
    fun k ↦ (integrable_finsetSum Finset.univ fun i _ ↦ hIntGH k i).smul (b_h : ℝ)⁻¹
  have hIntGAvg : ∀ k, Integrable (fun s : S_ ↦ (b_g : ℝ)⁻¹ •
      ∑ j : Fin b_g, adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω))) μS_ :=
    fun k ↦ (integrable_finsetSum Finset.univ fun j _ ↦ hIntAG k j).smul (b_g : ℝ)⁻¹
  have hIntK : ∀ k, Integrable (fun s : S_ ↦ gS_ t (ω, s) k) μS_ := fun k ↦ by
    simp_rw [fedDROGradPhiStoch_def, localStochGrad_def, clientAverage_def]
    exact (hIntHAvg k).add (hIntGAvg k)
  change (∫ s : S_, inner ℝ (gradient (fedCompositeObj h f g) (bX_ t ω))
    (clientAverage (gS_ t (ω, s))) ∂μS_) = _
  rw [integral_inner (by
    simp_rw [clientAverage_def]
    exact (integrable_finsetSum Finset.univ fun k _ ↦ hIntK k).smul (K : ℝ)⁻¹)]
  congr 1; simp_rw [clientAverage_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hIntK k]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [fedDROGradPhiStoch_def, localStochGrad_def, fedDROGradPhiCond_def, expectedLocalGrad_def,
    clientAverage_def]
  rw [integral_add (hIntHAvg k) (hIntGAvg k), integral_smul, integral_smul,
    integral_finsetSum Finset.univ fun i _ ↦ hIntGH k i,
    integral_finsetSum Finset.univ fun j _ ↦ hIntAG k j]
  have hEh : ∀ i, (∫ s : S_, gradHStoch k (X_ t ω k) (s.1.1 k i) ∂μS_) =
      gradient (h k) (X_ t ω k) :=
    fun i ↦ (integral_fedDROStepMeasure_h (b_g := b_g) (μ_g := μ_g) k i
      (hVar.meas_grad_h k (X_ t ω k))).trans (hVar.unbiased_grad_h k _)
  have hEg : ∀ j, (∫ s : S_, adjJacGStoch k (X_ t ω k) (s.1.2 k j) (gradient f (bY_ t ω)) ∂μS_) =
      adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω)) := fun j ↦
    (integral_fedDROStepMeasure_g (b_h := b_h) (μ_h := μ_h) k j
      ((ContinuousLinearMap.apply ℝ _ (gradient f (bY_ t ω))).continuous.comp_stronglyMeasurable
        (hVar.meas_adjJac_g k (X_ t ω k)))).trans (hVar.unbiased_comp k _ _)
  simp_rw [hEh, hEg]
  have h1 := clientAverage_const hb_h (gradient (h k) (X_ t ω k))
  have h2 := clientAverage_const hb_g (adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω)))
  rw [clientAverage_def] at h1 h2; rw [h1, h2]
/-- Per-client minibatch variance bound $\sigma_h^2 / b_h + B_f^2 \sigma_g^2 / b_g$. -/
theorem integral_norm_gradPhiStoch_sub_cond_sq_le_one (hb_h : 0 < b_h) (hb_g : 0 < b_g) (t : ℕ)
    (k : Fin K) : (∫ ω', ‖gS_ t ω' k - gC_ t ω'.1 k‖ ^ 2 ∂(μH_ (t + 1))) ≤
      σ_h ^ 2 / (b_h : ℝ) + B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ) := by
  have hLip := hSLip.toLipAssump hVar
  have hint : Integrable (fun ω' : H_ (t + 1) ↦ ‖gS_ t ω' k - gC_ t ω'.1 k‖ ^ 2) (μH_ (t + 1)) :=
    integrable_norm_sub_sq (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t k)
      ((stronglyMeasurable_fedDROGradPhiCond (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
        (x₀ := x₀) (y₀ := y₀) hSLip hVar t k).comp_measurable measurable_fst)
      (integrable_norm_gradPhiStoch_sq hSLip hVar t k) (by
        rw [fedDROHistMeasure_succ]
        exact (integrable_norm_gradPhiCond_sq hSLip hVar t k).comp_fst _)
  rw [fedDROHistMeasure_succ, integral_prod _ hint]
  have hbound : (∫ ω : H_ t, ∫ s : S_, ‖gS_ t (ω, s) k - gC_ t ω k‖ ^ 2 ∂μS_ ∂(μH_ t)) ≤
      ∫ _ : H_ t, (σ_h ^ 2 / (b_h : ℝ) + B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)) ∂(μH_ t) :=
    integral_mono hint.integral_prod_left (integrable_const _) fun ω ↦ by
      obtain ⟨hmH, h2H, h0H, hHvar⟩ := delta_gradH_props hVar k (X_ t ω k)
      obtain ⟨hmG, h2G, h0G, hGvar⟩ := delta_adjJac_props hLip hVar k (X_ t ω k) (bY_ t ω)
      let uH : BH_ → ℝ^d :=
        fun ξ ↦ clientAverage (fun i ↦ gradHStoch k (X_ t ω k) (ξ k i) - gradient (h k) (X_ t ω k))
      let uG : BG_ → ℝ^d := fun ζ ↦ clientAverage (fun j ↦
        adjJacGStoch k (X_ t ω k) (ζ k j) (gradient f (bY_ t ω)) -
          adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω)))
      change (∫ s : S_, ‖gS_ t (ω, s) k - gC_ t ω k‖ ^ 2 ∂μS_) ≤ _
      simp_rw [show ∀ s : S_, gS_ t (ω, s) k - gC_ t ω k = uH s.1.1 + uG s.1.2 from
        fun s ↦ gradPhiStoch_sub_cond_eq hb_h hb_g t ω s k]
      rw [fedDROStepMeasure_def, integral_fun_fst (ν := μBG_) (fun r : BH_ × BG_ ↦
        ‖uH r.1 + uG r.2‖ ^ 2), probReal_univ, one_smul, integral_sq_add_indep (u := uH) (v := uG)
          (stronglyMeasurable_clientAverage fun i ↦ hmH.comp_measurable (measurable_pi_apply₂ k i))
          (stronglyMeasurable_clientAverage fun j ↦ hmG.comp_measurable (measurable_pi_apply₂ k j))
          (by rw [fedDROBatchHMeasure_def]
              exact integrable_norm_clientAverage_sq
                (fun i ↦ hmH.comp_measurable (measurable_pi_apply₂ k i))
                fun i ↦ integrable_pi_apply₂ k i h2H)
          (by rw [fedDROBatchGMeasure_def]
              exact integrable_norm_clientAverage_sq
                (fun j ↦ hmG.comp_measurable (measurable_pi_apply₂ k j))
                fun j ↦ integrable_pi_apply₂ k j h2G)
          (by simp_rw [uG, clientAverage_def, fedDROBatchGMeasure_def]
              rw [integral_smul, integral_finsetSum Finset.univ fun j _ ↦
                integrable_pi_apply₂ k j (integrable_of_norm_sq hmG h2G)]
              simp [integral_pi_apply₂ k _ hmG, h0G]),
          fedDROBatchHMeasure_def, fedDROBatchGMeasure_def]
      linarith [integral_sq_one_client_le hb_h k hmH h2H h0H hHvar,
        integral_sq_one_client_le hb_g k hmG h2G h0G hGvar]
  rwa [integral_const, probReal_univ, one_smul] at hbound
/-- Client-averaged minibatch variance bound (Term II in Lemma G.3). -/
theorem integral_norm_avg_gradPhiStoch_sub_cond_sq_le (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g)
    (t : ℕ) :
    (∫ ω', ‖clientAverage (gS_ t ω') - clientAverage (gC_ t ω'.1)‖ ^ 2 ∂(μH_ (t + 1))) ≤
      2 * σ_h ^ 2 / ((K : ℝ) * (b_h : ℝ)) + 2 * B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) * (b_g : ℝ)) := by
  have hLip := hSLip.toLipAssump hVar
  have hint : Integrable (fun ω' : H_ (t + 1) ↦
      ‖clientAverage (gS_ t ω') - clientAverage (gC_ t ω'.1)‖ ^ 2) (μH_ (t + 1)) :=
    integrable_norm_sub_sq
      (stronglyMeasurable_clientAverage (stronglyMeasurable_fedDROGradPhiStoch hSLip hVar t))
      ((stronglyMeasurable_clientAverage (stronglyMeasurable_fedDROGradPhiCond
        (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
        hSLip hVar t)).comp_measurable measurable_fst)
      (integrable_norm_gradPhiStoch_avg_sq hSLip hVar t)
      (by rw [fedDROHistMeasure_succ]
          exact (integrable_norm_gradPhiCond_avg_sq hSLip hVar t).comp_fst _)
  rw [fedDROHistMeasure_succ, integral_prod _ hint]
  have hbound : (∫ ω : H_ t, ∫ s : S_,
        ‖clientAverage (gS_ t (ω, s)) - clientAverage (gC_ t ω)‖ ^ 2 ∂μS_ ∂(μH_ t)) ≤
      ∫ _ : H_ t, (2 * σ_h ^ 2 / ((K : ℝ) * (b_h : ℝ)) +
        2 * B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) * (b_g : ℝ))) ∂(μH_ t) :=
    integral_mono hint.integral_prod_left (integrable_const _) fun ω ↦ by
      let δH : Fin K → Ω_h → ℝ^d :=
        fun k a ↦ gradHStoch k (X_ t ω k) a - gradient (h k) (X_ t ω k)
      let δG : Fin K → Ω_g → ℝ^d := fun k a ↦
        adjJacGStoch k (X_ t ω k) a (gradient f (bY_ t ω)) -
          adjointJacobian (g k) (X_ t ω k) (gradient f (bY_ t ω))
      have hH := fun k ↦ delta_gradH_props hVar k (X_ t ω k)
      have hG := fun k ↦ delta_adjJac_props hLip hVar k (X_ t ω k) (bY_ t ω)
      let uH : BH_ → ℝ^d := fun ξ ↦ clientAverage (fun k ↦ clientAverage (fun i ↦ δH k (ξ k i)))
      let uG : BG_ → ℝ^d := fun ζ ↦ clientAverage (fun k ↦ clientAverage (fun j ↦ δG k (ζ k j)))
      change (∫ s : S_, ‖clientAverage (gS_ t (ω, s)) - clientAverage (gC_ t ω)‖ ^ 2 ∂μS_) ≤ _
      simp_rw [show ∀ s : S_, clientAverage (gS_ t (ω, s)) - clientAverage (gC_ t ω) =
          uH s.1.1 + uG s.1.2 from fun s ↦ by
        rw [← clientAverage_sub]; dsimp only [uH, uG]; rw [← clientAverage_add]
        exact congrArg clientAverage (funext fun k ↦ gradPhiStoch_sub_cond_eq hb_h hb_g t ω s k)]
      rw [fedDROStepMeasure_def, integral_fun_fst (ν := μBG_) (fun r : BH_ × BG_ ↦
        ‖uH r.1 + uG r.2‖ ^ 2), probReal_univ, one_smul]
      obtain ⟨hmuH, hi2H, _⟩ := batch_avg_props (φ := δH) (fun k ↦ (hH k).1)
        (fun k ↦ (hH k).2.1) (fun k ↦ (hH k).2.2.1)
      obtain ⟨hmuG, hi2G, _⟩ := batch_avg_props (φ := δG) (fun k ↦ (hG k).1)
        (fun k ↦ (hG k).2.1) (fun k ↦ (hG k).2.2.1)
      rw [← fedDROBatchHMeasure_def] at hi2H; rw [← fedDROBatchGMeasure_def] at hi2G
      have hle2 := integral_norm_add_sq_le (u := fun r : BH_ × BG_ ↦ uH r.1)
        (v := fun r : BH_ × BG_ ↦ uG r.2) (hmuH.comp_measurable measurable_fst)
        (hmuG.comp_measurable measurable_snd) (hi2H.comp_fst μBG_) (hi2G.comp_snd μBH_)
      rw [integral_fun_fst (μ := μBH_) (ν := μBG_) (fun ξ ↦ ‖uH ξ‖ ^ 2), probReal_univ, one_smul,
        integral_fun_snd (μ := μBH_) (ν := μBG_) (fun ζ ↦ ‖uG ζ‖ ^ 2), probReal_univ, one_smul]
        at hle2
      have hvarH := integral_sq_batch_avg_le hK hb_h (φ := δH) (fun k ↦ (hH k).1)
        (fun k ↦ (hH k).2.1) (fun k ↦ (hH k).2.2.1) (fun k ↦ (hH k).2.2.2)
      have hvarG := integral_sq_batch_avg_le hK hb_g (φ := δG) (fun k ↦ (hG k).1)
        (fun k ↦ (hG k).2.1) (fun k ↦ (hG k).2.2.1) (fun k ↦ (hG k).2.2.2)
      rw [← fedDROBatchHMeasure_def] at hvarH; rw [← fedDROBatchGMeasure_def] at hvarG
      calc _ ≤ 2 * (σ_h ^ 2 / ((K : ℝ) * (b_h : ℝ))) +
              2 * (B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) * (b_g : ℝ))) := by linarith
        _ = _ := by ring
  rwa [integral_const, probReal_univ, one_smul] at hbound
omit [∀ k, IsProbabilityMeasure (μ_h k)] in
private lemma y_tracking_slice_bound (hK : 0 < K) (hb_g : 0 < b_g) (t : ℕ)
    (p : H_ t × (BH_ × BG_)) :
    (∫ ζ : BG_, ‖bY_ (t + 1) (p.1, (p.2, ζ)) - clientAverage (fun k ↦ g k (XN_ t p k))‖ ^ 2 ∂μBG_)
      ≤ (1 - β (t + 1)) ^ 2 * ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 +
        2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ)) +
        2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((b_g : ℝ) * (K : ℝ) ^ 2) *
          ∑ k : Fin K, ‖XN_ t p k - X_ t p.1 k‖ ^ 2 := by
  let cPrev : ℝ^d_g := (1 - β (t + 1)) • (bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k)))
  let δDiff : Fin K → Ω_g → ℝ^d_g := fun k a ↦
    (g k (X_ t p.1 k) - g k (XN_ t p k)) - (gStoch k (X_ t p.1 k) a - gStoch k (XN_ t p k) a)
  let δCurr : Fin K → Ω_g → ℝ^d_g := fun k a ↦ gStoch k (XN_ t p k) a - g k (XN_ t p k)
  let wDiff : BG_ → ℝ^d_g := fun ζ ↦ clientAverage (fun k ↦ clientAverage (fun j ↦ δDiff k (ζ k j)))
  let wCurr : BG_ → ℝ^d_g := fun ζ ↦ clientAverage (fun k ↦ clientAverage (fun j ↦ δCurr k (ζ k j)))
  let wTot : BG_ → ℝ^d_g := fun ζ ↦ (1 - β (t + 1)) • wDiff ζ + β (t + 1) • wCurr ζ
  have hmDiff : ∀ k, StronglyMeasurable (δDiff k) := fun k ↦
    stronglyMeasurable_const.sub ((hVar.meas_g k (X_ t p.1 k)).sub (hVar.meas_g k (XN_ t p k)))
  have hmCurr : ∀ k, StronglyMeasurable (δCurr k) := fun k ↦
    (hVar.meas_g k (XN_ t p k)).sub stronglyMeasurable_const
  have h2Curr : ∀ k, Integrable (fun a ↦ ‖δCurr k a‖ ^ 2) (μ_g k) := fun k ↦ hVar.int_var_g k _
  have h2Diff : ∀ k, Integrable (fun a ↦ ‖δDiff k a‖ ^ 2) (μ_g k) := fun k ↦
    integrable_norm_sub_sq (u := fun _ ↦ g k (X_ t p.1 k) - g k (XN_ t p k))
      stronglyMeasurable_const ((hVar.meas_g k (X_ t p.1 k)).sub (hVar.meas_g k (XN_ t p k)))
      (integrable_const _) ((hSLip.msLip_g k).2.1 (X_ t p.1 k) (XN_ t p k))
  have h0Curr : ∀ k, (∫ a, δCurr k a ∂(μ_g k)) = 0 := fun k ↦ by
    dsimp only [δCurr]; rw [integral_sub (hVar.integrable_gStoch k _) (integrable_const _),
      hVar.unbiased_g, integral_const, probReal_univ, one_smul, sub_self]
  have h0Diff : ∀ k, (∫ a, δDiff k a ∂(μ_g k)) = 0 := fun k ↦ by
    have hIntDiff : Integrable (fun a ↦ gStoch k (X_ t p.1 k) a - gStoch k (XN_ t p k) a)
        (μ_g k) := (hVar.integrable_gStoch k _).sub (hVar.integrable_gStoch k _)
    dsimp only [δDiff]; rw [integral_sub (integrable_const _) hIntDiff, integral_const,
      probReal_univ, one_smul, integral_sub (hVar.integrable_gStoch k _)
      (hVar.integrable_gStoch k _), hVar.unbiased_g, hVar.unbiased_g, sub_self]
  obtain ⟨hmwDiff, hi2wDiff, h0wDiff⟩ := batch_avg_props (φ := δDiff) hmDiff h2Diff h0Diff
  obtain ⟨hmwCurr, hi2wCurr, h0wCurr⟩ := batch_avg_props (φ := δCurr) hmCurr h2Curr h0Curr
  rw [← fedDROBatchGMeasure_def] at hi2wDiff h0wDiff hi2wCurr h0wCurr
  have hmwTot : StronglyMeasurable wTot :=
    (hmwDiff.const_smul (1 - β (t + 1))).add (hmwCurr.const_smul (β (t + 1)))
  have hi2wTot : Integrable (fun ζ ↦ ‖wTot ζ‖ ^ 2) μBG_ :=
    integrable_norm_add_sq (hmwDiff.const_smul (1 - β (t + 1))) (hmwCurr.const_smul (β (t + 1)))
      (integrable_norm_smul_sq _ hi2wDiff) (integrable_norm_smul_sq _ hi2wCurr)
  have horth : (∫ ζ : BG_, ‖bY_ (t + 1) (p.1, (p.2, ζ)) -
      clientAverage (fun k ↦ g k (XN_ t p k))‖ ^ 2 ∂μBG_) =
      ‖cPrev‖ ^ 2 + ∫ ζ, ‖wTot ζ‖ ^ 2 ∂μBG_ := by
    simp_rw [show ∀ ζ : BG_,
        ‖bY_ (t + 1) (p.1, (p.2, ζ)) - clientAverage (fun k ↦ g k (XN_ t p k))‖ ^ 2 =
          ‖cPrev + wTot ζ‖ ^ 2 from fun ζ ↦ by
      congr 2; rw [fedDROBarY_def, ← clientAverage_sub]
      simp_rw [show ∀ k, Y_ (t + 1) (p.1, (p.2, ζ)) k - g k (XN_ t p k) =
          (1 - β (t + 1)) • (Y_ t p.1 k - g k (X_ t p.1 k)) +
            ((1 - β (t + 1)) • clientAverage (fun j ↦ δDiff k (ζ k j)) +
              β (t + 1) • clientAverage (fun j ↦ δCurr k (ζ k j))) from fun k ↦ by
        rw [fedDROY_succ, fedDROX_succ_eq_nextPair,
          localEmbeddingUpdate_sub_eq (β (t + 1)) (Y_ t p.1 k) (g k (X_ t p.1 k)) (g k (XN_ t p k))]
        dsimp only [δDiff, δCurr]
        rw [clientAverage_sub, clientAverage_const hb_g, clientAverage_sub, clientAverage_sub,
          clientAverage_const hb_g],
        clientAverage_add, clientAverage_smul, clientAverage_sub]; rfl, norm_add_sq_real]
    have hiCross : Integrable (fun ζ ↦ 2 * inner ℝ cPrev (wTot ζ)) μBG_ :=
      (integrable_inner_of_sq (u := fun _ ↦ cPrev) stronglyMeasurable_const hmwTot
        (integrable_const _) hi2wTot).const_mul 2
    have hiLeft : Integrable (fun ζ ↦ ‖cPrev‖ ^ 2 + 2 * inner ℝ cPrev (wTot ζ)) μBG_ :=
      (integrable_const _).add hiCross
    have hiWD : Integrable (fun ζ ↦ (1 - β (t + 1)) • wDiff ζ) μBG_ :=
      (integrable_of_norm_sq hmwDiff hi2wDiff).smul (1 - β (t + 1))
    have hiWC : Integrable (fun ζ ↦ β (t + 1) • wCurr ζ) μBG_ :=
      (integrable_of_norm_sq hmwCurr hi2wCurr).smul (β (t + 1))
    rw [integral_add hiLeft hi2wTot, integral_add (integrable_const _) hiCross, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_inner (integrable_of_norm_sq hmwTot
        hi2wTot), show (∫ ζ, wTot ζ ∂μBG_) = 0 by
        dsimp only [wTot]; rw [integral_add hiWD hiWC, integral_smul, integral_smul, h0wDiff,
          h0wCurr, smul_zero, smul_zero, add_zero], inner_zero_right, mul_zero, add_zero]
  have hwTot_le := integral_norm_add_sq_le
    (u := fun ζ ↦ (1 - β (t + 1)) • wDiff ζ) (v := fun ζ ↦ β (t + 1) • wCurr ζ)
    (hmwDiff.const_smul (1 - β (t + 1))) (hmwCurr.const_smul (β (t + 1)))
    (integrable_norm_smul_sq _ hi2wDiff) (integrable_norm_smul_sq _ hi2wCurr)
  simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul] at hwTot_le
  have hvarCurr : (∫ ζ, ‖wCurr ζ‖ ^ 2 ∂μBG_) ≤ σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ)) := by
    rw [fedDROBatchGMeasure_def, mul_comm (b_g : ℝ)]
    exact integral_sq_batch_avg_le hK hb_g (φ := δCurr) hmCurr h2Curr h0Curr fun k ↦ hVar.var_g k _
  have hvarDiff : (∫ ζ, ‖wDiff ζ‖ ^ 2 ∂μBG_) ≤
      B_g ^ 2 / ((b_g : ℝ) * (K : ℝ) ^ 2) * ∑ k : Fin K, ‖XN_ t p k - X_ t p.1 k‖ ^ 2 := by
    rw [fedDROBatchGMeasure_def, integral_sq_batch_avg hK hb_g (φ := δDiff) hmDiff h2Diff h0Diff]
    have hDiff1 : ∀ k, (∫ a, ‖δDiff k a‖ ^ 2 ∂(μ_g k)) ≤ B_g ^ 2 * ‖XN_ t p k - X_ t p.1 k‖ ^ 2 :=
      fun k ↦ (integral_norm_sub_mean_sq_le
        (Z := fun a ↦ gStoch k (X_ t p.1 k) a - gStoch k (XN_ t p k) a)
        ((hVar.meas_g k _).sub (hVar.meas_g k _)) ((hSLip.msLip_g k).2.1 (X_ t p.1 k) (XN_ t p k))
        (by rw [integral_sub (hVar.integrable_gStoch k _) (hVar.integrable_gStoch k _),
          hVar.unbiased_g, hVar.unbiased_g])).trans
        (by simpa only [norm_sub_rev] using (hSLip.msLip_g k).2.2 (X_ t p.1 k) (XN_ t p k))
    calc _ ≤ ((K : ℝ) ^ 2 * (b_g : ℝ))⁻¹ * ∑ k : Fin K, (B_g ^ 2 * ‖XN_ t p k - X_ t p.1 k‖ ^ 2) :=
          by gcongr with k; exact hDiff1 k
      _ = _ := by rw [← Finset.mul_sum]; ring
  rw [horth, show ‖cPrev‖ ^ 2 =
      (1 - β (t + 1)) ^ 2 * ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 by
    dsimp only [cPrev]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]]
  have h1 := mul_le_mul_of_nonneg_left hvarDiff (mul_nonneg zero_le_two (sq_nonneg (1 - β (t + 1))))
  have h2 := mul_le_mul_of_nonneg_left hvarCurr (mul_nonneg zero_le_two (sq_nonneg (β (t + 1))))
  dsimp only [wTot] at *
  calc _ ≤ (1 - β (t + 1)) ^ 2 * ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 +
          (2 * (1 - β (t + 1)) ^ 2 * (B_g ^ 2 / ((b_g : ℝ) * (K : ℝ) ^ 2) *
            ∑ k : Fin K, ‖XN_ t p k - X_ t p.1 k‖ ^ 2) +
          2 * (β (t + 1)) ^ 2 * (σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ)))) := by linarith
    _ = _ := by ring
/-- Embedding tracking error recursion (Steps (a)–(f) of Lemma G.5). -/
theorem integral_y_tracking_succ_bound (hK : 0 < K) (hb_g : 0 < b_g) (t : ℕ) :
    (∫ ω', ‖bY_ (t + 1) ω' - clientAverage (fun k ↦ g k (X_ (t + 1) ω' k))‖ ^ 2 ∂(μH_ (t + 1))) ≤
      (1 - β (t + 1)) ^ 2 * (∫ ω, ‖bY_ t ω - clientAverage (fun k ↦ g k (X_ t ω k))‖ ^ 2 ∂(μH_ t)) +
        2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ)) +
        2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((b_g : ℝ) * (K : ℝ) ^ 2) *
          ∑ k : Fin K, ∫ ω', ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 ∂(μH_ (t + 1)) := by
  let νGrad := (μH_ t).prod ((μBH_).prod μBG_)
  let hmp := measurePreserving_prodAssoc (μH_ t) ((μBH_).prod μBG_) μBG_
  let P_ := H_ t × (BH_ × BG_)
  let Track : P_ × BG_ → ℝ := fun q ↦
    ‖bY_ (t + 1) (q.1.1, (q.1.2, q.2)) - clientAverage (fun k ↦ g k (XN_ t q.1 k))‖ ^ 2
  have hTrackEq : (fun ω' : H_ (t + 1) ↦
      ‖bY_ (t + 1) ω' - clientAverage (fun k ↦ g k (X_ (t + 1) ω' k))‖ ^ 2) =
      fun ω' ↦ Track (MeasurableEquiv.prodAssoc.symm ω') := funext fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
  have hiTrack : Integrable Track (νGrad.prod μBG_) := by
    have h0 := integrable_norm_tracking_sq (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
      (x₀ := x₀) (y₀ := y₀) hSLip hVar (t + 1)
    rw [fedDROHistMeasure_succ, fedDROStepMeasure_def, hTrackEq] at h0
    exact (hmp.symm.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mp h0
  have hiDisp : ∀ k, Integrable (fun p : P_ ↦ ‖XN_ t p k - X_ t p.1 k‖ ^ 2) νGrad := fun k ↦ by
    have hiStep : Integrable (fun ω' : H_ (t + 1) ↦ ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2)
        (μH_ (t + 1)) := integrable_norm_sub_sq
      (stronglyMeasurable_fedDROX hSLip hVar (t + 1) k)
      ((stronglyMeasurable_fedDROX (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I)
        (x₀ := x₀) (y₀ := y₀) hSLip hVar t k).comp_measurable measurable_fst)
      (integrable_norm_fedDROX_sq hSLip hVar (t + 1) k)
      (by rw [fedDROHistMeasure_succ]; exact (integrable_norm_fedDROX_sq hSLip hVar t k).comp_fst _)
    rw [fedDROHistMeasure_succ, fedDROStepMeasure_def] at hiStep
    exact ((hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr (by
      simpa only [fedDROX_succ_eq_nextPair] using hiStep)).of_comp_fst
      (IsProbabilityMeasure.ne_zero _)
  have hiPrevTrack : Integrable
      (fun p : P_ ↦ ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2) νGrad :=
    (integrable_norm_tracking_sq hSLip hVar t).comp_fst ((μBH_).prod μBG_)
  have hiRHS1 : Integrable (fun p : P_ ↦
      (1 - β (t + 1)) ^ 2 * ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 +
        2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ))) νGrad :=
    (hiPrevTrack.const_mul _).add (integrable_const _)
  have hiRHS2 : Integrable (fun p : P_ ↦ 2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 /
      ((b_g : ℝ) * (K : ℝ) ^ 2) * ∑ k : Fin K, ‖XN_ t p k - X_ t p.1 k‖ ^ 2) νGrad :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hiDisp k).const_mul _
  have hLHS : (∫ ω', ‖bY_ (t + 1) ω' - clientAverage (fun k ↦ g k (X_ (t + 1) ω' k))‖ ^ 2
        ∂(μH_ (t + 1))) = ∫ p : P_, ∫ ζ : BG_, Track (p, ζ) ∂μBG_ ∂νGrad := by
    rw [fedDROHistMeasure_succ, fedDROStepMeasure_def, hTrackEq,
      hmp.symm.integral_comp' (g := Track), integral_prod _ hiTrack]
  rw [hLHS]
  have hmono : (∫ p : P_, ∫ ζ : BG_, Track (p, ζ) ∂μBG_ ∂νGrad) ≤
      ∫ p : P_, (((1 - β (t + 1)) ^ 2 * ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 +
          2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / ((b_g : ℝ) * (K : ℝ))) +
        2 * (1 - β (t + 1)) ^ 2 * B_g ^ 2 / ((b_g : ℝ) * (K : ℝ) ^ 2) *
          ∑ k : Fin K, ‖XN_ t p k - X_ t p.1 k‖ ^ 2) ∂νGrad :=
    integral_mono hiTrack.integral_prod_left (hiRHS1.add hiRHS2)
      (y_tracking_slice_bound hSLip hVar hK hb_g t)
  rw [integral_add hiRHS1 hiRHS2, integral_add (hiPrevTrack.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hiDisp k] at hmono
  have hPrevEq : (∫ p : P_, ‖bY_ t p.1 - clientAverage (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 ∂νGrad) =
      ∫ ω, ‖bY_ t ω - clientAverage (fun k ↦ g k (X_ t ω k))‖ ^ 2 ∂(μH_ t) := by
    dsimp only [νGrad]
    rw [integral_fun_fst (μ := μH_ t) (ν := (μBH_).prod μBG_)
      (fun ω ↦ ‖bY_ t ω - clientAverage (fun k ↦ g k (X_ t ω k))‖ ^ 2), probReal_univ, one_smul]
  have hDispEq : ∀ k, (∫ p : P_, ‖XN_ t p k - X_ t p.1 k‖ ^ 2 ∂νGrad) =
      ∫ ω', ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 ∂(μH_ (t + 1)) := fun k ↦ by
    have h1 := integral_fun_fst (μ := νGrad) (ν := μBG_) (fun p : P_ ↦ ‖XN_ t p k - X_ t p.1 k‖ ^ 2)
    rw [probReal_univ, one_smul] at h1; rw [← h1, fedDROHistMeasure_succ, fedDROStepMeasure_def]
    exact (hmp.symm.integral_comp' (g := fun q : P_ × BG_ ↦ ‖XN_ t q.1 k - X_ t q.1.1 k‖ ^ 2)).symm
  simpa only [hPrevEq, hDispEq] using hmono
end Section5Main
end Regularity
end FedDROProcess
end Papers.arxiv_2311_12652
