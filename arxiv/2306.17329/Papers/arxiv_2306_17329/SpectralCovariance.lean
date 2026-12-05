module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
public import Papers.arxiv_2306_17329.EstimatorMABC

/-!
# Spectral Covariance Theory, Effective Dimensions, and Fractional Source Smoothness

This module develops the spectral theory of positive trace-class covariance operators $\Sigma$ on a
reproducing kernel Hilbert space $\mathcal{H}$, including separability of continuous-kernel RKHSs
over separable covariate spaces, canonical effective dimensions $N_{\Sigma,1}(\lambda)$ and
$N_{\Sigma,2}(\lambda)$ defined on singular values `SigmaCov.singularValue`, basis-sum trace and
Hilbert–Schmidt norm identities on `TauCeti` Hilbert–Schmidt APIs, finite-dimensional dimension
bounds, and fractional-power source smoothness $(\mathcal{A}_4)$ via Mathlib's continuous
functional calculus `CFC.rpow`,
under standard Lean axioms.

## Main declarations

* `separableSpace_of_rkhs`, `posSqrt_eigenvector`: separability of $\mathcal{H}$ when $X$ is
  separable and $x \mapsto k(\cdot, x)$ is continuous, and action of `posSqrt` on eigenvectors.
* `effectiveDimOne`, `effectiveDimTwo`, `sq_hilbertSchmidtNorm_eq_tsum_norm_sq`,
  `tsum_inner_eq_tsum_singularValue`, `tsum_inner_whitened_eq_effectiveDimOne`,
  `tsum_inner_resolventOp_comp_eq_effectiveDimOne`, `hilbertSchmidtEnergy_whitened_ne_top`,
  `sq_hilbertSchmidtNorm_whitened_eq_effectiveDimTwo`, `effectiveDimOne_le_finrank`,
  `finrank_mul_eta_le_sum_inner`: canonical effective dimensions, basis-sum/Hilbert–Schmidt
  characterizations, and finite-dimensional bounds.
* `HasSourceSmoothness`, `norm_resolventSqrt_comp_rpow_le`,
  `HasSourceSmoothness.norm_resolventSqrt_le`, `estResidualNorm_le_of_hasSourceSmoothness`:
  Assumption $(\mathcal{A}_4)$ via `SigmaCov ^ γ` (`CFC.rpow`) and spectral bias bound.

## Source correspondence

* Section 2.2: `separableSpace_of_rkhs`.
* Section 4 and Sections 7.1–7.2: `effectiveDimOne`, `effectiveDimTwo`,
  `tsum_inner_resolventOp_comp_eq_effectiveDimOne`,
  `sq_hilbertSchmidtNorm_whitened_eq_effectiveDimTwo`, `effectiveDimOne_le_finrank`,
  `HasSourceSmoothness`, `HasSourceSmoothness.norm_resolventSqrt_le`.
-/

public section

open Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

/-! ### 1. Separability of continuous-kernel RKHSs and square-root eigenvector calculus -/

section RKHSAndPosSqrtHelpers

/-- An RKHS $\mathcal{H}$ over a separable topological space $X$ with continuous feature map
$x \mapsto k(\cdot, x)$ is a separable Hilbert space. -/
theorem separableSpace_of_rkhs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [TopologicalSpace X] [SeparableSpace X] [RKHS ℝ H X ℝ]
    (hCont : Continuous (rkhsFeature H (X := X))) : SeparableSpace H := by
  have hrange : IsSeparable (Set.range (rkhsFeature H (X := X))) := by
    rw [← Set.image_univ]
    exact (isSeparable_univ_iff.mpr ‹SeparableSpace X›).image hCont
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range (rkhsFeature H (X := X)))
  have hspan : IsSeparable (S.topologicalClosure : Set H) :=
    isSeparable_closure.mpr (hrange.span (R := ℝ))
  have htop : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro f hf
    refine RKHS.coeCLM_injective (𝕜 := ℝ) (H := H) (X := X) (V := ℝ) ?_
    ext x
    have hfx : ⟪rkhsFeature H x, f⟫_ℝ = 0 :=
      hf (rkhsFeature H x) (S.le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩))
    simpa [rkhsFeature_inner] using hfx
  have hclosure_univ : (S.topologicalClosure : Set H) = Set.univ := congr_arg SetLike.coe htop
  rw [hclosure_univ] at hspan
  exact isSeparable_univ_iff.mp hspan

/-- If $0 \le A$ and $A v = \mu \cdot v$ with $\mu \ge 0$, then
$A^{1/2} v = \sqrt{\mu} \cdot v$. -/
theorem posSqrt_eigenvector {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} (hA : 0 ≤ A) {μ : ℝ} (hμ : 0 ≤ μ) {v : H}
    (hv : A v = μ • v) : A.posSqrt v = Real.sqrt μ • v := by
  set B : H →L[ℝ] H := A.posSqrt
  have hBB : B ∘L B = A := posSqrt_comp_posSqrt hA
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hnorm : ‖B v‖ ^ 2 = 0 := by
      rw [norm_posSqrt_apply_sq hA, hv, zero_smul, inner_zero_left]; rfl
    have hBv : B v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    simp [B, hBv]
  · set y : H := B v - Real.sqrt μ • v
    have hsum_zero : B y + Real.sqrt μ • y = 0 := by
      have hBBv : B (B v) = μ • v := by rw [← comp_apply, hBB, hv]
      simp only [y, map_sub, map_smul, smul_sub, smul_smul, Real.mul_self_sqrt hμ, hBBv]
      abel
    have hinner0 : ⟪B y, y⟫_ℝ + Real.sqrt μ * ‖y‖ ^ 2 = 0 := by
      have h := congr_arg (fun z ↦ ⟪z, y⟫_ℝ) hsum_zero
      simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, inner_zero_left] using h
    have hBy_nonneg : 0 ≤ ⟪B y, y⟫_ℝ := (isPositive_posSqrt A).re_inner_nonneg_left y
    have hsq0 : ‖y‖ ^ 2 = 0 := by
      have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ_pos
      nlinarith [sq_nonneg ‖y‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

end RKHSAndPosSqrtHelpers

/-! ### 2. Canonical effective dimensions, spectral trace/HS identities, and finite-dim bounds -/

section EffectiveDimensions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-order effective dimension
$N_{\Sigma,1}(\lambda) = \sum_{m=0}^\infty \frac{\eta_m(\Sigma)}{\eta_m(\Sigma) + \lambda}$
defined on the canonical singular values `SigmaCov.singularValue m`. -/
noncomputable def effectiveDimOne (SigmaCov : H →L[ℝ] H) (lam : ℝ) : ℝ :=
  ∑' m : ℕ, (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)

theorem effectiveDimOne_def (SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    effectiveDimOne SigmaCov lam =
      ∑' m : ℕ, (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) := by rfl

/-- Second-order effective dimension
$N_{\Sigma,2}(\lambda) = \sum_{m=0}^\infty \left(\frac{\eta_m(\Sigma)}{\eta_m(\Sigma) + \lambda}
\right)^2$ defined on `SigmaCov.singularValue m`. -/
noncomputable def effectiveDimTwo (SigmaCov : H →L[ℝ] H) (lam : ℝ) : ℝ :=
  ∑' m : ℕ, ((SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)) ^ 2

theorem effectiveDimTwo_def (SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    effectiveDimTwo SigmaCov lam =
      ∑' m : ℕ, ((SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)) ^ 2 := by
  rfl

theorem effectiveDimOne_nonneg (SigmaCov : H →L[ℝ] H) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ effectiveDimOne SigmaCov lam :=
  tsum_nonneg fun _ ↦ div_nonneg (NNReal.coe_nonneg _)
    (add_nonneg (NNReal.coe_nonneg _) hlam.le)

theorem effectiveDimTwo_nonneg (SigmaCov : H →L[ℝ] H) (lam : ℝ) :
    0 ≤ effectiveDimTwo SigmaCov lam :=
  tsum_nonneg fun _ ↦ sq_nonneg _

theorem summable_effectiveDimOne_of_summable_singularValue {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun m : ℕ ↦
      (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)) := by
  have hreal : Summable (fun m : ℕ ↦ (SigmaCov.singularValue m : ℝ)) :=
    NNReal.summable_coe.mpr hTr
  refine Summable.of_nonneg_of_le
    (fun _ ↦ div_nonneg (NNReal.coe_nonneg _) (add_nonneg (NNReal.coe_nonneg _) hlam.le))
    (fun _ ↦ ?_) (hreal.mul_right lam⁻¹)
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) hlam
    (le_add_of_nonneg_left (NNReal.coe_nonneg _))

theorem summable_effectiveDimTwo_of_summable_singularValue {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun m : ℕ ↦
      ((SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    (summable_effectiveDimOne_of_summable_singularValue hTr hlam)
  have h0 : 0 ≤ (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) :=
    div_nonneg (NNReal.coe_nonneg _) (add_nonneg (NNReal.coe_nonneg _) hlam.le)
  have h1 : (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hlam.le)
      (add_nonneg (NNReal.coe_nonneg _) hlam.le)
  nlinarith

theorem effectiveDimTwo_le_effectiveDimOne_of_summable_singularValue {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimTwo SigmaCov lam ≤ effectiveDimOne SigmaCov lam := by
  refine (summable_effectiveDimTwo_of_summable_singularValue hTr hlam).tsum_le_tsum (fun m ↦ ?_)
    (summable_effectiveDimOne_of_summable_singularValue hTr hlam)
  have h0 : 0 ≤ (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) :=
    div_nonneg (NNReal.coe_nonneg _) (add_nonneg (NNReal.coe_nonneg _) hlam.le)
  have h1 : (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) ≤ 1 :=
    div_le_one_of_le₀ (le_add_of_nonneg_right hlam.le)
      (add_nonneg (NNReal.coe_nonneg _) hlam.le)
  nlinarith

/-- In finite dimension, `SigmaCov.singularValue` has finite support and is summable. -/
theorem summable_singularValue_of_finiteDimensional [FiniteDimensional ℝ H]
    (SigmaCov : H →L[ℝ] H) : Summable SigmaCov.singularValue := by
  refine summable_of_ne_finset_zero (s := Finset.range (Module.finrank ℝ H)) fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  refine SigmaCov.singularValue_eq_zero_of_rank_domain_le ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hm

/-- **Finite-dimensional effective dimension bound:**
$N_{\Sigma,1}(\lambda) \le \mathrm{finrank}\ \mathbb{R}\ \mathcal{H}$ for all $\lambda > 0$. -/
theorem effectiveDimOne_le_finrank [FiniteDimensional ℝ H] (SigmaCov : H →L[ℝ] H)
    {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimOne SigmaCov lam ≤ (Module.finrank ℝ H : ℝ) := by
  set d : ℕ := Module.finrank ℝ H
  have hzero : ∀ m ∉ Finset.range d,
      (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam) = 0 := by
    intro m hm
    rw [Finset.mem_range, not_lt] at hm
    have hs0 : SigmaCov.singularValue m = 0 :=
      SigmaCov.singularValue_eq_zero_of_rank_domain_le (by
        rw [← Module.finrank_eq_rank]
        exact_mod_cast hm)
    simp [hs0]
  rw [effectiveDimOne_def, tsum_eq_sum hzero]
  calc ∑ m ∈ Finset.range d,
        (SigmaCov.singularValue m : ℝ) / ((SigmaCov.singularValue m : ℝ) + lam)
      ≤ ∑ _m ∈ Finset.range d, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦
        div_le_one_of_le₀ (le_add_of_nonneg_right hlam.le)
          (add_nonneg (NNReal.coe_nonneg _) hlam.le)
    _ = (d : ℝ) := by simp

theorem effectiveDimTwo_le_finrank [FiniteDimensional ℝ H] (SigmaCov : H →L[ℝ] H)
    {lam : ℝ} (hlam : 0 < lam) :
    effectiveDimTwo SigmaCov lam ≤ (Module.finrank ℝ H : ℝ) :=
  (effectiveDimTwo_le_effectiveDimOne_of_summable_singularValue
    (summable_singularValue_of_finiteDimensional SigmaCov) hlam).trans
    (effectiveDimOne_le_finrank SigmaCov hlam)

private theorem summable_singularValue_sq_of_summable {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) :
    Summable (fun m : ℕ ↦ (SigmaCov.singularValue m : ℝ) ^ 2) := by
  have hreal : Summable (fun m : ℕ ↦ (SigmaCov.singularValue m : ℝ)) :=
    NNReal.summable_coe.mpr hTr
  set S : ℝ := ∑' m : ℕ, (SigmaCov.singularValue m : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) (hreal.mul_left S)
  have hm0 : 0 ≤ (SigmaCov.singularValue m : ℝ) := NNReal.coe_nonneg _
  have hmS : (SigmaCov.singularValue m : ℝ) ≤ S :=
    hreal.le_tsum m fun _ _ ↦ NNReal.coe_nonneg _
  nlinarith

private theorem finite_setOf_gt_of_tendsto_cofinite {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {a : ℝ} (ha : 0 < a) : {i | a < r i}.Finite := by
  have hlt : {i | ¬ dist (r i) 0 < a}.Finite :=
    Filter.mem_cofinite.mp (Metric.tendsto_nhds.mp hr a ha)
  refine hlt.subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, Real.norm_eq_abs, not_lt]
  exact le_trans (le_of_lt hi) (le_abs_self (r i))

private theorem setOf_le_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    ∃ (hfin : {i | v ≤ r i}.Finite),
      {n | v ≤ TauCeti.decreasingRearrangement r n} = Set.Iio hfin.toFinset.card := by
  classical
  have hfin_half : {i | v / 2 < r i}.Finite :=
    finite_setOf_gt_of_tendsto_cofinite hr (half_pos hv)
  have hfin : {i | v ≤ r i}.Finite :=
    hfin_half.subset fun i (hi : v ≤ r i) ↦ show v / 2 < r i by linarith
  let B : Finset ι := hfin_half.toFinset.filter (fun i ↦ r i < v)
  let a : ℝ := if hB : B.Nonempty then (B.sup' hB r + v) / 2 else v / 2
  have ha_ge : v / 2 ≤ a := by
    dsimp [a]
    split_ifs with hB
    · rcases hB with ⟨i, hi⟩
      have hB' : B.Nonempty := ⟨i, hi⟩
      have hi_half : v / 2 < r i := hfin_half.mem_toFinset.mp (Finset.mem_filter.mp hi).1
      have hsup : r i ≤ B.sup' hB' r := Finset.le_sup' r hi
      linarith
    · exact le_rfl
  have ha0 : 0 < a := lt_of_lt_of_le (half_pos hv) ha_ge
  have hav : a < v := by
    dsimp [a]
    split_ifs with hB
    · have hsup_lt : B.sup' hB r < v :=
        (Finset.sup'_lt_iff hB).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
      linarith
    · linarith
  have hiff_r : ∀ i, v ≤ r i ↔ a < r i := by
    intro i
    refine ⟨fun hi ↦ lt_of_lt_of_le hav hi, fun hi ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hiB : i ∈ B := Finset.mem_filter.mpr
      ⟨hfin_half.mem_toFinset.mpr (lt_of_le_of_lt ha_ge hi), hlt⟩
    have hB : B.Nonempty := ⟨i, hiB⟩
    have hsup : r i ≤ B.sup' hB r := Finset.le_sup' r hiB
    have hsup_lt : B.sup' hB r < v :=
      (Finset.sup'_lt_iff hB).mpr fun j hj ↦ (Finset.mem_filter.mp hj).2
    have ha_eq : a = (B.sup' hB r + v) / 2 := by simp [a, hB]
    linarith
  have hiff_d : ∀ n, v ≤ TauCeti.decreasingRearrangement r n ↔
      a < TauCeti.decreasingRearrangement r n := by
    intro n
    refine ⟨fun hn ↦ lt_of_lt_of_le hav hn, fun hn ↦ ?_⟩
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hr (ha0.trans hn)
    rw [← hi] at hn ⊢
    exact (hiff_r i).mpr hn
  have hfin_a : {i | a < r i}.Finite := finite_setOf_gt_of_tendsto_cofinite hr ha0
  have hcard : hfin_a.toFinset.card = hfin.toFinset.card := by
    congr 1; ext i; simp [hiff_r i]
  refine ⟨hfin, ?_⟩
  have hset : {n | v ≤ TauCeti.decreasingRearrangement r n} =
      {n | a < TauCeti.decreasingRearrangement r n} := Set.ext hiff_d
  rw [hset, TauCeti.setOf_lt_decreasingRearrangement ha0.le hfin_a, hcard]

private theorem sum_finset_eq_sum_range_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ≥0∞) :
    let hfin := finite_setOf_gt_of_tendsto_cofinite hr hε
    ∑ i ∈ hfin.toFinset, f (r i) =
      ∑ n ∈ Finset.range hfin.toFinset.card, f (TauCeti.decreasingRearrangement r n) := by
  classical
  intro hfin
  set F : Finset ι := hfin.toFinset
  set k : ℕ := F.card
  set V : Finset ℝ := F.image r
  have hrange_eq : ∀ n, n < k ↔ ε < TauCeti.decreasingRearrangement r n := fun n ↦ by
    have hset := TauCeti.setOf_lt_decreasingRearrangement hε.le hfin
    exact (Set.ext_iff.mp hset n).symm
  have hL : ∑ i ∈ F, f (r i) =
      ∑ v ∈ V, ((F.filter fun i ↦ r i = v).card : ℝ≥0∞) * f v := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun i hi ↦ Finset.mem_image_of_mem r hi) (fun i ↦ f (r i))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hR_maps : ∀ n ∈ Finset.range k, TauCeti.decreasingRearrangement r n ∈ V := by
    intro n hn
    have hgt : ε < TauCeti.decreasingRearrangement r n := (hrange_eq n).mp (Finset.mem_range.mp hn)
    obtain ⟨i, hi⟩ := TauCeti.exists_eq_decreasingRearrangement hr (hε.trans hgt)
    exact Finset.mem_image.mpr ⟨i, hfin.mem_toFinset.mpr (show ε < r i by rw [hi]; exact hgt), hi⟩
  have hR : ∑ n ∈ Finset.range k, f (TauCeti.decreasingRearrangement r n) =
      ∑ v ∈ V, (((Finset.range k).filter fun n ↦ TauCeti.decreasingRearrangement r n = v).card :
        ℝ≥0∞) * f v := by
    rw [← Finset.sum_fiberwise_of_maps_to hR_maps
      (fun n ↦ f (TauCeti.decreasingRearrangement r n))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl (fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨i₀, hi₀F, rfl⟩ := Finset.mem_image.mp hv
  have hv_gt : ε < r i₀ := hfin.mem_toFinset.mp hi₀F
  have hv_pos : 0 < r i₀ := hε.trans hv_gt
  have hgt : {i | r i₀ < r i}.Finite := finite_setOf_gt_of_tendsto_cofinite hr hv_pos
  obtain ⟨hle, hset_le⟩ := setOf_le_decreasingRearrangement hr hv_pos
  have hset_gt := TauCeti.setOf_lt_decreasingRearrangement hv_pos.le hgt
  have hsub : hgt.toFinset ⊆ hle.toFinset := fun i hi ↦
    hle.mem_toFinset.mpr (show r i₀ ≤ r i from le_of_lt (hgt.mem_toFinset.mp hi))
  have hF_eq : F.filter (fun i ↦ r i = r i₀) = hle.toFinset \ hgt.toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨_, hEq⟩; exact ⟨hEq.ge, not_lt.mpr hEq.le⟩
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le hv_gt h1, le_antisymm (not_lt.mp h2) h1⟩
  have hN_eq : (Finset.range k).filter (fun n ↦ TauCeti.decreasingRearrangement r n = r i₀) =
      Finset.range hle.toFinset.card \ Finset.range hgt.toFinset.card := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
    have hn_le : n < hle.toFinset.card ↔ r i₀ ≤ TauCeti.decreasingRearrangement r n :=
      (Set.ext_iff.mp hset_le n).symm
    have hn_gt : n < hgt.toFinset.card ↔ r i₀ < TauCeti.decreasingRearrangement r n :=
      (Set.ext_iff.mp hset_gt n).symm
    rw [hrange_eq, hn_le, hn_gt]
    constructor
    · rintro ⟨_, hEq⟩; exact ⟨hEq.ge, not_lt.mpr hEq.le⟩
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le hv_gt h1, le_antisymm (not_lt.mp h2) h1⟩
  have hsub_range : Finset.range hgt.toFinset.card ⊆ Finset.range hle.toFinset.card :=
    Finset.range_mono (Finset.card_le_card hsub)
  rw [hF_eq, hN_eq, Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hsub_range,
    Finset.card_range, Finset.card_range]

private theorem tsum_ennreal_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) {f : ℝ → ℝ≥0∞} (hf₀ : f 0 = 0) :
    ∑' n : ℕ, f (TauCeti.decreasingRearrangement r n) = ∑' i : ι, f (r i) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    set sPos := s.filter (fun n ↦ 0 < TauCeti.decreasingRearrangement r n)
    have hsum_eq : ∑ n ∈ s, f (TauCeti.decreasingRearrangement r n) =
        ∑ n ∈ sPos, f (TauCeti.decreasingRearrangement r n) := by
      refine (Finset.sum_subset (Finset.filter_subset _ s) fun n hn hn' ↦ ?_).symm
      have hle : TauCeti.decreasingRearrangement r n ≤ 0 := by
        simpa [sPos, hn] using hn'
      rw [le_antisymm hle (TauCeti.decreasingRearrangement_nonneg n), hf₀]
    rw [hsum_eq]
    by_cases hsPos : sPos.Nonempty
    · let ε : ℝ := (sPos.inf' hsPos (TauCeti.decreasingRearrangement r)) / 2
      have hε : 0 < ε := by
        have hinf : 0 < sPos.inf' hsPos (TauCeti.decreasingRearrangement r) :=
          (Finset.lt_inf'_iff hsPos).mpr fun n hn ↦ (Finset.mem_filter.mp hn).2
        exact half_pos hinf
      let hfin := finite_setOf_gt_of_tendsto_cofinite hr hε
      have hsub : sPos ⊆ Finset.range hfin.toFinset.card := by
        intro n hn
        rw [Finset.mem_range]
        have hgt : ε < TauCeti.decreasingRearrangement r n := by
          have hle := Finset.inf'_le (TauCeti.decreasingRearrangement r) hn
          have hpos := (Finset.mem_filter.mp hn).2
          dsimp only [ε]
          linarith
        exact (Set.ext_iff.mp (TauCeti.setOf_lt_decreasingRearrangement hε.le hfin) n).mp hgt
      calc ∑ n ∈ sPos, f (TauCeti.decreasingRearrangement r n)
          ≤ ∑ n ∈ Finset.range hfin.toFinset.card, f (TauCeti.decreasingRearrangement r n) :=
            Finset.sum_le_sum_of_subset hsub
        _ = ∑ i ∈ hfin.toFinset, f (r i) :=
            (sum_finset_eq_sum_range_decreasingRearrangement hr hε f).symm
        _ ≤ ∑' i : ι, f (r i) := sum_le_tsum hfin.toFinset
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsPos, Finset.sum_empty]
      exact zero_le
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    set sPos := s.filter (fun i ↦ 0 < r i)
    have hsum_eq : ∑ i ∈ s, f (r i) = ∑ i ∈ sPos, f (r i) := by
      refine (Finset.sum_subset (Finset.filter_subset _ s) fun i hi hi' ↦ ?_).symm
      have hle : r i ≤ 0 := by simpa [sPos, hi] using hi'
      rw [le_antisymm hle (hr₀ i), hf₀]
    rw [hsum_eq]
    by_cases hsPos : sPos.Nonempty
    · let ε : ℝ := (sPos.inf' hsPos r) / 2
      have hε : 0 < ε := by
        have hinf : 0 < sPos.inf' hsPos r :=
          (Finset.lt_inf'_iff hsPos).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
        exact half_pos hinf
      let hfin := finite_setOf_gt_of_tendsto_cofinite hr hε
      have hsub : sPos ⊆ hfin.toFinset := by
        intro i hi
        rw [hfin.mem_toFinset]
        change ε < r i
        have hle := Finset.inf'_le r hi
        have hpos := (Finset.mem_filter.mp hi).2
        dsimp only [ε]
        linarith
      calc ∑ i ∈ sPos, f (r i)
          ≤ ∑ i ∈ hfin.toFinset, f (r i) := Finset.sum_le_sum_of_subset hsub
        _ = ∑ n ∈ Finset.range hfin.toFinset.card, f (TauCeti.decreasingRearrangement r n) :=
            sum_finset_eq_sum_range_decreasingRearrangement hr hε f
        _ ≤ ∑' n : ℕ, f (TauCeti.decreasingRearrangement r n) :=
            sum_le_tsum (Finset.range hfin.toFinset.card)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hsPos, Finset.sum_empty]
      exact zero_le

private theorem summable_of_tsum_ofReal_ne_top {α : Type*} {g : α → ℝ} (hg : ∀ a, 0 ≤ g a)
    (hne : (∑' a, ENNReal.ofReal (g a)) ≠ ∞) : Summable g := by
  refine summable_of_sum_le (c := (∑' a, ENNReal.ofReal (g a)).toReal) hg fun s ↦ ?_
  have hle : ∑ a ∈ s, ENNReal.ofReal (g a) ≤ ∑' a, ENNReal.ofReal (g a) := sum_le_tsum s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hg a)] at hle
  have htoReal := ENNReal.toReal_mono hne hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ ↦ hg a)] at htoReal

private theorem summable_decreasingRearrangement_iff_local {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) :
    Summable (TauCeti.decreasingRearrangement r) ↔ Summable r := by
  have heq := tsum_ennreal_decreasingRearrangement hr₀ hr (f := ENNReal.ofReal) ENNReal.ofReal_zero
  constructor
  · intro hsum
    refine summable_of_tsum_ofReal_ne_top hr₀ ?_
    rw [← heq,
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ TauCeti.decreasingRearrangement_nonneg n) hsum]
    exact ENNReal.ofReal_ne_top
  · intro hsum
    refine summable_of_tsum_ofReal_ne_top (fun n ↦ TauCeti.decreasingRearrangement_nonneg n) ?_
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hr₀ hsum]
    exact ENNReal.ofReal_ne_top

private theorem tsum_decreasingRearrangement_local {ι : Type*} {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr_sum : Summable r) :
    ∑' n : ℕ, TauCeti.decreasingRearrangement r n = ∑' i : ι, r i := by
  have hr : Tendsto r cofinite (𝓝 0) := hr_sum.tendsto_cofinite_zero
  have hdr_sum : Summable (TauCeti.decreasingRearrangement r) :=
    (summable_decreasingRearrangement_iff_local hr₀ hr).mpr hr_sum
  have heq := tsum_ennreal_decreasingRearrangement hr₀ hr (f := ENNReal.ofReal) ENNReal.ofReal_zero
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ TauCeti.decreasingRearrangement_nonneg n) hdr_sum,
    ← ENNReal.ofReal_tsum_of_nonneg hr₀ hr_sum] at heq
  have hreal := congr_arg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ TauCeti.decreasingRearrangement_nonneg n),
    ENNReal.toReal_ofReal (tsum_nonneg hr₀)] at hreal

variable [CompleteSpace H]

/-- Orthonormal eigenbasis decomposition of a positive trace-class operator $\Sigma$, linking its
eigenvalues to `SigmaCov.singularValue`. -/
theorem exists_eigenbasis_of_summable_singularValue {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue) :
    ∃ (s : Set H) (b : HilbertBasis s ℝ H) (ν : s → ℝ),
      (∀ i : s, 0 ≤ ν i) ∧ Summable ν ∧
      (∀ i : s, SigmaCov (b i) = ν i • b i) ∧
      (∀ m : ℕ, (SigmaCov.singularValue m : ℝ) = TauCeti.decreasingRearrangement ν m) := by
  have hreal : Summable (fun m : ℕ ↦ (SigmaCov.singularValue m : ℝ)) :=
    NNReal.summable_coe.mpr hTr
  have hsq := summable_singularValue_sq_of_summable hTr
  let b₀ := (exists_hilbertBasis ℝ H).choose_spec.choose
  have hHS : SigmaCov.hilbertSchmidtEnergy b₀ ≠ ∞ :=
    (SigmaCov.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b₀).mpr hsq
  have hComp : IsCompactOperator SigmaCov := isCompactOperator_of_hilbertSchmidtEnergy_ne_top hHS
  have hSymm : (SigmaCov : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hSigma).isSelfAdjoint
  obtain ⟨s, b, ν, hb_coe, heig⟩ := SigmaCov.exists_hilbertBasis_forall_hasEigenvector hComp hSymm
  have happ : ∀ i : s, SigmaCov (b i) = ν i • b i := fun i ↦ by
    have h := (heig i).apply_eq_smul
    simpa [hb_coe] using h
  have hν_nonneg : ∀ i : s, 0 ≤ ν i := fun i ↦ by
    have hpos : 0 ≤ ⟪SigmaCov (b i), b i⟫_ℝ :=
      (nonneg_iff_isPositive.mp hSigma).re_inner_nonneg_left (b i)
    rw [happ i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at hpos
    exact hpos
  have hnorm_eq : (fun i : s ↦ ‖SigmaCov (b i)‖) = ν := by
    ext i
    rw [happ i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (hν_nonneg i)]
  have hpair : Pairwise fun i j : s ↦ ⟪SigmaCov (b i), SigmaCov (b j)⟫_ℝ = 0 := by
    intro i j hij
    rw [happ i, happ j, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      b.orthonormal.2 hij, mul_zero, mul_zero]
  have hsing : ∀ m : ℕ, (SigmaCov.singularValue m : ℝ) = TauCeti.decreasingRearrangement ν m := by
    intro m
    simpa [hnorm_eq] using b.singularValue_eq_decreasingRearrangement hpair m
  have hHS_b : SigmaCov.hilbertSchmidtEnergy b ≠ ∞ := by
    rwa [SigmaCov.hilbertSchmidtEnergy_indep b b₀]
  have hν_sq : Summable (fun i : s ↦ ν i ^ 2) := by
    have hnorm_sq : (fun i : s ↦ ‖SigmaCov (b i)‖ ^ 2) = fun i : s ↦ ν i ^ 2 :=
      funext fun i ↦ by rw [congr_fun hnorm_eq i]
    rw [← hnorm_sq]
    exact (SigmaCov.hilbertSchmidtEnergy_ne_top_iff_summable b).mp hHS_b
  have hν_tendsto : Tendsto ν cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsq_tendsto :=
      Metric.tendsto_nhds.mp hν_sq.tendsto_cofinite_zero (ε ^ 2) (sq_pos_of_pos hε)
    filter_upwards [hsq_tendsto] with i hi
    rw [dist_zero_right, Real.norm_of_nonneg (hν_nonneg i)]
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hi
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hi
  have hν_sum : Summable ν := by
    have hsing_fn : (fun m : ℕ ↦ (SigmaCov.singularValue m : ℝ)) =
        TauCeti.decreasingRearrangement ν := funext hsing
    rw [hsing_fn] at hreal
    exact (summable_decreasingRearrangement_iff_local hν_nonneg hν_tendsto).mp hreal
  exact ⟨s, b, ν, hν_nonneg, hν_sum, happ, hsing⟩

private theorem tsum_monotone_comp_decreasingRearrangement {ι : Type*} {ν : ι → ℝ}
    (hν₀ : ∀ i, 0 ≤ ν i) (hν_sum : Summable ν) {ϕ : ℝ → ℝ}
    (hϕ_nonneg : ∀ x, 0 ≤ x → 0 ≤ ϕ x) (hϕ₀ : ϕ 0 = 0)
    {C : ℝ} (hϕ_le : ∀ x, 0 ≤ x → ϕ x ≤ C * x) :
    Summable (fun i : ι ↦ ϕ (ν i)) ∧
      (∑' m : ℕ, ϕ (TauCeti.decreasingRearrangement ν m)) = ∑' i : ι, ϕ (ν i) := by
  have hν_tendsto : Tendsto ν cofinite (𝓝 0) := hν_sum.tendsto_cofinite_zero
  have hsum_ι : Summable (fun i : ι ↦ ϕ (ν i)) :=
    Summable.of_nonneg_of_le (fun i ↦ hϕ_nonneg _ (hν₀ i)) (fun i ↦ hϕ_le _ (hν₀ i))
      (hν_sum.mul_left C)
  have hdr_sum : Summable (TauCeti.decreasingRearrangement ν) :=
    (summable_decreasingRearrangement_iff_local hν₀ hν_tendsto).mpr hν_sum
  have hdr₀ : ∀ m : ℕ, 0 ≤ TauCeti.decreasingRearrangement ν m :=
    fun m ↦ TauCeti.decreasingRearrangement_nonneg m
  have hsum_N : Summable (fun m : ℕ ↦ ϕ (TauCeti.decreasingRearrangement ν m)) :=
    Summable.of_nonneg_of_le (fun m ↦ hϕ_nonneg _ (hdr₀ m)) (fun m ↦ hϕ_le _ (hdr₀ m))
      (hdr_sum.mul_left C)
  have henn := tsum_ennreal_decreasingRearrangement hν₀ hν_tendsto
    (f := fun x ↦ ENNReal.ofReal (ϕ x)) (by simp [hϕ₀])
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hϕ_nonneg _ (hdr₀ m)) hsum_N,
    ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hϕ_nonneg _ (hν₀ i)) hsum_ι] at henn
  have hreal_eq := congr_arg ENNReal.toReal henn
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun m ↦ hϕ_nonneg _ (hdr₀ m)),
    ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ hϕ_nonneg _ (hν₀ i))] at hreal_eq
  exact ⟨hsum_ι, hreal_eq⟩

theorem resolventOp_eigenvector {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) {v : H} (hv : SigmaCov v = ν • v) :
    resolventOp SigmaCov lam v = (ν + lam)⁻¹ • v := by
  have hpos : 0 < ν + lam := by linarith
  have hreg : regOp SigmaCov lam ((ν + lam)⁻¹ • v) = v := by
    rw [map_smul, regOp_apply, hv, ← add_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  calc resolventOp SigmaCov lam v
      = resolventOp SigmaCov lam (regOp SigmaCov lam ((ν + lam)⁻¹ • v)) := by rw [hreg]
    _ = (ν + lam)⁻¹ • v := resolventOp_regOp_apply hSigma hlam _

theorem resolventSqrt_eigenvector {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 ≤ ν) {v : H} (hv : SigmaCov v = ν • v) :
    resolventSqrt SigmaCov lam v = (Real.sqrt (ν + lam))⁻¹ • v := by
  rw [resolventSqrt_def]
  have hpos : 0 < ν + lam := by linarith
  have hres := resolventOp_eigenvector hSigma hlam hν hv
  rw [posSqrt_eigenvector (resolventOp_nonneg hSigma hlam) (inv_nonneg.mpr hpos.le) hres,
    Real.sqrt_inv]

/-- For an operator with finite Hilbert–Schmidt energy on an orthonormal basis `b`, its squared
Hilbert–Schmidt norm equals the basis sum $\sum_i \|T (b_i)\|^2$. -/
theorem sq_hilbertSchmidtNorm_eq_tsum_norm_sq {ι : Type*} (T : H →L[ℝ] H)
    (b : HilbertBasis ι ℝ H) (hT : T.hilbertSchmidtEnergy b ≠ ∞) :
    T.hilbertSchmidtNorm ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
  have hmem := (T.hilbertSchmidtEnergy_ne_top_iff_memℓp b).mp hT
  have hcol := b.columnOperator_mk T hmem
  rw [← hcol, b.hilbertSchmidtNorm_columnOperator, ← b.tsum_norm_columnOperator_apply_self_sq]

/-- For a positive trace-class covariance operator $\Sigma$ and any Hilbert basis `b`, the basis
sum $\sum_i \langle b_i, \Sigma b_i \rangle_{\mathcal{H}}$ equals the sum of singular values. -/
theorem tsum_inner_eq_tsum_singularValue {ι : Type*} {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue) (b : HilbertBasis ι ℝ H) :
    ∑' i, ⟪b i, SigmaCov (b i)⟫_ℝ = ∑' m : ℕ, (SigmaCov.singularValue m : ℝ) := by
  obtain ⟨s, e, ν, hν₀, hν_sum, happ, hsing⟩ :=
    exists_eigenbasis_of_summable_singularValue hSigma hTr
  have hdiag : ∀ x : H, ⟪x, SigmaCov x⟫_ℝ = ‖SigmaCov.posSqrt x‖ ^ 2 := fun x ↦ by
    rw [real_inner_comm, norm_posSqrt_apply_sq hSigma x]; rfl
  have he_norm_sq : (fun i : s ↦ ‖SigmaCov.posSqrt (e i)‖ ^ 2) = ν := by
    ext i
    rw [posSqrt_eigenvector hSigma (hν₀ i) (happ i), norm_smul, e.orthonormal.1 i, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hν₀ i)]
  have hHS_e : SigmaCov.posSqrt.hilbertSchmidtEnergy e ≠ ∞ :=
    (SigmaCov.posSqrt.hilbertSchmidtEnergy_ne_top_iff_summable e).mpr (he_norm_sq ▸ hν_sum)
  have hHS_b : SigmaCov.posSqrt.hilbertSchmidtEnergy b ≠ ∞ := by
    rwa [SigmaCov.posSqrt.hilbertSchmidtEnergy_indep b e]
  calc ∑' i, ⟪b i, SigmaCov (b i)⟫_ℝ
      = ∑' i, ‖SigmaCov.posSqrt (b i)‖ ^ 2 := tsum_congr fun i ↦ hdiag (b i)
    _ = SigmaCov.posSqrt.hilbertSchmidtNorm ^ 2 :=
        (sq_hilbertSchmidtNorm_eq_tsum_norm_sq SigmaCov.posSqrt b hHS_b).symm
    _ = ∑' j : s, ‖SigmaCov.posSqrt (e j)‖ ^ 2 :=
        sq_hilbertSchmidtNorm_eq_tsum_norm_sq SigmaCov.posSqrt e hHS_e
    _ = ∑' j : s, ν j := by rw [he_norm_sq]
    _ = ∑' m : ℕ, TauCeti.decreasingRearrangement ν m :=
        (tsum_decreasingRearrangement_local hν₀ hν_sum).symm
    _ = ∑' m : ℕ, (SigmaCov.singularValue m : ℝ) := tsum_congr fun m ↦ (hsing m).symm

/-- Basis-sum trace identity for the whitened covariance operator:
$\sum_i \langle b_i, (\Sigma + \lambda I)^{-1/2} \Sigma (\Sigma + \lambda I)^{-1/2} b_i
\rangle_{\mathcal{H}} = N_{\Sigma,1}(\lambda)$. -/
theorem tsum_inner_whitened_eq_effectiveDimOne {ι : Type*} {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam)
    (b : HilbertBasis ι ℝ H) :
    ∑' i, ⟪b i, (resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam) (b i)⟫_ℝ =
      effectiveDimOne SigmaCov lam := by
  obtain ⟨s, e, ν, hν₀, hν_sum, happ, hsing⟩ :=
    exists_eigenbasis_of_summable_singularValue hSigma hTr
  set R : H →L[ℝ] H := resolventSqrt SigmaCov lam
  set T : H →L[ℝ] H := SigmaCov.posSqrt ∘L R
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_resolventSqrt SigmaCov lam
  have hdiag : ∀ x : H, ⟪x, (R ∘L SigmaCov ∘L R) x⟫_ℝ = ‖T x‖ ^ 2 := fun x ↦ by
    change ⟪x, R (SigmaCov (R x))⟫_ℝ = ‖SigmaCov.posSqrt (R x)‖ ^ 2
    rw [real_inner_comm, ← adjoint_inner_right R (SigmaCov (R x)) x, isSelfAdjoint_iff'.mp hR_sa,
      norm_posSqrt_apply_sq hSigma (R x)]; rfl
  have he_norm_sq : (fun j : s ↦ ‖T (e j)‖ ^ 2) = fun j : s ↦ ν j / (ν j + lam) := by
    ext j
    have hpos : 0 < ν j + lam := by linarith [hν₀ j]
    have hTe : T (e j) = (Real.sqrt (ν j) * (Real.sqrt (ν j + lam))⁻¹) • e j := by
      simp only [T, R, comp_apply, resolventSqrt_eigenvector hSigma hlam (hν₀ j) (happ j),
        map_smul, posSqrt_eigenvector hSigma (hν₀ j) (happ j), smul_smul, mul_comm]
    rw [hTe, norm_smul, e.orthonormal.1 j, mul_one,
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
      mul_pow, Real.sq_sqrt (hν₀ j), inv_pow, Real.sq_sqrt hpos.le, div_eq_mul_inv]
  have htsum := tsum_monotone_comp_decreasingRearrangement hν₀ hν_sum
    (ϕ := fun x ↦ x / (x + lam))
    (fun x hx ↦ div_nonneg hx (by linarith)) (by simp)
    (C := lam⁻¹) (fun x hx ↦ by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hx hlam (le_add_of_nonneg_left hx))
  have hHS_e : T.hilbertSchmidtEnergy e ≠ ∞ :=
    (T.hilbertSchmidtEnergy_ne_top_iff_summable e).mpr (he_norm_sq ▸ htsum.1)
  have hHS_b : T.hilbertSchmidtEnergy b ≠ ∞ := by
    rwa [T.hilbertSchmidtEnergy_indep b e]
  calc ∑' i, ⟪b i, (R ∘L SigmaCov ∘L R) (b i)⟫_ℝ
      = ∑' i, ‖T (b i)‖ ^ 2 := tsum_congr fun i ↦ hdiag (b i)
    _ = T.hilbertSchmidtNorm ^ 2 := (sq_hilbertSchmidtNorm_eq_tsum_norm_sq T b hHS_b).symm
    _ = ∑' j : s, ‖T (e j)‖ ^ 2 := sq_hilbertSchmidtNorm_eq_tsum_norm_sq T e hHS_e
    _ = ∑' j : s, ν j / (ν j + lam) := by rw [he_norm_sq]
    _ = ∑' m : ℕ, TauCeti.decreasingRearrangement ν m /
          (TauCeti.decreasingRearrangement ν m + lam) := htsum.2.symm
    _ = effectiveDimOne SigmaCov lam := by
        rw [effectiveDimOne_def]
        exact tsum_congr fun m ↦ by rw [hsing m]

/-- **Basis-sum trace identity for $N_{\Sigma,1}(\lambda)$:**
$\sum_i \langle b_i, (\Sigma + \lambda I)^{-1} \Sigma b_i \rangle_{\mathcal{H}} =
N_{\Sigma,1}(\lambda)$. -/
theorem tsum_inner_resolventOp_comp_eq_effectiveDimOne {ι : Type*} {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam)
    (b : HilbertBasis ι ℝ H) :
    ∑' i, ⟪b i, (resolventOp SigmaCov lam ∘L SigmaCov) (b i)⟫_ℝ = effectiveDimOne SigmaCov lam := by
  obtain ⟨s, e, ν, hν₀, -, happ, -⟩ := exists_eigenbasis_of_summable_singularValue hSigma hTr
  have hop_eq : resolventOp SigmaCov lam ∘L SigmaCov =
      resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hsum : HasSum (fun j : s ↦ ⟪e j, u⟫_ℝ • e j) u := by
      simpa only [← e.repr_apply_apply u] using e.hasSum_repr u
    have h1 := hsum.map (resolventOp SigmaCov lam ∘L SigmaCov)
      (resolventOp SigmaCov lam ∘L SigmaCov).continuous
    have h2 := hsum.map (resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam)
      (resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam).continuous
    refine h1.unique (h2.congr_fun fun j ↦ ?_)
    have hpos : 0 < ν j + lam := by linarith [hν₀ j]
    have hne : Real.sqrt (ν j + lam) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Function.comp_apply, map_smul, comp_apply, happ j,
      resolventOp_eigenvector hSigma hlam (hν₀ j) (happ j),
      resolventSqrt_eigenvector hSigma hlam (hν₀ j) (happ j), smul_smul]
    congr 1
    field_simp [hne]
    rw [Real.sq_sqrt hpos.le]
  rw [hop_eq]
  exact tsum_inner_whitened_eq_effectiveDimOne hSigma hTr hlam b

/-- The whitened population covariance operator
$W = (\Sigma + \lambda I)^{-1/2} \Sigma (\Sigma + \lambda I)^{-1/2}$ has finite Hilbert–Schmidt
energy on any Hilbert basis whenever `SigmaCov.singularValue` is summable. -/
theorem hilbertSchmidtEnergy_whitened_ne_top {ι : Type*} {SigmaCov : H →L[ℝ] H}
    (hTr : Summable SigmaCov.singularValue) (lam : ℝ) (b : HilbertBasis ι ℝ H) :
    (resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam).hilbertSchmidtEnergy b ≠
      ∞ := by
  have hSigma_HS : SigmaCov.hilbertSchmidtEnergy b ≠ ∞ :=
    (SigmaCov.hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mpr
      (summable_singularValue_sq_of_summable hTr)
  have hle := ContinuousLinearMap.hilbertSchmidtEnergy_comp_comp_le
    (resolventSqrt SigmaCov lam) SigmaCov (resolventSqrt SigmaCov lam) b b
  refine ne_top_of_le_ne_top ?_ hle
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) hSigma_HS)
    (ENNReal.pow_ne_top eNorm_ne_top)

/-- **Hilbert–Schmidt norm identity for $N_{\Sigma,2}(\lambda)$:**
$\|(\Sigma + \lambda I)^{-1/2} \Sigma (\Sigma + \lambda I)^{-1/2}\|_{HS}^2 =
N_{\Sigma,2}(\lambda)$. -/
theorem sq_hilbertSchmidtNorm_whitened_eq_effectiveDimTwo {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue) {lam : ℝ} (hlam : 0 < lam) :
    (resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam).hilbertSchmidtNorm ^ 2 =
      effectiveDimTwo SigmaCov lam := by
  obtain ⟨s, b, ν, hν₀, hν_sum, happ, hsing⟩ :=
    exists_eigenbasis_of_summable_singularValue hSigma hTr
  set W : H →L[ℝ] H := resolventSqrt SigmaCov lam ∘L SigmaCov ∘L resolventSqrt SigmaCov lam
  rw [sq_hilbertSchmidtNorm_eq_tsum_norm_sq W b (hilbertSchmidtEnergy_whitened_ne_top hTr lam b)]
  have hnorm_sq : (fun i : s ↦ ‖W (b i)‖ ^ 2) = fun i : s ↦ (ν i / (ν i + lam)) ^ 2 := by
    ext i
    have hpos : 0 < ν i + lam := by linarith [hν₀ i]
    have hWbi : W (b i) = (ν i / (ν i + lam)) • b i := by
      simp only [W, comp_apply, resolventSqrt_eigenvector hSigma hlam (hν₀ i) (happ i), map_smul,
        happ i, smul_smul]
      congr 1
      have hne : Real.sqrt (ν i + lam) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
      rw [Real.sq_sqrt hpos.le]
    rw [hWbi, norm_smul, b.orthonormal.1 i, mul_one,
      Real.norm_of_nonneg (div_nonneg (hν₀ i) hpos.le)]
  have htsum := (tsum_monotone_comp_decreasingRearrangement hν₀ hν_sum
    (ϕ := fun x ↦ (x / (x + lam)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (by simp)
    (C := lam⁻¹) (fun x hx ↦ by
      have h0 : 0 ≤ x / (x + lam) := div_nonneg hx (by linarith)
      have h1 : x / (x + lam) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      have hsq : (x / (x + lam)) ^ 2 ≤ x / (x + lam) := by nlinarith
      refine hsq.trans ?_
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hx hlam (le_add_of_nonneg_left hx))).2
  rw [hnorm_sq, ← htsum, effectiveDimTwo_def]
  exact tsum_congr fun m ↦ by rw [hsing m]

omit [CompleteSpace H] in
/-- Under $\eta I \preceq \Sigma$ on a finite-dimensional Hilbert space,
$(\mathrm{finrank}\ \mathbb{R}\ \mathcal{H}) \cdot \eta \le
\sum_i \langle e_i, \Sigma e_i \rangle_{\mathcal{H}}$ for the standard orthonormal basis. -/
theorem finrank_mul_eta_le_sum_inner [FiniteDimensional ℝ H] {SigmaCov : H →L[ℝ] H} {η : ℝ}
    (h : HasMinEigenvalue SigmaCov η) :
    (Module.finrank ℝ H : ℝ) * η ≤
      ∑ i, ⟪(stdOrthonormalBasis ℝ H) i, SigmaCov ((stdOrthonormalBasis ℝ H) i)⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ H
  calc (Module.finrank ℝ H : ℝ) * η
      = ∑ _i : Fin (Module.finrank ℝ H), η := by simp
    _ ≤ ∑ i : Fin (Module.finrank ℝ H), ⟪b i, SigmaCov (b i)⟫_ℝ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hge := inner_ge_of_smul_one_le h.smul_one_le (b i)
        rw [b.orthonormal.1 i, one_pow, mul_one, real_inner_comm] at hge
        exact hge

end EffectiveDimensions

/-! ### 3. Assumption $(\mathcal{A}_4)$: Fractional-power source smoothness via `CFC.rpow` -/

section SourceSmoothness

theorem rpow_div_add_le_rpow_sub_one {x lam γ : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    x ^ (2 * γ) / (x + lam) ≤ lam ^ (2 * γ - 1) := by
  have hxlam_pos : 0 < x + lam := by linarith
  calc x ^ (2 * γ) / (x + lam) ≤ (x + lam) ^ (2 * γ) / (x + lam) := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hx (le_add_of_nonneg_right hlam.le) (by linarith)) hxlam_pos.le
    _ = (x + lam) ^ (2 * γ - 1) := by rw [← Real.rpow_sub_one hxlam_pos.ne']
    _ ≤ lam ^ (2 * γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hlam (le_add_of_nonneg_left hx) (by linarith)

theorem rpow_div_sqrt_add_le_rpow_sub_half {x lam γ : ℝ} (hx : 0 ≤ x) (hlam : 0 < lam)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    x ^ γ / Real.sqrt (x + lam) ≤ lam ^ (γ - 1 / 2) := by
  have hxlam_pos : 0 < x + lam := by linarith
  have hsq : (x ^ γ / Real.sqrt (x + lam)) ^ 2 ≤ (lam ^ (γ - 1 / 2)) ^ 2 := by
    have h1 : (x ^ γ) ^ 2 = x ^ (2 * γ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf
    have h2 : (lam ^ (γ - 1 / 2)) ^ 2 = lam ^ (2 * γ - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; ring_nf
    rw [div_pow, h1, Real.sq_sqrt hxlam_pos.le, h2]
    exact rpow_div_add_le_rpow_sub_one hx hlam hγ0 hγ1
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Assumption $(\mathcal{A}_4)$: Source smoothness condition.**
For $0 < \gamma \le 1 / 2$ and $C_i \ge 0$, $f \in \mathrm{Ran}(\Sigma^\gamma)$ is witnessed by
$h \in \mathcal{H}$ satisfying $(\Sigma ^ \gamma) h = f$ (via `CFC.rpow`) and
$\|h\|_{\mathcal{H}} \le C_i$. -/
def HasSourceSmoothness [CompleteSpace H] (SigmaCov : H →L[ℝ] H) (f : H) (γ C_i : ℝ) : Prop :=
  0 < γ ∧ γ ≤ 1 / 2 ∧ 0 ≤ C_i ∧ ∃ h : H, (SigmaCov ^ γ) h = f ∧ ‖h‖ ≤ C_i

variable [CompleteSpace H]

@[simp]
theorem hasSourceSmoothness_iff (SigmaCov : H →L[ℝ] H) (f : H) (γ C_i : ℝ) :
    HasSourceSmoothness SigmaCov f γ C_i ↔
      0 < γ ∧ γ ≤ 1 / 2 ∧ 0 ≤ C_i ∧ ∃ h : H, (SigmaCov ^ γ) h = f ∧ ‖h‖ ≤ C_i := by rfl

theorem HasSourceSmoothness.gamma_pos {SigmaCov : H →L[ℝ] H} {f : H} {γ C_i : ℝ}
    (h : HasSourceSmoothness SigmaCov f γ C_i) : 0 < γ := h.1
theorem HasSourceSmoothness.gamma_le_half {SigmaCov : H →L[ℝ] H} {f : H} {γ C_i : ℝ}
    (h : HasSourceSmoothness SigmaCov f γ C_i) : γ ≤ 1 / 2 := h.2.1
theorem HasSourceSmoothness.c_i_nonneg {SigmaCov : H →L[ℝ] H} {f : H} {γ C_i : ℝ}
    (h : HasSourceSmoothness SigmaCov f γ C_i) : 0 ≤ C_i := h.2.2.1

theorem hasSourceSmoothness_zero (SigmaCov : H →L[ℝ] H) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1 / 2) : HasSourceSmoothness SigmaCov 0 γ 0 :=
  ⟨hγ0, hγ1, le_rfl, 0, map_zero _, by simp⟩

/-- Continuous functional calculus representation of `resolventSqrt SigmaCov lam`. -/
theorem resolventSqrt_eq_cfc {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) :
    resolventSqrt SigmaCov lam = cfc (fun x : ℝ ↦ (Real.sqrt (x + lam))⁻¹) SigmaCov := by
  have hSigma_sa : IsSelfAdjoint SigmaCov := (nonneg_iff_isPositive.mp hSigma).isSelfAdjoint
  have hspec : ∀ x ∈ spectrum ℝ SigmaCov, 0 ≤ x := fun x hx ↦ spectrum_nonneg_of_nonneg hSigma hx
  set g : ℝ → ℝ := fun x ↦ (Real.sqrt (x + lam))⁻¹
  have hg_cont : ContinuousOn g (spectrum ℝ SigmaCov) := by
    refine ContinuousOn.inv₀
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.add continuousOn_const))
      fun x hx ↦ (Real.sqrt_pos.mpr (by linarith [hspec x hx])).ne'
  have hg2_cont : ContinuousOn (fun x : ℝ ↦ (x + lam)⁻¹) (spectrum ℝ SigmaCov) :=
    ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun x hx ↦ by linarith [hspec x hx]
  have hlin_cont : ContinuousOn (fun x : ℝ ↦ x + lam) (spectrum ℝ SigmaCov) :=
    continuousOn_id.add continuousOn_const
  have hmul_inv : regOp SigmaCov lam ∘L cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov = 1 := by
    have hreg_cfc : regOp SigmaCov lam = cfc (fun x : ℝ ↦ x + lam) SigmaCov := by
      have h := (cfc_add (a := SigmaCov) (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ lam)
        continuousOn_id continuousOn_const).symm
      rw [cfc_id' ℝ SigmaCov, cfc_const lam SigmaCov, Algebra.algebraMap_eq_smul_one] at h
      rw [regOp_def]; exact h
    change regOp SigmaCov lam * cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov = 1
    rw [hreg_cfc, ← cfc_mul _ _ SigmaCov hlin_cont hg2_cont]
    have hcongr : cfc (fun x : ℝ ↦ (x + lam) * (x + lam)⁻¹) SigmaCov =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) SigmaCov :=
      cfc_congr fun x hx ↦ mul_inv_cancel₀ (by linarith [hspec x hx])
    rw [hcongr, cfc_const_one ℝ SigmaCov]
  have hres_cfc : resolventOp SigmaCov lam = cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov := by
    calc resolventOp SigmaCov lam
        = resolventOp SigmaCov lam ∘L
            (regOp SigmaCov lam ∘L cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov) := by
          rw [hmul_inv]; ext x; simp
      _ = (resolventOp SigmaCov lam ∘L regOp SigmaCov lam) ∘L
            cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov := by rw [comp_assoc]
      _ = cfc (fun x : ℝ ↦ (x + lam)⁻¹) SigmaCov := by
          rw [resolventOp_comp_regOp hSigma hlam]; ext x; simp
  have hg_nonneg : 0 ≤ cfc g SigmaCov :=
    cfc_nonneg fun x _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg_sq : cfc g SigmaCov ∘L cfc g SigmaCov = resolventOp SigmaCov lam := by
    change cfc g SigmaCov * cfc g SigmaCov = resolventOp SigmaCov lam
    rw [← cfc_mul g g SigmaCov hg_cont hg_cont, hres_cfc]
    refine cfc_congr fun x hx ↦ ?_
    dsimp [g]
    rw [← mul_inv, Real.mul_self_sqrt (by linarith [hspec x hx])]
  rw [resolventSqrt_def]
  exact ((eq_posSqrt_iff (resolventOp_nonneg hSigma hlam)).mpr ⟨hg_nonneg, hg_sq⟩).symm

/-- **Isometric functional-calculus bound:**
$\|(\Sigma + \lambda I)^{-1/2} \Sigma^\gamma\| \le \lambda^{\gamma - 1/2}$ for $\Sigma \succeq 0$,
$\lambda > 0$, and $0 < \gamma \le 1 / 2$. -/
theorem norm_resolventSqrt_comp_rpow_le {SigmaCov : H →L[ℝ] H} (hSigma : 0 ≤ SigmaCov)
    {lam γ : ℝ} (hlam : 0 < lam) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ‖resolventSqrt SigmaCov lam ∘L (SigmaCov ^ γ)‖ ≤ lam ^ (γ - 1 / 2) := by
  have hspec : ∀ x ∈ spectrum ℝ SigmaCov, 0 ≤ x := fun x hx ↦ spectrum_nonneg_of_nonneg hSigma hx
  have hg_cont : ContinuousOn (fun x : ℝ ↦ (Real.sqrt (x + lam))⁻¹) (spectrum ℝ SigmaCov) :=
    ContinuousOn.inv₀
      (Real.continuous_sqrt.comp_continuousOn (continuousOn_id.add continuousOn_const))
      fun x hx ↦ (Real.sqrt_pos.mpr (by linarith [hspec x hx])).ne'
  have hr_cont : ContinuousOn (fun x : ℝ ↦ x ^ γ) (spectrum ℝ SigmaCov) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ0.le
  change ‖resolventSqrt SigmaCov lam * (SigmaCov ^ γ)‖ ≤ lam ^ (γ - 1 / 2)
  rw [resolventSqrt_eq_cfc hSigma hlam, CFC.rpow_eq_cfc_real hSigma,
    ← cfc_mul _ _ SigmaCov hg_cont hr_cont]
  refine norm_cfc_le (Real.rpow_nonneg hlam.le _) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hspec x hx
  have hval : (Real.sqrt (x + lam))⁻¹ * x ^ γ = x ^ γ / Real.sqrt (x + lam) := by ring
  rw [hval, Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx0 γ) (Real.sqrt_nonneg _))]
  exact rpow_div_sqrt_add_le_rpow_sub_half hx0 hlam hγ0 hγ1

/-- Under $\Sigma \succeq 0$ and $(\mathcal{A}_4)$,
$\|(\Sigma + \lambda I)^{-1/2} f\|_{\mathcal{H}} \le \lambda^{\gamma - 1/2} C_i$. -/
theorem HasSourceSmoothness.norm_resolventSqrt_le {SigmaCov : H →L[ℝ] H} {f : H} {γ C_i : ℝ}
    (hf : HasSourceSmoothness SigmaCov f γ C_i) (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖resolventSqrt SigmaCov lam f‖ ≤ lam ^ (γ - 1 / 2) * C_i := by
  obtain ⟨hγ0, hγ1, -, h, rfl, hh⟩ := hf
  calc ‖resolventSqrt SigmaCov lam ((SigmaCov ^ γ) h)‖
      = ‖(resolventSqrt SigmaCov lam ∘L (SigmaCov ^ γ)) h‖ := rfl
    _ ≤ ‖resolventSqrt SigmaCov lam ∘L (SigmaCov ^ γ)‖ * ‖h‖ :=
        (resolventSqrt SigmaCov lam ∘L (SigmaCov ^ γ)).le_opNorm h
    _ ≤ lam ^ (γ - 1 / 2) * C_i :=
        mul_le_mul (norm_resolventSqrt_comp_rpow_le hSigma hlam hγ0 hγ1) hh
          (norm_nonneg h) (Real.rpow_nonneg hlam.le _)

theorem HasSourceSmoothness.lam_mul_norm_resolventSqrt_le {SigmaCov : H →L[ℝ] H} {f : H}
    {γ C_i : ℝ} (hf : HasSourceSmoothness SigmaCov f γ C_i) (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * ‖resolventSqrt SigmaCov lam f‖ ≤ lam ^ (γ + 1 / 2) * C_i := by
  calc lam * ‖resolventSqrt SigmaCov lam f‖
      ≤ lam * (lam ^ (γ - 1 / 2) * C_i) :=
        mul_le_mul_of_nonneg_left (hf.norm_resolventSqrt_le hSigma hlam) hlam.le
    _ = (lam ^ (1 : ℝ) * lam ^ (γ - 1 / 2)) * C_i := by rw [Real.rpow_one, mul_assoc]
    _ = lam ^ (γ + 1 / 2) * C_i := by rw [← Real.rpow_add hlam]; ring_nf

/-- Bound on $\mathcal{S}_2$ under source smoothness $(\mathcal{A}_4)$. -/
theorem estResidualNorm_le_of_hasSourceSmoothness {SigmaCov : H →L[ℝ] H} {f : H} {γ C_i : ℝ}
    (hf : HasSourceSmoothness SigmaCov f γ C_i) (hSigma : 0 ≤ SigmaCov)
    {lam : ℝ} (hlam : 0 < lam) (noise : H) :
    estResidualNorm SigmaCov lam f noise ≤
      ‖resolventSqrt SigmaCov lam noise‖ + lam ^ (γ + 1 / 2) * C_i :=
  (estResidualNorm_le_add hlam.le f noise).trans
    (add_le_add le_rfl (hf.lam_mul_norm_resolventSqrt_le hSigma hlam))

end SourceSmoothness

end Papers.arxiv_2306_17329
