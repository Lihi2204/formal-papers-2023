module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v2, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09866.LimitPDERegularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Level-Set Measure Zero and Singular Heat-Kernel Sublevel Estimates

Formalizes the spatial level-set measure and singular heat-kernel integral estimates in Section
6.2.2 (`\label{lem:estimatesv0}`, `\label{prop:v_t-v_0}`, `\label{ints:Ist}`) of
`arXiv:2302.09866v2`:

1. **Periodic heat-kernel lattice summability, `O(τ^{-1/2})` 1D kernel bound, and coordinate
   factorization** on `UnitAddTorus (Fin (n + 1))` splitting out any regular coordinate `k` via
   `Fin.succAbove`.
2. **One-dimensional Lagrange mean-value sublevel bound** showing `{u ∈ (a, b) | |φ u - q| ≤ r}`
   has Lebesgue measure `O(r / c)` whenever `|φ'| ≥ c > 0` on `(a, b)`, lifted via Tonelli's
   theorem to local coordinate boxes on `𝕋^d`.
3. **Uniform short-time horizon level-set estimates** (`exists_horizon_level_estimates`): on a
   positive horizon `(0, τ_q]`, every subdifferential mild solution starting from `v₀` regular at
   level `q` has measure-zero `q`-level sets on both `𝕋^d` and `ℝ^d`, and satisfies the singular
   convolution bound `∫ K_{2α(t-s)}(x - z) 1_{|v_s(z) - q| ≤ r} dz ≤ C_q r (t - s)^{-1/2}`.

All results are proved under standard Lean axioms.

## Main declarations

* `exists_horizon_level_estimates`: short-time measure-zero level sets on `UnitAddTorus (Fin d)`
  and `EuclideanSpace ℝ (Fin d)` together with the `O(r (t - s)^{-1/2})` periodic heat-kernel
  tubular-band integral estimate (`\label{lem:estimatesv0}`, `\label{prop:v_t-v_0}`,
  `\label{ints:Ist}`).

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{lem:estimatesv0}`, `\label{prop:v_t-v_0}`, `\label{ints:Ist}`:
  `exists_horizon_level_estimates`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology WithLp
open scoped BigOperators ContDiff NNReal ENNReal

namespace Papers.arxiv_2302_09866

/-! ### 1. Periodic Heat-Kernel Factorization and 1D Fiber Mean-Value Estimates -/

private lemma summable_heatKernel_shift {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun m : Fin d → ℤ ↦ TauCeti.heatKernel τ (x + toLp 2 (fun i ↦ (m i : ℝ))) := by
  obtain ⟨C, _, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (t := 2 * τ) (by positivity) (d + 1)
  set n : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ)
  set A : ℝ := 2 ^ (n / 2) * Real.exp (‖x‖ ^ 2 / (4 * τ)) *
    (C * (4 * π * (2 * (2 * τ))) ^ (-n / 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ (TauCeti.heatKernel_pos hτ _).le) (fun m ↦ ?_)
    ((TauCeti.summable_pi_int_inv_one_add_norm_pow (d := Fin d)).mul_left A)
  set v : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i ↦ (m i : ℝ))
  have h1 : TauCeti.heatKernel τ (x + v) ≤
      2 ^ (n / 2) * Real.exp (‖x‖ ^ 2 / (4 * τ)) * TauCeti.heatKernel (2 * τ) v := by
    rw [add_comm]; exact TauCeti.heatKernel_add_le hτ v x
  rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hle : ‖m‖ ≤ ‖v‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
    rw [← Int.norm_cast_real]; simpa [v] using PiLp.norm_apply_le v i
  have h2 : TauCeti.heatKernel (2 * τ) v * (1 + ‖m‖) ^ (d + 1) ≤
      C * (4 * π * (2 * (2 * τ))) ^ (-n / 2) := by
    calc TauCeti.heatKernel (2 * τ) v * (1 + ‖m‖) ^ (d + 1)
        ≤ (1 + ‖v‖) ^ (d + 1) * TauCeti.heatKernel (2 * τ) v := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by gcongr) (TauCeti.heatKernel_pos (by positivity) _).le
      _ ≤ C * TauCeti.heatKernel (2 * (2 * τ)) v := hC v
      _ ≤ C * (4 * π * (2 * (2 * τ))) ^ (-n / 2) :=
          mul_le_mul_of_nonneg_left (TauCeti.heatKernel_le (by positivity) v) (by positivity)
  calc TauCeti.heatKernel τ (x + v) * (1 + ‖m‖) ^ (d + 1)
      ≤ (2 ^ (n / 2) * Real.exp (‖x‖ ^ 2 / (4 * τ)) * TauCeti.heatKernel (2 * τ) v) *
          (1 + ‖m‖) ^ (d + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ (n / 2) * Real.exp (‖x‖ ^ 2 / (4 * τ)) *
          (TauCeti.heatKernel (2 * τ) v * (1 + ‖m‖) ^ (d + 1)) := by ring
    _ ≤ A := by simp only [A]; gcongr

private lemma torusHeatKernel_one_le_div_sqrt {T_max : ℝ} (hT_max : 0 < T_max) :
    ∃ B > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 T_max → ∀ z : UnitAddTorus (Fin 1),
      UnitAddTorus.torusHeatKernel 1 τ z ≤ B * τ ^ (-(1 / 2 : ℝ)) := by
  set K_max : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨UnitAddTorus.torusHeatKernel 1 T_max, UnitAddTorus.continuous_torusHeatKernel hT_max⟩
  refine ⟨(‖K_max‖ + 1) * T_max ^ (1 / 2 : ℝ), by positivity, fun {τ} hτ z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_torusProj 1 z
  have h1 : UnitAddTorus.torusHeatKernel 1 τ (torusProj x) ≤
      (T_max / τ) ^ (1 / 2 : ℝ) * UnitAddTorus.torusHeatKernel 1 T_max (torusProj x) := by
    rw [torusProj_def, UnitAddTorus.torusHeatKernel_coe, UnitAddTorus.torusHeatKernel_coe,
      ← tsum_mul_left]
    refine (summable_heatKernel_shift hτ.1 x).tsum_le_tsum (fun m ↦ ?_)
      ((summable_heatKernel_shift hT_max x).mul_left _)
    simpa [finrank_euclideanSpace_fin] using
      TauCeti.heatKernel_le_mul_heatKernel hτ.1 hτ.2 (x + toLp 2 fun i ↦ (m i : ℝ))
  have h2 : UnitAddTorus.torusHeatKernel 1 T_max (torusProj x) ≤ ‖K_max‖ + 1 :=
    (le_abs_self _).trans ((K_max.norm_coe_le_norm _).trans (by linarith))
  have hpow : (T_max / τ) ^ (1 / 2 : ℝ) = T_max ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, mul_rpow hT_max.le (inv_nonneg.mpr hτ.1.le),
      inv_rpow hτ.1.le, ← rpow_neg hτ.1.le]
  calc UnitAddTorus.torusHeatKernel 1 τ (torusProj x)
      ≤ (T_max / τ) ^ (1 / 2 : ℝ) * (‖K_max‖ + 1) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (rpow_nonneg (div_nonneg hT_max.le hτ.1.le) _))
    _ = (‖K_max‖ + 1) * T_max ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) := by rw [hpow]; ring

private lemma torusHeatKernel_split_coord {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (k : Fin (n + 1)) (z : UnitAddTorus (Fin (n + 1))) :
    UnitAddTorus.torusHeatKernel (n + 1) τ z =
      UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ z k) *
        UnitAddTorus.torusHeatKernel n τ (fun j ↦ z (k.succAbove j)) := by
  obtain ⟨x, rfl⟩ := surjective_torusProj (n + 1) z
  set x₁ : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ x.ofLp k)
  set x' : EuclideanSpace ℝ (Fin n) := toLp 2 (fun j ↦ x.ofLp (k.succAbove j))
  have hcoe1 : UnitAddTorus.torusHeatKernel 1 τ (fun _ : Fin 1 ↦ (torusProj x) k) =
      ∑' m₁ : Fin 1 → ℤ, TauCeti.heatKernel τ (x₁ + toLp 2 (fun i ↦ (m₁ i : ℝ))) :=
    UnitAddTorus.torusHeatKernel_coe τ x₁
  have hcoe2 : UnitAddTorus.torusHeatKernel n τ (fun j : Fin n ↦ (torusProj x) (k.succAbove j)) =
      ∑' m₂ : Fin n → ℤ, TauCeti.heatKernel τ (x' + toLp 2 (fun j ↦ (m₂ j : ℝ))) :=
    UnitAddTorus.torusHeatKernel_coe τ x'
  rw [hcoe1, hcoe2, torusProj_def x, UnitAddTorus.torusHeatKernel_coe]
  have hs1 : Summable fun m₁ : Fin 1 → ℤ ↦
      ‖TauCeti.heatKernel τ (x₁ + toLp 2 (fun i ↦ (m₁ i : ℝ)))‖ :=
    (summable_heatKernel_shift hτ x₁).congr fun _ ↦
      (Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ _).le).symm
  have hs2 : Summable fun m₂ : Fin n → ℤ ↦
      ‖TauCeti.heatKernel τ (x' + toLp 2 (fun j ↦ (m₂ j : ℝ)))‖ :=
    (summable_heatKernel_shift hτ x').congr fun _ ↦
      (Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ _).le).symm
  rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
  set e : (Fin (n + 1) → ℤ) ≃ (Fin 1 → ℤ) × (Fin n → ℤ) :=
    (Fin.insertNthEquiv (fun _ : Fin (n + 1) ↦ ℤ) k).symm.trans
      ((Equiv.funUnique (Fin 1) ℤ).symm.prodCongr (Equiv.refl (Fin n → ℤ)))
  rw [← e.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_add, Nat.cast_one]
  have hrpow : (4 * π * τ) ^ (-((n : ℝ) + 1) / 2) =
      (4 * π * τ) ^ (-(1 : ℝ) / 2) * (4 * π * τ) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hnorm : ‖x + toLp 2 (fun i ↦ (m i : ℝ))‖ ^ 2 =
      ‖x₁ + toLp 2 (fun i ↦ ((e m).1 i : ℝ))‖ ^ 2 +
        ‖x' + toLp 2 (fun j ↦ ((e m).2 j : ℝ))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k, Fin.sum_univ_one]
    simp [x₁, x', e, Fin.insertNthEquiv, Fin.removeNth]
  rw [hrpow, hnorm, show -(‖x₁ + toLp 2 (fun i ↦ ((e m).1 i : ℝ))‖ ^ 2 +
      ‖x' + toLp 2 (fun j ↦ ((e m).2 j : ℝ))‖ ^ 2) / (4 * τ) =
      -‖x₁ + toLp 2 (fun i ↦ ((e m).1 i : ℝ))‖ ^ 2 / (4 * τ) +
      -‖x' + toLp 2 (fun j ↦ ((e m).2 j : ℝ))‖ ^ 2 / (4 * τ) by ring, Real.exp_add]
  ring

private lemma volume_Ioo_sublevel_le_of_abs_deriv_ge {a b q r c : ℝ} {φ φ' : ℝ → ℝ}
    (hr : 0 ≤ r) (hc : 0 < c) (hderiv : ∀ u ∈ Ioo a b, HasDerivAt φ (φ' u) u)
    (hge : ∀ u ∈ Ioo a b, c ≤ |φ' u|) :
    volume {u ∈ Ioo a b | |φ u - q| ≤ r} ≤ ENNReal.ofReal (4 * r / c) := by
  set S : Set ℝ := {u ∈ Ioo a b | |φ u - q| ≤ r}
  have hpair {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) : |u₂ - u₁| ≤ 2 * r / c := by
    wlog hle : u₁ ≤ u₂ generalizing u₁ u₂
    · rw [abs_sub_comm]; exact this hu₂ hu₁ (le_of_not_ge hle)
    rcases hle.eq_or_lt with rfl | hlt
    · rw [sub_self, abs_zero]; positivity
    have hcont : ContinuousOn φ (Icc u₁ u₂) := fun u hu ↦
      (hderiv u ⟨lt_of_lt_of_le hu₁.1.1 hu.1, lt_of_le_of_lt hu.2 hu₂.1.2⟩).continuousAt
        |>.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont
      fun u hu ↦ hderiv u ⟨hu₁.1.1.trans hu.1, hu.2.trans hu₂.1.2⟩
    have hc_le : c ≤ |(φ u₂ - φ u₁) / (u₂ - u₁)| :=
      (hge ξ ⟨hu₁.1.1.trans hξ.1, hξ.2.trans hu₂.1.2⟩).trans_eq (congrArg abs hslope)
    rw [abs_div, abs_of_pos (sub_pos.mpr hlt), le_div_iff₀ (sub_pos.mpr hlt)] at hc_le
    have hnum : |φ u₂ - φ u₁| ≤ 2 * r :=
      (show |φ u₂ - φ u₁| = |(φ u₂ - q) - (φ u₁ - q)| by ring_nf).le.trans
        ((abs_sub _ _).trans (by linarith [hu₁.2, hu₂.2]))
    rw [abs_of_pos (sub_pos.mpr hlt), le_div_iff₀ hc]; linarith
  rcases S.eq_empty_or_nonempty with hS_emp | ⟨u₀, hu₀⟩
  · simp [S, hS_emp]
  · refine (measure_mono (t := Icc (u₀ - 2 * r / c) (u₀ + 2 * r / c)) fun u hu ↦ ?_).trans ?_
    · have hd := abs_le.mp (hpair hu₀ hu); exact ⟨by linarith, by linarith⟩
    · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)

private lemma setIntegral_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (t : Finset ι) {A : Set α} {S : ι → Set α}
    (hS : ∀ i ∈ t, MeasurableSet (S i)) (hcov : A ⊆ ⋃ i ∈ t, S i)
    {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : ∀ i ∈ t, IntegrableOn f (S i) μ) :
    ∫ x in A, f x ∂μ ≤ ∑ i ∈ t, ∫ x in S i, f x ∂μ := by
  classical
  have hstep : ∀ (u : Finset ι), (∀ i ∈ u, MeasurableSet (S i)) →
      (∀ i ∈ u, IntegrableOn f (S i) μ) →
      ∫ x in ⋃ i ∈ u, S i, f x ∂μ ≤ ∑ i ∈ u, ∫ x in S i, f x ∂μ := by
    intro u; induction u using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro hSm hfI; simp only [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hU_m : MeasurableSet (⋃ i ∈ s, S i) :=
        Finset.measurableSet_biUnion s fun i hi ↦ hSm i (Finset.mem_insert_of_mem hi)
      have hU_int : IntegrableOn f (⋃ i ∈ s, S i) μ :=
        integrableOn_finset_iUnion.2 fun i hi ↦ hfI i (Finset.mem_insert_of_mem hi)
      have hSa_int : IntegrableOn f (S a) μ := hfI a (Finset.mem_insert_self a s)
      rw [← Set.sdiff_union_self, setIntegral_union disjoint_sdiff_self_left hU_m
        (hSa_int.mono_set Set.sdiff_subset) hU_int]
      exact add_le_add
        (setIntegral_mono_set hSa_int (ae_of_all _ hf_nn) Set.sdiff_subset.eventuallySubset)
        (ih (fun i hi ↦ hSm i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfI i (Finset.mem_insert_of_mem hi)))
  exact (setIntegral_mono_set (integrableOn_finset_iUnion.2 hf_int)
    (ae_of_all _ hf_nn) hcov.eventuallySubset).trans (hstep t hS hf_int)

private lemma setIntegral_box_torusHeatKernel_sublevel_le {n : ℕ} {τ B_1D q r c : ℝ}
    (hτ : 0 < τ) (hB : 0 ≤ B_1D) (hr : 0 ≤ r) (hc : 0 < c)
    (hK1 : ∀ z : UnitAddTorus (Fin 1), UnitAddTorus.torusHeatKernel 1 τ z ≤ B_1D)
    (k : Fin (n + 1)) {a b : Fin (n + 1) → ℝ} (hab_len : ∀ i, b i ≤ a i + 1)
    {g : UnitAddTorus (Fin (n + 1)) → ℝ}
    (hg : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ g (torusProj z)))
    (hgrad : ∀ y ∈ Set.univ.pi (fun i ↦ Ioo (a i) (b i)),
      c ≤ |fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ g (torusProj z))
        (toLp 2 y) (EuclideanSpace.single k 1)|)
    (x : UnitAddTorus (Fin (n + 1))) :
    ∫ y in Set.univ.pi (fun i ↦ Ioo (a i) (b i)),
      UnitAddTorus.torusHeatKernel (n + 1) τ (x - fun i ↦ (y i : UnitAddCircle)) *
        {z | |g z - q| ≤ r}.indicator 1 (fun i ↦ (y i : UnitAddCircle)) ≤
      B_1D * (4 * r / c) := by
  set projPi : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1)) := fun y i ↦ (y i : UnitAddCircle)
  have hproj_cont : Continuous projPi :=
    continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)
  have hg_cont : Continuous g :=
    (isOpenQuotientMap_torusProj (n + 1)).isQuotientMap.continuous_iff.2 hg.continuous
  set S : Set (UnitAddTorus (Fin (n + 1))) := {z | |g z - q| ≤ r}
  have hS_meas : MeasurableSet S :=
    (isClosed_le ((hg_cont.sub continuous_const).abs) continuous_const).measurableSet
  set H : UnitAddTorus (Fin (n + 1)) → ℝ :=
    fun z ↦ UnitAddTorus.torusHeatKernel (n + 1) τ (x - z) * S.indicator 1 z
  have hH_meas : Measurable H :=
    ((UnitAddTorus.continuous_torusHeatKernel hτ).comp
      (continuous_const.sub continuous_id)).measurable.mul (measurable_const.indicator hS_meas)
  set Q : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun i ↦ Ioo (a i) (b i))
  set Q₁ : Set ℝ := Ioo (a k) (b k)
  set Q' : Set (Fin n → ℝ) := Set.univ.pi (fun j ↦ Ioo (a (k.succAbove j)) (b (k.succAbove j)))
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k).symm
  have hpre : e ⁻¹' Q = Q₁ ×ˢ Q' := by
    ext ⟨u, w⟩
    simp only [mem_preimage, Q, Q₁, Q', Set.mem_pi, mem_univ, forall_const, mem_prod, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    exact ⟨fun h ↦ ⟨by simpa using h k, fun j ↦ by simpa using h (k.succAbove j)⟩,
      fun ⟨hu, hw⟩ i ↦
        (Fin.forall_iff_succAbove
          (P := fun j ↦ Fin.insertNth (α := fun _ ↦ ℝ) k u w j ∈ Ioo (a j) (b j)) k).mpr
          ⟨by simpa using hu, fun j ↦ by simpa using hw j⟩ i⟩
  change ∫ y in Q, (H ∘ projPi) y ≤ B_1D * (4 * r / c)
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding (H ∘ projPi) Q, hpre]
  set K_ub : ℝ := ‖(⟨UnitAddTorus.torusHeatKernel (n + 1) τ,
    UnitAddTorus.continuous_torusHeatKernel hτ⟩ : C(UnitAddTorus (Fin (n + 1)), ℝ))‖
  have hQ₁_fin : volume Q₁ < ⊤ := measure_Ioo_lt_top
  have hQ'_fin : volume Q' < ⊤ := by
    rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ measure_Ioo_lt_top
  have : Fact (volume Q₁ < ⊤) := ⟨hQ₁_fin⟩; have : Fact (volume Q' < ⊤) := ⟨hQ'_fin⟩
  have hprod_int : Integrable (H ∘ projPi ∘ e)
      ((volume.restrict Q₁).prod (volume.restrict Q')) := by
    refine (integrable_const K_ub).mono'
      (hH_meas.comp (hproj_cont.measurable.comp e.measurable)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, H]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (UnitAddTorus.torusHeatKernel_pos hτ _)]
    have hind : |S.indicator (1 : UnitAddTorus (Fin (n + 1)) → ℝ) (projPi (e p))| ≤ 1 := by
      by_cases hp : projPi (e p) ∈ S <;> simp [hp]
    exact (mul_le_of_le_one_right (UnitAddTorus.torusHeatKernel_pos hτ _).le hind).trans
      ((le_abs_self _).trans
        ((ContinuousMap.mk _ (UnitAddTorus.continuous_torusHeatKernel hτ)).norm_coe_le_norm _))
  rw [← Measure.prod_restrict]; change ∫ p, (H ∘ projPi ∘ e) p ∂_ ≤ _
  rw [integral_prod_symm _ hprod_int]
  set x' : UnitAddTorus (Fin n) := fun j ↦ x (k.succAbove j)
  set Kn : (Fin n → ℝ) → ℝ :=
    fun w ↦ UnitAddTorus.torusHeatKernel n τ (x' - fun j ↦ (w j : UnitAddCircle))
  have hslice (w : Fin n → ℝ) (hw : w ∈ Q') :
      ∫ u in Q₁, (H ∘ projPi ∘ e) (u, w) ≤ Kn w * (B_1D * (4 * r / c)) := by
    have hsplit (u : ℝ) : (H ∘ projPi ∘ e) (u, w) = Kn w *
        (UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ x k - (u : UnitAddCircle)) *
          S.indicator 1 (projPi (k.insertNth u w))) := by
      simp only [Function.comp_apply, H, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply]
      rw [torusHeatKernel_split_coord hτ k]
      simp only [Pi.sub_def, projPi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
        Kn, x']
      ring
    simp_rw [hsplit]; rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (UnitAddTorus.torusHeatKernel_pos hτ _).le
    set Sw : Set ℝ := {u ∈ Q₁ | |g (projPi (k.insertNth u w)) - q| ≤ r}
    have hinsert_cont : Continuous fun u : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) k u w :=
      continuous_pi fun i ↦
        (Fin.forall_iff_succAbove
          (P := fun j ↦ Continuous fun u : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) k u w j) k).mpr
          ⟨by simpa using continuous_id', fun j ↦ by simpa using continuous_const⟩ i
    have hSw_meas : MeasurableSet Sw := measurableSet_Ioo.inter
      ((isClosed_le (((hg_cont.comp (hproj_cont.comp hinsert_cont)).sub continuous_const).abs)
        continuous_const).measurableSet)
    have hpt_le (u : ℝ) (hu : u ∈ Q₁) :
        UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ x k - (u : UnitAddCircle)) *
          S.indicator 1 (projPi (k.insertNth u w)) ≤ Sw.indicator (fun _ ↦ B_1D) u := by
      by_cases hmem : projPi (k.insertNth u w) ∈ S
      · have huSw : u ∈ Sw := ⟨hu, hmem⟩
        simp only [hmem, indicator_of_mem, Pi.one_apply, mul_one, huSw]; exact hK1 _
      · have huSw : u ∉ Sw := fun h ↦ hmem h.2
        simp only [hmem, huSw, not_false_eq_true, indicator_of_notMem, mul_zero, le_rfl]
    have h1_int : IntegrableOn (fun u : ℝ ↦
        UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ x k - (u : UnitAddCircle)) *
          S.indicator 1 (projPi (k.insertNth u w))) Q₁ := by
      refine (integrable_const B_1D).mono' ?_
        ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ ?_)
      · exact (((UnitAddTorus.continuous_torusHeatKernel hτ).comp
          (continuous_const.sub (continuous_pi fun _ ↦ continuous_quotient_mk'))).measurable.mul
          ((measurable_const.indicator hS_meas).comp
            (hproj_cont.measurable.comp hinsert_cont.measurable)))
          |>.aestronglyMeasurable
      · have hnn : 0 ≤
            UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ x k - (u : UnitAddCircle)) *
              S.indicator 1 (projPi (k.insertNth u w)) :=
          mul_nonneg (UnitAddTorus.torusHeatKernel_pos hτ _).le
            (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        rw [Real.norm_of_nonneg hnn]
        exact (hpt_le u hu).trans (by by_cases h : u ∈ Sw <;> simp [h, hB])
    have hint_le : ∫ u in Q₁,
        UnitAddTorus.torusHeatKernel 1 τ (fun _ ↦ x k - (u : UnitAddCircle)) *
          S.indicator 1 (projPi (k.insertNth u w)) ≤
        B_1D * (volume Sw).toReal := by
      refine (setIntegral_mono_on h1_int ((integrable_const B_1D).indicator hSw_meas)
        measurableSet_Ioo hpt_le).trans_eq ?_
      rw [setIntegral_indicator hSw_meas,
        inter_eq_self_of_subset_right (show Sw ⊆ Q₁ from fun _ h ↦ h.1),
        setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    refine hint_le.trans (mul_le_mul_of_nonneg_left ?_ hB)
    have hvol : volume Sw ≤ ENNReal.ofReal (4 * r / c) := by
      refine volume_Ioo_sublevel_le_of_abs_deriv_ge hr hc
        (φ' := fun u ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ g (torusProj z))
          (toLp 2 (k.insertNth u w)) (EuclideanSpace.single k 1)) (fun u _ ↦ ?_) (fun u hu ↦ ?_)
      · have hline : HasDerivAt (fun s : ℝ ↦ toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k s w))
            (EuclideanSpace.single k 1) u := by
          have hlin : (fun s : ℝ ↦ toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k s w)) =
              fun s ↦ toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k 0 w) +
                s • EuclideanSpace.single k (1 : ℝ) := by
            ext s i
            exact (Fin.forall_iff_succAbove
              (P := fun j ↦ (toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k s w)).ofLp j =
                (toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k 0 w) +
                  s • EuclideanSpace.single k (1 : ℝ)).ofLp j) k).mpr
              ⟨by simp, fun _ ↦ by simp⟩ i
          rw [hlin]
          simpa using ((hasDerivAt_id u).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add
            (toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k 0 w))
        simpa [Function.comp_def, torusProj_def, projPi] using
          (hg.differentiable one_ne_zero (toLp 2 (k.insertNth u w))).hasFDerivAt.comp_hasDerivAt u
            hline
      · exact hgrad (k.insertNth u w) (Set.mem_pi.mpr fun i _ ↦
          (Fin.forall_iff_succAbove
            (P := fun j ↦ Fin.insertNth (α := fun _ ↦ ℝ) k u w j ∈ Ioo (a j) (b j)) k).mpr
          ⟨by simpa using hu, fun j ↦ by simpa using hw j trivial⟩ i)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hKn_cont : Continuous Kn :=
    (UnitAddTorus.continuous_torusHeatKernel hτ).comp
      (continuous_const.sub (continuous_pi fun j ↦
        continuous_quotient_mk'.comp (continuous_apply j)))
  set Box_Ioc : Set (Fin n → ℝ) :=
    Set.univ.pi (fun j ↦ Ioc (a (k.succAbove j)) (a (k.succAbove j) + 1))
  have hBox_fin : volume Box_Ioc < ⊤ := by
    rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ measure_Ioc_lt_top
  have : Fact (volume Box_Ioc < ⊤) := ⟨hBox_fin⟩
  have hKn_Box_int : IntegrableOn Kn Box_Ioc := by
    set Kn_c : C(UnitAddTorus (Fin n), ℝ) :=
      ⟨UnitAddTorus.torusHeatKernel n τ, UnitAddTorus.continuous_torusHeatKernel hτ⟩
    exact (integrable_const ‖Kn_c‖).mono' hKn_cont.aestronglyMeasurable
      (ae_of_all _ fun w ↦ Kn_c.norm_coe_le_norm _)
  have hKn_Q'_int : IntegrableOn Kn Q' :=
    hKn_Box_int.mono_set fun w hw j hj ↦
      ⟨(hw j hj).1, (hw j hj).2.le.trans (hab_len (k.succAbove j))⟩
  have hstep1 : ∫ w in Q', ∫ u in Q₁, (H ∘ projPi ∘ e) (u, w) ≤
      ∫ w in Q', Kn w * (B_1D * (4 * r / c)) :=
    setIntegral_mono_on hprod_int.integral_prod_right (hKn_Q'_int.mul_const _)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hslice
  have hKn_le_one : ∫ w in Q', Kn w ≤ 1 := by
    have hsub : Q' ⊆ Box_Ioc :=
      fun w hw j hj ↦ ⟨(hw j hj).1, (hw j hj).2.le.trans (hab_len (k.succAbove j))⟩
    have hmono := setIntegral_mono_set hKn_Box_int
      (ae_of_all _ fun w ↦ (UnitAddTorus.torusHeatKernel_pos hτ _).le) hsub.eventuallySubset
    have hpre_eq : ∫ ζ : UnitAddTorus (Fin n), UnitAddTorus.torusHeatKernel n τ (x' - ζ) =
        ∫ w in Box_Ioc, Kn w := by
      have h1 := UnitAddTorus.integral_preimage
        (fun ζ : UnitAddTorus (Fin n) ↦ UnitAddTorus.torusHeatKernel n τ (x' - ζ))
        (fun j ↦ a (k.succAbove j))
      rw [show {w : Fin n → ℝ | ∀ j, w j ∈ Ioc (a (k.succAbove j)) (a (k.succAbove j) + 1)} =
        Box_Ioc by ext w; simp [Box_Ioc]] at h1
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h1
    refine hmono.trans_eq ?_
    rw [← hpre_eq, integral_sub_left_eq_self (UnitAddTorus.torusHeatKernel n τ) volume x',
      UnitAddTorus.integral_torusHeatKernel hτ]
  rw [integral_mul_const] at hstep1
  exact hstep1.trans ((mul_le_mul_of_nonneg_right hKn_le_one (by positivity)).trans_eq (one_mul _))

/-! ### 2. Short-Time Horizon Level-Set Measure and Tubular Integral Estimates
(`\label{lem:estimatesv0}`, `\label{prop:v_t-v_0}`, `\label{ints:Ist}`) -/

/-- Short-time horizon level-set estimates: when `v₀ ∘ torusProj` is `C^1` with Lipschitz gradient
and regular at level `q`, there exist `τ_q ∈ (0, 1]`, `E_q > 0`, and `C_q > 0` such that on every
`(0, τ]` with `τ ≤ τ_q`, every subdifferential mild solution `v` has measure-zero `q`-level sets
on both `𝕋^d` and `ℝ^d` and satisfies the singular periodic heat-kernel tubular-band bound
`∫ K_{2α(t-s)}(x - z) 1_{|v_s(z) - q| ≤ r} dz ≤ C_q r (t - s)^{-1/2}`. -/
theorem exists_horizon_level_estimates {d : ℕ} {T α β : ℝ}
    (hT : T ∈ Icc 0 1) (hα : 0 < α) (hβ : -1 / 2 < β) (q : ℝ)
    {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z)))
    {L' : ℝ≥0} (hL' : LipschitzWith L'
      (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ v₀ (torusProj z))))
    (hreg : IsRegularAtLevel q v₀) :
    ∃ τ_q ∈ Ioc (0 : ℝ) 1, ∃ E_q > 0, ∃ C_q > 0,
      ∀ {τ : ℝ}, τ ∈ Ioc 0 τ_q →
      ∀ {v : ℝ → UnitAddTorus (Fin d) → ℝ}, IsSubdiffMildSolution T α β τ v₀ v →
        (∀ s ∈ Icc 0 τ,
          volume {x : UnitAddTorus (Fin d) | v s x = q} = 0 ∧
          volume {y : EuclideanSpace ℝ (Fin d) | v s (torusProj y) = q} = 0) ∧
        ∀ {s t r : ℝ}, 0 ≤ s → s < t → t ≤ τ → 0 ≤ r → r ≤ E_q →
          ∀ x : UnitAddTorus (Fin d),
            ∫ z : UnitAddTorus (Fin d),
              UnitAddTorus.torusHeatKernel d (2 * α * (t - s)) (x - z) *
                {z | |v s z - q| ≤ r}.indicator 1 z ≤
              C_q * r * (t - s) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_sub_le_sqrt_of_isSubdiffMildSolution hT hα hβ zero_lt_one hv₀ hL'
  obtain ⟨δ, hδ_pos, η, hη_pos, hreg_bd⟩ :=
    exists_pos_and_abs_fderiv_single_ge_of_isRegularAtLevel hv₀ hreg
  cases d with
  | zero =>
    have hv₀_ne : δ < |v₀ 0 - q| := by
      by_contra! hle
      obtain ⟨k, -⟩ := hreg_bd 0 (by simpa [Subsingleton.elim (torusProj 0) 0] using hle)
      exact Fin.elim0 k
    set τ_q : ℝ := min 1 ((δ / (4 * C₁)) ^ 2)
    have hτ_q_pos : 0 < τ_q := lt_min zero_lt_one (by positivity)
    have hC1_sqrt : C₁ * Real.sqrt τ_q ≤ δ / 4 := by
      have hsq : Real.sqrt τ_q ≤ δ / (4 * C₁) :=
        (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
      exact (mul_le_mul_of_nonneg_left hsq hC₁_pos.le).trans_eq (by field_simp)
    refine ⟨τ_q, ⟨hτ_q_pos, min_le_left _ _⟩, δ / 2, half_pos hδ_pos, 1, zero_lt_one,
      fun {τ} hτ {v} hv ↦ ⟨fun s hs ↦ ?_, fun {s t r} hs0 hst htτ hr0 hrE _ ↦ ?_⟩⟩
    · have hbd := (hC₁ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ hv hs).2.1 0
      have hs_le : C₁ * Real.sqrt s ≤ δ / 4 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hs.2.trans hτ.2)) hC₁_pos.le).trans hC1_sqrt
      have hne (z : UnitAddTorus (Fin 0)) : v s z ≠ q := by
        rw [Subsingleton.elim z 0]; intro heq; rw [heq, abs_sub_comm] at hbd; linarith
      have hset0 : {z : UnitAddTorus (Fin 0) | v s z = q} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz ↦ hne z hz
      have hsetE : {y : EuclideanSpace ℝ (Fin 0) | v s (torusProj y) = q} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun y hy ↦ hne (torusProj y) hy
      simp [hset0, hsetE]
    · have hbd := (hC₁ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ hv ⟨hs0, hst.le.trans htτ⟩).2.1 0
      have hs_le : C₁ * Real.sqrt s ≤ δ / 4 :=
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt ((hst.le.trans htτ).trans hτ.2)) hC₁_pos.le).trans hC1_sqrt
      have hset0 : {z : UnitAddTorus (Fin 0) | |v s z - q| ≤ r} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          have hz0 : |v s 0 - q| ≤ r := by rwa [Subsingleton.elim z 0] at hz
          have htri := abs_sub_le (v₀ 0) (v s 0) q
          rw [abs_sub_comm (v₀ 0) (v s 0)] at htri; linarith
      rw [hset0]; simp only [indicator_empty, mul_zero, integral_zero]; positivity
  | succ n =>
    obtain ⟨_, _, M₁, _, hLip₀⟩ := exists_bound_and_lipschitz_periodic_c1 hv₀
    set S_dim : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) + 1; have hS_pos : 0 < S_dim := by positivity
    set ρ_box : ℝ := min (1 / 4)
      (min (δ / (8 * ((M₁ : ℝ) + 1) * S_dim)) (η / (8 * ((L' : ℝ) + 1) * S_dim)))
    have hρ_pos : 0 < ρ_box := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hρ_quarter : ρ_box ≤ 1 / 4 := min_le_left _ _
    set U : (Fin (n + 1) → ℝ) → Set (Fin (n + 1) → ℝ) :=
      fun y₀ ↦ Set.univ.pi (fun i ↦ Ioo (y₀ i - ρ_box) (y₀ i + ρ_box))
    have hnorm_sub {y₀ y : Fin (n + 1) → ℝ} (hy : y ∈ U y₀) :
        ‖toLp 2 y - toLp 2 y₀‖ < S_dim * ρ_box := by
      have hsq : ‖toLp 2 y - toLp 2 y₀‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ρ_box ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        have hyi : y i ∈ Ioo (y₀ i - ρ_box) (y₀ i + ρ_box) := hy i trivial
        have hi : |y i - y₀ i| < ρ_box := abs_lt.mpr ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
        rw [PiLp.sub_apply, Real.norm_eq_abs]; nlinarith [abs_nonneg (y i - y₀ i)]
      have hle : ‖toLp 2 y - toLp 2 y₀‖ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * ρ_box := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact (Real.sqrt_le_sqrt hsq).trans_eq
          (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hρ_pos.le])
      dsimp only [S_dim]; linarith
    have hv₀_osc {y₀ y : Fin (n + 1) → ℝ} (hy : y ∈ U y₀) :
        |v₀ (torusProj (toLp 2 y)) - v₀ (torusProj (toLp 2 y₀))| < δ / 8 := by
      have hlip : |v₀ (torusProj (toLp 2 y)) - v₀ (torusProj (toLp 2 y₀))| ≤
          (M₁ : ℝ) * ‖toLp 2 y - toLp 2 y₀‖ := by
        simpa [dist_eq_norm] using hLip₀.dist_le_mul (toLp 2 y) (toLp 2 y₀)
      have h1 : |v₀ (torusProj (toLp 2 y)) - v₀ (torusProj (toLp 2 y₀))| ≤
          ((M₁ : ℝ) + 1) * ‖toLp 2 y - toLp 2 y₀‖ :=
        hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hρ_le : ρ_box ≤ δ / (8 * ((M₁ : ℝ) + 1) * S_dim) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hne1 : ((M₁ : ℝ) + 1) ≠ 0 := by positivity
      calc |v₀ (torusProj (toLp 2 y)) - v₀ (torusProj (toLp 2 y₀))|
          < ((M₁ : ℝ) + 1) * (S_dim * ρ_box) :=
            lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left (hnorm_sub hy) (by positivity))
        _ ≤ ((M₁ : ℝ) + 1) * (S_dim * (δ / (8 * ((M₁ : ℝ) + 1) * S_dim))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_le hS_pos.le) (by positivity)
        _ = δ / 8 := by field_simp [hne1, hS_pos.ne']
    have hD_osc {y₀ y : Fin (n + 1) → ℝ} (hy : y ∈ U y₀) :
        ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ v₀ (torusProj z)) (toLp 2 y) -
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ v₀ (torusProj z)) (toLp 2 y₀)‖ <
          η / 8 := by
      have hlip : ‖fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) -
          fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y₀)‖ ≤
          (L' : ℝ) * ‖toLp 2 y - toLp 2 y₀‖ := by
        simpa [dist_eq_norm] using hL'.dist_le_mul (toLp 2 y) (toLp 2 y₀)
      have h1 : ‖fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) -
          fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y₀)‖ ≤
          ((L' : ℝ) + 1) * ‖toLp 2 y - toLp 2 y₀‖ :=
        hlip.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hρ_le : ρ_box ≤ η / (8 * ((L' : ℝ) + 1) * S_dim) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hne1 : ((L' : ℝ) + 1) ≠ 0 := by positivity
      calc ‖fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) -
              fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y₀)‖
          < ((L' : ℝ) + 1) * (S_dim * ρ_box) :=
            lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left (hnorm_sub hy) (by positivity))
        _ ≤ ((L' : ℝ) + 1) * (S_dim * (η / (8 * ((L' : ℝ) + 1) * S_dim))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_le hS_pos.le) (by positivity)
        _ = η / 8 := by field_simp [hne1, hS_pos.ne']
    obtain ⟨centers, hcov_Icc⟩ := (isCompact_univ_pi fun _ : Fin (n + 1) ↦ isCompact_Icc)
      |>.elim_nhds_subcover U fun y₀ _ ↦
        (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
          (fun i _ ↦ ⟨by linarith, by linarith⟩)
    obtain ⟨B_1D, hB_pos, hB_1D⟩ :=
      torusHeatKernel_one_le_div_sqrt (T_max := 2 * α) (by positivity)
    set τ_q : ℝ := min 1 (min ((δ / (8 * C₁)) ^ 2) ((η / (8 * C₁)) ^ 2))
    have hτ_q_pos : 0 < τ_q := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hC1_δ : C₁ * Real.sqrt τ_q ≤ δ / 8 := by
      have hsq : Real.sqrt τ_q ≤ δ / (8 * C₁) :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      exact (mul_le_mul_of_nonneg_left hsq hC₁_pos.le).trans_eq (by field_simp)
    have hC1_η : C₁ * Real.sqrt τ_q ≤ η / 8 := by
      have hsq : Real.sqrt τ_q ≤ η / (8 * C₁) :=
        (Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_right _ _))).trans_eq
          (Real.sqrt_sq (by positivity))
      exact (mul_le_mul_of_nonneg_left hsq hC₁_pos.le).trans_eq (by field_simp)
    set C_box : ℝ := B_1D * (2 * α) ^ (-(1 / 2 : ℝ)) * (8 / η)
    have hCbox_nn : 0 ≤ C_box :=
      mul_nonneg (mul_nonneg hB_pos.le (rpow_nonneg (by positivity) _)) (by positivity)
    set C_q : ℝ := (centers.card : ℝ) * C_box + 1
    have hCq_pos : 0 < C_q := by linarith [mul_nonneg (Nat.cast_nonneg centers.card) hCbox_nn]
    refine ⟨τ_q, ⟨hτ_q_pos, min_le_left _ _⟩, δ / 4, by positivity, C_q, hCq_pos,
      fun {τ} hτ {v} hv ↦ ?_⟩
    have hτ1 : τ ∈ Ioc 0 1 := ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
    have hkey {s τ_h r : ℝ} (hs : s ∈ Icc 0 τ) (hτ_h : τ_h ∈ Ioc 0 (2 * α))
        (hr0 : 0 ≤ r) (hrE : r ≤ δ / 4) (x : UnitAddTorus (Fin (n + 1))) :
        ∫ z : UnitAddTorus (Fin (n + 1)),
          UnitAddTorus.torusHeatKernel (n + 1) τ_h (x - z) *
            {z | |v s z - q| ≤ r}.indicator 1 z ≤
          ((centers.card : ℝ) * C_box) * r * (τ_h / (2 * α)) ^ (-(1 / 2 : ℝ)) := by
      obtain ⟨hvs_c1, hvs_val, hvs_grad⟩ := hC₁ hτ1 hv hs
      have hs_sqrt : Real.sqrt s ≤ Real.sqrt τ_q := Real.sqrt_le_sqrt (hs.2.trans hτ.2)
      have hvs_δ (z : UnitAddTorus (Fin (n + 1))) : |v s z - v₀ z| ≤ δ / 8 :=
        (hvs_val z).trans ((mul_le_mul_of_nonneg_left hs_sqrt hC₁_pos.le).trans hC1_δ)
      have hvs_η (z : EuclideanSpace ℝ (Fin (n + 1))) :
          ‖fderiv ℝ (fun y ↦ v s (torusProj y)) z -
            fderiv ℝ (fun y ↦ v₀ (torusProj y)) z‖ ≤ η / 8 :=
        (hvs_grad z).trans ((mul_le_mul_of_nonneg_left hs_sqrt hC₁_pos.le).trans hC1_η)
      set projPi : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1)) :=
        fun y i ↦ (y i : UnitAddCircle)
      have hproj_cont : Continuous projPi :=
        continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i)
      have hvs_cont : Continuous (v s) :=
        (isOpenQuotientMap_torusProj (n + 1)).isQuotientMap.continuous_iff.2 hvs_c1.continuous
      set S : Set (UnitAddTorus (Fin (n + 1))) := {z | |v s z - q| ≤ r}
      have hS_meas : MeasurableSet S :=
        (isClosed_le ((hvs_cont.sub continuous_const).abs) continuous_const).measurableSet
      set H : UnitAddTorus (Fin (n + 1)) → ℝ :=
        fun z ↦ UnitAddTorus.torusHeatKernel (n + 1) τ_h (x - z) * S.indicator 1 z
      have hpre : ∫ z : UnitAddTorus (Fin (n + 1)), H z =
          ∫ y in Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioc (0 : ℝ) 1), (H ∘ projPi) y := by
        have h1 := UnitAddTorus.integral_preimage H (0 : Fin (n + 1) → ℝ)
        simp only [Pi.zero_apply, zero_add] at h1
        rw [show {y : Fin (n + 1) → ℝ | ∀ i, y i ∈ Ioc (0 : ℝ) 1} =
          Set.univ.pi (fun _ ↦ Ioc (0 : ℝ) 1) by ext y; simp] at h1
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact h1
      change ∫ z, H z ≤ _
      rw [hpre]
      have hcov_Ioc : Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioc (0 : ℝ) 1) ⊆
          ⋃ y₀ ∈ centers, U y₀ :=
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self).trans hcov_Icc.2
      set K_ub : ℝ := ‖(⟨UnitAddTorus.torusHeatKernel (n + 1) τ_h,
        UnitAddTorus.continuous_torusHeatKernel hτ_h.1⟩ : C(UnitAddTorus (Fin (n + 1)), ℝ))‖
      have hU_int (y₀ : Fin (n + 1) → ℝ) : IntegrableOn (H ∘ projPi) (U y₀) := by
        have hfin : volume (U y₀) < ⊤ := by
          rw [volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ measure_Ioo_lt_top
        have : Fact (volume (U y₀) < ⊤) := ⟨hfin⟩
        refine (integrable_const K_ub).mono'
          (((UnitAddTorus.continuous_torusHeatKernel hτ_h.1).comp
            (continuous_const.sub continuous_id)).measurable.mul
            (measurable_const.indicator hS_meas) |>.comp hproj_cont.measurable).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        dsimp only [Function.comp_apply, H]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (UnitAddTorus.torusHeatKernel_pos hτ_h.1 _)]
        have hind : |S.indicator (1 : UnitAddTorus (Fin (n + 1)) → ℝ) (projPi y)| ≤ 1 := by
          by_cases h : projPi y ∈ S <;> simp [h]
        exact (mul_le_of_le_one_right (UnitAddTorus.torusHeatKernel_pos hτ_h.1 _).le hind).trans
          ((le_abs_self _).trans
            ((ContinuousMap.mk _ (UnitAddTorus.continuous_torusHeatKernel hτ_h.1)).norm_coe_le_norm
              _))
      have hsum_le := setIntegral_biUnion_finset_le centers
        (fun y₀ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hcov_Ioc
        (fun y ↦ mul_nonneg (UnitAddTorus.torusHeatKernel_pos hτ_h.1 _).le
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (fun y₀ _ ↦ hU_int y₀)
      refine hsum_le.trans ?_
      have hbox_bd (y₀ : Fin (n + 1) → ℝ) : ∫ y in U y₀, (H ∘ projPi) y ≤
          C_box * r * (τ_h / (2 * α)) ^ (-(1 / 2 : ℝ)) := by
        by_cases hy₀_far : δ < |v₀ (torusProj (toLp 2 y₀)) - q|
        · have hzero : EqOn (H ∘ projPi) 0 (U y₀) := fun y hy ↦ by
            have hosc := hv₀_osc hy; have hv_diff := hvs_δ (projPi y)
            have hgt : r < |v s (projPi y) - q| := by
              have h1 := abs_sub_le (v₀ (torusProj (toLp 2 y₀))) (v₀ (projPi y)) q
              have h2 := abs_sub_le (v₀ (projPi y)) (v s (projPi y)) q
              rw [abs_sub_comm (v₀ (torusProj (toLp 2 y₀))) (v₀ (projPi y))] at h1
              rw [abs_sub_comm (v₀ (projPi y)) (v s (projPi y))] at h2
              have hpeq : torusProj (toLp 2 y) = projPi y := rfl
              rw [hpeq] at hosc; linarith
            simp [H, show projPi y ∉ S from fun hmem ↦ not_lt_of_ge hmem hgt]
          rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) hzero]
          simp only [Pi.zero_apply, integral_zero]
          exact mul_nonneg (mul_nonneg hCbox_nn hr0)
            (rpow_nonneg (div_nonneg hτ_h.1.le (by positivity)) _)
        · push Not at hy₀_far
          obtain ⟨k, hk⟩ := hreg_bd (toLp 2 y₀) hy₀_far
          have hnorm1 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
          have hgrad_U : ∀ y ∈ U y₀, η / 2 ≤
              |fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ v s (torusProj z))
                (toLp 2 y) (EuclideanSpace.single k 1)| := fun y hy ↦ by
            have hd1 : |(fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) -
                fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y₀))
                (EuclideanSpace.single k 1)| ≤ η / 8 := by
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (by rw [hnorm1, mul_one]; exact (hD_osc hy).le)
            have hd2 : |(fderiv ℝ (fun z ↦ v s (torusProj z)) (toLp 2 y) -
                fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y))
                (EuclideanSpace.single k 1)| ≤ η / 8 := by
              rw [← Real.norm_eq_abs]
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (by rw [hnorm1, mul_one]; exact hvs_η (toLp 2 y))
            simp only [sub_apply] at hd1 hd2
            have htri1 := abs_sub_le
              (fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y₀) (EuclideanSpace.single k 1))
              (fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) (EuclideanSpace.single k 1)) 0
            have htri2 := abs_sub_le
              (fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) (EuclideanSpace.single k 1))
              (fderiv ℝ (fun z ↦ v s (torusProj z)) (toLp 2 y) (EuclideanSpace.single k 1)) 0
            simp only [sub_zero] at htri1 htri2
            rw [abs_sub_comm _ (fderiv ℝ (fun z ↦ v₀ (torusProj z)) (toLp 2 y) _)] at htri1
            rw [abs_sub_comm _ (fderiv ℝ (fun z ↦ v s (torusProj z)) (toLp 2 y) _)] at htri2
            linarith
          have hbox := setIntegral_box_torusHeatKernel_sublevel_le (τ := τ_h)
            (B_1D := B_1D * τ_h ^ (-(1 / 2 : ℝ))) (q := q) (r := r) (c := η / 2)
            hτ_h.1 (mul_nonneg hB_pos.le (rpow_nonneg hτ_h.1.le _)) hr0 (half_pos hη_pos)
            (fun z ↦ hB_1D hτ_h z) k (fun i ↦ by linarith) hvs_c1 hgrad_U x
          refine hbox.trans_eq ?_
          have hrpow : τ_h ^ (-(1 / 2 : ℝ)) =
              (2 * α) ^ (-(1 / 2 : ℝ)) * (τ_h / (2 * α)) ^ (-(1 / 2 : ℝ)) := by
            rw [div_rpow hτ_h.1.le (by positivity), ← mul_div_assoc,
              mul_div_cancel_left₀ _ (rpow_pos_of_pos (by positivity) _).ne']
          rw [hrpow]; simp only [C_box]; field_simp; ring
      exact (Finset.sum_le_sum fun y₀ _ ↦ hbox_bd y₀).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    refine ⟨fun s hs ↦ ?_, fun {s t r} hs0 hst htτ hr0 hrE x ↦ ?_⟩
    · have hv_zero_torus : volume {x : UnitAddTorus (Fin (n + 1)) | v s x = q} = 0 := by
        set τ_h : ℝ := min 1 (2 * α); have hτ_h_pos : 0 < τ_h := lt_min zero_lt_one (by positivity)
        have hint0 := hkey hs ⟨hτ_h_pos, min_le_right _ _⟩ le_rfl (by positivity) 0
        simp only [zero_sub, UnitAddTorus.torusHeatKernel_neg, mul_zero, zero_mul] at hint0
        set S₀ : Set (UnitAddTorus (Fin (n + 1))) := {z | v s z = q}
        have hvs_cont : Continuous (v s) :=
          (isOpenQuotientMap_torusProj (n + 1)).isQuotientMap.continuous_iff.2
            (hC₁ hτ1 hv hs).1.continuous
        have hS₀_meas : MeasurableSet S₀ := (isClosed_eq hvs_cont continuous_const).measurableSet
        rw [show {z : UnitAddTorus (Fin (n + 1)) | |v s z - q| ≤ 0} = S₀ by
          ext z; simp [S₀, sub_eq_zero]] at hint0
        have hf_nn : 0 ≤ fun z : UnitAddTorus (Fin (n + 1)) ↦
            UnitAddTorus.torusHeatKernel (n + 1) τ_h z * S₀.indicator 1 z := fun z ↦
          mul_nonneg (UnitAddTorus.torusHeatKernel_pos hτ_h_pos z).le
            (indicator_nonneg (fun _ _ ↦ zero_le_one) z)
        have hf_int : Integrable fun z : UnitAddTorus (Fin (n + 1)) ↦
            UnitAddTorus.torusHeatKernel (n + 1) τ_h z * S₀.indicator 1 z := by
          set K_c : C(UnitAddTorus (Fin (n + 1)), ℝ) :=
            ⟨UnitAddTorus.torusHeatKernel (n + 1) τ_h,
              UnitAddTorus.continuous_torusHeatKernel hτ_h_pos⟩
          exact integrable_torus_of_bounded
            (K_c.continuous.measurable.mul
              (measurable_const.indicator hS₀_meas)).aestronglyMeasurable
            (M := ‖K_c‖) fun z ↦ by
              rw [abs_mul, abs_of_pos (UnitAddTorus.torusHeatKernel_pos hτ_h_pos z)]
              have hi : |S₀.indicator (1 : UnitAddTorus (Fin (n + 1)) → ℝ) z| ≤ 1 := by
                by_cases h : z ∈ S₀ <;> simp [h]
              exact (mul_le_of_le_one_right (UnitAddTorus.torusHeatKernel_pos hτ_h_pos z).le
                hi).trans ((le_abs_self _).trans (K_c.norm_coe_le_norm z))
        have hae0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp
          (le_antisymm hint0 (integral_nonneg hf_nn))
        exact measure_mono_null (fun z (hz : z ∈ S₀) ↦ by
          change UnitAddTorus.torusHeatKernel (n + 1) τ_h z * S₀.indicator 1 z ≠ 0
          rw [indicator_of_mem hz, Pi.one_apply, mul_one]
          exact (UnitAddTorus.torusHeatKernel_pos hτ_h_pos z).ne') hae0
      exact ⟨hv_zero_torus, (quasiMeasurePreserving_torusProj (n + 1)).preimage_null hv_zero_torus⟩
    · have hτ_h : 2 * α * (t - s) ∈ Ioc 0 (2 * α) :=
        ⟨by positivity, mul_le_of_le_one_right (by positivity) (by linarith [htτ, hτ1.2])⟩
      have hk := hkey ⟨hs0, hst.le.trans htτ⟩ hτ_h hr0 hrE x
      rw [mul_div_cancel_left₀ (t - s) (by positivity)] at hk
      exact hk.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C_q]; linarith) hr0)
        (rpow_nonneg (sub_pos.mpr hst).le _))

end Papers.arxiv_2302_09866
