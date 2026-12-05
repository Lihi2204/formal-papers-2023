module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Ottolini, Stefan Steinerberger,
   "Concentration of hitting times in Erdős‐Rényi graphs", arXiv:2304.04289 (v2),
   https://arxiv.org/abs/2304.04289v2, DOI: https://doi.org/10.1002/jgt.23119. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Papers.arxiv_2304_04289.AprioriBounds

import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Central Limit Theorem for Hitting Times in Erdős–Rényi Graphs

This module formalizes Section 2.8 (and the general starting-distribution consequence announced in
Section 1.2) of Ottolini and Steinerberger (`arXiv:2304.04289v2`), proving the central limit
theorem for simple random walk hitting times in binomial Erdős–Rényi random graphs `G(Fin n, p)`
with fixed edge probability `0 < p < 1`:

1. **Vertex-degree Gaussian fluctuations**: via the exact marginal law `Bin(m - 1, p)` of
   `(G.neighborSet (v m)).ncard` and the Poisson–binomial CLT, both the `(m - 1) p`-standardized
   degree and `Z_m(G) = (m p - deg(v_m)) / √(m p (1 - p))` converge in distribution to
   `gaussianReal 0 1`.
2. **Edge-to-degree ratio CLT**: combining `Z_m(G) ⇒ N(0, 1)` with `O(n √(log n))` edge
   concentration and `deg(v_m) / (m p) → 1` on `IsWellConcentratedAt` yields
   `√(p / (m (1 - p))) * (2 |E| / deg(v_m) - m) ⇒ N(0, 1)`.
3. **Hitting-time CLTs and Kolmogorov–Smirnov convergence**: uniform `O(log m)` hitting-time
   concentration around `2 |E| / deg(v)` yields the CLT for arbitrary initial distributions `μ_m`
   with `μ_m(v_m) = 0`, stationary starts `srwStationaryDist G` (Löwe–Terveer), arbitrary `w_m ≠
   v_m`, fixed vertices `0, 1` on `Fin m.1` and `Fin (n + 2)`, and uniform CDF convergence
   including the parameter-free benchmark at `p = 1 / 2`.

## Main declarations

* `tendstoInDistribution_neighborSet_ncard_binomialRandom`,
  `tendstoInDistribution_neg_centered_neighborSet_ncard`:
  standardized and negatively `m p`-centered vertex-degree CLTs in `G(Fin m, p)`.
* `tendstoInDistribution_two_mul_edges_div_degree`:
  central limit theorem for `√(p / (m (1 - p))) * (2 |E| / deg(v_m) - m)` in `G(Fin m, p)`.
* `IsWellConcentratedAt.abs_measureHittingTime_sub_edges_div_le_log`,
  `IsWellConcentratedAt.abs_stationaryHittingTime_sub_edges_div_le_log`:
  deterministic `O(log n)` comparisons between `measureHittingTime G` and `2 |E| / deg(v)`.
* `tendstoInDistribution_measureHittingTime_binomialRandom`,
  `tendstoInDistribution_stationaryHittingTime_binomialRandom`:
  hitting-time CLTs from general starting distributions (`μ_m(v_m) = 0`) and `srwStationaryDist G`.
* `tendstoInDistribution_srwHittingTime_binomialRandom`,
  `tendstoInDistribution_srwHittingTime_zero_one_binomialRandom`,
  `tendstoInDistribution_srwHittingTime_fin_succ_succ`:
  point-to-point hitting-time CLTs along `{n : ℕ // 2 ≤ n}` and on `G(Fin (n + 2), p)` along `ℕ`.
* `tendsto_sSup_cdf_srwHittingTime_fin_succ_succ`,
  `tendsto_cdf_meanHittingTime_ennreal_fin_succ_succ`,
  `tendsto_sSup_cdf_srwHittingTime_half_benchmark`:
  uniform Kolmogorov–Smirnov and `ℝ≥0∞`-valued sublevel CDF convergence for `0 < p < 1` and at
  `p = 1 / 2`.

## Source correspondence

`main.tex` (`arXiv:2304.04289v2`):
* Section 1.2 (line 98) and Section 2.8 (lines 476–477, general starting distribution `μ` and
  stationary distribution `π`):
  `tendstoInDistribution_measureHittingTime_binomialRandom`,
  `tendstoInDistribution_stationaryHittingTime_binomialRandom`.
* Section 2.8 (lines 485–488, binomial degree central limit theorem for `Z_n`):
  `tendstoInDistribution_neighborSet_ncard_binomialRandom`,
  `tendstoInDistribution_neg_centered_neighborSet_ncard`.
* Section 2.8 (lines 489–502, Slutsky ratio expansion of `2 |E| / deg(v)`):
  `tendstoInDistribution_two_mul_edges_div_degree`.
* Section 2.8 (lines 478–483, hitting-time central limit theorem for `H_{12}` and `H_{wv}`):
  `tendstoInDistribution_srwHittingTime_binomialRandom`,
  `tendstoInDistribution_srwHittingTime_zero_one_binomialRandom`,
  `tendstoInDistribution_srwHittingTime_fin_succ_succ`,
  `tendsto_sSup_cdf_srwHittingTime_fin_succ_succ`,
  `tendsto_cdf_meanHittingTime_ennreal_fin_succ_succ`,
  `tendsto_sSup_cdf_srwHittingTime_half_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04289

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 0. Cofinal Index Maps, Scalar Asymptotics, and High-Probability Slutsky Helpers -/

section Helpers

private lemma measurable_simpleGraph_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) : Measurable f := by
  classical
  have : DiscreteMeasurableSpace (SimpleGraph (Fin n)) := inferInstance
  exact Measurable.of_discrete

private lemma aemeasurable_simpleGraph_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    (f : SimpleGraph (Fin n) → α) (μ : Measure (SimpleGraph (Fin n))) :
    AEMeasurable f μ :=
  (measurable_simpleGraph_fin f).aemeasurable

private lemma tendsto_subtype_val_atTop :
    Tendsto (Subtype.val : {n : ℕ // 2 ≤ n} → ℕ) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 2, le_max_right b 2⟩, fun _ hm ↦ (le_max_left b 2).trans hm⟩

private lemma tendsto_subtype_pred_atTop :
    Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ m.1 - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨b + 2, by omega⟩, fun m hm ↦ by have : b + 2 ≤ m.1 := hm; omega⟩

private lemma tendsto_fin_succ_succ_atTop :
    Tendsto (fun n : ℕ ↦ (⟨n + 2, by omega⟩ : {m : ℕ // 2 ≤ m})) atTop atTop :=
  tendsto_atTop_atTop.mpr fun m ↦ ⟨m.1 - 2, fun n hn ↦ show m.1 ≤ n + 2 by omega⟩

private lemma tendsto_sqrt_log_div_sqrt_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by simp
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlog_div
  refine hsqrt.congr' ((eventually_ge_atTop 1).mono fun n hn ↦
    Real.sqrt_div (Real.log_nonneg (by exact_mod_cast hn)) (n : ℝ))

private lemma tendsto_log_div_sqrt_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hsqrt_top : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun n : ℕ ↦ Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hsqrt_top).congr
      fun _ ↦ by simp
  have htwo : Tendsto (fun n : ℕ ↦ 2 * (Real.log (Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ)))
      atTop (nhds 0) := by simpa using hhalf.const_mul (2 : ℝ)
  exact htwo.congr fun n ↦ by rw [Real.log_sqrt (Nat.cast_nonneg n)]; ring

private lemma tendsto_inv_sqrt_nat_atTop :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_three_mul_sqrt_mul_log_le_nat {p : ℝ} (hp0 : 0 < p) :
    ∀ᶠ n : ℕ in atTop, 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2 := by
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) < p ^ 2 / 6 :=
    (tendsto_order.mp tendsto_sqrt_log_div_sqrt_nat_atTop).2 _ (by positivity)
  filter_upwards [eventually_ge_atTop 3, hsmall] with n hn hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hmul : Real.sqrt (Real.log (n : ℝ)) < (p ^ 2 / 6) * Real.sqrt (n : ℝ) :=
    (div_lt_iff₀ hsqrt_pos).mp hlt
  rw [Real.sqrt_mul hn_pos.le]
  calc 3 * (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
      ≤ 3 * (Real.sqrt (n : ℝ) * ((p ^ 2 / 6) * Real.sqrt (n : ℝ))) := by
        nlinarith [hsqrt_pos.le, hmul.le]
    _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * p ^ 2 / 2 := by ring
    _ = (n : ℝ) * p ^ 2 / 2 := by rw [Real.mul_self_sqrt hn_pos.le]

private lemma sqrt_div_eq_div_sqrt_mul {m p : ℝ} (hm : 0 < m) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.sqrt (p / (m * (1 - p))) = p / Real.sqrt (m * p * (1 - p)) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hlhs : 0 ≤ Real.sqrt (p / (m * (1 - p))) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ p / Real.sqrt (m * p * (1 - p)) := by positivity
  have hsq : Real.sqrt (p / (m * (1 - p))) ^ 2 = (p / Real.sqrt (m * p * (1 - p))) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hm.ne', hp0.ne', hq.ne']
  have hprod : (Real.sqrt (p / (m * (1 - p))) - p / Real.sqrt (m * p * (1 - p))) *
      (Real.sqrt (p / (m * (1 - p))) + p / Real.sqrt (m * p * (1 - p))) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hsub | hadd <;> linarith

private lemma tendsto_measureReal_abs_ge_zero_on_event {p : unitInterval}
    {E : (m : {n : ℕ // 2 ≤ n}) → Set (SimpleGraph (Fin m.1))}
    {f : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ} {b : {n : ℕ // 2 ≤ n} → ℝ}
    (hE : Tendsto (fun m ↦ (G(Fin m.1, p)).real (E m)) atTop (nhds 1))
    (hb : Tendsto b atTop (nhds 0)) (hf : ∀ᶠ m in atTop, ∀ G ∈ E m, |f m G| ≤ b m)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m ↦ (G(Fin m.1, p)).real {G | ε ≤ |f m G|}) atTop (nhds 0) := by
  have hEc : Tendsto (fun m ↦ (G(Fin m.1, p)).real (E m)ᶜ) atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hE; rw [sub_self] at hsub
    exact hsub.congr fun m ↦ (probReal_compl_eq_one_sub (Set.toFinite (E m)).measurableSet).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEc
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hf, (tendsto_order.mp hb).2 ε hε] with m hm hbm
  exact measureReal_mono (fun G hG hGE ↦ not_lt_of_ge hG ((hm G hGE).trans_lt hbm))
    (measure_ne_top _ _)

private lemma tendstoInDistribution_of_eventually_abs_sub_le_on_event {p : unitInterval}
    {X Y : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ}
    {E : (m : {n : ℕ // 2 ≤ n}) → Set (SimpleGraph (Fin m.1))} {b : {n : ℕ // 2 ≤ n} → ℝ}
    (hX : TendstoInDistribution X atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1))
    (hE : Tendsto (fun m ↦ (G(Fin m.1, p)).real (E m)) atTop (nhds 1))
    (hb : Tendsto b atTop (nhds 0)) (hXY : ∀ᶠ m in atTop, ∀ G ∈ E m, |Y m G - X m G| ≤ b m) :
    TendstoInDistribution Y atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) :=
  MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hX
    (fun m ↦ aemeasurable_simpleGraph_fin (Y m) _) fun _ hε ↦ by
      simpa only [Real.dist_eq] using tendsto_measureReal_abs_ge_zero_on_event hE hb hXY hε

end Helpers

/-! ### 1. Standardized Vertex-Degree Central Limit Theorems in `G(Fin m, p)` -/

section DegreeCLT

/-- **Standardized vertex-degree central limit theorem in `G(Fin m, p)`**: for fixed
`p : unitInterval` with `0 < (p : ℝ)` and `(p : ℝ) < 1` and any vertex choice
`v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1`, the standardized neighbor count
`((G.neighborSet (v m)).ncard - (m - 1) p) / √((m - 1) p (1 - p))` under `G(Fin m.1, p)` converges
in distribution to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_neighborSet_ncard_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        (((G.neighborSet (v m)).ncard : ℝ) - ((m.1 : ℝ) - 1) * (p : ℝ)) /
          Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ))))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hv_var : Tendsto (fun n : ℕ ↦ ∑ _i : Fin n, (p : ℝ) * (1 - (p : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((p : ℝ) * (1 - (p : ℝ)))) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
    exact hlin.congr fun n ↦ by simp [Finset.sum_const, nsmul_eq_mul]
  have hpb := ProbabilityTheory.tendstoInDistribution_poissonBinomialMeasure_of_tendsto_variance
    (m := fun n : ℕ ↦ n) (p := fun (n : ℕ) (_ : Fin n) ↦ p) hv_var
  have hmap_eq (m : {n : ℕ // 2 ≤ n}) :
      (TauCeti.Probability.poissonBinomialMeasure (fun _ : Fin (m.1 - 1) ↦ p)).map
          (fun k : ℕ ↦ ((k : ℝ) - ∑ _i : Fin (m.1 - 1), (p : ℝ)) /
            Real.sqrt (∑ _i : Fin (m.1 - 1), (p : ℝ) * (1 - (p : ℝ)))) =
        (G(Fin m.1, p)).map (fun G : SimpleGraph (Fin m.1) ↦
          (((G.neighborSet (v m)).ncard : ℝ) - ((m.1 : ℝ) - 1) * (p : ℝ)) /
            Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)))) := by
    have hlaw := hasLaw_neighborSet_ncard_binomialRandom (v m) p
    rw [Fintype.card_fin] at hlaw
    let f_m : ℕ → ℝ := fun k ↦
      ((k : ℝ) - ((m.1 : ℝ) - 1) * (p : ℝ)) /
        Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)))
    have hmap_deg :
        (G(Fin m.1, p)).map (fun G : SimpleGraph (Fin m.1) ↦ f_m (G.neighborSet (v m)).ncard) =
          (Bin(m.1 - 1, p)).map f_m := by
      rw [← hlaw.map_eq, Measure.map_map Measurable.of_discrete (measurable_simpleGraph_fin _)]
      rfl
    rw [TauCeti.Probability.poissonBinomialMeasure_const p, Fintype.card_fin, hmap_deg]
    congr 1
    ext k
    have hm1 : ((m.1 - 1 : ℕ) : ℝ) = (m.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m.1), Nat.cast_one]
    dsimp only [f_m]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1, mul_assoc]
  refine ⟨fun m ↦ aemeasurable_simpleGraph_fin _ _, aemeasurable_id, ?_⟩
  refine (hpb.tendsto.comp tendsto_subtype_pred_atTop).congr fun m ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.coe_mk]
  exact hmap_eq m

/-- **Negatively centered `m * p` degree central limit theorem**: for fixed `0 < (p : ℝ)` and
`(p : ℝ) < 1` and any vertex choice `v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1`, the random variable
`Z_m(G) = (m * p - deg(v m)) / √(m * p * (1 - p))` under `G(Fin m.1, p)` converges in distribution
to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_neg_centered_neighborSet_ncard {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        ((m.1 : ℝ) * (p : ℝ) - ((G.neighborSet (v m)).ncard : ℝ)) /
          Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hW := tendstoInDistribution_neighborSet_ncard_binomialRandom hp0 hp1 v
  have hW_neg_raw := hW.continuous_comp continuous_neg
  have hneg_law : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (-1)
    have hv : NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg (-1)) * 1 = 1 := by ext; norm_num
    rw [mul_zero, hv] at h
    simpa only [neg_one_mul, id_eq] using h.map_eq
  have hW_neg : TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        -((((G.neighborSet (v m)).ncard : ℝ) - ((m.1 : ℝ) - 1) * (p : ℝ)) /
          Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)))))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
    refine ⟨hW_neg_raw.forall_aemeasurable, aemeasurable_id, ?_⟩
    have hlim_eq :
        (⟨(gaussianReal 0 1).map ((fun x : ℝ ↦ -x) ∘ id), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨(gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (by simpa [Function.comp_def, Measure.map_id] using
        hneg_law)
    exact hlim_eq ▸ hW_neg_raw.tendsto
  let a : {n : ℕ // 2 ≤ n} → ℝ := fun m ↦ Real.sqrt (((m.1 : ℝ) - 1) / (m.1 : ℝ))
  let b : {n : ℕ // 2 ≤ n} → ℝ :=
    fun m ↦ (p : ℝ) / Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have ha_lim : Tendsto a atTop (nhds 1) := by
    have hrat : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ ((m.1 : ℝ) - 1) / (m.1 : ℝ))
        atTop (nhds 1) := by
      have hinv : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ (m.1 : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_subtype_val_atTop)
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr fun m ↦ ?_
      have hm_ne : (m.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm_ne]
    simpa only [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.tendsto 1).comp hrat
  have hb_lim : Tendsto b atTop (nhds 0) := by
    have hden_top : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦
        Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      have hlin : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦
          (m.1 : ℝ) * ((p : ℝ) * (1 - (p : ℝ)))) atTop atTop :=
        Tendsto.atTop_mul_const (by positivity)
          (tendsto_natCast_atTop_atTop.comp tendsto_subtype_val_atTop)
      exact hlin.congr fun m ↦ by ring
    simpa [b, div_eq_mul_inv] using
      (tendsto_const_nhds (x := (p : ℝ))).mul (tendsto_inv_atTop_zero.comp hden_top)
  have hab_lim : Tendsto (fun m ↦ (a m, b m)) atTop (nhds ((1 : ℝ), (0 : ℝ))) :=
    ha_lim.prodMk_nhds hb_lim
  have h_affine := hW_neg.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun m (_ : SimpleGraph (Fin m.1)) ↦ (a m, b m)) (c := ((1 : ℝ), (0 : ℝ)))
    (g := fun q : ℝ × (ℝ × ℝ) ↦ q.2.1 * q.1 + q.2.2)
    ((continuous_fst.comp continuous_snd).mul continuous_fst |>.add
      (continuous_snd.comp continuous_snd))
    (fun _ ↦ aemeasurable_const)
    (fun ε hε ↦ tendsto_const_nhds.congr' <|
      (hab_lim.eventually (Metric.ball_mem_nhds (1, 0) hε)).mono fun m hm ↦ by
        dsimp only
        rw [Set.eq_empty_of_forall_notMem
          (s := {G : SimpleGraph (Fin m.1) | ε ≤ Dist.dist (a m, b m) ((1 : ℝ), (0 : ℝ))})
          fun _ hge ↦ not_lt_of_ge hge hm, measureReal_empty])
  have h_eq : ∀ (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)),
      a m * -((((G.neighborSet (v m)).ncard : ℝ) - ((m.1 : ℝ) - 1) * (p : ℝ)) /
          Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ)))) + b m =
        ((m.1 : ℝ) * (p : ℝ) - ((G.neighborSet (v m)).ncard : ℝ)) /
          Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := fun m G ↦ by
    have hm2 : (2 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast m.2
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m.1 : ℝ) - 1 := by linarith
    have ha_pos : 0 < a m := Real.sqrt_pos.mpr (by positivity)
    have hR_pos : 0 < Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsqrt_split : Real.sqrt (((m.1 : ℝ) - 1) * (p : ℝ) * (1 - (p : ℝ))) =
        a m * Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
      dsimp only [a]; rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hm_pos.ne']
    dsimp only [b]; rw [hsqrt_split]; field_simp [ha_pos.ne', hR_pos.ne']; ring
  simpa only [one_mul, add_zero, h_eq] using h_affine

end DegreeCLT

/-! ### 2. Edge-to-Degree Ratio Central Limit Theorem -/

section EdgeDegreeRatioCLT

/-- **Edge-to-degree ratio central limit theorem in `G(Fin m, p)`**: for fixed `0 < (p : ℝ)` and
`(p : ℝ) < 1` and any vertex choice `v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1`, the rescaled ratio
`√(p / (m * (1 - p))) * (2 * |E| / deg(v m) - m)` under `G(Fin m.1, p)` converges in distribution
to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_two_mul_edges_div_degree {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet (v m)).ncard : ℝ) - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  obtain ⟨c_mix, _, hE_nat⟩ := exists_const_tendsto_binomialRandom_isWellConcentratedAt hp0 hp1
  let E : (m : {n : ℕ // 2 ≤ n}) → Set (SimpleGraph (Fin m.1)) :=
    fun m ↦ {G | IsWellConcentratedAt G (p : ℝ) c_mix}
  have hE : Tendsto (fun m ↦ (G(Fin m.1, p)).real (E m)) atTop (nhds 1) :=
    hE_nat.comp tendsto_subtype_val_atTop
  let Z : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ := fun m G ↦
    ((m.1 : ℝ) * (p : ℝ) - ((G.neighborSet (v m)).ncard : ℝ)) /
      Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  let err : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ := fun m G ↦
    (2 * (G.edgeSet.ncard : ℝ) - (m.1 : ℝ) ^ 2 * (p : ℝ)) /
      ((m.1 : ℝ) * Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
  let num : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ := fun m G ↦ Z m G + err m G
  let s : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ := fun m G ↦
    ((G.neighborSet (v m)).ncard : ℝ) / ((m.1 : ℝ) * (p : ℝ))
  have hZ := tendstoInDistribution_neg_centered_neighborSet_ncard hp0 hp1 v
  let σ₀ : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr (by positivity)
  have h_sqrt_log_m : Tendsto
      (fun m : {n : ℕ // 2 ≤ n} ↦ Real.sqrt (Real.log (m.1 : ℝ)) / Real.sqrt (m.1 : ℝ))
      atTop (nhds 0) :=
    tendsto_sqrt_log_div_sqrt_nat_atTop.comp tendsto_subtype_val_atTop
  have hnum_clt : TendstoInDistribution num atTop (id : ℝ → ℝ)
      (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
    refine tendstoInDistribution_of_eventually_abs_sub_le_on_event hZ hE
      (b := fun m ↦ (4 / σ₀) * (Real.sqrt (Real.log (m.1 : ℝ)) / Real.sqrt (m.1 : ℝ)))
      (by simpa using h_sqrt_log_m.const_mul (4 / σ₀)) ?_
    refine Eventually.of_forall fun m G hG ↦ ?_
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_m_pos : 0 < Real.sqrt (m.1 : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hsplit : Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = Real.sqrt (m.1 : ℝ) * σ₀ := by
      dsimp only [σ₀]; rw [mul_assoc, Real.sqrt_mul hm_pos.le]
    dsimp only [num, err]
    rw [add_sub_cancel_left, abs_div, abs_of_pos (mul_pos hm_pos (by rw [hsplit]; positivity)),
      hsplit]
    calc |2 * (G.edgeSet.ncard : ℝ) - (m.1 : ℝ) ^ 2 * (p : ℝ)| /
            ((m.1 : ℝ) * (Real.sqrt (m.1 : ℝ) * σ₀))
        ≤ (4 * (m.1 : ℝ) * Real.sqrt (Real.log (m.1 : ℝ))) /
            ((m.1 : ℝ) * (Real.sqrt (m.1 : ℝ) * σ₀)) :=
          div_le_div_of_nonneg_right hG.abs_two_mul_ncard_edgeSet_sub_le (by positivity)
      _ = (4 / σ₀) * (Real.sqrt (Real.log (m.1 : ℝ)) / Real.sqrt (m.1 : ℝ)) := by
          field_simp [hm_pos.ne', hsqrt_m_pos.ne', hσ₀_pos.ne']
  have hs_tail : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ (G(Fin m.1, p)).real {G | ε ≤ |s m G - 1|}) atTop (nhds 0) := by
    intro ε hε
    refine tendsto_measureReal_abs_ge_zero_on_event hE
      (b := fun m ↦ (3 / (p : ℝ)) * (Real.sqrt (Real.log (m.1 : ℝ)) / Real.sqrt (m.1 : ℝ)))
      (by simpa using h_sqrt_log_m.const_mul (3 / (p : ℝ))) ?_ hε
    refine Eventually.of_forall fun m G hG ↦ ?_
    have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_m_pos : 0 < Real.sqrt (m.1 : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hdiff : s m G - 1 =
        (((G.neighborSet (v m)).ncard : ℝ) - (m.1 : ℝ) * (p : ℝ)) / ((m.1 : ℝ) * (p : ℝ)) := by
      dsimp only [s]; field_simp [hm_pos.ne', hp0.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hm_pos hp0)]
    calc |((G.neighborSet (v m)).ncard : ℝ) - (m.1 : ℝ) * (p : ℝ)| / ((m.1 : ℝ) * (p : ℝ))
        ≤ (3 * Real.sqrt ((m.1 : ℝ) * Real.log (m.1 : ℝ))) / ((m.1 : ℝ) * (p : ℝ)) :=
          div_le_div_of_nonneg_right (hG.abs_ncard_neighborSet_sub_le (v m)) (by positivity)
      _ = (3 / (p : ℝ)) * (Real.sqrt (Real.log (m.1 : ℝ)) / Real.sqrt (m.1 : ℝ)) := by
          rw [Real.sqrt_mul hm_pos.le]
          field_simp [hm_pos.ne', hp0.ne', hsqrt_m_pos.ne']
          rw [Real.sq_sqrt hm_pos.le]; ring
  have hratio_clt : TendstoInDistribution (fun m G ↦ num m G / s m G) atTop (id : ℝ → ℝ)
      (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
    simpa only [div_one] using hnum_clt.div_of_tendsto_measure_abs_sub_ge one_ne_zero
      (fun m ↦ aemeasurable_simpleGraph_fin (s m) _) hs_tail
  refine tendstoInDistribution_of_eventually_abs_sub_le_on_event hratio_clt hE
    (b := fun _ ↦ (0 : ℝ)) tendsto_const_nhds ?_
  filter_upwards [tendsto_subtype_val_atTop.eventually (eventually_ge_atTop 3),
    tendsto_subtype_val_atTop.eventually (eventually_three_mul_sqrt_mul_log_le_nat hp0)]
    with m _ hrad G hG
  have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdeg_pos : 0 < ((G.neighborSet (v m)).ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) (hG.ncard_neighborSet_ge hp0 p.2.2 hrad (v m))
  have hR_pos : 0 < Real.sqrt ((m.1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hid : Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
        (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet (v m)).ncard : ℝ) - (m.1 : ℝ)) =
      num m G / s m G := by
    rw [sqrt_div_eq_div_sqrt_mul hm_pos hp0 hp1]; dsimp only [num, Z, err, s]
    field_simp [hm_pos.ne', hp0.ne', hdeg_pos.ne', hR_pos.ne']; ring
  rw [hid, sub_self, abs_zero]

end EdgeDegreeRatioCLT

/-! ### 3. Hitting-Time Central Limit Theorems and Uniform CDF Convergence -/

section HittingTimeCLT

/-- Deterministic `O(log n)` comparison between `measureHittingTime G μ v` and `2 * |E| / deg(v)`
on a well-concentrated graph for any probability weight vector `μ` with `μ v = 0`. -/
theorem IsWellConcentratedAt.abs_measureHittingTime_sub_edges_div_le_log
    {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2)
    {μ : Fin n → ℝ} {v : Fin n}
    (hμ_nn : ∀ u, 0 ≤ μ u) (hμ_sum : ∑ u : Fin n, μ u = 1) (hμ_v : μ v = 0) :
    |measureHittingTime G μ v -
        2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)| ≤
      (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 := by
  let R : ℝ := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)
  have hdiff : (measureHittingTime G) μ v - R =
      ∑ u : Fin n, μ u * (srwHittingTime G u v - R) := by
    rw [measureHittingTime_def G]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum, one_mul]
  rw [hdiff]
  calc |∑ u : Fin n, μ u * (srwHittingTime G u v - R)|
      ≤ ∑ u : Fin n, |μ u * (srwHittingTime G u v - R)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : Fin n, μ u * |srwHittingTime G u v - R| :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg (hμ_nn u)]
    _ ≤ ∑ u : Fin n, μ u * ((140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        by_cases huv : u = v
        · subst huv; rw [hμ_v, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (hμ_nn u)
          have hlog := hG.abs_srwHittingTime_sub_two_mul_edges_div_le_log hn hp0 hp1 hrad huv
          have hsplit : (srwHittingTime G) u v - R =
              (srwHittingTime G u v - (R - 1)) - 1 := by ring
          rw [hsplit]
          exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add hlog le_rfl)
    _ = (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 := by
        rw [← Finset.sum_mul, hμ_sum, one_mul]

/-- Deterministic `O(log n)` comparison between the stationary-started hitting time
`measureHittingTime G (srwStationaryDist G) v` and `2 * |E| / deg(v)` on a
well-concentrated graph. -/
theorem IsWellConcentratedAt.abs_stationaryHittingTime_sub_edges_div_le_log
    {n : ℕ} {G : SimpleGraph (Fin n)} {p c_mix : ℝ}
    (hG : (IsWellConcentratedAt G) p c_mix) (hn : 3 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hrad : 3 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p ^ 2 / 2) (v : Fin n) :
    |measureHittingTime G (srwStationaryDist G) v -
        2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)| ≤
      (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2E_ge := hG.two_mul_ncard_edgeSet_ge hn hp0 hp1 hrad
  have h2E_pos : 0 < 2 * (G.edgeSet.ncard : ℝ) := lt_of_lt_of_le (by positivity) h2E_ge
  have hedge_ge1 : 1 ≤ G.edgeSet.ncard := by
    have : 0 < G.edgeSet.ncard := by exact_mod_cast (by linarith : (0 : ℝ) < (G.edgeSet.ncard : ℝ))
    omega
  have hdeg_pos : 0 < ((G.neighborSet v).ncard : ℝ) :=
    lt_of_lt_of_le (by positivity) (hG.ncard_neighborSet_ge hp0 hp1 hrad v)
  let R : ℝ := 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)
  have hπ_sum : ∑ u : Fin n, srwStationaryDist G u = 1 := sum_srwStationaryDist hedge_ge1
  have hdiff : (measureHittingTime G) (srwStationaryDist G) v - R =
      srwStationaryDist G v * (-R) +
        ∑ u ∈ Finset.univ.erase v, srwStationaryDist G u * (srwHittingTime G u v - R) := by
    have hall : (measureHittingTime G) (srwStationaryDist G) v - R =
        ∑ u : Fin n, srwStationaryDist G u * (srwHittingTime G u v - R) := by
      rw [measureHittingTime_def G]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ_sum, one_mul]
    rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), srwHittingTime_self G v, zero_sub]
  have hterm_v : |srwStationaryDist G v * (-R)| = 1 := by
    dsimp only [R]; rw [srwStationaryDist_def G]
    have hprod : ((G.neighborSet v).ncard : ℝ) / (2 * (G.edgeSet.ncard : ℝ)) *
        -(2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet v).ncard : ℝ)) = -1 := by
      field_simp [h2E_pos.ne', hdeg_pos.ne']
    rw [hprod, abs_neg, abs_one]
  have hterm_rest :
      |∑ u ∈ Finset.univ.erase v, srwStationaryDist G u * (srwHittingTime G u v - R)| ≤
        (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 := by
    have hC_nn : 0 ≤ (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 := by
      by_cases hneg : (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 < 0
      · let u0 : Fin n := ⟨0, by omega⟩
        let u1 : Fin n := ⟨1, by omega⟩
        obtain ⟨w, hwv⟩ : ∃ w : Fin n, w ≠ v :=
          if h0 : u0 = v then
            ⟨u1, fun h1 ↦ by have h01 : u0 = u1 := h0.trans h1.symm; simp [u0, u1] at h01⟩
          else ⟨u0, h0⟩
        linarith [hG.abs_srwHittingTime_sub_two_mul_edges_div_le_log hn hp0 hp1 hrad hwv,
          abs_nonneg (srwHittingTime G w v - (R - 1))]
      · exact not_lt.mp hneg
    calc _ ≤ ∑ u ∈ Finset.univ.erase v, |srwStationaryDist G u * (srwHittingTime G u v - R)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ Finset.univ.erase v, srwStationaryDist G u * |srwHittingTime G u v - R| :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [abs_mul, abs_of_nonneg (srwStationaryDist_nonneg G u)]
      _ ≤ ∑ u ∈ Finset.univ.erase v,
            srwStationaryDist G u * ((140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1) := by
          refine Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left ?_
            (srwStationaryDist_nonneg G u)
          have hlog := hG.abs_srwHittingTime_sub_two_mul_edges_div_le_log hn hp0 hp1 hrad
            (Finset.ne_of_mem_erase hu)
          rw [show (srwHittingTime G) u v - R = (srwHittingTime G u v - (R - 1)) - 1 by ring]
          exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add hlog le_rfl)
      _ ≤ ∑ u : Fin n,
            srwStationaryDist G u * ((140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1) :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ mul_nonneg (srwStationaryDist_nonneg G u) hC_nn
      _ = (140 / p + 32 * c_mix) * Real.log (n : ℝ) + 1 := by rw [← Finset.sum_mul, hπ_sum, one_mul]
  rw [hdiff]
  exact ((abs_add_le _ _).trans (add_le_add hterm_v.le hterm_rest)).trans_eq (by ring)

private lemma tendsto_scaled_log_bound_zero (p A B : ℝ) :
    Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦
      Real.sqrt (p / (1 - p)) * ((A * Real.log (m.1 : ℝ) + B) / Real.sqrt (m.1 : ℝ)))
      atTop (nhds 0) := by
  have hlog_m : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ Real.log (m.1 : ℝ) / Real.sqrt (m.1 : ℝ))
      atTop (nhds 0) := tendsto_log_div_sqrt_nat_atTop.comp tendsto_subtype_val_atTop
  have hinv_m : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ (Real.sqrt (m.1 : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_sqrt_nat_atTop.comp tendsto_subtype_val_atTop
  have hinner : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦
      A * (Real.log (m.1 : ℝ) / Real.sqrt (m.1 : ℝ)) + B * (Real.sqrt (m.1 : ℝ))⁻¹)
      atTop (nhds 0) := by simpa using (hlog_m.const_mul A).add (hinv_m.const_mul B)
  have hmul : Tendsto (fun m : {n : ℕ // 2 ≤ n} ↦ Real.sqrt (p / (1 - p)) *
      (A * (Real.log (m.1 : ℝ) / Real.sqrt (m.1 : ℝ)) + B * (Real.sqrt (m.1 : ℝ))⁻¹))
      atTop (nhds 0) := by simpa using hinner.const_mul (Real.sqrt (p / (1 - p)))
  exact hmul.congr fun m ↦ by ring

private lemma tendstoInDistribution_of_abs_sub_edges_div_le_log {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1)
    (T : (m : {n : ℕ // 2 ≤ n}) → SimpleGraph (Fin m.1) → ℝ) (B : ℝ)
    (hT : ∀ (c_mix : ℝ) (m : {n : ℕ // 2 ≤ n}), 3 ≤ m.1 →
      3 * Real.sqrt ((m.1 : ℝ) * Real.log (m.1 : ℝ)) ≤ (m.1 : ℝ) * (p : ℝ) ^ 2 / 2 →
      ∀ G : SimpleGraph (Fin m.1), IsWellConcentratedAt G (p : ℝ) c_mix →
        |T m G - 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet (v m)).ncard : ℝ)| ≤
          (140 / (p : ℝ) + 32 * c_mix) * Real.log (m.1 : ℝ) + B) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) * (T m G - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  obtain ⟨c_mix, _, hE_nat⟩ := exists_const_tendsto_binomialRandom_isWellConcentratedAt hp0 hp1
  let E : (m : {n : ℕ // 2 ≤ n}) → Set (SimpleGraph (Fin m.1)) :=
    fun m ↦ {G | IsWellConcentratedAt G (p : ℝ) c_mix}
  have hE : Tendsto (fun m ↦ (G(Fin m.1, p)).real (E m)) atTop (nhds 1) :=
    hE_nat.comp tendsto_subtype_val_atTop
  refine tendstoInDistribution_of_eventually_abs_sub_le_on_event
    (tendstoInDistribution_two_mul_edges_div_degree hp0 hp1 v) hE
    (b := fun m ↦ Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) *
      (((140 / (p : ℝ) + 32 * c_mix) * Real.log (m.1 : ℝ) + B) / Real.sqrt (m.1 : ℝ)))
    (tendsto_scaled_log_bound_zero (p : ℝ) (140 / (p : ℝ) + 32 * c_mix) B) ?_
  filter_upwards [tendsto_subtype_val_atTop.eventually (eventually_ge_atTop 3),
    tendsto_subtype_val_atTop.eventually (eventually_three_mul_sqrt_mul_log_le_nat hp0)]
    with m hm3 hrad G hG
  have hm_pos : (0 : ℝ) < (m.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale : Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) =
      Real.sqrt ((p : ℝ) / (1 - (p : ℝ))) / Real.sqrt (m.1 : ℝ) := by
    rw [show (p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ))) = ((p : ℝ) / (1 - (p : ℝ))) / (m.1 : ℝ) by
      field_simp [hm_pos.ne', hq.ne'], Real.sqrt_div (by positivity)]
  have hsub : Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) * (T m G - (m.1 : ℝ)) -
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet (v m)).ncard : ℝ) - (m.1 : ℝ)) =
      Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
        (T m G - 2 * (G.edgeSet.ncard : ℝ) / ((G.neighborSet (v m)).ncard : ℝ)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hscale, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hT c_mix m hm3 hrad G hG) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **Central limit theorem for hitting times from general starting distributions**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, any target vertex family `v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1`,
and any starting probability distributions `μ : (m : {n : ℕ // 2 ≤ n}) → Fin m.1 → ℝ` assigning
mass `0` to `v m`, the rescaled expected hitting time
`√(p / (m * (1 - p))) * (measureHittingTime G (μ m) (v m) - m)` under `G(Fin m.1, p)` converges in
distribution to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_measureHittingTime_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1)
    (μ : (m : {n : ℕ // 2 ≤ n}) → Fin m.1 → ℝ) (hμ_nn : ∀ m u, 0 ≤ μ m u)
    (hμ_sum : ∀ m, ∑ u : Fin m.1, μ m u = 1) (hμ_v : ∀ m, μ m (v m) = 0) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (measureHittingTime G (μ m) (v m) - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) :=
  tendstoInDistribution_of_abs_sub_edges_div_le_log hp0 hp1 v
    (fun m G ↦ measureHittingTime G (μ m) (v m)) 1 fun _ m hm3 hrad _ hG ↦
      hG.abs_measureHittingTime_sub_edges_div_le_log hm3 hp0 p.2.2 hrad
        (hμ_nn m) (hμ_sum m) (hμ_v m)

/-- **Stationary-started hitting-time central limit theorem (Löwe–Terveer)**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1` and any target vertex family `v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1`,
the rescaled stationary-started hitting time
`√(p / (m * (1 - p))) * (measureHittingTime G (srwStationaryDist G) (v m) - m)`
under `G(Fin m.1, p)`
converges in distribution to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_stationaryHittingTime_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (measureHittingTime G (srwStationaryDist G) (v m) - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) :=
  tendstoInDistribution_of_abs_sub_edges_div_le_log hp0 hp1 v
    (fun m G ↦ measureHittingTime G (srwStationaryDist G) (v m)) 2 fun _ m hm3 hrad _ hG ↦
      hG.abs_stationaryHittingTime_sub_edges_div_le_log hm3 hp0 p.2.2 hrad (v m)

/-- **Point-to-point hitting-time central limit theorem for arbitrary distinct vertices**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1` and any distinct vertex families
`w v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1` (`w m ≠ v m`), the rescaled hitting time
`√(p / (m * (1 - p))) * (srwHittingTime G (w m) (v m) - m)` under `G(Fin m.1, p)` converges in
distribution to `gaussianReal 0 1` along `atTop`. -/
theorem tendstoInDistribution_srwHittingTime_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (w v : (m : {n : ℕ // 2 ≤ n}) → Fin m.1)
    (hwv : ∀ m, w m ≠ v m) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (srwHittingTime G (w m) (v m) - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) := by
  have hclt := tendstoInDistribution_measureHittingTime_binomialRandom hp0 hp1 v
    (fun m ↦ Pi.single (w m) (1 : ℝ))
    (fun m u ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num)
    (fun m ↦ by
      rw [Finset.sum_eq_single (w m) (fun u _ hu ↦ Pi.single_eq_of_ne hu 1)
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same])
    (fun m ↦ Pi.single_eq_of_ne (hwv m).symm 1)
  simpa only [measureHittingTime_single] using hclt

/-- **Fixed-vertex hitting-time central limit theorem along `{n : ℕ // 2 ≤ n}`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, the rescaled hitting time from vertex `0` to vertex `1` in
`G(Fin m.1, p)` converges in distribution to `gaussianReal 0 1` as `m → ∞`. -/
theorem tendstoInDistribution_srwHittingTime_zero_one_binomialRandom {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    TendstoInDistribution
      (fun (m : {n : ℕ // 2 ≤ n}) (G : SimpleGraph (Fin m.1)) ↦
        Real.sqrt ((p : ℝ) / ((m.1 : ℝ) * (1 - (p : ℝ)))) *
          (srwHittingTime G ⟨0, Nat.zero_lt_of_lt m.2⟩ ⟨1, m.2⟩ - (m.1 : ℝ)))
      atTop (id : ℝ → ℝ) (fun m ↦ G(Fin m.1, p)) (gaussianReal 0 1) :=
  tendstoInDistribution_srwHittingTime_binomialRandom hp0 hp1
    (fun m ↦ ⟨0, Nat.zero_lt_of_lt m.2⟩) (fun m ↦ ⟨1, m.2⟩) fun _ h ↦ by injection h with h'; omega

/-- **`ℕ`-indexed hitting-time central limit theorem on `G(Fin (n + 2), p)`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1`, the rescaled hitting time
`√(p / ((n + 2) * (1 - p))) * (srwHittingTime G 0 1 - (n + 2))` under `G(Fin (n + 2), p)` converges
in distribution to `gaussianReal 0 1` as `n → ∞`. -/
theorem tendstoInDistribution_srwHittingTime_fin_succ_succ {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    TendstoInDistribution
      (fun (n : ℕ) (G : SimpleGraph (Fin (n + 2))) ↦
        Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
          (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)))
      atTop (id : ℝ → ℝ) (fun n ↦ G(Fin (n + 2), p)) (gaussianReal 0 1) := by
  have hbase := tendstoInDistribution_srwHittingTime_zero_one_binomialRandom hp0 hp1
  refine ⟨fun n ↦ aemeasurable_simpleGraph_fin _ _, aemeasurable_id, ?_⟩
  refine (hbase.tendsto.comp tendsto_fin_succ_succ_atTop).congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective; simp only [ProbabilityMeasure.coe_mk]; congr 1

/-- **Uniform Kolmogorov–Smirnov CDF convergence for `G(Fin (n + 2), p)`**: for fixed `0 < (p : ℝ)`
and `(p : ℝ) < 1`, the supremum distance between the cumulative distribution function of
`√(p / ((n + 2) * (1 - p))) * (srwHittingTime G 0 1 - (n + 2))` under `G(Fin (n + 2), p)` and the
standard normal cumulative distribution `(gaussianReal 0 1).real (Set.Iic ·)` tends to `0` as
`n → ∞`. -/
theorem tendsto_sSup_cdf_srwHittingTime_fin_succ_succ {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ x : ℝ,
      |(G(Fin (n + 2), p)).real
          {G | Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
            (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)) ≤ x} -
        (gaussianReal 0 1).real (Set.Iic x)|)
      atTop (nhds 0) := by
  have hclt := tendstoInDistribution_srwHittingTime_fin_succ_succ hp0 hp1
  have : NullSingletonClass ((gaussianReal 0 1).map (id : ℝ → ℝ)) := by
    rw [Measure.map_id]; exact nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hks := (MeasureTheory.tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hclt.forall_aemeasurable aemeasurable_id).mp hclt
  exact hks.congr fun n ↦ rfl

/-- **Concrete uniform CDF convergence benchmark at `p = 1 / 2`**: on the unbiased Erdős–Rényi
graph `G(Fin (n + 2), 1 / 2)`, the Kolmogorov–Smirnov supremum distance between the sublevel
probabilities of `√(1 / (n + 2)) * (srwHittingTime G 0 1 - (n + 2))` and the standard normal law
`gaussianReal 0 1` converges to `0` as `n → ∞`. -/
theorem tendsto_sSup_cdf_srwHittingTime_half_benchmark :
    Tendsto (fun n : ℕ ↦ ⨆ x : ℝ,
      |(G(Fin (n + 2), ⟨1 / 2, by norm_num⟩)).real
          {G | Real.sqrt (1 / ((n + 2 : ℕ) : ℝ)) *
            (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)) ≤ x} -
        (gaussianReal 0 1).real (Set.Iic x)|)
      atTop (nhds 0) := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  refine (tendsto_sSup_cdf_srwHittingTime_fin_succ_succ (p := p₀) (by norm_num [p₀])
    (by norm_num [p₀])).congr fun n ↦ ?_
  congr 1; ext x
  have hscale : (p₀ : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p₀ : ℝ))) = 1 / ((n + 2 : ℕ) : ℝ) := by
    have hn_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (1 / 2 : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (1 / 2 : ℝ))) = 1 / ((n + 2 : ℕ) : ℝ)
    field_simp [hn_ne]; ring
  rw [hscale]

/-- **Extended-real (`ℝ≥0∞`) sublevel CDF convergence for `meanHittingTime 0 1`**: for fixed
`0 < (p : ℝ)` and `(p : ℝ) < 1` and every `x : ℝ`, the `G(Fin (n + 2), p)` probability that the
un-truncated `ℝ≥0∞` hitting time `G.randomWalkKernel.meanHittingTime 0 1` is at most
`ENNReal.ofReal ((n + 2) + x * √(((n + 2) * (1 - p)) / p))` converges to
`(gaussianReal 0 1).real (Set.Iic x)` as `n → ∞`. -/
theorem tendsto_cdf_meanHittingTime_ennreal_fin_succ_succ {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (G(Fin (n + 2), p)).real
        {G : SimpleGraph (Fin (n + 2)) |
          G.randomWalkKernel.meanHittingTime 0 1 ≤
            ENNReal.ofReal (((n + 2 : ℕ) : ℝ) +
              x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)))})
      atTop (nhds ((gaussianReal 0 1).real (Set.Iic x))) := by
  have hq : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin (n + 2))) := fun n ↦
    {G | G.randomWalkKernel.meanHittingTime 0 1 ≤
      ENNReal.ofReal (((n + 2 : ℕ) : ℝ) +
        x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)))}
  let B : ∀ n : ℕ, Set (SimpleGraph (Fin (n + 2))) := fun n ↦
    {G | Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
      (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)) ≤ x}
  let C : ∀ n : ℕ, Set (SimpleGraph (Fin (n + 2))) := fun n ↦ {G | G.Connected ∧ G.diam = 2}
  have hC1 : Tendsto (fun n : ℕ ↦ (G(Fin (n + 2), p)).real (C n)) atTop (nhds 1) :=
    (tendsto_binomialRandom_real_connected_and_diam_eq_two hp0 hp1).comp
      (tendsto_add_atTop_nat 2)
  have hCc : Tendsto (fun n : ℕ ↦ (G(Fin (n + 2), p)).real (C n)ᶜ) atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hC1
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ (probReal_compl_eq_one_sub (Set.toFinite _).measurableSet).symm
  have hAB_eq : ∀ n : ℕ, A n ∩ C n = B n ∩ C n := fun n ↦ by
    ext G
    simp only [Set.mem_inter_iff, A, B, C, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hA, hC⟩ ↦ ⟨?_, hC⟩, fun ⟨hB, hC⟩ ↦ ⟨?_, hC⟩⟩
    · have hm_top := meanHittingTime_ne_top_of_connected hC.1 (0 : Fin (n + 2)) 1
      have h1le : (1 : ℝ) ≤ srwHittingTime G 0 1 := by
        rw [srwHittingTime_eq_one_add_sum_mul hC.1 Fin.zero_ne_one]
        linarith [Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) ↦
          mul_nonneg (srwTransitionMatrix_nonneg G 0 u) (srwHittingTime_nonneg G u 1)]
      set t : ℝ := ((n + 2 : ℕ) : ℝ) +
        x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ))
      have ht_nn : 0 ≤ t := by
        by_contra hlt
        rw [ENNReal.ofReal_of_nonpos (not_le.mp hlt).le, nonpos_iff_eq_zero] at hA
        rw [srwHittingTime_def, hA, ENNReal.toReal_zero] at h1le
        linarith
      have hle : srwHittingTime G 0 1 ≤ t := by
        rw [srwHittingTime_def]
        exact (ENNReal.toReal_le_of_le_ofReal ht_nn hA)
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs_pos : 0 < Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) :=
        Real.sqrt_pos.mpr (by positivity)
      have hmul_inv : Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
          Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ (by positivity),
          div_self (by positivity), Real.sqrt_one]
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hle ((n + 2 : ℕ) : ℝ)) hs_pos.le
      calc Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
              (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ))
          ≤ Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
              (t - ((n + 2 : ℕ) : ℝ)) := hmul
        _ = x := by
            dsimp only [t]
            rw [add_sub_cancel_left, ← mul_assoc, mul_comm _ x, mul_assoc, hmul_inv, mul_one]
    · have hm_top := meanHittingTime_ne_top_of_connected hC.1 (0 : Fin (n + 2)) 1
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_pos : 0 < Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) :=
        Real.sqrt_pos.mpr (by positivity)
      have hmul_inv : Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) *
          Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ (by positivity),
          div_self (by positivity), Real.sqrt_one]
      have hmul := mul_le_mul_of_nonneg_left hB hr_pos.le
      have hle_t : srwHittingTime G 0 1 ≤ ((n + 2 : ℕ) : ℝ) +
          x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) := by
        have h1 : srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ) ≤
            x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) := by
          calc srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)
              = (Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) *
                  Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))))) *
                  (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)) := by rw [hmul_inv, one_mul]
            _ = Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) *
                  (Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
                    (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ))) := by ring
            _ ≤ Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) * x := hmul
            _ = x * Real.sqrt ((((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ))) / (p : ℝ)) := mul_comm _ _
        linarith
      rw [srwHittingTime_def] at hle_t
      rw [← ENNReal.ofReal_toReal hm_top]
      exact ENNReal.ofReal_le_ofReal hle_t
  have hB_lim : Tendsto (fun n : ℕ ↦
      |(G(Fin (n + 2), p)).real (B n) - (gaussianReal 0 1).real (Set.Iic x)|)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (tendsto_sSup_cdf_srwHittingTime_fin_succ_succ hp0 hp1)
    refine le_ciSup (f := fun y : ℝ ↦
      |(G(Fin (n + 2), p)).real
          {G | Real.sqrt ((p : ℝ) / (((n + 2 : ℕ) : ℝ) * (1 - (p : ℝ)))) *
            (srwHittingTime G 0 1 - ((n + 2 : ℕ) : ℝ)) ≤ y} -
        (gaussianReal 0 1).real (Set.Iic y)|) ⟨2, ?_⟩ x
    rintro _ ⟨y, rfl⟩
    calc |(G(Fin (n + 2), p)).real _ - (gaussianReal 0 1).real (Set.Iic y)|
        ≤ |(G(Fin (n + 2), p)).real _| + |(gaussianReal 0 1).real (Set.Iic y)| := abs_sub _ _
      _ = (G(Fin (n + 2), p)).real _ + (gaussianReal 0 1).real (Set.Iic y) := by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      _ ≤ 1 + 1 := add_le_add measureReal_le_one measureReal_le_one
      _ = 2 := by norm_num
  have hdiff0 : Tendsto (fun n : ℕ ↦
      |(G(Fin (n + 2), p)).real (A n) - (gaussianReal 0 1).real (Set.Iic x)|)
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (by simpa using hCc.add hB_lim)
    have hsplitA : (G(Fin (n + 2), p)).real (A n) =
        (G(Fin (n + 2), p)).real (A n ∩ C n) + (G(Fin (n + 2), p)).real (A n ∩ (C n)ᶜ) := by
      rw [← measureReal_union
          (Disjoint.inter_left' _ (Disjoint.inter_right' _ disjoint_compl_right))
          (Set.toFinite _).measurableSet,
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hsplitB : (G(Fin (n + 2), p)).real (B n) =
        (G(Fin (n + 2), p)).real (B n ∩ C n) + (G(Fin (n + 2), p)).real (B n ∩ (C n)ᶜ) := by
      rw [← measureReal_union
          (Disjoint.inter_left' _ (Disjoint.inter_right' _ disjoint_compl_right))
          (Set.toFinite _).measurableSet,
        ← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
    have hAB_le : |(G(Fin (n + 2), p)).real (A n) - (G(Fin (n + 2), p)).real (B n)| ≤
        (G(Fin (n + 2), p)).real (C n)ᶜ := by
      rw [hsplitA, hsplitB, hAB_eq n, add_sub_add_left_eq_sub]
      have ha_nn : 0 ≤ (G(Fin (n + 2), p)).real (A n ∩ (C n)ᶜ) := measureReal_nonneg
      have hb_nn : 0 ≤ (G(Fin (n + 2), p)).real (B n ∩ (C n)ᶜ) := measureReal_nonneg
      have ha_le : (G(Fin (n + 2), p)).real (A n ∩ (C n)ᶜ) ≤ (G(Fin (n + 2), p)).real (C n)ᶜ :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      have hb_le : (G(Fin (n + 2), p)).real (B n ∩ (C n)ᶜ) ≤ (G(Fin (n + 2), p)).real (C n)ᶜ :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      rw [abs_le]; constructor <;> linarith
    exact (abs_sub_le ((G(Fin (n + 2), p)).real (A n)) ((G(Fin (n + 2), p)).real (B n))
      ((gaussianReal 0 1).real (Set.Iic x))).trans (add_le_add hAB_le le_rfl)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hdiff0

end HittingTimeCLT

end Papers.arxiv_2304_04289

end
