module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Guan and Velibor V. Mišić, "Randomized Robust Price Optimization", arXiv:2306.09659 (v2),
https://arxiv.org/abs/2306.09659v2. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2306_09659.FinitePriceCuttingPlanes

import PaperLib.Probability.Control.MeanFieldGame.Entropic

/-!
# Conic Reformulations and Extremal Price Property for Semi-Log and Log-Log Pricing

This module formalizes the mixed-integer exponential cone programming (MIECP) reformulations of
multi-product nominal and deterministic robust price optimization (DRPO) under semi-log and log-log
demand models on positive Cartesian finite price sets and convex uncertainty sets:

1. **Log-sum-exp Fenchel biconjugate**: `biconjugateObj`, its Gibbs variational upper bound,
   `IsGreatest` characterization for `Finset.logSumExp`, continuity, and concavity on the simplex.
2. **Nominal semi-log and log-log MIECP reformulations**: exact log-domain equivalence between
   $\max_{p \in \mathcal{P}} R(p, u)$ and the linearized MIECP formulations
   `(prob:semilog_MIECP)` and `(prob:loglog_MIECP)` over `SimplexLinearizationFeasible`,
   with exponential recovery of the optimal revenue value.
3. **Extremal price property for log-log separation**: separable $\log p_i$ decomposition of
   `logLogMaxMaxObj`, constructive extremal dominance (`exists_extremal_le_logLogMaxMaxObj`),
   unconditional existence of an optimal extremal solution $(\mu, p')$ with
   $p'_i \in \{\min \mathcal{P}_i, \max \mathcal{P}_i\}$ (`exists_extremal_optimal_logLogMaxMax`),
   and an explicit counterexample to the un-weighted prose coefficient expression on line 1624 of
   Section EC.1.7.
4. **DRPO MIECP reformulations**: log-transformation argmax invariance and Sion minimax swap between
   convex uncertainty `U` and simplex weights $\mu \in \Delta_{[I]}$, yielding exact robust MIECP
   equivalences for both semi-log and log-log demand (including compact-uncertainty
   specializations).

## Main declarations

- `biconjugateObj`, `biconjugateObj_def`, `biconjugateObj_le_logSumExp`,
  `isGreatest_biconjugateObj`, `continuous_biconjugateObj`,
  `concaveOn_biconjugateObj`: log-sum-exp biconjugate objective and variational/convexity
  properties.
- `semiLogBiconjugateKernel`, `semiLogBiconjugateKernel_def`,
  `semiLogMIECPObj`, `semiLogMIECPObj_def`,
  `semiLogMIECPObj_eq_kernel_of_feasible`, `semiLogMIECPObj_of_mem`,
  `semiLogNominal_log_eq_miecP`: nominal semi-log MIECP reformulation.
- `logLogMaxMaxObj`, `logLogMaxMaxObj_def`, `logLogMIECPObj`,
  `logLogMIECPObj_def`, `logLogMIECPObj_eq_kernel_of_feasible`,
  `logLogMIECPObj_of_mem`, `logLogNominal_log_eq_miecP`: nominal log-log MIECP
  reformulation.
- `logLogMaxMaxObj_eq_sum_coeff`, `exists_extremal_le_logLogMaxMaxObj`,
  `exists_extremal_optimal_logLogMaxMax`,
  `loglog_extremal_proof_coeff_counterexample`,
  `not_logLog_extremal_of_published_coeff`: extremal price property for log-log
  separation, coefficient counterexample, and explicit universal refutation.
- `isMaxOn_drpo_iff_log`, `drpo_semilog_biconjugate_minimax`,
  `drpo_semilog_biconjugate_minimax_of_isCompact`, `drpo_semilog_eq_miecP`,
  `drpo_semilog_eq_miecP_of_isCompact`, `drpo_loglog_biconjugate_minimax`,
  `drpo_loglog_biconjugate_minimax_of_isCompact`, `drpo_loglog_eq_miecP`,
  `drpo_loglog_eq_miecP_of_isCompact`: log-transformation argmax preservation and DRPO MIECP
  reformulations.
- `semiLogNominal_log_eq_miecP_witness`, `logLogNominal_log_eq_miecP_witness`,
  `exists_extremal_optimal_logLogMaxMax_witness`, `drpo_semilog_eq_miecP_witness`,
  `drpo_loglog_eq_miecP_witness`: concrete two-product non-degenerate joint-hypothesis witnesses.

## Source correspondence

Formalizes Sections 5.3–5.4, Section EC.1.7, and Section EC.4 (`sec:convexUcal_DRPO`) of
`arXiv:2306.09659v2`:

- Section 5.3 (`subsec:finitePcal_convexUcal_semilog`, `eq:semilog_biconjugate_abstract`,
  `prob:semilog_MIECP`): `biconjugateObj`, `semiLogBiconjugateKernel`,
  `semiLogMIECPObj`, `semiLogNominal_log_eq_miecP`.
- Section 5.4 (`subsec:finitePcal_convexUcal_loglog`, `prob:loglog_maxmax`, `prob:loglog_MIECP`,
  `proposition:loglog_extremal`) and Section EC.1.7 (`proof_proposition:loglog_extremal`,
  lines 1616–1625): `logLogMaxMaxObj`, `logLogMIECPObj`, `logLogNominal_log_eq_miecP`,
  `logLogMaxMaxObj_eq_sum_coeff`, `exists_extremal_le_logLogMaxMaxObj`,
  `exists_extremal_optimal_logLogMaxMax`, `loglog_extremal_proof_coeff_counterexample`,
  `not_logLog_extremal_of_published_coeff`.
- Section EC.4 (`sec:convexUcal_DRPO`, lines 2181–2258; `subsec:convexUcal_DRPO_semilog`,
  `prob:DRPO_semilog_abstract`, `prob:DRPO_semilog_MIECP`, `subsec:convexUcal_DRPO_loglog`,
  `prob:DRPO_loglog_MIECP`): `isMaxOn_drpo_iff_log`, `drpo_semilog_biconjugate_minimax`,
  `drpo_semilog_biconjugate_minimax_of_isCompact`, `drpo_semilog_eq_miecP`,
  `drpo_loglog_biconjugate_minimax`, `drpo_loglog_biconjugate_minimax_of_isCompact`,
  `drpo_loglog_eq_miecP`.

## Formalization notes

1. **Section EC.1.7 (`proof_proposition:loglog_extremal`, lines 1621–1624 of
   `arXiv:2306.09659v2`)**: the displayed rearrangements at lines 1621–1622 state the exact
   coefficient $\mu_i (1 - \beta_i) + \sum_{j \neq i} \mu_j \gamma_{j,i}$ of $\log p_i$
   (`logLogMaxMaxObj_eq_sum_coeff`), whereas the prose on line 1624 writes the un-weighted
   expression $(1 - \beta_i + \sum_{j \neq i} \gamma_{j,i})$ (omitting the $\mu_i$ and $\mu_j$
   weights). On the two-product instance in `loglog_extremal_proof_coeff_counterexample`, this
   omission predicts $+0.9 > 0$ (or $+1 > 0$ un-weighted) at $i = 0$ and favors $p'_0 = 2$,
   whereas the exact coefficient $\mu_0 (1 - \beta_0) + \mu_1 \gamma_{1,0} = -0.7 < 0$ makes
   $p = (1, 1)$ strictly beat $p = (2, 1)$ (`not_logLog_extremal_of_published_coeff`). The
   extremal price property (`proposition:loglog_extremal`) holds using the exact formula from
   lines 1621–1622 (`exists_extremal_optimal_logLogMaxMax`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09659

/-! ### Sections 5.3–5.4 & EC.1.7: Semi-log and log-log MIECPs and extremal price property -/

section SemiLogAndLogLogMIECP

private lemma log_sSup_finset_eq {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ S, 0 < f x) :
    Real.log (sSup (f '' (S : Set α))) = sSup ((fun x ↦ Real.log (f x)) '' (S : Set α)) := by
  obtain ⟨x₀, hx₀, hmax⟩ := S.exists_mem_eq_sup' hS f
  have hsup_f : sSup (f '' (S : Set α)) = f x₀ := le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr hS).image f) (by
      rintro _ ⟨x, hx, rfl⟩; exact hmax ▸ Finset.le_sup' f hx))
    (le_csSup ((S.finite_toSet.image f).bddAbove) ⟨x₀, hx₀, rfl⟩)
  have hsup_log : sSup ((fun x ↦ Real.log (f x)) '' (S : Set α)) = Real.log (f x₀) := le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr hS).image _) (by
      rintro _ ⟨x, hx, rfl⟩; exact Real.log_le_log (hf x hx) (hmax ▸ Finset.le_sup' f hx)))
    (le_csSup ((S.finite_toSet.image _).bddAbove) ⟨x₀, hx₀, rfl⟩)
  rw [hsup_f, hsup_log]

/-- Fenchel biconjugate objective $\sum_{s \in S} \mu_s v_s - \sum_{s \in S} \mu_s \log \mu_s$
corresponding to `S.logSumExp v` via `Finset.isGreatest_sum_mul_sub_entropy`. -/
noncomputable def biconjugateObj {ι : Type*} (S : Finset ι) (v μ : ι → ℝ) : ℝ :=
  ∑ s ∈ S, μ s * v s - ∑ s ∈ S, μ s * Real.log (μ s)

/-- Definitional expansion of `biconjugateObj`. -/
lemma biconjugateObj_def {ι : Type*} (S : Finset ι) (v μ : ι → ℝ) :
    biconjugateObj S v μ = ∑ s ∈ S, μ s * v s - ∑ s ∈ S, μ s * Real.log (μ s) := rfl

/-- Gibbs variational bound for `biconjugateObj` on `S`. -/
theorem biconjugateObj_le_logSumExp {ι : Type*} {S : Finset ι} {μ : ι → ℝ}
    (hμ : S.IsSimplexWeightOn μ) (v : ι → ℝ) : biconjugateObj S v μ ≤ S.logSumExp v :=
  Finset.sum_mul_sub_sum_mul_log_le_logSumExp hμ v

/-- `S.logSumExp v` is the greatest value of `biconjugateObj S v` over
`{μ | S.IsSimplexWeightOn μ}`. -/
theorem isGreatest_biconjugateObj {ι : Type*} {S : Finset ι} (hS : S.Nonempty) (v : ι → ℝ) :
    IsGreatest ((fun μ : ι → ℝ ↦ biconjugateObj S v μ) '' {μ | S.IsSimplexWeightOn μ})
      (S.logSumExp v) :=
  Finset.isGreatest_sum_mul_sub_entropy hS v

/-- Continuity of `μ ↦ biconjugateObj S v μ`. -/
theorem continuous_biconjugateObj {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    Continuous (fun μ : ι → ℝ ↦ biconjugateObj S v μ) :=
  (continuous_finsetSum S fun s _ ↦ (continuous_apply s).mul continuous_const).sub
    (continuous_finsetSum S fun s _ ↦ Real.continuous_mul_log.comp (continuous_apply s))

/-- Concavity of `μ ↦ biconjugateObj S v μ` on `{μ | S.IsSimplexWeightOn μ}`. -/
theorem concaveOn_biconjugateObj {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    ConcaveOn ℝ {μ : ι → ℝ | S.IsSimplexWeightOn μ} (fun μ ↦ biconjugateObj S v μ) := by
  refine ⟨fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦
    ⟨fun s hs ↦ add_nonneg (mul_nonneg ha (hμ₁.1 s hs)) (mul_nonneg hb (hμ₂.1 s hs)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hμ₁.2, hμ₂.2, mul_one, hab]⟩, fun μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab ↦ ?_⟩
  have hlin : ∑ s ∈ S, (a • μ₁ + b • μ₂) s * v s =
      a * (∑ s ∈ S, μ₁ s * v s) + b * (∑ s ∈ S, μ₂ s * v s) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ by ring
  have hent : ∑ s ∈ S, (a • μ₁ + b • μ₂) s * Real.log ((a • μ₁ + b • μ₂) s) ≤
      a * (∑ s ∈ S, μ₁ s * Real.log (μ₁ s)) + b * (∑ s ∈ S, μ₂ s * Real.log (μ₂ s)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s hs ↦
      Real.convexOn_mul_log.2 (hμ₁.1 s hs) (hμ₂.1 s hs) ha hb hab
  simp only [biconjugateObj_def, smul_eq_mul] at *
  linarith

private lemma sSup_miecP_eq_sSup_kernel {ι : Type*} {I : ℕ} (S : Finset ι) (P : Fin I → Finset ℝ)
    (M : (ι → ℝ) → (ι → Fin I → ℝ → ℝ) → ℝ) (K : (ι → ℝ) → (Fin I → ℝ) → ℝ)
    (target : (Fin I → ℝ) → ℝ)
    (hfeas_eq : ∀ μ x w, SimplexLinearizationFeasible S P μ x w →
      ∃ p ∈ cartesianPriceSet P, M μ w = K μ p)
    (hmem_eq : ∀ μ, S.IsSimplexWeightOn μ → ∀ p ∈ cartesianPriceSet P,
      M μ (simplexLinVar μ p) = K μ p)
    (hK_greatest : ∀ p ∈ cartesianPriceSet P,
      IsGreatest ((fun μ ↦ K μ p) '' {μ | S.IsSimplexWeightOn μ}) (target p))
    (hP : ∀ i, (P i).Nonempty) :
    sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w} =
        sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) ∧
      ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧
        M μ w = sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨pStar, hpStar, hmax⟩ := (cartesianPriceSet P).exists_mem_eq_sup' hC_ne target
  have hsup_target : sSup (target '' (cartesianPriceSet P : Set (Fin I → ℝ))) = target pStar :=
    le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image target) (by
      rintro _ ⟨p, hp, rfl⟩; exact hmax ▸ Finset.le_sup' target hp))
      (le_csSup ((cartesianPriceSet P).finite_toSet.image target).bddAbove ⟨pStar, hpStar, rfl⟩)
  obtain ⟨μStar, hμStar, hμStar_eq⟩ := (hK_greatest pStar hpStar).1
  have hfeas_star := simplexLinearizationFeasible_of_mem hμStar hpStar
  have hM_star : M μStar (simplexLinVar μStar pStar) = target pStar :=
    (hmem_eq μStar hμStar pStar hpStar).trans hμStar_eq
  have hle_all : ∀ z ∈ {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w},
      z ≤ target pStar := by
    rintro _ ⟨μ, x, w, hfeas, rfl⟩
    obtain ⟨p, hp, hMp⟩ := hfeas_eq μ x w hfeas
    exact hMp ▸ ((hK_greatest p hp).2 ⟨μ, hfeas.1, rfl⟩).trans (hmax ▸ Finset.le_sup' target hp)
  have hne_miec :
      ({z : ℝ | ∃ μ x w, SimplexLinearizationFeasible S P μ x w ∧ z = M μ w}).Nonempty :=
    ⟨target pStar, μStar, priceIndicator pStar, simplexLinVar μStar pStar,
      hfeas_star, hM_star.symm⟩
  have hsup_eq := le_antisymm
    (csSup_le hne_miec hle_all)
    (le_csSup ⟨target pStar, hle_all⟩
      ⟨μStar, priceIndicator pStar, simplexLinVar μStar pStar, hfeas_star, hM_star.symm⟩)
  exact ⟨hsup_eq.trans hsup_target.symm, μStar, priceIndicator pStar, simplexLinVar μStar pStar,
    hfeas_star, hM_star.trans hsup_target.symm⟩

/-- Semi-log biconjugate kernel in `(μ, p)`. -/
noncomputable def semiLogBiconjugateKernel {I : ℕ} (u : DemandParams I) (μ : Fin I → ℝ)
    (p : Fin I → ℝ) : ℝ :=
  biconjugateObj Finset.univ
    (fun i ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
      ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) μ

/-- Definitional expansion of `semiLogBiconjugateKernel`. -/
lemma semiLogBiconjugateKernel_def {I : ℕ} (u : DemandParams I) (μ : Fin I → ℝ) (p : Fin I → ℝ) :
    semiLogBiconjugateKernel u μ p =
      biconjugateObj Finset.univ
        (fun i ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) μ := rfl

/-- Objective function of the semi-log mixed-integer exponential cone program over
`SimplexLinearizationFeasible Finset.univ P`. -/
noncomputable def semiLogMIECPObj {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, μ i * u.alpha i +
    ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
    ∑ i : Fin I, u.beta i * ∑ t ∈ P i, t * w i i t +
    ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, t * w i j t -
    ∑ i : Fin I, μ i * Real.log (μ i)

/-- Definitional expansion of `semiLogMIECPObj`. -/
lemma semiLogMIECPObj_def {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    semiLogMIECPObj u P μ w =
      ∑ i : Fin I, μ i * u.alpha i +
        ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
        ∑ i : Fin I, u.beta i * ∑ t ∈ P i, t * w i i t +
        ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, t * w i j t -
        ∑ i : Fin I, μ i * Real.log (μ i) := rfl

private lemma semiLogMIECPObj_of_lin {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    {μ : Fin I → ℝ} {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P)
    {w : Fin I → Fin I → ℝ → ℝ}
    (hw : ∀ i j, ∀ t ∈ P j, w i j t = simplexLinVar μ p i j t) :
    semiLogMIECPObj u P μ w = semiLogBiconjugateKernel u μ p := by
  have hs1 : ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t =
      ∑ i : Fin I, μ i * Real.log (p i) :=
    Finset.sum_congr rfl fun i _ ↦
      sum_mul_eq_of_eq_simplexLinVar hp μ i i Real.log (hw i i)
  have hs2 : ∑ i : Fin I, u.beta i * ∑ t ∈ P i, t * w i i t =
      ∑ i : Fin I, μ i * (u.beta i * p i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [sum_mul_eq_of_eq_simplexLinVar hp μ i i (fun t ↦ t) (hw i i)]; ring
  have hs3 : ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, t * w i j t =
      ∑ i : Fin I, μ i * ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_mul_eq_of_eq_simplexLinVar hp μ i j (fun t ↦ t) (hw i j)]; ring
  rw [semiLogMIECPObj_def, hs1, hs2, hs3, semiLogBiconjugateKernel_def, biconjugateObj_def]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- For every feasible `(μ, x, w)` of `SimplexLinearizationFeasible Finset.univ P`,
`semiLogMIECPObj` equals `semiLogBiconjugateKernel u μ p` uniformly across all demand parameters
`u`. -/
theorem semiLogMIECPObj_eq_kernel_of_feasible {I : ℕ} {P : Fin I → Finset ℝ} {μ : Fin I → ℝ}
    {x : Fin I → ℝ → ℝ} {w : Fin I → Fin I → ℝ → ℝ}
    (hfeas : SimplexLinearizationFeasible Finset.univ P μ x w) :
    ∃ p ∈ cartesianPriceSet P, ∀ u : DemandParams I,
      semiLogMIECPObj u P μ w = semiLogBiconjugateKernel u μ p := by
  obtain ⟨p, ⟨hp, _, hw⟩, _⟩ := w_eq_mul_of_simplexLinearizationFeasible hfeas
  exact ⟨p, hp, fun u ↦ semiLogMIECPObj_of_lin u P hp fun i j t ht ↦
    (hw i (Finset.mem_univ i) j t ht).2⟩

/-- Evaluation of `semiLogMIECPObj` at `(μ, simplexLinVar μ p)` equals
`semiLogBiconjugateKernel u μ p`. -/
theorem semiLogMIECPObj_of_mem {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    (μ : Fin I → ℝ) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    semiLogMIECPObj u P μ (simplexLinVar μ p) = semiLogBiconjugateKernel u μ p :=
  semiLogMIECPObj_of_lin u P hp fun _ _ _ _ ↦ rfl

/-- Exact equivalence between $\log \max_{p \in \mathcal{P}} R(p, u)$ under semi-log demand and
the mixed-integer exponential cone program `semiLogMIECPObj` over `SimplexLinearizationFeasible`
(together with `Real.exp` optimal value recovery). -/
theorem semiLogNominal_log_eq_miecP {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = semiLogMIECPObj u P μ w} ∧
      ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        Real.exp (semiLogMIECPObj u P μ w) =
          sSup ((fun p ↦ semiLogRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  have hpos : ∀ p ∈ cartesianPriceSet P, 0 < semiLogRevenue u p :=
    fun p hp ↦ semiLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp)
  have hlog_sSup := log_sSup_finset_eq hC_ne hpos
  have hmiecP := sSup_miecP_eq_sSup_kernel Finset.univ P (semiLogMIECPObj u P)
    (semiLogBiconjugateKernel u) (fun p ↦ Real.log (semiLogRevenue u p))
    (fun μ x w hf ↦ by
      obtain ⟨p, hp, heq⟩ := semiLogMIECPObj_eq_kernel_of_feasible hf
      exact ⟨p, hp, heq u⟩)
    (fun μ _ p hp ↦ semiLogMIECPObj_of_mem u μ hp)
    (fun p hp ↦ by
      rw [semiLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp)]
      exact isGreatest_biconjugateObj hI_ne _) hP
  obtain ⟨μ, x, w, hfeas, hM⟩ := hmiecP.2
  obtain ⟨p₀, hp₀⟩ := hC_ne
  have hsup_pos : 0 < sSup ((fun p ↦ semiLogRevenue u p) ''
      (cartesianPriceSet P : Set (Fin I → ℝ))) :=
    lt_of_lt_of_le (hpos p₀ hp₀)
      (le_csSup ((cartesianPriceSet P).finite_toSet.image (semiLogRevenue u)).bddAbove
        ⟨p₀, hp₀, rfl⟩)
  exact ⟨hlog_sSup.trans hmiecP.1.symm, μ, x, w, hfeas,
    by rw [hM, ← hlog_sSup, Real.exp_log hsup_pos]⟩

/-- Log-log biconjugate objective in $(\boldsymbol{\mu}, \mathbf{p})$. -/
noncomputable def logLogMaxMaxObj {I : ℕ} (u : DemandParams I) (μ : Fin I → ℝ) (p : Fin I → ℝ) :
    ℝ :=
  biconjugateObj Finset.univ
    (fun i ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
      ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) μ

/-- Definitional expansion of `logLogMaxMaxObj`. -/
lemma logLogMaxMaxObj_def {I : ℕ} (u : DemandParams I) (μ : Fin I → ℝ) (p : Fin I → ℝ) :
    logLogMaxMaxObj u μ p =
      biconjugateObj Finset.univ
        (fun i ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) μ := rfl

/-- Objective function of the log-log mixed-integer exponential cone program over
`SimplexLinearizationFeasible Finset.univ P`. -/
noncomputable def logLogMIECPObj {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) : ℝ :=
  ∑ i : Fin I, μ i * u.alpha i +
    ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
    ∑ i : Fin I, u.beta i * ∑ t ∈ P i, Real.log t * w i i t +
    ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, Real.log t * w i j t -
    ∑ i : Fin I, μ i * Real.log (μ i)

/-- Definitional expansion of `logLogMIECPObj`. -/
lemma logLogMIECPObj_def {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    (μ : Fin I → ℝ) (w : Fin I → Fin I → ℝ → ℝ) :
    logLogMIECPObj u P μ w =
      ∑ i : Fin I, μ i * u.alpha i +
        ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t -
        ∑ i : Fin I, u.beta i * ∑ t ∈ P i, Real.log t * w i i t +
        ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, Real.log t * w i j t -
        ∑ i : Fin I, μ i * Real.log (μ i) := rfl

private lemma logLogMIECPObj_of_lin {I : ℕ} (u : DemandParams I) (P : Fin I → Finset ℝ)
    {μ : Fin I → ℝ} {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P)
    {w : Fin I → Fin I → ℝ → ℝ}
    (hw : ∀ i j, ∀ t ∈ P j, w i j t = simplexLinVar μ p i j t) :
    logLogMIECPObj u P μ w = logLogMaxMaxObj u μ p := by
  have hs1 : ∑ i : Fin I, ∑ t ∈ P i, Real.log t * w i i t =
      ∑ i : Fin I, μ i * Real.log (p i) :=
    Finset.sum_congr rfl fun i _ ↦
      sum_mul_eq_of_eq_simplexLinVar hp μ i i Real.log (hw i i)
  have hs2 : ∑ i : Fin I, u.beta i * ∑ t ∈ P i, Real.log t * w i i t =
      ∑ i : Fin I, μ i * (u.beta i * Real.log (p i)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [sum_mul_eq_of_eq_simplexLinVar hp μ i i Real.log (hw i i)]; ring
  have hs3 :
      ∑ i : Fin I, ∑ j ∈ Finset.univ.erase i, u.gamma i j * ∑ t ∈ P j, Real.log t * w i j t =
      ∑ i : Fin I, μ i * ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_mul_eq_of_eq_simplexLinVar hp μ i j Real.log (hw i j)]; ring
  rw [logLogMIECPObj_def, hs1, hs2, hs3, logLogMaxMaxObj_def, biconjugateObj_def]
  simp only [mul_add, mul_sub, sub_mul, one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← mul_assoc]
  ring

/-- For every feasible `(μ, x, w)` of `SimplexLinearizationFeasible Finset.univ P`,
`logLogMIECPObj` equals `logLogMaxMaxObj u μ p` uniformly across all demand parameters `u`. -/
theorem logLogMIECPObj_eq_kernel_of_feasible {I : ℕ} {P : Fin I → Finset ℝ} {μ : Fin I → ℝ}
    {x : Fin I → ℝ → ℝ} {w : Fin I → Fin I → ℝ → ℝ}
    (hfeas : SimplexLinearizationFeasible Finset.univ P μ x w) :
    ∃ p ∈ cartesianPriceSet P, ∀ u : DemandParams I,
      logLogMIECPObj u P μ w = logLogMaxMaxObj u μ p := by
  obtain ⟨p, ⟨hp, _, hw⟩, _⟩ := w_eq_mul_of_simplexLinearizationFeasible hfeas
  exact ⟨p, hp, fun u ↦ logLogMIECPObj_of_lin u P hp fun i j t ht ↦
    (hw i (Finset.mem_univ i) j t ht).2⟩

/-- Evaluation of `logLogMIECPObj` at `(μ, simplexLinVar μ p)` equals
`logLogMaxMaxObj u μ p`. -/
theorem logLogMIECPObj_of_mem {I : ℕ} (u : DemandParams I) {P : Fin I → Finset ℝ}
    (μ : Fin I → ℝ) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    logLogMIECPObj u P μ (simplexLinVar μ p) = logLogMaxMaxObj u μ p :=
  logLogMIECPObj_of_lin u P hp fun _ _ _ _ ↦ rfl

/-- Exact equivalence between $\log \max_{p \in \mathcal{P}} R(p, u)$ under log-log demand and
the mixed-integer exponential cone program `logLogMIECPObj` over `SimplexLinearizationFeasible`
(together with `Real.exp` optimal value recovery). -/
theorem logLogNominal_log_eq_miecP {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
        (cartesianPriceSet P : Set (Fin I → ℝ)))) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = logLogMIECPObj u P μ w} ∧
      ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        Real.exp (logLogMIECPObj u P μ w) =
          sSup ((fun p ↦ logLogRevenue u p) '' (cartesianPriceSet P : Set (Fin I → ℝ))) := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  have hpos : ∀ p ∈ cartesianPriceSet P, 0 < logLogRevenue u p :=
    fun p hp ↦ logLogRevenue_pos hI u (pos_of_mem_cartesianPriceSet hPpos hp)
  have hlog_sSup := log_sSup_finset_eq hC_ne hpos
  have hmiecP := sSup_miecP_eq_sSup_kernel Finset.univ P (logLogMIECPObj u P)
    (logLogMaxMaxObj u) (fun p ↦ Real.log (logLogRevenue u p))
    (fun μ x w hf ↦ by
      obtain ⟨p, hp, heq⟩ := logLogMIECPObj_eq_kernel_of_feasible hf
      exact ⟨p, hp, heq u⟩)
    (fun μ _ p hp ↦ logLogMIECPObj_of_mem u μ hp)
    (fun p hp ↦ by
      have hexp : logLogRevenue u p = ∑ i : Fin I,
          Real.exp (u.alpha i + (1 - u.beta i) * Real.log (p i) +
            ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := by
        rw [logLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp)]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
      rw [hexp]; exact isGreatest_biconjugateObj hI_ne _) hP
  obtain ⟨μ, x, w, hfeas, hM⟩ := hmiecP.2
  obtain ⟨p₀, hp₀⟩ := hC_ne
  have hsup_pos : 0 < sSup ((fun p ↦ logLogRevenue u p) ''
      (cartesianPriceSet P : Set (Fin I → ℝ))) :=
    lt_of_lt_of_le (hpos p₀ hp₀)
      (le_csSup ((cartesianPriceSet P).finite_toSet.image (logLogRevenue u)).bddAbove
        ⟨p₀, hp₀, rfl⟩)
  exact ⟨hlog_sSup.trans hmiecP.1.symm, μ, x, w, hfeas,
    by rw [hM, ← hlog_sSup, Real.exp_log hsup_pos]⟩

/-- Corrected separable decomposition of `logLogMaxMaxObj` in terms of $\log p_i$, showing the exact
coefficient of $\log p_i$ is $\mu_i (1 - \beta_i) + \sum_{j \ne i} \mu_j \gamma_{j,i}$. -/
theorem logLogMaxMaxObj_eq_sum_coeff {I : ℕ} (u : DemandParams I) (μ p : Fin I → ℝ) :
    logLogMaxMaxObj u μ p =
      (∑ i : Fin I, μ i * u.alpha i - ∑ i : Fin I, μ i * Real.log (μ i)) +
        ∑ i : Fin I,
          (μ i * (1 - u.beta i) + ∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i) *
            Real.log (p i) := by
  have hswap :
      ∑ i : Fin I, μ i * ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j) =
      ∑ i : Fin I, (∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i) * Real.log (p i) := by
    have h1 : ∑ i : Fin I, μ i * ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j) =
        ∑ i : Fin I, (∑ j : Fin I, μ i * u.gamma i j * Real.log (p j)) -
          ∑ i : Fin I, μ i * u.gamma i i * Real.log (p i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    have h2 : ∑ i : Fin I, (∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i) * Real.log (p i) =
        ∑ i : Fin I, (∑ j : Fin I, μ j * u.gamma j i * Real.log (p i)) -
          ∑ i : Fin I, μ i * u.gamma i i * Real.log (p i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_mul, Finset.sum_mul]
    rw [h1, h2, Finset.sum_comm]
  rw [logLogMaxMaxObj_def, biconjugateObj_def]
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  rw [hswap]
  simp only [add_mul, Finset.sum_add_distrib]; ring

/-- Constructive extremal dominance for `logLogMaxMaxObj`: for any multiplier vector `μ` and any
`p ∈ cartesianPriceSet P`, setting each `p' i` to `min(P i)` or `max(P i)` according to the sign
of `μ i * (1 - u.beta i) + ∑ j ≠ i, μ j * u.gamma j i` cannot decrease `logLogMaxMaxObj`. -/
theorem exists_extremal_le_logLogMaxMaxObj {I : ℕ} (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    (μ : Fin I → ℝ) {p : Fin I → ℝ} (hp : p ∈ cartesianPriceSet P) :
    ∃ p' ∈ cartesianPriceSet P,
      (∀ i, p' i = (P i).min' (hP i) ∨ p' i = (P i).max' (hP i)) ∧
      logLogMaxMaxObj u μ p ≤ logLogMaxMaxObj u μ p' := by
  let c : Fin I → ℝ := fun i ↦
    μ i * (1 - u.beta i) + ∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i
  let p' : Fin I → ℝ := fun i ↦ if 0 ≤ c i then (P i).max' (hP i) else (P i).min' (hP i)
  refine ⟨p', mem_cartesianPriceSet_iff.mpr fun i ↦ ?_,
    fun i ↦ ?_, ?_⟩
  · dsimp [p']; split_ifs
    · exact Finset.max'_mem _ _
    · exact Finset.min'_mem _ _
  · dsimp [p']; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [logLogMaxMaxObj_eq_sum_coeff, logLogMaxMaxObj_eq_sum_coeff]
    have hsum :
        ∑ i : Fin I,
            (μ i * (1 - u.beta i) + ∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i) *
              Real.log (p i) ≤
          ∑ i : Fin I,
            (μ i * (1 - u.beta i) + ∑ j ∈ Finset.univ.erase i, μ j * u.gamma j i) *
              Real.log (p' i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpi := mem_cartesianPriceSet_iff.mp hp i
      change c i * Real.log (p i) ≤ c i * Real.log (p' i)
      dsimp [p']; split_ifs with hci
      · exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hPpos i _ hpi) (Finset.le_max' (P i) (p i) hpi)) hci
      · exact mul_le_mul_of_nonpos_left
          (Real.log_le_log (hPpos i _ (Finset.min'_mem (P i) (hP i)))
            (Finset.min'_le (P i) (p i) hpi)) (le_of_not_ge hci)
    exact add_le_add_right hsum _ |>.trans_eq' (by ring)

/-- Extremal price property for log-log separation: on any nonempty positive Cartesian price set
`P` with `0 < I`, there exists an optimal solution `(μ, p')` maximizing `logLogMaxMaxObj u` over
simplex weights `IsSimplexWeightOn` and `cartesianPriceSet P` such that every price `p' i` is
either `(P i).min'` or `(P i).max'`. -/
theorem exists_extremal_optimal_logLogMaxMax {I : ℕ} (hI : 0 < I) (u : DemandParams I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t) :
    ∃ μ p' : Fin I → ℝ,
      (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ ∧
      p' ∈ cartesianPriceSet P ∧
      (∀ i, p' i = (P i).min' (hP i) ∨ p' i = (P i).max' (hP i)) ∧
      (∀ μ' q, (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ' →
        q ∈ cartesianPriceSet P → logLogMaxMaxObj u μ' q ≤ logLogMaxMaxObj u μ p') := by
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  obtain ⟨pStar, hpStar, hmax⟩ :=
    (cartesianPriceSet P).exists_mem_eq_sup' hC_ne (fun p ↦ Real.log (logLogRevenue u p))
  have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  have hrev_eq : ∀ q ∈ cartesianPriceSet P,
      logLogRevenue u q = ∑ i : Fin I,
        Real.exp (u.alpha i + (1 - u.beta i) * Real.log (q i) +
          ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (q j)) := fun q hq ↦ by
    rw [logLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hq)]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring)
  obtain ⟨μStar, hμStar, hμStar_eq⟩ :=
    (isGreatest_biconjugateObj hI_ne
      (fun i ↦ u.alpha i + (1 - u.beta i) * Real.log (pStar i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (pStar j))).1
  have hopt : ∀ μ' q, (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ' →
      q ∈ cartesianPriceSet P → logLogMaxMaxObj u μ' q ≤ logLogMaxMaxObj u μStar pStar := by
    intro μ' q hμ' hq
    have h1 : logLogMaxMaxObj u μ' q ≤ Real.log (logLogRevenue u q) := by
      rw [hrev_eq q hq]; exact biconjugateObj_le_logSumExp hμ' _
    have h2 : Real.log (logLogRevenue u q) ≤ Real.log (logLogRevenue u pStar) :=
      hmax ▸ Finset.le_sup' (fun p ↦ Real.log (logLogRevenue u p)) hq
    have h3 : Real.log (logLogRevenue u pStar) = logLogMaxMaxObj u μStar pStar := by
      rw [hrev_eq pStar hpStar, logLogMaxMaxObj_def]; exact hμStar_eq.symm
    exact (h1.trans h2).trans_eq h3
  obtain ⟨p', hp', hext, hle⟩ := exists_extremal_le_logLogMaxMaxObj u hP hPpos μStar hpStar
  exact ⟨μStar, p', hμStar, hp', hext, fun μ' q hμ' hq ↦ (hopt μ' q hμ' hq).trans hle⟩

/-- Counterexample to the line 1624 prose expression $(1 - \beta_i + \sum_{j \ne i} \gamma_{j,i})$
in `proof_proposition:loglog_extremal` (`arXiv:2306.09659v2`, where lines 1621–1622 state the
exact coefficient $\mu_i (1 - \beta_i) + \sum_{j \ne i} \mu_j \gamma_{j,i}$): at $i = 0$, the
un-weighted prose expression is $+1 > 0$ (and $\mu_0 (1 - \beta_0 + \gamma_{1,0}) = +0.9 > 0$,
suggesting $p'_0 = 2$), whereas the true coefficient $\mu_0 (1 - \beta_0) + \mu_1 \gamma_{1,0}$
gives $-0.7 < 0$ and makes $p = (1, 1)$ strictly beat $p = (2, 1)$. -/
theorem loglog_extremal_proof_coeff_counterexample :
    let P : Fin 2 → Finset ℝ := fun _ ↦ {1, 2}
    let u : DemandParams 2 := ⟨![0, 0], ![2, 0], fun i j ↦ if i = 1 ∧ j = 0 then 2 else 0⟩
    let μ : Fin 2 → ℝ := ![9 / 10, 1 / 10]
    let publishedObj : (Fin 2 → ℝ) → ℝ := fun p ↦
      (∑ i : Fin 2, μ i * u.alpha i - ∑ i : Fin 2, μ i * Real.log (μ i)) +
        ∑ i : Fin 2,
          μ i * (1 - u.beta i + ∑ j ∈ Finset.univ.erase i, u.gamma j i) * Real.log (p i)
    (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn μ ∧
      ![1, 1] ∈ cartesianPriceSet P ∧ ![2, 1] ∈ cartesianPriceSet P ∧
      logLogMaxMaxObj u μ ![2, 1] < logLogMaxMaxObj u μ ![1, 1] ∧
      publishedObj ![1, 1] < publishedObj ![2, 1] := by
  intro P u μ publishedObj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨fun i _ ↦ by fin_cases i <;> norm_num [μ],
      by simp [μ, Fin.sum_univ_two]; norm_num⟩,
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P],
    mem_cartesianPriceSet_iff.mpr fun i ↦ by fin_cases i <;> simp [P], ?_, ?_⟩
  · rw [logLogMaxMaxObj_eq_sum_coeff, logLogMaxMaxObj_eq_sum_coeff]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.log_one, mul_zero, add_zero, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, μ, u]
    norm_num; linarith
  · dsimp [publishedObj]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.log_one, mul_zero, add_zero, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, μ, u]
    norm_num; linarith

/-- Explicit universal refutation of using the un-weighted line 1624 prose expression
$(1 - \beta_i + \sum_{j \ne i} \gamma_{j,i})$ (scaled by $\mu_i$, in contrast to the exact
coefficient $\mu_i (1 - \beta_i) + \sum_{j \ne i} \mu_j \gamma_{j,i}$ at lines 1621–1622 of
`arXiv:2306.09659v2`): even for $I \ge 2$, $\mu \in \Delta_{[I]}$, $\beta \ge 0$, and $p > 0$,
the resulting expression fails to equal `logLogMaxMaxObj u μ p`. -/
theorem not_logLog_extremal_of_published_coeff :
    ¬ (∀ (I : ℕ), 2 ≤ I → ∀ (u : DemandParams I) (μ p : Fin I → ℝ),
      (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ →
      (∀ i, 0 ≤ u.beta i) →
      (∀ i, 0 < p i) →
      logLogMaxMaxObj u μ p =
        (∑ i : Fin I, μ i * u.alpha i - ∑ i : Fin I, μ i * Real.log (μ i)) +
          ∑ i : Fin I,
            μ i * (1 - u.beta i + ∑ j ∈ Finset.univ.erase i, u.gamma j i) *
              Real.log (p i)) := by
  intro hclaim
  obtain ⟨hμ, _, _, hreal, hpub⟩ := loglog_extremal_proof_coeff_counterexample
  let u : DemandParams 2 := ⟨![0, 0], ![2, 0], fun i j ↦ if i = 1 ∧ j = 0 then 2 else 0⟩
  let μ : Fin 2 → ℝ := ![9 / 10, 1 / 10]
  have hbeta : ∀ i : Fin 2, 0 ≤ u.beta i := fun i ↦ by fin_cases i <;> norm_num [u]
  have h11 := hclaim 2 (by omega) u μ ![1, 1] hμ hbeta (fun i ↦ by fin_cases i <;> norm_num)
  have h21 := hclaim 2 (by omega) u μ ![2, 1] hμ hbeta (fun i ↦ by fin_cases i <;> norm_num)
  linarith

end SemiLogAndLogLogMIECP

/-! ### Section EC.4 (`sec:convexUcal_DRPO`): DRPO MIECP reformulations -/

section DRPOMIECP

private lemma log_sInf_eq_sInf_log {Θ : Type*} {U : Set Θ} (hU : U.Nonempty)
    {g : Θ → ℝ} (hg_pos : ∀ u ∈ U, 0 < g u)
    (hbdd_log : BddBelow ((fun u ↦ Real.log (g u)) '' U)) :
    Real.log (sInf (g '' U)) = sInf ((fun u ↦ Real.log (g u)) '' U) ∧ 0 < sInf (g '' U) := by
  have ⟨m, hm⟩ := hbdd_log
  have hge : ∀ u ∈ U, Real.exp m ≤ g u := fun u hu ↦
    (Real.exp_le_exp.mpr (hm ⟨u, hu, rfl⟩)).trans_eq (Real.exp_log (hg_pos u hu))
  have hbdd_g : BddBelow (g '' U) := ⟨Real.exp m, by
    rintro _ ⟨u, hu, rfl⟩; exact hge u hu⟩
  have hpos : 0 < sInf (g '' U) :=
    lt_of_lt_of_le (Real.exp_pos m) (le_csInf (hU.image g) (by
      rintro _ ⟨u, hu, rfl⟩; exact hge u hu))
  refine ⟨le_antisymm
    (le_csInf (hU.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      exact Real.log_le_log hpos (csInf_le hbdd_g ⟨u, hu, rfl⟩)))
    ?_, hpos⟩
  have hexp : Real.exp (sInf ((fun u ↦ Real.log (g u)) '' U)) ≤ sInf (g '' U) :=
    le_csInf (hU.image g) (by
      rintro _ ⟨u, hu, rfl⟩
      rw [← Real.exp_log (hg_pos u hu)]
      exact Real.exp_le_exp.mpr (csInf_le hbdd_log ⟨u, hu, rfl⟩))
  rw [← Real.log_exp (sInf ((fun u ↦ Real.log (g u)) '' U))]
  exact Real.log_le_log (Real.exp_pos _) hexp

/-- Log-transformation preserves argmax sets of the DRPO worst-case revenue whenever every slice
`inf_{u ∈ U} R(p, u)` is strictly positive on `P` (including at `pStar ∈ P`). -/
theorem isMaxOn_drpo_iff_log {E Θ : Type*} {P : Set E} {U : Set Θ} (hU : U.Nonempty)
    {R : E → Θ → ℝ} (hpos : ∀ p ∈ P, ∀ u ∈ U, 0 < R p u)
    (hbdd : ∀ p ∈ P, BddBelow ((fun u ↦ Real.log (R p u)) '' U))
    {pStar : E} (hpStar : pStar ∈ P) :
    IsMaxOn (fun p ↦ sInf ((fun u ↦ R p u) '' U)) P pStar ↔
      IsMaxOn (fun p ↦ sInf ((fun u ↦ Real.log (R p u)) '' U)) P pStar := by
  constructor
  · intro hmax p hp
    have hp1 := log_sInf_eq_sInf_log hU (hpos p hp) (hbdd p hp)
    have hp2 := log_sInf_eq_sInf_log hU (hpos pStar hpStar) (hbdd pStar hpStar)
    change sInf ((fun u ↦ Real.log (R p u)) '' U) ≤
      sInf ((fun u ↦ Real.log (R pStar u)) '' U)
    rw [← hp1.1, ← hp2.1]; exact Real.log_le_log hp1.2 (hmax hp)
  · intro hmax p hp
    have hp1 := log_sInf_eq_sInf_log hU (hpos p hp) (hbdd p hp)
    have hp2 := log_sInf_eq_sInf_log hU (hpos pStar hpStar) (hbdd pStar hpStar)
    have hlog := hmax hp
    change sInf ((fun u ↦ Real.log (R p u)) '' U) ≤
      sInf ((fun u ↦ Real.log (R pStar u)) '' U) at hlog
    rw [← hp1.1, ← hp2.1] at hlog
    exact (Real.log_le_log_iff hp1.2 hp2.2).mp hlog

private lemma drpo_biconjugate_minimax_helper {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (R : (Fin I → ℝ) → DemandParams I → ℝ)
    (v : (Fin I → ℝ) → Fin I → DemandParams I → ℝ)
    (hR_exp : ∀ p ∈ cartesianPriceSet P, ∀ u : DemandParams I,
      R p u = ∑ i : Fin I, Real.exp (v p i u))
    (hv_cont : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I, Continuous (fun u ↦ v p i u))
    (hv_aff : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I, ∀ u₁ u₂ : DemandParams I, ∀ a b : ℝ,
      a + b = 1 → v p i (a • u₁ + b • u₂) = a * v p i u₁ + b * v p i u₂)
    (hv_bdd : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I, BddBelow ((fun u ↦ v p i u) '' U)) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U R) =
      sSup ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
          sInf ((fun u ↦ biconjugateObj Finset.univ (fun i ↦ v q.1 i u) q.2) '' U)) ''
        ((cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ})) := by
  have : Nonempty (Fin I) := ⟨⟨0, hI⟩⟩
  have hC_ne : (cartesianPriceSet P).Nonempty := cartesianPriceSet_nonempty_iff.mpr hP
  have hI_ne : (Finset.univ : Finset (Fin I)).Nonempty := Finset.univ_nonempty
  let i₀ : Fin I := ⟨0, hI⟩
  have hR_pos : ∀ p ∈ cartesianPriceSet P, ∀ u ∈ U, 0 < R p u := fun p hp u _ ↦
    by rw [hR_exp p hp u]; exact Finset.sum_exp_pos hI_ne _
  have hlog_bdd : ∀ p ∈ cartesianPriceSet P, BddBelow ((fun u ↦ Real.log (R p u)) '' U) := by
    intro p hp; obtain ⟨b, hb⟩ := hv_bdd p hp i₀
    refine ⟨b, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change b ≤ Real.log (R p u)
    rw [hR_exp p hp u]
    exact (hb ⟨u, hu, rfl⟩).trans (Finset.le_logSumExp (fun i ↦ v p i u) (Finset.mem_univ i₀))
  have hlog_drpo :
      Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U R) =
        sSup ((fun p ↦ sInf ((fun u ↦ Real.log (R p u)) '' U)) ''
          (cartesianPriceSet P : Set (Fin I → ℝ))) := by
    rw [drpoParamValue_def]
    obtain ⟨pStar, hpStar, hmax⟩ := (cartesianPriceSet P).exists_mem_eq_sup' hC_ne
      (fun p ↦ sInf ((fun u ↦ R p u) '' U))
    have hsup_R : sSup ((fun p ↦ sInf ((fun u ↦ R p u) '' U)) ''
        (cartesianPriceSet P : Set (Fin I → ℝ))) = sInf ((fun u ↦ R pStar u) '' U) :=
      le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image _) (by
        rintro _ ⟨p, hp, rfl⟩
        exact hmax ▸ Finset.le_sup' (fun q ↦ sInf ((fun u ↦ R q u) '' U)) hp))
        (le_csSup ((cartesianPriceSet P).finite_toSet.image _).bddAbove ⟨pStar, hpStar, rfl⟩)
    have hsup_log : sSup ((fun p ↦ sInf ((fun u ↦ Real.log (R p u)) '' U)) ''
        (cartesianPriceSet P : Set (Fin I → ℝ))) =
        sInf ((fun u ↦ Real.log (R pStar u)) '' U) :=
      le_antisymm (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image _) (by
        rintro _ ⟨p, hp, rfl⟩
        have hp1 := log_sInf_eq_sInf_log hU_ne (hR_pos p hp) (hlog_bdd p hp)
        have hp2 := log_sInf_eq_sInf_log hU_ne (hR_pos pStar hpStar) (hlog_bdd pStar hpStar)
        change sInf ((fun u ↦ Real.log (R p u)) '' U) ≤
          sInf ((fun u ↦ Real.log (R pStar u)) '' U)
        rw [← hp1.1, ← hp2.1]
        exact Real.log_le_log hp1.2
          (hmax ▸ Finset.le_sup' (fun q ↦ sInf ((fun u ↦ R q u) '' U)) hp)))
        (le_csSup ((cartesianPriceSet P).finite_toSet.image _).bddAbove ⟨pStar, hpStar, rfl⟩)
    rw [hsup_R, hsup_log]
    exact (log_sInf_eq_sInf_log hU_ne (hR_pos pStar hpStar) (hlog_bdd pStar hpStar)).1
  have hbdd_slice : ∀ p ∈ cartesianPriceSet P,
      ∀ μ ∈ PaperLib.ProbabilityTheory.discreteSimplex (Fin I),
      BddBelow ((fun u ↦ biconjugateObj Finset.univ (fun i ↦ v p i u) μ) '' U) := by
    intro p hp μ hμ; rw [PaperLib.ProbabilityTheory.mem_discreteSimplex_iff] at hμ
    choose b hb using fun i ↦ hv_bdd p hp i
    refine ⟨∑ i : Fin I, μ i * b i - ∑ i : Fin I, μ i * Real.log (μ i), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hb i ⟨u, hu, rfl⟩) (hμ.1 i)) _
  have hswap : ∀ p ∈ cartesianPriceSet P,
      sInf ((fun u ↦ Real.log (R p u)) '' U) =
        sSup ((fun μ ↦ sInf ((fun u ↦ biconjugateObj Finset.univ (fun i ↦ v p i u) μ) '' U)) ''
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ}) := by
    intro p hp
    let Y : Set (Fin I → ℝ) := PaperLib.ProbabilityTheory.discreteSimplex (Fin I)
    let L : DemandParams I → (Fin I → ℝ) → ℝ := fun u μ ↦
      biconjugateObj Finset.univ (fun i ↦ v p i u) μ
    have hqconv : ∀ μ ∈ Y, QuasiconvexOn ℝ U (fun u ↦ L u μ) := fun μ _ ↦ by
      have hconv : ConvexOn ℝ U (fun u ↦ L u μ) := ⟨hU_conv, fun u₁ _ u₂ _ a b _ _ hab ↦ by
        simp only [L, biconjugateObj_def, smul_eq_mul]
        have hsum_aff : ∑ i : Fin I, μ i * v p i (a • u₁ + b • u₂) =
            a * (∑ i : Fin I, μ i * v p i u₁) + b * (∑ i : Fin I, μ i * v p i u₂) := by
          simp_rw [hv_aff p hp _ u₁ u₂ a b hab, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hent : ∑ s : Fin I, μ s * Real.log (μ s) =
            a * (∑ s : Fin I, μ s * Real.log (μ s)) +
              b * (∑ s : Fin I, μ s * Real.log (μ s)) := by
          calc ∑ s : Fin I, μ s * Real.log (μ s)
              = (a + b) * ∑ s : Fin I, μ s * Real.log (μ s) := by rw [hab, one_mul]
            _ = a * (∑ s : Fin I, μ s * Real.log (μ s)) +
                  b * (∑ s : Fin I, μ s * Real.log (μ s)) := add_mul a b _
        rw [hsum_aff]
        linarith⟩
      exact hconv.quasiconvexOn
    have hsion := Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn hU_ne
      PaperLib.ProbabilityTheory.nonempty_discreteSimplex
      PaperLib.ProbabilityTheory.isCompact_discreteSimplex
      (hbdd_slice p hp)
      (fun μ _ ↦ ((continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul
          (hv_cont p hp i)).sub continuous_const).continuousOn.lowerSemicontinuousOn)
      hqconv
      (fun u _ ↦ (continuous_biconjugateObj Finset.univ
        (fun i ↦ v p i u)).continuousOn.upperSemicontinuousOn)
      (fun u _ ↦ by
        rw [PaperLib.ProbabilityTheory.discreteSimplex_def]
        exact (concaveOn_biconjugateObj Finset.univ (fun i ↦ v p i u)).quasiconcaveOn)
    have hminimax_eq :
        GameTheory.minimaxValue U Y L = sInf ((fun u ↦ Real.log (R p u)) '' U) := by
      rw [GameTheory.minimaxValue_def]
      refine congrArg sInf (Set.ext fun r ↦ ?_); simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, h⟩
        refine ⟨u, hu, ?_⟩
        rw [hR_exp p hp u, ← h]
        dsimp only [Y]
        rw [PaperLib.ProbabilityTheory.discreteSimplex_def]
        exact (isGreatest_biconjugateObj hI_ne _).csSup_eq.symm
      · rintro ⟨u, hu, h⟩
        refine ⟨u, hu, ?_⟩
        rw [← h, hR_exp p hp u]
        dsimp only [Y]
        rw [PaperLib.ProbabilityTheory.discreteSimplex_def]
        exact (isGreatest_biconjugateObj hI_ne _).csSup_eq
    exact (hminimax_eq.symm.trans hsion.symm).trans
      (by rw [GameTheory.maximinValue_def, PaperLib.ProbabilityTheory.discreteSimplex_def])
  have ⟨u₀, hu₀⟩ := hU_ne
  have ⟨p₀, hp₀⟩ := hC_ne
  obtain ⟨μ₀, hμ₀⟩ := PaperLib.ProbabilityTheory.nonempty_discreteSimplex (α := Fin I)
  rw [PaperLib.ProbabilityTheory.discreteSimplex_def] at hμ₀
  let dom : Set ((Fin I → ℝ) × (Fin I → ℝ)) :=
    (cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
      {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ}
  let B : ℝ := (cartesianPriceSet P).sup' hC_ne (fun p ↦ Real.log (R p u₀))
  have hbdd_pair : BddAbove ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
      sInf ((fun u ↦ biconjugateObj Finset.univ (fun i ↦ v q.1 i u) q.2) '' U)) '' dom) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨p, μ⟩, ⟨hp, hμ⟩, rfl⟩
    have hle_u₀ := csInf_le
      (hbdd_slice p hp μ
        (PaperLib.ProbabilityTheory.mem_discreteSimplex_iff_isSimplexWeightOn.mpr hμ))
      ⟨u₀, hu₀, rfl⟩
    have hle_log : biconjugateObj Finset.univ (fun i ↦ v p i u₀) μ ≤ Real.log (R p u₀) :=
      by rw [hR_exp p hp u₀]; exact biconjugateObj_le_logSumExp hμ _
    exact (hle_u₀.trans hle_log).trans (Finset.le_sup' (fun q ↦ Real.log (R q u₀)) hp)
  rw [hlog_drpo]
  refine le_antisymm
    (csSup_le ((Finset.coe_nonempty.mpr hC_ne).image _) (by
      rintro _ ⟨p, hp, rfl⟩
      change sInf ((fun u ↦ Real.log (R p u)) '' U) ≤ _
      rw [hswap p hp]
      exact csSup_le ⟨_, μ₀, hμ₀, rfl⟩ (by
        rintro _ ⟨μ, hμ, rfl⟩
        exact le_csSup hbdd_pair ⟨(p, μ), ⟨hp, hμ⟩, rfl⟩)))
    (csSup_le ⟨_, (p₀, μ₀), ⟨hp₀, hμ₀⟩, rfl⟩ (by
      rintro _ ⟨⟨p, μ⟩, ⟨hp, hμ⟩, rfl⟩
      have hle_p : sInf ((fun u ↦ biconjugateObj Finset.univ (fun i ↦ v p i u) μ) '' U) ≤
          sInf ((fun u ↦ Real.log (R p u)) '' U) := by
        rw [hswap p hp]
        exact le_csSup ⟨B, by
          rintro _ ⟨μ', hμ', rfl⟩
          have h1 := csInf_le
            (hbdd_slice p hp μ'
              (PaperLib.ProbabilityTheory.mem_discreteSimplex_iff_isSimplexWeightOn.mpr hμ'))
            ⟨u₀, hu₀, rfl⟩
          have h2 : biconjugateObj Finset.univ (fun i ↦ v p i u₀) μ' ≤ Real.log (R p u₀) :=
            by rw [hR_exp p hp u₀]; exact biconjugateObj_le_logSumExp hμ' _
          exact (h1.trans h2).trans (Finset.le_sup' (fun q ↦ Real.log (R q u₀)) hp)⟩ ⟨μ, hμ, rfl⟩
      exact hle_p.trans
        (le_csSup ((cartesianPriceSet P).finite_toSet.image _).bddAbove ⟨p, hp, rfl⟩)))

private lemma semiLog_pred_cont {I : ℕ} (p : Fin I → ℝ) (i : Fin I) :
    Continuous (fun u : DemandParams I ↦
      u.alpha i + Real.log (p i) - u.beta i * p i +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) :=
  (((continuous_apply i).comp DemandParams.continuous_alpha).add continuous_const |>.sub
    (((continuous_apply i).comp DemandParams.continuous_beta).mul continuous_const)).add
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp DemandParams.continuous_gamma)).mul
        continuous_const)

private lemma semiLog_pred_aff {I : ℕ} (p : Fin I → ℝ) (i : Fin I)
    (u₁ u₂ : DemandParams I) (a b : ℝ) (hab : a + b = 1) :
    (a • u₁ + b • u₂).alpha i + Real.log (p i) - (a • u₁ + b • u₂).beta i * p i +
        ∑ j ∈ Finset.univ.erase i, (a • u₁ + b • u₂).gamma i j * p j =
      a * (u₁.alpha i + Real.log (p i) - u₁.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u₁.gamma i j * p j) +
        b * (u₂.alpha i + Real.log (p i) - u₂.beta i * p i +
          ∑ j ∈ Finset.univ.erase i, u₂.gamma i j * p j) := by
  have hgam :
      ∑ j ∈ Finset.univ.erase i, (a • u₁ + b • u₂).gamma i j * p j =
        a * ∑ j ∈ Finset.univ.erase i, u₁.gamma i j * p j +
          b * ∑ j ∈ Finset.univ.erase i, u₂.gamma i j * p j := by
    simp only [DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlog : Real.log (p i) = a * Real.log (p i) + b * Real.log (p i) := by
    calc Real.log (p i) = (a + b) * Real.log (p i) := by rw [hab, one_mul]
      _ = a * Real.log (p i) + b * Real.log (p i) := add_mul a b _
  simp only [DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
    DemandParams.smul_beta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hgam]; linarith

private lemma logLog_pred_cont {I : ℕ} (p : Fin I → ℝ) (i : Fin I) :
    Continuous (fun u : DemandParams I ↦
      u.alpha i + (1 - u.beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) := by
  have h1 : (fun u : DemandParams I ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
      ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) =
      fun u ↦ u.alpha i + Real.log (p i) - u.beta i * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j) := funext fun _ ↦ by ring
  rw [h1]
  exact (((continuous_apply i).comp DemandParams.continuous_alpha).add continuous_const |>.sub
    (((continuous_apply i).comp DemandParams.continuous_beta).mul continuous_const)).add
    (continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp DemandParams.continuous_gamma)).mul
        continuous_const)

private lemma logLog_pred_aff {I : ℕ} (p : Fin I → ℝ) (i : Fin I)
    (u₁ u₂ : DemandParams I) (a b : ℝ) (hab : a + b = 1) :
    (a • u₁ + b • u₂).alpha i + (1 - (a • u₁ + b • u₂).beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, (a • u₁ + b • u₂).gamma i j * Real.log (p j) =
      a * (u₁.alpha i + (1 - u₁.beta i) * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u₁.gamma i j * Real.log (p j)) +
        b * (u₂.alpha i + (1 - u₂.beta i) * Real.log (p i) +
          ∑ j ∈ Finset.univ.erase i, u₂.gamma i j * Real.log (p j)) := by
  have hgam :
      ∑ j ∈ Finset.univ.erase i, (a • u₁ + b • u₂).gamma i j * Real.log (p j) =
        a * ∑ j ∈ Finset.univ.erase i, u₁.gamma i j * Real.log (p j) +
          b * ∑ j ∈ Finset.univ.erase i, u₂.gamma i j * Real.log (p j) := by
    simp only [DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hlog : Real.log (p i) = a * Real.log (p i) + b * Real.log (p i) := by
    calc Real.log (p i) = (a + b) * Real.log (p i) := by rw [hab, one_mul]
      _ = a * Real.log (p i) + b * Real.log (p i) := add_mul a b _
  simp only [DemandParams.add_alpha, DemandParams.smul_alpha, DemandParams.add_beta,
    DemandParams.smul_beta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_mul, one_mul]
  rw [hgam]; linarith

/-- Semi-log DRPO minimax reformulation: swaps the inner minimization over convex `U` and
maximization over $\mu \in \Delta_{[I]}$ via Sion's minimax theorem. -/
theorem drpo_semilog_biconjugate_minimax {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I,
      BddBelow ((fun u : DemandParams I ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) '' U)) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ semiLogRevenue u p)) =
      sSup ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
          sInf ((fun u ↦ semiLogBiconjugateKernel u q.2 q.1) '' U)) ''
        ((cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ})) := by
  simpa only [semiLogBiconjugateKernel_def] using
    drpo_biconjugate_minimax_helper hI hP hU_ne hU_conv
      (fun p u ↦ semiLogRevenue u p)
      (fun p i u ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j)
      (fun p hp u ↦ semiLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp))
      (fun p _ i ↦ semiLog_pred_cont p i) (fun p _ i ↦ semiLog_pred_aff p i) hbdd

/-- Compact-uncertainty specialization of `drpo_semilog_biconjugate_minimax`. -/
theorem drpo_semilog_biconjugate_minimax_of_isCompact {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hUc : IsCompact U) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ semiLogRevenue u p)) =
      sSup ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
          sInf ((fun u ↦ semiLogBiconjugateKernel u q.2 q.1) '' U)) ''
        ((cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ})) :=
  drpo_semilog_biconjugate_minimax hI hP hPpos hU_ne hU_conv fun p _ i ↦
    (hUc.image_of_continuousOn (semiLog_pred_cont p i).continuousOn).bddBelow

/-- Bridge from `drpo_semilog_biconjugate_minimax` to the robust semi-log MIECP over
`SimplexLinearizationFeasible Finset.univ P`. -/
theorem drpo_semilog_eq_miecP {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I,
      BddBelow ((fun u : DemandParams I ↦ u.alpha i + Real.log (p i) - u.beta i * p i +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * p j) '' U)) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ semiLogRevenue u p)) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        z = sInf ((fun u ↦ semiLogMIECPObj u P μ w) '' U)} := by
  rw [drpo_semilog_biconjugate_minimax hI hP hPpos hU_ne hU_conv hbdd]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_image, Set.mem_prod, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, μ⟩, ⟨hp, hμ⟩, rfl⟩
    refine ⟨μ, priceIndicator p, simplexLinVar μ p, simplexLinearizationFeasible_of_mem hμ hp, ?_⟩
    exact congrArg sInf (Set.ext fun r ↦ by
      simp only [Set.mem_image, semiLogMIECPObj_of_mem _ μ hp])
  · rintro ⟨μ, x, w, hfeas, rfl⟩
    obtain ⟨p, hp, heq⟩ := semiLogMIECPObj_eq_kernel_of_feasible hfeas
    refine ⟨(p, μ), ⟨hp, hfeas.1⟩, ?_⟩
    exact congrArg sInf (Set.ext fun r ↦ by simp only [Set.mem_image, heq])

/-- Compact-uncertainty specialization of `drpo_semilog_eq_miecP`. -/
theorem drpo_semilog_eq_miecP_of_isCompact {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hUc : IsCompact U) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ semiLogRevenue u p)) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        z = sInf ((fun u ↦ semiLogMIECPObj u P μ w) '' U)} :=
  drpo_semilog_eq_miecP hI hP hPpos hU_ne hU_conv fun p _ i ↦
    (hUc.image_of_continuousOn (semiLog_pred_cont p i).continuousOn).bddBelow

/-- Log-log DRPO minimax reformulation: swaps the inner minimization over convex `U` and
maximization over $\mu \in \Delta_{[I]}$ via Sion's minimax theorem. -/
theorem drpo_loglog_biconjugate_minimax {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I,
      BddBelow ((fun u : DemandParams I ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) '' U)) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ logLogRevenue u p)) =
      sSup ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
          sInf ((fun u ↦ logLogMaxMaxObj u q.2 q.1) '' U)) ''
        ((cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ})) := by
  simpa only [logLogMaxMaxObj_def] using
    drpo_biconjugate_minimax_helper hI hP hU_ne hU_conv
      (fun p u ↦ logLogRevenue u p)
      (fun p i u ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j))
      (fun p hp u ↦ by
        rw [logLogRevenue_eq_sum_exp u (pos_of_mem_cartesianPriceSet hPpos hp)]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg Real.exp (by ring))
      (fun p _ i ↦ logLog_pred_cont p i)
      (fun p _ i ↦ logLog_pred_aff p i)
      hbdd

/-- Compact-uncertainty specialization of `drpo_loglog_biconjugate_minimax`. -/
theorem drpo_loglog_biconjugate_minimax_of_isCompact {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hUc : IsCompact U) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ logLogRevenue u p)) =
      sSup ((fun q : (Fin I → ℝ) × (Fin I → ℝ) ↦
          sInf ((fun u ↦ logLogMaxMaxObj u q.2 q.1) '' U)) ''
        ((cartesianPriceSet P : Set (Fin I → ℝ)) ×ˢ
          {μ | (Finset.univ : Finset (Fin I)).IsSimplexWeightOn μ})) :=
  drpo_loglog_biconjugate_minimax hI hP hPpos hU_ne hU_conv fun p _ i ↦
    (hUc.image_of_continuousOn (logLog_pred_cont p i).continuousOn).bddBelow

/-- Bridge from `drpo_loglog_biconjugate_minimax` to the robust log-log MIECP over
`SimplexLinearizationFeasible Finset.univ P`. -/
theorem drpo_loglog_eq_miecP {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U)
    (hbdd : ∀ p ∈ cartesianPriceSet P, ∀ i : Fin I,
      BddBelow ((fun u : DemandParams I ↦ u.alpha i + (1 - u.beta i) * Real.log (p i) +
        ∑ j ∈ Finset.univ.erase i, u.gamma i j * Real.log (p j)) '' U)) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ logLogRevenue u p)) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        z = sInf ((fun u ↦ logLogMIECPObj u P μ w) '' U)} := by
  rw [drpo_loglog_biconjugate_minimax hI hP hPpos hU_ne hU_conv hbdd]
  refine congrArg sSup (Set.ext fun z ↦ ?_)
  simp only [Set.mem_image, Set.mem_prod, Finset.mem_coe, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, μ⟩, ⟨hp, hμ⟩, rfl⟩
    refine ⟨μ, priceIndicator p, simplexLinVar μ p, simplexLinearizationFeasible_of_mem hμ hp, ?_⟩
    exact congrArg sInf (Set.ext fun r ↦ by
      simp only [Set.mem_image, logLogMIECPObj_of_mem _ μ hp])
  · rintro ⟨μ, x, w, hfeas, rfl⟩
    obtain ⟨p, hp, heq⟩ := logLogMIECPObj_eq_kernel_of_feasible hfeas
    refine ⟨(p, μ), ⟨hp, hfeas.1⟩, ?_⟩
    exact congrArg sInf (Set.ext fun r ↦ by simp only [Set.mem_image, heq])

/-- Compact-uncertainty specialization of `drpo_loglog_eq_miecP`. -/
theorem drpo_loglog_eq_miecP_of_isCompact {I : ℕ} (hI : 0 < I)
    {P : Fin I → Finset ℝ} (hP : ∀ i, (P i).Nonempty) (hPpos : ∀ i, ∀ t ∈ P i, 0 < t)
    {U : Set (DemandParams I)} (hU_ne : U.Nonempty) (hU_conv : Convex ℝ U) (hUc : IsCompact U) :
    Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin I → ℝ)) U
        (fun p u ↦ logLogRevenue u p)) =
      sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        z = sInf ((fun u ↦ logLogMIECPObj u P μ w) '' U)} :=
  drpo_loglog_eq_miecP hI hP hPpos hU_ne hU_conv fun p _ i ↦
    (hUc.image_of_continuousOn (logLog_pred_cont p i).continuousOn).bddBelow

end DRPOMIECP

/-! ### Non-degenerate two-product joint-hypothesis witnesses -/

section NonDegenerateWitnesses

private lemma segment_demandParams_props {I : ℕ} (u₁ u₂ : DemandParams I) :
    let U : Set (DemandParams I) := (fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc 0 1
    U.Nonempty ∧ Convex ℝ U ∧ IsCompact U ∧ u₁ ∈ U ∧ u₂ ∈ U := by
  intro U
  let f : ℝ → DemandParams I := fun t ↦ (1 - t) • u₁ + t • u₂
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hu₁ : u₁ ∈ U := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hu₂ : u₂ ∈ U := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  have hconv : Convex ℝ U := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, convex_Icc (0 : ℝ) 1 ht₁ ht₂ ha hb hab, ?_⟩
    dsimp [f]
    refine DemandParams.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      (funext fun i ↦ funext fun j ↦ ?_)
    · simp only [DemandParams.add_alpha, DemandParams.smul_alpha, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc (1 - (a * t₁ + b * t₂)) * u₁.alpha i + (a * t₁ + b * t₂) * u₂.alpha i
          = (a + b - (a * t₁ + b * t₂)) * u₁.alpha i + (a * t₁ + b * t₂) * u₂.alpha i := by
            rw [hab]
        _ = a * ((1 - t₁) * u₁.alpha i + t₁ * u₂.alpha i) +
            b * ((1 - t₂) * u₁.alpha i + t₂ * u₂.alpha i) := by ring
    · simp only [DemandParams.add_beta, DemandParams.smul_beta, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc (1 - (a * t₁ + b * t₂)) * u₁.beta i + (a * t₁ + b * t₂) * u₂.beta i
          = (a + b - (a * t₁ + b * t₂)) * u₁.beta i + (a * t₁ + b * t₂) * u₂.beta i := by
            rw [hab]
        _ = a * ((1 - t₁) * u₁.beta i + t₁ * u₂.beta i) +
            b * ((1 - t₂) * u₁.beta i + t₂ * u₂.beta i) := by ring
    · simp only [DemandParams.add_gamma, DemandParams.smul_gamma, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      calc (1 - (a * t₁ + b * t₂)) * u₁.gamma i j + (a * t₁ + b * t₂) * u₂.gamma i j
          = (a + b - (a * t₁ + b * t₂)) * u₁.gamma i j + (a * t₁ + b * t₂) * u₂.gamma i j := by
            rw [hab]
        _ = a * ((1 - t₁) * u₁.gamma i j + t₁ * u₂.gamma i j) +
            b * ((1 - t₂) * u₁.gamma i j + t₂ * u₂.gamma i j) := by ring
  exact ⟨⟨u₁, hu₁⟩, hconv, isCompact_Icc.image hf_cont, hu₁, hu₂⟩

/-- Concrete non-degenerate two-product witness instantiating `semiLogNominal_log_eq_miecP` on
`P 0 = {1, 2}` and `P 1 = {1, 2}`. -/
theorem semiLogNominal_log_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {1, 2}]
    let u : DemandParams 2 := ⟨![1, 2], ![1, 3 / 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    (∀ i, (P i).card = 2) ∧
      Real.log (sSup ((fun p ↦ semiLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = semiLogMIECPObj u P μ w} ∧
      ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        Real.exp (semiLogMIECPObj u P μ w) =
          sSup ((fun p ↦ semiLogRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ))) := by
  intro P u
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i <;> simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by fin_cases i <;> exact ⟨1, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i <;> rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
  exact ⟨hcard, semiLogNominal_log_eq_miecP (by omega) u hP hPpos⟩

/-- Concrete non-degenerate two-product witness instantiating `logLogNominal_log_eq_miecP` on
`P 0 = {1, 2}` and `P 1 = {2, 3}`. -/
theorem logLogNominal_log_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u : DemandParams 2 := ⟨![1, 2], ![3 / 2, 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    (∀ i, (P i).card = 2) ∧
      Real.log (sSup ((fun p ↦ logLogRevenue u p) ''
          (cartesianPriceSet P : Set (Fin 2 → ℝ)))) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = logLogMIECPObj u P μ w} ∧
      ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
        Real.exp (logLogMIECPObj u P μ w) =
          sSup ((fun p ↦ logLogRevenue u p) '' (cartesianPriceSet P : Set (Fin 2 → ℝ))) := by
  intro P u
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i
    · simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
    · simp [P, Finset.card_pair (by norm_num : (2 : ℝ) ≠ 3)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num
  exact ⟨hcard, logLogNominal_log_eq_miecP (by omega) u hP hPpos⟩

/-- Concrete non-degenerate two-product witness instantiating
`exists_extremal_optimal_logLogMaxMax` on `P 0 = {1, 2, 3}` and `P 1 = {2, 3, 4}`. -/
theorem exists_extremal_optimal_logLogMaxMax_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2, 3}, {2, 3, 4}]
    let u : DemandParams 2 := ⟨![1, 2], ![3 / 2, 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    ∃ (hP : ∀ i, (P i).Nonempty) (μ p' : Fin 2 → ℝ),
      (∀ i, 2 ≤ (P i).card) ∧
      (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn μ ∧
      p' ∈ cartesianPriceSet P ∧
      (∀ i, p' i = (P i).min' (hP i) ∨ p' i = (P i).max' (hP i)) ∧
      (∀ μ' q, (Finset.univ : Finset (Fin 2)).IsSimplexWeightOn μ' →
        q ∈ cartesianPriceSet P → logLogMaxMaxObj u μ' q ≤ logLogMaxMaxObj u μ p') := by
  intro P u
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  have hcard : ∀ i, 2 ≤ (P i).card := fun i ↦ by
    fin_cases i
    · exact Finset.one_lt_card.mpr ⟨1, by simp [P], 2, by simp [P], by norm_num⟩
    · exact Finset.one_lt_card.mpr ⟨2, by simp [P], 3, by simp [P], by norm_num⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl <;> norm_num
  obtain ⟨μ, p', hμ, hp', hext, hopt⟩ :=
    exists_extremal_optimal_logLogMaxMax (by omega) u hP hPpos
  exact ⟨hP, μ, p', hcard, hμ, hp', hext, hopt⟩

/-- Concrete non-degenerate two-product witness instantiating `drpo_semilog_eq_miecP_of_isCompact`
on `P 0 = {1, 2}`, `P 1 = {2, 3}`, and a non-singleton compact convex segment `U`. -/
theorem drpo_semilog_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u₁ : DemandParams 2 := ⟨![1, 2], ![1, 3 / 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    let u₂ : DemandParams 2 := ⟨![2, 1], ![3 / 2, 1], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let U : Set (DemandParams 2) := (fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc 0 1
    (∀ i, (P i).card = 2) ∧ u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧
      Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin 2 → ℝ)) U
          (fun p u ↦ semiLogRevenue u p)) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = sInf ((fun u ↦ semiLogMIECPObj u P μ w) '' U)} := by
  intro P u₁ u₂ U
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i
    · simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
    · simp [P, Finset.card_pair (by norm_num : (2 : ℝ) ≠ 3)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num
  obtain ⟨hU_ne, hU_conv, hUc, hu₁, hu₂⟩ := segment_demandParams_props u₁ u₂
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h0 := congrArg (fun u ↦ u.alpha 0) h
    norm_num [u₁, u₂] at h0
  exact ⟨hcard, hu₁, hu₂, hne,
    drpo_semilog_eq_miecP_of_isCompact (by omega) hP hPpos hU_ne hU_conv hUc⟩

/-- Concrete non-degenerate two-product witness instantiating `drpo_loglog_eq_miecP_of_isCompact`
on `P 0 = {1, 2}`, `P 1 = {2, 3}`, and a non-singleton compact convex segment `U`. -/
theorem drpo_loglog_eq_miecP_witness :
    let P : Fin 2 → Finset ℝ := ![{1, 2}, {2, 3}]
    let u₁ : DemandParams 2 := ⟨![1, 2], ![3 / 2, 2], fun i j ↦ if i ≠ j then 1 / 4 else 0⟩
    let u₂ : DemandParams 2 := ⟨![2, 1], ![2, 3 / 2], fun i j ↦ if i ≠ j then 1 / 2 else 0⟩
    let U : Set (DemandParams 2) := (fun t : ℝ ↦ (1 - t) • u₁ + t • u₂) '' Set.Icc 0 1
    (∀ i, (P i).card = 2) ∧ u₁ ∈ U ∧ u₂ ∈ U ∧ u₁ ≠ u₂ ∧
      Real.log (drpoParamValue (cartesianPriceSet P : Set (Fin 2 → ℝ)) U
          (fun p u ↦ logLogRevenue u p)) =
        sSup {z : ℝ | ∃ μ x w, SimplexLinearizationFeasible Finset.univ P μ x w ∧
          z = sInf ((fun u ↦ logLogMIECPObj u P μ w) '' U)} := by
  intro P u₁ u₂ U
  have hcard : ∀ i, (P i).card = 2 := fun i ↦ by
    fin_cases i
    · simp [P, Finset.card_pair (by norm_num : (1 : ℝ) ≠ 2)]
    · simp [P, Finset.card_pair (by norm_num : (2 : ℝ) ≠ 3)]
  have hP : ∀ i, (P i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp [P]⟩
    · exact ⟨2, by simp [P]⟩
  have hPpos : ∀ i, ∀ t ∈ P i, 0 < t := fun i t ht ↦ by
    fin_cases i
    · rcases (by simpa [P] using ht : t = 1 ∨ t = 2) with rfl | rfl <;> norm_num
    · rcases (by simpa [P] using ht : t = 2 ∨ t = 3) with rfl | rfl <;> norm_num
  obtain ⟨hU_ne, hU_conv, hUc, hu₁, hu₂⟩ := segment_demandParams_props u₁ u₂
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have h0 := congrArg (fun u ↦ u.alpha 0) h
    norm_num [u₁, u₂] at h0
  exact ⟨hcard, hu₁, hu₂, hne,
    drpo_loglog_eq_miecP_of_isCompact (by omega) hP hPpos hU_ne hU_conv hUc⟩

end NonDegenerateWitnesses

end Papers.arxiv_2306_09659
