module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.AnovaConvergence
public import Papers.arxiv_2301_13177.NonAnovaLower

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Pi
import all Papers.arxiv_2301_13177.CostAndComplexity
import all Papers.arxiv_2301_13177.NonAnovaLower

/-!
# Non-ANOVA Convergence Rates, Sharp Error Repair, and Comparison (`Prop:low_bound_non-ANOVA`)

This module completes Section 4 of Harsha, Gnewuch, and Wnuk (`arXiv:2301.13177`) under standard
Lean axioms:

- Re-indexed optimal linear algorithm $\mathcal{A}_{\varepsilon,
  \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}$ (`scaledAnovaOptLinAlgo`) realized on
  $H_{\boldsymbol{\gamma}}$ together with its exact NSS cost (`scaledAnovaOpt_cost_eq`) and
  subspace preservation identity (`scaledAnovaOptLinAlgo_eval_compIncl`);
- Sharp repaired worst-case error bound
  $e(\mathcal{A}_{\varepsilon, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}},
  \mathcal{S}, H_{\boldsymbol{\gamma}}) \le \sqrt{C_{\boldsymbol{\gamma}}} \varepsilon$
  (`scaledAnovaOpt_worstCaseError_le_mul_sqrt`);
- Rescaled $\varepsilon$-accurate algorithm $\mathcal{A}_{\varepsilon /
  \sqrt{C_{\boldsymbol{\gamma}}}, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}$
  (`scaledAnovaOptRescaled`) achieving worst-case error $\le \varepsilon$;
- Non-ANOVA convergence rate lower bound (`nonAnova_convRate_ge`, `Prop:low_bound_non-ANOVA`)
  $\min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
  (d_{\boldsymbol{\gamma}}^{\mathrm{low}} - 1) / (2(1 + s)) \} \le r_\infty$;
- Strict separation corollary (`anova_strictly_better_than_nonAnova`, `cor:comparison`) when
  $d_{\boldsymbol{\gamma}}^{\mathrm{low}} = d_{\boldsymbol{\gamma}}^{\mathrm{up}} =
  d_{\boldsymbol{\gamma}} \in (1, 1 + s)$;
- Explicit counterexample (`prop_low_bound_nonAnova_literal_false`) on `(ℕ, ceMeasure, CeRKHS)`
  refuting the literal unrescaled claim
  $e(\mathcal{A}_{\varepsilon, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}},
  \mathcal{S}, H_{\boldsymbol{\gamma}}) \le \varepsilon$ when $C_{\boldsymbol{\gamma}} > 1$.

## Main declarations

- `Papers.«arxiv-2301.13177».scaledAnovaOptFinset`, `scaledAnovaOptLinAlgo`,
  `scaledAnovaOpt_cost_eq`, `scaledAnovaOpt_worstCaseError_le_mul_sqrt`.
- `Papers.«arxiv-2301.13177».scaledAnovaOptRescaled`, `scaledAnovaOptRescaled_worstCaseError_le`.
- `Papers.«arxiv-2301.13177».nonAnova_convRate_ge`, `anova_strictly_better_than_nonAnova`.
- `Papers.«arxiv-2301.13177».ceWeights`, `ce_nonAnova_standing_hypotheses`,
  `prop_low_bound_nonAnova_literal_false`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 4 (Proposition 2 and Corollary 2).
- Note on Proposition 2: passing from the Cauchy–Schwarz inequality in Lemma 6, item 2 to the
  worst-case error of $\mathcal{A}_{\varepsilon, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}$
  on $H_{\boldsymbol{\gamma}}$ retains the constant factor
  $\sqrt{C_{\boldsymbol{\gamma}}} = \sqrt{\sum_{\mathbf{v} \in \mathcal{U}_{\boldsymbol{\gamma}}}
  \gamma_{\mathbf{v}}^c} \ge 1$, yielding $\sqrt{C_{\boldsymbol{\gamma}}} \varepsilon$ rather
  than $\varepsilon$. The literal unrescaled bound is refuted by
  `prop_low_bound_nonAnova_literal_false`, sharply repaired in
  `scaledAnovaOpt_worstCaseError_le_mul_sqrt`, and restored to worst-case error $\le \varepsilon$
  via $\varepsilon \mapsto \varepsilon / \sqrt{C_{\boldsymbol{\gamma}}}$ in
  `scaledAnovaOptRescaled`, preserving the convergence rate lower bound `nonAnova_convRate_ge`.
-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Scaled Optimal Algorithm on $H_{\boldsymbol{\gamma}}$ and Sharp Repaired Error Bound -/

section ScaledOptimalAlgo

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Optimal active index set $M_{\widehat{\boldsymbol{\gamma}}_c}(\varepsilon)$ for the scaled
product weights $\widehat{\boldsymbol{\gamma}}_c$. -/
def scaledAnovaOptFinset [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le)) (ε : ℝ) (hε : 0 < ε) :
    Finset ((u : ActiveSubsets (scaledWeights w hc0 hc1.le)) × (u.1 → ℕ+)) :=
  anovaOptFinset hk hw_c ε hε

/-- Characterization of membership in `scaledAnovaOptFinset`. -/
theorem mem_scaledAnovaOptFinset_iff [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le)) (ε : ℝ) (hε : 0 < ε)
    (p : (u : ActiveSubsets (scaledWeights w hc0 hc1.le)) × (u.1 → ℕ+)) :
    p ∈ scaledAnovaOptFinset hk hc0 hc1 hw_c ε hε ↔
      ε ^ 2 < weightSubset (scaledWeights w hc0 hc1.le) p.1.1 *
        prodEigval (univEigval hk) p.1.1 p.2 := by
  exact mem_anovaOptFinset_iff hk hw_c ε hε p

/-- Optimal linear algorithm
$\mathcal{A}_{\varepsilon, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}$ realized directly
as an admissible `LinAlgo D ρ H₁ w` on $H_{\boldsymbol{\gamma}}$. -/
def scaledAnovaOptLinAlgo [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le)) (ε : ℝ) (hε : 0 < ε) :
    LinAlgo D ρ H₁ w :=
  let M := anovaOptFinset hk hw_c ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  { n := M.card
    u := fun k ↦ (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
    η := fun k ↦
      let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
      weightSubset w u.1 • compIncl hk hx₀ u (prodEtaBasis hk u.1 (e k).1.2)
    g := fun k ↦
      let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
      infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 (e k).1.2))
    support_mem := fun k v hv ↦ by
      have hv' : v = (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1 := by
        by_contra hne
        apply hv
        rw [map_smul, compProj_compIncl_of_ne hk hx₀ hne, smul_zero]
      rw [hv'] }

/-- Exact NSS cost of `scaledAnovaOptLinAlgo` summed over
$M_{\widehat{\boldsymbol{\gamma}}_c}(\varepsilon)$. -/
theorem scaledAnovaOpt_cost_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le)) (cost : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    nssCost cost (scaledAnovaOptLinAlgo hk hx₀ hc0 hc1 hw_c ε hε) =
      ∑ p ∈ anovaOptFinset hk hw_c ε hε, cost (finsetMax p.1.1) := by
  let M := anovaOptFinset hk hw_c ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  change ∑ k : Fin M.card, cost (finsetMax (minSupport w
      ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1
      (weightSubset w ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1 •
        compIncl hk hx₀ ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1)
          (prodEtaBasis hk
            ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1 (e k).1.2)))) =
    ∑ p ∈ M, cost (finsetMax p.1.1)
  have hterm : ∀ k : Fin M.card,
      minSupport w ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1
        (weightSubset w ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1 •
          compIncl hk hx₀ ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1)
            (prodEtaBasis hk
              ((activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1).1 (e k).1.2)) =
        (e k).1.1.1 := fun k ↦ by
    let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
    exact minSupport_smul_compIncl_prodEtaBasis hk hx₀ u (e k).1.2 u.2.ne'
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun p : M ↦ cost (finsetMax p.1.1.1))]
  exact Finset.sum_coe_sort M (fun p ↦ cost (finsetMax p.1.1))

/-- Evaluation expansion of `scaledAnovaOptLinAlgo` on $f \in H_{\boldsymbol{\gamma}}$. -/
theorem scaledAnovaOptLinAlgo_apply [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le)) {ε : ℝ} (hε : 0 < ε)
    (f : WeightedRKHS H₁ w) :
    (scaledAnovaOptLinAlgo hk hx₀ hc0 hc1 hw_c ε hε).eval f =
      ∑ p ∈ anovaOptFinset hk hw_c ε hε,
        let u := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1
        ⟪compProj u f, prodEtaBasis hk u.1 p.2⟫ •
          infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 p.2)) := by
  let M := anovaOptFinset hk hw_c ε hε
  let e : Fin M.card ≃ M := (Finset.equivFin M).symm
  rw [LinAlgo.eval_apply]
  change ∑ k : Fin M.card,
      (let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
       ⟪weightSubset w u.1 • compIncl hk hx₀ u (prodEtaBasis hk u.1 (e k).1.2), f⟫ •
         infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 (e k).1.2))) =
    ∑ p ∈ M,
      let u := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1
      ⟪compProj u f, prodEtaBasis hk u.1 p.2⟫ •
        infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 p.2))
  have hterm : ∀ k : Fin M.card,
      (let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
       ⟪weightSubset w u.1 • compIncl hk hx₀ u (prodEtaBasis hk u.1 (e k).1.2), f⟫) =
        (let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
         ⟪compProj u f, prodEtaBasis hk u.1 (e k).1.2⟫) := fun k ↦ by
    let u := (activeSubsetsScaledEquiv w hc0 hc1).symm (e k).1.1
    change ⟪weightSubset w u.1 • compIncl hk hx₀ u (prodEtaBasis hk u.1 (e k).1.2), f⟫ =
      ⟪compProj u f, prodEtaBasis hk u.1 (e k).1.2⟫
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_compIncl_left,
      ← mul_assoc, mul_inv_cancel₀ u.2.ne', one_mul]
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun p : M ↦
    let u := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1.1
    ⟪compProj u f, prodEtaBasis hk u.1 p.1.2⟫ •
      infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 p.1.2)))]
  exact Finset.sum_coe_sort M (fun p ↦
    let u := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1
    ⟪compProj u f, prodEtaBasis hk u.1 p.2⟫ •
      infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 p.2)))

private lemma prodEigval_congr_set {α : ℕ+ → ℝ} {s t : Finset ℕ+} (hst : s = t)
    (j : t → ℕ+) :
    prodEigval α s (fun x ↦ j ⟨x.1, (congrArg (x.1 ∈ ·) hst).mp x.2⟩) = prodEigval α t j := by
  subst hst; rfl

private lemma scaled_term_congr [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {u' u : ActiveSubsets w}
    (hu : u' = u) (j : u'.1 → ℕ+) (j₀ : u.1 → ℕ+)
    (hj : ∀ x : u'.1, j x = j₀ ⟨x.1, (congrArg (x.1 ∈ ·) (congrArg Subtype.val hu)).mp x.2⟩)
    (g : SubspaceRKHS H₁ u.1) :
    ⟪compProj u' (compIncl hk hx₀ u g), prodEtaBasis hk u'.1 j⟫ •
        infLiftL2 ρ u'.1 (subspaceSolOp hk u'.1 (prodEtaBasis hk u'.1 j)) =
      ⟪g, prodEtaBasis hk u.1 j₀⟫ •
        infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 j₀)) := by
  subst hu
  have hj' : j = j₀ := funext hj
  subst hj'
  rw [compProj_compIncl_self]

/-- Subspace preservation identity (`eq:algo_cond`): `scaledAnovaOptLinAlgo` restricts on each
component $H_{\mathbf{u}}$ to the truncated-SVD operator
$A_{\mathbf{u}, \delta_{\mathbf{u}}}^\ast$ with
$\delta_{\mathbf{u}} = \varepsilon / \sqrt{\widehat{\gamma}_{\mathbf{u}, c}}$. -/
theorem scaledAnovaOptLinAlgo_eval_compIncl [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hw_c : IsAssump2 hk (scaledWeights w hc0 hc1.le))
    {ε : ℝ} (hε : 0 < ε) (u : ActiveSubsets w) (g : SubspaceRKHS H₁ u.1) :
    (scaledAnovaOptLinAlgo hk hx₀ hc0 hc1 hw_c ε hε).eval (compIncl hk hx₀ u g) =
      infLiftL2 ρ u.1 (subspaceOptOp hk
        (div_pos hε (Real.sqrt_pos.mpr (activeSubsetsScaledEquiv w hc0 hc1 u).2)) u.1 g) := by
  classical
  let v₀ := activeSubsetsScaledEquiv w hc0 hc1 u
  have hv₀_val : v₀.1 = u.1 := activeSubsetsScaledEquiv_coe w hc0 hc1 u
  let δ : ℝ := ε / Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v₀.1)
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr v₀.2)
  rw [scaledAnovaOptLinAlgo_apply hk hx₀ hc0 hc1 hw_c hε (compIncl hk hx₀ u g)]
  have hzero : ∀ p ∈ anovaOptFinset hk hw_c ε hε, p.1 ≠ v₀ →
      (let u' := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1
       ⟪compProj u' (compIncl hk hx₀ u g), prodEtaBasis hk u'.1 p.2⟫ •
         infLiftL2 ρ u'.1 (subspaceSolOp hk u'.1 (prodEtaBasis hk u'.1 p.2))) = 0 := by
    intro p _ hpv
    have hne : (activeSubsetsScaledEquiv w hc0 hc1).symm p.1 ≠ u := fun h ↦
      hpv (by dsimp only [v₀]; rw [← h, Equiv.apply_symm_apply])
    dsimp only
    rw [compProj_compIncl_of_ne hk hx₀ hne g, inner_zero_left, zero_smul]
  rw [← Finset.sum_filter_of_ne (p := fun p ↦ p.1 = v₀)
    fun p hp hne ↦ not_not.mp fun hpv ↦ hne (hzero p hp hpv)]
  have hbij : ∑ p ∈ (anovaOptFinset hk hw_c ε hε).filter (fun p ↦ p.1 = v₀),
        (let u' := (activeSubsetsScaledEquiv w hc0 hc1).symm p.1
         ⟪compProj u' (compIncl hk hx₀ u g), prodEtaBasis hk u'.1 p.2⟫ •
           infLiftL2 ρ u'.1 (subspaceSolOp hk u'.1 (prodEtaBasis hk u'.1 p.2))) =
      ∑ j ∈ subspaceOptFinset hk hδ u.1,
        ⟪g, prodEtaBasis hk u.1 j⟫ •
          infLiftL2 ρ u.1 (subspaceSolOp hk u.1 (prodEtaBasis hk u.1 j)) := by
    refine (Finset.sum_bij (i := fun (j : u.1 → ℕ+) _ ↦
        (⟨v₀, fun x ↦ j ⟨x.1, (congrArg (x.1 ∈ ·) hv₀_val).mp x.2⟩⟩ :
          (v : ActiveSubsets (scaledWeights w hc0 hc1.le)) × (v.1 → ℕ+)))
      ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_filter, mem_anovaOptFinset_iff]
      refine ⟨?_, rfl⟩
      rw [mem_subspaceOptFinset_iff] at hj
      have hsq := pow_lt_pow_left₀ hj hδ.le two_ne_zero
      rw [Real.sq_sqrt (prodEigval_pos hk u.1 j).le] at hsq
      change (ε / Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v₀.1)) ^ 2 <
        prodEigval (univEigval hk) u.1 j at hsq
      rw [div_pow, Real.sq_sqrt v₀.2.le] at hsq
      dsimp only
      rw [prodEigval_congr_set hv₀_val j]
      exact (div_lt_iff₀' v₀.2).mp hsq
    · intro j₁ _ j₂ _ heq
      have h2 : (fun x : v₀.1 ↦ j₁ ⟨x.1, (congrArg (x.1 ∈ ·) hv₀_val).mp x.2⟩) =
          (fun x : v₀.1 ↦ j₂ ⟨x.1, (congrArg (x.1 ∈ ·) hv₀_val).mp x.2⟩) :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      funext y
      exact congrFun h2 ⟨y.1, (congrArg (y.1 ∈ ·) hv₀_val.symm).mp y.2⟩
    · rintro ⟨v, j⟩ hv
      rw [Finset.mem_filter, mem_anovaOptFinset_iff] at hv
      rcases hv with ⟨hM, rfl⟩
      refine ⟨fun y ↦ j ⟨y.1, (congrArg (y.1 ∈ ·) hv₀_val.symm).mp y.2⟩,
        (mem_subspaceOptFinset_iff hk hδ u.1 _).mpr ?_, rfl⟩
      have hsq : δ ^ 2 < prodEigval (univEigval hk) u.1
          (fun y ↦ j ⟨y.1, (congrArg (y.1 ∈ ·) hv₀_val.symm).mp y.2⟩) := by
        change (ε / Real.sqrt (weightSubset (scaledWeights w hc0 hc1.le) v₀.1)) ^ 2 < _
        rw [div_pow, Real.sq_sqrt v₀.2.le, prodEigval_congr_set hv₀_val.symm j]
        exact (div_lt_iff₀' v₀.2).mpr hM
      refine (sq_lt_sq₀ hδ.le (Real.sqrt_nonneg _)).mp ?_
      rwa [Real.sq_sqrt (prodEigval_pos hk u.1 _).le]
    · intro j _
      have heq_u : (activeSubsetsScaledEquiv w hc0 hc1).symm v₀ = u :=
        (activeSubsetsScaledEquiv w hc0 hc1).left_inv u
      exact (scaled_term_congr hk hx₀ heq_u
        (fun x ↦ j ⟨x.1, (congrArg (x.1 ∈ ·) hv₀_val).mp x.2⟩) j (fun _ ↦ rfl) g).symm
  rw [hbij, subspaceOptOp_apply hk hδ u.1 g, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, ← sqrt_prodEigval_smul_barEta hk u.1 j, map_smul, smul_smul, mul_comm]

/-- Sharp repaired worst-case error bound for `scaledAnovaOptLinAlgo` on non-ANOVA spaces:
$e(\mathcal{A}_{\varepsilon, \widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}, \mathcal{S},
H_{\boldsymbol{\gamma}}) \le \sqrt{C_{\boldsymbol{\gamma}}} \varepsilon$, where
$C_{\boldsymbol{\gamma}} = \sum_{\mathbf{v} \in \mathcal{U}_{\boldsymbol{\gamma}}}
\gamma_{\mathbf{v}}^c$. -/
theorem scaledAnovaOpt_worstCaseError_le_mul_sqrt [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (hws : HasWeightedSolOp hk w) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c)
    (hw_c : IsAssump2 hk (scaledWeights w hc0.le hc1.le)) {ε : ℝ} (hε : 0 < ε) :
    worstCaseError (infSolOp hk hws)
        (scaledAnovaOptLinAlgo hk hx₀ hc0.le hc1 hw_c ε hε).eval ≤
      Real.sqrt (∑' v : ActiveSubsets w, weightSubset w v.1 ^ c) * ε := by
  let C_γ : ℝ := ∑' v : ActiveSubsets w, weightSubset w v.1 ^ c
  have hC_nn : 0 ≤ C_γ := tsum_nonneg fun v ↦ Real.rpow_nonneg (weightSubset_nonneg w v.1) c
  let A := scaledAnovaOptLinAlgo hk hx₀ hc0.le hc1 hw_c ε hε
  let A_u : ∀ u : ActiveSubsets w, SubspaceRKHS H₁ u.1 → Lp ℝ 2 (prodMeasure ρ u.1) :=
    fun u ↦ subspaceOptOp hk
      (div_pos hε (Real.sqrt_pos.mpr (activeSubsetsScaledEquiv w hc0.le hc1 u).2)) u.1
  refine worstCaseError_le_of_bound _ _ (mul_nonneg (Real.sqrt_nonneg C_γ) hε.le) fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg C_γ) hε.le) (norm_nonneg f))).mp ?_
  have hterm_le (u : ActiveSubsets w) :
      ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
          A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2 ≤
        ε ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by
    let δ := ε / Real.sqrt (weightSubset (scaledWeights w hc0.le hc1.le)
      (activeSubsetsScaledEquiv w hc0.le hc1 u).1)
    have hδ : 0 < δ :=
      div_pos hε (Real.sqrt_pos.mpr (activeSubsetsScaledEquiv w hc0.le hc1 u).2)
    have hnorm : ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
        A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ≤
        δ * ‖weightSubset w u.1 ^ (-c / 2) • compProj u f‖ := by
      change ‖(subspaceSolOp hk u.1 - subspaceOptOp hk hδ u.1)
        (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ≤ _
      exact ((subspaceSolOp hk u.1 - subspaceOptOp hk hδ u.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (opNorm_subspaceSolOp_sub_subspaceOptOp_le hk hδ u.1) (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans_eq ?_
    have hδ_sq : δ ^ 2 = ε ^ 2 * weightSubset w u.1 ^ (c - 1) := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt (activeSubsetsScaledEquiv w hc0.le hc1 u).2.le,
        activeSubsetsScaledEquiv_coe, weightSubset_scaledWeights, div_eq_mul_inv,
        ← Real.rpow_neg (weightSubset_nonneg w u.1), neg_sub]
    have hfhat_sq : ‖weightSubset w u.1 ^ (-c / 2) • compProj u f‖ ^ 2 =
        weightSubset w u.1 ^ (-c) * ‖compProj u f‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (weightSubset_nonneg w u.1) _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (weightSubset_nonneg w u.1)]
      congr 2; push_cast; ring
    rw [mul_pow, hδ_sq, hfhat_sq]
    have hpow_comb : weightSubset w u.1 ^ (c - 1) * weightSubset w u.1 ^ (-c) =
        (weightSubset w u.1)⁻¹ := by
      rw [← Real.rpow_add u.2, show c - 1 + -c = -1 by ring, Real.rpow_neg_one]
    calc
      (ε ^ 2 * weightSubset w u.1 ^ (c - 1)) * (weightSubset w u.1 ^ (-c) * ‖compProj u f‖ ^ 2)
        = ε ^ 2 * ((weightSubset w u.1 ^ (c - 1) * weightSubset w u.1 ^ (-c)) *
            ‖compProj u f‖ ^ 2) := by ring
      _ = ε ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) := by rw [hpow_comb]
  have hsum_rhs : Summable fun u : ActiveSubsets w ↦
      ε ^ 2 * ((weightSubset w u.1)⁻¹ * ‖compProj u f‖ ^ 2) :=
    (summable_compProj_norm_sq f).mul_left (ε ^ 2)
  have hsum_err : Summable fun u : ActiveSubsets w ↦
      ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
        A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2 :=
    hsum_rhs.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le
  have hcs := nonAnova_cauchySchwarz_err hk hx₀ hws hc0 hc1 hsum_c A.eval A_u
    (scaledAnovaOptLinAlgo_eval_compIncl hk hx₀ hc0.le hc1 hw_c hε) f hsum_err
  have htsum_le : ∑' u : ActiveSubsets w,
        ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
          A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2 ≤
      ε ^ 2 * ‖f‖ ^ 2 := by
    refine (hsum_err.tsum_le_tsum hterm_le hsum_rhs).trans_eq ?_
    rw [tsum_mul_left, ← weightedRKHS_norm_sq_eq_tsum f]
  calc
    ‖infSolOp hk hws f - A.eval f‖ ^ 2
      ≤ C_γ * ∑' u : ActiveSubsets w,
          ‖subspaceSolOp hk u.1 (weightSubset w u.1 ^ (-c / 2) • compProj u f) -
            A_u u (weightSubset w u.1 ^ (-c / 2) • compProj u f)‖ ^ 2 := hcs
    _ ≤ C_γ * (ε ^ 2 * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left htsum_le hC_nn
    _ = (Real.sqrt C_γ * ε * ‖f‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC_nn]; ring

/-- Because the empty subset belongs to $\mathcal{U}_{\boldsymbol{\gamma}}$ with weight $1$,
$C_{\boldsymbol{\gamma}} = \sum_{\mathbf{v} \in \mathcal{U}_{\boldsymbol{\gamma}}}
\gamma_{\mathbf{v}}^c \ge 1$. -/
theorem one_le_tsum_weightSubset_rpow (w : ProductWeights) (c : ℝ)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c) :
    1 ≤ ∑' v : ActiveSubsets w, weightSubset w v.1 ^ c := by
  have hle := hsum_c.le_tsum (emptyActive w) fun _ _ ↦
    Real.rpow_nonneg (weightSubset_nonneg w _) c
  simpa using hle

/-- Rescaled $\varepsilon$-accurate non-ANOVA optimal linear algorithm
$\mathcal{A}_{\varepsilon / \sqrt{C_{\boldsymbol{\gamma}}},
\widehat{\boldsymbol{\gamma}}_c}^{\mathrm{opt}}$. -/
def scaledAnovaOptRescaled [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c)
    (hw_c : IsAssump2 hk (scaledWeights w hc0.le hc1.le)) (ε : ℝ) (hε : 0 < ε) :
    LinAlgo D ρ H₁ w :=
  let C_γ := ∑' v : ActiveSubsets w, weightSubset w v.1 ^ c
  have hsqrt_pos : 0 < Real.sqrt C_γ :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_tsum_weightSubset_rpow w c hsum_c))
  scaledAnovaOptLinAlgo hk hx₀ hc0.le hc1 hw_c (ε / Real.sqrt C_γ) (div_pos hε hsqrt_pos)

/-- Worst-case error of `scaledAnovaOptRescaled` is at most $\varepsilon$. -/
theorem scaledAnovaOptRescaled_worstCaseError_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (hws : HasWeightedSolOp hk w) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c)
    (hw_c : IsAssump2 hk (scaledWeights w hc0.le hc1.le)) {ε : ℝ} (hε : 0 < ε) :
    worstCaseError (infSolOp hk hws)
        (scaledAnovaOptRescaled hk hx₀ hc0 hc1 hsum_c hw_c ε hε).eval ≤ ε := by
  let C_γ := ∑' v : ActiveSubsets w, weightSubset w v.1 ^ c
  have hsqrt_pos : 0 < Real.sqrt C_γ :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (one_le_tsum_weightSubset_rpow w c hsum_c))
  refine (scaledAnovaOpt_worstCaseError_le_mul_sqrt hk hx₀ hws hc0 hc1 hsum_c hw_c
    (div_pos hε hsqrt_pos)).trans_eq ?_
  exact mul_div_cancel₀ ε hsqrt_pos.ne'

/-- Exact NSS cost of `scaledAnovaOptRescaled`. -/
theorem scaledAnovaOptRescaled_cost_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c)
    (hw_c : IsAssump2 hk (scaledWeights w hc0.le hc1.le)) (cost : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    nssCost cost (scaledAnovaOptRescaled hk hx₀ hc0 hc1 hsum_c hw_c ε hε) =
      ∑ p ∈ anovaOptFinset hk hw_c
          (ε / Real.sqrt (∑' v : ActiveSubsets w, weightSubset w v.1 ^ c))
          (div_pos hε (Real.sqrt_pos.mpr
            (zero_lt_one.trans_le (one_le_tsum_weightSubset_rpow w c hsum_c)))),
        cost (finsetMax p.1.1) :=
  scaledAnovaOpt_cost_eq hk hx₀ hc0.le hc1 hw_c cost _ _

end ScaledOptimalAlgo

/-! ### Non-ANOVA Convergence Rate Lower Bound (`Prop:low_bound_non-ANOVA`) -/

section NonAnovaRateLower

private lemma toPNat'_val {n : ℕ} (hn : 0 < n) : (n.toPNat' : ℕ) = n := by
  rw [Nat.toPNat'_coe]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

private lemma exists_real_between_of_ennreal_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ x : ℝ, a < ENNReal.ofReal x ∧ ENNReal.ofReal x < b := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hab
    (ENNReal.lt_add_right (ne_top_of_lt (lt_of_lt_of_le hab le_top)) one_ne_zero))
  have hy_ne : y ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hy2 (min_le_right _ _))
  exact ⟨y.toReal, (ENNReal.ofReal_toReal hy_ne).symm ▸ hy1,
    (ENNReal.ofReal_toReal hy_ne).symm ▸ hy2.trans_le (min_le_left _ _)⟩

private lemma pos_of_lt_ofReal {a : ℝ≥0∞} {x : ℝ} (h : a < ENNReal.ofReal x) : 0 < x := by
  by_contra! hle
  rw [ENNReal.ofReal_of_nonpos hle] at h
  exact not_lt_of_ge zero_le h

private lemma summable_pnat_rpow_neg_nr {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-p)) := by
  have h2 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  refine (Equiv.pnatEquivNat.symm.summable_iff).mp ?_
  convert h2 using 1
  ext k
  simp [Real.rpow_neg (Nat.cast_nonneg _)]

private lemma scaledWeights_isMonotonePosNullSeq {w : ProductWeights}
    (hw_mono : IsMonotonePosNullSeq w.γ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsMonotonePosNullSeq (scaledWeights w hc0 hc1.le).γ := by
  have hc1_pos : 0 < 1 - c := sub_pos.mpr hc1
  refine (isMonotonePosNullSeq_def _).mpr ⟨(isPosNullSeq_def _).mpr ⟨fun j ↦ ?_, ?_⟩,
    (scaledWeights w hc0 hc1.le).γ_antitone⟩
  · rw [scaledWeights_apply]
    exact Real.rpow_pos_of_pos (hw_mono.pos j) _
  · have htend :=
      (Real.continuous_rpow_const hc1_pos.le).continuousAt.tendsto.comp hw_mono.tendsto
    rw [Real.zero_rpow hc1_pos.ne'] at htend
    exact htend.congr fun j ↦ by simp [scaledWeights_apply]

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

private lemma sum_anovaOptFinset_cost_eq_sum_levels [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw : IsAssump2 hk w)
    (cost : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∑ p ∈ anovaOptFinset hk hw ε hε, cost (finsetMax p.1.1)) =
      (if ε < 1 then cost 0 else 0) +
        ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε),
          ((anovaOptLevelFinset hk hw ε hε k.toPNat').card : ℝ) * cost k := by
  classical
  let M := anovaOptFinset hk hw ε hε
  rw [← Finset.sum_filter_add_sum_filter_not M (fun p ↦ finsetMax p.1.1 = 0)]
  congr 1
  · let p₀ : (u : ActiveSubsets w) × (u.1 → ℕ+) :=
      ⟨emptyActive w, fun i ↦ (Finset.notMem_empty i.1 (emptyActive_val w ▸ i.2)).elim⟩
    have hp₀_mem : p₀ ∈ M ↔ ε < 1 := by
      rw [mem_anovaOptFinset_iff]
      have hw0 : weightSubset w (emptyActive w).1 = 1 := by
        rw [emptyActive_val, weightSubset_empty]
      have hp_eq :
          ∀ j : (emptyActive w).1 → ℕ+, prodEigval (univEigval hk) (emptyActive w).1 j = 1 := by
        rw [emptyActive_val w]; exact fun j ↦ prodEigval_empty (univEigval hk) j
      change ε ^ 2 < weightSubset w (emptyActive w).1 *
        prodEigval (univEigval hk) (emptyActive w).1 p₀.2 ↔ ε < 1
      rw [hw0, hp_eq p₀.2, mul_one]
      exact ⟨fun h ↦ by nlinarith [sq_nonneg (ε - 1)], fun h ↦ pow_lt_one₀ hε.le h two_ne_zero⟩
    have hM₀_eq : ∀ p ∈ M.filter (fun q ↦ finsetMax q.1.1 = 0), p = p₀ := fun p hp ↦ by
      have hu : p.1.1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
        have := j.pos
        have := le_finsetMax hj
        have h0 := (Finset.mem_filter.mp hp).2
        omega
      have hp1 : p.1 = emptyActive w := Subtype.ext (hu.trans (emptyActive_val w).symm)
      have hheq : ∀ (u₁ u₂ : ActiveSubsets w), u₁.1 = ∅ → u₁ = u₂ →
          ∀ (j₁ : u₁.1 → ℕ+) (j₂ : u₂.1 → ℕ+), HEq j₁ j₂ := by
        rintro u₁ u₂ hu₁ rfl j₁ j₂
        exact heq_of_eq (funext fun i ↦ (Finset.notMem_empty i.1 (hu₁ ▸ i.2)).elim)
      exact Sigma.ext hp1 (hheq p.1 (emptyActive w) hu hp1 p.2 p₀.2)
    by_cases hε1 : ε < 1
    · have hM₀ : M.filter (fun p ↦ finsetMax p.1.1 = 0) = {p₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨hp₀_mem.mpr hε1, by simp [p₀]⟩, hM₀_eq⟩
      simp [hε1, hM₀, p₀]
    · have hM₀ : M.filter (fun p ↦ finsetMax p.1.1 = 0) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr
          fun p hp ↦ hε1 (hp₀_mem.mp (hM₀_eq p hp ▸ (Finset.mem_filter.mp hp).1))
      simp [hε1, hM₀]
  · let Mpos := M.filter (fun p ↦ finsetMax p.1.1 ≠ 0)
    have hmaps : ∀ p ∈ Mpos, finsetMax p.1.1 ∈ Finset.Icc 1 (maxOptLevel hk hw ε hε) :=
      fun p hp ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Finset.mem_filter.mp hp).2,
        finsetMax_le_maxOptLevel hk hw hε (Finset.mem_filter.mp hp).1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps fun p ↦ cost (finsetMax p.1.1)]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk_mem).1
    have hcoe : (k.toPNat' : ℕ) = k := toPNat'_val hk0
    have hfilt : Mpos.filter (fun p ↦ finsetMax p.1.1 = k) =
        anovaOptLevelFinset hk hw ε hε k.toPNat' := by
      ext p
      rw [Finset.mem_filter, Finset.mem_filter, mem_anovaOptLevelFinset_iff_finsetMax, hcoe]
      exact ⟨fun ⟨h, hm⟩ ↦ ⟨h.1, hm⟩, fun ⟨h, hm⟩ ↦ ⟨⟨h, hm ▸ hk0.ne'⟩, hm⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun p hp ↦ by
      rw [((mem_anovaOptLevelFinset_iff_finsetMax hk hw ε hε k.toPNat' p).mp hp).2, hcoe],
      Finset.sum_const, nsmul_eq_mul]

/-- Polynomial NSS cost bound for `anovaOptFinset` that requires neither
$1 < d_{\boldsymbol{\gamma}}^{\mathrm{low}}$ nor `Nonempty (DomainX H₁ w')`, making it
directly applicable to the scaled weights $\widehat{\boldsymbol{\gamma}}_c$ even when
$d_{\widehat{\boldsymbol{\gamma}}_c}^{\mathrm{low}} \le 1$. -/
theorem sum_anovaOptFinset_cost_le_of_cost_le [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w' : ProductWeights} (hw_mono : IsMonotonePosNullSeq w'.γ)
    (hw' : IsAssump2 hk w') {s : ℝ} (hs : 0 < s)
    {cost : ℕ → ℝ} (hcost_le : AsympLe (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s))
    {r : ℝ} (hr : 0 < r)
    (hr_lt : ENNReal.ofReal r <
      min (lowerDecayRate (univEigval hk)) (lowerDecayRate w'.γ / ENNReal.ofReal (1 + s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε < 1 →
      ∑ p ∈ anovaOptFinset hk hw' ε hε, cost (finsetMax p.1.1) ≤ C * ε ^ (-2 / r) := by
  obtain ⟨C_s, hC_s, hcost_bound⟩ := (asympLe_def _ _).mp hcost_le
  have hs1_pos : 0 < 1 + s := by linarith
  have hr_gam_mul : ENNReal.ofReal (r * (1 + s)) < lowerDecayRate w'.γ := by
    rw [ENNReal.ofReal_mul hr.le]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hs1_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp (lt_of_lt_of_le hr_lt (min_le_right _ _))
  obtain ⟨p₂, hp₂_gt_enn, hp₂_lt⟩ := exists_real_between_of_ennreal_lt hr_gam_mul
  have hp₂_pos : 0 < p₂ := pos_of_lt_ofReal hp₂_gt_enn
  have hp₂_gt_mul : r * (1 + s) < p₂ := (ENNReal.ofReal_lt_ofReal_iff hp₂_pos).mp hp₂_gt_enn
  have hr_lt_div : r < p₂ / (1 + s) := (lt_div_iff₀ hs1_pos).mpr hp₂_gt_mul
  have hr_gam : ENNReal.ofReal r < lowerDecayRate w'.γ :=
    ((ENNReal.ofReal_lt_ofReal_iff hp₂_pos).mpr (by nlinarith)).trans hp₂_lt
  have hr_q_bnd : ENNReal.ofReal r <
      min (ENNReal.ofReal (p₂ / (1 + s)))
        (min (lowerDecayRate (univEigval hk)) (lowerDecayRate w'.γ)) :=
    lt_min ((ENNReal.ofReal_lt_ofReal_iff (div_pos hp₂_pos hs1_pos)).mpr hr_lt_div)
      (lt_min (lt_of_lt_of_le hr_lt (min_le_left _ _)) hr_gam)
  obtain ⟨q₂, hq₂_gt_enn, hq₂_lt⟩ := exists_real_between_of_ennreal_lt hr_q_bnd
  have hq₂_pos : 0 < q₂ := pos_of_lt_ofReal hq₂_gt_enn
  have hq₂_gt_r : r < q₂ := (ENNReal.ofReal_lt_ofReal_iff hq₂_pos).mp hq₂_gt_enn
  have hq₂_lt_div : q₂ < p₂ / (1 + s) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos hp₂_pos hs1_pos)).mp
      (lt_of_lt_of_le hq₂_lt (min_le_left _ _))
  obtain ⟨c_γ, hc_γ, hγ_le⟩ := (asympLe_def _ _).mp (asympLe_of_lt_lowerDecayRate hw_mono hp₂_lt)
  obtain ⟨C_lev, hC_lev, hlev⟩ := card_anovaOptLevel_le hk hw_mono.pos hw' hq₂_pos
    ((lt_of_lt_of_le hq₂_lt (min_le_right _ _)).trans_le (min_le_left _ _))
    ((lt_of_lt_of_le hq₂_lt (min_le_right _ _)).trans_le (min_le_right _ _))
  have hexp_gt1 : 1 < p₂ / q₂ - s := by
    have h1 : q₂ * (1 + s) < p₂ := (lt_div_iff₀ hs1_pos).mp hq₂_lt_div
    have h2 : 1 + s < p₂ / q₂ := (lt_div_iff₀ hq₂_pos).mpr (by linarith)
    linarith
  have hsum_k := summable_pnat_rpow_neg_nr hexp_gt1
  let S_sum : ℝ := ∑' k : ℕ+, (k : ℝ) ^ (-(p₂ / q₂ - s))
  let C₁ : ℝ := C_lev * C_s * c_γ ^ (1 / q₂)
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos hC_lev hC_s) (Real.rpow_pos_of_pos hc_γ _)
  have hS_nn : 0 ≤ S_sum := tsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨max (cost 0) 0 + C₁ * S_sum + 1, by positivity, fun ε hε hε1 ↦ ?_⟩
  rw [sum_anovaOptFinset_cost_eq_sum_levels hk hw' cost hε]
  simp only [hε1, ↓reduceIte]
  have hterm : ∀ k ∈ Finset.Icc 1 (maxOptLevel hk hw' ε hε),
      ((anovaOptLevelFinset hk hw' ε hε k.toPNat').card : ℝ) * cost k ≤
        (C₁ * ε ^ (-2 / q₂)) * (k.toPNat' : ℝ) ^ (-(p₂ / q₂ - s)) := fun k hk_mem ↦ by
    have hk0 : 0 < k := (Finset.mem_Icc.mp hk_mem).1
    let kp : ℕ+ := k.toPNat'
    have hkp_coe : (kp : ℕ) = k := toPNat'_val hk0
    have hkp_pos : (0 : ℝ) < (kp : ℝ) := by exact_mod_cast kp.pos
    have hγ_pow : w'.γ kp ^ (1 / q₂) ≤ c_γ ^ (1 / q₂) * (kp : ℝ) ^ (-(p₂ / q₂)) := by
      have h1 := Real.rpow_le_rpow (w'.γ_nonneg kp) (hγ_le kp) (one_div_pos.mpr hq₂_pos).le
      rw [Real.mul_rpow hc_γ.le (Real.rpow_nonneg hkp_pos.le _),
        ← Real.rpow_mul hkp_pos.le] at h1
      exact h1.trans_eq (by congr 2; ring)
    have h_r1 : 0 ≤ C_lev * ε ^ (-2 / q₂) * w'.γ kp ^ (1 / q₂) :=
      mul_nonneg (mul_nonneg hC_lev.le (Real.rpow_nonneg hε.le _))
        (Real.rpow_nonneg (w'.γ_nonneg kp) _)
    have h_r2 : 0 ≤ C_s * (kp : ℝ) ^ s := mul_nonneg hC_s.le (Real.rpow_nonneg hkp_pos.le _)
    have hc1 : ((anovaOptLevelFinset hk hw' ε hε kp).card : ℝ) * cost (kp : ℕ) ≤
        (C_lev * ε ^ (-2 / q₂) * w'.γ kp ^ (1 / q₂)) * (C_s * (kp : ℝ) ^ s) := by
      by_cases hck : 0 ≤ cost kp
      · exact mul_le_mul (hlev ε hε kp) (hcost_bound kp) hck h_r1
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_le.mp hck).le).trans
          (mul_nonneg h_r1 h_r2)
    calc
      ((anovaOptLevelFinset hk hw' ε hε kp).card : ℝ) * cost k
        = ((anovaOptLevelFinset hk hw' ε hε kp).card : ℝ) * cost (kp : ℕ) := by rw [hkp_coe]
      _ ≤ (C_lev * ε ^ (-2 / q₂) * w'.γ kp ^ (1 / q₂)) * (C_s * (kp : ℝ) ^ s) := hc1
      _ ≤ (C_lev * ε ^ (-2 / q₂) * (c_γ ^ (1 / q₂) * (kp : ℝ) ^ (-(p₂ / q₂)))) *
            (C_s * (kp : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_pow (by positivity)) h_r2
      _ = (C₁ * ε ^ (-2 / q₂)) * (kp : ℝ) ^ (-(p₂ / q₂ - s)) := by
          dsimp only [C₁]
          rw [show -(p₂ / q₂ - s) = -(p₂ / q₂) + s by ring, Real.rpow_add hkp_pos]; ring
  have hinj : Set.InjOn Nat.toPNat' (Finset.Icc 1 (maxOptLevel hk hw' ε hε)) :=
    fun a ha b hb heq ↦ by
      have hcoe := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
      rwa [toPNat'_val (Finset.mem_Icc.mp ha).1,
        toPNat'_val (Finset.mem_Icc.mp hb).1] at hcoe
  have hsum_tail : ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw' ε hε),
        ((anovaOptLevelFinset hk hw' ε hε k.toPNat').card : ℝ) * cost k ≤
      (C₁ * S_sum) * ε ^ (-2 / q₂) := by
    calc
      ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw' ε hε),
          ((anovaOptLevelFinset hk hw' ε hε k.toPNat').card : ℝ) * cost k
        ≤ ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw' ε hε),
            (C₁ * ε ^ (-2 / q₂)) * (k.toPNat' : ℝ) ^ (-(p₂ / q₂ - s)) :=
          Finset.sum_le_sum hterm
      _ = (C₁ * ε ^ (-2 / q₂)) *
            ∑ k ∈ Finset.Icc 1 (maxOptLevel hk hw' ε hε),
              (k.toPNat' : ℝ) ^ (-(p₂ / q₂ - s)) := by rw [Finset.mul_sum]
      _ ≤ (C₁ * ε ^ (-2 / q₂)) * S_sum := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁_pos.le (Real.rpow_nonneg hε.le _))
          rw [← Finset.sum_image (f := fun x : ℕ+ ↦ (x : ℝ) ^ (-(p₂ / q₂ - s))) hinj]
          exact hsum_k.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = (C₁ * S_sum) * ε ^ (-2 / q₂) := by ring
  have hone : 1 ≤ ε ^ (-2 / r) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le
    (by rw [neg_div]; exact neg_nonpos.mpr (div_nonneg zero_le_two hr.le))
  have h1 : max (cost 0) 0 ≤ max (cost 0) 0 * ε ^ (-2 / r) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (le_max_right (cost 0) 0)
  have hexp_le : -2 / r ≤ -2 / q₂ := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left zero_le_two hr hq₂_gt_r.le
  have h2 : (C₁ * S_sum) * ε ^ (-2 / q₂) ≤ (C₁ * S_sum) * ε ^ (-2 / r) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε1.le hexp_le) (mul_nonneg hC₁_pos.le hS_nn)
  nlinarith [le_max_left (cost 0) 0, Real.rpow_pos_of_pos hε (-2 / r)]

/-- Strict positivity of every $n$-th minimal error $e(n, H_{\boldsymbol{\gamma}})$ for the
general infinite-variate solution operator `infSolOp`. -/
theorem pos_nthMinError_infSolOp [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw1 : 0 < w.γ 1) (hws : HasWeightedSolOp hk w)
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost) (n : ℕ) :
    0 < nthMinError (infSolOp hk hws) cost n := by
  have hle := sqrt_weight_mul_univKerNthMinError_le_nthMinError hk hw1
    (fun hx₀' g ↦ infSolOp_compIncl hk hws hx₀' ⟨{1}, by simp [hw1]⟩ g) hx₀ hcost n
  rw [univKerNthMinError_eq hk n] at hle
  have hpos : 0 < Real.sqrt (w.γ 1) * Real.sqrt (univEigval hk ⟨n + 1, Nat.succ_pos n⟩) :=
    mul_pos (Real.sqrt_pos.mpr hw1) (Real.sqrt_pos.mpr (univEigval_pos hk _))
  exact hpos.trans_le hle

private lemma exists_scaled_param_for_rate (d : ℝ≥0∞) (hd_gt1 : 1 < d) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : ENNReal.ofReal (r * (1 + s)) < d - 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ 1 / d < ENNReal.ofReal c ∧
      ENNReal.ofReal (r * (1 + s)) < ENNReal.ofReal (1 - c) * d := by
  rcases eq_or_lt_of_le (le_top : d ≤ ⊤) with rfl | hd_lt_top
  · refine ⟨1 / 2, by norm_num, by norm_num, by simp, ?_⟩
    rw [show ENNReal.ofReal (1 - 1 / 2) * ⊤ = ⊤ from
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    exact ENNReal.ofReal_lt_top
  · let dR : ℝ := d.toReal
    have hd_eq : ENNReal.ofReal dR = d := ENNReal.ofReal_toReal hd_lt_top.ne
    have hdR_gt1 : 1 < dR := by
      have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal dR := hd_eq.symm ▸ hd_gt1
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
    have hrsR : r * (1 + s) < dR - 1 := by
      have hsub : d - 1 = ENNReal.ofReal (dR - 1) := by
        rw [← hd_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ zero_le_one]
      rw [hsub] at hrs
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hrs
    let c : ℝ := (1 / dR + (1 - r * (1 + s) / dR)) / 2
    have hlt_inv : 1 / dR < 1 - r * (1 + s) / dR := by
      rw [lt_sub_iff_add_lt, ← add_div, div_lt_one (zero_lt_one.trans hdR_gt1)]
      linarith
    have h1dR_pos : 0 < 1 / dR := one_div_pos.mpr (zero_lt_one.trans hdR_gt1)
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_lt1 : c < 1 := by
      have h_sub_lt : 1 - r * (1 + s) / dR < 1 := by
        have hpos : 0 < r * (1 + s) / dR := div_pos (by positivity) (zero_lt_one.trans hdR_gt1)
        linarith
      dsimp only [c]; linarith
    have h1d_lt : 1 / d < ENNReal.ofReal c := by
      rw [← hd_eq, one_div, ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans hdR_gt1)]
      refine (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr ?_
      dsimp only [c]; rw [← one_div]; linarith
    have hrs_lt : ENNReal.ofReal (r * (1 + s)) < ENNReal.ofReal (1 - c) * d := by
      rw [← hd_eq, ← ENNReal.ofReal_mul (sub_pos.mpr hc_lt1).le]
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos (sub_pos.mpr hc_lt1)
        (zero_lt_one.trans hdR_gt1))).mpr ?_
      have hc_lt_bnd : c < 1 - r * (1 + s) / dR := by dsimp only [c]; linarith
      have h_div : r * (1 + s) / dR < 1 - c := by linarith
      exact (div_lt_iff₀ (zero_lt_one.trans hdR_gt1)).mp h_div
    exact ⟨c, hc_pos, hc_lt1, h1d_lt, hrs_lt⟩

/-- Proposition `Prop:low_bound_non-ANOVA`: polynomial convergence rate lower bound in general
(non-ANOVA) weighted spaces under the NSS cost model:
$\min\{ d_{\boldsymbol{\lambda}}^{\mathrm{low}} / 2,\,
(d_{\boldsymbol{\gamma}}^{\mathrm{low}} - 1) / (2(1 + s)) \} \le r_\infty$. -/
theorem nonAnova_convRate_ge [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁)
    {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ) (hw_low : 1 < lowerDecayRate w.γ)
    (hws : HasWeightedSolOp hk w) {cost : ℕ → ℝ} (hcost : CostFn cost) {s : ℝ} (hs : 0 < s)
    (hcost_asymp : CostAsympPow cost s) :
    min (lowerDecayRate (univEigval hk) / 2)
        ((lowerDecayRate w.γ - 1) / ENNReal.ofReal (2 * (1 + s))) ≤
      convRateInf (infSolOp hk hws) cost := by
  let hx₀ := nonempty_domainX_of_one_lt_lowerDecayRate hk hw_low
  let S := infSolOp hk hws
  have hcost_le : AsympLe (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s) :=
    ((asympEq_def _ _).mp hcost_asymp).1
  by_contra! hlt
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_real_between_of_ennreal_lt hlt
  have hy_pos : 0 < y := pos_of_lt_ofReal hy_gt
  let r : ℝ := 2 * y
  have hr_pos : 0 < r := by positivity
  have h2y_eq : ENNReal.ofReal r = 2 * ENNReal.ofReal y := by
    dsimp only [r]
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hr_lam : ENNReal.ofReal r < lowerDecayRate (univEigval hk) := by
    rw [h2y_eq, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mp
      (lt_of_lt_of_le hy_lt (min_le_left _ _))
  have hs1_pos : 0 < 1 + s := by linarith
  have h2s_eq : ENNReal.ofReal (2 * (1 + s)) = 2 * ENNReal.ofReal (1 + s) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hr_gam_sub : ENNReal.ofReal (r * (1 + s)) < lowerDecayRate w.γ - 1 := by
    have hy_gam : ENNReal.ofReal y * (2 * ENNReal.ofReal (1 + s)) < lowerDecayRate w.γ - 1 := by
      rw [← h2s_eq]
      exact (ENNReal.lt_div_iff_mul_lt
        (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mp (lt_of_lt_of_le hy_lt (min_le_right _ _))
    rw [ENNReal.ofReal_mul hr_pos.le, h2y_eq]
    simpa only [mul_comm (2 : ℝ≥0∞) (ENNReal.ofReal y), mul_assoc] using hy_gam
  obtain ⟨c, hc0, hc1, hc_gt, hc_rate⟩ :=
    exists_scaled_param_for_rate (lowerDecayRate w.γ) hw_low hr_pos hs hr_gam_sub
  let w_c := scaledWeights w hc0.le hc1.le
  have hw_c : IsAssump2 hk w_c := isAssump2_scaledWeights hk w hc0.le hc_gt hc1
  have hsum_c : Summable fun v : ActiveSubsets w ↦ weightSubset w v.1 ^ c :=
    summable_weightSubset_pow_of_inv_lt w hc_gt hc1
  have hw_c_mono : IsMonotonePosNullSeq w_c.γ :=
    scaledWeights_isMonotonePosNullSeq hw_mono hc0.le hc1
  have hr_wc : ENNReal.ofReal r <
      min (lowerDecayRate (univEigval hk)) (lowerDecayRate w_c.γ / ENNReal.ofReal (1 + s)) := by
    refine lt_min hr_lam ?_
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.mpr hs1_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
    rwa [← ENNReal.ofReal_mul hr_pos.le, scaledWeights_lowerDecayRate w hc0.le hc1]
  obtain ⟨C, hC, hbound⟩ :=
    sum_anovaOptFinset_cost_le_of_cost_le hk hw_c_mono hw_c hs hcost_le hr_pos hr_wc
  let C_γ : ℝ := ∑' v : ActiveSubsets w, weightSubset w v.1 ^ c
  have hC_ge1 : 1 ≤ C_γ := one_le_tsum_weightSubset_rpow w c hsum_c
  have hsqrtC_ge1 : 1 ≤ Real.sqrt C_γ := by simpa using Real.sqrt_le_sqrt hC_ge1
  have hsqrtC_pos : 0 < Real.sqrt C_γ := zero_lt_one.trans_le hsqrtC_ge1
  let C_eff : ℝ := C * Real.sqrt C_γ ^ (2 / r)
  have hC_eff_pos : 0 < C_eff := mul_pos hC (Real.rpow_pos_of_pos hsqrtC_pos _)
  have hcomp : ∀ ε : ℝ, 0 < ε → ε < 1 → epsComplexity S cost ε ≤ C_eff * ε ^ (-(2 / r)) := by
    intro ε hε hε1
    let ε' : ℝ := ε / Real.sqrt C_γ
    have hε' : 0 < ε' := div_pos hε hsqrtC_pos
    have hε'1 : ε' < 1 := (div_le_self hε.le hsqrtC_ge1).trans_lt hε1
    have hcost_le' : nssCost cost (scaledAnovaOptRescaled hk hx₀ hc0 hc1 hsum_c hw_c ε hε) ≤
        C_eff * ε ^ (-(2 / r)) := by
      rw [scaledAnovaOptRescaled_cost_eq]
      refine (hbound ε' hε' hε'1).trans_eq ?_
      have hpow_eq : ε' ^ (-2 / r) = Real.sqrt C_γ ^ (2 / r) * ε ^ (-(2 / r)) := by
        dsimp only [ε']
        rw [div_eq_mul_inv, Real.mul_rpow hε.le (inv_nonneg.mpr hsqrtC_pos.le),
          Real.inv_rpow hsqrtC_pos.le, ← Real.rpow_neg hsqrtC_pos.le,
          show -(-2 / r) = 2 / r by ring, show -2 / r = -(2 / r) by ring, mul_comm]
      rw [hpow_eq]; dsimp only [C_eff]; ring
    exact (epsComplexity_le_of_error_le S hcost
      (scaledAnovaOptRescaled hk hx₀ hc0 hc1 hsum_c hw_c ε hε)
      (scaledAnovaOptRescaled_worstCaseError_le hk hx₀ hws hc0 hc1 hsum_c hw_c hε)).trans
      hcost_le'
  have htract : tractExpInf S cost ≤ ENNReal.ofReal (2 / r) :=
    sInf_le ⟨2 / r, C_eff, by positivity, hC_eff_pos, rfl, hcomp⟩
  have hdual := convRateInf_eq_inv_tractExpInf S hcost
    (fun n ↦ pos_nthMinError_infSolOp hk (hw_mono.pos 1) hws hx₀ hcost n)
    (fun δ hδ ↦ ⟨scaledAnovaOptRescaled hk hx₀ hc0 hc1 hsum_c hw_c δ hδ,
      scaledAnovaOptRescaled_worstCaseError_le hk hx₀ hws hc0 hc1 hsum_c hw_c hδ⟩)
  have hrate_ge : ENNReal.ofReal y ≤ convRateInf S cost := by
    rw [hdual, show y = r / 2 by dsimp only [r]; ring,
      show r / 2 = (2 / r)⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos (by positivity)]
    exact ENNReal.inv_le_inv.mpr htract
  exact not_lt_of_ge hrate_ge hy_gt

end NonAnovaRateLower

/-! ### Strict Comparison Between ANOVA and Non-ANOVA Rates (`cor:comparison`) -/

section ComparisonCorollary

/-- Corollary `cor:comparison`: when $d_{\boldsymbol{\gamma}}^{\mathrm{low}} =
d_{\boldsymbol{\gamma}}^{\mathrm{up}} = d_{\boldsymbol{\gamma}} \in (1, 1 + s)$, the
convergence rate in an ANOVA space ($d_{\boldsymbol{\lambda}}^{\mathrm{low}} > 1$) is strictly
larger than in any non-ANOVA space with the same product weights $\boldsymbol{\gamma}$. -/
theorem anova_strictly_better_than_nonAnova
    {D_A : Type*} [MeasurableSpace D_A] {ρ_A : Measure D_A} [IsProbabilityMeasure ρ_A]
    {H_A : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℝ H_A]
    [CompleteSpace H_A] [RKHS ℝ H_A D_A ℝ] (hk_A : IsUnivariateKernel ρ_A H_A)
    (ha_A : IsAnovaKernel ρ_A H_A)
    {D_N : Type*} [MeasurableSpace D_N] {ρ_N : Measure D_N} [IsProbabilityMeasure ρ_N]
    {H_N : Type*} [NormedAddCommGroup H_N] [InnerProductSpace ℝ H_N]
    [CompleteSpace H_N] [RKHS ℝ H_N D_N ℝ] (hk_N : IsUnivariateKernel ρ_N H_N)
    (hna_N : ¬ IsAnovaKernel ρ_N H_N)
    {s : ℝ} (hs : 0 < s)
    {w : ProductWeights} (hw_mono : IsMonotonePosNullSeq w.γ)
    (hreg : lowerDecayRate w.γ = upperDecayRate w.γ)
    (hw_low : 1 < lowerDecayRate w.γ) (hw_up : upperDecayRate w.γ < ENNReal.ofReal (1 + s))
    (hlam_low_A : 1 < lowerDecayRate (univEigval hk_A))
    (hws_N : HasWeightedSolOp hk_N w)
    {cost : ℕ → ℝ} (hcost : CostFn cost)
    (hcost_asymp : CostAsympPow cost s) :
    convRateInf (infSolOp hk_N hws_N) cost <
      convRateInf (infAnovaSolOp hk_A ha_A
        ((isAssump2_of_pos_lowerDecayRate hk_A
          (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk_A))
        cost := by
  have hw_up_top : upperDecayRate w.γ < ⊤ := hw_up.trans ENNReal.ofReal_lt_top
  have hnonA_le := nonAnova_convRate_le hk_N hna_N hw_mono.pos hw_low hw_up_top hws_N hcost hs
    hcost_asymp.costGePow
  have hanova_ge := anova_convRate_lower hk_A ha_A hw_mono hw_low hlam_low_A hcost hs hcost_asymp
  let d : ℝ := (upperDecayRate w.γ).toReal
  have hd_eq : ENNReal.ofReal d = upperDecayRate w.γ := ENNReal.ofReal_toReal hw_up_top.ne
  have hd_gt1 : 1 < d := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal d := hd_eq.symm ▸ (hreg ▸ hw_low)
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at h1
  have hd_lt_s : d < 1 + s := by
    have h1 : ENNReal.ofReal d < ENNReal.ofReal (1 + s) := hd_eq.symm ▸ hw_up
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
  have hgap : ENNReal.ofReal ((d - 1) / (2 * s)) < ENNReal.ofReal (d / (2 * (1 + s))) := by
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hnonA_bd :
      convRateInf (infSolOp hk_N hws_N) cost ≤ ENNReal.ofReal ((d - 1) / (2 * s)) := by
    refine hnonA_le.trans ((min_le_right _ _).trans_eq ?_)
    rw [← hd_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
  have hanova_bd : ENNReal.ofReal (d / (2 * (1 + s))) ≤
      convRateInf (infAnovaSolOp hk_A ha_A
        ((isAssump2_of_pos_lowerDecayRate hk_A
          (lt_trans zero_lt_one hw_low)).bddAbove_weightSubset_eigval hk_A))
        cost := by
    refine le_trans ?_ hanova_ge
    refine le_min ?_ (by
      rw [hreg, ← hd_eq, ← ENNReal.ofReal_div_of_pos (by positivity)])
    have hhalf_lt : ENNReal.ofReal (d / (2 * (1 + s))) < ENNReal.ofReal (1 / 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
        (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hone_half : ENNReal.ofReal (1 / 2) < lowerDecayRate (univEigval hk_A) / 2 := by
      rw [show (1 / 2 : ℝ) = (1 : ℝ) / 2 by rfl, ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      exact ENNReal.div_lt_div_right two_ne_zero ENNReal.ofNat_ne_top hlam_low_A
    exact (hhalf_lt.trans hone_half).le
  exact hnonA_bd.trans_lt (hgap.trans_le hanova_bd)

end ComparisonCorollary

/-! ### Explicit Counterexample Refuting Literal Unrescaled Claim in `Prop:low_bound_non-ANOVA` -/

section CounterexampleDisproof

/-- Product weights $\gamma_j = \max(j - 1, 1)^{-2}$, so $\gamma_1 = \gamma_2 = 1$ and
$\gamma_j = (j - 1)^{-2}$ for $j \ge 2$. -/
def ceWeights : ProductWeights where
  γ j := ((max ((j : ℕ) - 1) 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  γ_antitone i j hij := by
    refine Real.rpow_le_rpow_of_nonpos ?_ ?_ (by norm_num)
    · exact_mod_cast (le_max_right ((i : ℕ) - 1) 1)
    · exact_mod_cast max_le_max_right 1 (Nat.sub_le_sub_right hij 1)
  γ_one_le := by norm_num
  γ_nonneg j := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Evaluation formula for `ceWeights`. -/
theorem ceWeights_def (j : ℕ+) :
    ceWeights.γ j = ((max ((j : ℕ) - 1) 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  unfold ceWeights; rfl

/-- First coordinate weight of `ceWeights` equals $1$. -/
theorem ceWeights_one : ceWeights.γ 1 = 1 := by simp [ceWeights_def]

/-- Second coordinate weight of `ceWeights` equals $1$. -/
theorem ceWeights_two : ceWeights.γ 2 = 1 := by simp [ceWeights_def]

/-- Strict positivity of `ceWeights`. -/
theorem ceWeights_pos (j : ℕ+) : 0 < ceWeights.γ j := by
  rw [ceWeights_def]
  exact Real.rpow_pos_of_pos (by exact_mod_cast (le_max_right ((j : ℕ) - 1) 1)) _

/-- `ceWeights.γ` is a monotone positive null sequence. -/
theorem ceWeights_isMonotonePosNullSeq : IsMonotonePosNullSeq ceWeights.γ := by
  refine (isMonotonePosNullSeq_def _).mpr ⟨(isPosNullSeq_def _).mpr ⟨ceWeights_pos, ?_⟩,
    ceWeights.γ_antitone⟩
  have hcast : Tendsto (fun j : ℕ+ ↦ ((max ((j : ℕ) - 1) 1 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨⟨Nat.ceil b + 2, Nat.succ_pos _⟩, fun j hj ↦ ?_⟩
    have hj_nat : Nat.ceil b + 2 ≤ (j : ℕ) := hj
    have h1 : (Nat.ceil b : ℝ) ≤ (max ((j : ℕ) - 1) 1 : ℕ) := by
      exact_mod_cast (le_trans (by omega : Nat.ceil b ≤ (j : ℕ) - 1) (le_max_left _ _))
    exact (Nat.le_ceil b).trans h1
  exact ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hcast).congr
    fun j ↦ (ceWeights_def j).symm

/-- Lower and upper polynomial decay rates of `ceWeights` both equal $2$. -/
theorem ceWeights_decayRates :
    lowerDecayRate ceWeights.γ = ENNReal.ofReal 2 ∧
      upperDecayRate ceWeights.γ = ENNReal.ofReal 2 := by
  refine polylog_decay_rates (α := 2) (c₁ := 1) (c₂ := 4) (β₁ := 0) (β₂ := 0) zero_lt_one
    ceWeights_pos ?_
  refine Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ (n : ℕ) := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hmax : ((max ((n : ℕ) - 1) 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [max_eq_left (by omega : 1 ≤ (n : ℕ) - 1)]
    push_cast [show 1 ≤ (n : ℕ) by omega]; ring
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hn1_le : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
  have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  simp only [Real.rpow_zero, mul_one, one_mul, ceWeights_def, hmax]
  refine ⟨Real.rpow_le_rpow_of_nonpos hn1_pos hn1_le (by norm_num : (-2 : ℝ) ≤ 0), ?_⟩
  have h2 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (n : ℝ) / 2) hhalf
    (by norm_num : (-2 : ℝ) ≤ 0)
  refine h2.trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow hn_pos.le (by norm_num)]
  norm_num [mul_comm]

/-- Lower decay rate of `ceWeights` is $2$. -/
theorem ceWeights_lowerDecayRate : lowerDecayRate ceWeights.γ = ENNReal.ofReal 2 :=
  ceWeights_decayRates.1

/-- Upper decay rate of `ceWeights` is $2$. -/
theorem ceWeights_upperDecayRate : upperDecayRate ceWeights.γ = ENNReal.ofReal 2 :=
  ceWeights_decayRates.2

private lemma ce_inner_single_left (k : ℕ+) (r : ℝ) (x : lp (fun _ : ℕ+ ↦ ℝ) 2) :
    ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 k r, x⟫ = r * x k := by
  rw [lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℕ+ ↦ ℝ) k r x,
    RCLike.inner_apply, conj_trivial, mul_comm]

private lemma ce_eigval_succ_sqrt_le (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (univEigval ce_hk ⟨n + 1, Nat.succ_pos n⟩) ≤
      (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
  rw [← univKerNthMinError_eq ce_hk n]
  let b : Fin n → CeRKHS := fun i ↦ ⟨lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)⟩
  have hb_orth : Orthonormal ℝ b := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · change ‖lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ)‖ = 1
      rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_one]
    · have hne : i.1.succPNat ≠ j.1.succPNat := fun heq ↦ hij (Fin.ext (by
        have := congrArg (fun k : ℕ+ ↦ (k : ℕ)) heq
        simp only [Nat.succPNat_coe] at this; omega))
      dsimp only
      rw [inner_ceRKHS]
      change ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ),
          lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 j.1.succPNat (1 : ℝ)⟫ = 0
      rw [ce_inner_single_left, lp.coeFn_single, Pi.single_eq_of_ne hne, mul_zero]
  let A : UnivKerLinAlgo ceMeasure CeRKHS :=
    { n := n
      η := b
      g := fun i ↦ univKerSolOp ce_hk (b i) }
  have hmin : univKerNthMinError ce_hk n ≤ worstCaseError (univKerSolOp ce_hk) A.eval :=
    csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact worstCaseError_nonneg _ _⟩ ⟨A, le_rfl, rfl⟩
  refine hmin.trans (worstCaseError_le_of_bound _ _ (by positivity) fun f ↦ ?_)
  let s : CeRKHS := ∑ i : Fin n, ⟪b i, f⟫ • b i
  let r : CeRKHS := f - s
  have hdiff : univKerSolOp ce_hk f - A.eval f = univKerSolOp ce_hk r := by
    rw [map_sub, sub_right_inj, UnivKerLinAlgo.eval_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [A, map_smul]
  have hr_orth : ∀ i : Fin n, ⟪b i, r⟫ = 0 := fun i ↦ by
    change ⟪b i, f - ∑ j : Fin n, ⟪b j, f⟫ • b j⟫ = 0
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hb_orth.1 i, one_pow, mul_one, sub_self]
    · intro j _ hji
      rw [inner_smul_right, hb_orth.2 hji.symm, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hr_norm_le : ‖r‖ ≤ ‖f‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hsr : ⟪s, r⟫ = 0 := by
      dsimp only [s]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real, hr_orth i, mul_zero]
    have hf_sq : ‖f‖ ^ 2 = ‖s‖ ^ 2 + ‖r‖ ^ 2 := by
      rw [show f = s + r from (add_sub_cancel _ _).symm, norm_add_sq_real, hsr, mul_zero,
        add_zero]
    linarith [sq_nonneg ‖s‖]
  have hr_toLp_le (k : ℕ+) (hk : (k : ℕ) ≤ n) : r.toLp k = 0 := by
    have hk1 : 1 ≤ (k : ℕ) := k.pos
    let i : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    have hi_eq : i.1.succPNat = k :=
      Subtype.ext (by change (k : ℕ) - 1 + 1 = (k : ℕ); omega)
    have h0 := hr_orth i
    rw [inner_ceRKHS] at h0
    have h0' : ⟪lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 i.1.succPNat (1 : ℝ), r.toLp⟫ = 0 := h0
    rw [hi_eq, ce_inner_single_left, one_mul] at h0'
    exact h0'
  have hr_pointwise (x : ℕ) :
      r x ^ 2 ≤ ((1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * ‖f‖) ^ 2 := by
    rcases x with _ | _ | m
    · rw [ce_apply]
      have h0 : ceKerVec 0 = 0 := rfl
      rw [h0, inner_zero_left, zero_pow two_ne_zero]; positivity
    · rw [ce_apply, inner_ceRKHS]
      have h1 : (ceKerVec 1).toLp = lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ) := rfl
      rw [h1, ce_inner_single_left, one_mul, hr_toLp_le 1 (by simpa using hn),
        zero_pow two_ne_zero]
      positivity
    · rw [ce_apply, inner_ceRKHS]
      have h2 : (ceKerVec (m + 2)).toLp =
          lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (1 : ℕ+) (1 : ℝ) +
            lp.single (E := fun _ : ℕ+ ↦ ℝ) 2 (m + 1).succPNat (ceSigma (m + 1).succPNat) := rfl
      rw [h2, inner_add_left, ce_inner_single_left, ce_inner_single_left, one_mul,
        hr_toLp_le 1 (by simpa using hn), zero_add]
      let k : ℕ+ := (m + 1).succPNat
      have hk_coe : (k : ℕ) = m + 2 := Nat.succPNat_coe _
      by_cases hkn : m + 2 ≤ n
      · rw [hr_toLp_le k (hk_coe ▸ hkn), mul_zero, zero_pow two_ne_zero]; positivity
      · push Not at hkn
        have hsig_eq : ceSigma k = (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (k : ℕ) := rfl
        have hsig_le : ceSigma k ≤ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [hsig_eq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by rw [hk_coe]; omega)) (by norm_num)
        have hgk : |r.toLp k| ≤ ‖f‖ := by
          refine le_trans ?_ hr_norm_le
          simpa only [norm_ceRKHS, Real.norm_eq_abs] using
            lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) r.toLp k
        have habs :
            |ceSigma k * r.toLp k| ≤ (1 / 1000 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) * ‖f‖ := by
          rw [abs_mul, abs_of_pos (ceSigma_pos k)]
          exact mul_le_mul hsig_le hgk (abs_nonneg _) (by positivity)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hdiff]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_univKerSolOp_sq_eq_integral ce_hk r]
  simpa using integral_mono ((memLp_two_iff_integrable_sq
    (ce_hk.measurable_eval r).aestronglyMeasurable).mp (memLp_eval ce_hk r))
    (integrable_const _) hr_pointwise

/-- Lower decay rate of the univariate eigenvalues of `ce_hk` exceeds $1$. -/
theorem one_lt_lowerDecayRate_ce_eigval : 1 < lowerDecayRate (univEigval ce_hk) := by
  have hsum_nat :
      Summable fun m : ℕ ↦ univEigval ce_hk ⟨m + 2, Nat.succ_pos _⟩ ^ (1 / (2 : ℝ)) := by
    refine (summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
        (fun m ↦ Real.rpow_nonneg (univEigval_pos ce_hk _).le _) fun m ↦ ?_
    rw [← Real.sqrt_eq_rpow]
    refine (ce_eigval_succ_sqrt_le (m + 1) (by omega)).trans ?_
    have hpow : (1 / 2 : ℝ) ^ (m + 1 + 1) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have hsum_shift : Summable fun m : ℕ ↦ univEigval ce_hk (φ (m + 1)) ^ (1 / (2 : ℝ)) :=
    hsum_nat.congr fun m ↦
      congrArg (fun k : ℕ+ ↦ univEigval ce_hk k ^ (1 / (2 : ℝ))) (PNat.eq rfl)
  have hsum_pnat : Summable fun k : ℕ+ ↦ univEigval ce_hk k ^ (1 / (2 : ℝ)) :=
    φ.summable_iff.mp ((summable_nat_add_iff 1).mp hsum_shift)
  have hle := le_lowerDecayRate_of_summable (r := 2) zero_lt_two hsum_pnat
  exact (ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two).trans_le
    hle

/-- Non-vacuity check: `(ceMeasure, CeRKHS, ceWeights)` satisfies all standing Section 2 and
Section 4 hypotheses jointly. -/
theorem ce_nonAnova_standing_hypotheses :
    IsProbabilityMeasure ceMeasure ∧
      IsUnivariateKernel ceMeasure CeRKHS ∧
      ¬ IsAnovaKernel ceMeasure CeRKHS ∧
      IsMonotonePosNullSeq ceWeights.γ ∧
      1 < lowerDecayRate ceWeights.γ ∧
      upperDecayRate ceWeights.γ < ⊤ ∧
      1 < lowerDecayRate (univEigval ce_hk) ∧
      HasWeightedSolOp ce_hk ceWeights :=
  ⟨isProbabilityMeasure_ceMeasure, ce_hk, ce_not_anova, ceWeights_isMonotonePosNullSeq,
    by rw [ceWeights_lowerDecayRate, ← ENNReal.ofReal_one]
       exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two,
    by rw [ceWeights_upperDecayRate]; exact ENNReal.ofReal_lt_top,
    one_lt_lowerDecayRate_ce_eigval,
    hasWeightedSolOp_of_one_lt_lowerDecayRate ce_hk
      (by rw [ceWeights_lowerDecayRate, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two)⟩

private lemma inner_infLift_singleton_ce (i j : ℕ+) :
    ⟪infLiftL2 ceMeasure {i} (subspaceSolOp ce_hk {i} (singletonSubspaceEquiv CeRKHS i ceE1)),
      infLiftL2 ceMeasure {j} (subspaceSolOp ce_hk {j} (singletonSubspaceEquiv CeRKHS j ceE1))⟫ =
      if i = j then (99 / 100 : ℝ) else (99 / 100 : ℝ) ^ 2 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, real_inner_self_eq_norm_sq,
      (infLiftL2 ceMeasure {i}).norm_map, norm_subspaceSolOp_sq_eq_integral,
      ← norm_univKerSolOp_ce_e1, norm_univKerSolOp_sq_eq_integral ce_hk ceE1]
    have heq : (fun z : ({i} : Finset ℕ+) → ℕ ↦ (singletonSubspaceEquiv CeRKHS i ceE1 z) ^ 2) =
        fun z ↦ ∏ k : ({i} : Finset ℕ+), ceE1 (z k) ^ 2 := by
      ext z
      rw [singletonSubspaceEquiv_apply, Fintype.prod_unique,
        Subsingleton.elim (default : ({i} : Finset ℕ+)) ⟨i, Finset.mem_singleton_self i⟩]
    rw [heq, prodMeasure_def,
      integral_fintype_prod_eq_prod (fun (_ : ({i} : Finset ℕ+)) y ↦ ceE1 y ^ 2),
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ← infLiftL2_subspaceLiftL2 ceMeasure
        (Finset.subset_union_left (s₁ := {i}) (s₂ := {j})),
      ← infLiftL2_subspaceLiftL2 ceMeasure
        (Finset.subset_union_right (s₁ := {i}) (s₂ := {j})),
      (infLiftL2 ceMeasure ({i} ∪ {j})).inner_map_map,
      inner_subspaceLiftL2_subspaceSolOp]
    have heq : (fun x : ↥(({i} : Finset ℕ+) ∪ {j}) → ℕ ↦
        singletonSubspaceEquiv CeRKHS i ceE1
            (Finset.restrict₂ (π := fun _ : ℕ+ ↦ ℕ) Finset.subset_union_left x) *
          singletonSubspaceEquiv CeRKHS j ceE1
            (Finset.restrict₂ (π := fun _ : ℕ+ ↦ ℕ)
              Finset.subset_union_right x)) =
        fun x ↦ ∏ k : ↥(({i} : Finset ℕ+) ∪ {j}), ceE1 (x k) := by
      ext x
      rw [singletonSubspaceEquiv_apply, singletonSubspaceEquiv_apply]
      let iu : ↥(({i} : Finset ℕ+) ∪ {j}) :=
        ⟨i, Finset.subset_union_left (Finset.mem_singleton_self i)⟩
      let ju : ↥(({i} : Finset ℕ+) ∪ {j}) :=
        ⟨j, Finset.subset_union_right (Finset.mem_singleton_self j)⟩
      have huniv : (Finset.univ : Finset ↥(({i} : Finset ℕ+) ∪ {j})) = {iu, ju} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases Finset.mem_union.mp k.2 with hki | hkj
        · left; exact Subtype.ext (Finset.mem_singleton.mp hki)
        · right; exact Subtype.ext (Finset.mem_singleton.mp hkj)
      rw [huniv, Finset.prod_pair (fun h ↦ hij (congrArg Subtype.val h))]
      rfl
    rw [heq, prodMeasure_def,
      integral_fintype_prod_eq_prod
        (fun (_ : ↥(({i} : Finset ℕ+) ∪ {j})) y ↦ ceE1 y),
      Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_union_of_disjoint
        (Finset.disjoint_singleton.mpr hij),
      Finset.card_singleton, Finset.card_singleton, integral_ce_e1]

/-- Counterexample to the literal unrescaled error bound of Proposition 2: on the concrete
standing-hypothesis space `(ceMeasure, CeRKHS, ceWeights)`, with
$c = 3/4 \in (1 / d_{\boldsymbol{\gamma}}^{\mathrm{low}}, 1)$ and $\varepsilon = 999/1000 \in
(0, 1)$, the unrescaled algorithm `scaledAnovaOptLinAlgo` has worst-case error strictly larger
than $\varepsilon$. -/
theorem prop_low_bound_nonAnova_literal_false :
    let hc0 : 0 < (3 / 4 : ℝ) := by norm_num
    let hc1 : (3 / 4 : ℝ) < 1 := by norm_num
    let hc_gt : 1 / lowerDecayRate ceWeights.γ < ENNReal.ofReal (3 / 4) := by
      rw [ceWeights_lowerDecayRate, one_div, ← ENNReal.ofReal_inv_of_pos zero_lt_two]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    let hw_c := isAssump2_scaledWeights ce_hk ceWeights hc0.le hc_gt hc1
    let hx₀ := nonempty_domainX_of_one_lt_lowerDecayRate ce_hk
      (by rw [ceWeights_lowerDecayRate, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two)
    let hws := hasWeightedSolOp_of_one_lt_lowerDecayRate ce_hk
      (by rw [ceWeights_lowerDecayRate, ← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr one_lt_two)
    let hε : 0 < (999 / 1000 : ℝ) := by norm_num
    ¬ (worstCaseError (infSolOp ce_hk hws)
        (scaledAnovaOptLinAlgo ce_hk hx₀ hc0.le hc1 hw_c (999 / 1000) hε).eval ≤
          999 / 1000) := by
  intro hc0 hc1 hc_gt hw_c hx₀ hws hε hle
  let ε : ℝ := 999 / 1000
  let u₁ : ActiveSubsets ceWeights := ⟨{1}, by simp [ceWeights_pos 1]⟩
  let u₂ : ActiveSubsets ceWeights := ⟨{2}, by simp [ceWeights_pos 2]⟩
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ by
    have h1 : ({1} : Finset ℕ+) = {2} := congrArg Subtype.val h
    have : (1 : ℕ+) ∈ ({2} : Finset ℕ+) := h1 ▸ Finset.mem_singleton_self 1
    simp at this
  let g₁ := compIncl ce_hk hx₀ u₁ (singletonSubspaceEquiv CeRKHS 1 ceE1)
  let g₂ := compIncl ce_hk hx₀ u₂ (singletonSubspaceEquiv CeRKHS 2 ceE1)
  let f : WeightedRKHS CeRKHS ceWeights := (Real.sqrt 2)⁻¹ • (g₁ + g₂)
  have hg₁_norm : ‖g₁‖ ^ 2 = 1 := by
    dsimp only [g₁]
    rw [norm_compIncl_sq, (singletonSubspaceEquiv CeRKHS 1).norm_map, norm_ceE1]
    simp [u₁, ceWeights_one]
  have hg₂_norm : ‖g₂‖ ^ 2 = 1 := by
    dsimp only [g₂]
    rw [norm_compIncl_sq, (singletonSubspaceEquiv CeRKHS 2).norm_map, norm_ceE1]
    simp [u₂, ceWeights_two]
  have hg_orth : ⟪g₁, g₂⟫ = 0 := inner_compIncl_eq_zero ce_hk hx₀ hu₁₂ _ _
  have hf_norm : ‖f‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two, norm_add_sq_real, hg₁_norm, hg₂_norm, hg_orth]
    norm_num
  have hopt_empty : ∀ p ∈ anovaOptFinset ce_hk hw_c ε hε, p.1.1 = ∅ := fun p hp ↦ by
    rw [mem_anovaOptFinset_iff] at hp
    by_contra hne
    obtain ⟨_, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hcard : 0 < p.1.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hprod_le : weightSubset (scaledWeights ceWeights hc0.le hc1.le) p.1.1 *
          prodEigval (univEigval ce_hk) p.1.1 p.2 ≤ univEigval ce_hk 1 := by
      have hw1 := weightSubset_le_one (scaledWeights ceWeights hc0.le hc1.le) p.1.1
      have heig_le := (prodEigval_le_pow ce_hk p.1.1 p.2).trans
        (pow_le_of_le_one (univEigval_pos ce_hk 1).le
          (ce_eigval_one_lt.le.trans (by norm_num)) hcard.ne')
      exact (mul_le_mul hw1 heig_le (prodEigval_pos ce_hk p.1.1 p.2).le zero_le_one).trans
        (by rw [one_mul])
    have h995 := hprod_le.trans_lt ce_eigval_one_lt
    have hbad : (999 / 1000 : ℝ) ^ 2 < 995 / 1000 := hp.trans h995
    norm_num at hbad
  have hA_eval : (scaledAnovaOptLinAlgo ce_hk hx₀ hc0.le hc1 hw_c ε hε).eval f = 0 := by
    rw [scaledAnovaOptLinAlgo_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_empty : p.1.1 = ∅ := hopt_empty p hp
    have hu_empty : ((activeSubsetsScaledEquiv ceWeights hc0.le hc1).symm p.1).1 = ∅ := by
      rw [activeSubsetsScaledEquiv_symm_coe, hp_empty]
    have hne₁ : (activeSubsetsScaledEquiv ceWeights hc0.le hc1).symm p.1 ≠ u₁ := fun h ↦ by
      have h1 : (∅ : Finset ℕ+) = {1} := hu_empty.symm.trans (congrArg Subtype.val h)
      exact Finset.empty_ne_singleton 1 h1
    have hne₂ : (activeSubsetsScaledEquiv ceWeights hc0.le hc1).symm p.1 ≠ u₂ := fun h ↦ by
      have h2 : (∅ : Finset ℕ+) = {2} := hu_empty.symm.trans (congrArg Subtype.val h)
      exact Finset.empty_ne_singleton 2 h2
    have hproj : compProj ((activeSubsetsScaledEquiv ceWeights hc0.le hc1).symm p.1) f = 0 := by
      dsimp only [f, g₁, g₂]
      rw [map_smul, map_add, compProj_compIncl_of_ne ce_hk hx₀ hne₁,
        compProj_compIncl_of_ne ce_hk hx₀ hne₂, add_zero, smul_zero]
    dsimp only
    rw [hproj, inner_zero_left, zero_smul]
  have hS_sq : ‖infSolOp ce_hk hws f‖ ^ 2 = 19701 / 10000 := by
    let T₁ :=
      infLiftL2 ceMeasure {1} (subspaceSolOp ce_hk {1} (singletonSubspaceEquiv CeRKHS 1 ceE1))
    let T₂ :=
      infLiftL2 ceMeasure {2} (subspaceSolOp ce_hk {2} (singletonSubspaceEquiv CeRKHS 2 ceE1))
    have hSf : infSolOp ce_hk hws f = (Real.sqrt 2)⁻¹ • (T₁ + T₂) := by
      dsimp only [f, g₁, g₂, T₁, T₂]
      rw [map_smul, map_add, infSolOp_compIncl, infSolOp_compIncl]
    rw [hSf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      mul_pow, inv_pow, Real.sq_sqrt zero_le_two, norm_add_sq_real,
      ← real_inner_self_eq_norm_sq T₁, ← real_inner_self_eq_norm_sq T₂,
      inner_infLift_singleton_ce 1 1, inner_infLift_singleton_ce 1 2,
      inner_infLift_singleton_ce 2 2]
    norm_num
  have herr_sq : ‖infSolOp ce_hk hws f -
      (scaledAnovaOptLinAlgo ce_hk hx₀ hc0.le hc1 hw_c ε hε).eval f‖ ^ 2 ≤ ε ^ 2 := by
    have hnorm : ‖infSolOp ce_hk hws f -
        (scaledAnovaOptLinAlgo ce_hk hx₀ hc0.le hc1 hw_c ε hε).eval f‖ ≤ ε := by
      have h1 := (norm_sub_le_worstCaseError (infSolOp ce_hk hws)
        (scaledAnovaOptLinAlgo ce_hk hx₀ hc0.le hc1 hw_c ε hε).eval f).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg f))
      rwa [hf_norm, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [hA_eval, sub_zero, hS_sq] at herr_sq
  dsimp only [ε] at herr_sq
  norm_num at herr_sq

end CounterexampleDisproof

end Papers.arxiv_2301_13177
