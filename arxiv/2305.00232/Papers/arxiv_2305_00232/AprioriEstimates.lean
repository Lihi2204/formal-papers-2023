module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernd Hofmann, Chantal Klinkhammer, Robert Plato, "New results for variational regularization with
oversmoothing penalty term in Banach spaces", arXiv:2305.00232 (v1),
https://arxiv.org/abs/2305.00232. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_00232.AuxElements

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A Priori Error Estimates, Convergence Rates, and Misfit Behavior

This module formalizes the core variational regularization estimates, a priori parameter-choice
theorems, and misfit monotonicity/limit behavior from Sections 3, 4, and 7.5 of
`arXiv:2305.00232v1`:

* Lemma `\ref{th:upardel_lemma}` (`Papers.arxiv_2305_00232.upardel_lemma`): small-parameter
  bounds on the regularized objective
  `(‖F u - fδ‖^r + α ‖u - ubar‖₁^r)^(1/r)` and `max ‖F u - fδ‖ (α^(1/r) ‖u - ubar‖₁)` in terms
  of a bounded scale function `f₂(α)` with no-smoothness, Hölder, and logarithmic decay.
* Theorem `\ref{th:upardel-esti}` (`Papers.arxiv_2305_00232.upardel_esti`): the fundamental
  a priori error estimate `‖u - u†‖ ≤ f₁(α) + K₁ * (δ / α^(κ a))` for `0 < α ≤ α₀` and
  `0 < δ ≤ δ₀`, proved via scale moment interpolation between `X_{-a}(G)` and `X₁(G)`.
* Theorem `\ref{th:apriori}` (`Papers.arxiv_2305_00232.apriori_noSmoothness`,
  `Papers.arxiv_2305_00232.apriori_holder`,
  `Papers.arxiv_2305_00232.apriori_holder_of_tendsto_div`,
  `Papers.arxiv_2305_00232.apriori_lowOrder`,
  `Papers.arxiv_2305_00232.apriori_lowOrder_of_tendsto_div`): convergence and convergence rates
  under a priori parameter choices in the no-smoothness, Hölder, and low-order regimes.
* Proposition `\ref{th:misfit-behavior}` (`Papers.arxiv_2305_00232.misfit_behavior`): full
  monotonicity and boundary limits (`α → 0⁺` and `α → ∞`) of the misfit `α ↦ ‖F (u α) - fδ‖` and
  large-parameter convergence `u α → ubar`.

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_00232.upardel_lemma`
* `Papers.arxiv_2305_00232.upardel_esti`
* `Papers.arxiv_2305_00232.kappaParam_mul_a_lt_one_iff`
* `Papers.arxiv_2305_00232.apriori_noSmoothness`
* `Papers.arxiv_2305_00232.apriori_holder`
* `Papers.arxiv_2305_00232.apriori_holder_of_tendsto_div`
* `Papers.arxiv_2305_00232.apriori_lowOrder`
* `Papers.arxiv_2305_00232.apriori_lowOrder_of_tendsto_div`
* `Papers.arxiv_2305_00232.misfit_behavior`

## Source correspondence

Formalizes material from `HKP_arxiv.tex` (`arXiv:2305.00232v1`):
* Section 7.5: Lemma `\ref{th:upardel_lemma}`.
* Section 3: Theorems `\ref{th:upardel-esti}` and
  `\ref{th:apriori}`.
* Section 4: Proposition `\ref{th:misfit-behavior}`.

## Formalization notes

* In Theorem `\ref{th:apriori}`, item 3 (low-order smoothness, `arXiv:2305.00232v1`, Section 3,
  lines 430--437), the linear a priori parameter choice `α(δ) ~ δ` requires the sharp exponent
  condition `a / (a + 1) < r` (equivalently `κ * a < 1`, proved in `kappaParam_mul_a_lt_one_iff`).
  When `0 < r ≤ a / (a + 1)`, one has `κ * a ≥ 1`, so the stability term
  `δ / α(δ) ^ (κ * a) ~ δ ^ (1 - κ * a)` fails to converge to `0` as `δ → 0⁺`. The condition
  `a / (a + 1) < r` holds automatically whenever `1 ≤ r`, and is added explicitly to
  `apriori_lowOrder` and `apriori_lowOrder_of_tendsto_div` (see
  `Papers/arxiv_2305_00232/README.md`, Formalization Notes, Item 1, and counterexamples in
  `Papers.arxiv_2305_00232.Errata`).
* Assumption `\ref{th:main_assump}` does not assume `u† ∈ closure (range G)`, which is
  nevertheless required for Lemma `\ref{th:upardel_lemma}` (where the source proof at line 1542
  begins with `Let u† ∈ closure (R(G))`), for the auxiliary-element proof and `f₁(α) → 0`
  conclusion of Theorem `\ref{th:upardel-esti}` (`upardel_esti`), and for the small-`α` bound
  `lim_{α → 0⁺} ‖F(u_α^δ) - fδ‖ ≤ e_r δ` in Proposition `\ref{th:misfit-behavior}`. Without
  `u† ∈ closure (range G)`, literal Lemma `\ref{th:upardel_lemma}` and Proposition
  `\ref{th:misfit-behavior}` (as well as the `f₁(α) → 0` version of `upardel_esti`) fail on
  `L^∞(0, 1)` (counterexamples in `Papers.arxiv_2305_00232.ErrataNonDense`; see
  `Papers/arxiv_2305_00232/README.md`, Formalization Notes, Item 3). In `WellPosedness.lean`
  and `misfit_behavior`, monotonicity, limit existence, and both `α → ∞` limits hold
  unconditionally under `MainAssumptions`, while `L ≤ erConst A.r * δ` requires
  `u† ∈ closure (range G)`.
-/

public section
noncomputable section

open Asymptotics Filter Set Topology

namespace Papers.arxiv_2305_00232

/-! ### Private Algebraic and Asymptotic Helpers -/

section Helpers

private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hpow : Tendsto (fun t : ℝ ↦ t ^ q) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ q)) :=
      (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hq.ne'] using hpow
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Real.rpow_pos_of_pos ht q

private lemma lowOrderPhi_rpow {q t : ℝ} (ht : 0 < t) :
    lowOrderPhi (t ^ q) = q⁻¹ * lowOrderPhi t := by
  rw [lowOrderPhi_eq_neg_log_inv, lowOrderPhi_eq_neg_log_inv, Real.log_rpow ht,
    show -(q * Real.log t) = q * (-Real.log t) by ring, mul_inv]

private lemma isBigO_comp_rpow_of_holder {g : ℝ → ℝ} {κ p : ℝ} (hκ : 0 < κ)
    (hg : g =O[𝓝[>] 0] fun β ↦ β ^ p) :
    (fun α : ℝ ↦ g (α ^ κ)) =O[𝓝[>] 0] fun α : ℝ ↦ α ^ (κ * p) := by
  refine (hg.comp_tendsto (tendsto_rpow_nhdsGT_zero hκ)).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  rw [Function.comp_apply, ← Real.rpow_mul hα.le]

private lemma isBigO_comp_rpow_of_lowOrder {g : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hg : g =O[𝓝[>] 0] lowOrderPhi) :
    (fun α : ℝ ↦ g (α ^ κ)) =O[𝓝[>] 0] lowOrderPhi := by
  have hscale : (fun α : ℝ ↦ lowOrderPhi (α ^ κ)) =O[𝓝[>] 0] lowOrderPhi := by
    refine ((isBigO_refl lowOrderPhi (𝓝[>] 0)).const_mul_left κ⁻¹).congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (lowOrderPhi_rpow hα).symm
  exact (hg.comp_tendsto (tendsto_rpow_nhdsGT_zero hκ)).trans hscale

private lemma isBigO_max_of_nonneg {l : Filter ℝ} {f g h : ℝ → ℝ}
    (hf0 : ∀ᶠ x in l, 0 ≤ f x) (hg0 : ∀ᶠ x in l, 0 ≤ g x)
    (hf : f =O[l] h) (hg : g =O[l] h) :
    (fun x ↦ max (f x) (g x)) =O[l] h := by
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hf.add hg)
  filter_upwards [hf0, hg0] with x hfx hgx
  rw [one_mul, Real.norm_of_nonneg (le_trans hfx (le_max_left _ _)),
    Real.norm_of_nonneg (add_nonneg hfx hgx)]
  exact max_le (le_add_of_nonneg_right hgx) (le_add_of_nonneg_left hfx)

private lemma max_le_rpow_add_rpow_inv {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y ≤ (x ^ r + y ^ r) ^ (1 / r) := by
  have hinv : 0 ≤ 1 / r := div_nonneg zero_le_one hr.le
  refine max_le ?_ ?_
  · calc x = (x ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul hx, mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (x ^ r + y ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx r)
            (le_add_of_nonneg_right (Real.rpow_nonneg hy r)) hinv
  · calc y = (y ^ r) ^ (1 / r) := by
          rw [← Real.rpow_mul hy, mul_one_div_cancel hr.ne', Real.rpow_one]
      _ ≤ (x ^ r + y ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hy r)
            (le_add_of_nonneg_left (Real.rpow_nonneg hx r)) hinv

private lemma comparable_nhdsGT_zero {α g : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hg : Tendsto g (𝓝[>] 0) (𝓝[>] 0))
    (hα : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ ≤ α δ / g δ ∧ α δ / g δ ≤ c₂) :
    0 < c₂ ∧ (∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ * g δ ≤ α δ ∧ α δ ≤ c₂ * g δ) ∧
      Tendsto α (𝓝[>] 0) (𝓝[>] 0) := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨δ, hδ⟩ := hα.exists
  have hc₂ : 0 < c₂ := hc₁.trans_le (hδ.1.trans hδ.2)
  have hg_pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := hg.eventually self_mem_nhdsWithin
  have hsand : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ * g δ ≤ α δ ∧ α δ ≤ c₂ * g δ := by
    filter_upwards [hg_pos, hα] with δ hgp hαδ
    exact ⟨(le_div_iff₀ hgp).mp hαδ.1, (div_le_iff₀ hgp).mp hαδ.2⟩
  refine ⟨hc₂, hsand, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_⟩
  · have hupper : Tendsto (fun δ : ℝ ↦ c₂ * g δ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hg.mono_right nhdsWithin_le_nhds).const_mul c₂
    refine squeeze_zero' ?_ (hsand.mono fun _ h ↦ h.2) hupper
    filter_upwards [hg_pos, hsand] with δ hgp hs
    exact le_trans (mul_nonneg hc₁.le hgp.le) hs.1
  · filter_upwards [hg_pos, hsand] with δ hgp hs
    exact lt_of_lt_of_le (mul_pos hc₁ hgp) hs.1

private lemma tendsto_nhdsGT_zero_of_monotoneOn_bddBelow {g : ℝ → ℝ}
    (hmono : MonotoneOn g (Ioi 0)) (hbdd : ∀ α ∈ Ioi (0 : ℝ), 0 ≤ g α) :
    ∃ L : ℝ, Tendsto g (𝓝[>] 0) (𝓝 L) := by
  let S : Set ℝ := g '' Ioi 0
  have hne : S.Nonempty := ⟨g 1, 1, one_pos, rfl⟩
  have hlb : BddBelow S := ⟨0, fun y ⟨α, hα, hy⟩ ↦ hy ▸ hbdd α hα⟩
  refine ⟨sInf S, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨y, ⟨α₁, hα₁, rfl⟩, hy_lt⟩ := Real.lt_sInf_add_pos hne hε
  filter_upwards [Ioo_mem_nhdsGT hα₁] with α hα
  have hge : sInf S ≤ g α := csInf_le hlb ⟨α, hα.1, rfl⟩
  have hle : g α ≤ g α₁ := hmono hα.1 hα₁ hα.2.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

end Helpers

/-- Equivalence between `kappaParam r a * a < 1` and the sharp exponent bound `a / (a + 1) < r`
for `0 < r` and `0 < a`. -/
theorem kappaParam_mul_a_lt_one_iff {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    kappaParam r a * a < 1 ↔ a / (a + 1) < r := by
  have ha1 : 0 < a + 1 := by linarith
  have hden : 0 < r * (a + 1) := mul_pos hr ha1
  rw [kappaParam_def, one_div_mul_eq_div, div_lt_one hden, div_lt_iff₀ ha1]

section MainEstimates

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace.SeparableSpace Z]
  {eZ : X ≃ₗᵢ[ℝ] StrongDual ℝ Z}

/-! ### 1. Lemma `\ref{th:upardel_lemma}`: Small-Parameter Objective Bound -/

private lemma upardel_lemma_aux (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p₀ cStar cS : ℝ} (R : A.G.PosTypeRegFamily p₀ cStar cS) (hp₀ : 1 + A.a ≤ p₀)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    let κ : ℝ := kappaParam A.r A.a
    let f₂ : ℝ → ℝ := fun α ↦
      erConst A.r *
        (A.c_b * auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) + auxG3 A.G R A.ubar A.u_dag (α ^ κ))
    ∃ α₀ : ℝ, 0 < α₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → 0 ≤ f₂ α ∧ f₂ α ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ : Y⦄ ⦃u : X⦄, 0 < α → α ≤ α₀ → 0 ≤ δ → ‖fδ - A.f_dag‖ ≤ δ →
        IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u →
          (‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r) ^ (1 / A.r) ≤
            f₂ α * α ^ (κ * A.a) + erConst A.r * δ ∧
          max ‖A.F u - fδ‖ (α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (u - A.ubar)) ≤
            f₂ α * α ^ (κ * A.a) + erConst A.r * δ) ∧
      Tendsto f₂ (𝓝[>] 0) (𝓝 0) ∧
      (∀ {p : ℝ}, 0 < p → p ≤ 1 → A.u_dag ∈ A.G.posTypeScaleSubmodule p →
        f₂ =O[𝓝[>] 0] fun α ↦ α ^ (κ * p)) ∧
      (A.u_dag ∈ A.G.posTypeLogDomain → f₂ =O[𝓝[>] 0] lowOrderPhi) := by
  intro κ f₂
  have hκ : 0 < κ := kappaParam_pos A.r_pos A.a_pos
  have hκa : 0 < κ * A.a := mul_pos hκ A.a_pos
  have hβ_lim : Tendsto (fun α : ℝ ↦ α ^ κ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_rpow_nhdsGT_zero hκ
  have hg2_lim : Tendsto (fun α : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) :=
    (auxG2_tendsto_zero A R hp₀ hu_dag).comp hβ_lim
  have hg3_lim : Tendsto (fun α : ℝ ↦ auxG3 A.G R A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) :=
    (auxG3_tendsto_zero A R hu_dag).comp hβ_lim
  have hpow_lim : Tendsto (fun α : ℝ ↦ α ^ (κ * A.a)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero hκa).mono_right nhdsWithin_le_nhds
  have hnorma_lim : Tendsto
      (fun α : ℝ ↦ A.G.posTypeScaleNorm (-A.a)
        (auxElem A.G R A.ubar A.u_dag (α ^ κ) - A.u_dag)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun α : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hg2_lim.mul hpow_lim
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag (Real.rpow_pos_of_pos hα κ),
      ← Real.rpow_mul hα.le]
  have hev_all : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      auxElem A.G R A.ubar A.u_dag (α ^ κ) ∈ A.DF ∧
        auxElem A.G R A.ubar A.u_dag (α ^ κ) ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) ∧
        A.G.posTypeScaleNorm (-A.a) (auxElem A.G R A.ubar A.u_dag (α ^ κ) - A.u_dag) ≤ A.c₀ := by
    filter_upwards [auxElem_mem_D_eventually_kappa A R hu_dag,
      hnorma_lim.eventually (gt_mem_nhds A.c₀_pos)] with α hDα hc₀α
    exact ⟨hDα.1, hDα.2, hc₀α.le⟩
  obtain ⟨α₀, hα₀, hIoc⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev_all
  refine ⟨α₀, hα₀, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := auxG_bounded A R hp₀
    refine ⟨erConst A.r * (A.c_b * C + C), fun α hα ↦ ?_⟩
    have hβ_pos : 0 < α ^ κ := Real.rpow_pos_of_pos hα κ
    have hbd := hC hβ_pos
    refine ⟨mul_nonneg (erConst_pos A.r).le
      (add_nonneg (mul_nonneg A.c_b_pos.le (auxG2_nonneg _ _ _ _ _ hβ_pos.le))
        (auxG3_nonneg _ _ _ _ hβ_pos.le)), ?_⟩
    dsimp only [f₂]
    gcongr
    · exact (erConst_pos A.r).le
    · exact A.c_b_pos.le
    · exact hbd.2.1
    · exact hbd.2.2
  · intro α δ fδ u hα hα_le hδ hfδ hu
    have hβ_pos : 0 < α ^ κ := Real.rpow_pos_of_pos hα κ
    obtain ⟨haux_DF, haux_range, haux_c₀⟩ := hIoc ⟨hα, hα_le⟩
    set uaux := auxElem A.G R A.ubar A.u_dag (α ^ κ)
    have hopt := hu.real_le A.injective_G A.r_pos hα A.ubar_mem_DF haux_DF
      (auxElem_sub_ubar_mem_range A.G R A.ubar A.u_dag hβ_pos)
    have hpen_eq : ∀ v : X, α * A.G.posTypeScaleNorm 1 (v - A.ubar) ^ A.r =
        (α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (v - A.ubar)) ^ A.r := fun v ↦ by
      rw [Real.mul_rpow (Real.rpow_nonneg hα.le _) (A.G.posTypeScaleNorm_nonneg 1 _),
        ← Real.rpow_mul hα.le, one_div_mul_cancel A.r_pos.ne', Real.rpow_one]
    have hlhs_nn : 0 ≤ ‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r :=
      add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg hα.le (Real.rpow_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) _))
    have hF_fδ : ‖A.F uaux - fδ‖ ≤
        A.c_b * auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a) + δ := by
      have h1 := A.norm_sub_le_upper uaux haux_DF haux_range haux_c₀
      rw [scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag hβ_pos,
        ← Real.rpow_mul hα.le] at h1
      have htri : ‖A.F uaux - fδ‖ ≤ ‖A.F uaux - A.f_dag‖ + ‖fδ - A.f_dag‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (A.F uaux - A.f_dag) (fδ - A.f_dag)
      linarith
    have hpen_aux : α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (uaux - A.ubar) =
        auxG3 A.G R A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a) := by
      rw [scaleNorm_one_auxElem_sub_ubar A.G R A.ubar A.u_dag hβ_pos, ← Real.rpow_neg hα.le,
        mul_left_comm, ← Real.rpow_add hα,
        show 1 / A.r + -κ = κ * A.a by linarith [kappaParam_mul_a_sub_inv A.r_pos A.a_pos]]
    have hmain : (‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r) ^ (1 / A.r) ≤
        f₂ α * α ^ (κ * A.a) + erConst A.r * δ := by
      calc (‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r) ^ (1 / A.r)
          ≤ (‖A.F uaux - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (uaux - A.ubar) ^ A.r) ^
              (1 / A.r) := Real.rpow_le_rpow hlhs_nn hopt (div_nonneg zero_le_one A.r_pos.le)
        _ = (‖A.F uaux - fδ‖ ^ A.r +
              (α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (uaux - A.ubar)) ^ A.r) ^ (1 / A.r) := by
            rw [hpen_eq uaux]
        _ ≤ erConst A.r * (‖A.F uaux - fδ‖ +
              α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (uaux - A.ubar)) :=
            rpow_add_rpow_inv_le_erConst A.r_pos (norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hα.le (1 / A.r)) (A.G.posTypeScaleNorm_nonneg 1 _))
        _ ≤ erConst A.r *
              ((A.c_b * auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a) + δ) +
                auxG3 A.G R A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a)) := by
            rw [hpen_aux]
            gcongr
            exact (erConst_pos A.r).le
        _ = f₂ α * α ^ (κ * A.a) + erConst A.r * δ := by dsimp only [f₂]; ring
    refine ⟨hmain, ?_⟩
    have hmax := max_le_rpow_add_rpow_inv A.r_pos (norm_nonneg (A.F u - fδ))
      (mul_nonneg (Real.rpow_nonneg hα.le (1 / A.r)) (A.G.posTypeScaleNorm_nonneg 1 (u - A.ubar)))
    rw [← hpen_eq u] at hmax
    exact hmax.trans hmain
  · have hsum : Tendsto
        (fun α : ℝ ↦ A.c_b * auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) +
          auxG3 A.G R A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hg2_lim.const_mul A.c_b).add hg3_lim
    simpa only [f₂, mul_zero] using hsum.const_mul (erConst A.r)
  · intro p hp0 hp1 hu_p
    obtain ⟨_, hO2, hO3⟩ := auxel_1_holder A R hp₀ hp0 hp1 hu_p
    exact (((isBigO_comp_rpow_of_holder hκ hO2).const_mul_left A.c_b).add
      (isBigO_comp_rpow_of_holder hκ hO3)).const_mul_left (erConst A.r)
  · intro hu_log
    obtain ⟨_, hO2, hO3⟩ := auxel_1_lowOrder A R hp₀ hu_log
    exact (((isBigO_comp_rpow_of_lowOrder hκ hO2).const_mul_left A.c_b).add
      (isBigO_comp_rpow_of_lowOrder hκ hO3)).const_mul_left (erConst A.r)

/-- **Lemma `\ref{th:upardel_lemma}`** (`arXiv:2305.00232v1`, Section 7.5;
see `Papers/arxiv_2305_00232/README.md`,
Formalization Notes, Item 3 for the required hypothesis `u† ∈ closure (range G)`): under
`MainAssumptions` and `u† ∈ closure (range G)`, there exist `α₀ > 0` and a nonnegative bounded
function `f₂ : ℝ → ℝ` on `(0, α₀]` such that for every `0 < α ≤ α₀`, `0 ≤ δ`, noisy data
`‖fδ - f†‖ ≤ δ`, and Tikhonov minimizer `u`,
`(‖F u - fδ‖^r + α ‖u - ubar‖₁^r)^(1/r) ≤ f₂(α) α^(κ a) + e_r δ` and
`max ‖F u - fδ‖ (α^(1/r) ‖u - ubar‖₁) ≤ f₂(α) α^(κ a) + e_r δ`, with `f₂(α) → 0` as `α → 0⁺`,
`f₂(α) = O(α^(κ p))` when `u† ∈ X_p` (`0 < p ≤ 1`), and `f₂(α) = O(φ(α))` when
`u† ∈ D(log G)`. -/
theorem upardel_lemma (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    ∃ α₀ : ℝ, ∃ f₂ : ℝ → ℝ, 0 < α₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₀ → 0 ≤ f₂ α ∧ f₂ α ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ : Y⦄ ⦃u : X⦄, 0 < α → α ≤ α₀ → 0 ≤ δ → ‖fδ - A.f_dag‖ ≤ δ →
        IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u →
          (‖A.F u - fδ‖ ^ A.r + α * A.G.posTypeScaleNorm 1 (u - A.ubar) ^ A.r) ^ (1 / A.r) ≤
            f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ ∧
          max ‖A.F u - fδ‖ (α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (u - A.ubar)) ≤
            f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ) ∧
      Tendsto f₂ (𝓝[>] 0) (𝓝 0) ∧
      (∀ {p : ℝ}, 0 < p → p ≤ 1 → A.u_dag ∈ A.G.posTypeScaleSubmodule p →
        f₂ =O[𝓝[>] 0] fun α ↦ α ^ (kappaParam A.r A.a * p)) ∧
      (A.u_dag ∈ A.G.posTypeLogDomain → f₂ =O[𝓝[>] 0] lowOrderPhi) := by
  obtain ⟨p₀, cStar, cS, R, hp₀⟩ := exists_posTypeRegFamily_ge A
  obtain ⟨α₀, hα₀, ⟨M, hM⟩, hmain, hlim, hholder, hlog⟩ := upardel_lemma_aux A R hp₀ hu_dag
  exact ⟨α₀, _, hα₀, ⟨M, fun α hα _ ↦ hM hα⟩, hmain, hlim, hholder, hlog⟩

/-! ### 2. Theorem `\ref{th:upardel-esti}`: A Priori Error Estimate -/

/-- **Theorem `\ref{th:upardel-esti}`** (`arXiv:2305.00232v1`, Section 3;
see `Papers/arxiv_2305_00232/README.md`,
Formalization Notes, Item 3 for the required hypothesis `u† ∈ closure (range G)`): under
`MainAssumptions` and `u† ∈ closure (range G)`, there exist `K₁, α₀, δ₀ > 0` and a nonnegative
bounded function `f₁ : ℝ → ℝ` on `(0, α₀]` such that for every `0 < α ≤ α₀`, `0 < δ ≤ δ₀`, noisy
data `‖fδ - f†‖ ≤ δ`, and Tikhonov minimizer `u`,
`‖u - u†‖ ≤ f₁(α) + K₁ * (δ / α^(κ a))`, with `f₁(α) → 0` as `α → 0⁺`,
`f₁(α) = O(α^(κ p))` when `u† ∈ X_p` (`0 < p ≤ 1`), and `f₁(α) = O(φ(α))` when
`u† ∈ D(log G)`. -/
theorem upardel_esti (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X)) :
    ∃ K₁ α₀ δ₀ : ℝ, ∃ f₁ : ℝ → ℝ, 0 < K₁ ∧ 0 < α₀ ∧ 0 < δ₀ ∧
      (∃ M : ℝ, ∀ ⦃α : ℝ⦄, 0 < α → α ≤ α₀ → 0 ≤ f₁ α ∧ f₁ α ≤ M) ∧
      (∀ ⦃α δ : ℝ⦄ ⦃fδ : Y⦄ ⦃u : X⦄, 0 < α → α ≤ α₀ → 0 < δ → δ ≤ δ₀ → ‖fδ - A.f_dag‖ ≤ δ →
        IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ u →
          ‖u - A.u_dag‖ ≤ f₁ α + K₁ * (δ / α ^ (kappaParam A.r A.a * A.a))) ∧
      Tendsto f₁ (𝓝[>] 0) (𝓝 0) ∧
      (∀ {p : ℝ}, 0 < p → p ≤ 1 → A.u_dag ∈ A.G.posTypeScaleSubmodule p →
        f₁ =O[𝓝[>] 0] fun α ↦ α ^ (kappaParam A.r A.a * p)) ∧
      (A.u_dag ∈ A.G.posTypeLogDomain → f₁ =O[𝓝[>] 0] lowOrderPhi) := by
  obtain ⟨p₀, cStar, cS, R, hp₀⟩ := exists_posTypeRegFamily_ge A
  set κ : ℝ := kappaParam A.r A.a
  have hκ : 0 < κ := kappaParam_pos A.r_pos A.a_pos
  have hκa : 0 < κ * A.a := mul_pos hκ A.a_pos
  have ha1 : 0 < 1 + A.a := by linarith [A.a_pos]
  let f₂ : ℝ → ℝ := fun α ↦
    erConst A.r *
      (A.c_b * auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) + auxG3 A.G R A.ubar A.u_dag (α ^ κ))
  obtain ⟨α₀', hα₀', ⟨M₂, hM₂⟩, hupardel, hf₂_lim, hf₂_holder, hf₂_log⟩ :=
    upardel_lemma_aux A R hp₀ hu_dag
  obtain ⟨c_int, hc_int_pos, hc_int⟩ := A.G.exists_posTypeScaleNorm_le_interp A.isPositiveType_G
    A.injective_G (τ₁ := -A.a) (τ₂ := 0) (τ₃ := 1) (neg_lt_zero.mpr A.a_pos) zero_lt_one
  let f₄ : ℝ → ℝ := fun α ↦
    max (A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ))
      (f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ))
  let K_c : ℝ := max ((erConst A.r + 1) / A.c_a) (erConst A.r)
  let f₁ : ℝ → ℝ := fun α ↦ c_int * f₄ α + auxG1 A.G R A.ubar A.u_dag (α ^ κ)
  let K₁ : ℝ := c_int * K_c
  have hKc_pos : 0 < K_c := lt_of_lt_of_le (erConst_pos A.r) (le_max_right _ _)
  have hf₂_pow_lim : Tendsto (fun α : ℝ ↦ f₂ α * α ^ (κ * A.a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      hf₂_lim.mul ((tendsto_rpow_nhdsGT_zero hκa).mono_right nhdsWithin_le_nhds)
  obtain ⟨α₁, hα₁, hIoc₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hf₂_pow_lim.eventually (gt_mem_nhds (half_pos A.c₁_pos)))
  let α₀ : ℝ := min α₀' α₁
  let δ₀ : ℝ := A.c₁ / (2 * (erConst A.r + 1))
  have hβ_lim : Tendsto (fun α : ℝ ↦ α ^ κ) (𝓝[>] 0) (𝓝[>] 0) := tendsto_rpow_nhdsGT_zero hκ
  have hg1_lim : Tendsto (fun α : ℝ ↦ auxG1 A.G R A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) :=
    (auxG1_tendsto_zero A R hu_dag).comp hβ_lim
  have hg2_lim : Tendsto (fun α : ℝ ↦ auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) :=
    (auxG2_tendsto_zero A R hp₀ hu_dag).comp hβ_lim
  have hg3_lim : Tendsto (fun α : ℝ ↦ auxG3 A.G R A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) :=
    (auxG3_tendsto_zero A R hu_dag).comp hβ_lim
  have hleft_nn : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 ≤ A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr A.c_a_pos.le) (hM₂ hα).1)
      (auxG2_nonneg _ _ _ _ _ (Real.rpow_nonneg hα.le _))
  have hright_nn : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 ≤ f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact add_nonneg (hM₂ hα).1 (auxG3_nonneg _ _ _ _ (Real.rpow_nonneg hα.le _))
  refine ⟨K₁, α₀, δ₀, f₁, mul_pos hc_int_pos hKc_pos, lt_min hα₀' hα₁,
    div_pos A.c₁_pos (by linarith [erConst_pos A.r]), ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := auxG_bounded A R hp₀
    refine ⟨c_int * max (A.c_a⁻¹ * M₂ + C) (M₂ + C) + C, fun α hα _ ↦ ?_⟩
    have hβ_pos : 0 < α ^ κ := Real.rpow_pos_of_pos hα κ
    have hbd := hC hβ_pos
    have hf₂_bd := hM₂ hα
    have hf₄_nn : 0 ≤ f₄ α := le_trans
      (add_nonneg hf₂_bd.1 (auxG3_nonneg _ _ _ _ hβ_pos.le)) (le_max_right _ _)
    have hf₄_le : f₄ α ≤ max (A.c_a⁻¹ * M₂ + C) (M₂ + C) := max_le_max
      (add_le_add (mul_le_mul_of_nonneg_left hf₂_bd.2 (inv_nonneg.mpr A.c_a_pos.le)) hbd.2.1)
      (add_le_add hf₂_bd.2 hbd.2.2)
    refine ⟨add_nonneg (mul_nonneg hc_int_pos.le hf₄_nn) (auxG1_nonneg _ _ _ _ _), ?_⟩
    dsimp only [f₁]
    gcongr
    exact hbd.1
  · intro α δ fδ u hα hα_le hδ hδ_le hfδ hu
    have hβ_pos : 0 < α ^ κ := Real.rpow_pos_of_pos hα κ
    have hακa_pos : 0 < α ^ (κ * A.a) := Real.rpow_pos_of_pos hα (κ * A.a)
    have hmax := (hupardel hα (hα_le.trans (min_le_left _ _)) hδ.le hfδ hu).2
    have hmisfit : ‖A.F u - fδ‖ ≤ f₂ α * α ^ (κ * A.a) + erConst A.r * δ :=
      (le_max_left _ _).trans hmax
    have hpen : α ^ (1 / A.r) * A.G.posTypeScaleNorm 1 (u - A.ubar) ≤
        f₂ α * α ^ (κ * A.a) + erConst A.r * δ := (le_max_right _ _).trans hmax
    have hF_udag : ‖A.F u - A.f_dag‖ ≤ f₂ α * α ^ (κ * A.a) + (erConst A.r + 1) * δ := by
      have htri : ‖A.F u - A.f_dag‖ ≤ ‖A.F u - fδ‖ + ‖fδ - A.f_dag‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (A.F u - fδ) (fδ - A.f_dag)
      linarith
    have hF_small : ‖A.F u - A.f_dag‖ ≤ A.c₁ := by
      have h1 : f₂ α * α ^ (κ * A.a) < A.c₁ / 2 := hIoc₁ ⟨hα, hα_le.trans (min_le_right _ _)⟩
      have h2 : (erConst A.r + 1) * δ ≤ A.c₁ / 2 := by
        have hne : erConst A.r + 1 ≠ 0 := by linarith [erConst_pos A.r]
        calc (erConst A.r + 1) * δ
            ≤ (erConst A.r + 1) * δ₀ :=
              mul_le_mul_of_nonneg_left hδ_le (by linarith [erConst_pos A.r])
          _ = A.c₁ / 2 := by dsimp only [δ₀]; field_simp [hne]
      linarith
    have hu_sub : u - A.ubar ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) :=
      hu.sub_mem_range A.injective_G A.r_pos hα A.ubar_mem_DF
    have hlow := A.lower_le_norm_sub u (isTikhonovMinimizer_iff.mp hu).1
      (hu.mem_range A.injective_G A.r_pos hα A.ubar_mem_DF A.ubar_mem_range) hF_small
    set uaux := auxElem A.G R A.ubar A.u_dag (α ^ κ)
    set S : ℝ := f₄ α + K_c * (δ / α ^ (κ * A.a))
    have hS_pos : 0 < S := by
      have hf₄_nn : 0 ≤ f₄ α := le_trans
        (add_nonneg (hM₂ hα).1 (auxG3_nonneg _ _ _ _ hβ_pos.le)) (le_max_right _ _)
      linarith [mul_pos hKc_pos (div_pos hδ hακa_pos)]
    have hneg_diff : A.G.posTypeScaleNorm (-A.a) (u - uaux) ≤ S * α ^ (κ * A.a) := by
      have hneg_u : A.G.posTypeScaleNorm (-A.a) (u - A.u_dag) ≤
          (A.c_a⁻¹ * f₂ α + (erConst A.r + 1) / A.c_a * (δ / α ^ (κ * A.a))) * α ^ (κ * A.a) := by
        have h1 : A.G.posTypeScaleNorm (-A.a) (u - A.u_dag) ≤
            A.c_a⁻¹ * (f₂ α * α ^ (κ * A.a) + (erConst A.r + 1) * δ) := by
          rw [inv_mul_eq_div, le_div_iff₀' A.c_a_pos]
          exact hlow.trans hF_udag
        calc A.G.posTypeScaleNorm (-A.a) (u - A.u_dag)
            ≤ A.c_a⁻¹ * (f₂ α * α ^ (κ * A.a) + (erConst A.r + 1) * δ) := h1
          _ = (A.c_a⁻¹ * f₂ α + (erConst A.r + 1) / A.c_a * (δ / α ^ (κ * A.a))) *
                α ^ (κ * A.a) := by field_simp [A.c_a_pos.ne', hακa_pos.ne']
      have htri : A.G.posTypeScaleNorm (-A.a) (u - uaux) ≤
          A.G.posTypeScaleNorm (-A.a) (u - A.u_dag) +
            auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) * α ^ (κ * A.a) := by
        rw [Real.rpow_mul hα.le, ← scaleNorm_neg_auxElem_sub_u_dag A.G R A.a A.ubar A.u_dag hβ_pos,
          A.scaleNorm_neg_a_eq, A.scaleNorm_neg_a_eq, A.scaleNorm_neg_a_eq,
          show u - uaux = (u - A.u_dag) - (uaux - A.u_dag) by abel, map_sub]
        exact norm_sub_le _ _
      have hcoeff : A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) +
          (erConst A.r + 1) / A.c_a * (δ / α ^ (κ * A.a)) ≤ S := by
        have h1 : A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) ≤ f₄ α := le_max_left _ _
        have h2 : (erConst A.r + 1) / A.c_a * (δ / α ^ (κ * A.a)) ≤ K_c * (δ / α ^ (κ * A.a)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hδ.le hακa_pos.le)
        linarith
      calc A.G.posTypeScaleNorm (-A.a) (u - uaux)
          ≤ (A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ) +
              (erConst A.r + 1) / A.c_a * (δ / α ^ (κ * A.a))) * α ^ (κ * A.a) := by linarith
        _ ≤ S * α ^ (κ * A.a) := mul_le_mul_of_nonneg_right hcoeff hακa_pos.le
    have haux_sub : uaux - A.ubar ∈ LinearMap.range (A.G : X →ₗ[ℝ] X) :=
      auxElem_sub_ubar_mem_range A.G R A.ubar A.u_dag hβ_pos
    have hone_diff : A.G.posTypeScaleNorm 1 (u - uaux) ≤ S * α ^ (-κ) := by
      have hone_u : A.G.posTypeScaleNorm 1 (u - A.ubar) ≤
          (f₂ α + erConst A.r * (δ / α ^ (κ * A.a))) * α ^ (-κ) := by
        have hdiv : A.G.posTypeScaleNorm 1 (u - A.ubar) ≤
            (f₂ α * α ^ (κ * A.a) + erConst A.r * δ) / α ^ (1 / A.r) :=
          (le_div_iff₀' (Real.rpow_pos_of_pos hα (1 / A.r))).mpr hpen
        have hpow_eq : α ^ (κ * A.a) / α ^ (1 / A.r) = α ^ (-κ) := by
          rw [← Real.rpow_sub hα, kappaParam_mul_a_sub_inv A.r_pos A.a_pos]
        have hpow_eq2 : (1 : ℝ) / α ^ (1 / A.r) = α ^ (-κ) / α ^ (κ * A.a) := by
          rw [← hpow_eq, div_div_cancel_left₀ hακa_pos.ne', one_div]
        calc A.G.posTypeScaleNorm 1 (u - A.ubar)
            ≤ (f₂ α * α ^ (κ * A.a) + erConst A.r * δ) / α ^ (1 / A.r) := hdiv
          _ = f₂ α * (α ^ (κ * A.a) / α ^ (1 / A.r)) +
                erConst A.r * δ * (1 / α ^ (1 / A.r)) := by ring
          _ = (f₂ α + erConst A.r * (δ / α ^ (κ * A.a))) * α ^ (-κ) := by
              rw [hpow_eq, hpow_eq2]; ring
      have htri : A.G.posTypeScaleNorm 1 (u - uaux) ≤
          A.G.posTypeScaleNorm 1 (u - A.ubar) +
            auxG3 A.G R A.ubar A.u_dag (α ^ κ) * α ^ (-κ) := by
        rw [Real.rpow_neg hα.le, ← scaleNorm_one_auxElem_sub_ubar A.G R A.ubar A.u_dag hβ_pos,
          show u - uaux = (u - A.ubar) - (uaux - A.ubar) by abel]
        exact A.G.posTypeScaleNorm_one_sub_le A.injective_G hu_sub haux_sub
      have hcoeff : f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ) +
          erConst A.r * (δ / α ^ (κ * A.a)) ≤ S := by
        have h1 : f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ) ≤ f₄ α := le_max_right _ _
        have h2 : erConst A.r * (δ / α ^ (κ * A.a)) ≤ K_c * (δ / α ^ (κ * A.a)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hδ.le hακa_pos.le)
        linarith
      calc A.G.posTypeScaleNorm 1 (u - uaux)
          ≤ (f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ) +
              erConst A.r * (δ / α ^ (κ * A.a))) * α ^ (-κ) := by linarith
        _ ≤ S * α ^ (-κ) := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hα.le _)
    have hmem1 : u - uaux ∈ A.G.posTypeScaleSubmodule 1 := by
      rw [A.G.posTypeScaleSubmodule_one, show u - uaux = (u - A.ubar) - (uaux - A.ubar) by abel]
      exact Submodule.sub_mem _ hu_sub haux_sub
    have hinterp := hc_int (u - uaux) hmem1
    rw [A.G.posTypeScaleNorm_zero_index,
      show (1 - 0 : ℝ) / (1 - (-A.a)) = 1 / (1 + A.a) by ring,
      show (0 - (-A.a) : ℝ) / (1 - (-A.a)) = A.a / (1 + A.a) by ring] at hinterp
    have hnorm_diff : ‖u - uaux‖ ≤ c_int * S := by
      have hS_prod : S ^ (1 / (1 + A.a)) * S ^ (A.a / (1 + A.a)) = S := by
        rw [← Real.rpow_add hS_pos, show 1 / (1 + A.a) + A.a / (1 + A.a) = 1 by
          field_simp [ha1.ne'], Real.rpow_one]
      have hα_prod : (α ^ (κ * A.a)) ^ (1 / (1 + A.a)) * (α ^ (-κ)) ^ (A.a / (1 + A.a)) = 1 := by
        rw [← Real.rpow_mul hα.le, ← Real.rpow_mul hα.le, ← Real.rpow_add hα,
          show κ * A.a * (1 / (1 + A.a)) + -κ * (A.a / (1 + A.a)) = 0 by ring, Real.rpow_zero]
      have h1 := Real.rpow_le_rpow (A.G.posTypeScaleNorm_nonneg (-A.a) _) hneg_diff
        (div_nonneg zero_le_one ha1.le)
      have h2 := Real.rpow_le_rpow (A.G.posTypeScaleNorm_nonneg 1 _) hone_diff
        (div_nonneg A.a_pos.le ha1.le)
      have hmul_le := mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_int_pos.le) h2
        (Real.rpow_nonneg (A.G.posTypeScaleNorm_nonneg 1 _) _)
        (mul_nonneg hc_int_pos.le (Real.rpow_nonneg (mul_nonneg hS_pos.le hακa_pos.le) _))
      calc ‖u - uaux‖
          ≤ c_int * (S * α ^ (κ * A.a)) ^ (1 / (1 + A.a)) *
              (S * α ^ (-κ)) ^ (A.a / (1 + A.a)) := hinterp.trans hmul_le
        _ = c_int * (S ^ (1 / (1 + A.a)) * S ^ (A.a / (1 + A.a))) *
              ((α ^ (κ * A.a)) ^ (1 / (1 + A.a)) * (α ^ (-κ)) ^ (A.a / (1 + A.a))) := by
            rw [Real.mul_rpow hS_pos.le hακa_pos.le,
              Real.mul_rpow hS_pos.le (Real.rpow_nonneg hα.le _)]; ring
        _ = c_int * S := by rw [hS_prod, hα_prod, mul_one]
    have htri_final : ‖u - A.u_dag‖ ≤ ‖u - uaux‖ + auxG1 A.G R A.ubar A.u_dag (α ^ κ) := by
      rw [← norm_auxElem_sub_u_dag A.G R A.ubar A.u_dag (α ^ κ)]
      simpa only [sub_add_sub_cancel] using norm_add_le (u - uaux) (uaux - A.u_dag)
    calc ‖u - A.u_dag‖
        ≤ c_int * S + auxG1 A.G R A.ubar A.u_dag (α ^ κ) := by linarith
      _ = f₁ α + K₁ * (δ / α ^ (κ * A.a)) := by dsimp only [f₁, K₁, S]; ring
  · have hleft : Tendsto
        (fun α : ℝ ↦ A.c_a⁻¹ * f₂ α + auxG2 A.G R A.a A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hf₂_lim.const_mul A.c_a⁻¹).add hg2_lim
    have hright : Tendsto
        (fun α : ℝ ↦ f₂ α + auxG3 A.G R A.ubar A.u_dag (α ^ κ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero] using hf₂_lim.add hg3_lim
    have hf₄_lim : Tendsto f₄ (𝓝[>] 0) (𝓝 0) := by
      simpa only [f₄, max_self] using hleft.max hright
    simpa only [f₁, mul_zero, add_zero] using (hf₄_lim.const_mul c_int).add hg1_lim
  · intro p hp0 hp1 hu_p
    obtain ⟨hO1, hO2, hO3⟩ := auxel_1_holder A R hp₀ hp0 hp1 hu_p
    have hf₂_p := hf₂_holder hp0 hp1 hu_p
    have hf₄_p : f₄ =O[𝓝[>] 0] fun α ↦ α ^ (κ * p) := isBigO_max_of_nonneg hleft_nn hright_nn
      ((hf₂_p.const_mul_left A.c_a⁻¹).add (isBigO_comp_rpow_of_holder hκ hO2))
      (hf₂_p.add (isBigO_comp_rpow_of_holder hκ hO3))
    exact (hf₄_p.const_mul_left c_int).add (isBigO_comp_rpow_of_holder hκ hO1)
  · intro hu_log
    obtain ⟨hO1, hO2, hO3⟩ := auxel_1_lowOrder A R hp₀ hu_log
    have hf₂_l := hf₂_log hu_log
    have hf₄_l : f₄ =O[𝓝[>] 0] lowOrderPhi := isBigO_max_of_nonneg hleft_nn hright_nn
      ((hf₂_l.const_mul_left A.c_a⁻¹).add (isBigO_comp_rpow_of_lowOrder hκ hO2))
      (hf₂_l.add (isBigO_comp_rpow_of_lowOrder hκ hO3))
    exact (hf₄_l.const_mul_left c_int).add (isBigO_comp_rpow_of_lowOrder hκ hO1)

/-! ### 3. Theorem `\ref{th:apriori}`: Convergence and Rates Under A Priori Choices -/

/-- **Theorem `\ref{th:apriori}`, item 1 (no explicit smoothness)** (`arXiv:2305.00232v1`,
Section 3): if `u† ∈ closure (range G)`, `α(δ) → 0⁺`, and `δ / α(δ)^(κ a) → 0` as `δ → 0⁺`, then
the Tikhonov minimizers satisfy `‖u δ - u†‖ → 0` as `δ → 0⁺`. -/
theorem apriori_noSmoothness (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {α : ℝ → ℝ} {fδ : ℝ → Y} {u : ℝ → X}
    (hα : Tendsto α (𝓝[>] 0) (𝓝[>] 0))
    (hα_div : Tendsto (fun δ : ℝ ↦ δ / α δ ^ (kappaParam A.r A.a * A.a)) (𝓝[>] 0) (𝓝 0))
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTikhonovMinimizer A.G A.F A.DF A.r (α δ) A.ubar (fδ δ) (u δ)) :
    Tendsto (fun δ : ℝ ↦ ‖u δ - A.u_dag‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K₁, α₀, δ₀, f₁, _, hα₀, hδ₀, _, hesti, hf₁_lim, _, _⟩ := upardel_esti A hu_dag
  have hbound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖u δ - A.u_dag‖ ≤ f₁ (α δ) + K₁ * (δ / α δ ^ (kappaParam A.r A.a * A.a)) := by
    filter_upwards [hα.eventually (Ioc_mem_nhdsGT hα₀), Ioc_mem_nhdsGT hδ₀, hfδ, hu]
      with δ hαδ hδ_mem hfδ_le hu_min
    exact hesti hαδ.1 hαδ.2 hδ_mem.1 hδ_mem.2 hfδ_le hu_min
  have hlim : Tendsto
      (fun δ : ℝ ↦ f₁ (α δ) + K₁ * (δ / α δ ^ (kappaParam A.r A.a * A.a))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      (hf₁_lim.comp hα).add (hα_div.const_mul K₁)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- **Theorem `\ref{th:apriori}`, item 2 (Hölder smoothness)** (`arXiv:2305.00232v1`, Section 3):
if `0 < p ≤ 1`, `u† ∈ X_p`, and `α(δ)` is eventually two-sided comparable to
`δ ^ (1 / (κ (p + a)))`, then `‖u δ - u†‖ = O(δ ^ (p / (p + a)))` as `δ → 0⁺`. -/
theorem apriori_holder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {α : ℝ → ℝ} {fδ : ℝ → Y} {u : ℝ → X}
    (hα : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      c₁ ≤ α δ / δ ^ (1 / (kappaParam A.r A.a * (p + A.a))) ∧
        α δ / δ ^ (1 / (kappaParam A.r A.a * (p + A.a))) ≤ c₂)
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTikhonovMinimizer A.G A.F A.DF A.r (α δ) A.ubar (fδ δ) (u δ)) :
    (fun δ : ℝ ↦ ‖u δ - A.u_dag‖) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + A.a)) := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) := by
    rw [A.G.posTypeScaleSubmodule_of_pos hp0] at hu_dag
    exact A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G
      (A.G.range_posTypePow_le_posTypeLogDomain A.isPositiveType_G hp0 hu_dag)
  obtain ⟨K₁, α₀, δ₀, f₁, hK₁, hα₀, hδ₀, _, hesti, _, hf₁_holder, _⟩ := upardel_esti A hu_cl
  set κ : ℝ := kappaParam A.r A.a
  set q : ℝ := 1 / (κ * (p + A.a))
  have hκ : 0 < κ := kappaParam_pos A.r_pos A.a_pos
  have hpa : 0 < p + A.a := add_pos hp0 A.a_pos
  have hq : 0 < q := one_div_pos.mpr (mul_pos hκ hpa)
  have hκp : 0 < κ * p := mul_pos hκ hp0
  have hκa : 0 < κ * A.a := mul_pos hκ A.a_pos
  obtain ⟨hc₂, hα_sand, hα_lim⟩ := comparable_nhdsGT_zero hc₁ (tendsto_rpow_nhdsGT_zero hq) hα
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (hf₁_holder hp0 hp1 hu_dag).exists_pos
  refine IsBigO.of_bound (C₁ * c₂ ^ (κ * p) + K₁ * c₁ ^ (-(κ * A.a))) ?_
  filter_upwards [self_mem_nhdsWithin, hα_sand, hα_lim.eventually (Ioc_mem_nhdsGT hα₀),
    hα_lim.eventually hC₁.bound, Ioc_mem_nhdsGT hδ₀, hfδ, hu]
    with δ (hδ : 0 < δ) hsand hαδ hf₁_bd hδ_mem hfδ_le hu_min
  have h1 : f₁ (α δ) ≤ C₁ * c₂ ^ (κ * p) * δ ^ (p / (p + A.a)) := by
    have hf₁_le : f₁ (α δ) ≤ C₁ * (α δ) ^ (κ * p) := by
      have habs : ‖f₁ (α δ)‖ ≤ C₁ * (α δ) ^ (κ * p) := by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hαδ.1.le (κ * p))] using hf₁_bd
      exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
    have hq_exp : q * (κ * p) = p / (p + A.a) := by dsimp only [q]; field_simp [hκ.ne', hpa.ne']
    calc f₁ (α δ)
        ≤ C₁ * (c₂ * δ ^ q) ^ (κ * p) :=
          hf₁_le.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hαδ.1.le hsand.2 hκp.le) hC₁_pos.le)
      _ = C₁ * c₂ ^ (κ * p) * δ ^ (q * (κ * p)) := by
          rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg hδ.le q), ← Real.rpow_mul hδ.le]; ring
      _ = C₁ * c₂ ^ (κ * p) * δ ^ (p / (p + A.a)) := by rw [hq_exp]
  have h2 : K₁ * (δ / α δ ^ (κ * A.a)) ≤ K₁ * c₁ ^ (-(κ * A.a)) * δ ^ (p / (p + A.a)) := by
    have hdiv_le : δ / α δ ^ (κ * A.a) ≤ δ / (c₁ * δ ^ q) ^ (κ * A.a) :=
      div_le_div_of_nonneg_left hδ.le
        (Real.rpow_pos_of_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hδ q)) (κ * A.a))
        (Real.rpow_le_rpow (mul_nonneg hc₁.le (Real.rpow_nonneg hδ.le q)) hsand.1 hκa.le)
    have hq_exp : 1 - q * (κ * A.a) = p / (p + A.a) := by
      dsimp only [q]; field_simp [hκ.ne', hpa.ne']; ring
    calc K₁ * (δ / α δ ^ (κ * A.a))
        ≤ K₁ * (δ / (c₁ * δ ^ q) ^ (κ * A.a)) := mul_le_mul_of_nonneg_left hdiv_le hK₁.le
      _ = K₁ * c₁ ^ (-(κ * A.a)) * (δ ^ (1 : ℝ) / δ ^ (q * (κ * A.a))) := by
          rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hδ.le q), ← Real.rpow_mul hδ.le,
            Real.rpow_neg hc₁.le, Real.rpow_one]; ring
      _ = K₁ * c₁ ^ (-(κ * A.a)) * δ ^ (p / (p + A.a)) := by rw [← Real.rpow_sub hδ, hq_exp]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hδ.le _)]
  calc ‖u δ - A.u_dag‖
      ≤ f₁ (α δ) + K₁ * (δ / α δ ^ (κ * A.a)) := hesti hαδ.1 hαδ.2 hδ_mem.1 hδ_mem.2 hfδ_le hu_min
    _ ≤ (C₁ * c₂ ^ (κ * p) + K₁ * c₁ ^ (-(κ * A.a))) * δ ^ (p / (p + A.a)) := by linarith

/-- **Theorem `\ref{th:apriori}`, item 2 (asymptotic equivalence form)**: when
`α(δ) / δ ^ (1 / (κ (p + a))) → 1` as `δ → 0⁺`, `‖u δ - u†‖ = O(δ ^ (p / (p + a)))`. -/
theorem apriori_holder_of_tendsto_div (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hu_dag : A.u_dag ∈ A.G.posTypeScaleSubmodule p)
    {α : ℝ → ℝ} {fδ : ℝ → Y} {u : ℝ → X}
    (hα : Tendsto (fun δ : ℝ ↦ α δ / δ ^ (1 / (kappaParam A.r A.a * (p + A.a)))) (𝓝[>] 0) (𝓝 1))
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTikhonovMinimizer A.G A.F A.DF A.r (α δ) A.ubar (fδ δ) (u δ)) :
    (fun δ : ℝ ↦ ‖u δ - A.u_dag‖) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ (p / (p + A.a)) :=
  apriori_holder A hp0 hp1 hu_dag (c₁ := 1 / 2) (c₂ := 3 / 2) (by norm_num)
    (hα.eventually (Icc_mem_nhds (by norm_num) (by norm_num))) hfδ hu

/-- **Theorem `\ref{th:apriori}`, item 3 (low-order smoothness)** (`arXiv:2305.00232v1`,
Section 3): if `u† ∈ D(log G)`, `a / (a + 1) < r` (equivalently `κ * a < 1`, needed for
`δ / α(δ)^(κ a) = O(φ(δ))` when `α(δ) ~ δ`), and `α(δ)` is eventually two-sided comparable to `δ`,
then `‖u δ - u†‖ = O(φ(δ))` as `δ → 0⁺`. -/
theorem apriori_lowOrder (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hr_gt : A.a / (A.a + 1) < A.r) (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) {α : ℝ → ℝ} {fδ : ℝ → Y} {u : ℝ → X}
    (hα : ∀ᶠ δ in 𝓝[>] (0 : ℝ), c₁ ≤ α δ / δ ∧ α δ / δ ≤ c₂)
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTikhonovMinimizer A.G A.F A.DF A.r (α δ) A.ubar (fδ δ) (u δ)) :
    (fun δ : ℝ ↦ ‖u δ - A.u_dag‖) =O[𝓝[>] 0] lowOrderPhi := by
  have hu_cl : A.u_dag ∈ closure (A.G.range : Set X) :=
    A.G.posTypeLogDomain_subset_closure_range A.isPositiveType_G hu_dag
  obtain ⟨K₁, α₀, δ₀, f₁, hK₁, hα₀, hδ₀, _, hesti, _, _, hf₁_log⟩ := upardel_esti A hu_cl
  set κ : ℝ := kappaParam A.r A.a
  have hκa : 0 < κ * A.a := mul_pos (kappaParam_pos A.r_pos A.a_pos) A.a_pos
  have hq : 0 < 1 - κ * A.a := sub_pos.mpr ((kappaParam_mul_a_lt_one_iff A.r_pos A.a_pos).mpr hr_gt)
  obtain ⟨hc₂, hα_sand, hα_lim⟩ := comparable_nhdsGT_zero hc₁ tendsto_id hα
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (hf₁_log hu_dag).exists_pos
  have hphi_mul : ∀ᶠ δ in 𝓝[>] (0 : ℝ), lowOrderPhi (c₂ * δ) / lowOrderPhi δ < 2 :=
    (tendsto_lowOrderPhi_mul_div hc₂).eventually (gt_mem_nhds one_lt_two)
  have hchi_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ), lowOrderChiNeg (1 - κ * A.a) δ < 1 :=
    (tendsto_lowOrderChiNeg_zero hq).eventually (gt_mem_nhds one_pos)
  refine IsBigO.of_bound (2 * C₁ + K₁ * c₁ ^ (-(κ * A.a))) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (one_div_pos.mpr hc₂)), hα_sand,
    hα_lim.eventually (Ioc_mem_nhdsGT hα₀), hα_lim.eventually hC₁.bound, hphi_mul, hchi_le,
    Ioc_mem_nhdsGT hδ₀, hfδ, hu]
    with δ hδ hsand hαδ hf₁_bd hmul_lt hchi_lt hδ_mem hfδ_le hu_min
  have hδ1 : δ < 1 := hδ.2.trans_le (min_le_left _ _)
  have hc₂δ1 : c₂ * δ < 1 := (lt_div_iff₀' hc₂).mp (hδ.2.trans_le (min_le_right _ _))
  have hαδ1 : α δ < 1 := hsand.2.trans_lt hc₂δ1
  have hphi_pos : 0 < lowOrderPhi δ := lowOrderPhi_pos hδ.1 hδ1
  have h1 : f₁ (α δ) ≤ 2 * C₁ * lowOrderPhi δ := by
    have hf₁_le : f₁ (α δ) ≤ C₁ * lowOrderPhi (α δ) := by
      have habs : ‖f₁ (α δ)‖ ≤ C₁ * lowOrderPhi (α δ) := by
        simpa only [Real.norm_of_nonneg (lowOrderPhi_pos hαδ.1 hαδ1).le] using hf₁_bd
      exact (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
    have hmono : lowOrderPhi (α δ) ≤ lowOrderPhi (c₂ * δ) :=
      strictMonoOn_lowOrderPhi.monotoneOn ⟨hαδ.1, hαδ1⟩ ⟨mul_pos hc₂ hδ.1, hc₂δ1⟩ hsand.2
    calc f₁ (α δ)
        ≤ C₁ * lowOrderPhi (c₂ * δ) := hf₁_le.trans (mul_le_mul_of_nonneg_left hmono hC₁_pos.le)
      _ ≤ C₁ * (2 * lowOrderPhi δ) :=
          mul_le_mul_of_nonneg_left ((div_lt_iff₀ hphi_pos).mp hmul_lt).le hC₁_pos.le
      _ = 2 * C₁ * lowOrderPhi δ := by ring
  have h2 : K₁ * (δ / α δ ^ (κ * A.a)) ≤ K₁ * c₁ ^ (-(κ * A.a)) * lowOrderPhi δ := by
    have hdiv_le : δ / α δ ^ (κ * A.a) ≤ δ / (c₁ * δ) ^ (κ * A.a) :=
      div_le_div_of_nonneg_left hδ.1.le (Real.rpow_pos_of_pos (mul_pos hc₁ hδ.1) (κ * A.a))
        (Real.rpow_le_rpow (mul_nonneg hc₁.le hδ.1.le) hsand.1 hκa.le)
    have hpow_le_phi : δ ^ (1 - κ * A.a) ≤ lowOrderPhi δ := by
      rw [lowOrderChiNeg_eq_rpow_div_lowOrderPhi] at hchi_lt
      exact ((div_lt_one hphi_pos).mp hchi_lt).le
    calc K₁ * (δ / α δ ^ (κ * A.a))
        ≤ K₁ * (δ / (c₁ * δ) ^ (κ * A.a)) := mul_le_mul_of_nonneg_left hdiv_le hK₁.le
      _ = K₁ * c₁ ^ (-(κ * A.a)) * (δ ^ (1 : ℝ) / δ ^ (κ * A.a)) := by
          rw [Real.mul_rpow hc₁.le hδ.1.le, Real.rpow_neg hc₁.le, Real.rpow_one]; ring
      _ = K₁ * c₁ ^ (-(κ * A.a)) * δ ^ (1 - κ * A.a) := by rw [← Real.rpow_sub hδ.1]
      _ ≤ K₁ * c₁ ^ (-(κ * A.a)) * lowOrderPhi δ :=
          mul_le_mul_of_nonneg_left hpow_le_phi (mul_nonneg hK₁.le (Real.rpow_nonneg hc₁.le _))
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hphi_pos.le]
  calc ‖u δ - A.u_dag‖
      ≤ f₁ (α δ) + K₁ * (δ / α δ ^ (κ * A.a)) := hesti hαδ.1 hαδ.2 hδ_mem.1 hδ_mem.2 hfδ_le hu_min
    _ ≤ (2 * C₁ + K₁ * c₁ ^ (-(κ * A.a))) * lowOrderPhi δ := by linarith

/-- **Theorem `\ref{th:apriori}`, item 3 (asymptotic equivalence form)**: under the sharp
condition `a / (a + 1) < r`, when `α(δ) / δ → 1` as `δ → 0⁺`, `‖u δ - u†‖ = O(φ(δ))`. -/
theorem apriori_lowOrder_of_tendsto_div (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hr_gt : A.a / (A.a + 1) < A.r) (hu_dag : A.u_dag ∈ A.G.posTypeLogDomain)
    {α : ℝ → ℝ} {fδ : ℝ → Y} {u : ℝ → X}
    (hα : Tendsto (fun δ : ℝ ↦ α δ / δ) (𝓝[>] 0) (𝓝 1))
    (hfδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖fδ δ - A.f_dag‖ ≤ δ)
    (hu : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      IsTikhonovMinimizer A.G A.F A.DF A.r (α δ) A.ubar (fδ δ) (u δ)) :
    (fun δ : ℝ ↦ ‖u δ - A.u_dag‖) =O[𝓝[>] 0] lowOrderPhi :=
  apriori_lowOrder A hr_gt hu_dag (c₁ := 1 / 2) (c₂ := 3 / 2) (by norm_num)
    (hα.eventually (Icc_mem_nhds (by norm_num) (by norm_num))) hfδ hu

/-! ### 4. Proposition `\ref{th:misfit-behavior}`: Monotonicity and Limits of the Misfit -/

/-- **Proposition `\ref{th:misfit-behavior}`** (`arXiv:2305.00232v1`, Section 4): for fixed
`δ > 0`, noisy data `‖fδ - f†‖ ≤ δ`, and a family `u α` of Tikhonov minimizers (`α > 0`):
1. `α ↦ ‖F (u α) - fδ‖` is monotonically nondecreasing on `(0, ∞)`.
2. The right-hand limit `lim_{α → 0⁺} ‖F (u α) - fδ‖` exists and is at most `e_r δ`.
3. `lim_{α → ∞} ‖F (u α) - fδ‖ = ‖F ubar - fδ‖`.
4. `lim_{α → ∞} ‖u α - ubar‖ = 0`. -/
theorem misfit_behavior (A : MainAssumptions (X := X) (Y := Y) (Z := Z) eZ)
    (hu_dag : A.u_dag ∈ closure (A.G.range : Set X))
    {δ : ℝ} (hδ : 0 < δ) {fδ : Y} (hfδ : ‖fδ - A.f_dag‖ ≤ δ)
    {u : ℝ → X} (hu : ∀ α > 0, IsTikhonovMinimizer A.G A.F A.DF A.r α A.ubar fδ (u α)) :
    MonotoneOn (fun α : ℝ ↦ ‖A.F (u α) - fδ‖) (Ioi 0) ∧
      (∃ L : ℝ, Tendsto (fun α : ℝ ↦ ‖A.F (u α) - fδ‖) (𝓝[>] 0) (𝓝 L) ∧ L ≤ erConst A.r * δ) ∧
      Tendsto (fun α : ℝ ↦ ‖A.F (u α) - fδ‖) atTop (𝓝 ‖A.F A.ubar - fδ‖) ∧
      Tendsto (fun α : ℝ ↦ ‖u α - A.ubar‖) atTop (𝓝 0) := by
  have hmono : MonotoneOn (fun α : ℝ ↦ ‖A.F (u α) - fδ‖) (Ioi 0) := by
    intro α₁ hα₁ α₂ hα₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact tikhonovMinimizer_misfit_monotone A.injective_G A.r_pos hα₁ hlt A.ubar_mem_DF
        (hu α₁ hα₁) (hu α₂ hα₂)
  refine ⟨hmono, ?_, ?_, ?_⟩
  · obtain ⟨L, hL⟩ :=
      tendsto_nhdsGT_zero_of_monotoneOn_bddBelow hmono fun α _ ↦ norm_nonneg _
    obtain ⟨α₀, f₂, hα₀, _, hupardel, hf₂_lim, _, _⟩ := upardel_lemma A hu_dag
    have hκa : 0 < kappaParam A.r A.a * A.a := mul_pos (kappaParam_pos A.r_pos A.a_pos) A.a_pos
    have hrhs_lim : Tendsto
        (fun α : ℝ ↦ f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ)
        (𝓝[>] 0) (𝓝 (erConst A.r * δ)) := by
      have hpow : Tendsto (fun α : ℝ ↦ α ^ (kappaParam A.r A.a * A.a)) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_rpow_nhdsGT_zero hκa).mono_right nhdsWithin_le_nhds
      simpa only [mul_zero, zero_add] using (hf₂_lim.mul hpow).add tendsto_const_nhds
    have hle_ev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ‖A.F (u α) - fδ‖ ≤ f₂ α * α ^ (kappaParam A.r A.a * A.a) + erConst A.r * δ := by
      filter_upwards [Ioc_mem_nhdsGT hα₀] with α hα
      exact (le_max_left _ _).trans (hupardel hα.1 hα.2 hδ.le hfδ (hu α hα.1)).2
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact ⟨L, hL, le_of_tendsto_of_tendsto hL hrhs_lim hle_ev⟩
  · exact tendsto_tikhonovMinimizer_misfit_atTop eZ A.injective_G A.weakStarToWeakCont_F A.r_pos
      A.ubar_mem_DF hu
  · exact tendsto_tikhonovMinimizer_ubar_atTop A.injective_G A.r_pos A.ubar_mem_DF hu

end MainEstimates

end Papers.arxiv_2305_00232
