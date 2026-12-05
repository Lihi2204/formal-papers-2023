module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v1), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Necessary Optimality Conditions and Properties of Noncritical Points (`arXiv:2310.17285v1`)

This module formalizes Proposition `\label{prop:necessary}`, the B-stationarity equivalence for
`I = ∅`, and Lemma `\label{lem:noncritical}` from Section 2.2 of Alberto De Marchi, *Mixed-integer
linearity in nonlinear optimization: a trust region approach* (`arXiv:2310.17285v1`):

- Necessary first-order optimality condition: every PL-local minimizer `IsPLLocalMin` (and hence
  every global minimizer `IsPLGlobalMin`) of a differentiable objective linear in the
  integer-constrained variables over `mixedIntSet Pbar I` is critical (`IsPLLocalMin.isCritical`,
  `IsPLGlobalMin.isCritical`), together with an unconditional non-degenerate joint-hypothesis
  witness (`nonvacuity_localMin_isCritical`).
- Coincidence of B-stationarity and criticality in the purely continuous case `I = ∅`
  (`isBStationary_iff_isCritical_of_isEmpty`).
- Characterization of noncritical points (`gradient_ne_zero_of_not_isCritical`,
  `not_isPLIsolated_of_not_isCritical`, `exists_mem_inner_sub_le_neg_of_not_isCritical`).
- Sandwich inequalities for the trust-region criticality measure `critMeasure`: globally over
  `Δ ∈ [0, δ]` when `I = ∅` (`critMeasure_sandwich_of_isEmpty`), locally for `0 ≤ Δ ≤ δ ≤ δ̄`
  with strictly positive criticality measure in the general mixed-integer case
  (`exists_pos_critMeasure_sandwich`), and failure of the lower sandwich bound whenever a point is
  `Δ`-critical but not `δ`-critical (`not_sandwich_of_isDeltaCritical_not_isDeltaCritical`).

## Main declarations

- `Papers.«arxiv-2310.17285».IsPLLocalMin.isCritical`,
  `Papers.«arxiv-2310.17285».IsPLGlobalMin.isCritical`,
  `Papers.«arxiv-2310.17285».isBStationary_iff_isCritical_of_isEmpty`,
  `Papers.«arxiv-2310.17285».nonvacuity_localMin_isCritical`.
- `Papers.«arxiv-2310.17285».gradient_ne_zero_of_not_isCritical`,
  `Papers.«arxiv-2310.17285».not_isPLIsolated_of_not_isCritical`,
  `Papers.«arxiv-2310.17285».exists_mem_inner_sub_le_neg_of_not_isCritical`,
  `Papers.«arxiv-2310.17285».critMeasure_sandwich_of_isEmpty`,
  `Papers.«arxiv-2310.17285».exists_pos_critMeasure_sandwich`,
  `Papers.«arxiv-2310.17285».not_sandwich_of_isDeltaCritical_not_isDeltaCritical`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v1`):
- Proposition `\label{prop:necessary}`: `IsPLLocalMin.isCritical`, `IsPLGlobalMin.isCritical`,
  `nonvacuity_localMin_isCritical`.
- B-stationarity coincidence for `I = ∅` (Section 2.2):
  `isBStationary_iff_isCritical_of_isEmpty`.
- Lemma `\label{lem:noncritical}`, Equation `\eqref{eq:sandwich}`, and the post-lemma remark:
  `gradient_ne_zero_of_not_isCritical`, `not_isPLIsolated_of_not_isCritical`,
  `exists_mem_inner_sub_le_neg_of_not_isCritical`, `critMeasure_sandwich_of_isEmpty`,
  `exists_pos_critMeasure_sandwich`, `not_sandwich_of_isDeltaCritical_not_isDeltaCritical`.

## Formalization notes

In Lemma `\label{lem:noncritical}` (`manuscript.tex`, Equation `\eqref{eq:sandwich}`), the
sandwich inequalities $\Psi(\bar{x}; \delta) \ge \Psi(\bar{x}; \Delta) \ge (\Delta/\delta)
\Psi(\bar{x}; \delta)$ are stated for all $\delta > 0$ and all $\Delta \in [0, \delta]$ without
restricting $\delta$ when $\mathcal{I} \neq \emptyset$. When $\mathcal{I} \neq \emptyset$,
$\Psi(\bar{x}; 0)$ can be strictly positive (contradicting the proof's claim $\Psi(\bar{x}; 0) =
0$) and scaling $d_\delta$ by $\Delta/\delta$ can leave the integer lattice for large $\delta$;
see `Papers/arxiv-2310.17285/README.md` (`## Formalization Notes`). Here
`critMeasure_sandwich_of_isEmpty` proves the global statement for `I = ∅`, and
`exists_pos_critMeasure_sandwich` proves the repaired local sandwich inequality for all
$\Delta \in [0, \delta]$ whenever $0 < \delta \le \bar{\delta}$ in the general mixed-integer
setting.
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Necessary optimality condition (Proposition `prop:necessary`) -/

section NecessaryOptimality

variable {n : ℕ}

private lemma exists_strictMono_const_of_finite_range {α : Type*} {s : Set α}
    (hs : s.Finite) (u : ℕ → α) (hu : ∀ k, u k ∈ s) :
    ∃ z ∈ s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) = z := by
  have : Finite s := hs.to_subtype
  obtain ⟨⟨z, hz⟩, hinf⟩ := Finite.exists_infinite_fiber fun k : ℕ ↦ (⟨u k, hu k⟩ : s)
  have hex : ∀ N : ℕ, ∃ k > N, u k = z := by
    intro N
    by_contra hnone
    push Not at hnone
    have hsub : {k : ℕ | (⟨u k, hu k⟩ : s) = ⟨z, hz⟩} ⊆ (Finset.range (N + 1) : Set ℕ) := by
      intro k hk
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hnone k (by omega) (congrArg Subtype.val hk)
    exact hinf.not_finite ((Finset.finite_toSet _).subset hsub).to_subtype
  choose next hnext_gt hnext_eq using hex
  let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next prev
  refine ⟨z, hz, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun k ↦ ?_⟩
  cases k with
  | zero => exact hnext_eq 0
  | succ k => exact hnext_eq (φ k)

private lemma nonneg_of_hasDerivAt_isMinOn_Icc {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d 0) (hmin : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t) : 0 ≤ d := by
  by_contra hd
  push Not at hd
  have hε : 0 < (-d) / 2 := by linarith
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖g t - g 0 - t * d‖ ≤ ((-d) / 2) * ‖t‖ := by
    have h1 := hg.isLittleO.def hε
    simp only [sub_zero, smul_eq_mul] at h1
    exact nhdsWithin_le_nhds h1
  obtain ⟨t, ht_bd, ht_ioo⟩ := (hbound.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht_ioo.1] at ht_bd
  have hle1 : g t - g 0 - t * d ≤ ((-d) / 2) * t := (le_abs_self _).trans ht_bd
  have hle2 : 0 ≤ g t - g 0 := sub_nonneg.mpr (hmin t ⟨ht_ioo.1.le, ht_ioo.2.le⟩)
  nlinarith [ht_ioo.1]

/-- Proposition `\label{prop:necessary}`: under closedness and convexity of `Pbar`,
differentiability of `f`, linearity of `f` in the integer-constrained variables `I`, and
boundedness of the integer variables, every PL-local minimizer of `f` over `mixedIntSet Pbar I`
is critical. -/
theorem IsPLLocalMin.isCritical {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    {I : Finset (Fin n)} (hlin : IsLinearInIntVars I f)
    (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {xbar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsPLLocalMin p (mixedIntSet Pbar I) f xbar) :
    IsCritical p (mixedIntSet Pbar I) f xbar := by
  let X := mixedIntSet Pbar I
  obtain ⟨hxbar, Δ₀, hΔ₀, hloc⟩ := hmin
  by_contra hnc
  have hpos_crit : ∀ k : ℕ, 0 < critMeasure p X f xbar (1 / ((k : ℝ) + 1)) := by
    intro k
    have hδk : 0 < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hne0 : critMeasure p X f xbar (1 / ((k : ℝ) + 1)) ≠ 0 :=
      fun h0 ↦ hnc ⟨1 / ((k : ℝ) + 1), hδk, hxbar, hδk, h0⟩
    exact lt_of_le_of_ne (critMeasure_nonneg hPbar_closed hbdd p f hxbar hδk.le) hne0.symm
  choose w hw hw_eq using fun k : ℕ ↦
    exists_mem_critMeasure_eq hPbar_closed hbdd p f hxbar
      (show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity)
  have hw_neg : ∀ k : ℕ, ⟪gradient f xbar, w k - xbar⟫_ℝ < 0 := by
    intro k
    have h1 : 0 < ⟪gradient f xbar, xbar - w k⟫_ℝ := (hw_eq k).1 ▸ hpos_crit k
    have h2 : xbar - w k = -(w k - xbar) := (neg_sub (w k) xbar).symm
    rw [h2, inner_neg_right] at h1
    linarith
  obtain ⟨z₀, hz₀_mem, φ, hφ_mono, hφ_const⟩ :=
    exists_strictMono_const_of_finite_range (finite_intPart_image_of_hasBoundedIntVars hbdd)
      (fun k ↦ intPart I (w k)) (fun k ↦ ⟨w k, (hw k).1, rfl⟩)
  have hz₀_int : intPart I z₀ = z₀ := by
    rw [← hφ_const 0, intPart_intPart]
  have hz₀_real : realPart I z₀ = 0 := by
    rw [← hφ_const 0, realPart_intPart]
  obtain ⟨c, hc, hle_rp⟩ := p.exists_pos_norm_realPart_le
  have hδ_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp h1
  have hrp_tendsto : Tendsto (fun k : ℕ ↦ realPart I (w (φ k))) atTop (𝓝 (realPart I xbar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ c * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hδ_tendsto.const_mul c
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    calc ‖realPart I (w (φ k)) - realPart I xbar‖
        = ‖realPart I (w (φ k) - xbar)‖ := by rw [map_sub]
      _ ≤ c * p (w (φ k) - xbar) := hle_rp (w (φ k) - xbar)
      _ ≤ c * (1 / ((φ k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hw (φ k)).2 hc.le
  let xstar : EuclideanSpace ℝ (Fin n) := realPart I xbar + z₀
  have hwφ_tendsto : Tendsto (fun k : ℕ ↦ w (φ k)) atTop (𝓝 xstar) := by
    have heq : (fun k : ℕ ↦ w (φ k)) = fun k ↦ realPart I (w (φ k)) + z₀ := by
      funext k
      rw [← hφ_const k, realPart_add_intPart]
    rw [heq]
    exact hrp_tendsto.add tendsto_const_nhds
  have hxstar_mem : xstar ∈ X :=
    (isClosed_mixedIntSet hPbar_closed I).mem_of_tendsto hwφ_tendsto
      (Eventually.of_forall fun k ↦ (hw (φ k)).1)
  have hxstar_rp : realPart I xstar = realPart I xbar := by
    simp [xstar, hz₀_real]
  have hxstar_ip : intPart I xstar = z₀ := by
    simp [xstar, hz₀_int]
  have hxstar_ball : xstar ∈ plClosedBall p xbar Δ₀ := by
    rw [mem_plClosedBall_iff, ← p.map_realPart, map_sub, hxstar_rp, sub_self, p.map_zero]
    exact hΔ₀.le
  have hfx_le : f xbar ≤ f xstar := hloc xstar ⟨hxstar_mem, hxstar_ball⟩
  have hfeq_star : f xstar = f xbar + ⟪gradient f xbar, xstar - xbar⟫_ℝ :=
    hlin.eq_add_inner_of_realPart_eq hdiff hxstar_rp.symm
  rcases lt_or_eq_of_le hfx_le with hlt | heq
  · have hpos_inner : 0 < ⟪gradient f xbar, xstar - xbar⟫_ℝ := by linarith
    have htend_inner :
        Tendsto (fun k : ℕ ↦ ⟪gradient f xbar, w (φ k) - xbar⟫_ℝ) atTop
          (𝓝 ⟪gradient f xbar, xstar - xbar⟫_ℝ) :=
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousAt.tendsto.comp
        hwφ_tendsto
    obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_inner.eventually (lt_mem_nhds hpos_inner))
    linarith [hK K le_rfl, hw_neg (φ K)]
  · have hzero_inner : ⟪gradient f xbar, xstar - xbar⟫_ℝ = 0 := by linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hδ_tendsto.eventually (gt_mem_nhds hΔ₀))
    let y := w (φ K)
    have hy_mem : y ∈ X := (hw (φ K)).1
    have hy_ball : y ∈ plClosedBall p xbar Δ₀ :=
      plClosedBall_mono (hK K le_rfl).le (hw (φ K)).2
    have hy_ip : intPart I y = z₀ := hφ_const K
    have hy_inner_neg : ⟪gradient f xbar, y - xstar⟫_ℝ < 0 := by
      have hsplit : y - xbar = (y - xstar) + (xstar - xbar) := by abel
      have h1 := hw_neg (φ K)
      rw [hsplit, inner_add_right, hzero_inner, add_zero] at h1
      exact h1
    have hslice_xstar : realPart I xstar ∈ realSlice X I z₀ := by
      rw [mem_realSlice_iff, hz₀_int]
      refine ⟨realPart_realPart I xstar, ?_⟩
      rw [← hxstar_ip, realPart_add_intPart]
      exact hxstar_mem
    have hslice_y : realPart I y ∈ realSlice X I z₀ := by
      rw [mem_realSlice_iff, hz₀_int]
      refine ⟨realPart_realPart I y, ?_⟩
      rw [← hy_ip, realPart_add_intPart]
      exact hy_mem
    have hseg_min : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (fun s : ℝ ↦ f (xstar + s • (y - xstar))) 0 ≤
          (fun s : ℝ ↦ f (xstar + s • (y - xstar))) t := by
      intro t ht
      simp only [zero_smul, add_zero]
      let xt := xstar + t • (y - xstar)
      have hcomb : xt = ((1 - t) • realPart I xstar + t • realPart I y) + z₀ := by
        calc xt = (1 - t) • xstar + t • y := by dsimp [xt]; module
          _ = (1 - t) • (realPart I xstar + intPart I xstar) +
                t • (realPart I y + intPart I y) := by
              rw [realPart_add_intPart, realPart_add_intPart]
          _ = ((1 - t) • realPart I xstar + t • realPart I y) + z₀ := by
              rw [hxstar_ip, hy_ip]; module
      have hxt_X : xt ∈ X := by
        rw [hcomb, ← hz₀_int]
        exact (convex_realSlice hPbar_conv I z₀ hslice_xstar hslice_y
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)).2
      have hxt_ball : xt ∈ plClosedBall p xbar Δ₀ := by
        rw [mem_plClosedBall_iff]
        have hdiff_xt : xt - xbar = (xstar - xbar) + t • ((y - xbar) - (xstar - xbar)) := by
          dsimp [xt]; module
        have hp_xstar : p (xstar - xbar) = 0 := by
          rw [← p.map_realPart, map_sub, hxstar_rp, sub_self, p.map_zero]
        have hp_yx : p ((y - xbar) - (xstar - xbar)) ≤ Δ₀ := by
          have hsub_le := p.add_le (y - xbar) (-(xstar - xbar))
          rw [sub_eq_add_neg, p.map_neg, hp_xstar, add_zero] at hsub_le
          exact hsub_le.trans hy_ball
        calc p (xt - xbar)
            ≤ p (xstar - xbar) + p (t • ((y - xbar) - (xstar - xbar))) := by
              rw [hdiff_xt]; exact p.add_le _ _
          _ = 0 + |t| * p ((y - xbar) - (xstar - xbar)) := by
              rw [hp_xstar, p.map_smul]
          _ = t * p ((y - xbar) - (xstar - xbar)) := by
              rw [zero_add, abs_of_nonneg ht.1]
          _ ≤ 1 * Δ₀ := mul_le_mul ht.2 hp_yx (p.nonneg _) zero_le_one
          _ = Δ₀ := one_mul Δ₀
      exact heq ▸ hloc xt ⟨hxt_X, hxt_ball⟩
    have hderiv : HasDerivAt (fun s : ℝ ↦ f (xstar + s • (y - xstar)))
        ⟪gradient f xstar, y - xstar⟫_ℝ 0 := by
      have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f xstar))
          (xstar + (0 : ℝ) • (y - xstar)) := by
        simpa using (hdiff xstar).hasGradientAt.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ xstar + s • (y - xstar)) (y - xstar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - xstar)).const_add xstar
      exact hfd.comp_hasDerivAt 0 hline
    have hnonneg_star : 0 ≤ ⟪gradient f xstar, y - xstar⟫_ℝ :=
      nonneg_of_hasDerivAt_isMinOn_Icc hderiv hseg_min
    rw [hlin.gradient_eq_of_realPart_eq hdiff hxstar_rp] at hnonneg_star
    linarith

/-- Corollary of Proposition `\label{prop:necessary}`: every global minimizer of `f` over
`mixedIntSet Pbar I` is critical. -/
theorem IsPLGlobalMin.isCritical {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hdiff : Differentiable ℝ f)
    {I : Finset (Fin n)} (hlin : IsLinearInIntVars I f)
    (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {xbar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsPLGlobalMin p (mixedIntSet Pbar I) f xbar) :
    IsCritical p (mixedIntSet Pbar I) f xbar :=
  hmin.isPLLocalMin.isCritical hPbar_closed hPbar_conv hdiff hlin hbdd

/-- In the purely continuous case `I = ∅`, B-stationarity coincides with criticality for a closed
convex feasible set `Pbar`. -/
theorem isBStationary_iff_isCritical_of_isEmpty
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    (p : PLNorm n ∅) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {xbar : EuclideanSpace ℝ (Fin n)} :
    IsBStationary (mixedIntSet Pbar ∅) f xbar ↔
      IsCritical p (mixedIntSet Pbar ∅) f xbar := by
  let X := mixedIntSet Pbar ∅
  have hbdd : HasBoundedIntVars (∅ : Finset (Fin n)) X := by
    rw [hasBoundedIntVars_def]
    refine (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).subset ?_
    rintro _ ⟨x, _, rfl⟩
    simp [intPart_empty]
  constructor
  · intro hb
    obtain ⟨hxbar, heps⟩ := isBStationary_iff_forall_eps.mp hb
    refine ⟨1, zero_lt_one, hxbar, zero_lt_one, ?_⟩
    rw [critMeasure_eq_zero_iff hPbar_closed hbdd p f hxbar zero_le_one]
    intro w hw
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hden_pos : 0 < ‖w - xbar‖ + 1 := by positivity
    let ε' : ℝ := ε / (‖w - xbar‖ + 1)
    have hε' : 0 < ε' := div_pos hε hden_pos
    obtain ⟨δ, hδ, hball⟩ := heps ε' hε'
    let t : ℝ := min 1 (δ / (2 * (‖w - xbar‖ + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    let y : EuclideanSpace ℝ (Fin n) := (1 - t) • xbar + t • w
    have hy_X : y ∈ X := by
      have hxP : xbar ∈ Pbar := by simpa [X] using hxbar
      have hwP : w ∈ Pbar := by simpa [X] using hw.1
      simpa [X] using hPbar_conv hxP hwP (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
    have hy_sub : y - xbar = t • (w - xbar) := by
      dsimp [y]; module
    have hy_norm : ‖y - xbar‖ = t * ‖w - xbar‖ := by
      rw [hy_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hy_lt : ‖y - xbar‖ < δ := by
      rw [hy_norm]
      have h1 : t * ‖w - xbar‖ ≤ (δ / (2 * (‖w - xbar‖ + 1))) * ‖w - xbar‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have h2 : (δ / (2 * (‖w - xbar‖ + 1))) * ‖w - xbar‖ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (w - xbar)]
      exact h1.trans_lt h2
    have hinner := hball y hy_X hy_lt
    have hinner_lhs :
        ⟪-gradient f xbar, y - xbar⟫_ℝ = t * ⟪gradient f xbar, xbar - w⟫_ℝ := by
      rw [hy_sub, inner_smul_right, inner_neg_left, ← inner_neg_right, neg_sub]
    rw [hinner_lhs, hy_norm, ← mul_assoc, mul_comm ε' t, mul_assoc] at hinner
    have hle_scaled : ⟪gradient f xbar, xbar - w⟫_ℝ ≤ ε' * ‖w - xbar‖ :=
      le_of_mul_le_mul_left hinner ht_pos
    have hscaled_le : ε' * ‖w - xbar‖ ≤ ε := by
      dsimp [ε']
      rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
      nlinarith [norm_nonneg (w - xbar)]
    exact hle_scaled.trans hscaled_le
  · intro hcrit
    obtain ⟨Δ, hΔ, hxbar, _, hcrit0⟩ := hcrit
    have hle := (critMeasure_eq_zero_iff hPbar_closed hbdd p f hxbar hΔ.le).mp hcrit0
    rw [isBStationary_iff_forall_eps]
    refine ⟨hxbar, fun ε hε ↦ ?_⟩
    obtain ⟨C, hC, hCp⟩ := p.exists_pos_le_norm
    refine ⟨Δ / C, div_pos hΔ hC, fun y hy hy_norm ↦ ?_⟩
    have hy_ball : y ∈ plClosedBall p xbar Δ := by
      rw [mem_plClosedBall_iff]
      calc p (y - xbar) ≤ C * ‖y - xbar‖ := hCp (y - xbar)
        _ ≤ C * (Δ / C) := mul_le_mul_of_nonneg_left hy_norm.le hC.le
        _ = Δ := mul_div_cancel₀ Δ hC.ne'
    have hinner_le : ⟪gradient f xbar, xbar - y⟫_ℝ ≤ 0 := hle y ⟨hy, hy_ball⟩
    have heq : ⟪-gradient f xbar, y - xbar⟫_ℝ = ⟪gradient f xbar, xbar - y⟫_ℝ := by
      rw [inner_neg_left, ← inner_neg_right, neg_sub]
    rw [heq]
    exact hinner_le.trans (mul_nonneg hε.le (norm_nonneg _))

end NecessaryOptimality

/-! ### Characterization of noncritical points (Lemma `lem:noncritical`) -/

section Noncritical

variable {n : ℕ} {I : Finset (Fin n)}

/-- Lemma `\label{lem:noncritical}`, part 1: at a noncritical feasible point `xbar`,
`gradient f xbar ≠ 0`. -/
theorem gradient_ne_zero_of_not_isCritical {p : PLNorm n I}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ X)
    (hnc : ¬ IsCritical p X f xbar) :
    gradient f xbar ≠ 0 := by
  intro hgrad
  apply hnc
  refine ⟨1, zero_lt_one, hxbar, zero_lt_one, ?_⟩
  have himg : ((fun w ↦ ⟪gradient f xbar, xbar - w⟫_ℝ) '' (X ∩ plClosedBall p xbar 1)) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff, hgrad, inner_zero_left]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm,
      fun hr ↦ ⟨xbar, ⟨hxbar, self_mem_plClosedBall zero_le_one⟩, hr.symm⟩⟩
  rw [critMeasure_def, himg, csSup_singleton]

/-- Lemma `\label{lem:noncritical}`, part 2: a noncritical point `xbar` is not PL-isolated in
`X`. -/
theorem not_isPLIsolated_of_not_isCritical {p : PLNorm n I}
    {X : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)}
    (hnc : ¬ IsCritical p X f xbar) :
    ¬ IsPLIsolated p X xbar := by
  intro hiso
  obtain ⟨hxbar, Δ, hΔ, huniq⟩ := isPLIsolated_iff_exists_pos.mp hiso
  apply hnc
  refine ⟨Δ / 2, half_pos hΔ, hxbar, half_pos hΔ, ?_⟩
  have himg :
      ((fun w ↦ ⟪gradient f xbar, xbar - w⟫_ℝ) '' (X ∩ plClosedBall p xbar (Δ / 2))) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨xbar, ⟨hxbar, self_mem_plClosedBall (half_pos hΔ).le⟩, by simp [hr]⟩⟩
    rintro ⟨w, ⟨hwX, hwB⟩, rfl⟩
    have hw_eq : w = xbar := huniq w hwX (lt_of_le_of_lt hwB (half_lt_self hΔ))
    simp [hw_eq]
  rw [critMeasure_def, himg, csSup_singleton]

/-- Lemma `\label{lem:noncritical}`, part 3: if `xbar ∈ mixedIntSet Pbar I` is not critical, then
for every `Δ > 0` there exist `w ∈ mixedIntSet Pbar I ∩ plClosedBall p xbar Δ` and `ε > 0` with
`⟪gradient f xbar, w - xbar⟫_ℝ ≤ -ε`. -/
theorem exists_mem_inner_sub_le_neg_of_not_isCritical
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar)
    {I : Finset (Fin n)} (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ mixedIntSet Pbar I)
    (hnc : ¬ IsCritical p (mixedIntSet Pbar I) f xbar)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ w ∈ mixedIntSet Pbar I ∩ plClosedBall p xbar Δ,
      ∃ ε > 0, ⟪gradient f xbar, w - xbar⟫_ℝ ≤ -ε := by
  let X := mixedIntSet Pbar I
  have hne0 : critMeasure p X f xbar Δ ≠ 0 := fun h0 ↦ hnc ⟨Δ, hΔ, hxbar, hΔ, h0⟩
  have hpos : 0 < critMeasure p X f xbar Δ :=
    lt_of_le_of_ne (critMeasure_nonneg hPbar_closed hbdd p f hxbar hΔ.le) hne0.symm
  obtain ⟨w, hw, heq, _⟩ := exists_mem_critMeasure_eq hPbar_closed hbdd p f hxbar hΔ.le
  refine ⟨w, hw, critMeasure p X f xbar Δ, hpos, ?_⟩
  have hsub : w - xbar = -(xbar - w) := (neg_sub xbar w).symm
  rw [hsub, inner_neg_right, ← heq]

/-- Lemma `\label{lem:noncritical}`, sandwich inequality `\eqref{eq:sandwich}` in the purely
continuous case `I = ∅`: for all `δ > 0` and all `Δ ∈ [0, δ]`,
`(Δ / δ) * critMeasure p Pbar f xbar δ ≤ critMeasure p Pbar f xbar Δ ≤ critMeasure p Pbar f xbar δ`.
-/
theorem critMeasure_sandwich_of_isEmpty
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    (p : PLNorm n ∅) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ mixedIntSet Pbar ∅)
    {δ Δ : ℝ} (hδ : 0 < δ) (hΔ : Δ ∈ Set.Icc 0 δ) :
    (Δ / δ) * critMeasure p (mixedIntSet Pbar ∅) f xbar δ ≤
        critMeasure p (mixedIntSet Pbar ∅) f xbar Δ ∧
      critMeasure p (mixedIntSet Pbar ∅) f xbar Δ ≤
        critMeasure p (mixedIntSet Pbar ∅) f xbar δ := by
  let X := mixedIntSet Pbar ∅
  have hbdd : HasBoundedIntVars (∅ : Finset (Fin n)) X := by
    rw [hasBoundedIntVars_def]
    refine (Bornology.isBounded_singleton (x := (0 : EuclideanSpace ℝ (Fin n)))).subset ?_
    rintro _ ⟨x, _, rfl⟩
    simp [intPart_empty]
  refine ⟨?_, critMeasure_mono hPbar_closed hbdd p f hxbar hΔ.1 hΔ.2⟩
  obtain ⟨wδ, hwδ, heqδ, _⟩ := exists_mem_critMeasure_eq hPbar_closed hbdd p f hxbar hδ.le
  let θ : ℝ := Δ / δ
  have hθ0 : 0 ≤ θ := div_nonneg hΔ.1 hδ.le
  have hθ1 : θ ≤ 1 := (div_le_one hδ).mpr hΔ.2
  let wΔ : EuclideanSpace ℝ (Fin n) := (1 - θ) • xbar + θ • wδ
  have hwΔ_X : wΔ ∈ X := by
    have hxP : xbar ∈ Pbar := by simpa [X] using hxbar
    have hwP : wδ ∈ Pbar := by simpa [X] using hwδ.1
    simpa [X] using hPbar_conv hxP hwP (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
  have hwΔ_ball : wΔ ∈ plClosedBall p xbar Δ := by
    rw [mem_plClosedBall_iff]
    have hdiff_w : wΔ - xbar = θ • (wδ - xbar) := by
      dsimp [wΔ]; module
    calc p (wΔ - xbar) = |θ| * p (wδ - xbar) := by rw [hdiff_w, p.map_smul]
      _ = (Δ / δ) * p (wδ - xbar) := by rw [abs_of_nonneg hθ0]
      _ ≤ (Δ / δ) * δ := mul_le_mul_of_nonneg_left hwδ.2 hθ0
      _ = Δ := div_mul_cancel₀ Δ hδ.ne'
  have hinner_wΔ : ⟪gradient f xbar, xbar - wΔ⟫_ℝ = θ * ⟪gradient f xbar, xbar - wδ⟫_ℝ := by
    have hsub : xbar - wΔ = θ • (xbar - wδ) := by
      dsimp [wΔ]; module
    rw [hsub, inner_smul_right]
  calc (Δ / δ) * critMeasure p X f xbar δ
      = θ * ⟪gradient f xbar, xbar - wδ⟫_ℝ := by rw [heqδ]
    _ = ⟪gradient f xbar, xbar - wΔ⟫_ℝ := hinner_wΔ.symm
    _ ≤ critMeasure p X f xbar Δ :=
        inner_sub_le_critMeasure hPbar_closed hbdd p f ⟨hwΔ_X, hwΔ_ball⟩

/-- Lemma `\label{lem:noncritical}`, local positive sandwich inequality `\eqref{eq:sandwich}` in
the general mixed-integer setting: at a noncritical feasible point `xbar`, there exists `δbar > 0`
such that for all `0 < δ ≤ δbar` and all `Δ ∈ [0, δ]`,
`critMeasure p (mixedIntSet Pbar I) f xbar δ > 0` and
`(Δ / δ) * critMeasure p (mixedIntSet Pbar I) f xbar δ ≤ critMeasure p (mixedIntSet Pbar I) f xbar Δ
≤ critMeasure p (mixedIntSet Pbar I) f xbar δ`. -/
theorem exists_pos_critMeasure_sandwich
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar) (hPbar_conv : Convex ℝ Pbar)
    {I : Finset (Fin n)} (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    (p : PLNorm n I) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ mixedIntSet Pbar I)
    (hnc : ¬ IsCritical p (mixedIntSet Pbar I) f xbar) :
    ∃ δbar > 0, ∀ δ ∈ Set.Ioc 0 δbar, ∀ Δ ∈ Set.Icc 0 δ,
      0 < critMeasure p (mixedIntSet Pbar I) f xbar δ ∧
        (Δ / δ) * critMeasure p (mixedIntSet Pbar I) f xbar δ ≤
          critMeasure p (mixedIntSet Pbar I) f xbar Δ ∧
        critMeasure p (mixedIntSet Pbar I) f xbar Δ ≤
          critMeasure p (mixedIntSet Pbar I) f xbar δ := by
  classical
  let X := mixedIntSet Pbar I
  let Zfin : Finset (EuclideanSpace ℝ (Fin n)) :=
    (finite_intPart_image_of_hasBoundedIntVars hbdd).toFinset
  have hZfin_iff : ∀ z, z ∈ Zfin ↔ z ∈ intPart I '' X := fun z ↦
    Set.Finite.mem_toFinset _
  let xz : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ realPart I xbar + z
  obtain ⟨c, hc, hle_rp⟩ := p.exists_pos_norm_realPart_le
  let Zout : Finset (EuclideanSpace ℝ (Fin n)) := Zfin.filter fun z ↦ xz z ∉ Pbar
  have hr_ex : ∀ z ∈ Zout, ∃ r > 0, Metric.ball (xz z) r ⊆ Pbarᶜ := by
    intro z hz
    have hnot : xz z ∈ Pbarᶜ := (Finset.mem_filter.mp hz).2
    exact Metric.isOpen_iff.mp hPbar_closed.isOpen_compl (xz z) hnot
  choose r hr_pos hr_sub using hr_ex
  let δ₁ : ℝ := 1 / (1 + ∑ z ∈ Zout, c / if hz : z ∈ Zout then r z hz else 1)
  have hδ₁_pos : 0 < δ₁ := by
    have hsum_nn : 0 ≤ ∑ z ∈ Zout, c / if hz : z ∈ Zout then r z hz else 1 := by
      refine Finset.sum_nonneg fun z hz ↦ ?_
      simp only [hz, ↓reduceDIte]
      exact div_nonneg hc.le (hr_pos z hz).le
    positivity
  have hZout_avoid : ∀ {δ : ℝ} {w : EuclideanSpace ℝ (Fin n)},
      δ ≤ δ₁ → w ∈ X ∩ plClosedBall p xbar δ → intPart I w ∉ Zout := by
    intro δ w hδ hw hzout
    have hrz := hr_pos (intPart I w) hzout
    have hterm_le :
        c / r (intPart I w) hzout ≤
          ∑ z ∈ Zout, c / if hz : z ∈ Zout then r z hz else 1 := by
      have h1 := Finset.single_le_sum (f := fun z ↦ c / if hz : z ∈ Zout then r z hz else 1)
        (fun z hz ↦ by
          simp only [hz, ↓reduceDIte]
          exact div_nonneg hc.le (hr_pos z hz).le) hzout
      simpa [hzout] using h1
    have hdenom_gt :
        c / r (intPart I w) hzout <
          1 + ∑ z ∈ Zout, c / if hz : z ∈ Zout then r z hz else 1 := by linarith
    have hδ_lt : δ < r (intPart I w) hzout / c := by
      have hδ₁_lt : δ₁ < r (intPart I w) hzout / c := by
        rw [div_lt_div_iff₀ (by linarith [div_pos hc hrz]) hc, one_mul,
          ← div_lt_iff₀' hrz]
        exact hdenom_gt
      exact hδ.trans_lt hδ₁_lt
    have hdist : dist w (xz (intPart I w)) < r (intPart I w) hzout := by
      rw [dist_eq_norm]
      have hdiff_w : w - xz (intPart I w) = realPart I (w - xbar) := by
        dsimp [xz]
        calc w - (realPart I xbar + intPart I w)
            = (realPart I w + intPart I w) - (realPart I xbar + intPart I w) := by
              rw [realPart_add_intPart]
          _ = realPart I w - realPart I xbar := by abel
          _ = realPart I (w - xbar) := (map_sub (realPart I) w xbar).symm
      calc ‖w - xz (intPart I w)‖ = ‖realPart I (w - xbar)‖ := by rw [hdiff_w]
        _ ≤ c * p (w - xbar) := hle_rp (w - xbar)
        _ ≤ c * δ := mul_le_mul_of_nonneg_left hw.2 hc.le
        _ < c * (r (intPart I w) hzout / c) := mul_lt_mul_of_pos_left hδ_lt hc
        _ = r (intPart I w) hzout := mul_div_cancel₀ _ hc.ne'
    exact hr_sub (intPart I w) hzout hdist hw.1.1
  let ψ₀ : ℝ := critMeasure p X f xbar 0
  let Zin : Finset (EuclideanSpace ℝ (Fin n)) := Zfin.filter fun z ↦ xz z ∈ Pbar
  let Zbad : Finset (EuclideanSpace ℝ (Fin n)) :=
    Zin.filter fun z ↦ ⟪gradient f xbar, xbar - xz z⟫_ℝ < ψ₀
  let G : ℝ := ‖gradient f xbar‖ + 1
  have hG_pos : 0 < G := by positivity
  let δ₂ : ℝ := 1 / (1 + ∑ z ∈ Zbad, (G * c) / (ψ₀ - ⟪gradient f xbar, xbar - xz z⟫_ℝ))
  have hδ₂_pos : 0 < δ₂ := by
    have hsum_nn :
        0 ≤ ∑ z ∈ Zbad, (G * c) / (ψ₀ - ⟪gradient f xbar, xbar - xz z⟫_ℝ) := by
      refine Finset.sum_nonneg fun z hz ↦ ?_
      have hlt : ⟪gradient f xbar, xbar - xz z⟫_ℝ < ψ₀ := (Finset.mem_filter.mp hz).2
      exact div_nonneg (mul_nonneg hG_pos.le hc.le) (sub_nonneg.mpr hlt.le)
    positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun δ hδ Δ hΔ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le₁ : δ ≤ δ₁ := hδ.2.trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := hδ.2.trans (min_le_right _ _)
  have hcrit_pos : 0 < critMeasure p X f xbar δ := by
    have hne0 : critMeasure p X f xbar δ ≠ 0 := fun h0 ↦ hnc ⟨δ, hδ_pos, hxbar, hδ_pos, h0⟩
    exact lt_of_le_of_ne (critMeasure_nonneg hPbar_closed hbdd p f hxbar hδ_pos.le) hne0.symm
  refine ⟨hcrit_pos, ?_, critMeasure_mono hPbar_closed hbdd p f hxbar hΔ.1 hΔ.2⟩
  obtain ⟨wδ, hwδ, heqδ, _⟩ := exists_mem_critMeasure_eq hPbar_closed hbdd p f hxbar hδ_pos.le
  let zstar : EuclideanSpace ℝ (Fin n) := intPart I wδ
  have hzstar_fin : zstar ∈ Zfin := (hZfin_iff zstar).mpr ⟨wδ, hwδ.1, rfl⟩
  have hzstar_not_out : zstar ∉ Zout := hZout_avoid hδ_le₁ hwδ
  have hzstar_in : zstar ∈ Zin := by
    refine Finset.mem_filter.mpr ⟨hzstar_fin, ?_⟩
    by_contra hnot
    exact hzstar_not_out (Finset.mem_filter.mpr ⟨hzstar_fin, hnot⟩)
  have hzstar_not_bad : zstar ∉ Zbad := by
    intro hzbad
    have hgap_pos : 0 < ψ₀ - ⟪gradient f xbar, xbar - xz zstar⟫_ℝ :=
      sub_pos.mpr (Finset.mem_filter.mp hzbad).2
    have hterm_le :
        (G * c) / (ψ₀ - ⟪gradient f xbar, xbar - xz zstar⟫_ℝ) ≤
          ∑ z ∈ Zbad, (G * c) / (ψ₀ - ⟪gradient f xbar, xbar - xz z⟫_ℝ) :=
      Finset.single_le_sum (fun z hz ↦ div_nonneg (mul_nonneg hG_pos.le hc.le)
        (sub_nonneg.mpr (Finset.mem_filter.mp hz).2.le)) hzbad
    have hδ_lt : δ < (ψ₀ - ⟪gradient f xbar, xbar - xz zstar⟫_ℝ) / (G * c) := by
      have hδ₂_lt : δ₂ < (ψ₀ - ⟪gradient f xbar, xbar - xz zstar⟫_ℝ) / (G * c) := by
        rw [div_lt_div_iff₀ (by linarith [div_pos (mul_pos hG_pos hc) hgap_pos])
          (mul_pos hG_pos hc), one_mul, ← div_lt_iff₀' hgap_pos]
        linarith
      exact hδ_le₂.trans_lt hδ₂_lt
    have hdiff_wδ : xbar - wδ = (xbar - xz zstar) - realPart I (wδ - xbar) := by
      dsimp [xz, zstar]
      calc xbar - wδ
          = xbar - (realPart I wδ + intPart I wδ) := by rw [realPart_add_intPart]
        _ = (xbar - (realPart I xbar + intPart I wδ)) - (realPart I wδ - realPart I xbar) := by
            abel
        _ = (xbar - (realPart I xbar + intPart I wδ)) - realPart I (wδ - xbar) := by
            rw [map_sub]
    have hinner_lt : ⟪gradient f xbar, xbar - wδ⟫_ℝ < ψ₀ := by
      have hcs : -⟪gradient f xbar, realPart I (wδ - xbar)⟫_ℝ ≤
          ‖gradient f xbar‖ * ‖realPart I (wδ - xbar)‖ := by
        have h1 := real_inner_le_norm (gradient f xbar) (-realPart I (wδ - xbar))
        rw [inner_neg_right, norm_neg] at h1
        exact h1
      have hrp_bd : ‖realPart I (wδ - xbar)‖ ≤ c * δ :=
        (hle_rp (wδ - xbar)).trans (mul_le_mul_of_nonneg_left hwδ.2 hc.le)
      have hgc_lt : G * (c * δ) < ψ₀ - ⟪gradient f xbar, xbar - xz zstar⟫_ℝ := by
        rw [← mul_assoc]
        exact (lt_div_iff₀' (mul_pos hG_pos hc)).mp hδ_lt
      calc ⟪gradient f xbar, xbar - wδ⟫_ℝ
          = ⟪gradient f xbar, xbar - xz zstar⟫_ℝ -
              ⟪gradient f xbar, realPart I (wδ - xbar)⟫_ℝ := by
            rw [hdiff_wδ, inner_sub_right]
        _ ≤ ⟪gradient f xbar, xbar - xz zstar⟫_ℝ +
              ‖gradient f xbar‖ * ‖realPart I (wδ - xbar)‖ := by linarith
        _ ≤ ⟪gradient f xbar, xbar - xz zstar⟫_ℝ + G * (c * δ) := by
            have h1 : ‖gradient f xbar‖ * ‖realPart I (wδ - xbar)‖ ≤ G * (c * δ) :=
              mul_le_mul (by dsimp [G]; linarith) hrp_bd (norm_nonneg _) hG_pos.le
            linarith
        _ < ψ₀ := by linarith
    have hψ_le : ψ₀ ≤ critMeasure p X f xbar δ :=
      critMeasure_mono hPbar_closed hbdd p f hxbar le_rfl hδ_pos.le
    linarith [heqδ]
  have hanchor_ge : ψ₀ ≤ ⟪gradient f xbar, xbar - xz zstar⟫_ℝ := by
    by_contra hlt
    push Not at hlt
    exact hzstar_not_bad (Finset.mem_filter.mpr ⟨hzstar_in, hlt⟩)
  have hanchor_nonneg : 0 ≤ ⟪gradient f xbar, xbar - xz zstar⟫_ℝ :=
    (critMeasure_nonneg hPbar_closed hbdd p f hxbar le_rfl).trans hanchor_ge
  have hzstar_ip : intPart I zstar = zstar := by
    dsimp [zstar]; rw [intPart_intPart]
  have hxz_mem : xz zstar ∈ X := by
    refine ⟨(Finset.mem_filter.mp hzstar_in).2, fun i hi ↦ ?_⟩
    obtain ⟨m, hm⟩ := hwδ.1.2 i hi
    refine ⟨m, ?_⟩
    have hzi : zstar i = wδ i := by simp [zstar, hi]
    have hxzi : xz zstar i = zstar i := by simp [xz, hi]
    rw [hxzi, hzi]
    exact hm
  let θ : ℝ := Δ / δ
  have hθ0 : 0 ≤ θ := div_nonneg hΔ.1 hδ_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hδ_pos).mpr hΔ.2
  let wΔ : EuclideanSpace ℝ (Fin n) := (1 - θ) • xz zstar + θ • wδ
  have hwΔ_X : wΔ ∈ X := by
    have hslice1 : realPart I xbar ∈ realSlice X I zstar := by
      rw [mem_realSlice_iff, hzstar_ip]
      exact ⟨realPart_realPart I xbar, hxz_mem⟩
    have hslice2 : realPart I wδ ∈ realSlice X I zstar := by
      rw [mem_realSlice_iff, hzstar_ip]
      refine ⟨realPart_realPart I wδ, ?_⟩
      dsimp [zstar]
      rw [realPart_add_intPart]
      exact hwδ.1
    have hcomb : wΔ = ((1 - θ) • realPart I xbar + θ • realPart I wδ) + zstar := by
      calc wΔ = (1 - θ) • (realPart I xbar + zstar) + θ • (realPart I wδ + zstar) := by
            dsimp [wΔ, xz, zstar]; rw [realPart_add_intPart]
        _ = ((1 - θ) • realPart I xbar + θ • realPart I wδ) + zstar := by module
    rw [hcomb, ← hzstar_ip]
    exact (convex_realSlice hPbar_conv I zstar hslice1 hslice2
      (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)).2
  have hwΔ_ball : wΔ ∈ plClosedBall p xbar Δ := by
    rw [mem_plClosedBall_iff]
    have hdiff_w : wΔ - xbar = (1 - θ) • (xz zstar - xbar) + θ • (wδ - xbar) := by
      dsimp [wΔ]; module
    have hp_anchor : p (xz zstar - xbar) = 0 := by
      have hsub : xz zstar - xbar = intPart I (zstar - xbar) := by
        dsimp [xz]
        calc realPart I xbar + zstar - xbar
            = realPart I xbar + zstar - (realPart I xbar + intPart I xbar) := by
              rw [realPart_add_intPart]
          _ = intPart I zstar - intPart I xbar := by rw [hzstar_ip]; module
          _ = intPart I (zstar - xbar) := (map_sub (intPart I) zstar xbar).symm
      rw [hsub, p.map_intPart]
    calc p (wΔ - xbar)
        ≤ p ((1 - θ) • (xz zstar - xbar)) + p (θ • (wδ - xbar)) := by
          rw [hdiff_w]; exact p.add_le _ _
      _ = |1 - θ| * p (xz zstar - xbar) + |θ| * p (wδ - xbar) := by
          rw [p.map_smul, p.map_smul]
      _ = (Δ / δ) * p (wδ - xbar) := by
          rw [hp_anchor, mul_zero, zero_add, abs_of_nonneg hθ0]
      _ ≤ (Δ / δ) * δ := mul_le_mul_of_nonneg_left hwδ.2 hθ0
      _ = Δ := div_mul_cancel₀ Δ hδ_pos.ne'
  have hinner_wΔ :
      ⟪gradient f xbar, xbar - wΔ⟫_ℝ =
        (1 - θ) * ⟪gradient f xbar, xbar - xz zstar⟫_ℝ +
          θ * ⟪gradient f xbar, xbar - wδ⟫_ℝ := by
    have hsub : xbar - wΔ = (1 - θ) • (xbar - xz zstar) + θ • (xbar - wδ) := by
      dsimp [wΔ]; module
    rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
  have hfirst_nn : 0 ≤ (1 - θ) * ⟪gradient f xbar, xbar - xz zstar⟫_ℝ :=
    mul_nonneg (sub_nonneg.mpr hθ1) hanchor_nonneg
  calc (Δ / δ) * critMeasure p X f xbar δ
      = θ * ⟪gradient f xbar, xbar - wδ⟫_ℝ := by rw [heqδ]
    _ ≤ (1 - θ) * ⟪gradient f xbar, xbar - xz zstar⟫_ℝ +
          θ * ⟪gradient f xbar, xbar - wδ⟫_ℝ := by linarith
    _ = ⟪gradient f xbar, xbar - wΔ⟫_ℝ := hinner_wΔ.symm
    _ ≤ critMeasure p X f xbar Δ :=
        inner_sub_le_critMeasure hPbar_closed hbdd p f ⟨hwΔ_X, hwΔ_ball⟩

/-- Failure of the lower sandwich inequality `\eqref{eq:sandwich}` when `xbar` is `Δ`-critical
but not `δ`-critical for `0 < Δ < δ`: noncriticality is essential for `\eqref{eq:sandwich}`. -/
theorem not_sandwich_of_isDeltaCritical_not_isDeltaCritical
    {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    (hPbar_closed : IsClosed Pbar)
    {I : Finset (Fin n)} (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {p : PLNorm n I} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xbar : EuclideanSpace ℝ (Fin n)} {Δ δ : ℝ}
    (hΔ : 0 < Δ) (hΔδ : Δ < δ)
    (hcritΔ : IsDeltaCritical p (mixedIntSet Pbar I) f Δ xbar)
    (hncδ : ¬ IsDeltaCritical p (mixedIntSet Pbar I) f δ xbar) :
    critMeasure p (mixedIntSet Pbar I) f xbar Δ <
      (Δ / δ) * critMeasure p (mixedIntSet Pbar I) f xbar δ := by
  have hxbar : xbar ∈ mixedIntSet Pbar I := hcritΔ.1
  have hψΔ : critMeasure p (mixedIntSet Pbar I) f xbar Δ = 0 := hcritΔ.2.2
  have hδ : 0 < δ := hΔ.trans hΔδ
  have hψδ_ne : critMeasure p (mixedIntSet Pbar I) f xbar δ ≠ 0 :=
    fun h0 ↦ hncδ ⟨hxbar, hδ, h0⟩
  have hψδ_pos : 0 < critMeasure p (mixedIntSet Pbar I) f xbar δ :=
    lt_of_le_of_ne (critMeasure_nonneg hPbar_closed hbdd p f hxbar hδ.le) hψδ_ne.symm
  rw [hψΔ]
  exact mul_pos (div_pos hΔ hδ) hψδ_pos

end Noncritical

/-! ### Non-vacuity witness for Proposition `prop:necessary` -/

section Nonvacuity

private lemma gradient_nonvacObj (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + y 1) x =
      WithLp.toLp 2 ![2 * x 0, 1] := by
  have h0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have h1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := x)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + y 1)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![2 * x 0, 1])) x := by
    refine ((h0.pow 2).add h1).congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two,
      add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (2 : ℝ) * (x 0) ^ (2 - 1) * v 0 + v 1 = v 0 * (2 * x 0) + v 1 * 1
    ring
  rw [hfd.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

/-- Unconditional non-degenerate joint-hypothesis witness for Proposition `\label{prop:necessary}`
(`IsPLLocalMin.isCritical`) on `EuclideanSpace ℝ (Fin 2)` with nonempty integer index set
`I = {1}`, unit square polyhedron `Pbar`, nonlinear objective `f x = (x 0) ^ 2 + x 1`, and
PL-local minimizer `xbar = 0`. -/
theorem nonvacuity_localMin_isCritical :
    let I : Finset (Fin 2) := {1}
    let Pbar : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 1
    let p : PLNorm 2 I := plNormLInf 2 I
    let xbar : EuclideanSpace ℝ (Fin 2) := 0
    I.Nonempty ∧
      TauCeti.IsConvexPolyhedron Pbar ∧
      IsClosed Pbar ∧
      Convex ℝ Pbar ∧
      IsC1LocLipGrad f ∧
      Differentiable ℝ f ∧
      IsLinearInIntVars I f ∧
      HasBoundedIntVars I (mixedIntSet Pbar I) ∧
      IsPLLocalMin p (mixedIntSet Pbar I) f xbar ∧
      IsCritical p (mixedIntSet Pbar I) f xbar := by
  let I : Finset (Fin 2) := {1}
  let Pbar : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + x 1
  let p : PLNorm 2 I := plNormLInf 2 I
  let xbar : EuclideanSpace ℝ (Fin 2) := 0
  have hI_ne : I.Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hpoly : TauCeti.IsConvexPolyhedron Pbar := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let g0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := (-p0).toContinuousAffineMap
    let g1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
      p0.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    let g2 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := (-p1).toContinuousAffineMap
    let g3 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ :=
      p1.toContinuousAffineMap - ContinuousAffineMap.const ℝ _ 1
    have heq : Pbar = {x | g0 x ≤ 0} ∩ ({x | g1 x ≤ 0} ∩ ({x | g2 x ≤ 0} ∩ {x | g3 x ≤ 0})) := by
      ext x
      simp only [Pbar, g0, g1, g2, g3, p0, p1, Set.mem_inter_iff, Set.mem_ofPred_eq,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_sub,
        ContinuousAffineMap.coe_const, Pi.sub_apply, Function.const_apply,
        neg_apply, neg_nonpos, sub_nonpos]
      rfl
    rw [heq]
    exact (TauCeti.isConvexPolyhedron_setOf_le g0).inter
      ((TauCeti.isConvexPolyhedron_setOf_le g1).inter
        ((TauCeti.isConvexPolyhedron_setOf_le g2).inter
          (TauCeti.isConvexPolyhedron_setOf_le g3)))
  have hclosed : IsClosed Pbar := hpoly.isClosed
  have hconv : Convex ℝ Pbar := hpoly.convex
  have hC1 : IsC1LocLipGrad f := by
    have hc0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hc1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    refine ⟨(hc0.pow 2).add hc1, ?_⟩
    have hlip : LipschitzWith 2 (gradient f) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat, gradient_nonvacObj x, gradient_nonvacObj y]
      have hsq : ‖WithLp.toLp 2 ![2 * x 0, 1] - WithLp.toLp 2 ![2 * y 0, 1]‖ ^ 2 ≤
          (2 * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        nlinarith [sq_nonneg (x 1 - y 1)]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp hsq
    exact hlip.locallyLipschitz
  have hdiff : Differentiable ℝ f := hC1.differentiable
  have hlin : IsLinearInIntVars I f := by
    refine ⟨fun x ↦ (x 0) ^ 2, WithLp.toLp 2 ![0, 1], fun x ↦ ?_, ?_, fun x ↦ ?_⟩
    · simp [I]
    · ext i; fin_cases i <;> simp [I]
    · simp only [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hbdd : HasBoundedIntVars I (mixedIntSet Pbar I) := by
    rw [hasBoundedIntVars_def, Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_l1Norm _).trans ?_
    rw [l1Norm_def, Fin.sum_univ_two]
    have hxP := hx.1
    simp only [Pbar, Set.mem_ofPred_eq] at hxP
    have h0 : |intPart I x 0| = 0 := by simp [I]
    have h1 : |intPart I x 1| ≤ 1 := by
      simp only [intPart_apply, I, Finset.mem_singleton, ↓reduceIte, abs_le]
      constructor <;> linarith
    linarith
  have hmin : IsPLLocalMin p (mixedIntSet Pbar I) f xbar := by
    have hxbar_mem : xbar ∈ mixedIntSet Pbar I := by
      refine ⟨?_, fun i hi ↦ ?_⟩
      · simp [Pbar, xbar]
      · refine ⟨0, ?_⟩
        simp [xbar]
    refine ⟨hxbar_mem, 1, zero_lt_one, fun w hw ↦ ?_⟩
    have hwP := hw.1.1
    simp only [Pbar, Set.mem_ofPred_eq] at hwP
    dsimp [f, xbar]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    nlinarith [sq_nonneg (w 0)]
  have hcrit : IsCritical p (mixedIntSet Pbar I) f xbar :=
    hmin.isCritical hclosed hconv hdiff hlin hbdd
  exact ⟨hI_ne, hpoly, hclosed, hconv, hC1, hdiff, hlin, hbdd, hmin, hcrit⟩

end Nonvacuity

end Papers.arxiv_2310_17285
