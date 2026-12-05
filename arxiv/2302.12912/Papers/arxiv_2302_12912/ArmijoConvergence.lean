module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2302_12912.ArmijoStep

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Convergence and Gap-Bound Analysis for Armijo Step Sizes

This module formalizes the asymptotic convergence theorem (**Theorem 8**), step-size lower bound
(**Lemma 9**), nonconvex gap-convergence rate (**Theorem 10**), and bad-step / inner-evaluation
bounds (**Corollaries 11–12**) from Subsection 4.1 of P. B. Assunção, O. P. Ferreira, and
L. F. Prudente, *A generalized conditional gradient method for multiobjective composite
optimization problems* (`arXiv:2302.12912v1`):

- **Theorem 8**: along an Armijo trajectory under `(A1)`–`(A3)`, `λ_k θ(x^k) → 0`
  (`IsArmijoTraj.tendsto_lam_mul_gapFun`), and every cluster point of `(x^k)` lies in `dom(G)` and
  is Pareto critical (`armijo_subseq_limit_isParetoCritical`, `armijo_clusterPt_isParetoCritical`,
  `exists_clusterPt_isParetoCritical`). Moreover, `not_continuousOn_of_properConvexLsc_compact`
  witnesses that `(A1)`–`(A3)` alone do not guarantee continuity of `F` on `dom(G)` (as asserted in
  the source proof), whereas lower semicontinuity on compact `dom(G)` still suffices.
- **Lemma 9**: `armijoGamma` and `0 < γ |θ(x^k)| ≤ λ_k`
  (`armijoGamma_mul_abs_gapFun_le`).
- **Theorem 10**: objective convergence
  (`armijo_tendsto_compositeObjVec`, `armijo_tendsto_erealCompositeObjVec`), gap convergence
  (`armijo_tendsto_gapFun`), `O(1/√N)` best-iterate rate (`armijo_inf_abs_gapFun_le`), and the
  bundled statement `armijo_convergence_and_rate`.
- **Corollaries 11–12**: finiteness and `O(ε⁻²)` count of
  large-gap iterates (`armijo_bad_steps_finite`, `armijo_bad_steps_ncard_le`), and `O(|ln ε|)`
  inner line-search evaluations (`armijo_inner_evals_le`).

## Main declarations

- `Papers.arxiv_2302_12912.IsArmijoTraj.tendsto_lam_mul_gapFun`,
  `Papers.arxiv_2302_12912.not_continuousOn_of_properConvexLsc_compact`.
- `Papers.arxiv_2302_12912.armijo_subseq_limit_isParetoCritical`,
  `Papers.arxiv_2302_12912.armijo_clusterPt_isParetoCritical`,
  `Papers.arxiv_2302_12912.exists_clusterPt_isParetoCritical`.
- `Papers.arxiv_2302_12912.armijoGamma`,
  `Papers.arxiv_2302_12912.armijoGamma_mul_abs_gapFun_le`,
  `Papers.arxiv_2302_12912.armijo_sq_gap_descent`,
  `Papers.arxiv_2302_12912.armijo_sum_sq_gap_le`.
- `Papers.arxiv_2302_12912.armijo_tendsto_compositeObjVec`,
  `Papers.arxiv_2302_12912.armijo_tendsto_erealCompositeObjVec`,
  `Papers.arxiv_2302_12912.armijo_tendsto_gapFun`,
  `Papers.arxiv_2302_12912.armijo_inf_abs_gapFun_le`,
  `Papers.arxiv_2302_12912.armijo_convergence_and_rate`.
- `Papers.arxiv_2302_12912.armijo_bad_steps_finite`,
  `Papers.arxiv_2302_12912.armijo_bad_steps_ncard_le`,
  `Papers.arxiv_2302_12912.armijo_inner_evals_le`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`Subsection 4.1`, lines 480–635):

- `Theorem 8` (lines 480–538): `IsArmijoTraj.tendsto_lam_mul_gapFun`,
  `not_continuousOn_of_properConvexLsc_compact`, `armijo_subseq_limit_isParetoCritical`,
  `armijo_clusterPt_isParetoCritical`, `exists_clusterPt_isParetoCritical`.
- `Lemma 9` (`\label{eq:lm}`, lines 545–586): `armijoGamma`, `armijoGamma_pos`,
  `armijoGamma_mul_abs_gapFun_le_of_lineSearch`, `armijoGamma_mul_abs_gapFun_le`.
- `Theorem 10` (`\label{teorema para taxa2}`, lines 592–617): `continuousOn_compositeObjVec`,
  `armijo_tendsto_compositeObjVec`, `armijo_tendsto_erealCompositeObjVec`,
  `armijo_tendsto_gapFun`, `armijo_inf_abs_gapFun_le`, `armijo_convergence_and_rate`.
- `Corollary 11` (`\label{cr:cosk}`, lines 619–628): `armijo_bad_steps_finite`,
  `armijo_bad_steps_ncard_le`.
- `Corollary 12` (`\label{cr:coska}`, lines 630–635): `armijo_inner_evals_le`.

## Formalization Notes

- In `Theorem 8` (line 491), the source proof invokes continuity of `F` on `dom(G)` under
  `(A1)`–`(A3)`, whereas `(A2)` only provides lower semicontinuity of `G`
  (`not_continuousOn_of_properConvexLsc_compact`); `Theorem 8` holds faithfully via monotonicity and
  lower semicontinuity on compact `dom(G)`.
- In `Lemma 9` (`\label{le:bla}`, line 551), "for all `\in \N`" omits `k`; in `Theorem 10(ii)`
  (line 596), `N \ge 1` is tacitly required.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

/-! ### Asymptotic convergence under `(A1)`–`(A3)` (Theorem 8) -/

section AsymptoticConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- Under `(A1)`–`(A3)` alone, every coordinate `k ↦ f_j(x^k)` converges, and `λ_k θ(x^k) → 0`
as `k → ∞` (using lower semicontinuity on compact `dom(G)` rather than continuity of `F`). -/
theorem IsArmijoTraj.tendsto_lam_mul_gapFun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    (∀ j : Fin m, ∃ L : ℝ, Tendsto (fun k ↦ compositeObjVec H G (x k) j) atTop (𝓝 L)) ∧
      Tendsto (fun k ↦ lam k * gapFun H G (x k)) atTop (𝓝 0) := by
  have hconv : ∀ j : Fin m, ∃ L : ℝ,
      Tendsto (fun k ↦ compositeObjVec H G (x k) j) atTop (𝓝 L) := fun j ↦ by
    obtain ⟨lb, hlb⟩ := bddBelow_compositeObjVec_image hH hG hDom j
    exact ⟨⨅ k, compositeObjVec H G (x k) j, tendsto_atTop_ciInf (hTraj.antitone_compositeObjVec j)
      ⟨lb, fun _ ⟨k, hk⟩ ↦ hk ▸ hlb ⟨x k, hTraj.mem_vecEffDom k, rfl⟩⟩⟩
  refine ⟨hconv, ?_⟩
  obtain ⟨L0, hL0⟩ := hconv 0
  have hdiff_lim : Tendsto (fun k ↦ compositeObjVec H G (x k) 0 -
      compositeObjVec H G (x (k + 1)) 0) atTop (𝓝 0) := by
    simpa only [sub_self] using hL0.sub ((tendsto_add_atTop_iff_nat 1).2 hL0)
  have hsqueeze := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
    (fun k ↦ (hTraj.armijo_decrease k 0).1.le) (fun k ↦ (hTraj.armijo_decrease k 0).2)
  have heq : (fun k ↦ lam k * gapFun H G (x k)) =
      fun k ↦ -(ζ * lam k * |gapFun H G (x k)|) / ζ := by
    ext k; rw [abs_of_neg (hTraj.gap_neg k)]; field_simp [hTraj.hζ0.ne']
  rw [heq]; simpa using hsqueeze.neg.div_const ζ

private lemma exists_frequently_eq_fin {ι : Type*} [Finite ι] (f : ℕ → ι) :
    ∃ a : ι, ∃ᶠ n in atTop, f n = a := by
  by_contra hnot; push Not at hnot
  obtain ⟨n, hn⟩ := (eventually_all.2 hnot).exists
  exact hn (f n) rfl

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma subseq_of_mapClusterPt {xBar : E} {x : ℕ → E} (h : MapClusterPt xBar atTop x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ x (φ n)) atTop (𝓝 xBar) := by
  have hfreq : ∀ n N : ℕ, ∃ k ≥ N, x k ∈ Metric.ball xBar (1 / ((n : ℝ) + 1)) := fun n N ↦
    Filter.frequently_atTop.1 ((mapClusterPt_iff_frequently.1 h) _
      (Metric.ball_mem_nhds xBar (by positivity))) N
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0 0))
    fun n k ↦ Classical.choose (hfreq (n + 1) (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hfreq (n + 1) (φ n + 1))).1
  have hφ_dist : ∀ n : ℕ, dist (x (φ n)) xBar < 1 / ((n : ℝ) + 1) := fun n ↦ by
    cases n with
    | zero => simpa [φ] using (Classical.choose_spec (hfreq 0 0)).2
    | succ k => simpa [φ] using (Classical.choose_spec (hfreq (k + 1) (φ k + 1))).2
  exact ⟨φ, hφ_mono, tendsto_iff_dist_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ ↦ dist_nonneg) (fun n ↦ (hφ_dist n).le))⟩

/-- **Theorem 8 (subsequential limit)**: under `(A1)`–`(A3)`, every subsequential limit point
`xBar` of an Armijo trajectory lies in `vecEffDom G` and is a Pareto critical point. -/
theorem armijo_subseq_limit_isParetoCritical {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xBar : E}
    (hxφ : Tendsto (fun t ↦ x (φ t)) atTop (𝓝 xBar)) :
    xBar ∈ vecEffDom G ∧ IsParetoCritical (erealCompositeObjVec H G) xBar := by
  have hxBar_mem : xBar ∈ vecEffDom G := hDom.compact.isClosed.mem_of_tendsto hxφ
    (Eventually.of_forall fun t ↦ hTraj.mem_vecEffDom (φ t))
  refine ⟨hxBar_mem, (gapFun_eq_zero_iff_isParetoCritical hH hG hDom hxBar_mem).1 ?_⟩
  by_contra hθ_ne
  have hθ_lt : gapFun H G xBar < 0 := lt_of_le_of_ne (gapFun_nonpos hG hDom hxBar_mem) hθ_ne
  let δ : ℝ := -gapFun H G xBar / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have husc := upperSemicontinuousOn_gapFun hH hG hDom xBar hxBar_mem (-δ)
    (by dsimp only [δ]; linarith)
  have hev_gap : ∀ᶠ t in atTop, gapFun H G (x (φ t)) < -δ :=
    (tendsto_nhdsWithin_iff.2 ⟨hxφ, Eventually.of_forall fun t ↦
      hTraj.mem_vecEffDom (φ t)⟩).eventually husc
  have hlam_gap_lim := (hTraj.tendsto_lam_mul_gapFun hH).2.comp hφ.tendsto_atTop
  have hlam_lim : Tendsto (fun t ↦ lam (φ t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlam_gap_lim.neg.div_const δ)
      (Eventually.of_forall fun t ↦ (hTraj.lam_pos (φ t)).le)
      (hev_gap.mono fun t ht ↦ (le_div_iff₀ hδ_pos).2 (by nlinarith [hTraj.lam_pos (φ t)]))
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (hev_gap.and (hlam_lim.eventually (Iio_mem_nhds zero_lt_one)))
  let r : ℕ → ℕ := fun s ↦ φ (s + T)
  have hfail_all : ∀ s : ℕ, ∃ lamBar : ℝ, 0 < lamBar ∧ lamBar ≤ min 1 (lam (r s) / ω₁) ∧
      ∃ j : Fin m, compositeObjVec H G (x (r s)) j - ζ * lamBar * |gapFun H G (x (r s))| <
        compositeObjVec H G (x (r s) + lamBar • gapDir H hG hDom (x (r s))) j := fun s ↦ by
    obtain ⟨lb, hlb0, hlb_le, _, hj⟩ :=
      (hTraj.lineSearch (r s)).exists_failed_prev_of_lt_one (hT (s + T) (by omega)).2
    exact ⟨lb, hlb0, hlb_le, hj⟩
  let j0 : ℕ → Fin m := fun s ↦ Classical.choose (Classical.choose_spec (hfail_all s)).2.2
  obtain ⟨jStar, hjStar_freq⟩ := exists_frequently_eq_fin j0
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_eq⟩ := extraction_of_frequently_atTop hjStar_freq
  obtain ⟨pBar, _, ψ₂, hψ₂_mono, hpSeq_lim⟩ :=
    hDom.compact.isSeqCompact (fun s ↦ gapMinimizer_mem hG hDom (x (r (ψ₁ s))))
  let idx : ℕ → ℕ := fun s ↦ r (ψ₁ (ψ₂ s))
  let β : ℕ → ℝ := fun s ↦ Classical.choose (hfail_all (ψ₁ (ψ₂ s)))
  let d : ℕ → E := fun s ↦ gapDir H hG hDom (x (idx s))
  have hidx_lim : Tendsto (fun s ↦ x (idx s)) atTop (𝓝 xBar) :=
    (hxφ.comp (tendsto_add_atTop_nat T)).comp (hψ₁_mono.tendsto_atTop.comp hψ₂_mono.tendsto_atTop)
  have hd_lim : Tendsto d atTop (𝓝 (pBar - xBar)) := by
    dsimp only [d, gapDir_def]; exact hpSeq_lim.sub hidx_lim
  have hβ_pos : ∀ s, 0 < β s := fun s ↦ (Classical.choose_spec (hfail_all (ψ₁ (ψ₂ s)))).1
  have hβ_le_one : ∀ s, β s ≤ 1 :=
    fun s ↦ (Classical.choose_spec (hfail_all (ψ₁ (ψ₂ s)))).2.1.trans (min_le_left _ _)
  have hβ_lim : Tendsto β atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hlam_lim.comp (tendsto_add_atTop_nat T)).comp
        (hψ₁_mono.tendsto_atTop.comp hψ₂_mono.tendsto_atTop)).div_const ω₁)
      (fun s ↦ (hβ_pos s).le)
      (fun s ↦ (Classical.choose_spec (hfail_all (ψ₁ (ψ₂ s)))).2.1.trans (min_le_right _ _))
  have hmvt : ∀ s : ℕ, ∃ ξ ∈ Ioo (0 : ℝ) (β s),
      ⟪gradient (fun y ↦ H y jStar) (x (idx s) + ξ • d s), d s⟫ =
        (H (x (idx s) + β s • d s) jStar - H (x (idx s)) jStar) / β s := fun s ↦ by
    let f_s : ℝ → ℝ := fun t ↦ H (x (idx s) + t • d s) jStar
    let f'_s : ℝ → ℝ := fun t ↦ ⟪gradient (fun y ↦ H y jStar) (x (idx s) + t • d s), d s⟫
    have hderiv : ∀ t, HasDerivAt f_s (f'_s t) t := fun t ↦ by
      have hp_t : HasDerivAt (fun τ : ℝ ↦ x (idx s) + τ • d s) (d s) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (d s)).const_add (x (idx s))
      simpa only [f_s, f'_s, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        (hH.hasGradientAt jStar (x (idx s) + t • d s)).hasFDerivAt.comp_hasDerivAt t hp_t
    simpa [f_s, f'_s, sub_zero] using exists_hasDerivAt_eq_slope f_s f'_s (hβ_pos s)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) (fun t _ ↦ hderiv t)
  let ξ : ℕ → ℝ := fun s ↦ Classical.choose (hmvt s)
  have hξ_lim : Tendsto ξ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ_lim
      (fun s ↦ (Classical.choose_spec (hmvt s)).1.1.le)
      (fun s ↦ (Classical.choose_spec (hmvt s)).1.2.le)
  let err : ℕ → ℝ := fun s ↦
    (H (x (idx s) + β s • d s) jStar - H (x (idx s)) jStar) / β s -
      ⟪gradient (fun y ↦ H y jStar) (x (idx s)), d s⟫
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hgrad_x := ((hH.continuous_gradient jStar).tendsto xBar).comp hidx_lim
    have hsmul_lim : Tendsto (fun s ↦ ξ s • d s) atTop (𝓝 ((0 : ℝ) • (pBar - xBar))) :=
      hξ_lim.smul hd_lim
    have hpt_lim : Tendsto (fun s ↦ x (idx s) + ξ s • d s) atTop (𝓝 xBar) := by
      simpa only [zero_smul, add_zero] using hidx_lim.add hsmul_lim
    have hgrad_ξ := ((hH.continuous_gradient jStar).tendsto xBar).comp hpt_lim
    have heq_err : err = fun s ↦
        ⟪gradient (fun y ↦ H y jStar) (x (idx s) + ξ s • d s), d s⟫ -
          ⟪gradient (fun y ↦ H y jStar) (x (idx s)), d s⟫ := by
      ext s; dsimp only [err]; rw [(Classical.choose_spec (hmvt s)).2]
    rw [heq_err]
    simpa only [Function.comp_apply, sub_self] using
      (Filter.Tendsto.inner (𝕜 := ℝ) hgrad_ξ hd_lim).sub
        (Filter.Tendsto.inner (𝕜 := ℝ) hgrad_x hd_lim)
  have herr_lower : ∀ s : ℕ, (1 - ζ) * δ ≤ err s := fun s ↦ by
    have hpt_s : x (idx s) + β s • d s =
        (1 - β s) • x (idx s) + β s • gapMinimizer H hG hDom (x (idx s)) := by
      dsimp only [d]; rw [gapDir_def, smul_sub, sub_smul, one_smul]; abel
    have hg_conv : (G (x (idx s) + β s • d s) jStar).toReal ≤
        (1 - β s) * (G (x (idx s)) jStar).toReal +
          β s * (G (gapMinimizer H hG hDom (x (idx s))) jStar).toReal := by
      rw [hpt_s]; simpa [smul_eq_mul] using
        (hG.convexOn_toReal jStar).2 (hTraj.mem_vecEffDom (idx s))
          (gapMinimizer_mem hG hDom (x (idx s))) (sub_nonneg.2 (hβ_le_one s)) (hβ_pos s).le
          (sub_add_cancel 1 (β s))
    have hg_div : ((G (x (idx s) + β s • d s) jStar).toReal -
        (G (x (idx s)) jStar).toReal) / β s ≤
        (G (gapMinimizer H hG hDom (x (idx s))) jStar).toReal -
          (G (x (idx s)) jStar).toReal := (div_le_iff₀ (hβ_pos s)).2 (by linarith)
    have hcoord := coord_le_gapFun_gapMinimizer hG hDom (H := H) (x (idx s)) jStar
    have hfail_s := Classical.choose_spec (Classical.choose_spec (hfail_all (ψ₁ (ψ₂ s)))).2.2
    rw [show Classical.choose (Classical.choose_spec (hfail_all (ψ₁ (ψ₂ s)))).2.2 = jStar from
      hψ₁_eq (ψ₂ s)] at hfail_s
    change compositeObjVec H G (x (idx s)) jStar - ζ * β s * |gapFun H G (x (idx s))| <
      compositeObjVec H G (x (idx s) + β s • d s) jStar at hfail_s
    have hθ_s : gapFun H G (x (idx s)) < -δ := (hT (ψ₁ (ψ₂ s) + T) (by omega)).1
    rw [abs_of_neg (hθ_s.trans (neg_lt_zero.2 hδ_pos))] at hfail_s
    simp only [compositeObjVec_apply] at hfail_s
    have hfail_div : ζ * gapFun H G (x (idx s)) <
        (H (x (idx s) + β s • d s) jStar - H (x (idx s)) jStar) / β s +
          ((G (x (idx s) + β s • d s) jStar).toReal - (G (x (idx s)) jStar).toReal) / β s := by
      rw [← add_div, lt_div_iff₀' (hβ_pos s)]; linarith
    have hupp : (H (x (idx s) + β s • d s) jStar - H (x (idx s)) jStar) / β s +
        ((G (x (idx s) + β s • d s) jStar).toReal - (G (x (idx s)) jStar).toReal) / β s ≤
        gapFun H G (x (idx s)) + err s := by dsimp only [err, d] at hcoord ⊢; linarith
    have h1ζ : 0 < 1 - ζ := sub_pos.2 hTraj.hζ1
    nlinarith
  have hlim_le : (1 - ζ) * δ ≤ 0 := ge_of_tendsto herr_lim (Eventually.of_forall herr_lower)
  linarith [mul_pos (sub_pos.2 hTraj.hζ1) hδ_pos]

/-- **Theorem 8 (cluster point)**: under `(A1)`–`(A3)`, every cluster point of an Armijo
trajectory belongs to `vecEffDom G` and is Pareto critical. -/
theorem armijo_clusterPt_isParetoCritical {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps)
    {xBar : E} (hclust : MapClusterPt xBar atTop x) :
    xBar ∈ vecEffDom G ∧ IsParetoCritical (erealCompositeObjVec H G) xBar := by
  obtain ⟨φ, hφ, hxφ⟩ := subseq_of_mapClusterPt hclust
  exact armijo_subseq_limit_isParetoCritical hH hG hDom hTraj hφ hxφ

/-- Under `(A1)`–`(A3)`, an Armijo trajectory admits at least one Pareto critical cluster point in
`vecEffDom G`. -/
theorem exists_clusterPt_isParetoCritical {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hG : HasProperConvexLscPart G) (hDom : HasConvexCompactDom G)
    {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    ∃ xBar ∈ vecEffDom G, MapClusterPt xBar atTop x ∧
      IsParetoCritical (erealCompositeObjVec H G) xBar := by
  obtain ⟨xBar, hxBar, φ, hφ, hxφ⟩ := hDom.compact.isSeqCompact hTraj.mem_vecEffDom
  exact ⟨xBar, hxBar, ClusterPt.mono hxφ.mapClusterPt (Filter.map_mono hφ.tendsto_atTop),
    (armijo_subseq_limit_isParetoCritical hH hG hDom hTraj hφ hxφ).2⟩

/-- Counterexample showing that `(A1)`–`(A3)` do not imply continuity of `F` on `dom(G)` (as used on
line 491 of the source proof of Theorem 8): taking `G(u, v) = max(δ_C(u, v), sup_a (2 a u - a² v))`
on `C = {(u, v) ∈ ℝ² | u² ≤ v ≤ 1}` gives `g(u, v) = u² / v` (`0` at `(0, 0)`), which is proper,
convex, and lower semicontinuous on compact convex `C`, yet discontinuous at `(0, 0)`. -/
theorem not_continuousOn_of_properConvexLsc_compact :
    ∃ (H : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ)
      (G : EuclideanSpace ℝ (Fin 2) → Fin 1 → EReal),
      HasDiffSmoothPart H ∧ HasProperConvexLscPart G ∧ HasConvexCompactDom G ∧
      ¬ ContinuousOn (fun x ↦ compositeObjVec H G x 0) (vecEffDom G) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let C : Set E2 := {x | x 0 ^ 2 ≤ x 1 ∧ x 1 ≤ 1}
  let ψ : ℝ → E2 → EReal := fun a x ↦ ((2 * a * x 0 - a ^ 2 * x 1 : ℝ) : EReal)
  let g0 : E2 → EReal := fun x ↦ (if x ∈ C then (0 : EReal) else ⊤) ⊔ (⨆ a : ℝ, ψ a x)
  let G : E2 → Fin 1 → EReal := fun x _ ↦ g0 x
  let H : E2 → Fin 1 → ℝ := fun _ _ ↦ 0
  have hC_conv : Convex ℝ C := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨?_, ?_⟩
    · change (a * x 0 + b * y 0) ^ 2 ≤ a * x 1 + b * y 1
      have hid : (a * x 0 + b * y 0) ^ 2 = a * x 0 ^ 2 + b * y 0 ^ 2 -
          a * b * (x 0 - y 0) ^ 2 := by
        calc (a * x 0 + b * y 0) ^ 2 = (a + b) * (a * x 0 ^ 2 + b * y 0 ^ 2) -
            a * b * (x 0 - y 0) ^ 2 := by ring
          _ = a * x 0 ^ 2 + b * y 0 ^ 2 - a * b * (x 0 - y 0) ^ 2 := by rw [hab, one_mul]
      nlinarith [hx.1, hy.1, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
    · change a * x 1 + b * y 1 ≤ 1
      nlinarith [hx.2, hy.2]
  have hC_closed : IsClosed C :=
    (isClosed_le ((PiLp.continuous_apply 2 _ 0).pow 2) (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const)
  have hC_comp : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded hC_closed
      ((isBounded_iff_subset_closedBall 0).2 ⟨2, fun x hx ↦ ?_⟩)
    rw [mem_closedBall_zero_iff]
    have h0 : x 0 ^ 2 ≤ 1 := hx.1.trans hx.2
    have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x 0), hx.1, hx.2]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; linarith
    nlinarith [norm_nonneg x]
  have hg_eval : ∀ x ∈ C,
      g0 x = ((if x 1 = 0 then (0 : ℝ) else x 0 ^ 2 / x 1 : ℝ) : EReal) := by
    intro x hx
    have hind : (if x ∈ C then (0 : EReal) else ⊤) = 0 := by simp [hx]
    have hsup : ⨆ a : ℝ, ψ a x =
        ((if x 1 = 0 then (0 : ℝ) else x 0 ^ 2 / x 1 : ℝ) : EReal) := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (le_antisymm (hx.1.trans hx1.le) (sq_nonneg _))
        simp [ψ, hx0, hx1]
      · have hx1_pos : 0 < x 1 := lt_of_le_of_ne ((sq_nonneg (x 0)).trans hx.1) (Ne.symm hx1)
        rw [ite_eq_right hx1]
        refine le_antisymm (iSup_le fun a ↦ EReal.coe_le_coe_iff.2 ?_) ?_
        · have hid : x 0 ^ 2 / x 1 - (2 * a * x 0 - a ^ 2 * x 1) =
              x 1 * (a - x 0 / x 1) ^ 2 := by field_simp [hx1_pos.ne']; ring
          nlinarith [mul_nonneg hx1_pos.le (sq_nonneg (a - x 0 / x 1))]
        · refine le_iSup_of_le (x 0 / x 1) (EReal.coe_le_coe_iff.2 ?_)
          field_simp [hx1_pos.ne']; ring_nf; rfl
    have hnn : (0 : ℝ) ≤ if x 1 = 0 then 0 else x 0 ^ 2 / x 1 := by
      split_ifs with hx1
      · exact le_rfl
      · exact div_nonneg (sq_nonneg _) ((sq_nonneg (x 0)).trans hx.1)
    have hnnE : (0 : EReal) ≤ ((if x 1 = 0 then (0 : ℝ) else x 0 ^ 2 / x 1 : ℝ) : EReal) := by
      exact_mod_cast hnn
    rw [show g0 x = (if x ∈ C then (0 : EReal) else ⊤) ⊔ ⨆ a : ℝ, ψ a x from rfl, hind, hsup,
      sup_eq_right.2 hnnE]
  have hdom_eq : vecEffDom G = C := by
    ext x
    rw [mem_vecEffDom_iff]
    refine ⟨fun h ↦ by_contra fun hx ↦ ?_,
      fun hx _ ↦ by dsimp only [G]; rw [hg_eval x hx]; exact EReal.coe_ne_top _⟩
    have htop : g0 x = ⊤ := by
      have hind_top : (if x ∈ C then (0 : EReal) else ⊤) = ⊤ := by simp [hx]
      rw [show g0 x = (if x ∈ C then (0 : EReal) else ⊤) ⊔ ⨆ a : ℝ, ψ a x from rfl, hind_top,
        top_sup_eq]
    exact h 0 htop
  have hH : HasDiffSmoothPart H := ⟨fun _ ↦ contDiff_const⟩
  have hG : HasProperConvexLscPart G := by
    refine ⟨fun _ ↦ ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ ?_, ⟨0, ?_⟩⟩, ?_, ?_⟩⟩
    · refine ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ?_)
      exact le_sup_of_le_right (le_iSup_of_le 0 (by simp [ψ]))
    · have h0C : (0 : E2) ∈ C := ⟨by norm_num, by norm_num⟩
      dsimp only [G]; rw [hg_eval 0 h0C]; exact EReal.coe_ne_top _
    · have hepi : {p : E2 × ℝ | g0 p.1 ≤ p.2} =
          (C ×ˢ Ici (0 : ℝ)) ∩ ⋂ a : ℝ, {p : E2 × ℝ | ψ a p.1 ≤ p.2} := by
        ext ⟨x, t⟩
        simp only [mem_ofPred_eq, g0, sup_le_iff, mem_inter_iff, mem_prod, mem_Ici, mem_iInter]
        constructor
        · rintro ⟨hind, hsup⟩
          have hxC : x ∈ C := by_contra fun hx ↦ by
            have htop : (if x ∈ C then (0 : EReal) else ⊤) = ⊤ := by simp [hx]
            rw [htop, top_le_iff] at hind; exact EReal.coe_ne_top t hind
          have h0 : (if x ∈ C then (0 : EReal) else ⊤) = 0 := by simp [hxC]
          rw [h0, EReal.coe_nonneg] at hind
          exact ⟨⟨hxC, hind⟩, fun a ↦ (le_iSup (fun b ↦ ψ b x) a).trans hsup⟩
        · rintro ⟨⟨hxC, ht⟩, ha⟩
          have h0 : (if x ∈ C then (0 : EReal) else ⊤) = 0 := by simp [hxC]
          rw [h0]
          exact ⟨by exact_mod_cast ht, iSup_le ha⟩
      rw [hepi]
      refine (hC_conv.prod (convex_Ici 0)).inter (convex_iInter fun a p hp q hq u v hu hv huv ↦ ?_)
      simp only [mem_ofPred_eq, ψ, EReal.coe_le_coe_iff, smul_eq_mul, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_add, Prod.snd_add] at hp hq ⊢
      change 2 * a * (u * p.1 0 + v * q.1 0) - a ^ 2 * (u * p.1 1 + v * q.1 1) ≤ u * p.2 + v * q.2
      nlinarith
    · have hind_lsc : LowerSemicontinuous (fun x : E2 ↦ if x ∈ C then (0 : EReal) else ⊤) := by
        rw [lowerSemicontinuous_iff_isOpen_preimage]
        intro y
        by_cases hy0 : y < 0
        · convert isOpen_univ
          ext x
          simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
          split_ifs <;> [exact hy0; exact lt_top_of_lt hy0]
        · by_cases hytop : y = ⊤
          · convert isOpen_empty; ext x; simp [hytop]
          · convert hC_closed.isOpen_compl
            ext x; by_cases hx : x ∈ C <;> simp [hx, not_lt.1 hy0, lt_top_iff_ne_top.2 hytop]
      have hsup_lsc : LowerSemicontinuous (fun x : E2 ↦ ⨆ a : ℝ, ψ a x) :=
        lowerSemicontinuous_iSup fun a ↦ (EReal.continuous_coe_iff.2
          ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).lowerSemicontinuous
      exact hind_lsc.sup hsup_lsc
  have hDom : HasConvexCompactDom G :=
    ⟨⟨0, hdom_eq.symm ▸ ⟨by norm_num, by norm_num⟩⟩, hdom_eq.symm ▸ hC_conv,
      hdom_eq.symm ▸ hC_comp⟩
  refine ⟨H, G, hH, hG, hDom, fun hcont ↦ ?_⟩
  let seq : ℕ → E2 := fun k ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then 1 / ((k : ℝ) + 1) else 1 / ((k : ℝ) + 1) ^ 2
  have hseq_mem : ∀ k, seq k ∈ C := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    refine ⟨?_, ?_⟩
    · change (1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2
      rw [div_pow, one_pow]
    · change 1 / ((k : ℝ) + 1) ^ 2 ≤ 1
      rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hseq_lim : Tendsto seq atTop (𝓝 (0 : E2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ k : ℕ, ‖seq k - 0‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := fun k ↦ by
      rw [sub_zero]
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq : ‖seq k‖ ^ 2 ≤ (2 * (1 / ((k : ℝ) + 1))) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [seq, Real.norm_eq_abs, sq_abs, ↓reduceIte, one_ne_zero, one_div]
        have h1 : (((k : ℝ) + 1) ^ 2)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ ^ 2 := by
          rw [← inv_pow]
          have hinv_nn : 0 ≤ ((k : ℝ) + 1)⁻¹ := inv_nonneg.2 (by linarith)
          have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
          have hpow_le : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by nlinarith
          nlinarith [sq_nonneg (((k : ℝ) + 1)⁻¹), pow_nonneg hinv_nn 2]
        nlinarith [sq_nonneg (((k : ℝ) + 1)⁻¹)]
      nlinarith [norm_nonneg (seq k), show 0 ≤ 2 * (1 / ((k : ℝ) + 1)) by positivity]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
      (fun _ ↦ norm_nonneg _) hnorm_le
  have hcomp_lim : Tendsto (fun k ↦ compositeObjVec H G (seq k) 0) atTop
      (𝓝 (compositeObjVec H G (0 : E2) 0)) :=
    (hcont 0 (hdom_eq.symm ▸ ⟨by norm_num, by norm_num⟩)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hseq_lim, Eventually.of_forall fun k ↦ hdom_eq.symm ▸ hseq_mem k⟩)
  have hval_k : ∀ k : ℕ, compositeObjVec H G (seq k) 0 = 1 := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsq_ne : (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    simp only [compositeObjVec_apply, H, zero_add, G]
    rw [hg_eval (seq k) (hseq_mem k), EReal.toReal_coe]
    change (if seq k 1 = 0 then (0 : ℝ) else seq k 0 ^ 2 / seq k 1) = 1
    rw [ite_eq_right (fun h ↦ absurd (by simpa [seq] using h) hsq_ne)]
    simp only [seq, ↓reduceIte, one_ne_zero]
    field_simp [hk.ne']
  have hval_0 : compositeObjVec H G (0 : E2) 0 = 0 := by
    simp only [compositeObjVec_apply, H, zero_add, G]
    rw [hg_eval 0 ⟨by norm_num, by norm_num⟩, EReal.toReal_coe]; simp
  rw [hval_0] at hcomp_lim
  simp_rw [hval_k] at hcomp_lim
  exact one_ne_zero (tendsto_const_nhds_iff.1 hcomp_lim)

end AsymptoticConvergence

/-! ### Step-size lower bound (`Lemma 9`) and nonconvex rate / bad-step bounds -/

section Complexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {m : ℕ} [NeZero m]

/-- Constant `γ := min (1 / ((ρ + L_G) Ω)) (2 ω₁ (1 - ζ) / (L Ω^2))` from `\label{eq:lm}`. -/
def armijoGamma (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) (Ω ζ ω₁ : ℝ) : ℝ :=
  min (1 / ((gradSupNorm H G + maxLipNonSmooth hGLip) * Ω))
    (2 * ω₁ * (1 - ζ) / (maxLipGrad hHLip * Ω ^ 2))

/-- Definitional formula for `armijoGamma`. -/
theorem armijoGamma_def (H : E → Fin m → ℝ) (G : E → Fin m → EReal)
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) (Ω ζ ω₁ : ℝ) :
    armijoGamma H G hGLip hHLip Ω ζ ω₁ =
      min (1 / ((gradSupNorm H G + maxLipNonSmooth hGLip) * Ω))
        (2 * ω₁ * (1 - ζ) / (maxLipGrad hHLip * Ω ^ 2)) := rfl

/-- Positivity of `armijoGamma` under `(A1)`–`(A5)`, positive diameter bound, `ζ < 1`, and
`0 < ω₁`. -/
theorem armijoGamma_pos {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hDom : HasConvexCompactDom G)
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H)
    {Ω ζ ω₁ : ℝ} (hΩ : DiamBound G Ω) (hζ1 : ζ < 1) (hω1 : 0 < ω₁) :
    0 < armijoGamma H G hGLip hHLip Ω ζ ω₁ := by
  have hρ := gradSupNorm_nonneg hH hDom; have hLG := maxLipNonSmooth_pos hGLip
  have hL := maxLipGrad_pos hHLip; have hΩ0 := hΩ.pos; have h1ζ := sub_pos.2 hζ1
  exact lt_min (by positivity) (by positivity)

/-- **Lemma 9** (single-step form): `0 < γ * |θ(x)| ≤ lam` for any Armijo
line-search step under `(A1)`–`(A5)`. -/
theorem armijoGamma_mul_abs_gapFun_le_of_lineSearch {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H)
    {Ω ζ ω₁ ω₂ : ℝ} (hΩ : DiamBound G Ω) {x : E} (hx : x ∈ vecEffDom G)
    (hθ : gapFun H G x < 0) {lam : ℝ} {ℓ : ℕ}
    (hls : IsArmijoLineSearchStep H G hG hDom ζ ω₁ ω₂ x lam ℓ) :
    0 < armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G x| ∧
      armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G x| ≤ lam := by
  have hacc := hls.isArmijoStep
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hacc.2.1 hls.1
  refine ⟨mul_pos hγ_pos (abs_pos.2 hθ.ne), ?_⟩
  rcases hls.lam_le_one.eq_or_lt with hlam1 | hlam_lt
  · rw [hlam1]
    let p := gapMinimizer H hG hDom x; have hp := gapMinimizer_mem (H := H) hG hDom x
    have hcoord := coord_le_gapFun_gapMinimizer hG hDom (H := H) x 0
    have hneg_theta : |gapFun H G x| ≤
        (G x 0).toReal - (G p 0).toReal + ⟪gradient (fun y ↦ H y 0) x, x - p⟫ := by
      rw [abs_of_neg hθ, show ⟪gradient (fun y ↦ H y 0) x, x - p⟫ =
        -⟪gradient (fun y ↦ H y 0) x, gapDir H hG hDom x⟫ by
        rw [gapDir_def, ← inner_neg_right, neg_sub]]
      linarith
    have hg_lip := (le_abs_self _).trans (abs_toReal_sub_le_maxLipNonSmooth hGLip 0 hx hp)
    have hh_cs : ⟪gradient (fun y ↦ H y 0) x, x - p⟫ ≤ gradSupNorm H G * dist x p := by
      have hcs := real_inner_le_norm (gradient (fun y ↦ H y 0) x) (x - p)
      rw [← dist_eq_norm] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (norm_gradient_le_gradSupNorm hH hDom hx 0)
        dist_nonneg)
    have hρ_nn := gradSupNorm_nonneg hH hDom; have hLG_pos := maxLipNonSmooth_pos hGLip
    have hden_pos := mul_pos (add_pos_of_nonneg_of_pos hρ_nn hLG_pos) hΩ.pos
    have hdist_mul := mul_le_mul_of_nonneg_left (hΩ.dist_le hDom.compact hx hp)
      (add_nonneg hρ_nn hLG_pos.le)
    have hbound : |gapFun H G x| ≤ (gradSupNorm H G + maxLipNonSmooth hGLip) * Ω :=
      hneg_theta.trans (by linarith)
    exact (mul_le_mul (min_le_left _ _) hbound (abs_nonneg _)
      (by positivity)).trans_eq (one_div_mul_cancel hden_pos.ne')
  · obtain ⟨lamBar, hlb0, hlb_le, _, j, hfail⟩ := hls.exists_failed_prev_of_lt_one hlam_lt
    have hdesc := compositeObjVec_step_le hG hDom hHLip hx hlb0.le
      (hlb_le.trans (min_le_left _ _)) j
    rw [abs_of_neg hθ] at hfail
    have hquad : -gapFun H G x * (1 - ζ) <
        (maxLipGrad hHLip / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lamBar :=
      lt_of_mul_lt_mul_left (by nlinarith) hlb0.le
    have hdir_le : ‖gapDir H hG hDom x‖ ≤ Ω := by
      rw [gapDir_def, ← dist_eq_norm]; exact hΩ.dist_le hDom.compact (gapMinimizer_mem hG hDom x) hx
    have hL_pos := maxLipGrad_pos hHLip; have hΩ2_pos := sq_pos_of_pos hΩ.pos
    have hupper : (maxLipGrad hHLip / 2) * ‖gapDir H hG hDom x‖ ^ 2 * lamBar ≤
        (maxLipGrad hHLip * Ω ^ 2 / 2) * (lam / ω₁) := by
      have hsq : (maxLipGrad hHLip / 2) * ‖gapDir H hG hDom x‖ ^ 2 ≤
          maxLipGrad hHLip * Ω ^ 2 / 2 := by
        rw [← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdir_le 2)
          (half_pos hL_pos).le
      exact mul_le_mul hsq (hlb_le.trans (min_le_right _ _)) hlb0.le (by positivity)
    have hlt_lam : (2 * ω₁ * (1 - ζ) / (maxLipGrad hHLip * Ω ^ 2)) * |gapFun H G x| < lam := by
      rw [abs_of_neg hθ, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hL_pos hΩ2_pos)]
      have hmul2 := mul_lt_mul_of_pos_left (hquad.trans_le hupper) hls.1
      have hid1 : ω₁ * ((maxLipGrad hHLip * Ω ^ 2 / 2) * (lam / ω₁)) =
          (maxLipGrad hHLip * Ω ^ 2 / 2) * lam := by field_simp [hls.1.ne']
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans hlt_lam.le

/-- **Lemma 9**: `0 < γ * |θ(x^k)| ≤ λ_k` along an Armijo trajectory under
`(A1)`–`(A5)`. -/
theorem armijoGamma_mul_abs_gapFun_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) :
    0 < armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G (x k)| ∧
      armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G (x k)| ≤ lam k :=
  armijoGamma_mul_abs_gapFun_le_of_lineSearch hH hGLip hHLip hΩ (hTraj.mem_vecEffDom k)
    (hTraj.gap_neg k) (hTraj.lineSearch k)

/-- Quadratic gap descent along an Armijo trajectory under `(A1)`–`(A5)`:
`0 < ζ γ |θ(x^k)|^2 ≤ f_j(x^k) - f_j(x^{k+1})`. -/
theorem armijo_sq_gap_descent {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) (j : Fin m) :
    0 < ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G (x k)| ^ 2 ∧
      ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G (x k)| ^ 2 ≤
        compositeObjVec H G (x k) j - compositeObjVec H G (x (k + 1)) j := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  obtain ⟨_, hγ_le⟩ := armijoGamma_mul_abs_gapFun_le hH hGLip hHLip hΩ hTraj k
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  have habs_pos := abs_pos.2 (hTraj.gap_neg k).ne
  have hζ0 := hTraj.hζ0
  have hmul : ζ * γ * |gapFun H G (x k)| ^ 2 ≤ ζ * lam k * |gapFun H G (x k)| := by
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ_le habs_pos.le) hζ0.le
    nlinarith
  exact ⟨by positivity, hmul.trans (hTraj.armijo_decrease k j).2⟩

private lemma telescoping_sub_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (f k - f (k + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Telescoping sum of squared gap values along an Armijo trajectory. -/
theorem armijo_sum_sq_gap_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (N : ℕ) :
    ∑ k ∈ Finset.range N, |gapFun H G (x k)| ^ 2 ≤
      (maxInitObj H G (x 0) - minInfObj H G) / (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁) := by
  have hζγ_pos := mul_pos hTraj.hζ0 (armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos)
  have hsum_le : ∑ k ∈ Finset.range N, ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ *
      |gapFun H G (x k)| ^ 2 ≤
      ∑ k ∈ Finset.range N, (compositeObjVec H G (x k) 0 - compositeObjVec H G (x (k + 1)) 0) :=
    Finset.sum_le_sum fun k _ ↦ (armijo_sq_gap_descent hH hGLip hHLip hΩ hTraj k 0).2
  rw [← Finset.mul_sum, telescoping_sub_sum (fun k ↦ compositeObjVec H G (x k) 0) N] at hsum_le
  rw [le_div_iff₀' hζγ_pos]
  linarith [compositeObjVec_le_maxInitObj H G (x 0) 0,
    minInfObj_le hH hG hDom 0 (hTraj.mem_vecEffDom N)]

omit [CompleteSpace E] [NeZero m] in
/-- Under `(A1)` and `(A4)`, each composite coordinate `f_j` is continuous on `vecEffDom G`. -/
theorem continuousOn_compositeObjVec {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) (hGLip : HasLipschitzPart G) (j : Fin m) :
    ContinuousOn (fun x ↦ compositeObjVec H G x j) (vecEffDom G) := by
  have hG_lip : LipschitzOnWith (Real.toNNReal (hGLip.lg j)) (fun x ↦ (G x j).toReal)
      (vecEffDom G) := LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ (hGLip.lg_pos j).le]
    exact hGLip.lip j x (hx j) y (hy j)
  have heq : (fun x ↦ compositeObjVec H G x j) = fun x ↦ H x j + (G x j).toReal := by
    ext x; simp [compositeObjVec_apply]
  rw [heq]; exact (hH.continuous j).continuousOn.add hG_lip.continuousOn

/-- **Theorem 10 (real objective limit)**: under `(A1)`–`(A4)` along an Armijo trajectory,
there exists `xStar ∈ vecEffDom G` such that `f_j(x^k) → f_j(xStar)` for all `j`. -/
theorem armijo_tendsto_compositeObjVec {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ}
    {innerSteps : ℕ → ℕ} (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    ∃ xStar ∈ vecEffDom G, ∀ j : Fin m,
      Tendsto (fun k ↦ compositeObjVec H G (x k) j) atTop (𝓝 (compositeObjVec H G xStar j)) := by
  obtain ⟨xStar, hxStar, φ, hφ, hxφ⟩ := hDom.compact.isSeqCompact hTraj.mem_vecEffDom
  refine ⟨xStar, hxStar, fun j ↦ ?_⟩
  obtain ⟨L, hL⟩ := (hTraj.tendsto_lam_mul_gapFun hH).1 j
  have hsub_xStar := ((continuousOn_compositeObjVec hH hGLip j xStar hxStar).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hxφ, Eventually.of_forall fun t ↦ hTraj.mem_vecEffDom (φ t)⟩)
  rwa [← tendsto_nhds_unique (hL.comp hφ.tendsto_atTop) hsub_xStar]

/-- **Theorem 10 (extended-real objective limit)**: `F(x^k) → F(xStar)` in `(Fin m → EReal)` for
some `xStar ∈ vecEffDom G`. -/
theorem armijo_tendsto_erealCompositeObjVec {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) {ζ ω₁ ω₂ : ℝ} {x : ℕ → E} {lam : ℕ → ℝ}
    {innerSteps : ℕ → ℕ} (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    ∃ xStar ∈ vecEffDom G,
      Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop
        (𝓝 (erealCompositeObjVec H G xStar)) := by
  obtain ⟨xStar, hxStar, hlim⟩ := armijo_tendsto_compositeObjVec hH hGLip hTraj
  refine ⟨xStar, hxStar, tendsto_pi_nhds.2 fun j ↦ ?_⟩
  have heq : (fun k ↦ erealCompositeObjVec H G (x k) j) =
      fun k ↦ ((compositeObjVec H G (x k) j : ℝ) : EReal) :=
    funext fun k ↦ erealCompositeObjVec_eq_coe (H := H) hG.ne_bot (hTraj.mem_vecEffDom k) j
  rw [heq, erealCompositeObjVec_eq_coe (H := H) hG.ne_bot hxStar j]
  exact EReal.tendsto_coe.2 (hlim j)

/-- **Theorem 10(i)**: under `(A1)`–`(A5)` along an Armijo trajectory, `θ(x^k) → 0`. -/
theorem armijo_tendsto_gapFun {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    Tendsto (fun k ↦ gapFun H G (x k)) atTop (𝓝 0) := by
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  obtain ⟨L0, hL0⟩ := (hTraj.tendsto_lam_mul_gapFun hH).1 0
  have hdiff_lim : Tendsto (fun k ↦ compositeObjVec H G (x k) 0 -
      compositeObjVec H G (x (k + 1)) 0) atTop (𝓝 0) := by
    simpa only [sub_self] using hL0.sub ((tendsto_add_atTop_iff_nat 1).2 hL0)
  have hsq_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
    (fun k ↦ (armijo_sq_gap_descent hH hGLip hHLip hΩ hTraj k 0).1.le)
    (fun k ↦ (armijo_sq_gap_descent hH hGLip hHLip hΩ hTraj k 0).2)
  have hsq_only : Tendsto (fun k ↦ |gapFun H G (x k)| ^ 2) atTop (𝓝 0) := by
    rw [show (fun k ↦ |gapFun H G (x k)| ^ 2) = fun k ↦
        (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * |gapFun H G (x k)| ^ 2) /
          (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁) by
      ext k; field_simp [hTraj.hζ0.ne', hγ_pos.ne']]
    simpa only [zero_div] using hsq_lim.div_const (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)
  have habs_lim : Tendsto (fun k ↦ |gapFun H G (x k)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_only
  exact (tendsto_zero_iff_abs_tendsto_zero (fun k ↦ gapFun H G (x k))).2 habs_lim

/-- **Theorem 10(ii)**: best-iterate convergence rate under `(A1)`–`(A5)` for every `N ≥ 1`:
`min_{0 ≤ k < N} |θ(x^k)| ≤ sqrt ((f_{j*}(x^0) - f_{j*}^{inf}) / (ζ γ N))`. -/
theorem armijo_inf_abs_gapFun_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {N : ℕ} (hN : 1 ≤ N) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun k ↦ |gapFun H G (x k)|) ≤
      Real.sqrt ((maxInitObj H G (x 0) - minInfObj H G) /
        (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * (N : ℝ))) := by
  let S := Finset.range N
  have hS : S.Nonempty := Finset.nonempty_range_iff.2 (by omega)
  let m0 : ℝ := S.inf' hS (fun k ↦ |gapFun H G (x k)|)
  have hm0_nonneg : 0 ≤ m0 := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hS (fun k ↦ |gapFun H G (x k)|)
    dsimp only [m0]; rw [hk]; exact abs_nonneg _
  have hsum_m0 : (N : ℝ) * m0 ^ 2 ≤ ∑ k ∈ S, |gapFun H G (x k)| ^ 2 := by
    calc (N : ℝ) * m0 ^ 2 = ∑ _ ∈ S, m0 ^ 2 := by simp [S]
      _ ≤ ∑ k ∈ S, |gapFun H G (x k)| ^ 2 := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_left₀ hm0_nonneg (Finset.inf'_le (fun i ↦ |gapFun H G (x i)|) hk) 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hζγ_pos := mul_pos hTraj.hζ0 (armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos)
  have hm0_sq_le : m0 ^ 2 ≤ (maxInitObj H G (x 0) - minInfObj H G) /
      (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * (N : ℝ)) := by
    have hsum := hsum_m0.trans (armijo_sum_sq_gap_le hH hGLip hHLip hΩ hTraj N)
    rw [le_div_iff₀ (mul_pos hζγ_pos hN_pos)]; rw [le_div_iff₀ hζγ_pos] at hsum; linarith
  change m0 ≤ _; rw [← Real.sqrt_sq hm0_nonneg]; exact Real.sqrt_le_sqrt hm0_sq_le

/-- **Theorem 10** (`\label{teorema para taxa2}`, bundled): under `(A1)`–`(A5)`, `F(x^k) → F(x^*)`
for some `x^* ∈ dom(G)`, `θ(x^k) → 0`, and `min_{k < N} |θ(x^k)| ≤ O(1 / √N)` for all `N ≥ 1`. -/
theorem armijo_convergence_and_rate {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) :
    (∃ xStar ∈ vecEffDom G,
        Tendsto (fun k ↦ erealCompositeObjVec H G (x k)) atTop
          (𝓝 (erealCompositeObjVec H G xStar))) ∧
      Tendsto (fun k ↦ gapFun H G (x k)) atTop (𝓝 0) ∧
      ∀ N : ℕ, ∀ hN : 1 ≤ N,
        (Finset.range N).inf' (Finset.nonempty_range_iff.2 (by omega))
            (fun k ↦ |gapFun H G (x k)|) ≤
          Real.sqrt ((maxInitObj H G (x 0) - minInfObj H G) /
            (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁ * (N : ℝ))) :=
  ⟨armijo_tendsto_erealCompositeObjVec hH hGLip hTraj,
    armijo_tendsto_gapFun hH hGLip hHLip hΩ hTraj,
    fun _ hN ↦ armijo_inf_abs_gapFun_le hH hGLip hHLip hΩ hTraj hN⟩

/-- **Corollary 11 (finiteness)**: for `ε > 0`, the set
`K(ε) = {k ∈ ℕ | ε < |θ(x^k)|}` is finite under `(A1)`–`(A5)`. -/
theorem armijo_bad_steps_finite {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε) :
    ({k : ℕ | ε < |gapFun H G (x k)|}).Finite := by
  have habs_tend : Tendsto (fun k ↦ |gapFun H G (x k)|) atTop (𝓝 0) := by
    simpa using (armijo_tendsto_gapFun hH hGLip hHLip hΩ hTraj).abs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (habs_tend.eventually (Iic_mem_nhds hε))
  refine (Finset.range N).finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot; exact absurd hk (not_lt_of_ge (hN k (Nat.le_of_not_lt hnot)))

/-- **Corollary 11 (cardinality bound)**:
`|K(ε)| ≤ ((f_{j*}(x^0) - f_{j*}^{inf}) / (ζ γ)) * (1 / ε^2)`. -/
theorem armijo_bad_steps_ncard_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) {ε : ℝ} (hε : 0 < ε) :
    (({k : ℕ | ε < |gapFun H G (x k)|}).ncard : ℝ) ≤
      ((maxInitObj H G (x 0) - minInfObj H G) /
        (ζ * armijoGamma H G hGLip hHLip Ω ζ ω₁)) * (1 / ε ^ 2) := by
  have hfin := armijo_bad_steps_finite hH hGLip hHLip hΩ hTraj hε
  let S := hfin.toFinset
  rw [show {k : ℕ | ε < |gapFun H G (x k)|} = (S : Set ℕ) from hfin.coe_toFinset.symm,
    Set.ncard_coe_finset]
  let N : ℕ := (S.sup id) + 1
  have hsum1 : (S.card : ℝ) * ε ^ 2 ≤ ∑ k ∈ S, |gapFun H G (x k)| ^ 2 := by
    calc (S.card : ℝ) * ε ^ 2 = ∑ _ ∈ S, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, |gapFun H G (x k)| ^ 2 := Finset.sum_le_sum fun k hk ↦
        pow_le_pow_left₀ hε.le (hfin.mem_toFinset.1 hk).le 2
  have hsum2 := (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))) fun _ _ _ ↦ sq_nonneg _).trans
    (armijo_sum_sq_gap_le hH hGLip hHLip hΩ hTraj N)
  rw [← div_eq_mul_one_div, le_div_iff₀ (sq_pos_of_pos hε)]; exact hsum1.trans hsum2

/-- **Corollary 12**: inner evaluation bound per iteration when
`|θ(x^k)| > ε`: `1 + ℓ_k ≤ 1 + ln(γ ε) / ln(ω₂)`. -/
theorem armijo_inner_evals_le {H : E → Fin m → ℝ} {G : E → Fin m → EReal}
    (hH : HasDiffSmoothPart H) {hG : HasProperConvexLscPart G} {hDom : HasConvexCompactDom G}
    (hGLip : HasLipschitzPart G) (hHLip : HasLipschitzGradPart H) {Ω ζ ω₁ ω₂ : ℝ}
    (hΩ : DiamBound G Ω) {x : ℕ → E} {lam : ℕ → ℝ} {innerSteps : ℕ → ℕ}
    (hTraj : IsArmijoTraj H G hG hDom ζ ω₁ ω₂ x lam innerSteps) (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hk : ε < |gapFun H G (x k)|) :
    (innerSteps k : ℝ) + 1 ≤
      1 + Real.log (armijoGamma H G hGLip hHLip Ω ζ ω₁ * ε) / Real.log ω₂ := by
  let γ := armijoGamma H G hGLip hHLip Ω ζ ω₁
  have hγ_pos := armijoGamma_pos hH hDom hGLip hHLip hΩ hTraj.hζ1 hTraj.hω1_pos
  have hpow : γ * ε < ω₂ ^ innerSteps k := (mul_lt_mul_of_pos_left hk hγ_pos).trans_le
    ((armijoGamma_mul_abs_gapFun_le hH hGLip hHLip hΩ hTraj k).2.trans
      (hTraj.lineSearch k).lam_le_pow)
  have hlog_lt := Real.log_lt_log (mul_pos hγ_pos hε) hpow
  rw [Real.log_pow] at hlog_lt
  linarith [(lt_div_iff_of_neg (Real.log_neg (hTraj.hω1_pos.trans hTraj.hω12)
    hTraj.hω2_lt)).2 hlog_lt]

end Complexity

end Papers.arxiv_2302_12912
