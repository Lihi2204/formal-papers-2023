module

public import Papers.arxiv_2302_02279.LocalStability

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Primal Characterizations and Stability of Global Error Bounds for Convex Functions

Global primal slope bounds outside the zero sublevel set, primal characterizations of stability
of global error bounds for globally convex continuous functions and semi-infinite convex constraint
systems in Banach spaces, asymptotic interior-boundary qualification criteria, and boundary-empty or
non-asymptotic counterexamples, formalizing Section 3.1 Part 2 of Zhou Wei, Michel Théra, and
Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds for Semi-infinite Convex
Constraint Systems in Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **Global primal slope bounds outside `sublevelZero f` and Corollary 3.3**:
  `Papers.arxiv_2302_02279.mul_infDist_le_of_frontier_bound`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_le_neg_of_frontier_bound`,
  `Papers.arxiv_2302_02279.iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus_convex`,
  `Papers.arxiv_2302_02279.iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus`.
* **Global error-bound stability under sublevel inclusion and Lipschitz perturbations**:
  `Papers.arxiv_2302_02279.exists_pos_le_globalErrorModulus_of_sublevel_subset_convex`,
  `Papers.arxiv_2302_02279.exists_pos_le_globalErrorModulus_of_sublevel_subset`,
  `Papers.arxiv_2302_02279.not_theorem34_i_or_corollary33_of_sublevelZero_empty`,
  `Papers.arxiv_2302_02279.exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt`,
  `Papers.arxiv_2302_02279.exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability_convex`,
  `Papers.arxiv_2302_02279.exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability`.
* **Exponential instability and asymptotic-failure witness**:
  `Papers.arxiv_2302_02279.remark3_2_exp_sub_one_instability_witness`.
* **Asymptotic qualification claim and global stability equivalences**:
  `Papers.arxiv_2302_02279.exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp`,
  `Papers.arxiv_2302_02279.globalStability_convex_tfae`,
  `Papers.arxiv_2302_02279.globalStability_maxConstraint_tfae`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`, Section 3.1, lines 747–1040):

* `\label{3-12}` and `\label{3.13}` (lines 782–845): `mul_infDist_le_of_frontier_bound`,
  `minUnitDirDeriv_le_neg_of_frontier_bound`.
* `\label{th3.4}` and Corollary 3.3 (lines 755–933):
  `exists_pos_le_globalErrorModulus_of_sublevel_subset_convex`,
  `exists_pos_le_globalErrorModulus_of_sublevel_subset`,
  `iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus_convex`,
  `iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus`,
  `not_theorem34_i_or_corollary33_of_sublevelZero_empty`,
  `exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt`,
  `exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability_convex`,
  `exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability`.
* `\label{re3-2}` and Remark 3.3 (lines 935–945, 1035–1040):
  `remark3_2_exp_sub_one_instability_witness`.
* `\label{3.21}` and `\label{th3.5}` (lines 952–1033):
  `exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp`,
  `globalStability_convex_tfae`, `globalStability_maxConstraint_tfae`.

## Formalization Notes

* In `arXiv:2302.02279v1` (`\label{th3.4}` item `(i)` at line 758 and Corollary 3.3 at line 928),
  the statement omits the hypothesis that the zero sublevel set is nonempty
  (`(sublevelZero f).Nonempty`). When `sublevelZero f = ∅`, `frontier (sublevelZero f) = ∅` so
  `(3-9)` holds vacuously for every `τ > 0` while `globalErrorModulus f = 0`, refuting both
  conclusions (`not_theorem34_i_or_corollary33_of_sublevelZero_empty`); restoring
  `(sublevelZero f).Nonempty` repairs both results.
* In `\label{th3.4}` `(i)` at line 762 and `\label{th3.5}` `(ii)` at line 959, `g` is written as
  `g ∈ \mathcal{C}(T \times \mathbb{X}, \mathbb{R})` in place of
  `g ∈ \mathcal{C}(\mathbb{X}, \mathbb{R})` (consistent with `S_f \subseteq S_g`,
  `\mathrm{Lip}(f - g) < \varepsilon`, and the proofs at lines 809 and 992).
* In the proof of `\label{3-12}` at lines 785–800, choosing `x_ν ∈ \mathrm{bdry}(S_f)` with
  `‖x - x_ν‖ < (1 + ν) d(x, S_f)` before letting `λ → 1⁻` does not ensure
  `d(x, S_f) - ‖λ x_ν + (1 - λ) x - x‖ > 0` (or the algebraic identity at line 799); the bound
  `\label{3-12}` itself holds as stated and is proved here by applying Ekeland's variational
  principle on `sublevelZero f` to `z ↦ dist x z`.
* In the proof of `\label{th3.5}` `(i) → (ii)` at lines 971–998, `(3.20)` gives `liminf ≥ τ`
  rather than strict `> τ`, so `\label{3.21}` holds for every `τ' ∈ (0, τ)`
  (`exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp`), which suffices to prove
  `globalStability_maxConstraint_tfae`; and in the proofs of `\label{th3.4}` `(ii)` and
  `\label{th3.5}` `(iii) → (i)` (lines 851 and 1013), the fixed `ε > 0` from `(ii)`/`(iii)` is
  accommodated by rescaling `u^*` inside the dual unit ball.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_02279

/-! ### Global primal slope bounds outside the zero sublevel set -/

section GlobalSlopeBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

private lemma mul_infDist_le_of_frontier_nonpos_step {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {s₀ x : X} (hs₀ : s₀ ∈ sublevelZero f)
    (hx : 0 < f x) {τ τ' ν : ℝ} (hτ : 0 < τ) (hτ'0 : 0 < τ') (hτ'lt : τ' < τ)
    (hν0 : 0 < ν) (hν1 : ν < 1)
    (hfront : ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|)
    (hnonpos : ∀ x₀ ∈ frontier (sublevelZero f), minUnitDirDeriv f x₀ ≤ 0) :
    τ' * ((1 - ν) / (1 + ν)) * Metric.infDist x (sublevelZero f) ≤ f x := by
  set S : Set X := sublevelZero f
  have hS_closed : IsClosed S := isClosed_sublevelZero f.continuous
  have hS_comp : CompleteSpace S := hS_closed.isComplete.completeSpace_coe
  let φ : S → ℝ := fun z ↦ dist x z.1
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_const.dist continuous_subtype_val).lowerSemicontinuous
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact dist_nonneg⟩
  obtain ⟨xν, -, hstrict⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hν0 ⟨s₀, hs₀⟩
  have hxν_ek (y : X) (hy : y ∈ S) : dist x xν.1 ≤ dist x y + ν * dist y xν.1 := by
    by_cases hyx : y = xν.1
    · rw [hyx, dist_self, mul_zero, add_zero]
    · exact (hstrict ⟨y, hy⟩ fun heq ↦ hyx (congrArg Subtype.val heq)).le
  have hx_ne : x ≠ xν.1 := fun heq ↦ by
    have hfxν : f xν.1 ≤ 0 := mem_sublevelZero_iff.1 xν.2
    linarith [heq ▸ hx]
  have hdx_pos : 0 < dist x xν.1 := dist_pos.2 hx_ne
  let u : ℝ → X := fun lam ↦ lam • xν.1 + (1 - lam) • x
  have hu_cont : Continuous u := by fun_prop
  have hu_val1 : u 1 = xν.1 := by simp [u]
  have hu_dist1 {lam : ℝ} (h0 : 0 ≤ lam) : dist x (u lam) = lam * dist x xν.1 := by
    have heq : x - u lam = lam • (x - xν.1) := by dsimp only [u]; module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg h0, ← dist_eq_norm]
  have hu_dist2 {lam : ℝ} (h1 : lam ≤ 1) : dist (u lam) xν.1 = (1 - lam) * dist x xν.1 := by
    have heq : u lam - xν.1 = (1 - lam) • (x - xν.1) := by dsimp only [u]; module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), ← dist_eq_norm]
  have hu_infDist {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
      ((1 - ν) / (1 + ν)) * (1 - lam) * dist x xν.1 ≤ Metric.infDist (u lam) S := by
    have hinf :
        ((1 - ν) * (1 - lam) * dist x xν.1) / (1 + ν) ≤ Metric.infDist (u lam) S := by
      refine (Metric.le_infDist ⟨s₀, hs₀⟩).2 fun y hy ↦ ?_
      rw [div_le_iff₀ (by linarith)]
      have htri1 : dist x y ≤ lam * dist x xν.1 + dist (u lam) y := by
        simpa [hu_dist1 h0.le] using dist_triangle x (u lam) y
      have htri2 : dist y xν.1 ≤ dist (u lam) y + (1 - lam) * dist x xν.1 := by
        simpa [hu_dist2 h1.le, dist_comm y (u lam)] using dist_triangle y (u lam) xν.1
      have hek := hxν_ek y hy
      nlinarith
    rw [show ((1 - ν) / (1 + ν)) * (1 - lam) * dist x xν.1 =
        ((1 - ν) * (1 - lam) * dist x xν.1) / (1 + ν) by ring]
    exact hinf
  have hu_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : 0 < f (u lam) := by
    have hinf_pos : 0 < Metric.infDist (u lam) S := by
      have hlhs_pos : 0 < ((1 - ν) / (1 + ν)) * (1 - lam) * dist x xν.1 := by positivity
      exact hlhs_pos.trans_le (hu_infDist h0 h1)
    rw [← notMem_sublevelZero_iff]
    intro hmem
    rw [Metric.infDist_zero_of_mem hmem] at hinf_pos
    exact hinf_pos.false
  have hxν_front : xν.1 ∈ frontier S := by
    refine ⟨subset_closure xν.2, fun hint ↦ ?_⟩
    have hmem_nhds : S ∈ 𝓝 xν.1 := mem_interior_iff_mem_nhds.1 hint
    have hten : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 xν.1) := by
      rw [← hu_val1]
      exact (hu_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    obtain ⟨lam, hlam_mem, hlam_Ioo⟩ :=
      ((hten.eventually hmem_nhds).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
    exact (hu_pos hlam_Ioo.1 hlam_Ioo.2).not_ge (mem_sublevelZero_iff.1 hlam_mem)
  have hdir_le : minUnitDirDeriv f xν.1 ≤ -τ := by
    have hle0 := hnonpos xν.1 hxν_front
    have habs := hfront xν.1 hxν_front
    rw [abs_of_nonpos hle0] at habs
    linarith
  have hmod_le : ENNReal.ofReal τ ≤ localErrorModulus f xν.1 :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg hf xν.2 (by linarith))
  have hlt_mod : ENNReal.ofReal τ' < localErrorModulus f xν.1 :=
    ((ENNReal.ofReal_lt_ofReal_iff hτ).2 hτ'lt).trans_le hmod_le
  have hev_w : ∀ᶠ w in 𝓝[{w : X | 0 < f w}] xν.1,
      ENNReal.ofReal τ' < ENNReal.ofReal (f w) / Metric.infEDist w S := by
    rw [localErrorModulus_def] at hlt_mod
    exact Filter.eventually_lt_of_lt_liminf hlt_mod
  have hten_within : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝[{w : X | 0 < f w}] xν.1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hu_val1]
      exact (hu_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with lam hlam
      exact hu_pos hlam.1 hlam.2
  obtain ⟨lam, hlam_lt, hlam_Ioo⟩ :=
    ((hten_within.eventually hev_w).and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  have hfu_pos : 0 < f (u lam) := hu_pos hlam_Ioo.1 hlam_Ioo.2
  have hed : Metric.infEDist (u lam) S = ENNReal.ofReal (Metric.infDist (u lam) S) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨s₀, hs₀⟩)]
  have hmul_enn : ENNReal.ofReal τ' * Metric.infEDist (u lam) S ≤ ENNReal.ofReal (f (u lam)) :=
    (ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.2 hfu_pos).ne')
      (Or.inr ENNReal.ofReal_ne_top)).1 hlam_lt.le
  rw [hed, ← ENNReal.ofReal_mul hτ'0.le, ENNReal.ofReal_le_ofReal_iff hfu_pos.le] at hmul_enn
  have hconv_u : f (u lam) ≤ (1 - lam) * f x := by
    have hc := hf.2 (mem_univ xν.1) (mem_univ x) hlam_Ioo.1.le (sub_nonneg.2 hlam_Ioo.2.le)
      (add_sub_cancel lam 1)
    have hfxν : f xν.1 ≤ 0 := mem_sublevelZero_iff.1 xν.2
    simp only [u, smul_eq_mul] at hc ⊢
    nlinarith
  have hprod_le :
      (1 - lam) * (τ' * ((1 - ν) / (1 + ν)) * dist x xν.1) ≤ (1 - lam) * f x := by
    calc
      (1 - lam) * (τ' * ((1 - ν) / (1 + ν)) * dist x xν.1)
          = τ' * (((1 - ν) / (1 + ν)) * (1 - lam) * dist x xν.1) := by ring
      _ ≤ τ' * Metric.infDist (u lam) S :=
        mul_le_mul_of_nonneg_left (hu_infDist hlam_Ioo.1 hlam_Ioo.2) hτ'0.le
      _ ≤ f (u lam) := hmul_enn
      _ ≤ (1 - lam) * f x := hconv_u
  have hcancel : τ' * ((1 - ν) / (1 + ν)) * dist x xν.1 ≤ f x :=
    le_of_mul_le_mul_left hprod_le (sub_pos.2 hlam_Ioo.2)
  have hinf_le_dx : Metric.infDist x S ≤ dist x xν.1 := Metric.infDist_le_dist_of_mem xν.2
  have hcoeff_nn : 0 ≤ τ' * ((1 - ν) / (1 + ν)) := by positivity
  exact (mul_le_mul_of_nonneg_left hinf_le_dx hcoeff_nn).trans hcancel

private lemma mul_infDist_le_of_frontier_nonpos {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty)
    {τ : ℝ} (hτ : 0 < τ)
    (hfront : ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|)
    (hnonpos : ∀ x₀ ∈ frontier (sublevelZero f), minUnitDirDeriv f x₀ ≤ 0)
    {x : X} (hx : 0 < f x) :
    τ * Metric.infDist x (sublevelZero f) ≤ f x := by
  set S : Set X := sublevelZero f
  obtain ⟨s₀, hs₀⟩ := hsub
  refine le_of_forall_lt fun z hz ↦ ?_
  by_cases hdist_pos : 0 < Metric.infDist x S
  · by_cases hz_pos : 0 < z
    · set b : ℝ := z / Metric.infDist x S
      have hb_lt : b < τ := (div_lt_iff₀ hdist_pos).2 hz
      let a : ℝ := (b + τ) / 2
      have ha_pos : 0 < a := by
        have hb_pos : 0 < b := div_pos hz_pos hdist_pos
        dsimp only [a]
        linarith
      have hb_lt_a : b < a := by dsimp only [a]; linarith
      have ha_lt : a < τ := by dsimp only [a]; linarith
      let τ' : ℝ := (a + τ) / 2
      have hτ'0 : 0 < τ' := by dsimp only [τ']; linarith
      have hτ'lt : τ' < τ := by dsimp only [τ']; linarith
      let ν : ℝ := min (1 / 2) ((τ' - a) / (τ' + a))
      have hτ'_sub_a : 0 < τ' - a := by dsimp only [τ']; linarith
      have hτ'_add_a : 0 < τ' + a := by dsimp only [τ']; linarith
      have hν0 : 0 < ν := lt_min (by norm_num) (div_pos hτ'_sub_a hτ'_add_a)
      have hν1 : ν < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hν_le : ν ≤ (τ' - a) / (τ' + a) := min_le_right _ _
      have ha_le_fac : a ≤ τ' * ((1 - ν) / (1 + ν)) := by
        rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
        have hmul := (le_div_iff₀ hτ'_add_a).1 hν_le
        linarith
      have h1 :=
        mul_infDist_le_of_frontier_nonpos_step hf hs₀ hx hτ hτ'0 hτ'lt hν0 hν1 hfront hnonpos
      have hz_eq : z = b * Metric.infDist x S := by
        dsimp only [b]
        field_simp [hdist_pos.ne']
      rw [hz_eq]
      have hlt_a : b * Metric.infDist x S < a * Metric.infDist x S :=
        mul_lt_mul_of_pos_right hb_lt_a hdist_pos
      have ha_le_fx : a * Metric.infDist x S ≤ f x :=
        (mul_le_mul_of_nonneg_right ha_le_fac hdist_pos.le).trans h1
      exact hlt_a.trans_le ha_le_fx
    · linarith
  · have hdist_zero : Metric.infDist x S = 0 :=
      le_antisymm (not_lt.1 hdist_pos) Metric.infDist_nonneg
    rw [hdist_zero, mul_zero] at hz
    linarith

/-- Global error-bound inequality outside `sublevelZero f` under a uniform frontier steepest-slope
bound: when `f : C(X, ℝ)` is globally convex on a nontrivial Banach space,
`(sublevelZero f).Nonempty`, and `τ ≤ |minUnitDirDeriv f x₀|` on `frontier (sublevelZero f)` for
some `τ > 0`, one has `τ * Metric.infDist x (sublevelZero f) ≤ f x` whenever `0 < f x`. -/
theorem mul_infDist_le_of_frontier_bound {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty)
    {τ : ℝ} (hτ : 0 < τ)
    (hfront : ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|)
    {x : X} (hx : 0 < f x) :
    τ * Metric.infDist x (sublevelZero f) ≤ f x := by
  by_cases hpos : ∃ x₀ ∈ frontier (sublevelZero f), 0 < minUnitDirDeriv f x₀
  · obtain ⟨x₀, hx₀, hdir_pos⟩ := hpos
    have hx₀0 : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀
    obtain ⟨hsing, -⟩ := sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hf hx₀0 hdir_pos
    have hτ_le : τ ≤ minUnitDirDeriv f x₀ := by
      have habs := hfront x₀ hx₀
      rwa [abs_of_pos hdir_pos] at habs
    have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x₀)) x
    rw [hx₀0, sub_zero] at hsec
    rw [hsing, Metric.infDist_singleton, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg (x - x₀))).trans hsec
  · push Not at hpos
    exact mul_infDist_le_of_frontier_nonpos hf hsub hτ hfront hpos hx

/-- Global steepest-slope lower bound outside `sublevelZero f` under a uniform frontier slope
bound: when `f : C(X, ℝ)` is globally convex on a nontrivial Banach space,
`(sublevelZero f).Nonempty`, and `τ ≤ |minUnitDirDeriv f x₀|` on `frontier (sublevelZero f)` for
some `τ > 0`, one has `minUnitDirDeriv f x ≤ -τ` at every `x : X` with `0 < f x`. -/
theorem minUnitDirDeriv_le_neg_of_frontier_bound {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty)
    {τ : ℝ} (hτ : 0 < τ)
    (hfront : ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|)
    {x : X} (hx : 0 < f x) :
    minUnitDirDeriv f x ≤ -τ := by
  have hbound : ∀ z : X,
      ENNReal.ofReal τ * Metric.infEDist z (sublevelZero f) ≤ ENNReal.ofReal (max (f z) 0) := by
    intro z
    rw [hasGlobalErrorBound_iff_infDist hsub hτ.le]
    by_cases hfz : 0 < f z
    · rw [max_eq_left hfz.le]
      exact mul_infDist_le_of_frontier_bound hf hsub hτ hfront hfz
    · have hz_mem : z ∈ sublevelZero f := mem_sublevelZero_iff.2 (not_lt.1 hfz)
      rw [Metric.infDist_zero_of_mem hz_mem, mul_zero]
      exact le_max_right _ _
  have hmod : ENNReal.ofReal τ ≤ globalErrorModulus f := (le_globalErrorModulus_iff hτ).2 hbound
  rw [globalErrorModulus_eq_primalGlobalSlope hf hsub, primalGlobalSlope_def] at hmod
  have hle_enn : ENNReal.ofReal τ ≤ ENNReal.ofReal (-minUnitDirDeriv f x) :=
    hmod.trans (iInf₂_le x hx)
  have hneg_pos : 0 < -minUnitDirDeriv f x :=
    neg_pos.2 (minUnitDirDeriv_lt_zero_of_pos hf (f.continuous.continuousAt (x := x)) hsub hx)
  have hreal : τ ≤ -minUnitDirDeriv f x := (ENNReal.ofReal_le_ofReal_iff hneg_pos.le).1 hle_enn
  linarith

/-- Global error-bound modulus lower bound by the frontier infimum of `|minUnitDirDeriv f x₀|` for
globally convex `f : C(X, ℝ)` with nonempty zero sublevel set on a nontrivial Banach space. -/
theorem iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus_convex {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) :
    (⨅ x₀ ∈ frontier (sublevelZero f), ENNReal.ofReal |minUnitDirDeriv f x₀|) ≤
      globalErrorModulus f := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · have hr_zero : r = 0 := NNReal.eq hr0.symm
    simp [hr_zero]
  · rw [← ENNReal.ofReal_coe_nnreal] at hr ⊢
    have hfront : ∀ x₀ ∈ frontier (sublevelZero f), (r : ℝ) ≤ |minUnitDirDeriv f x₀| := by
      intro x₀ hx₀
      have hle_enn : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal |minUnitDirDeriv f x₀| :=
        hr.le.trans (iInf₂_le x₀ hx₀)
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).1 hle_enn
    rw [globalErrorModulus_eq_primalGlobalSlope hf hsub, primalGlobalSlope_def]
    refine le_iInf fun x ↦ le_iInf fun hx ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [minUnitDirDeriv_le_neg_of_frontier_bound hf hsub hr_pos hfront hx]

/-- Global error-bound modulus lower bound by the frontier infimum of
`|minUnitDirDeriv (maxConstraint F) x₀|` for a semi-infinite convex constraint system over a
nonempty compact index space with nonempty solution set on a nontrivial Banach space. -/
theorem iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hsub : (sublevelZero (maxConstraint F)).Nonempty) :
    (⨅ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
      ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) x₀|) ≤
      globalErrorModulus (maxConstraint F) :=
  iInf_frontier_abs_minUnitDirDeriv_le_globalErrorModulus_convex (convexOn_maxConstraint hconv) hsub

end GlobalSlopeBounds

/-! ### Global error-bound stability and empty-sublevel counterexample -/

section Theorem3_4

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

private lemma ofReal_le_globalErrorModulus_of_lip_of_dirDeriv_le {f g : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {c ε τ' : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hcε : c + ε ≤ τ') (hlip : lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε)
    (hdir : ∀ x : X, 0 < g x → minUnitDirDeriv f x ≤ -τ') :
    ENNReal.ofReal c ≤ globalErrorModulus g := by
  obtain ⟨K, hK0, hKε, hKlip⟩ := (lipConst_lt_iff hε).1 hlip
  refine (ofReal_le_globalErrorModulus_of_forall_pos_ray hc fun x hgx μ' _ hμ'c ↦ ?_).2
  have hlt_dir : minUnitDirDeriv f x < -(μ' + K) := by
    linarith [hdir x hgx]
  rw [minUnitDirDeriv_def] at hlt_dir
  obtain ⟨_, ⟨h, hh, rfl⟩, hh_lt⟩ := exists_lt_of_csInf_lt (nonempty_unitSphere.image _) hlt_dir
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g (x + t • h) - g x ≤ -μ' * t := by
    filter_upwards [(tendsto_rightDirDeriv hf x h).eventually (Iio_mem_nhds hh_lt),
      self_mem_nhdsWithin] with t (ht_div : (f (x + t • h) - f x) / t < -(μ' + K))
      (ht_pos : 0 < t)
    have hf_step : f (x + t • h) - f x ≤ -(μ' + K) * t := ((div_lt_iff₀ ht_pos).1 ht_div).le
    have hnorm_step : ‖(x + t • h) - x‖ = t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm, mul_one]
    have hK_step := hKlip (x + t • h) x
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, hnorm_step] at hK_step
    have hfg_bound : -(K * t) ≤ (f (x + t • h) - g (x + t • h)) - (f x - g x) := by
      linarith [(abs_le.1 hK_step).1]
    linarith
  exact hev.frequently

end Helpers

section SufficientAndCounterexample

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Sufficient condition for global error-bound stability of a globally convex continuous function
`f : C(X, ℝ)` with nonempty zero sublevel set: if `τ ≤ |minUnitDirDeriv f x₀|` on
`frontier (sublevelZero f)` for some `τ > 0`, then there exist `c, ε > 0` such that every
continuous perturbation `g : C(X, ℝ)` (not necessarily convex) satisfying
`sublevelZero f ⊆ sublevelZero g` and `lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε`
has `ENNReal.ofReal c ≤ globalErrorModulus g`. -/
theorem exists_pos_le_globalErrorModulus_of_sublevel_subset_convex {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty)
    (hbound : ∃ τ : ℝ, 0 < τ ∧ ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
      sublevelZero f ⊆ sublevelZero g →
        lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g := by
  obtain ⟨τ, hτ, hfront⟩ := hbound
  refine ⟨τ / 2, half_pos hτ, τ / 2, half_pos hτ, fun g hsub_g hlip ↦ ?_⟩
  refine ofReal_le_globalErrorModulus_of_lip_of_dirDeriv_le hf (half_pos hτ) (half_pos hτ)
    (by ring_nf; rfl) hlip fun x hgx ↦ ?_
  have hfx : 0 < f x := by
    rw [← notMem_sublevelZero_iff] at hgx ⊢
    exact fun hxf ↦ hgx (hsub_g hxf)
  exact minUnitDirDeriv_le_neg_of_frontier_bound hf hsub hτ hfront hfx

/-- Semi-infinite convex system specialization of global error-bound stability under sublevel
inclusion and small Lipschitz perturbations when `sublevelZero (maxConstraint F)` is nonempty. -/
theorem exists_pos_le_globalErrorModulus_of_sublevel_subset {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hsub : (sublevelZero (maxConstraint F)).Nonempty)
    (hbound : ∃ τ : ℝ, 0 < τ ∧
      ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        τ ≤ |minUnitDirDeriv (maxConstraint F) x₀|) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
      sublevelZero (maxConstraint F) ⊆ sublevelZero g →
        lipConst ((maxConstraint F : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g :=
  exists_pos_le_globalErrorModulus_of_sublevel_subset_convex (convexOn_maxConstraint hconv)
    hsub hbound

end SufficientAndCounterexample

/-- Witness on `X = ℝ` and `T = Unit` with constant `F ≡ 1` showing that both sublevel-inclusion
global stability and the frontier-infimum error-modulus lower bound fail when
`sublevelZero (maxConstraint F) = ∅`: every slice of `F` is convex and the frontier slope
condition holds vacuously with `τ = 1`, yet `globalErrorModulus (maxConstraint F) = 0`. -/
theorem not_theorem34_i_or_corollary33_of_sublevelZero_empty :
    let F : C(Unit × ℝ, ℝ) := ContinuousMap.const (Unit × ℝ) (1 : ℝ)
    (∀ t : Unit, ConvexOn ℝ Set.univ (constraintSlice F t)) ∧
      sublevelZero (maxConstraint F) = ∅ ∧
      (∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        (1 : ℝ) ≤ |minUnitDirDeriv (maxConstraint F) x₀|) ∧
      globalErrorModulus (maxConstraint F) = 0 ∧
      ¬ (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(ℝ, ℝ),
        sublevelZero (maxConstraint F) ⊆ sublevelZero g →
          lipConst ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) < ENNReal.ofReal ε →
            ENNReal.ofReal c ≤ globalErrorModulus g) ∧
      ¬ ((⨅ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) x₀|) ≤
          globalErrorModulus (maxConstraint F)) := by
  intro F
  have hmax (x : ℝ) : maxConstraint F x = 1 := by
    rw [maxConstraint_apply]
    refine le_antisymm ((maxConstraintFun_le_iff F x).2 fun _ ↦ le_rfl) ?_
    simpa [F] using le_maxConstraintFun F () x
  have hconv (t : Unit) : ConvexOn ℝ Set.univ (constraintSlice F t) := by
    have heq : (constraintSlice F t : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := rfl
    rw [heq]
    exact convexOn_const (1 : ℝ) convex_univ
  have hemp : sublevelZero (maxConstraint F) = ∅ := by
    ext x
    simp [mem_sublevelZero_iff, hmax]
  have hfront : ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
      (1 : ℝ) ≤ |minUnitDirDeriv (maxConstraint F) x₀| := by
    intro x₀ hx₀
    simp [hemp] at hx₀
  have hmod : globalErrorModulus (maxConstraint F) = 0 :=
    globalErrorModulus_eq_zero_of_sublevelZero_eq_empty hemp
  have hnot34 : ¬ (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(ℝ, ℝ),
      sublevelZero (maxConstraint F) ⊆ sublevelZero g →
        lipConst ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g) := by
    rintro ⟨c, hc, ε, hε, hstab⟩
    have hzero : ((maxConstraint F : ℝ → ℝ) - (maxConstraint F : ℝ → ℝ)) = fun _ ↦ 0 := by
      ext x
      simp
    have hle := hstab (maxConstraint F) Subset.rfl (by
      rw [hzero, lipConst_zero]
      exact ENNReal.ofReal_pos.2 hε)
    rw [hmod, nonpos_iff_eq_zero] at hle
    exact (ENNReal.ofReal_pos.2 hc).ne' hle
  have hnot33 : ¬ ((⨅ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
      ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) x₀|) ≤
        globalErrorModulus (maxConstraint F)) := by
    rw [hemp, frontier_empty, hmod]
    simp
  exact ⟨hconv, hemp, hfront, hmod, hnot34, hnot33⟩

section NecessaryCondition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

omit [CompleteSpace X] in
private lemma ekeland_tilt_minUnitDirDeriv_ge {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x_k y_k : X} {α ε ε' : ℝ}
    (hα_nonpos : α ≤ 0)
    {uStar : StrongDual ℝ X} (huStar : ∀ h ∈ Metric.sphere (0 : X) 1, -ε' ≤ ε * uStar h)
    (hstrict_ek : ∀ z : X, z ≠ y_k →
      f y_k - α * ‖y_k - x_k‖ < f z - α * ‖z - x_k‖ + 2 * ε' * dist z y_k) :
    α - 3 * ε' ≤ minUnitDirDeriv (linearTiltFun f x_k uStar ε) y_k := by
  set g : C(X, ℝ) := linearTiltFun f x_k uStar ε
  have hg_conv : ConvexOn ℝ Set.univ (g : X → ℝ) := convexOn_linearTiltFun hf x_k uStar ε
  refine (le_minUnitDirDeriv_iff hg_conv (g.continuous.continuousAt (x := y_k))).2 fun h hh ↦ ?_
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  have hf_dir : α - 2 * ε' ≤ TauCeti.rightDirDeriv f y_k h := by
    refine ge_of_tendsto (tendsto_rightDirDeriv hf y_k h) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
    have hyh_ne : y_k + t • h ≠ y_k := by
      intro heq
      have hn : ‖(y_k + t • h) - y_k‖ = 0 := by simp [heq]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm, mul_one] at hn
      exact ht_pos.ne' hn
    have hlt := hstrict_ek (y_k + t • h) hyh_ne
    have hdist : dist (y_k + t • h) y_k = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm,
        mul_one]
    have hnorm_tri : ‖y_k + t • h - x_k‖ ≤ ‖y_k - x_k‖ + t := by
      have heq : y_k + t • h - x_k = (y_k - x_k) + t • h := by abel
      rw [heq]
      have htn : ‖t • h‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm, mul_one]
      linarith [norm_add_le (y_k - x_k) (t • h)]
    have hα_tri : α * t ≤ α * (‖y_k + t • h - x_k‖ - ‖y_k - x_k‖) := by
      have hneg_α : 0 ≤ -α := neg_nonneg.2 hα_nonpos
      nlinarith
    rw [hdist] at hlt
    exact (le_div_iff₀ ht_pos).2 (by linarith)
  have hu_bound : -ε' ≤ ε * uStar h := huStar h hh
  rw [show TauCeti.rightDirDeriv g y_k h = TauCeti.rightDirDeriv f y_k h + ε * uStar h from
    rightDirDeriv_linearTiltFun hf x_k uStar ε y_k h]
  linarith

/-- Linear-tilt necessity for uniform frontier slope bounds: if there exist `c, ε > 0` such that
every unit-ball continuous linear tilt `linearTiltFun f x₀ uStar ε` anchored at any boundary point
`x₀ ∈ frontier (sublevelZero f)` has global error modulus at least `ENNReal.ofReal c`, then there
exists `τ > 0` such that `τ ≤ |minUnitDirDeriv f x₀|` for all `x₀ ∈ frontier (sublevelZero f)`. -/
theorem exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    (htilt : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x₀ ∈ frontier (sublevelZero f),
        ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤ globalErrorModulus (linearTiltFun f x₀ uStar ε)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀| := by
  by_cases hpos : ∃ x₀ ∈ frontier (sublevelZero f), 0 < minUnitDirDeriv f x₀
  · obtain ⟨x₀, hx₀, hdir_pos⟩ := hpos
    have hx₀0 : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀
    obtain ⟨hsing, -⟩ := sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hf hx₀0 hdir_pos
    refine ⟨minUnitDirDeriv f x₀, hdir_pos, fun y hy ↦ ?_⟩
    have hy_mem : y ∈ sublevelZero (f : X → ℝ) := by
      have hy_cl : y ∈ closure (sublevelZero (f : X → ℝ)) := hy.1
      rwa [(isClosed_sublevelZero f.continuous).closure_eq] at hy_cl
    rw [hsing, mem_singleton_iff] at hy_mem
    subst hy_mem
    exact le_abs_self _
  · push Not at hpos
    obtain ⟨c, hc, ε, hε, hstab⟩ := htilt
    by_contra! hno
    set η : ℝ := min 1 (c / (10 * ε))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hc (by positivity))
    have hη_le_one : η ≤ 1 := min_le_left _ _
    have hη_le_div : η ≤ c / (10 * ε) := min_le_right _ _
    set ε' : ℝ := ε * η
    have hε'_pos : 0 < ε' := mul_pos hε hη_pos
    have h4ε'_lt : 4 * ε' < c := by
      have hmul := mul_le_mul_of_nonneg_left hη_le_div hε.le
      have hsimp : ε * (c / (10 * ε)) = c / 10 := by field_simp [hε.ne']
      rw [hsimp] at hmul
      dsimp only [ε']
      linarith
    obtain ⟨x_k, hx_k, hx_lt⟩ := hno (ε' / 3) (by positivity)
    have hα_nonpos : minUnitDirDeriv f x_k ≤ 0 := hpos x_k hx_k
    set α : ℝ := minUnitDirDeriv f x_k
    have hα_gt : -ε' / 3 < α := by
      rw [abs_of_nonpos hα_nonpos] at hx_lt
      linarith
    have hfx_k : f x_k = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx_k
    have hφ_nonneg (x : X) : 0 ≤ f x - α * ‖x - x_k‖ := by
      have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x_k)) x
      rw [hfx_k, sub_zero] at hsec
      linarith
    let φ : X → ℝ := fun x ↦ f x - α * ‖x - x_k‖
    have hφ_lsc : LowerSemicontinuous φ := by
      have hcont : Continuous φ :=
        f.continuous.sub (continuous_const.mul (continuous_id.sub continuous_const).norm)
      exact hcont.lowerSemicontinuous
    have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hφ_nonneg x⟩
    have hlt_half : minUnitDirDeriv f x_k < α + ε' / 2 := by
      dsimp only [α]
      linarith
    rw [minUnitDirDeriv_def] at hlt_half
    obtain ⟨_, ⟨h_k, hh_k, rfl⟩, hh_k_dir⟩ :=
      exists_lt_of_csInf_lt (nonempty_unitSphere.image _) hlt_half
    have hh_k_norm : ‖h_k‖ = 1 := by simpa using hh_k
    have hev_ray : ∃ r : ℝ, 0 < r ∧ (f (x_k + r • h_k) - f x_k) / r < α + ε' := by
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (f (x_k + r • h_k) - f x_k) / r < α + ε' ∧ 0 < r :=
        ((tendsto_rightDirDeriv hf x_k h_k).eventually (Iio_mem_nhds (by linarith))).and
          self_mem_nhdsWithin
      obtain ⟨r, hr1, hr2⟩ := hev.exists
      exact ⟨r, hr2, hr1⟩
    obtain ⟨r_k, hr_k, hsec_k⟩ := hev_ray
    set x₁ : X := x_k + r_k • h_k
    have hφx₁ : φ x₁ < ε' * r_k := by
      have hmul : f x₁ - f x_k < (α + ε') * r_k := (div_lt_iff₀ hr_k).1 hsec_k
      have hnorm_x₁ : ‖x₁ - x_k‖ = r_k := by
        rw [show x₁ - x_k = r_k • h_k by simp [x₁], norm_smul, Real.norm_of_nonneg hr_k.le,
          hh_k_norm, mul_one]
      dsimp only [φ]
      rw [hfx_k, sub_zero] at hmul
      rw [hnorm_x₁]
      linarith
    obtain ⟨y_k, hle_ek, hstrict_ek⟩ :=
      hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd (by positivity : 0 < 2 * ε') x₁
    have hdist_yx₁ : dist y_k x₁ < r_k / 2 := by
      have hmul : (2 * ε') * dist y_k x₁ < (2 * ε') * (r_k / 2) := by
        have h0 : 0 ≤ φ y_k := hφ_nonneg y_k
        linarith
      exact lt_of_mul_lt_mul_left hmul (by positivity)
    have hdist_x₁x_k : dist x₁ x_k = r_k := by
      rw [dist_eq_norm, show x₁ - x_k = r_k • h_k by simp [x₁], norm_smul,
        Real.norm_of_nonneg hr_k.le, hh_k_norm, mul_one]
    have hnorm_yk_lt : ‖y_k - x_k‖ < (3 / 2) * r_k := by
      rw [← dist_eq_norm]
      linarith [dist_triangle y_k x₁ x_k]
    obtain ⟨hStar, hhStar_norm, hhStar_eval⟩ :=
      exists_dual_vector ℝ h_k (by rw [hh_k_norm]; exact one_ne_zero)
    have hhStar_one : hStar h_k = 1 := by simpa [hh_k_norm] using hhStar_eval
    set uStar : StrongDual ℝ X := η • hStar
    have huStar_mem : uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
        hhStar_norm, mul_one]
      exact hη_le_one
    set g : C(X, ℝ) := linearTiltFun f x_k uStar ε
    have hg_conv : ConvexOn ℝ Set.univ (g : X → ℝ) := convexOn_linearTiltFun hf x_k uStar ε
    have hg_stab : ENNReal.ofReal c ≤ globalErrorModulus g := hstab x_k hx_k uStar huStar_mem
    have hgy_pos : 0 < g y_k := by
      have hdecomp : y_k - x_k = (y_k - x₁) + r_k • h_k := by dsimp only [x₁]; abel
      have heval : ε * uStar (y_k - x_k) = ε' * hStar (y_k - x₁) + ε' * r_k := by
        rw [hdecomp, smul_apply, smul_eq_mul, map_add, map_smul, smul_eq_mul, hhStar_one, mul_one]
        dsimp only [ε']
        ring
      have hbound_yx₁ : -(ε' * (r_k / 2)) < ε' * hStar (y_k - x₁) := by
        have hop : |hStar (y_k - x₁)| ≤ ‖y_k - x₁‖ := by
          simpa [Real.norm_eq_abs, hhStar_norm] using hStar.le_opNorm (y_k - x₁)
        rw [← dist_eq_norm] at hop
        have hlt_r : -(r_k / 2) < hStar (y_k - x₁) := by linarith [neg_abs_le (hStar (y_k - x₁))]
        nlinarith
      have hα_term : α * ((3 / 2) * r_k) ≤ α * ‖y_k - x_k‖ := by
        have hneg_α : 0 ≤ -α := neg_nonneg.2 hα_nonpos
        nlinarith
      have hfy_k : α * ‖y_k - x_k‖ ≤ f y_k := by linarith [hφ_nonneg y_k]
      have hlin_comb : 0 < ((3 / 2) * α + ε' / 2) * r_k := mul_pos (by linarith) hr_k
      rw [show g y_k = f y_k + ε * uStar (y_k - x_k) from linearTiltFun_apply f x_k uStar ε y_k,
        heval]
      linarith
    by_cases hdir_nonneg : 0 ≤ minUnitDirDeriv g y_k
    · have hemp_g : sublevelZero (g : X → ℝ) = ∅ := by
        ext x
        rw [mem_sublevelZero_iff]
        simp only [mem_empty_iff_false, iff_false, not_le]
        have hsec :=
          minUnitDirDeriv_mul_norm_le_sub hg_conv (g.continuous.continuousAt (x := y_k)) x
        have hmul_nn : 0 ≤ minUnitDirDeriv g y_k * ‖x - y_k‖ :=
          mul_nonneg hdir_nonneg (norm_nonneg _)
        linarith
      rw [globalErrorModulus_eq_zero_of_sublevelZero_eq_empty hemp_g, nonpos_iff_eq_zero] at hg_stab
      exact (ENNReal.ofReal_pos.2 hc).ne' hg_stab
    · have hgx_k : x_k ∈ sublevelZero (g : X → ℝ) := by
        rw [mem_sublevelZero_iff, linearTiltFun_apply, sub_self, map_zero, mul_zero, add_zero,
          hfx_k]
      rw [globalErrorModulus_eq_primalGlobalSlope hg_conv ⟨x_k, hgx_k⟩,
        primalGlobalSlope_def] at hg_stab
      have hle_y : ENNReal.ofReal c ≤ ENNReal.ofReal (-minUnitDirDeriv g y_k) :=
        hg_stab.trans (iInf₂_le y_k hgy_pos)
      have hu_bound : ∀ h ∈ Metric.sphere (0 : X) 1, -ε' ≤ ε * uStar h := by
        intro h hh
        have hh_norm : ‖h‖ = 1 := by simpa using hh
        have hop : |hStar h| ≤ 1 := by
          simpa [Real.norm_eq_abs, hhStar_norm, hh_norm] using hStar.le_opNorm h
        have heq : ε * uStar h = ε' * hStar h := by
          simp only [uStar, smul_apply, smul_eq_mul, ε']
          ring
        rw [heq]
        nlinarith [neg_abs_le (hStar h)]
      have hmin_ge : -4 * ε' ≤ minUnitDirDeriv g y_k := by
        have h1 := ekeland_tilt_minUnitDirDeriv_ge hf hα_nonpos hu_bound hstrict_ek
        change α - 3 * ε' ≤ minUnitDirDeriv g y_k at h1
        linarith
      have hreal_c : c ≤ -minUnitDirDeriv g y_k :=
        (ENNReal.ofReal_le_ofReal_iff (by linarith [not_le.1 hdir_nonneg])).1 hle_y
      linarith

omit [CompleteSpace X] [Nontrivial X] in
private lemma linearTilt_globalStability_of_lip {f : C(X, ℝ)}
    (hstab : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
      (frontier (sublevelZero f) ∩ g ⁻¹' {0}).Nonempty →
        lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x₀ ∈ frontier (sublevelZero f),
        ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤ globalErrorModulus (linearTiltFun f x₀ uStar ε) := by
  obtain ⟨c, hc, ε, hε, hper⟩ := hstab
  refine ⟨c, hc, ε / 2, half_pos hε, fun x₀ hx₀ uStar huStar ↦
    hper (linearTiltFun f x₀ uStar (ε / 2)) ?_ ?_⟩
  · refine ⟨x₀, hx₀, ?_⟩
    simp [apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀]
  · have hnorm : ‖uStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huStar
    have hlip := lipConst_linear_tilt_le (f : X → ℝ) x₀ uStar (half_pos hε).le
    have hmul : (ε / 2) * ‖uStar‖ < ε := by nlinarith
    have hco : (f : X → ℝ) - (linearTiltFun f x₀ uStar (ε / 2) : X → ℝ) =
        fun x ↦ f x - (f x + (ε / 2) * uStar (x - x₀)) := by
      ext x
      simp [linearTiltFun_apply]
    rw [hco]
    exact hlip.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 hmul)

/-- Necessary condition for global error-bound stability of a globally convex continuous function
`f : C(X, ℝ)`: if there exist `c, ε > 0` such that every continuous perturbation `g : C(X, ℝ)`
vanishing at some point of `frontier (sublevelZero f)` with
`lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε` has
`ENNReal.ofReal c ≤ globalErrorModulus g`, then `minUnitDirDeriv f` is uniformly bounded away from
`0` in absolute value on `frontier (sublevelZero f)`. -/
theorem exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability_convex {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    (hstab : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
      (frontier (sublevelZero f) ∩ g ⁻¹' {0}).Nonempty →
        lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀| :=
  exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt hf
    (linearTilt_globalStability_of_lip hstab)

/-- Semi-infinite convex system specialization of the necessary condition for global error-bound
stability. -/
theorem exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability {T : Type*} [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hstab : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
      (frontier (sublevelZero (maxConstraint F)) ∩ g ⁻¹' {0}).Nonempty →
        lipConst ((maxConstraint F : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ globalErrorModulus g) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
        τ ≤ |minUnitDirDeriv (maxConstraint F) x₀| :=
  exists_pos_forall_le_abs_minUnitDirDeriv_of_globalStability_convex (convexOn_maxConstraint hconv)
    hstab

end NecessaryCondition

end Theorem3_4

/-! ### Exponential counterexample to boundary-only stability -/

section Remark3_2And3_3

private lemma convexOn_exp_sub_one_sub_mul (ε : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp x - 1 - ε * x) := by
  have heq : (fun x : ℝ ↦ Real.exp x - 1 - ε * x) =
      (fun x : ℝ ↦ Real.exp x) +
        ((fun _ : ℝ ↦ (-1 : ℝ)) + fun x : ℝ ↦ ((-ε • LinearMap.id : ℝ →ₗ[ℝ] ℝ) x)) := by
    ext x
    simp only [Pi.add_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul]
    ring
  rw [heq]
  exact convexOn_exp.add
    ((convexOn_const (-1 : ℝ) convex_univ).add
      ((-ε • LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ))

private lemma minUnitDirDeriv_exp_sub_one_sub_mul (ε x₀ : ℝ) :
    minUnitDirDeriv (fun x : ℝ ↦ Real.exp x - 1 - ε * x) x₀ = -|Real.exp x₀ - ε| := by
  have hconv := convexOn_exp_sub_one_sub_mul ε
  have hdir (h : ℝ) :
      TauCeti.rightDirDeriv (fun x : ℝ ↦ Real.exp x - 1 - ε * x) x₀ h =
        h * (Real.exp x₀ - ε) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t * h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add x₀
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (x₀ + t * h) - 1) (h * Real.exp x₀) 0 := by
      simpa [mul_comm] using ((Real.hasDerivAt_exp (x₀ + 0 * h)).comp 0 hlin).sub_const (1 : ℝ)
    have hsub : HasDerivAt (fun t : ℝ ↦ Real.exp (x₀ + t * h) - 1 - ε * (x₀ + t * h))
        (h * Real.exp x₀ - ε * h) 0 := by
      convert hexp.sub (hlin.const_mul ε) using 1
    have ht1 : Tendsto
        (fun t : ℝ ↦ (Real.exp (x₀ + t • h) - 1 - ε * (x₀ + t • h) -
          (Real.exp x₀ - 1 - ε * x₀)) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (TauCeti.rightDirDeriv (fun x : ℝ ↦ Real.exp x - 1 - ε * x) x₀ h)) :=
      tendsto_rightDirDeriv hconv x₀ h
    have ht2 : Tendsto
        (fun t : ℝ ↦ (Real.exp (x₀ + t • h) - 1 - ε * (x₀ + t • h) -
          (Real.exp x₀ - 1 - ε * x₀)) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 (h * (Real.exp x₀ - ε))) := by
      have hsub' : HasDerivAt (fun t : ℝ ↦ Real.exp (x₀ + t * h) - 1 - ε * (x₀ + t * h))
          (h * (Real.exp x₀ - ε)) 0 := by
        convert hsub using 1
        ring
      refine (hsub'.tendsto_slope_zero_right).congr' (Eventually.of_forall fun t ↦ ?_)
      simp [smul_eq_mul, inv_mul_eq_div]
    exact tendsto_nhds_unique ht1 ht2
  have hsph : Metric.sphere (0 : ℝ) 1 = {(-1 : ℝ), 1} := by
    ext h
    simp [abs_eq zero_le_one, or_comm]
  rw [minUnitDirDeriv_def, hsph, image_pair, hdir, hdir, neg_one_mul, one_mul, csInf_pair]
  rcases le_total (Real.exp x₀ - ε) 0 with hle | hge
  · rw [abs_of_nonpos hle, neg_neg, min_eq_right (by linarith)]
  · rw [abs_of_nonneg hge, min_eq_left (by linarith)]

/-- Counterexample on `X = ℝ` and `T = Unit` with `F(t, x) = exp x - 1`: the boundary steepest
slope condition holds at `frontier (sublevelZero (maxConstraint F)) = {0}` with value `1`, yet
linear perturbations `g x = exp x - 1 - ε * x` (`ε > 0`) vanish at `0`, have Lipschitz distance at
most `ε`, and satisfy `globalErrorModulus g ≤ ENNReal.ofReal ε`, while the interior sequence
`z k = -(k + 1)` violates the asymptotic slope qualification. -/
theorem remark3_2_exp_sub_one_instability_witness :
    let F : C(Unit × ℝ, ℝ) := ⟨fun p ↦ Real.exp p.2 - 1, by fun_prop⟩
    (∀ t : Unit, ConvexOn ℝ Set.univ (constraintSlice F t)) ∧
      sublevelZero (maxConstraint F) = Set.Iic 0 ∧
      frontier (sublevelZero (maxConstraint F)) = {0} ∧
      |minUnitDirDeriv (maxConstraint F) 0| = 1 ∧
      (∀ ε : ℝ, 0 < ε →
        let g : C(ℝ, ℝ) := ⟨fun x ↦ Real.exp x - 1 - ε * x, by fun_prop⟩
        (0 : ℝ) ∈ frontier (sublevelZero (maxConstraint F)) ∩ g ⁻¹' {0} ∧
          lipConst ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) ≤ ENNReal.ofReal ε ∧
          globalErrorModulus g ≤ ENNReal.ofReal ε ∧
          globalErrorModulus g ≤ ENNReal.ofReal (2 * ε)) ∧
      (let z : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1)
       let x : ℕ → ℝ := fun _ ↦ 0
       (∀ k : ℕ, z k ∈ interior (sublevelZero (maxConstraint F)) ∧
          x k ∈ frontier (sublevelZero (maxConstraint F))) ∧
        Tendsto (fun k ↦ (maxConstraint F (z k) - maxConstraint F (x k)) / ‖z k - x k‖)
          atTop (𝓝 0) ∧
        Tendsto (fun k ↦ |minUnitDirDeriv (maxConstraint F) (z k)|) atTop (𝓝 0)) := by
  intro F
  have hmax (x : ℝ) : maxConstraint F x = Real.exp x - 1 := by
    rw [maxConstraint_apply]
    refine le_antisymm ((maxConstraintFun_le_iff F x).2 fun _ ↦ le_rfl) ?_
    simpa [F] using le_maxConstraintFun F () x
  have hmax_fun : (maxConstraint F : ℝ → ℝ) = fun x ↦ Real.exp x - 1 := funext hmax
  have hmax_sub : (maxConstraint F : ℝ → ℝ) = fun x ↦ Real.exp x - 1 - 0 * x := by
    ext x
    simp [hmax]
  have hconv (t : Unit) : ConvexOn ℝ Set.univ (constraintSlice F t) := by
    have hfun : (constraintSlice F t : ℝ → ℝ) = fun x ↦ Real.exp x - 1 - 0 * x := by
      ext x
      simp [constraintSlice_apply, F]
    rw [hfun]
    exact convexOn_exp_sub_one_sub_mul 0
  have hsub : sublevelZero (maxConstraint F) = Set.Iic 0 := by
    ext x
    simp [mem_sublevelZero_iff, hmax, Real.exp_le_one_iff]
  have hfront : frontier (sublevelZero (maxConstraint F)) = {0} := by
    rw [hsub, frontier_Iic]
  have hmin0 : |minUnitDirDeriv (maxConstraint F) 0| = 1 := by
    rw [hmax_sub, minUnitDirDeriv_exp_sub_one_sub_mul, Real.exp_zero, sub_zero, abs_neg, abs_abs,
      abs_one]
  refine ⟨hconv, hsub, hfront, hmin0, fun ε hε ↦ ?_, ?_⟩
  · intro g
    have hg0 : (0 : ℝ) ∈ frontier (sublevelZero (maxConstraint F)) ∩ g ⁻¹' {0} := by
      simp [hfront, g]
    have hlip : lipConst ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) ≤ ENNReal.ofReal ε := by
      refine (lipConst_le_iff hε.le).2 fun u v ↦ ?_
      have hdiff : ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) u -
          ((maxConstraint F : ℝ → ℝ) - (g : ℝ → ℝ)) v = ε * (u - v) := by
        simp only [Pi.sub_apply, hmax]
        change (Real.exp u - 1 - (Real.exp u - 1 - ε * u)) -
          (Real.exp v - 1 - (Real.exp v - 1 - ε * v)) = ε * (u - v)
        ring
      rw [hdiff, norm_mul, Real.norm_eq_abs, abs_of_pos hε]
    have hg_fun : (g : ℝ → ℝ) = fun x ↦ Real.exp x - 1 - ε * x := rfl
    have hg_conv : ConvexOn ℝ Set.univ (g : ℝ → ℝ) := by
      rw [hg_fun]
      exact convexOn_exp_sub_one_sub_mul ε
    have hg_sub : (sublevelZero (g : ℝ → ℝ)).Nonempty := ⟨0, by simp [mem_sublevelZero_iff, g]⟩
    have hatbot : ∃ x₀ : ℝ, x₀ < -(2 / ε) ∧ Real.exp x₀ < ε := by
      have h1 : ∀ᶠ x : ℝ in atBot, x < -(2 / ε) := eventually_lt_atBot _
      have h2 : ∀ᶠ x : ℝ in atBot, Real.exp x < ε :=
        Real.tendsto_exp_atBot.eventually (Iio_mem_nhds hε)
      exact (h1.and h2).exists
    obtain ⟨x₀, hx₀_lt, hexp_lt⟩ := hatbot
    have hgx₀_pos : 0 < g x₀ := by
      have hneg_mul : 2 < -ε * x₀ := by
        have := mul_lt_mul_of_neg_left hx₀_lt (neg_lt_zero.2 hε)
        have hcalc : (-ε) * (-(2 / ε)) = 2 := by field_simp [hε.ne']
        linarith
      have hexp_pos : 0 < Real.exp x₀ := Real.exp_pos x₀
      change 0 < Real.exp x₀ - 1 - ε * x₀
      linarith
    have hg_min : minUnitDirDeriv (g : ℝ → ℝ) x₀ = Real.exp x₀ - ε := by
      rw [hg_fun, minUnitDirDeriv_exp_sub_one_sub_mul, abs_of_neg (by linarith), neg_neg]
    have hmod_le : globalErrorModulus g ≤ ENNReal.ofReal ε := by
      rw [globalErrorModulus_eq_primalGlobalSlope hg_conv hg_sub, primalGlobalSlope_def]
      refine (iInf₂_le x₀ hgx₀_pos).trans ?_
      rw [hg_min]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos x₀])
    exact ⟨hg0, hlip, hmod_le, hmod_le.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  · intro z x
    refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hsub, interior_Iic, mem_Iio]
      dsimp only [z]
      linarith
    · rw [hfront, mem_singleton_iff]
    · have hfn : (fun k : ℕ ↦ (maxConstraint F (z k) - maxConstraint F (x k)) / ‖z k - x k‖) =
          fun k : ℕ ↦ (Real.exp (-((k : ℝ) + 1)) - 1) / ((k : ℝ) + 1) := by
        ext k
        simp only [hmax, z, x, Real.exp_zero, sub_self, sub_zero, Real.norm_eq_abs, abs_neg]
        rw [abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      rw [hfn]
      have hexp_lim : Tendsto (fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hinv_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using (hexp_lim.sub tendsto_const_nhds).mul hinv_lim
    · have hfn : (fun k : ℕ ↦ |minUnitDirDeriv (maxConstraint F) (z k)|) =
          fun k : ℕ ↦ Real.exp (-((k : ℝ) + 1)) := by
        ext k
        rw [hmax_sub, minUnitDirDeriv_exp_sub_one_sub_mul, sub_zero, abs_neg, abs_abs,
          abs_of_pos (Real.exp_pos _)]
      rw [hfn]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

end Remark3_2And3_3

/-! ### Asymptotic interior-boundary qualification and global stability equivalences -/

section Theorem3_5

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Asymptotic interior-boundary slope propagation: if `f : C(X, ℝ)` is globally convex,
`minUnitDirDeriv f xBar ≤ -τ` (`0 < τ`) on `frontier (sublevelZero f)`, and every interior-boundary
pair `(z k, x k)` with vanishing normalized difference `(f (z k) - f (x k)) / ‖z k - x k‖ → 0`
has `ENNReal.ofReal τ ≤ liminf_k ENNReal.ofReal |minUnitDirDeriv f (z k)|`, then for any
`τ' ∈ Set.Ioo 0 τ` there exists `ε₀ ∈ Set.Ioc 0 τ'` such that `minUnitDirDeriv f z₀ ≤ -τ'`
whenever `-ε₀ * ‖z₀ - x₀‖ ≤ f z₀` for some `x₀ ∈ frontier (sublevelZero f)`. -/
theorem exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : τ' ∈ Set.Ioo 0 τ)
    (hfront : ∀ xBar ∈ frontier (sublevelZero f), minUnitDirDeriv f xBar ≤ -τ)
    (hasymp : ∀ (z x : ℕ → X),
      (∀ k : ℕ, z k ∈ interior (sublevelZero f) ∧ x k ∈ frontier (sublevelZero f)) →
      Tendsto (fun k ↦ (f (z k) - f (x k)) / ‖z k - x k‖) atTop (𝓝 0) →
      ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦ ENNReal.ofReal |minUnitDirDeriv f (z k)|) atTop) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ τ' ∧
      ∀ x₀ ∈ frontier (sublevelZero f), ∀ z₀ : X,
        -ε₀ * ‖z₀ - x₀‖ ≤ f z₀ → minUnitDirDeriv f z₀ ≤ -τ' := by
  by_cases hne_front : (frontier (sublevelZero (f : X → ℝ))).Nonempty
  · have hsub : (sublevelZero (f : X → ℝ)).Nonempty := by
      obtain ⟨xBar, hxBar⟩ := hne_front
      have hxBar_cl : xBar ∈ closure (sublevelZero (f : X → ℝ)) := hxBar.1
      rw [(isClosed_sublevelZero f.continuous).closure_eq] at hxBar_cl
      exact ⟨xBar, hxBar_cl⟩
    have hfront_abs : ∀ xBar ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f xBar| := by
      intro xBar hxBar
      have hle := hfront xBar hxBar
      rw [abs_of_nonpos (hle.trans (neg_nonpos.2 hτ.le))]
      linarith
    have hstep1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧
        ∀ x₀ ∈ frontier (sublevelZero f), ∀ z₀ : X,
          -ε₁ * ‖z₀ - x₀‖ ≤ f z₀ → τ' ≤ |minUnitDirDeriv f z₀| := by
      by_contra! hno
      choose x hx_front z hfz hmin_lt using fun k : ℕ ↦ hno (((k : ℝ) + 1)⁻¹) (by positivity)
      have hzk_int (k : ℕ) : z k ∈ interior (sublevelZero f) := by
        have hfz_nonpos : f (z k) ≤ 0 := by
          by_contra! hpos
          have hle := minUnitDirDeriv_le_neg_of_frontier_bound hf hsub hτ hfront_abs hpos
          have habs : τ ≤ |minUnitDirDeriv f (z k)| := by
            rw [abs_of_nonpos (hle.trans (neg_nonpos.2 hτ.le))]
            linarith
          linarith [hmin_lt k, hτ'.2]
        have hzk_not_front : z k ∉ frontier (sublevelZero f) := by
          intro hzf
          have habs : τ ≤ |minUnitDirDeriv f (z k)| := hfront_abs (z k) hzf
          linarith [hmin_lt k, hτ'.2]
        have hzk_cl : z k ∈ closure (sublevelZero (f : X → ℝ)) :=
          subset_closure (mem_sublevelZero_iff.2 hfz_nonpos)
        by_contra hnot_int
        exact hzk_not_front ⟨hzk_cl, hnot_int⟩
      have hlim0 : Tendsto (fun k ↦ (f (z k) - f (x k)) / ‖z k - x k‖) atTop (𝓝 0) := by
        have hlo_lim : Tendsto (fun k : ℕ ↦ -(((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
          (fun k ↦ ?_) (fun k ↦ ?_)
        · have hx_ne : z k ≠ x k := fun heq ↦ (hx_front k).2 (heq ▸ hzk_int k)
          have hnorm_pos : 0 < ‖z k - x k‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
          have hfx_zero : f (x k) = 0 :=
            apply_eq_zero_of_mem_frontier_sublevelZero f.continuous (hx_front k)
          rw [hfx_zero, sub_zero, le_div_iff₀ hnorm_pos]
          linarith [hfz k]
        · have hx_ne : z k ≠ x k := fun heq ↦ (hx_front k).2 (heq ▸ hzk_int k)
          have hnorm_pos : 0 < ‖z k - x k‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
          have hfx_zero : f (x k) = 0 :=
            apply_eq_zero_of_mem_frontier_sublevelZero f.continuous (hx_front k)
          have hfz_nonpos : f (z k) ≤ 0 := mem_sublevelZero_iff.1 (interior_subset (hzk_int k))
          rw [hfx_zero, sub_zero]
          exact div_nonpos_of_nonpos_of_nonneg hfz_nonpos hnorm_pos.le
      have hlim_ge := hasymp z x (fun k ↦ ⟨hzk_int k, hx_front k⟩) hlim0
      have hlim_le : Filter.liminf (fun k ↦ ENNReal.ofReal |minUnitDirDeriv f (z k)|) atTop ≤
          ENNReal.ofReal τ' :=
        Filter.liminf_le_of_frequently_le'
          (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal (hmin_lt k).le).frequently
      have hτ_le_τ' : τ ≤ τ' := (ENNReal.ofReal_le_ofReal_iff hτ'.1.le).1 (hlim_ge.trans hlim_le)
      linarith [hτ'.2]
    obtain ⟨ε₁, hε₁, hstep_bound⟩ := hstep1
    set ε₀ : ℝ := min ε₁ (τ' / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε₁ (half_pos hτ'.1)
    have hε₀_lt : ε₀ < τ' := (min_le_right _ _).trans_lt (half_lt_self hτ'.1)
    refine ⟨ε₀, hε₀_pos, hε₀_lt.le, fun x₀ hx₀ z₀ hfz₀ ↦ ?_⟩
    have hfz_ε₁ : -ε₁ * ‖z₀ - x₀‖ ≤ f z₀ := by
      have hle : ε₀ ≤ ε₁ := min_le_left _ _
      nlinarith [norm_nonneg (z₀ - x₀)]
    have habs : τ' ≤ |minUnitDirDeriv f z₀| := hstep_bound x₀ hx₀ z₀ hfz_ε₁
    have hneg : minUnitDirDeriv f z₀ < 0 := by
      by_contra! hnonneg
      have hge_τ' : τ' ≤ minUnitDirDeriv f z₀ := by
        rwa [abs_of_nonneg hnonneg] at habs
      by_cases hzx : z₀ = x₀
      · rw [hzx] at hge_τ'
        linarith [hfront x₀ hx₀, hτ'.1]
      · have hnorm_pos : 0 < ‖x₀ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
        have hfx₀ : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀
        have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := z₀)) x₀
        rw [hfx₀, zero_sub] at hsec
        have hnorm_symm : ‖z₀ - x₀‖ = ‖x₀ - z₀‖ := norm_sub_rev z₀ x₀
        have hmul_le : τ' * ‖x₀ - z₀‖ ≤ ε₀ * ‖x₀ - z₀‖ := by nlinarith
        have hτ'_le_ε₀ : τ' ≤ ε₀ := le_of_mul_le_mul_right hmul_le hnorm_pos
        linarith
    rw [abs_of_neg hneg] at habs
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne_front
    refine ⟨τ' / 2, half_pos hτ'.1, (half_lt_self hτ'.1).le, fun x₀ hx₀ ↦ ?_⟩
    simp [hne_front] at hx₀

private lemma asymp_of_linearTilt_globalStability {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    (htilt : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x₀ ∈ frontier (sublevelZero f),
        ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
          ENNReal.ofReal c ≤ globalErrorModulus (linearTiltFun f x₀ uStar ε)) :
    ∃ τ : ℝ, 0 < τ ∧
      (∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|) ∧
      ∀ (z x : ℕ → X),
        (∀ k : ℕ, z k ∈ interior (sublevelZero f) ∧ x k ∈ frontier (sublevelZero f)) →
        Tendsto (fun k ↦ (f (z k) - f (x k)) / ‖z k - x k‖) atTop (𝓝 0) →
        ENNReal.ofReal τ ≤
          Filter.liminf (fun k ↦ ENNReal.ofReal |minUnitDirDeriv f (z k)|) atTop := by
  obtain ⟨τ₁, hτ₁, hfront_abs⟩ :=
    exists_pos_forall_le_abs_minUnitDirDeriv_of_linearTilt hf htilt
  obtain ⟨c, hc, ε, hε, hper⟩ := htilt
  set η : ℝ := min 1 (c / (4 * ε))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hc (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_div : η ≤ c / (4 * ε) := min_le_right _ _
  set ε' : ℝ := ε * η
  have hε'_pos : 0 < ε' := mul_pos hε hη_pos
  have h2ε'_lt : (3 / 2) * ε' < c := by
    have hmul := mul_le_mul_of_nonneg_left hη_le_div hε.le
    have hsimp : ε * (c / (4 * ε)) = c / 4 := by field_simp [hε.ne']
    rw [hsimp] at hmul
    dsimp only [ε']
    linarith
  set τ : ℝ := min τ₁ (ε' / 2)
  have hτ_pos : 0 < τ := lt_min hτ₁ (half_pos hε'_pos)
  refine ⟨τ, hτ_pos, fun x₀ hx₀ ↦ (min_le_left _ _).trans (hfront_abs x₀ hx₀),
    fun z x hzx hlim ↦ ?_⟩
  by_contra! hlt_lim
  have hlt_enn : Filter.liminf (fun k ↦ ENNReal.ofReal |minUnitDirDeriv f (z k)|) atTop <
      ENNReal.ofReal τ := hlt_lim
  have hfreq_lt : ∃ᶠ k : ℕ in atTop,
      ENNReal.ofReal |minUnitDirDeriv f (z k)| < ENNReal.ofReal τ :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_enn
  have hev_gt : ∀ᶠ k : ℕ in atTop, -(ε' / 2) < (f (z k) - f (x k)) / ‖z k - x k‖ :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hk_dir_enn, hk_quo⟩ := (hfreq_lt.and_eventually hev_gt).exists
  have hk_dir : |minUnitDirDeriv f (z k)| < τ :=
    (ENNReal.ofReal_lt_ofReal_iff hτ_pos).1 hk_dir_enn
  have hk_dir_half : |minUnitDirDeriv f (z k)| < ε' / 2 :=
    hk_dir.trans_le (min_le_right _ _)
  have hzk_int : z k ∈ interior (sublevelZero (f : X → ℝ)) := (hzx k).1
  have hxk_front : x k ∈ frontier (sublevelZero (f : X → ℝ)) := (hzx k).2
  have hzk_ne : z k - x k ≠ 0 := sub_ne_zero.2 fun heq ↦ hxk_front.2 (heq ▸ hzk_int)
  have hnorm_pos : 0 < ‖z k - x k‖ := norm_pos_iff.2 hzk_ne
  have hfxk0 : f (x k) = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hxk_front
  obtain ⟨hStar, hhStar_norm, hhStar_eval⟩ := exists_dual_vector ℝ (z k - x k) hnorm_pos.ne'
  have hhStar_val : hStar (z k - x k) = ‖z k - x k‖ := by simpa using hhStar_eval
  set uStar : StrongDual ℝ X := η • hStar
  have huStar_mem : uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
      hhStar_norm, mul_one]
    exact hη_le_one
  set g : C(X, ℝ) := linearTiltFun f (x k) uStar ε
  have hg_conv : ConvexOn ℝ Set.univ (g : X → ℝ) := convexOn_linearTiltFun hf (x k) uStar ε
  have hgxk : x k ∈ sublevelZero (g : X → ℝ) := by
    rw [mem_sublevelZero_iff, linearTiltFun_apply, sub_self, map_zero, mul_zero, add_zero, hfxk0]
  have hgzk_pos : 0 < g (z k) := by
    have heval : ε * uStar (z k - x k) = ε' * ‖z k - x k‖ := by
      rw [smul_apply, smul_eq_mul, hhStar_val]
      dsimp only [ε']
      ring
    have hfz_gt : -(ε' / 2) * ‖z k - x k‖ < f (z k) := by
      have h1 := (lt_div_iff₀ hnorm_pos).1 hk_quo
      linarith
    rw [linearTiltFun_apply, heval]
    nlinarith
  have hmin_g_ge : -(3 / 2 * ε') ≤ minUnitDirDeriv g (z k) := by
    refine (le_minUnitDirDeriv_iff hg_conv (g.continuous.continuousAt (x := z k))).2
      fun h hh ↦ ?_
    have hh_norm : ‖h‖ = 1 := by simpa using hh
    have hf_ge : -(ε' / 2) ≤ TauCeti.rightDirDeriv f (z k) h := by
      have h1 : -(ε' / 2) ≤ minUnitDirDeriv f (z k) := (abs_lt.1 hk_dir_half).1.le
      exact h1.trans
        (minUnitDirDeriv_le_rightDirDeriv hf (f.continuous.continuousAt (x := z k)) hh)
    have hu_ge : -ε' ≤ ε * uStar h := by
      have hop : |hStar h| ≤ 1 := by
        simpa [Real.norm_eq_abs, hhStar_norm, hh_norm] using hStar.le_opNorm h
      have heq : ε * uStar h = ε' * hStar h := by
        simp only [uStar, smul_apply, smul_eq_mul, ε']
        ring
      rw [heq]
      nlinarith [neg_abs_le (hStar h)]
    rw [rightDirDeriv_linearTiltFun hf (x k) uStar ε (z k) h]
    linarith
  have hmod_ge : ENNReal.ofReal c ≤ globalErrorModulus g := hper (x k) hxk_front uStar huStar_mem
  rw [globalErrorModulus_eq_primalGlobalSlope hg_conv ⟨x k, hgxk⟩, primalGlobalSlope_def]
    at hmod_ge
  have hle_enn := hmod_ge.trans (iInf₂_le (z k) hgzk_pos)
  have hneg_pos : 0 < -minUnitDirDeriv g (z k) :=
    neg_pos.2 (minUnitDirDeriv_lt_zero_of_pos hg_conv (g.continuous.continuousAt (x := z k))
      ⟨x k, hgxk⟩ hgzk_pos)
  have hc_le : c ≤ -minUnitDirDeriv g (z k) :=
    (ENNReal.ofReal_le_ofReal_iff hneg_pos.le).1 hle_enn
  linarith

/-- Primal characterization of global error-bound stability for a globally convex continuous
function `f : C(X, ℝ)` on a nontrivial Banach space: the combination of a uniform frontier
steepest-slope lower bound and the asymptotic interior-boundary slope qualification is equivalent
to uniform global error-bound stability over all continuous perturbations `g : C(X, ℝ)` vanishing
at some point of `frontier (sublevelZero f)` with small global Lipschitz difference, and also
equivalent to uniform global error-bound stability over all unit-ball continuous linear tilts
anchored at points of `frontier (sublevelZero f)`. -/
theorem globalStability_convex_tfae {f : C(X, ℝ)} (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) :
    List.TFAE
      [∃ τ : ℝ, 0 < τ ∧
        (∀ x₀ ∈ frontier (sublevelZero f), τ ≤ |minUnitDirDeriv f x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (sublevelZero f) ∧ x k ∈ frontier (sublevelZero f)) →
          Tendsto (fun k ↦ (f (z k) - f (x k)) / ‖z k - x k‖) atTop (𝓝 0) →
          ENNReal.ofReal τ ≤
            Filter.liminf (fun k ↦ ENNReal.ofReal |minUnitDirDeriv f (z k)|) atTop,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
         (frontier (sublevelZero f) ∩ g ⁻¹' {0}).Nonempty →
           lipConst ((f : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
             ENNReal.ofReal c ≤ globalErrorModulus g,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ x₀ ∈ frontier (sublevelZero f),
           ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
             ENNReal.ofReal c ≤ globalErrorModulus (linearTiltFun f x₀ uStar ε)] := by
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, hfront_abs, hasymp⟩
    by_cases hpos : ∃ x₀ ∈ frontier (sublevelZero f), 0 < minUnitDirDeriv f x₀
    · obtain ⟨x₀, hx₀, hdir_pos⟩ := hpos
      have hx₀0 : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀
      obtain ⟨hsing, -⟩ :=
        sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hf hx₀0 hdir_pos
      obtain ⟨c, hc, ε, hε, hstab⟩ := exists_pos_le_globalErrorModulus_of_sublevel_subset_convex hf
        ⟨x₀, by simp [mem_sublevelZero_iff, hx₀0]⟩ ⟨τ, hτ, hfront_abs⟩
      refine ⟨c, hc, ε, hε, fun g hne hlip ↦ hstab g ?_ hlip⟩
      obtain ⟨y, hy_front, hy_g⟩ := hne
      have hy_mem : y ∈ sublevelZero (f : X → ℝ) := by
        have hy_cl : y ∈ closure (sublevelZero (f : X → ℝ)) := hy_front.1
        rwa [(isClosed_sublevelZero f.continuous).closure_eq] at hy_cl
      rw [hsing, mem_singleton_iff] at hy_mem
      subst hy_mem
      rw [hsing, Set.singleton_subset_iff, mem_sublevelZero_iff]
      exact (mem_preimage.1 hy_g : g y = 0).le
    · push Not at hpos
      have hfront_neg : ∀ x₀ ∈ frontier (sublevelZero f), minUnitDirDeriv f x₀ ≤ -τ := by
        intro x₀ hx₀
        have hle0 := hpos x₀ hx₀
        have habs := hfront_abs x₀ hx₀
        rw [abs_of_nonpos hle0] at habs
        linarith
      obtain ⟨ε₀, hε₀_pos, hε₀_le, hclaim⟩ := exists_pos_forall_minUnitDirDeriv_le_neg_of_asymp
        hf hτ ⟨half_pos hτ, half_lt_self hτ⟩ hfront_neg hasymp
      set ε : ℝ := min ε₀ (τ / 4)
      have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
      have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
      have hε_le_quarter : ε ≤ τ / 4 := min_le_right _ _
      refine ⟨τ / 4, by positivity, ε, hε_pos, fun g hne hlip ↦ ?_⟩
      obtain ⟨x₀, hx₀_front, hx₀_g⟩ := hne
      have hx₀_f0 : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀_front
      have hx₀_g0 : g x₀ = 0 := hx₀_g
      obtain ⟨K, hK0, hKε, hKlip⟩ := (lipConst_lt_iff hε_pos).1 hlip
      refine ofReal_le_globalErrorModulus_of_lip_of_dirDeriv_le hf (τ' := τ / 2)
        (by positivity : 0 < τ / 4) hε_pos (by linarith [hε_le_quarter]) hlip fun x hgx ↦ ?_
      have hdiff := hKlip x x₀
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, hx₀_f0, hx₀_g0, sub_self, sub_zero]
        at hdiff
      have hf_ge : -ε₀ * ‖x - x₀‖ ≤ f x := by
        have hneg_ge : -(K * ‖x - x₀‖) ≤ f x - g x := by linarith [(abs_le.1 hdiff).1]
        have h1 : -K * ‖x - x₀‖ ≤ f x - g x := by linarith
        nlinarith [norm_nonneg (x - x₀)]
      exact hclaim x₀ hx₀_front x hf_ge
  tfae_have 2 → 3 := fun hstab ↦ linearTilt_globalStability_of_lip hstab
  tfae_have 3 → 1 := fun htilt ↦ asymp_of_linearTilt_globalStability hf htilt
  tfae_finish

/-- Semi-infinite convex system specialization of the global error-bound stability
characterization on a nontrivial Banach space. -/
theorem globalStability_maxConstraint_tfae {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) :
    List.TFAE
      [∃ τ : ℝ, 0 < τ ∧
        (∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
          τ ≤ |minUnitDirDeriv (maxConstraint F) x₀|) ∧
        ∀ (z x : ℕ → X),
          (∀ k : ℕ, z k ∈ interior (sublevelZero (maxConstraint F)) ∧
            x k ∈ frontier (sublevelZero (maxConstraint F))) →
          Tendsto (fun k ↦ (maxConstraint F (z k) - maxConstraint F (x k)) / ‖z k - x k‖)
            atTop (𝓝 0) →
          ENNReal.ofReal τ ≤
            Filter.liminf
              (fun k ↦ ENNReal.ofReal |minUnitDirDeriv (maxConstraint F) (z k)|) atTop,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
         (frontier (sublevelZero (maxConstraint F)) ∩ g ⁻¹' {0}).Nonempty →
           lipConst ((maxConstraint F : X → ℝ) - (g : X → ℝ)) < ENNReal.ofReal ε →
             ENNReal.ofReal c ≤ globalErrorModulus g,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ x₀ ∈ frontier (sublevelZero (maxConstraint F)),
           ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
             ENNReal.ofReal c ≤
               globalErrorModulus (linearTiltFun (maxConstraint F) x₀ uStar ε)] :=
  globalStability_convex_tfae (convexOn_maxConstraint hconv)

end Theorem3_5

end Papers.arxiv_2302_02279

end

end
