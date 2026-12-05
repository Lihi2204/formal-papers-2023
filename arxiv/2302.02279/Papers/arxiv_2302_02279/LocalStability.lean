module

public import Papers.arxiv_2302_02279.Defs

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Primal Characterizations and Stability of Local Error Bounds for Convex Functions

Primal directional-derivative characterizations, Ekeland error-bound criteria, local error-bound
estimates, and local perturbation stability theory for continuous convex functions and semi-infinite
convex constraint envelopes on Banach spaces, formalizing Section 3.1 Part 1 of Zhou Wei,
Michel Théra, and Jen-Chih Yao, *Primal Characterizations of Stability of Error Bounds for
Semi-infinite Convex Constraint Systems in Banach Spaces* (`arXiv:2302.02279v1`).

## Main declarations

* **Primal-dual subdifferential distance identity**:
  `Papers.arxiv_2302_02279.minUnitDirDeriv_lt_zero_of_pos`,
  `Papers.arxiv_2302_02279.neg_minUnitDirDeriv_eq_infDist_subdifferential_of_nonpos`,
  `Papers.arxiv_2302_02279.neg_minUnitDirDeriv_eq_infDist_subdifferential_of_pos`.
* **Ekeland ray-descent error-bound helpers**:
  `Papers.arxiv_2302_02279.ofReal_le_globalErrorModulus_of_forall_pos_ray`,
  `Papers.arxiv_2302_02279.ofReal_le_localErrorModulus_of_nhds_ray`.
* **Primal and dual characterizations of global and local error bounds**:
  `Papers.arxiv_2302_02279.globalErrorModulus_eq_primalGlobalSlope`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_iff_pos_primalGlobalSlope`,
  `Papers.arxiv_2302_02279.globalErrorModulus_eq_iInf_infDist_subdifferential`,
  `Papers.arxiv_2302_02279.localErrorModulus_eq_primalLocalSlope_of_mem_sublevelZero`,
  `Papers.arxiv_2302_02279.localErrorModulus_eq_primalLocalSlope`,
  `Papers.arxiv_2302_02279.hasLocalErrorBoundAt_iff_pos_primalLocalSlope`,
  `Papers.arxiv_2302_02279.localErrorModulus_eq_liminf_infDist_subdifferential`,
  `Papers.arxiv_2302_02279.globalErrorModulus_maxConstraint_eq_primalGlobalSlope`,
  `Papers.arxiv_2302_02279.hasGlobalErrorBound_maxConstraint_iff_pos_primalGlobalSlope`,
  `Papers.arxiv_2302_02279.globalErrorModulus_maxConstraint_eq_iInf_infDist_subdifferential`,
  `Papers.arxiv_2302_02279.localErrorModulus_maxConstraint_eq_primalLocalSlope`,
  `Papers.arxiv_2302_02279.hasLocalErrorBoundAt_maxConstraint_iff_pos_primalLocalSlope`,
  `Papers.arxiv_2302_02279.localErrorModulus_maxConstraint_eq_liminf_infDist_subdifferential`.
* **Pointwise primal lower bounds on the local error-bound modulus and strict-inequality witness**:
  `Papers.arxiv_2302_02279.localErrorModulus_eq_top_of_lt_zero`,
  `Papers.arxiv_2302_02279.sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos`,
  `Papers.arxiv_2302_02279.ofReal_minUnitDirDeriv_le_localErrorModulus_of_pos`,
  `Papers.arxiv_2302_02279.ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg`,
  `Papers.arxiv_2302_02279.ofReal_abs_minUnitDirDeriv_le_localErrorModulus`,
  `Papers.arxiv_2302_02279.systemSolSet_eq_singleton_and_le_localErrorModulus_of_pos`,
  `Papers.arxiv_2302_02279.ofReal_neg_minUnitDirDeriv_maxConstraint_le_localErrorModulus_of_neg`,
  `Papers.arxiv_2302_02279.remark3_1_strict_inequality_witness`.
* **Local error-bound stability equivalences, non-convex counterexample, and quantitative
  corollaries**:
  `Papers.arxiv_2302_02279.localStability_convex_tfae`,
  `Papers.arxiv_2302_02279.localStability_maxConstraint_tfae`,
  `Papers.arxiv_2302_02279.not_localStability_unconstrained_continuous_fin2`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus_convex`,
  `Papers.arxiv_2302_02279.minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus`,
  `Papers.arxiv_2302_02279.ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus_convex`,
  `Papers.arxiv_2302_02279.ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus`,
  `Papers.arxiv_2302_02279.iInf_localErrorModulus_convex_eq_zero_of_minUnitDirDeriv_eq_zero`,
  `Papers.arxiv_2302_02279.iInf_localErrorModulus_eq_zero_of_minUnitDirDeriv_eq_zero`,
  `Papers.arxiv_2302_02279.iInf_localErrorModulus_all_eq_zero_of_minUnitDirDeriv_eq_zero`,
`Papers.arxiv_2302_02279.iInf_localErrorModulus_unconstrained_eq_zero_of_minUnitDirDeriv_eq_zero`.

## Source correspondence

Read against `stability_of_error_bound_for_SCC.tex`
(`arXiv:2302.02279v1`, Section 3.1, lines 525–745):

* `\label{3.8}` (lines 550–572): `minUnitDirDeriv_lt_zero_of_pos`,
  `neg_minUnitDirDeriv_eq_infDist_subdifferential_of_nonpos`,
  `neg_minUnitDirDeriv_eq_infDist_subdifferential_of_pos`.
* `\label{pro3.1}` and `\label{3-8a}` (lines 533–579):
  `ofReal_le_globalErrorModulus_of_forall_pos_ray`, `ofReal_le_localErrorModulus_of_nhds_ray`,
  `globalErrorModulus_eq_primalGlobalSlope`, `hasGlobalErrorBound_iff_pos_primalGlobalSlope`,
  `globalErrorModulus_eq_iInf_infDist_subdifferential`, `localErrorModulus_eq_primalLocalSlope`,
  `hasLocalErrorBoundAt_iff_pos_primalLocalSlope`,
  `localErrorModulus_eq_liminf_infDist_subdifferential`, and the `maxConstraint` specializations.
* `\label{pro3.2}` and Remark 3.1 (lines 591–614):
  `sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos`,
  `ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg`,
  `systemSolSet_eq_singleton_and_le_localErrorModulus_of_pos`,
  `ofReal_neg_minUnitDirDeriv_maxConstraint_le_localErrorModulus_of_neg`,
  `remark3_1_strict_inequality_witness`.
* `\label{th3.3}` and Corollaries 3.1–3.2 (lines 622–740):
  `localStability_convex_tfae`, `localStability_maxConstraint_tfae`,
  `not_localStability_unconstrained_continuous_fin2`,
  `minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus`,
  `ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus`,
  `iInf_localErrorModulus_eq_zero_of_minUnitDirDeriv_eq_zero`,
  `iInf_localErrorModulus_unconstrained_eq_zero_of_minUnitDirDeriv_eq_zero`.

## Formalization Notes

* In `arXiv:2302.02279v1` (`\label{th3.3}` item `(ii)` at line 626, Corollary 3.1 at line 723, and
  Corollary 3.2 item `(i)` at line 733), the perturbed function `g` is quantified over all
  `g ∈ C(X, ℝ)` with `x̄ ∈ S_g` and bounded local perturbation slope `(3.9)`, while the proof at
  lines 640–658 applies directional-derivative limits and `\label{pro3.2}` to `g`, steps that
  require convexity of `g`. On `EuclideanSpace ℝ (Fin 2)` with `T = Unit`, `F(t, x) = x 0`, and
  `x̄ = 0`, the continuous perturbation `g x = max (x 0) (min (x 1 ^ 4) (x 0 + x 1 ^ 2))` satisfies
  `g x̄ = 0` and has zero local perturbation slope at `x̄`, yet `localErrorModulus g x̄ = 0` while
  `minUnitDirDeriv (maxConstraint F) x̄ = -1 ≠ 0`
  (`not_localStability_unconstrained_continuous_fin2`). Restoring `ConvexOn ℝ Set.univ g` repairs
  `\label{th3.3}` `(ii)`, Corollary 3.1, and Corollary 3.2 `(i)`
  (`localStability_maxConstraint_tfae`,
  `minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus`,
  `ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus`), whereas Corollary 3.2 `(ii)` holds
  both over convex `g` and over all `g ∈ C(X, ℝ)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2302_02279

/-! ### Primal-dual subdifferential distance identity -/

section PrimalDualSubdiffDist

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When a globally convex function `f : X → ℝ` is continuous at `x`, has `0 < f x`, and admits a
nonempty zero sublevel set `sublevelZero f`, its minimum unit directional derivative at `x` is
strictly negative. -/
theorem minUnitDirDeriv_lt_zero_of_pos {f : X → ℝ} {x : X} (hf : ConvexOn ℝ Set.univ f)
    (hcont : ContinuousAt f x) (hsub : (sublevelZero f).Nonempty) (hx : 0 < f x) :
    minUnitDirDeriv f x < 0 := by
  obtain ⟨y, hy⟩ := hsub
  rw [mem_sublevelZero_iff] at hy
  have hyx : y ≠ x := fun h ↦ by subst h; linarith
  have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
  have hmul : minUnitDirDeriv f x * ‖y - x‖ < 0 :=
    (minUnitDirDeriv_mul_norm_le_sub hf hcont y).trans_lt (by linarith)
  exact ((mul_neg_iff.1 hmul).resolve_left fun ⟨_, hneg⟩ ↦ hnorm_pos.not_gt hneg).1

/-- Primal-dual subdifferential distance identity on a nontrivial real normed space: for globally
convex `f : X → ℝ` continuous at `x` with `minUnitDirDeriv f x ≤ 0`, `-minUnitDirDeriv f x` equals
the metric distance from `0` to the continuous-dual subdifferential of `f` at `x`. -/
theorem neg_minUnitDirDeriv_eq_infDist_subdifferential_of_nonpos [Nontrivial X] {f : X → ℝ}
    {x : X} (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x)
    (hmin : minUnitDirDeriv f x ≤ 0) :
    -minUnitDirDeriv f x =
      Metric.infDist 0
        (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (f z : EReal)) x) := by
  set S := TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (f z : EReal)) x
  set μ : ℝ := -minUnitDirDeriv f x
  have hμ : 0 ≤ μ := neg_nonneg.2 hmin
  have hS_ne : S.Nonempty := nonempty_subdifferential_of_continuousAt hf hcont
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hS_ne).2 fun ℓ hℓ ↦ ?_
    rw [dist_zero_left]
    have hle : -‖ℓ‖ ≤ minUnitDirDeriv f x := by
      refine (le_minUnitDirDeriv_iff hf hcont).2 fun h hh ↦ ?_
      have hh_norm : ‖h‖ = 1 := by simpa using hh
      have hsub := (mem_subdifferential_iff_forall_le_rightDirDeriv hf).1 hℓ h
      have hop : |ℓ h| ≤ ‖ℓ‖ := by simpa [Real.norm_eq_abs, hh_norm] using ℓ.le_opNorm h
      exact ((neg_le_neg hop).trans (neg_abs_le (ℓ h))).trans hsub
    linarith
  · set p : X → ℝ := TauCeti.rightDirDeriv f x
    set u : X → ℝ := fun h ↦ μ * ‖h‖
    have hp_eq : p = TauCeti.rightDirDerivOn f Set.univ x :=
      (funext (TauCeti.rightDirDerivOn_univ f x)).symm
    have hx_int : x ∈ interior (Set.univ : Set X) := by simp
    have hp_conv : ConvexOn ℝ Set.univ p := by
      rw [hp_eq]
      exact TauCeti.convexOn_rightDirDerivOn hf (TauCeti.radially_internal_of_mem_interior hx_int)
    have hp_cont : Continuous p := by
      rw [hp_eq]
      exact TauCeti.continuous_rightDirDerivOn hf hx_int hcont
    have hp_epi : Convex ℝ {q : X × ℝ | (p q.1 : EReal) ≤ q.2} := by
      classical
      simpa using (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := Set.univ) (u := p)).1 hp_conv
    have hu_conv : ConvexOn ℝ Set.univ u := by
      simpa only [u, smul_eq_mul] using (convexOn_univ_norm (E := X)).smul hμ
    have hu_cont : Continuous u := continuous_const.mul continuous_norm
    have hsum_nonneg (h : X) : 0 ≤ p h + u h := by
      by_cases hh0 : h = 0
      · simp [p, u, hh0]
      · have hpos : 0 < ‖h‖ := norm_pos_iff.2 hh0
        set v : X := (‖h‖⁻¹) • h
        have hv : v ∈ Metric.sphere (0 : X) 1 := by
          simp [v, norm_smul, inv_mul_cancel₀ hpos.ne']
        have hmin_v : minUnitDirDeriv f x ≤ p v := minUnitDirDeriv_le_rightDirDeriv hf hcont hv
        have hmul := mul_le_mul_of_nonneg_left hmin_v hpos.le
        have hhom : ‖h‖ * p v = p h := by
          dsimp only [p]
          rw [← TauCeti.rightDirDeriv_smul_of_nonneg f x v hpos.le, smul_smul,
            mul_inv_cancel₀ hpos.ne', one_smul]
        dsimp only [u, μ]
        linarith
    have hzero_mem :
        (0 : StrongDual ℝ X) ∈
          TauCeti.subdifferential (topDualPairing ℝ X).flip
            (fun h ↦ (p h : EReal) + (u h : EReal)) 0 := by
      rw [TauCeti.mem_subdifferential_iff]
      have hp0 : p 0 = 0 := TauCeti.rightDirDeriv_zero_right f x
      have hu0 : u 0 = 0 := by simp [u]
      refine ⟨by simp [hp0, hu0], by simp [hp0, hu0], fun h ↦ ?_⟩
      simp only [hp0, hu0, EReal.coe_zero, add_zero, sub_zero, map_zero, ← EReal.coe_add]
      exact EReal.coe_nonneg.2 (hsum_nonneg h)
    rw [TauCeti.subdifferential_add_coe_of_continuousAt hp_epi
      (fun z ↦ EReal.coe_ne_bot (p z)) (EReal.coe_ne_top (p 0)) hu_conv hu_cont.continuousAt 0]
      at hzero_mem
    obtain ⟨ℓ, hℓp, m, hmu, hℓm⟩ := Set.mem_add.1 hzero_mem
    have hm_eq : m = -ℓ := eq_neg_of_add_eq_zero_right hℓm
    subst hm_eq
    have hℓS : ℓ ∈ S := by
      refine (mem_subdifferential_iff_forall_le_rightDirDeriv hf).2 fun h ↦ ?_
      have h1 := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ X).flip p).1 hℓp h
      have hp0 : p 0 = 0 := TauCeti.rightDirDeriv_zero_right f x
      simpa [p, hp0] using h1
    have hℓ_norm : ‖ℓ‖ ≤ μ := by
      refine ContinuousLinearMap.opNorm_le_bound ℓ hμ fun h ↦ ?_
      have h1 := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ X).flip u).1 hmu h
      have h2 := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ X).flip u).1 hmu (-h)
      change u 0 + (-ℓ) (h - 0) ≤ u h at h1
      change u 0 + (-ℓ) (-h - 0) ≤ u (-h) at h2
      simp only [u, norm_zero, mul_zero, zero_add, sub_zero, neg_apply, map_neg, neg_neg,
        norm_neg] at h1 h2
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith, h2⟩
    exact (Metric.infDist_le_dist_of_mem hℓS).trans (by rwa [dist_zero_left])

/-- At any point `x` with `0 < f x` where `f` is globally convex, continuous at `x`, and has
nonempty `sublevelZero f`, `-minUnitDirDeriv f x` equals the distance from `0` to the
subdifferential of `f` at `x`. -/
theorem neg_minUnitDirDeriv_eq_infDist_subdifferential_of_pos [Nontrivial X] {f : X → ℝ} {x : X}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) (hsub : (sublevelZero f).Nonempty)
    (hx : 0 < f x) :
    -minUnitDirDeriv f x =
      Metric.infDist 0
        (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (f z : EReal)) x) :=
  neg_minUnitDirDeriv_eq_infDist_subdifferential_of_nonpos hf hcont
    (minUnitDirDeriv_lt_zero_of_pos hf hcont hsub hx).le

end PrimalDualSubdiffDist

/-! ### Ekeland ray-descent error-bound helpers -/

section EkelandSlopeHelpers

private lemma not_pos_at_ekeland_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : C(X, ℝ)} {y : X} {μ' : ℝ}
    (hstrict : ∀ z : X, z ≠ y → max (g y) 0 < max (g z) 0 + μ' * dist z y)
    (hgy : 0 < g y)
    (hray : ∃ h ∈ Metric.sphere (0 : X) 1,
      ∃ᶠ t : ℝ in 𝓝[>] 0, g (y + t • h) - g y ≤ -μ' * t) : False := by
  obtain ⟨h, hh, hfreq⟩ := hray
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  have hcont_ray : ContinuousAt (fun t : ℝ ↦ g (y + t • h)) 0 := by
    have hcont : Continuous (fun t : ℝ ↦ g (y + t • h)) := by fun_prop
    exact hcont.continuousAt
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 < g (y + t • h) := by
    have hg_pos : ∀ᶠ t : ℝ in 𝓝 0, 0 < g (y + t • h) :=
      hcont_ray.eventually (Ioi_mem_nhds (by simpa using hgy))
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hg_pos)
  obtain ⟨t, ht_le, ht_pos, hgt_pos⟩ := (hfreq.and_eventually hev_pos).exists
  have hzy : y + t • h ≠ y := by
    intro heq
    have hnorm : ‖(y + t • h) - y‖ = 0 := by simp [heq]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm, mul_one] at hnorm
    exact ht_pos.ne' hnorm
  have hlt := hstrict (y + t • h) hzy
  have hdist : dist (y + t • h) y = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm,
      mul_one]
  rw [max_eq_left hgy.le, max_eq_left hgt_pos.le, hdist] at hlt
  linarith

private lemma ofReal_le_of_forall_pos_lt {b : ℝ≥0∞} {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ μ' : ℝ, 0 < μ' → μ' < μ → ENNReal.ofReal μ' ≤ b) :
    ENNReal.ofReal μ ≤ b := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · have hr_zero : r = 0 := NNReal.eq hr0.symm
    simp [hr_zero]
  · rw [← ENNReal.ofReal_coe_nnreal] at hr ⊢
    exact h r hr_pos ((ENNReal.ofReal_lt_ofReal_iff hμ).1 hr)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Global Ekeland ray-descent criterion for continuous functions on a Banach space: if `0 < μ`
and at every `x` with `0 < g x` and every `0 < μ' < μ` there exists a unit direction `h` along
which `g (x + t • h) - g x ≤ -μ' * t` holds frequently as `t → 0⁺`, then `sublevelZero g` is
nonempty and `ENNReal.ofReal μ ≤ globalErrorModulus g`. -/
theorem ofReal_le_globalErrorModulus_of_forall_pos_ray {g : C(X, ℝ)} {μ : ℝ} (hμ : 0 < μ)
    (hray : ∀ x : X, 0 < g x → ∀ μ' : ℝ, 0 < μ' → μ' < μ →
      ∃ h ∈ Metric.sphere (0 : X) 1,
        ∃ᶠ t : ℝ in 𝓝[>] 0, g (x + t • h) - g x ≤ -μ' * t) :
    (sublevelZero g).Nonempty ∧ ENNReal.ofReal μ ≤ globalErrorModulus g := by
  set ψ : X → ℝ := fun z ↦ max (g z) 0
  have hψ_lsc : LowerSemicontinuous ψ := (g.continuous.max continuous_const).lowerSemicontinuous
  have hψ_bdd : BddBelow (range ψ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩
  have hstep {μ' : ℝ} (hμ'0 : 0 < μ') (hμ'μ : μ' < μ) (x : X) :
      ∃ y ∈ sublevelZero g, μ' * dist y x ≤ max (g x) 0 := by
    obtain ⟨y, hle, hstrict⟩ := hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hμ'0 x
    have hy_mem : y ∈ sublevelZero g := by
      rw [mem_sublevelZero_iff]
      by_contra! hgy
      exact not_pos_at_ekeland_point hstrict hgy (hray y hgy μ' hμ'0 hμ'μ)
    have hψy : ψ y = 0 := max_eq_right (mem_sublevelZero_iff.1 hy_mem)
    exact ⟨y, hy_mem, by simpa only [ψ, hψy, zero_add] using hle⟩
  have hne : (sublevelZero g).Nonempty := by
    obtain ⟨y, hy, -⟩ := hstep (half_pos hμ) (half_lt_self hμ) 0
    exact ⟨y, hy⟩
  refine ⟨hne, ofReal_le_of_forall_pos_lt hμ fun μ' hμ'0 hμ'μ ↦ ?_⟩
  refine (le_globalErrorModulus_iff hμ'0).2 fun x ↦ ?_
  obtain ⟨y, hy, hbound⟩ := hstep hμ'0 hμ'μ x
  calc
    ENNReal.ofReal μ' * Metric.infEDist x (sublevelZero g)
        ≤ ENNReal.ofReal μ' * edist x y := by gcongr; exact Metric.infEDist_le_edist_of_mem hy
    _ = ENNReal.ofReal (μ' * dist y x) := by
          rw [edist_dist, dist_comm x y, ENNReal.ofReal_mul hμ'0.le]
    _ ≤ ENNReal.ofReal (max (g x) 0) := ENNReal.ofReal_le_ofReal hbound

/-- Local Ekeland ray-descent criterion for continuous functions on a Banach space: if
`x₀ ∈ sublevelZero g`, `0 < μ`, `0 < δ`, and at every `y ∈ Metric.ball x₀ δ` with `0 < g y` and
every `0 < μ' < μ` there exists a unit direction `h` along which `g (y + t • h) - g y ≤ -μ' * t`
holds frequently as `t → 0⁺`, then `ENNReal.ofReal μ ≤ localErrorModulus g x₀`. -/
theorem ofReal_le_localErrorModulus_of_nhds_ray {g : C(X, ℝ)} {x₀ : X}
    (hx₀ : x₀ ∈ sublevelZero g) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ)
    (hray : ∀ y ∈ Metric.ball x₀ δ, 0 < g y → ∀ μ' : ℝ, 0 < μ' → μ' < μ →
      ∃ h ∈ Metric.sphere (0 : X) 1,
        ∃ᶠ t : ℝ in 𝓝[>] 0, g (y + t • h) - g y ≤ -μ' * t) :
    ENNReal.ofReal μ ≤ localErrorModulus g x₀ := by
  set ψ : X → ℝ := fun z ↦ max (g z) 0
  have hψ_lsc : LowerSemicontinuous ψ := (g.continuous.max continuous_const).lowerSemicontinuous
  have hψ_bdd : BddBelow (range ψ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩
  have hgx₀ : g x₀ ≤ 0 := mem_sublevelZero_iff.1 hx₀
  refine ofReal_le_of_forall_pos_lt hμ fun μ' hμ'0 hμ'μ ↦ ?_
  have hcap_pos : 0 < μ' * (δ / 2) := mul_pos hμ'0 (half_pos hδ)
  have hev_lt : ∀ᶠ x in 𝓝 x₀, g x < μ' * (δ / 2) :=
    g.continuous.continuousAt.eventually (Iio_mem_nhds (hgx₀.trans_lt hcap_pos))
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ := Metric.mem_nhds_iff.1 hev_lt
  set r : ℝ := min r₁ (δ / 2)
  have hr_pos : 0 < r := lt_min hr₁_pos (half_pos hδ)
  refine ofReal_le_localErrorModulus_of_ball hμ'0 hr_pos fun x hx_ball ↦ ?_
  by_cases hgx : 0 < g x
  · obtain ⟨y, hle, hstrict⟩ := hψ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hψ_bdd hμ'0 x
    have hx_lt : g x < μ' * (δ / 2) :=
      hr₁_ball (Metric.ball_subset_ball (min_le_left _ _) hx_ball)
    have hψy_nn : 0 ≤ ψ y := le_max_right _ _
    have hψx : ψ x = g x := max_eq_left hgx.le
    have hdist_yx : dist y x < δ / 2 := by
      have hmul : μ' * dist y x < μ' * (δ / 2) := by
        calc
          μ' * dist y x ≤ ψ y + μ' * dist y x := by linarith
          _ ≤ ψ x := hle
          _ = g x := hψx
          _ < μ' * (δ / 2) := hx_lt
      exact lt_of_mul_lt_mul_left hmul hμ'0.le
    have hy_ball : y ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball] at hx_ball ⊢
      have hx_half : dist x x₀ < δ / 2 := hx_ball.trans_le (min_le_right _ _)
      linarith [dist_triangle y x x₀]
    have hy_mem : y ∈ sublevelZero g := by
      rw [mem_sublevelZero_iff]
      by_contra! hgy
      exact not_pos_at_ekeland_point hstrict hgy (hray y hy_ball hgy μ' hμ'0 hμ'μ)
    have hψy : ψ y = 0 := max_eq_right (mem_sublevelZero_iff.1 hy_mem)
    have hbound : μ' * dist y x ≤ max (g x) 0 := by simpa only [ψ, hψy, zero_add] using hle
    calc
      ENNReal.ofReal μ' * Metric.infEDist x (sublevelZero g)
          ≤ ENNReal.ofReal μ' * edist x y := by gcongr; exact Metric.infEDist_le_edist_of_mem hy_mem
      _ = ENNReal.ofReal (μ' * dist y x) := by
            rw [edist_dist, dist_comm x y, ENNReal.ofReal_mul hμ'0.le]
      _ ≤ ENNReal.ofReal (max (g x) 0) := ENNReal.ofReal_le_ofReal hbound
  · have hx_sub : x ∈ sublevelZero g := mem_sublevelZero_iff.2 (not_lt.1 hgx)
    simp [Metric.infEDist_zero_of_mem hx_sub]

end EkelandSlopeHelpers

/-! ### Primal and dual characterizations of global and local error bounds -/

section Proposition3_1

section PointwiseUpperBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma errorQuotient_le_neg_minUnitDirDeriv {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) {x : X}
    (hfx : 0 < f x) :
    ENNReal.ofReal (f x) / Metric.infEDist x (sublevelZero f) ≤
      ENNReal.ofReal (-minUnitDirDeriv f x) := by
  refine ENNReal.div_le_of_le_mul ?_
  have hlt := minUnitDirDeriv_lt_zero_of_pos hf (f.continuous.continuousAt (x := x)) hsub hfx
  have hμ_pos : 0 < -minUnitDirDeriv f x := neg_pos.2 hlt
  have hinf_le : f x / (-minUnitDirDeriv f x) ≤ Metric.infDist x (sublevelZero f) := by
    refine (Metric.le_infDist hsub).2 fun y hy ↦ ?_
    rw [mem_sublevelZero_iff] at hy
    have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x)) y
    rw [div_le_iff₀ hμ_pos, dist_comm, dist_eq_norm]
    linarith
  have hmul : f x ≤ (-minUnitDirDeriv f x) * Metric.infDist x (sublevelZero f) := by
    have h1 := (div_le_iff₀ hμ_pos).1 hinf_le
    linarith
  have hed : Metric.infEDist x (sublevelZero f) =
      ENNReal.ofReal (Metric.infDist x (sublevelZero f)) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hsub)]
  rw [hed, ← ENNReal.ofReal_mul hμ_pos.le]
  exact ENNReal.ofReal_le_ofReal hmul

private lemma globalErrorModulus_le_primalGlobalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) :
    globalErrorModulus f ≤ primalGlobalSlope f := by
  rw [globalErrorModulus_def, primalGlobalSlope_def]
  exact iInf₂_mono fun x hfx ↦ errorQuotient_le_neg_minUnitDirDeriv hf hsub hfx

private lemma localErrorModulus_le_primalLocalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ sublevelZero f) :
    localErrorModulus f x₀ ≤ primalLocalSlope f x₀ := by
  rw [localErrorModulus_def, primalLocalSlope_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with x (hfx : 0 < f x)
  exact errorQuotient_le_neg_minUnitDirDeriv hf ⟨x₀, hx₀⟩ hfx

private lemma exists_ray_of_minUnitDirDeriv_lt [Nontrivial X] {f : X → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {y : X} {μ' : ℝ} (hlt : minUnitDirDeriv f y < -μ') :
    ∃ h ∈ Metric.sphere (0 : X) 1, ∃ᶠ t : ℝ in 𝓝[>] 0, f (y + t • h) - f y ≤ -μ' * t := by
  rw [minUnitDirDeriv_def] at hlt
  obtain ⟨_, ⟨h, hh, rfl⟩, hh_lt⟩ := exists_lt_of_csInf_lt (nonempty_unitSphere.image _) hlt
  refine ⟨h, hh, ?_⟩
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, f (y + t • h) - f y ≤ -μ' * t := by
    filter_upwards [(tendsto_rightDirDeriv hf y h).eventually (Iio_mem_nhds hh_lt),
      self_mem_nhdsWithin] with t (ht_div : (f (y + t • h) - f y) / t < -μ') (ht_pos : 0 < t)
    exact ((div_lt_iff₀ ht_pos).1 ht_div).le
  exact hev.frequently

end PointwiseUpperBounds

section BanachConvex

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Primal characterization of the global error-bound modulus on a nontrivial Banach space: for a
globally convex continuous function `f : C(X, ℝ)` with nonempty `sublevelZero f`,
`globalErrorModulus f = primalGlobalSlope f`. -/
theorem globalErrorModulus_eq_primalGlobalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) :
    globalErrorModulus f = primalGlobalSlope f := by
  refine le_antisymm (globalErrorModulus_le_primalGlobalSlope hf hsub) ?_
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · have hr_zero : r = 0 := NNReal.eq hr0.symm
    simp [hr_zero]
  · rw [← ENNReal.ofReal_coe_nnreal] at hr ⊢
    refine (ofReal_le_globalErrorModulus_of_forall_pos_ray hr_pos fun x hfx μ' _ hμ'r ↦ ?_).2
    have hlt_enn : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal (-minUnitDirDeriv f x) := by
      refine hr.trans_le ?_
      rw [primalGlobalSlope_def]
      exact iInf₂_le x hfx
    have hpos_neg : 0 < -minUnitDirDeriv f x := by
      by_contra! hnonpos
      rw [ENNReal.ofReal_of_nonpos hnonpos] at hlt_enn
      exact not_lt_bot hlt_enn
    have hlt_real : (r : ℝ) < -minUnitDirDeriv f x :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_neg).1 hlt_enn
    exact exists_ray_of_minUnitDirDeriv_lt hf (by linarith)

/-- Primal characterization of global error bounds on a nontrivial Banach space: for globally
convex `f : C(X, ℝ)` with nonempty `sublevelZero f`, `HasGlobalErrorBound f` holds if and only if
`0 < primalGlobalSlope f`. -/
theorem hasGlobalErrorBound_iff_pos_primalGlobalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) :
    HasGlobalErrorBound f ↔ 0 < primalGlobalSlope f := by
  rw [hasGlobalErrorBound_iff_pos_globalErrorModulus,
    globalErrorModulus_eq_primalGlobalSlope hf hsub]

/-- Dual subdifferential distance formula for `globalErrorModulus f` on a nontrivial Banach space
when `f : C(X, ℝ)` is globally convex and `sublevelZero f` is nonempty. -/
theorem globalErrorModulus_eq_iInf_infDist_subdifferential {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hsub : (sublevelZero f).Nonempty) :
    globalErrorModulus f =
      ⨅ (x : X) (_ : 0 < f x),
        ENNReal.ofReal
          (Metric.infDist 0
            (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (f z : EReal)) x)) := by
  rw [globalErrorModulus_eq_primalGlobalSlope hf hsub, primalGlobalSlope_def]
  refine iInf_congr fun x ↦ iInf_congr fun hfx ↦ ?_
  rw [neg_minUnitDirDeriv_eq_infDist_subdifferential_of_pos hf f.continuous.continuousAt hsub hfx]

/-- Primal characterization of the local error-bound modulus at any `x₀ ∈ sublevelZero f` on a
nontrivial Banach space: for globally convex `f : C(X, ℝ)`,
`localErrorModulus f x₀ = primalLocalSlope f x₀`. -/
theorem localErrorModulus_eq_primalLocalSlope_of_mem_sublevelZero {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ sublevelZero f) :
    localErrorModulus f x₀ = primalLocalSlope f x₀ := by
  refine le_antisymm (localErrorModulus_le_primalLocalSlope hf hx₀) ?_
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr_pos
  · have hr_zero : r = 0 := NNReal.eq hr0.symm
    simp [hr_zero]
  · rw [← ENNReal.ofReal_coe_nnreal] at hr ⊢
    rw [primalLocalSlope_def, Filter.liminf_eq, lt_sSup_iff] at hr
    obtain ⟨a, ha_ev, ha_gt⟩ := hr
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 ha_ev
    refine ofReal_le_localErrorModulus_of_nhds_ray hx₀ hr_pos hδ_pos
      fun y hy_ball hfy μ' _ hμ'r ↦ ?_
    have hlt_enn : ENNReal.ofReal (r : ℝ) < ENNReal.ofReal (-minUnitDirDeriv f y) :=
      ha_gt.trans_le (hδ_sub ⟨hy_ball, hfy⟩)
    have hpos_neg : 0 < -minUnitDirDeriv f y := by
      by_contra! hnonpos
      rw [ENNReal.ofReal_of_nonpos hnonpos] at hlt_enn
      exact not_lt_bot hlt_enn
    have hlt_real : (r : ℝ) < -minUnitDirDeriv f y :=
      (ENNReal.ofReal_lt_ofReal_iff hpos_neg).1 hlt_enn
    exact exists_ray_of_minUnitDirDeriv_lt hf (by linarith)

/-- Primal characterization of the local error-bound modulus at any boundary point
`x₀ ∈ frontier (sublevelZero f)` on a nontrivial Banach space. -/
theorem localErrorModulus_eq_primalLocalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f)) :
    localErrorModulus f x₀ = primalLocalSlope f x₀ :=
  localErrorModulus_eq_primalLocalSlope_of_mem_sublevelZero hf
    (mem_sublevelZero_iff.2 (apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀).le)

/-- Primal characterization of local error bounds at `x₀ ∈ frontier (sublevelZero f)` on a
nontrivial Banach space: `HasLocalErrorBoundAt f x₀ ↔ 0 < primalLocalSlope f x₀`. -/
theorem hasLocalErrorBoundAt_iff_pos_primalLocalSlope {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f)) :
    HasLocalErrorBoundAt f x₀ ↔ 0 < primalLocalSlope f x₀ := by
  rw [hasLocalErrorBoundAt_iff_pos_localErrorModulus, localErrorModulus_eq_primalLocalSlope hf hx₀]

/-- Dual subdifferential distance formula for `localErrorModulus f x₀` at any boundary point
`x₀ ∈ frontier (sublevelZero f)` on a nontrivial Banach space. -/
theorem localErrorModulus_eq_liminf_infDist_subdifferential {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f)) :
    localErrorModulus f x₀ =
      Filter.liminf
        (fun x ↦
          ENNReal.ofReal
            (Metric.infDist 0
              (TauCeti.subdifferential (topDualPairing ℝ X).flip (fun z ↦ (f z : EReal)) x)))
        (𝓝[{x : X | 0 < f x}] x₀) := by
  have hsub : (sublevelZero (f : X → ℝ)).Nonempty :=
    ⟨x₀, mem_sublevelZero_iff.2 (apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀).le⟩
  rw [localErrorModulus_eq_primalLocalSlope hf hx₀, primalLocalSlope_def]
  refine Filter.liminf_congr ?_
  filter_upwards [self_mem_nhdsWithin] with x (hfx : 0 < f x)
  rw [neg_minUnitDirDeriv_eq_infDist_subdifferential_of_pos hf f.continuous.continuousAt hsub hfx]

end BanachConvex

section MaxConstraintProp3_1

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Primal formula `globalErrorModulus (maxConstraint F) = primalGlobalSlope (maxConstraint F)` for
a semi-infinite convex constraint system `F : C(T × X, ℝ)` with nonempty solution set. -/
theorem globalErrorModulus_maxConstraint_eq_primalGlobalSlope {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hsub : (sublevelZero (maxConstraint F)).Nonempty) :
    globalErrorModulus (maxConstraint F) = primalGlobalSlope (maxConstraint F) :=
  globalErrorModulus_eq_primalGlobalSlope (convexOn_maxConstraint hconv) hsub

/-- Primal characterization of global error bounds for `maxConstraint F`:
`HasGlobalErrorBound (maxConstraint F) ↔ 0 < primalGlobalSlope (maxConstraint F)`. -/
theorem hasGlobalErrorBound_maxConstraint_iff_pos_primalGlobalSlope {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hsub : (sublevelZero (maxConstraint F)).Nonempty) :
    HasGlobalErrorBound (maxConstraint F) ↔ 0 < primalGlobalSlope (maxConstraint F) :=
  hasGlobalErrorBound_iff_pos_primalGlobalSlope (convexOn_maxConstraint hconv) hsub

/-- Dual subdifferential distance formula for `globalErrorModulus (maxConstraint F)` when
`sublevelZero (maxConstraint F)` is nonempty. -/
theorem globalErrorModulus_maxConstraint_eq_iInf_infDist_subdifferential {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    (hsub : (sublevelZero (maxConstraint F)).Nonempty) :
    globalErrorModulus (maxConstraint F) =
      ⨅ (x : X) (_ : 0 < maxConstraint F x),
        ENNReal.ofReal
          (Metric.infDist 0
            (TauCeti.subdifferential (topDualPairing ℝ X).flip
              (fun z ↦ ((maxConstraint F z : ℝ) : EReal)) x)) :=
  globalErrorModulus_eq_iInf_infDist_subdifferential (convexOn_maxConstraint hconv) hsub

/-- Primal formula
`localErrorModulus (maxConstraint F) x₀ = primalLocalSlope (maxConstraint F) x₀` at any boundary
point `x₀ ∈ frontier (systemSolSet F)`. -/
theorem localErrorModulus_maxConstraint_eq_primalLocalSlope {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) {x₀ : X}
    (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    localErrorModulus (maxConstraint F) x₀ = primalLocalSlope (maxConstraint F) x₀ := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact localErrorModulus_eq_primalLocalSlope (convexOn_maxConstraint hconv) hx₀

/-- Primal characterization of local error bounds for `maxConstraint F` at
`x₀ ∈ frontier (systemSolSet F)`. -/
theorem hasLocalErrorBoundAt_maxConstraint_iff_pos_primalLocalSlope {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) {x₀ : X}
    (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    HasLocalErrorBoundAt (maxConstraint F) x₀ ↔ 0 < primalLocalSlope (maxConstraint F) x₀ := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact hasLocalErrorBoundAt_iff_pos_primalLocalSlope (convexOn_maxConstraint hconv) hx₀

/-- Dual subdifferential distance formula for `localErrorModulus (maxConstraint F) x₀` at
`x₀ ∈ frontier (systemSolSet F)`. -/
theorem localErrorModulus_maxConstraint_eq_liminf_infDist_subdifferential {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) {x₀ : X}
    (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    localErrorModulus (maxConstraint F) x₀ =
      Filter.liminf
        (fun x ↦
          ENNReal.ofReal
            (Metric.infDist 0
              (TauCeti.subdifferential (topDualPairing ℝ X).flip
                (fun z ↦ ((maxConstraint F z : ℝ) : EReal)) x)))
        (𝓝[{x : X | 0 < maxConstraint F x}] x₀) := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact localErrorModulus_eq_liminf_infDist_subdifferential (convexOn_maxConstraint hconv) hx₀

end MaxConstraintProp3_1

end Proposition3_1

/-! ### Pointwise primal lower bounds on local error moduli and strict-inequality witness -/

section Proposition3_2AndRemark

/-- If `f : X → ℝ` is continuous at `x₀` with `f x₀ < 0`, then `𝓝[{x | 0 < f x}] x₀ = ⊥` and
therefore `localErrorModulus f x₀ = ⊤`. -/
theorem localErrorModulus_eq_top_of_lt_zero {X : Type*} [PseudoEMetricSpace X] {f : X → ℝ}
    {x₀ : X} (hcont : ContinuousAt f x₀) (hlt : f x₀ < 0) :
    localErrorModulus f x₀ = ⊤ := by
  have hbot : 𝓝[{x : X | 0 < f x}] x₀ = ⊥ := by
    refine Filter.empty_mem_iff_bot.1 ?_
    have hmem : {x : X | f x < 0} ∈ 𝓝 x₀ := hcont.eventually (Iio_mem_nhds hlt)
    have hdisj : {x : X | f x < 0} ∩ {x : X | 0 < f x} = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 ↦ h1.not_gt h2
    exact hdisj ▸ Filter.inter_mem_inf hmem (Filter.mem_principal_self _)
  rw [localErrorModulus_def, hbot, Filter.liminf_bot]

section GeneralNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When a globally convex continuous function `f : C(X, ℝ)` satisfies `f x₀ = 0` and
`0 < minUnitDirDeriv f x₀`, its zero sublevel set reduces to the singleton `{x₀}` and
`ENNReal.ofReal (minUnitDirDeriv f x₀) ≤ localErrorModulus f x₀`. -/
theorem sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : f x₀ = 0)
    (hpos : 0 < minUnitDirDeriv f x₀) :
    sublevelZero (f : X → ℝ) = {x₀} ∧
      ENNReal.ofReal (minUnitDirDeriv f x₀) ≤ localErrorModulus f x₀ := by
  have hsing : sublevelZero (f : X → ℝ) = {x₀} := by
    ext x
    rw [mem_sublevelZero_iff, mem_singleton_iff]
    refine ⟨fun hfx ↦ ?_, fun h ↦ by simp [h, hx₀]⟩
    by_contra hx_ne
    have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
    have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x₀)) x
    have hmul_pos : 0 < minUnitDirDeriv f x₀ * ‖x - x₀‖ := mul_pos hpos hnorm_pos
    linarith
  refine ⟨hsing, ofReal_le_localErrorModulus_of_ball hpos zero_lt_one fun x _ ↦ ?_⟩
  rw [hsing, Metric.infEDist_singleton, edist_dist, dist_eq_norm,
    ← ENNReal.ofReal_mul hpos.le]
  have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x₀)) x
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [le_max_left (f x) 0]

/-- When `f : C(X, ℝ)` is globally convex, `x₀ ∈ sublevelZero f`, and `0 < minUnitDirDeriv f x₀`,
`ENNReal.ofReal (minUnitDirDeriv f x₀) ≤ localErrorModulus f x₀`. -/
theorem ofReal_minUnitDirDeriv_le_localErrorModulus_of_pos {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ sublevelZero f)
    (hpos : 0 < minUnitDirDeriv f x₀) :
    ENNReal.ofReal (minUnitDirDeriv f x₀) ≤ localErrorModulus f x₀ := by
  rcases (mem_sublevelZero_iff.1 hx₀).lt_or_eq with hlt | heq
  · rw [localErrorModulus_eq_top_of_lt_zero f.continuous.continuousAt hlt]
    exact le_top
  · exact (sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos hf heq hpos).2

end GeneralNormed

section BanachNegativeCase

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- When `f : C(X, ℝ)` is globally convex on a nontrivial Banach space, `x₀ ∈ sublevelZero f`,
and `minUnitDirDeriv f x₀ < 0`, `-minUnitDirDeriv f x₀` bounds `localErrorModulus f x₀` from
below. -/
theorem ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ sublevelZero f)
    (hneg : minUnitDirDeriv f x₀ < 0) :
    ENNReal.ofReal (-minUnitDirDeriv f x₀) ≤ localErrorModulus f x₀ := by
  rcases (mem_sublevelZero_iff.1 hx₀).lt_or_eq with hlt | hfx₀
  · rw [localErrorModulus_eq_top_of_lt_zero f.continuous.continuousAt hlt]
    exact le_top
  · rw [localErrorModulus_eq_primalLocalSlope_of_mem_sublevelZero hf hx₀]
    have hμ_pos : 0 < -minUnitDirDeriv f x₀ := neg_pos.2 hneg
    refine ofReal_le_of_forall_pos_lt hμ_pos fun μ' hμ'0 hμ'lt ↦ ?_
    have hlt_dir : minUnitDirDeriv f x₀ < -μ' := by linarith
    rw [minUnitDirDeriv_def] at hlt_dir
    obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hh₀_lt⟩ :=
      exists_lt_of_csInf_lt (nonempty_unitSphere.image _) hlt_dir
    have hh₀_norm : ‖h₀‖ = 1 := by simpa using hh₀
    set μ'' : ℝ := (μ' + -TauCeti.rightDirDeriv f x₀ h₀) / 2
    have hμ'_lt_μ'' : μ' < μ'' := by dsimp only [μ'']; linarith
    have hdir_lt : TauCeti.rightDirDeriv f x₀ h₀ < -μ'' := by dsimp only [μ'']; linarith
    rw [rightDirDeriv_eq_sInf] at hdir_lt
    obtain ⟨_, ⟨t₀, ht₀_pos : 0 < t₀, rfl⟩, ht₀_sec⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image _) hdir_lt
    set y₀ : X := x₀ + t₀ • h₀
    have hfy₀ : f y₀ < -μ'' * t₀ := by
      have h1 := (div_lt_iff₀ ht₀_pos).1 ht₀_sec
      dsimp only [y₀]
      linarith
    have hy₀_norm : ‖y₀ - x₀‖ = t₀ := by
      rw [show y₀ - x₀ = t₀ • h₀ by simp [y₀], norm_smul, Real.norm_of_nonneg ht₀_pos.le,
        hh₀_norm, mul_one]
    set δ : ℝ := (μ'' - μ') * t₀ / μ'
    have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) ht₀_pos) hμ'0
    rw [primalLocalSlope_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ_pos), self_mem_nhdsWithin]
      with x hx_ball (hfx : 0 < f x)
    have hxy₀ : y₀ ≠ x := fun heq ↦ by
      rw [heq] at hfy₀
      nlinarith [mul_pos (hμ'0.trans hμ'_lt_μ'') ht₀_pos]
    have hnorm_pos : 0 < ‖y₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy₀)
    have hnorm_lt : ‖y₀ - x‖ < t₀ + δ := by
      have htri : ‖y₀ - x‖ ≤ ‖y₀ - x₀‖ + ‖x - x₀‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (y₀ - x₀) (x - x₀)
      have hx_dist : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx_ball
      linarith [hy₀_norm]
    have hprod_eq : μ' * (t₀ + δ) = μ'' * t₀ := by
      dsimp only [δ]
      field_simp [hμ'0.ne']
      ring
    have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x)) y₀
    have hmul_lt : μ' * ‖y₀ - x‖ < (-minUnitDirDeriv f x) * ‖y₀ - x‖ := by
      calc
        μ' * ‖y₀ - x‖ < μ' * (t₀ + δ) := mul_lt_mul_of_pos_left hnorm_lt hμ'0
        _ = μ'' * t₀ := hprod_eq
        _ < f x - f y₀ := by linarith
        _ ≤ (-minUnitDirDeriv f x) * ‖y₀ - x‖ := by linarith
    have hle_real : μ' ≤ -minUnitDirDeriv f x :=
      (lt_of_mul_lt_mul_right hmul_lt hnorm_pos.le).le
    exact ENNReal.ofReal_le_ofReal hle_real

/-- Unified primal lower bound on a nontrivial Banach space: for any globally convex `f : C(X, ℝ)`
and any `x₀ ∈ sublevelZero f`, `ENNReal.ofReal |minUnitDirDeriv f x₀| ≤ localErrorModulus f x₀`. -/
theorem ofReal_abs_minUnitDirDeriv_le_localErrorModulus {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ sublevelZero f) :
    ENNReal.ofReal |minUnitDirDeriv f x₀| ≤ localErrorModulus f x₀ := by
  rcases lt_trichotomy (minUnitDirDeriv f x₀) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg]
    exact ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg hf hx₀ hneg
  · simp [hzero]
  · rw [abs_of_pos hpos]
    exact ofReal_minUnitDirDeriv_le_localErrorModulus_of_pos hf hx₀ hpos

end BanachNegativeCase

section MaxConstraintProp3_2

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Semi-infinite system specialization of the positive steepest-directional-derivative case:
at `x₀ ∈ frontier (systemSolSet F)`, `0 < minUnitDirDeriv (maxConstraint F) x₀` implies
`systemSolSet F = {x₀}` and
`ENNReal.ofReal (minUnitDirDeriv (maxConstraint F) x₀) ≤ localErrorModulus (maxConstraint F) x₀`. -/
theorem systemSolSet_eq_singleton_and_le_localErrorModulus_of_pos {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) {x₀ : X}
    (hx₀ : x₀ ∈ frontier (systemSolSet F))
    (hpos : 0 < minUnitDirDeriv (maxConstraint F) x₀) :
    systemSolSet F = {x₀} ∧
      ENNReal.ofReal (minUnitDirDeriv (maxConstraint F) x₀) ≤
        localErrorModulus (maxConstraint F) x₀ := by
  have hx₀_zero : maxConstraint F x₀ = 0 := apply_eq_zero_of_mem_frontier_systemSolSet hx₀
  obtain ⟨hsing, hmod⟩ :=
    sublevelZero_eq_singleton_and_le_localErrorModulus_of_pos (convexOn_maxConstraint hconv)
      hx₀_zero hpos
  exact ⟨(systemSolSet_eq_sublevelZero F).trans hsing, hmod⟩

/-- Semi-infinite system specialization of the negative steepest-directional-derivative case on a
nontrivial Banach space: at `x₀ ∈ frontier (systemSolSet F)`, if
`minUnitDirDeriv (maxConstraint F) x₀ < 0`, then
`ENNReal.ofReal (-minUnitDirDeriv (maxConstraint F) x₀)` bounds
`localErrorModulus (maxConstraint F) x₀` from below. -/
theorem ofReal_neg_minUnitDirDeriv_maxConstraint_le_localErrorModulus_of_neg
    [CompleteSpace X] [Nontrivial X] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) {x₀ : X}
    (hx₀ : x₀ ∈ frontier (systemSolSet F))
    (hneg : minUnitDirDeriv (maxConstraint F) x₀ < 0) :
    ENNReal.ofReal (-minUnitDirDeriv (maxConstraint F) x₀) ≤
      localErrorModulus (maxConstraint F) x₀ := by
  have hx₀_mem : x₀ ∈ sublevelZero (maxConstraint F) :=
    mem_sublevelZero_iff.2 (apply_eq_zero_of_mem_frontier_systemSolSet hx₀).le
  exact ofReal_neg_minUnitDirDeriv_le_localErrorModulus_of_neg (convexOn_maxConstraint hconv)
    hx₀_mem hneg

end MaxConstraintProp3_2

/-- Witness on `X = ℝ` and `T = Unit` with constant-zero `F` and `x₀ = 0` showing that the primal
lower bound on `localErrorModulus` can hold strictly: `HasLocalErrorBoundAt (maxConstraint F) x₀`
holds with `localErrorModulus (maxConstraint F) x₀ = ⊤`, whereas
`minUnitDirDeriv (maxConstraint F) x₀ = 0`. -/
theorem remark3_1_strict_inequality_witness :
    let F : C(Unit × ℝ, ℝ) := ContinuousMap.const (Unit × ℝ) (0 : ℝ)
    let x₀ : ℝ := 0
    HasLocalErrorBoundAt (maxConstraint F) x₀ ∧
      localErrorModulus (maxConstraint F) x₀ = ⊤ ∧
      minUnitDirDeriv (maxConstraint F) x₀ = 0 ∧
      ENNReal.ofReal (minUnitDirDeriv (maxConstraint F) x₀) <
        localErrorModulus (maxConstraint F) x₀ := by
  intro F x₀
  have hmax_zero (x : ℝ) : maxConstraint F x = 0 := by
    rw [maxConstraint_apply]
    refine le_antisymm ((maxConstraintFun_le_iff F x).2 fun _ ↦ by simp [F]) ?_
    simpa [F] using le_maxConstraintFun F () x
  have hmax_fun : (maxConstraint F : ℝ → ℝ) = fun _ ↦ 0 := funext hmax_zero
  have hemp : {x : ℝ | 0 < maxConstraint F x} = ∅ := by
    ext x
    simp [hmax_zero]
  have hmod : localErrorModulus (maxConstraint F) x₀ = ⊤ := by
    rw [localErrorModulus_def, hemp, nhdsWithin_empty, Filter.liminf_bot]
  have hleb : HasLocalErrorBoundAt (maxConstraint F) x₀ :=
    hasLocalErrorBoundAt_iff_pos_localErrorModulus.2 (by simp [hmod])
  have hdir_zero (h : ℝ) : TauCeti.rightDirDeriv (maxConstraint F) x₀ h = 0 := by
    rw [hmax_fun, rightDirDeriv_eq_sInf]
    have himg : ((fun t : ℝ ↦ ((0 : ℝ) - 0) / t) '' Ioi (0 : ℝ)) = {0} := by
      ext y
      simp only [sub_self, zero_div, mem_image, mem_Ioi, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨1, zero_lt_one, hy.symm⟩⟩
    rw [himg, csInf_singleton]
  have hmin : minUnitDirDeriv (maxConstraint F) x₀ = 0 := by
    rw [minUnitDirDeriv_def]
    have himg : (TauCeti.rightDirDeriv (maxConstraint F) x₀ '' Metric.sphere (0 : ℝ) 1) = {0} := by
      ext y
      simp only [hdir_zero, mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm,
        fun hy ↦ ⟨1, by simp, hy.symm⟩⟩
    rw [himg, csInf_singleton]
  exact ⟨hleb, hmod, hmin, by simp [hmin, hmod]⟩

end Proposition3_2AndRemark

/-! ### Stability of local error bounds, non-convex counterexample, and corollaries -/

section Theorem3_3AndCorollaries

section StabilityEquivalences

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Pointwise stability inequality for convex perturbations: for globally convex `f, g : C(X, ℝ)`
with `x₀ ∈ sublevelZero g` and `localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε` (`0 ≤ ε`),
`ENNReal.ofReal (|minUnitDirDeriv f x₀| - ε) ≤ localErrorModulus g x₀`. -/
private lemma ofReal_abs_minUnitDirDeriv_sub_le_localErrorModulus {f g : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (hg : ConvexOn ℝ Set.univ (g : X → ℝ))
    {x₀ : X} (hx₀ : x₀ ∈ sublevelZero g) {ε : ℝ} (hε : 0 ≤ ε)
    (hslope : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal (|minUnitDirDeriv f x₀| - ε) ≤ localErrorModulus g x₀ := by
  have hdiff := abs_minUnitDirDeriv_sub_le_of_localPerturbSlope_le hf f.continuous.continuousAt
    hg g.continuous.continuousAt hε hslope
  have htri : |minUnitDirDeriv f x₀| - |minUnitDirDeriv g x₀| ≤
      |minUnitDirDeriv f x₀ - minUnitDirDeriv g x₀| := abs_sub_abs_le_abs_sub _ _
  have hle : |minUnitDirDeriv f x₀| - ε ≤ |minUnitDirDeriv g x₀| := by linarith
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (ofReal_abs_minUnitDirDeriv_le_localErrorModulus hg hx₀)

private lemma minUnitDirDeriv_ne_zero_of_linearTilt_stability {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hf0 : f x₀ = 0) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (htilt : ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
      ENNReal.ofReal c ≤ localErrorModulus (linearTiltFun f x₀ uStar ε) x₀) :
    minUnitDirDeriv f x₀ ≠ 0 := by
  intro hγ0
  have hf_nonneg (x : X) : 0 ≤ f x := by
    have hsec := minUnitDirDeriv_mul_norm_le_sub hf (f.continuous.continuousAt (x := x₀)) x
    rw [hγ0, zero_mul, hf0, sub_zero] at hsec
    exact hsec
  have hf_bdd : BddBelow (range (f : X → ℝ)) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hf_nonneg x⟩
  set η : ℝ := min 1 (c / (10 * ε))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hc (by positivity))
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_le_div : η ≤ c / (10 * ε) := min_le_right _ _
  set ε' : ℝ := ε * η
  have hε'_pos : 0 < ε' := mul_pos hε hη_pos
  have h5ε'_le : 5 * ε' ≤ c / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hη_le_div hε.le
    have hsimp : ε * (c / (10 * ε)) = c / 10 := by field_simp [hε.ne']
    rw [hsimp] at hmul
    dsimp only [ε']
    linarith
  have hlt_ε' : minUnitDirDeriv f x₀ < ε' := by simpa [hγ0] using hε'_pos
  rw [minUnitDirDeriv_def] at hlt_ε'
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, hh₀_dir⟩ :=
    exists_lt_of_csInf_lt (nonempty_unitSphere.image _) hlt_ε'
  have hh₀_norm : ‖h₀‖ = 1 := by simpa using hh₀
  obtain ⟨h₀Star, hh₀Star_norm, hh₀Star_eval⟩ :=
    exists_dual_vector ℝ h₀ (by rw [hh₀_norm]; exact one_ne_zero)
  have hh₀Star_one : h₀Star h₀ = 1 := by simpa [hh₀_norm] using hh₀Star_eval
  set uStar : StrongDual ℝ X := η • h₀Star
  have huStar_mem : uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hη_pos.le,
      hh₀Star_norm, mul_one]
    exact hη_le_one
  set g : C(X, ℝ) := linearTiltFun f x₀ uStar ε
  have hg_conv : ConvexOn ℝ Set.univ (g : X → ℝ) := convexOn_linearTiltFun hf x₀ uStar ε
  have hgx₀ : x₀ ∈ sublevelZero (g : X → ℝ) := by
    rw [mem_sublevelZero_iff]
    simp [g, hf0]
  have hc_le_slope : ENNReal.ofReal c ≤ primalLocalSlope g x₀ :=
    (htilt uStar huStar_mem).trans (localErrorModulus_le_primalLocalSlope hg_conv hgx₀)
  have hfreq : ∃ᶠ z in 𝓝[{z : X | 0 < g z}] x₀,
      ENNReal.ofReal (-minUnitDirDeriv g z) ≤ ENNReal.ofReal (5 * ε') := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
    have hev_ray : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (0 < δ ∧ δ < r / 2) ∧ (f (x₀ + δ • h₀) - f x₀) / δ < 2 * ε' := by
      have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < r / 2 := Ioo_mem_nhdsGT (half_pos hr_pos)
      have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, (f (x₀ + δ • h₀) - f x₀) / δ < 2 * ε' :=
        (tendsto_rightDirDeriv hf x₀ h₀).eventually (Iio_mem_nhds (by linarith))
      exact h1.and h2
    obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_sec⟩ := hev_ray.exists
    set x₁ : X := x₀ + δ • h₀
    have hfx₁ : f x₁ < 2 * ε' * δ := by
      have h1 := (div_lt_iff₀ hδ_pos).1 hδ_sec
      dsimp only [x₁]
      linarith
    have h4ε'_pos : 0 < 4 * ε' := by positivity
    obtain ⟨z, hle_ek, hstrict_ek⟩ :=
      f.continuous.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
        hf_bdd h4ε'_pos x₁
    have hdist_zx₁ : dist z x₁ < δ / 2 := by
      have hmul : (4 * ε') * dist z x₁ < (4 * ε') * (δ / 2) := by
        linarith [hf_nonneg z]
      exact lt_of_mul_lt_mul_left hmul h4ε'_pos.le
    have hz_ball : z ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball]
      have hx₁_dist : dist x₁ x₀ = δ := by
        rw [dist_eq_norm, show x₁ - x₀ = δ • h₀ by simp [x₁], norm_smul,
          Real.norm_of_nonneg hδ_pos.le, hh₀_norm, mul_one]
      linarith [dist_triangle z x₁ x₀]
    have hgz_pos : 0 < g z := by
      have hdecomp : z - x₀ = (z - x₁) + δ • h₀ := by
        dsimp only [x₁]
        abel
      have heval : uStar (z - x₀) = η * (h₀Star (z - x₁) + δ) := by
        rw [hdecomp, smul_apply, smul_eq_mul, map_add, map_smul,
          smul_eq_mul, hh₀Star_one, mul_one]
      have hbound_zx₁ : -(δ / 2) < h₀Star (z - x₁) := by
        have hop : |h₀Star (z - x₁)| ≤ ‖z - x₁‖ := by
          simpa [Real.norm_eq_abs, hh₀Star_norm] using h₀Star.le_opNorm (z - x₁)
        rw [← dist_eq_norm] at hop
        linarith [neg_abs_le (h₀Star (z - x₁))]
      have hgx_eq : g z = f z + ε' * (h₀Star (z - x₁) + δ) := by
        simp only [g, linearTiltFun_apply, heval, ε']
        ring
      rw [hgx_eq]
      nlinarith [hf_nonneg z]
    have hmin_ge : -5 * ε' ≤ minUnitDirDeriv g z := by
      refine (le_minUnitDirDeriv_iff hg_conv (g.continuous.continuousAt (x := z))).2 fun h hh ↦ ?_
      have hh_norm : ‖h‖ = 1 := by simpa using hh
      have hf_dir : -4 * ε' ≤ TauCeti.rightDirDeriv f z h := by
        refine ge_of_tendsto (tendsto_rightDirDeriv hf z h) ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht_pos : 0 < t)
        have hzh_ne : z + t • h ≠ z := by
          intro heq
          have hn : ‖(z + t • h) - z‖ = 0 := by simp [heq]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hh_norm,
            mul_one] at hn
          exact ht_pos.ne' hn
        have hlt := hstrict_ek (z + t • h) hzh_ne
        have hdist : dist (z + t • h) z = t := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
            hh_norm, mul_one]
        rw [hdist] at hlt
        exact (le_div_iff₀ ht_pos).2 (by linarith)
      have hu_bound : -ε' ≤ ε * uStar h := by
        have hop : |h₀Star h| ≤ 1 := by
          simpa [Real.norm_eq_abs, hh₀Star_norm, hh_norm] using h₀Star.le_opNorm h
        have heq : ε * uStar h = ε' * h₀Star h := by
          simp only [uStar, smul_apply, smul_eq_mul, ε']
          ring
        rw [heq]
        nlinarith [neg_abs_le (h₀Star h)]
      rw [show TauCeti.rightDirDeriv g z h = TauCeti.rightDirDeriv f z h + ε * uStar h from
        rightDirDeriv_linearTiltFun hf x₀ uStar ε z h]
      linarith
    refine ⟨z, hr_sub ⟨hz_ball, hgz_pos⟩, ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hslope_le : primalLocalSlope g x₀ ≤ ENNReal.ofReal (5 * ε') := by
    rw [primalLocalSlope_def]
    exact Filter.liminf_le_of_frequently_le' hfreq
  have hc_le_5ε' : c ≤ 5 * ε' :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hc_le_slope.trans hslope_le)
  linarith

/-- Primal characterization of stability of local error bounds for a globally convex continuous
function `f : C(X, ℝ)` at `x₀ ∈ frontier (sublevelZero f)` on a nontrivial Banach space:
nonvanishing `minUnitDirDeriv f x₀`, uniform positive lower bounds over convex perturbations with
small `localPerturbSlope`, and uniform positive lower bounds over unit-ball continuous linear tilts
are mutually equivalent. -/
theorem localStability_convex_tfae {f : C(X, ℝ)} (hf : ConvexOn ℝ Set.univ (f : X → ℝ))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f)) :
    List.TFAE
      [minUnitDirDeriv f x₀ ≠ 0,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
         ConvexOn ℝ Set.univ (g : X → ℝ) → x₀ ∈ sublevelZero g →
           localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε →
             ENNReal.ofReal c ≤ localErrorModulus g x₀,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
           ENNReal.ofReal c ≤ localErrorModulus (linearTiltFun f x₀ uStar ε) x₀] := by
  have hf0 : f x₀ = 0 := apply_eq_zero_of_mem_frontier_sublevelZero f.continuous hx₀
  tfae_have 1 → 2 := fun hne ↦ by
    have habs_pos : 0 < |minUnitDirDeriv f x₀| := abs_pos.2 hne
    refine ⟨|minUnitDirDeriv f x₀| / 2, half_pos habs_pos,
      |minUnitDirDeriv f x₀| / 2, half_pos habs_pos, fun g hg hx₀g hslope ↦ ?_⟩
    have hhalf : |minUnitDirDeriv f x₀| / 2 =
        |minUnitDirDeriv f x₀| - |minUnitDirDeriv f x₀| / 2 := by ring
    rw [hhalf]
    exact ofReal_abs_minUnitDirDeriv_sub_le_localErrorModulus hf hg hx₀g
      (half_pos habs_pos).le hslope
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hstab⟩
    refine ⟨c, hc, ε, hε, fun uStar huStar ↦ hstab (linearTiltFun f x₀ uStar ε)
      (convexOn_linearTiltFun hf x₀ uStar ε) ?_ ?_⟩
    · rw [mem_sublevelZero_iff]
      simp [hf0]
    · have hnorm : ‖uStar‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using huStar
      have hmul : ε * ‖uStar‖ ≤ ε := by nlinarith
      exact (localPerturbSlope_linear_tilt_le f x₀ uStar hε.le).trans
        (ENNReal.ofReal_le_ofReal hmul)
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, htilt⟩
    exact minUnitDirDeriv_ne_zero_of_linearTilt_stability hf hf0 hc hε htilt
  tfae_finish

/-- Primal characterization of stability of local error bounds for `maxConstraint F` at
`x₀ ∈ frontier (systemSolSet F)` on a nontrivial Banach space. -/
theorem localStability_maxConstraint_tfae {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [Nonempty T] {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    List.TFAE
      [minUnitDirDeriv (maxConstraint F) x₀ ≠ 0,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
         ConvexOn ℝ Set.univ (g : X → ℝ) → x₀ ∈ sublevelZero g →
           localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε →
             ENNReal.ofReal c ≤ localErrorModulus g x₀,
       ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
         ∀ uStar ∈ Metric.closedBall (0 : StrongDual ℝ X) 1,
           ENNReal.ofReal c ≤
             localErrorModulus (linearTiltFun (maxConstraint F) x₀ uStar ε) x₀] := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact localStability_convex_tfae (convexOn_maxConstraint hconv) hx₀

end StabilityEquivalences

section ErrataCounterexample

private def errataPerturbFun : C(EuclideanSpace ℝ (Fin 2), ℝ) :=
  ⟨fun x ↦ max (x 0) (min (x 1 ^ 4) (x 0 + x 1 ^ 2)), by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := PiLp.continuous_apply 2 _ 1
    fun_prop⟩

private lemma localErrorModulus_errataPerturbFun_eq_zero :
    localErrorModulus errataPerturbFun 0 = 0 := by
  have hx₀_sub : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sublevelZero errataPerturbFun := by
    simp [mem_sublevelZero_iff, errataPerturbFun]
  have hsub_parabola {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ sublevelZero errataPerturbFun) :
      y 0 ≤ -(y 1 ^ 2) := by
    rw [mem_sublevelZero_iff] at hy
    have hy0 : y 0 ≤ 0 := (le_max_left _ _).trans hy
    have hmin_le : min (y 1 ^ 4) (y 0 + y 1 ^ 2) ≤ 0 := (le_max_right _ _).trans hy
    by_cases hy1 : y 1 = 0
    · simpa [hy1] using hy0
    · have hy1_pow : 0 < y 1 ^ 4 := by
        have hsq : 0 < y 1 ^ 2 := sq_pos_of_ne_zero hy1
        have h4 : y 1 ^ 4 = y 1 ^ 2 * y 1 ^ 2 := by ring
        rw [h4]
        exact mul_pos hsq hsq
      rcases min_le_iff.1 hmin_le with h1 | h2
      · linarith
      · linarith
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal, localErrorModulus_def]
  have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
  refine Filter.liminf_le_of_frequently_le' ?_
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  set t : ℝ := min (1 / 4) (min (r / 2) (Real.sqrt ((ε : ℝ) / 16)))
  have ht_pos : 0 < t :=
    lt_min (by norm_num) (lt_min (half_pos hr_pos) (Real.sqrt_pos.2 (by positivity)))
  have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_le_half_r : t ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_sqrt : t ≤ Real.sqrt ((ε : ℝ) / 16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ht2_le_sixteenth : t ^ 2 ≤ 1 / 16 := by nlinarith
  have ht4_eq : t ^ 4 = t ^ 2 * t ^ 2 := by ring
  let xt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(t ^ 2 / 2), t]
  have hxt0 : xt 0 = -(t ^ 2 / 2) := rfl
  have hxt1 : xt 1 = t := rfl
  have hxt_ball : xt ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum_lt : xt 0 ^ 2 + xt 1 ^ 2 < r ^ 2 := by
      rw [hxt0, hxt1]
      have hlhs : (-(t ^ 2 / 2)) ^ 2 + t ^ 2 = (t ^ 2 * t ^ 2) / 4 + t ^ 2 := by ring
      rw [hlhs]
      nlinarith [sq_pos_of_pos ht_pos, ht2_le_sixteenth, ht_le_half_r]
    have hnorm_sq : ∑ i : Fin 2, ‖xt i‖ ^ 2 = xt 0 ^ 2 + xt 1 ^ 2 := by
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    exact (Real.sqrt_lt' hr_pos).2 hsum_lt
  have hgxt : errataPerturbFun xt = t ^ 4 := by
    change max (xt 0) (min (xt 1 ^ 4) (xt 0 + xt 1 ^ 2)) = t ^ 4
    rw [hxt0, hxt1]
    have ht4_le : t ^ 4 ≤ -(t ^ 2 / 2) + t ^ 2 := by
      rw [ht4_eq]
      nlinarith [sq_nonneg t, ht2_le_sixteenth]
    have ht4_nn : 0 ≤ t ^ 4 := by positivity
    rw [min_eq_left ht4_le, max_eq_right (by linarith [sq_nonneg t])]
  have hgxt_pos : 0 < errataPerturbFun xt := by
    rw [hgxt]
    positivity
  have hinf_ge : (1 / 16) * t ^ 2 ≤ Metric.infDist xt (sublevelZero errataPerturbFun) := by
    refine (Metric.le_infDist ⟨0, hx₀_sub⟩).2 fun y hy ↦ ?_
    have hy_par := hsub_parabola hy
    rw [dist_eq_norm]
    by_cases hy1_far : t / 4 ≤ |t - y 1|
    · have hc1 : |xt 1 - y 1| ≤ ‖xt - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (xt - y) 1
      rw [hxt1] at hc1
      nlinarith [ht_pos, ht_le_quarter]
    · push Not at hy1_far
      have hy1_lo : (3 / 4) * t < y 1 := by linarith [(abs_lt.1 hy1_far).2]
      have hy1_sq : (9 / 16) * t ^ 2 < y 1 ^ 2 := by nlinarith [ht_pos]
      have hc0 : |xt 0 - y 0| ≤ ‖xt - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (xt - y) 0
      have hpos_diff : (1 / 16) * t ^ 2 ≤ xt 0 - y 0 := by
        rw [hxt0]
        linarith
      have habs : xt 0 - y 0 ≤ |xt 0 - y 0| := le_abs_self _
      linarith
  have hed : Metric.infEDist xt (sublevelZero errataPerturbFun) =
      ENNReal.ofReal (Metric.infDist xt (sublevelZero errataPerturbFun)) := by
    rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, hx₀_sub⟩)]
  have h16t2_le_ε : 16 * t ^ 2 ≤ (ε : ℝ) := by
    have hsq_le : t ^ 2 ≤ (Real.sqrt ((ε : ℝ) / 16)) ^ 2 :=
      pow_le_pow_left₀ ht_pos.le ht_le_sqrt 2
    rw [Real.sq_sqrt (by positivity)] at hsq_le
    linarith
  have hquot_le :
      ENNReal.ofReal (errataPerturbFun xt) /
        Metric.infEDist xt (sublevelZero errataPerturbFun) ≤ ENNReal.ofReal (ε : ℝ) := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [hed, hgxt, ← ENNReal.ofReal_mul hε_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc
      t ^ 4 = 16 * t ^ 2 * ((1 / 16) * t ^ 2) := by ring
      _ ≤ (ε : ℝ) * Metric.infDist xt (sublevelZero errataPerturbFun) :=
        mul_le_mul h16t2_le_ε hinf_ge (by positivity) hε_pos.le
  exact ⟨xt, hr_sub ⟨hxt_ball, hgxt_pos⟩, hquot_le⟩

/-- Two-dimensional Euclidean counterexample demonstrating that convexity of the perturbed function
`g : C(X, ℝ)` cannot be omitted in local error-bound stability: for `T = Unit`,
`F (t, x) = x 0` on `EuclideanSpace ℝ (Fin 2)`, and `x₀ = 0`, every slice of `F` is globally
convex, `x₀ ∈ frontier (systemSolSet F)`, and `minUnitDirDeriv (maxConstraint F) x₀ ≠ 0`, yet the
continuous non-convex perturbation `g x = max (x 0) (min (x 1 ^ 4) (x 0 + x 1 ^ 2))` satisfies
`g x₀ = 0`, `x₀ ∈ sublevelZero g`, `localPerturbSlope (maxConstraint F) g x₀ = 0`, and
`localErrorModulus g x₀ = 0`. -/
theorem not_localStability_unconstrained_continuous_fin2 :
    let F : C(Unit × EuclideanSpace ℝ (Fin 2), ℝ) :=
      ⟨fun p ↦ p.2 0, (PiLp.continuous_apply 2 _ 0).comp continuous_snd⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ t : Unit, ConvexOn ℝ Set.univ (constraintSlice F t)) ∧
      x₀ ∈ frontier (systemSolSet F) ∧
      minUnitDirDeriv (maxConstraint F) x₀ ≠ 0 ∧
      ∃ g : C(EuclideanSpace ℝ (Fin 2), ℝ),
        g x₀ = 0 ∧
        x₀ ∈ sublevelZero g ∧
        localPerturbSlope (maxConstraint F) g x₀ = 0 ∧
        localErrorModulus g x₀ = 0 ∧
        ¬ (∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(EuclideanSpace ℝ (Fin 2), ℝ),
          x₀ ∈ sublevelZero g →
          localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε →
          ENNReal.ofReal c ≤ localErrorModulus g x₀) := by
  intro F x₀
  have hmax_apply (x : EuclideanSpace ℝ (Fin 2)) : maxConstraint F x = x 0 := by
    rw [maxConstraint_apply]
    refine le_antisymm ((maxConstraintFun_le_iff F x).2 fun _ ↦ le_rfl) ?_
    simpa [F] using le_maxConstraintFun F () x
  have hconv (t : Unit) : ConvexOn ℝ Set.univ (constraintSlice F t) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [constraintSlice_apply, F, ContinuousMap.coe_mk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      linarith⟩
  have hx₀_front : x₀ ∈ frontier (systemSolSet F) := by
    have hx₀_mem : x₀ ∈ systemSolSet F := by simp [mem_systemSolSet_iff, F, x₀]
    refine ⟨subset_closure hx₀_mem, fun hint ↦ ?_⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
    have hy_norm : ‖y‖ = r / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, y, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      exact Real.sqrt_sq (half_pos hr_pos).le
    have hy_ball : y ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x₀ = y by simp [x₀], hy_norm]
      linarith
    have hy_sol : y 0 ≤ 0 := (mem_systemSolSet_iff.1 (hr_ball hy_ball)) ()
    have hy0 : y 0 = r / 2 := rfl
    linarith
  have hmin_ne : minUnitDirDeriv (maxConstraint F) x₀ ≠ 0 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    have he₀_sphere : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      norm_num [Fin.sum_univ_two, e₀]
    have hdir_e₀ : TauCeti.rightDirDeriv (maxConstraint F) x₀ e₀ = -1 := by
      have hsec := rightDirDeriv_le_secant_of_pos (convexOn_maxConstraint hconv) x₀ e₀ zero_lt_one
      have hval : (maxConstraint F (x₀ + (1 : ℝ) • e₀) - maxConstraint F x₀) / 1 = -1 := by
        simp [hmax_apply, x₀, e₀]
      rw [hval] at hsec
      have hall : -1 ≤ TauCeti.rightDirDeriv (maxConstraint F) x₀ e₀ := by
        rw [rightDirDeriv_eq_sInf]
        refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
        rintro _ ⟨t, ht : 0 < t, rfl⟩
        simp [hmax_apply, x₀, e₀, ht.ne']
      linarith
    have hle : minUnitDirDeriv (maxConstraint F) x₀ ≤ -1 :=
      (minUnitDirDeriv_le_rightDirDeriv (convexOn_maxConstraint hconv)
        ((maxConstraint F).continuous.continuousAt (x := x₀)) he₀_sphere).trans_eq hdir_e₀
    linarith
  have hgx₀ : errataPerturbFun x₀ = 0 := by simp [errataPerturbFun, x₀]
  have hx₀_sub : x₀ ∈ sublevelZero errataPerturbFun := mem_sublevelZero_iff.2 hgx₀.le
  have hslope_zero : localPerturbSlope (maxConstraint F) errataPerturbFun x₀ = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal, localPerturbSlope_def]
    have hε_pos : 0 < (ε : ℝ) := NNReal.coe_pos.2 hε
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hε_pos), self_mem_nhdsWithin]
      with x hx_ball (hx_ne : x ≠ x₀)
    have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
    have hnorm_lt : ‖x‖ < (ε : ℝ) := by simpa [Metric.mem_ball, dist_eq_norm, x₀] using hx_ball
    have hdiff_le :
        |(maxConstraint F x - errataPerturbFun x) -
          (maxConstraint F x₀ - errataPerturbFun x₀)| ≤ ‖x‖ ^ 2 := by
      have hf0 : maxConstraint F x₀ = 0 := by simp [hmax_apply, x₀]
      rw [hf0, hgx₀, sub_self, sub_zero, hmax_apply]
      have hge : x 0 ≤ errataPerturbFun x := le_max_left _ _
      have hle_gx : errataPerturbFun x ≤ x 0 + x 1 ^ 2 :=
        max_le (by linarith [sq_nonneg (x 1)]) (min_le_right _ _)
      have hx1_le : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
      have hsq_le : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [← sq_abs (x 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx1_le 2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hge)]
      linarith
    have hquot_le :
        |(maxConstraint F x - errataPerturbFun x) -
          (maxConstraint F x₀ - errataPerturbFun x₀)| / ‖x - x₀‖ ≤ (ε : ℝ) := by
      rw [show x - x₀ = x by simp [x₀]] at hnorm_pos ⊢
      calc
        |maxConstraint F x - errataPerturbFun x -
            (maxConstraint F x₀ - errataPerturbFun x₀)| / ‖x‖
            ≤ ‖x‖ ^ 2 / ‖x‖ := div_le_div_of_nonneg_right hdiff_le hnorm_pos.le
        _ = ‖x‖ := by field_simp [hnorm_pos.ne']
        _ ≤ (ε : ℝ) := hnorm_lt.le
    exact ENNReal.ofReal_le_ofReal hquot_le
  exact ⟨hconv, hx₀_front, hmin_ne, errataPerturbFun, hgx₀, hx₀_sub, hslope_zero,
    localErrorModulus_errataPerturbFun_eq_zero, fun ⟨c, hc, _, _, hstab⟩ ↦ by
      have hle := hstab errataPerturbFun hx₀_sub (by rw [hslope_zero]; exact zero_le)
      rw [localErrorModulus_errataPerturbFun_eq_zero, nonpos_iff_eq_zero] at hle
      exact (ENNReal.ofReal_pos.2 hc).ne' hle⟩

end ErrataCounterexample

section Corollaries3_1And3_2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]

/-- Infimum-modulus stability characterization for globally convex `f : C(X, ℝ)` at
`x₀ ∈ frontier (sublevelZero f)`: `minUnitDirDeriv f x₀ ≠ 0` holds if and only if there exists
`ε > 0` for which the infimum of `localErrorModulus g x₀` over all globally convex perturbations
`g : C(X, ℝ)` satisfying `x₀ ∈ sublevelZero g` and `localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε` is
strictly positive. -/
theorem minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus_convex {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f)) :
    minUnitDirDeriv f x₀ ≠ 0 ↔
      ∃ ε : ℝ, 0 < ε ∧
        0 < (⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
          (_ : x₀ ∈ sublevelZero g)
          (_ : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε),
          localErrorModulus g x₀) := by
  have htfae :
      minUnitDirDeriv f x₀ ≠ 0 ↔
        ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, ℝ),
          ConvexOn ℝ Set.univ (g : X → ℝ) → x₀ ∈ sublevelZero g →
            localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε →
              ENNReal.ofReal c ≤ localErrorModulus g x₀ :=
    (localStability_convex_tfae hf hx₀).out 1 2
  rw [htfae]
  constructor
  · rintro ⟨c, hc, ε, hε, hstab⟩
    refine ⟨ε, hε, (ENNReal.ofReal_pos.2 hc).trans_le ?_⟩
    exact le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun hx₀g ↦ le_iInf fun hslope ↦
      hstab g hg hx₀g hslope
  · rintro ⟨ε, hε, hpos⟩
    set M := ⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
      (_ : x₀ ∈ sublevelZero g)
      (_ : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε),
      localErrorModulus g x₀
    set m : ℝ≥0∞ := min M 1
    have hm_pos : 0 < m := lt_min hpos zero_lt_one
    have hm_ne_top : m ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have hc : 0 < m.toReal := ENNReal.toReal_pos hm_pos.ne' hm_ne_top
    refine ⟨m.toReal, hc, ε, hε, fun g hg hx₀g hslope ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hm_ne_top]
    exact (min_le_left M 1).trans <|
      iInf_le_of_le g <| iInf_le_of_le hg <| iInf_le_of_le hx₀g <| iInf_le _ hslope

/-- Quantitative lower bound on the infimum of `localErrorModulus g x₀` over convex
`ε`-perturbations `g : C(X, ℝ)` (`ε > 0`) of a globally convex function `f : C(X, ℝ)` at
`x₀ : X`. -/
theorem ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus_convex {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (|minUnitDirDeriv f x₀| - ε) ≤
      ⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
        (_ : x₀ ∈ sublevelZero g)
        (_ : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε),
        localErrorModulus g x₀ :=
  le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun hx₀g ↦ le_iInf fun hslope ↦
    ofReal_abs_minUnitDirDeriv_sub_le_localErrorModulus (g := g) hf hg hx₀g hε.le hslope

/-- Vanishing of the infimum of `localErrorModulus g x₀` over convex `ε`-perturbations (`ε > 0`)
when `minUnitDirDeriv f x₀ = 0` and `x₀ ∈ frontier (sublevelZero f)`. -/
theorem iInf_localErrorModulus_convex_eq_zero_of_minUnitDirDeriv_eq_zero {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f))
    (hzero : minUnitDirDeriv f x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
      (_ : x₀ ∈ sublevelZero g)
      (_ : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε),
      localErrorModulus g x₀) = 0 := by
  refine nonpos_iff_eq_zero.1 (not_lt.1 fun hpos ↦ ?_)
  exact (minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus_convex hf hx₀).2
    ⟨ε, hε, hpos⟩ hzero

/-- Vanishing of the infimum of `localErrorModulus g x₀` over all continuous `ε`-perturbations
`g : C(X, ℝ)` (`ε > 0`) when `minUnitDirDeriv f x₀ = 0` and `x₀ ∈ frontier (sublevelZero f)`. -/
theorem iInf_localErrorModulus_all_eq_zero_of_minUnitDirDeriv_eq_zero {f : C(X, ℝ)}
    (hf : ConvexOn ℝ Set.univ (f : X → ℝ)) {x₀ : X} (hx₀ : x₀ ∈ frontier (sublevelZero f))
    (hzero : minUnitDirDeriv f x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (⨅ (g : C(X, ℝ)) (_ : x₀ ∈ sublevelZero g)
      (_ : localPerturbSlope f g x₀ ≤ ENNReal.ofReal ε),
      localErrorModulus g x₀) = 0 := by
  refine nonpos_iff_eq_zero.1 ?_
  rw [← iInf_localErrorModulus_convex_eq_zero_of_minUnitDirDeriv_eq_zero hf hx₀ hzero hε]
  exact le_iInf fun g ↦ le_iInf fun _ ↦ le_iInf fun hx₀g ↦ le_iInf fun hslope ↦
    iInf_le_of_le g <| iInf_le_of_le hx₀g <| iInf_le _ hslope

section SystemCorollaries

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]

/-- Semi-infinite convex system stability equivalence via the infimum of `localErrorModulus g x₀`
over convex `ε`-perturbations `g : C(X, ℝ)` at `x₀ ∈ frontier (systemSolSet F)`. -/
theorem minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (systemSolSet F)) :
    minUnitDirDeriv (maxConstraint F) x₀ ≠ 0 ↔
      ∃ ε : ℝ, 0 < ε ∧
        0 < (⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
          (_ : x₀ ∈ sublevelZero g)
          (_ : localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε),
          localErrorModulus g x₀) := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact minUnitDirDeriv_ne_zero_iff_exists_pos_iInf_localErrorModulus_convex
    (convexOn_maxConstraint hconv) hx₀

/-- Quantitative lower bound `|minUnitDirDeriv (maxConstraint F) x₀| - ε` on the infimum of
`localErrorModulus g x₀` over convex `ε`-perturbations `g : C(X, ℝ)` (`ε > 0`) at `x₀ : X`. -/
theorem ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t)) (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal (|minUnitDirDeriv (maxConstraint F) x₀| - ε) ≤
      ⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
        (_ : x₀ ∈ sublevelZero g)
        (_ : localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε),
        localErrorModulus g x₀ :=
  ofReal_abs_minUnitDirDeriv_sub_le_iInf_localErrorModulus_convex
    (convexOn_maxConstraint hconv) x₀ hε

/-- When `minUnitDirDeriv (maxConstraint F) x₀ = 0` at `x₀ ∈ frontier (systemSolSet F)`, the
infimum of `localErrorModulus g x₀` over convex `ε`-perturbations `g : C(X, ℝ)` vanishes for every
`ε > 0`. -/
theorem iInf_localErrorModulus_eq_zero_of_minUnitDirDeriv_eq_zero {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (systemSolSet F))
    (hzero : minUnitDirDeriv (maxConstraint F) x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (⨅ (g : C(X, ℝ)) (_ : ConvexOn ℝ Set.univ (g : X → ℝ))
      (_ : x₀ ∈ sublevelZero g)
      (_ : localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε),
      localErrorModulus g x₀) = 0 := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact iInf_localErrorModulus_convex_eq_zero_of_minUnitDirDeriv_eq_zero
    (convexOn_maxConstraint hconv) hx₀ hzero hε

/-- When `minUnitDirDeriv (maxConstraint F) x₀ = 0` at `x₀ ∈ frontier (systemSolSet F)`, the
infimum of `localErrorModulus g x₀` over all continuous `ε`-perturbations `g : C(X, ℝ)` (without
convexity) also vanishes for every `ε > 0`. -/
theorem iInf_localErrorModulus_unconstrained_eq_zero_of_minUnitDirDeriv_eq_zero {F : C(T × X, ℝ)}
    (hconv : ∀ t : T, ConvexOn ℝ Set.univ (constraintSlice F t))
    {x₀ : X} (hx₀ : x₀ ∈ frontier (systemSolSet F))
    (hzero : minUnitDirDeriv (maxConstraint F) x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (⨅ (g : C(X, ℝ)) (_ : x₀ ∈ sublevelZero g)
      (_ : localPerturbSlope (maxConstraint F) g x₀ ≤ ENNReal.ofReal ε),
      localErrorModulus g x₀) = 0 := by
  rw [systemSolSet_eq_sublevelZero, ← coe_maxConstraint] at hx₀
  exact iInf_localErrorModulus_all_eq_zero_of_minUnitDirDeriv_eq_zero
    (convexOn_maxConstraint hconv) hx₀ hzero hε

end SystemCorollaries

end Corollaries3_1And3_2

end Theorem3_3AndCorollaries

end Papers.arxiv_2302_02279

end

end
