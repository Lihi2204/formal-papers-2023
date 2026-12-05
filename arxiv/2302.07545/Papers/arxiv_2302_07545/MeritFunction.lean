/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.KurdykaLojasiewicz

import PaperLib.Optimization.VariationalAnalysis.SeparableKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic-Augmented Merit Function, Subdifferential Decomposition, and KL Preservation

This module formalizes the quadratic-augmented merit function
$\mathcal{F}(u, \rho) = f(u) + \tfrac{1}{2}\rho^2$ shared by `i²Piano` and `iPila` in Silvia
Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence framework with
application to inertial inexact forward--backward methods*, Computational Optimization and
Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean axioms:

1. **Augmented merit potential**: `meritF` on `WithLp 2 (E × ℝ)` together with effective-domain,
   properness, and lower-semicontinuity preservation.
2. **Separable covectors and dual norms**: `meritCovector` with exact Euclidean operator norm
   `norm_meritCovector_eq_sqrt` and additive bound `norm_meritCovector_le`, plus the rescaling
   equivalence `scaleHalfSqrtCLE`.
3. **Limiting subdifferential, stationarity, and lazy-slope bounds**: exact separable
   characterization `mem_limitingSubdiff_meritF_iff`, stationarity equivalence
   `isStationaryPoint_meritF_iff`, and lazy-slope upper bounds `lazySlope_meritF_le_of_mem`,
   `lazySlope_meritF_le`, and `lazySlope_meritF_le_sqrt`.
4. **Kurdyka–Łojasiewicz preservation**: local and global preservation of the KL property from `f`
   to `meritF f` (`hasKLPropertyAt_meritF`, `isKLFunction_meritF`) and a nontrivial quadratic
   stationarity witness `exists_nontrivial_meritF_isKLFunction`.

## Main declarations

- `Papers.arxiv_2302_07545.meritF`, `Papers.arxiv_2302_07545.isProperPotential_meritF`,
  `Papers.arxiv_2302_07545.lowerSemicontinuous_meritF`.
- `Papers.arxiv_2302_07545.meritCovector`,
  `Papers.arxiv_2302_07545.norm_meritCovector_eq_sqrt`,
  `Papers.arxiv_2302_07545.norm_meritCovector_le`,
  `Papers.arxiv_2302_07545.scaleHalfSqrtCLE`.
- `Papers.arxiv_2302_07545.mem_limitingSubdiff_meritF_iff`,
  `Papers.arxiv_2302_07545.isStationaryPoint_meritF_iff`,
  `Papers.arxiv_2302_07545.lazySlope_meritF_le`.
- `Papers.arxiv_2302_07545.isSubdiffKLFun_meritF`,
  `Papers.arxiv_2302_07545.isKLFunction_meritF`,
  `Papers.arxiv_2302_07545.exists_nontrivial_meritF_isKLFunction`.

## Source correspondence

Anchored to `Section_applications_COAP.tex` and
`Section_convergence_COAP.tex` (`arXiv:2302.07545v1`):

- `Section_applications_COAP.tex:207–209` (`\eqref{eq:surro}`) and
  `Section_convergence_COAP.tex:276–278` (`\eqref{def:F}`): `meritF`, `meritF_def`, `meritF_apply`,
  `meritF_ne_bot_iff`, `meritF_ne_bot`, `meritF_ne_top_iff`, `meritF_toReal`,
  `mem_effectiveDomain_meritF_iff`, `isProperPotential_meritF_iff`, `isProperPotential_meritF`,
  `lowerSemicontinuous_meritF`.
- `Section_convergence_COAP.tex:339–342, 429, 645, 670` (`\eqref{wend}`, separable subdifferential
  $\partial \mathcal{F}(u, \rho) = \partial f(u) \times \{\rho\}$ and stationarity equivalence):
  `meritCovector`, `meritCovector_def`, `meritCovector_apply`, `norm_meritCovector_le_sqrt`,
  `norm_meritCovector_eq_sqrt`, `norm_meritCovector_le`, `mem_limitingSubdiff_meritF_iff`,
  `meritCovector_mem_limitingSubdiff_meritF_iff`, `meritCovector_mem_limitingSubdiff_meritF`,
  `isStationaryPoint_meritF_iff`, `lazySlope_meritF_le_of_mem`, `lazySlope_meritF_le`,
  `lazySlope_meritF_le_sqrt`.
- `Section_applications_COAP.tex:215–217`: `scaleHalfSqrtCLE`,
  `hasLocalSubdiffKLAt_meritF`, `hasKLPropertyAt_meritF`, `isSubdiffKLFun_meritF`,
  `isKLFunction_meritF`, `exists_nontrivial_meritF_isKLFunction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_07545

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal

/-! ### Shared Augmented Quadratic Merit Function `meritF` -/

section MeritFDefs

variable {E : Type*}

/-- The quadratic-augmented merit function
$\mathcal{F}(u, \rho) = f(u) + \tfrac{1}{2}\rho^2$ on `WithLp 2 (E × ℝ)`. -/
noncomputable def meritF (f : E → EReal) (z : WithLp 2 (E × ℝ)) : EReal :=
  f z.fst + ((1 / 2 * z.snd ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `meritF`. -/
theorem meritF_def (f : E → EReal) (z : WithLp 2 (E × ℝ)) :
    meritF f z = f z.fst + ((1 / 2 * z.snd ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem meritF_apply (f : E → EReal) (u : E) (ρ : ℝ) :
    meritF f (WithLp.toLp 2 (u, ρ)) = f u + ((1 / 2 * ρ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem meritF_ne_bot_iff {f : E → EReal} {z : WithLp 2 (E × ℝ)} :
    meritF f z ≠ ⊥ ↔ f z.fst ≠ ⊥ := by
  rw [meritF_def, EReal.add_ne_bot_iff]
  exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, EReal.coe_ne_bot _⟩⟩

/-- `meritF f z` is never `⊥` when `f z.fst ≠ ⊥`. -/
theorem meritF_ne_bot {f : E → EReal} {z : WithLp 2 (E × ℝ)} (h : f z.fst ≠ ⊥) :
    meritF f z ≠ ⊥ :=
  meritF_ne_bot_iff.2 h

@[simp, grind =]
theorem meritF_ne_top_iff {f : E → EReal} {z : WithLp 2 (E × ℝ)} :
    meritF f z ≠ ⊤ ↔ f z.fst ≠ ⊤ := by
  rw [meritF_def]
  exact ⟨fun h ht ↦ h (by rw [ht, EReal.top_add_coe]),
    fun ht ↦ EReal.add_ne_top ht (EReal.coe_ne_top _)⟩

/-- Real projection of `meritF f z` when `f z.fst` is finite. -/
theorem meritF_toReal {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    (hbot : f z.fst ≠ ⊥) (htop : f z.fst ≠ ⊤) :
    (meritF f z).toReal = (f z.fst).toReal + 1 / 2 * z.snd ^ 2 := by
  conv_lhs => rw [meritF_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]

/-- Membership in `effectiveDomain (meritF f)` depends only on the first coordinate. -/
theorem mem_effectiveDomain_meritF_iff {f : E → EReal} {z : WithLp 2 (E × ℝ)} :
    z ∈ effectiveDomain (meritF f) ↔ z.fst ∈ effectiveDomain f :=
  meritF_ne_top_iff

/-- `meritF f` is proper if and only if `f` is proper. -/
theorem isProperPotential_meritF_iff {f : E → EReal} :
    IsProperPotential (meritF f) ↔ IsProperPotential f := by
  rw [isProperPotential_iff, isProperPotential_iff]
  constructor
  · rintro ⟨hbot, z₀, htop⟩
    refine ⟨fun x ↦ ?_, z₀.fst, meritF_ne_top_iff.1 htop⟩
    exact meritF_ne_bot_iff.1 (hbot (WithLp.toLp 2 (x, 0)))
  · rintro ⟨hbot, x₀, htop⟩
    exact ⟨fun z ↦ meritF_ne_bot (hbot z.fst),
      WithLp.toLp 2 (x₀, 0), meritF_ne_top_iff.2 htop⟩

/-- If `f` is proper, then `meritF f` is proper. -/
theorem isProperPotential_meritF {f : E → EReal} (hf : IsProperPotential f) :
    IsProperPotential (meritF f) :=
  isProperPotential_meritF_iff.2 hf

end MeritFDefs

section MeritFTopology

/-- If `f : E → EReal` is lower semicontinuous, then `meritF f` is lower semicontinuous on
`WithLp 2 (E × ℝ)`. -/
theorem lowerSemicontinuous_meritF {E : Type*} [TopologicalSpace E] {f : E → EReal}
    (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (meritF f) := by
  have h1 : LowerSemicontinuous (fun z : WithLp 2 (E × ℝ) ↦ f z.fst) :=
    hf.comp (WithLp.continuous_fst 2 E ℝ)
  have h2 : Continuous (fun z : WithLp 2 (E × ℝ) ↦ ((1 / 2 * z.snd ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul ((WithLp.continuous_snd 2 E ℝ).pow 2))
  exact LowerSemicontinuous.add' h1 h2.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

end MeritFTopology

section MeritCovectorAndCLE

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear functional `w ↦ ξ w.fst + ρ * w.snd` on `WithLp 2 (E × ℝ)` pairing `ξ` with
the primal coordinate and `ρ` with the auxiliary scalar coordinate. -/
def meritCovector (ρ : ℝ) (ξ : E →L[ℝ] ℝ) : WithLp 2 (E × ℝ) →L[ℝ] ℝ :=
  ξ.comp (WithLp.fstL 2 ℝ E ℝ) + ρ • WithLp.sndL 2 ℝ E ℝ

/-- Definitional unfolding of `meritCovector`. -/
theorem meritCovector_def (ρ : ℝ) (ξ : E →L[ℝ] ℝ) :
    meritCovector ρ ξ = ξ.comp (WithLp.fstL 2 ℝ E ℝ) + ρ • WithLp.sndL 2 ℝ E ℝ := rfl

@[simp, grind =]
theorem meritCovector_apply (ρ : ℝ) (ξ : E →L[ℝ] ℝ) (w : WithLp 2 (E × ℝ)) :
    meritCovector ρ ξ w = ξ w.fst + ρ * w.snd := rfl

/-- Euclidean dual-norm upper bound `‖meritCovector ρ ξ‖ ≤ √(‖ξ‖² + ρ²)` on `WithLp 2 (E × ℝ)`. -/
theorem norm_meritCovector_le_sqrt (ρ : ℝ) (ξ : E →L[ℝ] ℝ) :
    ‖meritCovector ρ ξ‖ ≤ Real.sqrt (‖ξ‖ ^ 2 + ρ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  rw [Real.norm_eq_abs, meritCovector_apply]
  have h1 : |ξ w.fst + ρ * w.snd| ≤ ‖ξ‖ * ‖w.fst‖ + |ρ| * ‖w.snd‖ := by
    calc |ξ w.fst + ρ * w.snd|
        ≤ |ξ w.fst| + |ρ * w.snd| := abs_add_le _ _
      _ = ‖ξ w.fst‖ + |ρ| * ‖w.snd‖ := by rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖ξ‖ * ‖w.fst‖ + |ρ| * ‖w.snd‖ :=
          add_le_add (ξ.le_opNorm w.fst) le_rfl
  have hcs : (‖ξ‖ * ‖w.fst‖ + |ρ| * ‖w.snd‖) ^ 2 ≤
      (‖ξ‖ ^ 2 + ρ ^ 2) * ‖w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, ← sq_abs ρ]
    nlinarith [sq_nonneg (‖ξ‖ * ‖w.snd‖ - |ρ| * ‖w.fst‖)]
  have h2 : ‖ξ‖ * ‖w.fst‖ + |ρ| * ‖w.snd‖ ≤ Real.sqrt (‖ξ‖ ^ 2 + ρ ^ 2) * ‖w‖ := by
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg w)] at hsqrt
    exact hsqrt
  exact h1.trans h2

/-- Exact Euclidean dual norm `‖meritCovector ρ ξ‖ = √(‖ξ‖² + ρ²)` on `WithLp 2 (E × ℝ)`. -/
theorem norm_meritCovector_eq_sqrt (ρ : ℝ) (ξ : E →L[ℝ] ℝ) :
    ‖meritCovector ρ ξ‖ = Real.sqrt (‖ξ‖ ^ 2 + ρ ^ 2) := by
  refine le_antisymm (norm_meritCovector_le_sqrt ρ ξ) ?_
  set M := ‖meritCovector ρ ξ‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hsq : ‖ξ‖ ^ 2 + ρ ^ 2 ≤ M ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hξ0 | hξ_pos
    · rw [← hξ0, zero_pow two_ne_zero, zero_add]
      let w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (0, 1)
      have hw_norm : ‖w‖ = 1 := by simp [w]
      have hle : |ρ| ≤ M := by
        calc |ρ| = ‖meritCovector ρ ξ w‖ := by simp [w, Real.norm_eq_abs]
          _ ≤ M * ‖w‖ := (meritCovector ρ ξ).le_opNorm w
          _ = M := by rw [hw_norm, mul_one]
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ρ]) hle
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min (‖ξ‖ / 2) (ε / (2 * ‖ξ‖ + 1))
      have hden_pos : 0 < 2 * ‖ξ‖ + 1 := by positivity
      have hδ_pos : 0 < δ := lt_min (half_pos hξ_pos) (div_pos hε hden_pos)
      have ha_pos : 0 < ‖ξ‖ - δ := by
        have hle : δ ≤ ‖ξ‖ / 2 := min_le_left _ _
        linarith
      obtain ⟨u₀, hu₀_gt⟩ := ξ.exists_mul_lt_of_lt_opNorm
        ha_pos.le (show ‖ξ‖ - δ < ‖ξ‖ by linarith)
      have hu₀_norm_pos : 0 < ‖u₀‖ := by
        by_contra hnot
        have hu₀_zero : ‖u₀‖ = 0 := le_antisymm (not_lt.1 hnot) (norm_nonneg u₀)
        have h1 : ‖ξ u₀‖ ≤ ‖ξ‖ * ‖u₀‖ := ξ.le_opNorm u₀
        rw [hu₀_zero, mul_zero] at h1
        have h2 : (‖ξ‖ - δ) * 0 < ‖ξ u₀‖ := by rwa [hu₀_zero] at hu₀_gt
        linarith [norm_nonneg (ξ u₀)]
      let s : ℝ := if 0 ≤ ξ u₀ then ‖u₀‖⁻¹ else -‖u₀‖⁻¹
      let u : E := s • u₀
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs]
        by_cases hs : 0 ≤ ξ u₀
        · simp [s, hs, abs_of_pos (inv_pos.2 hu₀_norm_pos), inv_mul_cancel₀ hu₀_norm_pos.ne']
        · simp [s, hs, abs_of_pos (inv_pos.2 hu₀_norm_pos), inv_mul_cancel₀ hu₀_norm_pos.ne']
      have hξu : ‖ξ‖ - δ ≤ ξ u := by
        dsimp only [u]
        rw [map_smul, smul_eq_mul]
        rw [Real.norm_eq_abs] at hu₀_gt
        by_cases hs : 0 ≤ ξ u₀
        · simp only [s, hs, ↓reduceIte]
          rw [abs_of_nonneg hs] at hu₀_gt
          exact (le_inv_mul_iff₀' hu₀_norm_pos).2 hu₀_gt.le
        · simp only [s, hs, ↓reduceIte, neg_mul, ← mul_neg]
          rw [abs_of_neg (lt_of_not_ge hs)] at hu₀_gt
          exact (le_inv_mul_iff₀' hu₀_norm_pos).2 hu₀_gt.le
      set a := ‖ξ‖ - δ
      let w : WithLp 2 (E × ℝ) := WithLp.toLp 2 (a • u, ρ)
      have hw_sq : ‖w‖ ^ 2 ≤ a ^ 2 + ρ ^ 2 := by
        have hw_fst : w.fst = a • u := rfl
        have hw_snd : w.snd = ρ := rfl
        rw [WithLp.prod_norm_sq_eq_of_L2, hw_fst, hw_snd, Real.norm_eq_abs, sq_abs]
        have hau : ‖a • u‖ ≤ a := by
          rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
          exact mul_le_of_le_one_right ha_pos.le hu_norm
        have hau_sq : ‖a • u‖ ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [norm_nonneg (a • u)]) hau
        exact add_le_add hau_sq (le_refl (ρ ^ 2))
      have hw_norm_le : ‖w‖ ≤ Real.sqrt (a ^ 2 + ρ ^ 2) :=
        Real.le_sqrt_of_sq_le hw_sq
      have hw_val : a ^ 2 + ρ ^ 2 ≤ meritCovector ρ ξ w := by
        rw [meritCovector_apply]
        change ξ (a • u) + ρ * ρ ≥ _
        rw [map_smul, smul_eq_mul]
        nlinarith
      have ha_pos_sq : 0 < a ^ 2 + ρ ^ 2 := by positivity
      have hw_op : a ^ 2 + ρ ^ 2 ≤ M * Real.sqrt (a ^ 2 + ρ ^ 2) := by
        calc a ^ 2 + ρ ^ 2
            ≤ meritCovector ρ ξ w := hw_val
          _ ≤ |meritCovector ρ ξ w| := le_abs_self _
          _ = ‖meritCovector ρ ξ w‖ := (Real.norm_eq_abs _).symm
          _ ≤ M * ‖w‖ := (meritCovector ρ ξ).le_opNorm w
          _ ≤ M * Real.sqrt (a ^ 2 + ρ ^ 2) := mul_le_mul_of_nonneg_left hw_norm_le hM_nn
      have hsqrt_le : Real.sqrt (a ^ 2 + ρ ^ 2) ≤ M := by
        have hpos_rt : 0 < Real.sqrt (a ^ 2 + ρ ^ 2) := Real.sqrt_pos.2 ha_pos_sq
        have hsq_rt : Real.sqrt (a ^ 2 + ρ ^ 2) * Real.sqrt (a ^ 2 + ρ ^ 2) ≤
            M * Real.sqrt (a ^ 2 + ρ ^ 2) := by
          rwa [Real.mul_self_sqrt ha_pos_sq.le]
        exact le_of_mul_le_mul_right hsq_rt hpos_rt
      have haM : a ^ 2 + ρ ^ 2 ≤ M ^ 2 := by
        have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (a ^ 2 + ρ ^ 2)]) hsqrt_le
        rwa [Real.sq_sqrt ha_pos_sq.le] at h1
      have hδ_eps : 2 * ‖ξ‖ * δ ≤ ε := by
        have hle : δ ≤ ε / (2 * ‖ξ‖ + 1) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
        rw [mul_div_cancel₀ ε hden_pos.ne'] at hmul
        nlinarith
      nlinarith [sq_nonneg δ]
  calc Real.sqrt (‖ξ‖ ^ 2 + ρ ^ 2)
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = M := Real.sqrt_sq hM_nn

/-- Additive $\ell_1$ dual-norm bound `‖meritCovector ρ ξ‖ ≤ ‖ξ‖ + |ρ|` on `WithLp 2 (E × ℝ)`. -/
theorem norm_meritCovector_le (ρ : ℝ) (ξ : E →L[ℝ] ℝ) :
    ‖meritCovector ρ ξ‖ ≤ ‖ξ‖ + |ρ| := by
  refine (norm_meritCovector_le_sqrt ρ ξ).trans ?_
  have hnn : 0 ≤ ‖ξ‖ + |ρ| := add_nonneg (norm_nonneg ξ) (abs_nonneg ρ)
  calc Real.sqrt (‖ξ‖ ^ 2 + ρ ^ 2)
      ≤ Real.sqrt ((‖ξ‖ + |ρ|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← sq_abs ρ]
        nlinarith [norm_nonneg ξ, abs_nonneg ρ]
    _ = ‖ξ‖ + |ρ| := Real.sqrt_sq hnn

variable (E) in
/-- Continuous linear equivalence `z ↦ (z.fst, (√2)⁻¹ * z.snd)` between `WithLp 2 (E × ℝ)` and
`E × ℝ` intertwining `meritF f` with `VariationalAnalysis.addAbsRpow f 2`. -/
noncomputable def scaleHalfSqrtCLE : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ where
  toFun z := (z.fst, (Real.sqrt 2)⁻¹ * z.snd)
  invFun p := WithLp.toLp 2 (p.1, Real.sqrt 2 * p.2)
  left_inv z := by
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl ?_
    change Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * z.snd) = z.snd
    rw [← mul_assoc, mul_inv_cancel₀ hrt, one_mul]
  right_inv p := by
    have hrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
    refine Prod.ext rfl ?_
    change (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * p.2) = p.2
    rw [← mul_assoc, inv_mul_cancel₀ hrt, one_mul]
  map_add' z₁ z₂ := by ext <;> simp [mul_add]
  map_smul' c z := by ext <;> simp [mul_left_comm]
  continuous_toFun :=
    (WithLp.continuous_fst 2 E ℝ).prodMk (continuous_const.mul (WithLp.continuous_snd 2 E ℝ))
  continuous_invFun :=
    (WithLp.prod_continuous_toLp 2 E ℝ).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))

/-- Definitional unfolding of `scaleHalfSqrtCLE` on elements. -/
theorem scaleHalfSqrtCLE_def (z : WithLp 2 (E × ℝ)) :
    scaleHalfSqrtCLE E z = (z.fst, (Real.sqrt 2)⁻¹ * z.snd) := rfl

@[simp, grind =]
theorem scaleHalfSqrtCLE_apply (u : E) (ρ : ℝ) :
    scaleHalfSqrtCLE E (WithLp.toLp 2 (u, ρ)) = (u, (Real.sqrt 2)⁻¹ * ρ) := rfl

@[simp, grind =]
theorem scaleHalfSqrtCLE_symm_apply (p : E × ℝ) :
    (scaleHalfSqrtCLE E).symm p = WithLp.toLp 2 (p.1, Real.sqrt 2 * p.2) := rfl

end MeritCovectorAndCLE

section MeritFSubdiffAndKL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ofReal_norm_eq_coe_nnnorm {F_sp : Type*} [SeminormedAddCommGroup F_sp] (v : F_sp) :
    ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma hasFDerivAt_half_snd_sq (z : WithLp 2 (E × ℝ)) :
    HasFDerivAt (fun w : WithLp 2 (E × ℝ) ↦ 1 / 2 * w.snd ^ 2)
      (z.snd • WithLp.sndL 2 ℝ E ℝ) z := by
  have hd_sq : HasDerivAt (fun t : ℝ ↦ 1 / 2 * t ^ 2) z.snd z.snd := by
    have h := (hasDerivAt_pow 2 z.snd).const_mul (1 / 2 : ℝ)
    simpa [show (1 / 2 : ℝ) * ((2 : ℕ) * z.snd ^ (2 - 1)) = z.snd by ring] using h
  exact hd_sq.comp_hasFDerivAt z (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt

private lemma contDiff_half_snd_sq :
    ContDiff ℝ 1 (fun w : WithLp 2 (E × ℝ) ↦ 1 / 2 * w.snd ^ 2) :=
  contDiff_const.mul ((WithLp.sndL 2 ℝ E ℝ).contDiff.pow 2)

/-- Exact characterization of `limitingSubdiff (meritF f) z`: every limiting subgradient of
`meritF f` at `z` has the separable form `meritCovector z.snd ξ` with `ξ ∈ limitingSubdiff f z.fst`.
-/
theorem mem_limitingSubdiff_meritF_iff {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    {ζ : WithLp 2 (E × ℝ) →L[ℝ] ℝ} :
    ζ ∈ limitingSubdiff (meritF f) z ↔
      ∃ ξ ∈ limitingSubdiff f z.fst, ζ = meritCovector z.snd ξ := by
  have hmerit_eq : meritF f =
      fun w : WithLp 2 (E × ℝ) ↦ f w.fst + ((1 / 2 * w.snd ^ 2 : ℝ) : EReal) := rfl
  rw [hmerit_eq, mem_limitingSubdiff_withLp_fst_add_coe_iff contDiff_half_snd_sq.contDiffAt,
    (hasFDerivAt_half_snd_sq z).fderiv]
  let inlLp : E →L[ℝ] WithLp 2 (E × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ)).comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  let inrLp : ℝ →L[ℝ] WithLp 2 (E × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm : E × ℝ →L[ℝ] WithLp 2 (E × ℝ)).comp
      (ContinuousLinearMap.inr ℝ E ℝ)
  change (ζ - z.snd • WithLp.sndL 2 ℝ E ℝ).comp inlLp ∈ limitingSubdiff f z.fst ∧
      ζ.comp inrLp = (z.snd • WithLp.sndL 2 ℝ E ℝ).comp inrLp ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    have hcomp_inl : (ζ - z.snd • WithLp.sndL 2 ℝ E ℝ).comp inlLp = ζ.comp inlLp := by
      ext u; simp [inlLp]
    rw [hcomp_inl] at h₁
    refine ⟨ζ.comp inlLp, h₁, ?_⟩
    ext w
    have hw_split : w = inlLp w.fst + inrLp w.snd := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [inlLp, inrLp]
    have hinr_val : ζ (inrLp w.snd) = z.snd * w.snd := by
      have hval := DFunLike.congr_fun h₂ w.snd
      simpa [inrLp] using hval
    conv_lhs => rw [hw_split]
    rw [map_add, hinr_val]
    rfl
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, ?_⟩
    · have heq : (meritCovector z.snd ξ - z.snd • WithLp.sndL 2 ℝ E ℝ).comp inlLp = ξ := by
        ext u; simp [inlLp]
      rwa [heq]
    · apply ContinuousLinearMap.ext
      intro t
      simp [inrLp]

/-- Componentwise membership characterization for `meritCovector ρ ξ` in
`limitingSubdiff (meritF f) z`. -/
theorem meritCovector_mem_limitingSubdiff_meritF_iff {f : E → EReal}
    {z : WithLp 2 (E × ℝ)} {ρ : ℝ} {ξ : E →L[ℝ] ℝ} :
    meritCovector ρ ξ ∈ limitingSubdiff (meritF f) z ↔
      ξ ∈ limitingSubdiff f z.fst ∧ ρ = z.snd := by
  rw [mem_limitingSubdiff_meritF_iff]
  constructor
  · rintro ⟨ξ', hξ', heq⟩
    have hξ_eq : ξ = ξ' := by
      ext u
      have hu := DFunLike.congr_fun heq (WithLp.toLp 2 (u, 0))
      simpa using hu
    have hρ_eq : ρ = z.snd := by
      have h1 := DFunLike.congr_fun heq (WithLp.toLp 2 (0, 1))
      simpa using h1
    exact ⟨hξ_eq ▸ hξ', hρ_eq⟩
  · rintro ⟨hξ, rfl⟩
    exact ⟨ξ, hξ, rfl⟩

/-- Any primal limiting subgradient `ξ ∈ limitingSubdiff f z.fst` lifts to
`meritCovector z.snd ξ ∈ limitingSubdiff (meritF f) z`. -/
theorem meritCovector_mem_limitingSubdiff_meritF {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ limitingSubdiff f z.fst) :
    meritCovector z.snd ξ ∈ limitingSubdiff (meritF f) z :=
  meritCovector_mem_limitingSubdiff_meritF_iff.2 ⟨hξ, rfl⟩

/-- Exact stationarity equivalence for `meritF f`: `z` is stationary for `meritF f` if and only if
`z.fst` is stationary for `f` and `z.snd = 0`. -/
theorem isStationaryPoint_meritF_iff {f : E → EReal} {z : WithLp 2 (E × ℝ)} :
    IsStationaryPoint (meritF f) z ↔ IsStationaryPoint f z.fst ∧ z.snd = 0 := by
  have hzero : (0 : WithLp 2 (E × ℝ) →L[ℝ] ℝ) = meritCovector 0 0 := by ext w; simp
  rw [isStationaryPoint_iff, hzero, meritCovector_mem_limitingSubdiff_meritF_iff,
    isStationaryPoint_iff, eq_comm]

/-- Pointwise lazy-slope upper bound for `meritF f`: for every `ξ ∈ limitingSubdiff f z.fst`,
`lazySlope (meritF f) z ≤ ENNReal.ofReal (‖ξ‖ + |z.snd|)`. -/
theorem lazySlope_meritF_le_of_mem {f : E → EReal} {z : WithLp 2 (E × ℝ)} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff f z.fst) :
    lazySlope (meritF f) z ≤ ENNReal.ofReal (‖ξ‖ + |z.snd|) :=
  (lazySlope_le_ofReal_of_mem (meritCovector_mem_limitingSubdiff_meritF hξ)).trans
    (ENNReal.ofReal_le_ofReal (norm_meritCovector_le z.snd ξ))

/-- Additive lazy-slope upper bound `lazySlope (meritF f) z ≤ lazySlope f z.fst + ofReal |z.snd|`.
-/
theorem lazySlope_meritF_le (f : E → EReal) (z : WithLp 2 (E × ℝ)) :
    lazySlope (meritF f) z ≤ lazySlope f z.fst + ENNReal.ofReal |z.snd| := by
  rw [← tsub_le_iff_right, lazySlope_def]
  refine le_sInf ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  dsimp only
  rw [tsub_le_iff_right, ← ofReal_norm_eq_coe_nnnorm,
    ← ENNReal.ofReal_add (norm_nonneg ξ) (abs_nonneg z.snd)]
  exact lazySlope_meritF_le_of_mem hξ

/-- Euclidean lazy-slope upper bound for `meritF f` when `limitingSubdiff f z.fst` is nonempty:
`lazySlope (meritF f) z ≤ ENNReal.ofReal √((lazySlope f z.fst).toReal² + z.snd²)`. -/
theorem lazySlope_meritF_le_sqrt {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    (hne : (limitingSubdiff f z.fst).Nonempty) :
    lazySlope (meritF f) z ≤
      ENNReal.ofReal (Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2)) := by
  have hfin : lazySlope f z.fst ≠ ⊤ := lazySlope_ne_top_iff.2 hne
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hfin_m : lazySlope (meritF f) z ≠ ⊤ :=
    lazySlope_ne_top_iff.2 ⟨_, meritCovector_mem_limitingSubdiff_meritF hξ₀⟩
  rw [← ENNReal.ofReal_toReal hfin_m]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  have hlt : lazySlope f z.fst < ENNReal.ofReal ((lazySlope f z.fst).toReal + δ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  rw [lazySlope_def, sInf_lt_iff] at hlt
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, hξ_lt⟩ := hlt
  dsimp only at hξ_lt
  rw [← ofReal_norm_eq_coe_nnnorm] at hξ_lt
  have hξ_real : ‖ξ‖ < (lazySlope f z.fst).toReal + δ :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hξ_lt
  have hsqrt_le : Real.sqrt (‖ξ‖ ^ 2 + z.snd ^ 2) ≤
      Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) + δ := by
    have hnn_rhs : 0 ≤ Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) + δ := by positivity
    rw [← Real.sqrt_sq hnn_rhs]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ‖ξ‖ ^ 2 ≤ ((lazySlope f z.fst).toReal + δ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ξ]) hξ_real.le
    have h2 : (lazySlope f z.fst).toReal ≤
        Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) := by
      calc (lazySlope f z.fst).toReal
          = Real.sqrt ((lazySlope f z.fst).toReal ^ 2) :=
            (Real.sqrt_sq ENNReal.toReal_nonneg).symm
        _ ≤ Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hsq_rt : Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) ^ 2 =
        (lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [ENNReal.toReal_nonneg (a := lazySlope f z.fst)]
  have hle_m : (lazySlope (meritF f) z).toReal ≤ ‖meritCovector z.snd ξ‖ := by
    have h1 := lazySlope_le_ofReal_of_mem (meritCovector_mem_limitingSubdiff_meritF hξ)
    rw [← ENNReal.ofReal_toReal hfin_m] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h1
  calc (lazySlope (meritF f) z).toReal
      ≤ ‖meritCovector z.snd ξ‖ := hle_m
    _ = Real.sqrt (‖ξ‖ ^ 2 + z.snd ^ 2) := norm_meritCovector_eq_sqrt z.snd ξ
    _ ≤ Real.sqrt ((lazySlope f z.fst).toReal ^ 2 + z.snd ^ 2) + δ := hsqrt_le

private lemma meritF_eq_addAbsRpow_comp_scaleHalfSqrtCLE (f : E → EReal) :
    meritF f = addAbsRpow f 2 ∘ scaleHalfSqrtCLE E := by
  ext z
  rw [meritF_def, Function.comp_apply, scaleHalfSqrtCLE_def, addAbsRpow_apply]
  congr 2
  rw [Real.rpow_two, sq_abs, mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div]

/-- Local subdifferential KL preservation for `meritF f`: if `HasLocalSubdiffKLAt f z.fst`, then
`HasLocalSubdiffKLAt (meritF f) z`. -/
theorem hasLocalSubdiffKLAt_meritF {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    (hf : HasLocalSubdiffKLAt f z.fst) :
    HasLocalSubdiffKLAt (meritF f) z := by
  rw [meritF_eq_addAbsRpow_comp_scaleHalfSqrtCLE,
    hasLocalSubdiffKLAt_comp_continuousLinearEquiv, scaleHalfSqrtCLE_def]
  by_cases hw : (Real.sqrt 2)⁻¹ * z.snd = 0
  · rw [hw]
    exact hasLocalSubdiffKLAt_addAbsRpow_zero hf one_lt_two
  · rcases hasLocalSubdiffKLAt_iff.1 hf with ⟨hbot, htop, -⟩
    exact hasLocalSubdiffKLAt_addAbsRpow_of_ne_zero hw one_lt_two hbot htop

/-- Pointwise KL preservation for `meritF f`: if `HasKLPropertyAt f z.fst`, then
`HasKLPropertyAt (meritF f) z`. -/
theorem hasKLPropertyAt_meritF {f : E → EReal} {z : WithLp 2 (E × ℝ)}
    (hf : HasKLPropertyAt f z.fst) :
    HasKLPropertyAt (meritF f) z :=
  hasKLPropertyAt_iff_hasLocalSubdiffKLAt.2
    (hasLocalSubdiffKLAt_meritF (hasKLPropertyAt_iff_hasLocalSubdiffKLAt.1 hf))

/-- **Global subdifferential KL preservation for `meritF f`**: if `IsSubdiffKLFun f`, then
`IsSubdiffKLFun (meritF f)`. -/
theorem isSubdiffKLFun_meritF {f : E → EReal} (hf : IsSubdiffKLFun f) :
    IsSubdiffKLFun (meritF f) := by
  rw [meritF_eq_addAbsRpow_comp_scaleHalfSqrtCLE, isSubdiffKLFun_comp_continuousLinearEquiv]
  exact isSubdiffKLFun_addAbsRpow hf one_lt_two

/-- **Global KL-function preservation for `meritF f`**: if `IsKLFunction f`, then
`IsKLFunction (meritF f)`. -/
theorem isKLFunction_meritF {f : E → EReal} (hf : IsKLFunction f) :
    IsKLFunction (meritF f) := by
  rw [isKLFunction_iff]
  intro z hz
  exact hasKLPropertyAt_meritF (isKLFunction_iff.1 hf z.fst (mem_effectiveDomain_meritF_iff.1 hz))

end MeritFSubdiffAndKL

/-! ### Benchmark Non-Vacuity Witnesses -/

section BenchmarkWitnesses

/-- Non-vacuity witness: the quadratic potential `t ↦ ½ t²` on `ℝ` yields a proper, lower
semicontinuous augmented merit function `meritF f` on `WithLp 2 (ℝ × ℝ)` satisfying
`IsKLFunction (meritF f)` whose unique stationary point is `(0, 0)`. -/
theorem exists_nontrivial_meritF_isKLFunction :
    ∃ f : ℝ → EReal,
      IsProperPotential (meritF f) ∧
        LowerSemicontinuous (meritF f) ∧
        IsKLFunction (meritF f) ∧
        ∀ z : WithLp 2 (ℝ × ℝ),
          IsStationaryPoint (meritF f) z ↔ z = WithLp.toLp 2 (0, 0) := by
  let q0 : Unit → EReal := fun _ ↦ 0
  have hq0_kl : IsSubdiffKLFun q0 := by
    rw [isSubdiffKLFun_iff]
    intro _ _
    refine hasLocalSubdiffKLAt_iff.2 ⟨EReal.zero_ne_bot, EReal.zero_ne_top,
      Set.univ, Filter.univ_mem, 1, TauCeti.lojasiewiczProfile 1 0,
      satisfiesSubdiffKLOn_iff.2
        ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos ⟨le_rfl, zero_lt_one⟩,
          fun y _ _ _ hyval ↦ ?_⟩⟩
    dsimp only [q0] at hyval
    exact False.elim ((lt_irrefl (0 : ℝ)) (by simpa using hyval.1))
  let e : ℝ ≃L[ℝ] WithLp 2 (Unit × ℝ) :=
    { toFun := fun t ↦ WithLp.toLp 2 ((), t)
      invFun := fun w ↦ w.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ by
        apply WithLp.ofLp_injective 2
        ext; rfl
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2
        ext; rfl
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective 2
        ext; rfl
      continuous_toFun :=
        (WithLp.prod_continuous_toLp 2 Unit ℝ).comp (continuous_const.prodMk continuous_id)
      continuous_invFun := WithLp.continuous_snd 2 Unit ℝ }
  let f : ℝ → EReal := meritF q0 ∘ e
  have hf_bot : ∀ t : ℝ, f t ≠ ⊥ := fun _ ↦ meritF_ne_bot EReal.zero_ne_bot
  have hf_prop : IsProperPotential f :=
    isProperPotential_iff.2 ⟨hf_bot, 0, meritF_ne_top_iff.2 EReal.zero_ne_top⟩
  have hf_lsc : LowerSemicontinuous f :=
    (lowerSemicontinuous_meritF lowerSemicontinuous_const).comp e.continuous
  have hf_kl : IsKLFunction f :=
    (isKLFunction_iff_isSubdiffKLFun hf_bot).2
      ((isSubdiffKLFun_comp_continuousLinearEquiv e).2 (isSubdiffKLFun_meritF hq0_kl))
  have hf_stat : ∀ t : ℝ, IsStationaryPoint f t ↔ t = 0 := fun t ↦ by
    have h0_comp : (0 : ℝ →L[ℝ] ℝ) =
        (0 : WithLp 2 (Unit × ℝ) →L[ℝ] ℝ).comp (e : ℝ →L[ℝ] WithLp 2 (Unit × ℝ)) := by
      ext; rfl
    rw [isStationaryPoint_iff, h0_comp,
      mem_limitingSubdiff_comp_continuousLinearEquiv e, ← isStationaryPoint_iff,
      isStationaryPoint_meritF_iff]
    have hunit_stat : IsStationaryPoint q0 (e t).fst :=
      isStationaryPoint_of_isLocalMin EReal.zero_ne_bot EReal.zero_ne_top
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    exact ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨hunit_stat, ht⟩⟩
  refine ⟨f, isProperPotential_meritF hf_prop, lowerSemicontinuous_meritF hf_lsc,
    isKLFunction_meritF hf_kl, fun z ↦ ?_⟩
  rw [isStationaryPoint_meritF_iff, hf_stat]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hz ↦ by rw [hz]; exact ⟨rfl, rfl⟩⟩
  apply WithLp.ofLp_injective 2
  exact Prod.ext h1 h2

end BenchmarkWitnesses

end Papers.arxiv_2302_07545
