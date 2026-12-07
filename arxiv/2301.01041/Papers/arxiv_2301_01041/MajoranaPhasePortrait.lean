module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarSeparatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Reduced Majorana Equation, Saddle Phase Portrait, and Local Separatrices

This module formalizes the reduced Majorana ordinary differential equation, projected planar
vector field $Y_{\mathrm{red}}$, stationary-point uniqueness, nullcline loci, turning-point
two-branch blowup across the $t$-nullcline, saddle linearization at $(1, 1)$, eigenvalues and
eigenvectors, slope trichotomy, and local real-analytic and $C^1$ stable/unstable separatrices in
standard Lean axioms.

## Main declarations

- **Reduced Majorana ODE and projected vector field**:
  `Papers.arxiv_2301_01041.majoranaG`, `Papers.arxiv_2301_01041.majoranaF`,
  `Papers.arxiv_2301_01041.majoranaFieldYRed`,
  `Papers.arxiv_2301_01041.majoranaFieldYRed_eq_zero_iff`,
  `Papers.arxiv_2301_01041.majoranaFieldYRed_fst_eq_zero_iff`,
  `Papers.arxiv_2301_01041.majoranaFieldYRed_snd_eq_zero_iff`,
  `Papers.arxiv_2301_01041.majorana_tNullcline_turningPoint`,
  `Papers.arxiv_2301_01041.majorana_tNullcline_two_branch_blowup`.
- **Saddle linearization and local analytic separatrices at $(1, 1)$**:
  `Papers.arxiv_2301_01041.majoranaJacobian`,
  `Papers.arxiv_2301_01041.hasFDerivAt_majoranaFieldYRed_one_one`,
  `Papers.arxiv_2301_01041.majoranaJacobian_det`,
  `Papers.arxiv_2301_01041.majoranaJacobian_trace`,
  `Papers.arxiv_2301_01041.majoranaJacobian_charpoly`,
  `Papers.arxiv_2301_01041.majoranaPosEig`, `Papers.arxiv_2301_01041.majoranaNegEig`,
  `Papers.arxiv_2301_01041.majoranaUnstableEigvec`,
  `Papers.arxiv_2301_01041.majoranaStableEigvec`,
  `Papers.arxiv_2301_01041.majoranaUnstableSlope`,
  `Papers.arxiv_2301_01041.majoranaStableSlope`,
  `Papers.arxiv_2301_01041.majoranaA1`,
  `Papers.arxiv_2301_01041.majorana_eigenvalue_and_slope_bounds`,
  `Papers.arxiv_2301_01041.majoranaJacobian_charpoly_eval_eq_zero_iff`,
  `Papers.arxiv_2301_01041.majoranaJacobian_mulVec_eigenvectors`,
  `Papers.arxiv_2301_01041.majorana_slope_quadratic_iff`,
  `Papers.arxiv_2301_01041.majoranaA1_sq_eq`,
  `Papers.arxiv_2301_01041.majorana_slope_trichotomy_at_one`,
  `Papers.arxiv_2301_01041.exists_unique_majorana_analytic_unstable`,
  `Papers.arxiv_2301_01041.exists_unique_majorana_analytic_stable`,
  `Papers.arxiv_2301_01041.eventuallyEq_nhdsWithin_Iio_majorana_unstable`,
  `Papers.arxiv_2301_01041.eventuallyEq_nhdsWithin_Iio_majorana_stable`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041v2`), Section 4.1–4.2:
  - Equations `(eq:tfmaj)`, `(eq:tfYred)`, `(eq:dynsysYred)` and stationary-point/nullcline/turning
    point analysis (lines 851–905, 1041–1047): Section 1 below.
  - Saddle Jacobian `J`, eigenvalues `-7 ± √73`, eigenvectors, and uniqueness of the two local
    invariant-manifold slopes at `(1, 1)` (lines 914–922, 965–988, 1049–1053): Section 2 below.
-/

@[expose] public section

open Filter Function Matrix Metric Polynomial Set Topology
open scoped ContDiff Nat NNReal

namespace Papers.arxiv_2301_01041


/-! ### 1. Reduced Majorana Equation, Vector Field, Nullclines, and Turning Points -/

/-- Left-hand multiplier `G(t, v) = 1 - t ^ 2 * v` of the reduced Majorana equation
`(1 - t ^ 2 * v) * dv/dt = 8 * (t * v ^ 2 - 1)`. -/
def majoranaG (p : ℝ × ℝ) : ℝ :=
  1 - p.1 ^ 2 * p.2

theorem majoranaG_def (p : ℝ × ℝ) : majoranaG p = 1 - p.1 ^ 2 * p.2 := rfl

@[simp, grind =]
theorem majoranaG_apply (t v : ℝ) : majoranaG (t, v) = 1 - t ^ 2 * v := rfl

/-- Right-hand side `F(t, v) = 8 * (t * v ^ 2 - 1)` of the reduced Majorana equation
`(1 - t ^ 2 * v) * dv/dt = 8 * (t * v ^ 2 - 1)`. -/
def majoranaF (p : ℝ × ℝ) : ℝ :=
  8 * (p.1 * p.2 ^ 2 - 1)

theorem majoranaF_def (p : ℝ × ℝ) : majoranaF p = 8 * (p.1 * p.2 ^ 2 - 1) := rfl

@[simp, grind =]
theorem majoranaF_apply (t v : ℝ) : majoranaF (t, v) = 8 * (t * v ^ 2 - 1) := rfl

/-- Projected planar vector field `Y_red(t, v) = (t ^ 2 * v - 1, 8 * (1 - t * v ^ 2))` spanning the
projected Vessiot distribution of the reduced Majorana equation. -/
def majoranaFieldYRed (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 ^ 2 * p.2 - 1, 8 * (1 - p.1 * p.2 ^ 2))

theorem majoranaFieldYRed_def (p : ℝ × ℝ) :
    majoranaFieldYRed p = (p.1 ^ 2 * p.2 - 1, 8 * (1 - p.1 * p.2 ^ 2)) := rfl

@[simp, grind =]
theorem majoranaFieldYRed_apply (t v : ℝ) :
    majoranaFieldYRed (t, v) = (t ^ 2 * v - 1, 8 * (1 - t * v ^ 2)) := rfl

@[simp, grind =]
theorem majoranaFieldYRed_fst (p : ℝ × ℝ) :
    (majoranaFieldYRed p).1 = -majoranaG p := by
  simp [majoranaFieldYRed, majoranaG]

@[simp, grind =]
theorem majoranaFieldYRed_snd (p : ℝ × ℝ) :
    (majoranaFieldYRed p).2 = -majoranaF p := by
  simp [majoranaFieldYRed, majoranaF]; ring

/-- The projected Majorana vector field `Y_red` has `(1, 1)` as its unique equilibrium point on all
of `ℝ × ℝ`. -/
theorem majoranaFieldYRed_eq_zero_iff {p : ℝ × ℝ} :
    majoranaFieldYRed p = (0, 0) ↔ p = (1, 1) := by
  rcases p with ⟨t, v⟩
  simp only [majoranaFieldYRed_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    have ht2v : t ^ 2 * v = 1 := by linarith
    have htv2 : t * v ^ 2 = 1 := by linarith
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht] at ht2v
      norm_num at ht2v
    have hv_eq_t : v = t := by
      have hmul : t * (t * v) * (v - t) = 0 := by
        calc t * (t * v) * (v - t)
            = t * (t * v ^ 2) - (t ^ 2 * v) * t := by ring
          _ = t * 1 - 1 * t := by rw [htv2, ht2v]
          _ = 0 := by ring
      have htv_ne : t * (t * v) ≠ 0 := by
        rw [show t * (t * v) = t ^ 2 * v by ring, ht2v]
        exact one_ne_zero
      rcases mul_eq_zero.mp hmul with h | h
      · exact (htv_ne h).elim
      · linarith
    rw [hv_eq_t] at ht2v
    have ht3 : t ^ 3 = 1 := by linear_combination ht2v
    have ht1 : t = 1 := by
      have hfac : (t - 1) * ((t + 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination ht3
      rcases mul_eq_zero.mp hfac with h | h
      · linarith
      · nlinarith [sq_nonneg (t + 1 / 2)]
    exact ⟨ht1, hv_eq_t.trans ht1⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Characterization of the `t`-nullcline (simultaneously the singular locus `1 - t ^ 2 * v = 0`)
of `Y_red`: `(Y_red(t, v)).1 = 0` if and only if `t ≠ 0` and `v = 1 / t ^ 2`. -/
theorem majoranaFieldYRed_fst_eq_zero_iff {t v : ℝ} :
    (majoranaFieldYRed (t, v)).1 = 0 ↔ t ≠ 0 ∧ v = 1 / t ^ 2 := by
  simp only [majoranaFieldYRed_apply]
  constructor
  · intro h
    have ht2v : t ^ 2 * v = 1 := by linarith
    have ht0 : t ≠ 0 := fun ht ↦ by rw [ht] at ht2v; norm_num at ht2v
    exact ⟨ht0, by rw [eq_div_iff (pow_ne_zero 2 ht0)]; linarith⟩
  · rintro ⟨ht0, rfl⟩
    field_simp [ht0]
    ring

/-- Characterization of the `v`-nullcline of `Y_red`: `(Y_red(t, v)).2 = 0` if and only if `0 < t`
and `v = 1 / √t` or `v = -1 / √t`. -/
theorem majoranaFieldYRed_snd_eq_zero_iff {t v : ℝ} :
    (majoranaFieldYRed (t, v)).2 = 0 ↔
      0 < t ∧ (v = 1 / Real.sqrt t ∨ v = -1 / Real.sqrt t) := by
  simp only [majoranaFieldYRed_apply]
  constructor
  · intro h
    have htv2 : t * v ^ 2 = 1 := by linarith
    have ht_pos : 0 < t := by
      rcases lt_trichotomy 0 t with hpos | rfl | hneg
      · exact hpos
      · norm_num at htv2
      · nlinarith [sq_nonneg v]
    have hv2 : v ^ 2 = (1 / Real.sqrt t) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt ht_pos.le, eq_div_iff ht_pos.ne']
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv2 with hv | hv
    · exact ⟨ht_pos, Or.inl hv⟩
    · exact ⟨ht_pos, Or.inr (by rw [hv, neg_div])⟩
  · rintro ⟨ht_pos, rfl | rfl⟩
    · have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      rw [div_pow, one_pow, hsq, mul_one_div_cancel ht_pos.ne', sub_self, mul_zero]
    · have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      rw [div_pow, neg_sq, one_pow, hsq, mul_one_div_cancel ht_pos.ne', sub_self, mul_zero]

private lemma hasDerivAt_fst {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ p s) :
    HasDerivAt (Prod.fst ∘ γ) p.1 s :=
  h.fst

private lemma hasDerivAt_snd {γ : ℝ → ℝ × ℝ} {p : ℝ × ℝ} {s : ℝ} (h : HasDerivAt γ p s) :
    HasDerivAt (Prod.snd ∘ γ) p.2 s :=
  h.snd

/-- **First and second derivatives at a `t`-nullcline crossing**: along any integral curve `γ` of
`majoranaFieldYRed` near `sᵢ` crossing the `t`-nullcline at `(tᵢ, 1 / tᵢ ^ 2)` (`tᵢ ≠ 0`), the
first derivative of `t(s) = (γ s).1` vanishes and its second derivative equals
`8 * (tᵢ ^ 3 - 1) / tᵢ` (nonzero whenever `tᵢ ≠ 1`). -/
theorem majorana_tNullcline_turningPoint {γ : ℝ → ℝ × ℝ} {sᵢ tᵢ : ℝ}
    (hγ : ∀ᶠ s in 𝓝 sᵢ, HasDerivAt γ (majoranaFieldYRed (γ s)) s)
    (ht : (γ sᵢ).1 = tᵢ) (hv : (γ sᵢ).2 = 1 / tᵢ ^ 2) (ht0 : tᵢ ≠ 0) :
    deriv (Prod.fst ∘ γ) sᵢ = 0 ∧
      deriv (deriv (Prod.fst ∘ γ)) sᵢ = 8 * (tᵢ ^ 3 - 1) / tᵢ := by
  have hsᵢ : HasDerivAt γ (majoranaFieldYRed (γ sᵢ)) sᵢ := hγ.self_of_nhds
  have hdfst_at : HasDerivAt (Prod.fst ∘ γ) ((majoranaFieldYRed (γ sᵢ)).1) sᵢ :=
    hasDerivAt_fst hsᵢ
  have hfst0 : (majoranaFieldYRed (γ sᵢ)).1 = 0 := by
    rw [show γ sᵢ = (tᵢ, 1 / tᵢ ^ 2) from Prod.ext ht hv]
    exact majoranaFieldYRed_fst_eq_zero_iff.mpr ⟨ht0, rfl⟩
  refine ⟨hdfst_at.deriv.trans hfst0, ?_⟩
  have hderiv_eq : deriv (Prod.fst ∘ γ) =ᶠ[𝓝 sᵢ] fun s ↦ (γ s).1 ^ 2 * (γ s).2 - 1 := by
    filter_upwards [hγ] with s hs
    exact (hasDerivAt_fst hs).deriv
  rw [hderiv_eq.deriv_eq]
  have hd1 : HasDerivAt (fun s ↦ (γ s).1) 0 sᵢ := by
    change HasDerivAt (Prod.fst ∘ γ) 0 sᵢ
    rwa [← hfst0]
  have hd2 : HasDerivAt (fun s ↦ (γ s).2) (8 * (1 - tᵢ * (1 / tᵢ ^ 2) ^ 2)) sᵢ := by
    change HasDerivAt (Prod.snd ∘ γ) (8 * (1 - tᵢ * (1 / tᵢ ^ 2) ^ 2)) sᵢ
    have h := hasDerivAt_snd hsᵢ
    rwa [show (majoranaFieldYRed (γ sᵢ)).2 = 8 * (1 - tᵢ * (1 / tᵢ ^ 2) ^ 2) by
      rw [show γ sᵢ = (tᵢ, 1 / tᵢ ^ 2) from Prod.ext ht hv]; simp] at h
  have hd_prod : HasDerivAt (fun s ↦ (γ s).1 ^ 2 * (γ s).2 - 1)
      ((2 * (γ sᵢ).1 ^ 1 * 0) * (γ sᵢ).2 + (γ sᵢ).1 ^ 2 * (8 * (1 - tᵢ * (1 / tᵢ ^ 2) ^ 2))) sᵢ :=
    ((hd1.pow 2).mul hd2).sub_const 1
  rw [hd_prod.deriv, ht, hv]
  field_simp [ht0]
  ring

private lemma exists_local_right_inverse_Ioo {f : ℝ → ℝ} {a b y₀ y₁ : ℝ}
    (hab : a < b) (hf_cont : ContinuousOn f (Icc a b))
    (hf_mono : StrictMonoOn f (Icc a b)) (ha : f a = y₀) (hb : f b = y₁) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc y₀ y₁) ∧ StrictMonoOn g (Icc y₀ y₁) ∧
      g y₀ = a ∧ g y₁ = b ∧
      (∀ y ∈ Ioo y₀ y₁, g y ∈ Ioo a b ∧ f (g y) = y) := by
  have hy01 : y₀ < y₁ := by
    rw [← ha, ← hb]
    exact hf_mono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  have hsurj : SurjOn f (Icc a b) (Icc y₀ y₁) := by
    rw [← ha, ← hb]
    exact intermediate_value_Icc hab.le hf_cont
  classical
  let g : ℝ → ℝ := fun y ↦ if hy : y ∈ Icc y₀ y₁ then (hsurj hy).choose else a
  have hg_mem : ∀ y ∈ Icc y₀ y₁, g y ∈ Icc a b ∧ f (g y) = y := fun y hy ↦ by
    dsimp only [g]
    rw [dite_eq_left hy]
    exact ⟨(hsurj hy).choose_spec.1, (hsurj hy).choose_spec.2⟩
  have hg_a : g y₀ = a :=
    hf_mono.injOn (hg_mem y₀ ⟨le_rfl, hy01.le⟩).1 ⟨le_rfl, hab.le⟩
      ((hg_mem y₀ ⟨le_rfl, hy01.le⟩).2.trans ha.symm)
  have hg_b : g y₁ = b :=
    hf_mono.injOn (hg_mem y₁ ⟨hy01.le, le_rfl⟩).1 ⟨hab.le, le_rfl⟩
      ((hg_mem y₁ ⟨hy01.le, le_rfl⟩).2.trans hb.symm)
  have hg_mono : StrictMonoOn g (Icc y₀ y₁) := fun y₁' hy₁' y₂' hy₂' hlt ↦ by
    have h1 := hg_mem y₁' hy₁'
    have h2 := hg_mem y₂' hy₂'
    by_contra! hge
    rcases hge.eq_or_lt with heq | hgt
    · have : y₁' = y₂' := by rw [← h1.2, ← h2.2, heq]
      exact hlt.ne this
    · have : y₂' < y₁' := by
        rw [← h1.2, ← h2.2]
        exact hf_mono h2.1 h1.1 hgt
      exact hlt.not_gt this
  have hg_Ioo : ∀ y ∈ Ioo y₀ y₁, g y ∈ Ioo a b ∧ f (g y) = y := fun y hy ↦ by
    have hmem := hg_mem y (Ioo_subset_Icc_self hy)
    refine ⟨⟨?_, ?_⟩, hmem.2⟩
    · rw [← hg_a]
      exact hg_mono ⟨le_rfl, hy01.le⟩ (Ioo_subset_Icc_self hy) hy.1
    · rw [← hg_b]
      exact hg_mono (Ioo_subset_Icc_self hy) ⟨hy01.le, le_rfl⟩ hy.2
  have hg_cont : ContinuousOn g (Icc y₀ y₁) := by
    intro y hy
    rcases eq_or_lt_of_le hy.1 with hy0_eq | hy0_lt
    · rw [← hy0_eq, continuousWithinAt_Icc_iff_Ici hy01]
      refine hg_mono.continuousWithinAt_right_of_exists_between (Icc_mem_nhdsGE hy01) ?_
      intro c hc
      rw [hg_a] at hc
      let c' := min c b
      have hac' : a < c' := lt_min hc hab
      have hc'_mem : c' ∈ Icc a b := ⟨hac'.le, min_le_right _ _⟩
      have hfc'_mem : f c' ∈ Icc y₀ y₁ := by
        rw [← ha, ← hb]
        exact ⟨hf_mono.monotoneOn ⟨le_rfl, hab.le⟩ hc'_mem hac'.le,
          hf_mono.monotoneOn hc'_mem ⟨hab.le, le_rfl⟩ (min_le_right _ _)⟩
      refine ⟨f c', hfc'_mem, ?_, ?_⟩
      · rw [hg_a, hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
        exact hac'
      · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
        exact min_le_left _ _
    · rcases eq_or_lt_of_le hy.2 with hy1_eq | hy1_gt
      · rw [hy1_eq, continuousWithinAt_Icc_iff_Iic hy01]
        refine hg_mono.continuousWithinAt_left_of_exists_between (Icc_mem_nhdsLE hy01) ?_
        intro c hc
        rw [hg_b] at hc
        let c' := max c a
        have hc'b : c' < b := max_lt hc hab
        have hc'_mem : c' ∈ Icc a b := ⟨le_max_right _ _, hc'b.le⟩
        have hfc'_mem : f c' ∈ Icc y₀ y₁ := by
          rw [← ha, ← hb]
          exact ⟨hf_mono.monotoneOn ⟨le_rfl, hab.le⟩ hc'_mem (le_max_right _ _),
            hf_mono.monotoneOn hc'_mem ⟨hab.le, le_rfl⟩ hc'b.le⟩
        refine ⟨f c', hfc'_mem, ?_, ?_⟩
        · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
          exact le_max_left _ _
        · rw [hg_b, hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
          exact hc'b
      · refine (hg_mono.continuousAt_of_exists_between
          (Icc_mem_nhds hy0_lt hy1_gt) ?_ ?_).continuousWithinAt
        · intro c hc
          let c' := max c a
          have hc'g : c' < g y := max_lt hc (hg_Ioo y ⟨hy0_lt, hy1_gt⟩).1.1
          have hc'_mem : c' ∈ Icc a b :=
            ⟨le_max_right _ _, (hc'g.trans (hg_Ioo y ⟨hy0_lt, hy1_gt⟩).1.2).le⟩
          have hfc'_mem : f c' ∈ Icc y₀ y₁ := by
            rw [← ha, ← hb]
            exact ⟨hf_mono.monotoneOn ⟨le_rfl, hab.le⟩ hc'_mem (le_max_right _ _),
              hf_mono.monotoneOn hc'_mem ⟨hab.le, le_rfl⟩ hc'_mem.2⟩
          refine ⟨f c', hfc'_mem, ?_, ?_⟩
          · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
            exact le_max_left _ _
          · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
            exact hc'g
        · intro c hc
          let c' := min c b
          have hgc' : g y < c' := lt_min hc (hg_Ioo y ⟨hy0_lt, hy1_gt⟩).1.2
          have hc'_mem : c' ∈ Icc a b :=
            ⟨((hg_Ioo y ⟨hy0_lt, hy1_gt⟩).1.1.trans hgc').le, min_le_right _ _⟩
          have hfc'_mem : f c' ∈ Icc y₀ y₁ := by
            rw [← ha, ← hb]
            exact ⟨hf_mono.monotoneOn ⟨le_rfl, hab.le⟩ hc'_mem hc'_mem.1,
              hf_mono.monotoneOn hc'_mem ⟨hab.le, le_rfl⟩ (min_le_right _ _)⟩
          refine ⟨f c', hfc'_mem, ?_, ?_⟩
          · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
            exact hgc'
          · rw [hf_mono.injOn (hg_mem (f c') hfc'_mem).1 hc'_mem (hg_mem (f c') hfc'_mem).2]
            exact min_le_left _ _
  exact ⟨g, hg_cont, hg_mono, hg_a, hg_b, hg_Ioo⟩

/-- **Turning-point splitting into two `C^1` solution branches on `(tᵢ - ε, tᵢ)`**:
when an integral curve `γ` of `majoranaFieldYRed` crosses the `t`-nullcline at `(tᵢ, 1 / tᵢ ^ 2)`
with `0 < tᵢ < 1`, `t(s) = (γ s).1` attains a strict local maximum at `sᵢ` (`t'(s) > 0` before `sᵢ`
and `t'(s) < 0` after `sᵢ`), splitting the trajectory near `sᵢ` into two distinct `C^1` solution
graphs `v₁, v₂` of `(1 - t ^ 2 * v) * v'(t) = 8 * (t * v ^ 2 - 1)` on `(tᵢ - ε, tᵢ)` with
`v₁ t < 1 / tᵢ ^ 2 < v₂ t`, `v_k(t) → 1 / tᵢ ^ 2`, and `|v_k'(t)| → +∞` as `t → tᵢ⁻`. -/
theorem majorana_tNullcline_two_branch_blowup {γ : ℝ → ℝ × ℝ} {sᵢ tᵢ : ℝ}
    (hγ : ∀ᶠ s in 𝓝 sᵢ, HasDerivAt γ (majoranaFieldYRed (γ s)) s)
    (ht : (γ sᵢ).1 = tᵢ) (hv : (γ sᵢ).2 = 1 / tᵢ ^ 2)
    (ht_pos : 0 < tᵢ) (ht_lt : tᵢ < 1) :
    (∃ δ > 0,
      (∀ s ∈ Ioo (sᵢ - δ) sᵢ, 0 < deriv (Prod.fst ∘ γ) s) ∧
      (∀ s ∈ Ioo sᵢ (sᵢ + δ), deriv (Prod.fst ∘ γ) s < 0) ∧
      (∀ s ∈ Ioo (sᵢ - δ) (sᵢ + δ), s ≠ sᵢ → (γ s).1 < tᵢ)) ∧
    ∃ ε > 0, ∃ v₁ v₂ : ℝ → ℝ,
      ContDiffOn ℝ 1 v₁ (Ioo (tᵢ - ε) tᵢ) ∧
      ContDiffOn ℝ 1 v₂ (Ioo (tᵢ - ε) tᵢ) ∧
      (∀ t ∈ Ioo (tᵢ - ε) tᵢ,
        v₁ t < 1 / tᵢ ^ 2 ∧ 1 / tᵢ ^ 2 < v₂ t ∧
        majoranaG (t, v₁ t) * deriv v₁ t = majoranaF (t, v₁ t) ∧
        majoranaG (t, v₂ t) * deriv v₂ t = majoranaF (t, v₂ t)) ∧
      Tendsto v₁ (𝓝[<] tᵢ) (𝓝 (1 / tᵢ ^ 2)) ∧
      Tendsto v₂ (𝓝[<] tᵢ) (𝓝 (1 / tᵢ ^ 2)) ∧
      Tendsto (fun t ↦ |deriv v₁ t|) (𝓝[<] tᵢ) atTop ∧
      Tendsto (fun t ↦ |deriv v₂ t|) (𝓝[<] tᵢ) atTop := by
  have hturn := majorana_tNullcline_turningPoint hγ ht hv ht_pos.ne'
  have hd2_neg : deriv (deriv (Prod.fst ∘ γ)) sᵢ < 0 := by
    rw [hturn.2]
    have ht3 : tᵢ ^ 3 - 1 < 0 := by
      have : tᵢ ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ ht_lt ht_pos.le (by decide)
      linarith
    exact div_neg_of_neg_of_pos (by linarith) ht_pos
  have hv_snd_neg : (majoranaFieldYRed (γ sᵢ)).2 < 0 := by
    rw [show γ sᵢ = (tᵢ, 1 / tᵢ ^ 2) from Prod.ext ht hv]
    simp only [majoranaFieldYRed_apply]
    have h1 : tᵢ * (1 / tᵢ ^ 2) ^ 2 = 1 / tᵢ ^ 3 := by field_simp [ht_pos.ne']
    rw [h1]
    have ht3_pos : 0 < tᵢ ^ 3 := pow_pos ht_pos 3
    have ht3_lt : tᵢ ^ 3 < 1 := by
      simpa using pow_lt_pow_left₀ ht_lt ht_pos.le (by decide : 3 ≠ 0)
    have hgt1 : 1 < 1 / tᵢ ^ 3 := (one_lt_div ht3_pos).mpr ht3_lt
    linarith
  have hd_fst_at : HasDerivAt (deriv (Prod.fst ∘ γ))
      (deriv (deriv (Prod.fst ∘ γ)) sᵢ) sᵢ := by
    have hderiv_eq : deriv (Prod.fst ∘ γ) =ᶠ[𝓝 sᵢ] fun s ↦ (γ s).1 ^ 2 * (γ s).2 - 1 := by
      filter_upwards [hγ] with s hs
      exact (hasDerivAt_fst hs).deriv
    have hsᵢ : HasDerivAt γ (majoranaFieldYRed (γ sᵢ)) sᵢ := hγ.self_of_nhds
    have hdiff : DifferentiableAt ℝ (fun s ↦ (γ s).1 ^ 2 * (γ s).2 - 1) sᵢ :=
      (((hasDerivAt_fst hsᵢ).differentiableAt.pow 2).mul
        (hasDerivAt_snd hsᵢ).differentiableAt).sub_const 1
    exact (hdiff.hasDerivAt.congr_of_eventuallyEq hderiv_eq).congr_deriv hderiv_eq.deriv_eq.symm
  have hsl_tend : Tendsto (fun s ↦ deriv (Prod.fst ∘ γ) s / (s - sᵢ))
      (𝓝[≠] sᵢ) (𝓝 (deriv (deriv (Prod.fst ∘ γ)) sᵢ)) := by
    have h := hd_fst_at.tendsto_slope_zero
    have hmap : Tendsto (fun s ↦ s - sᵢ) (𝓝[≠] sᵢ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_sub_right sᵢ).tendsto sᵢ |>.mono_left nhdsWithin_le_nhds |>.mono_right
          (by rw [sub_self])) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_ne_zero.mpr hs
    have hc := h.comp hmap
    refine hc.congr fun s ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
    rw [add_sub_cancel, hturn.1, sub_zero]
  have hsl_neg : ∀ᶠ s in 𝓝[≠] sᵢ, deriv (Prod.fst ∘ γ) s / (s - sᵢ) < 0 :=
    hsl_tend.eventually (gt_mem_nhds hd2_neg)
  have hγ_cont : ContinuousAt γ sᵢ := hγ.self_of_nhds.continuousAt
  have hvsnd_ev : ∀ᶠ s in 𝓝 sᵢ, (majoranaFieldYRed (γ s)).2 < (majoranaFieldYRed (γ sᵢ)).2 / 2 := by
    have hcontY : Continuous majoranaFieldYRed := by
      unfold majoranaFieldYRed; fun_prop
    exact ((continuous_snd.comp hcontY).continuousAt.comp hγ_cont).eventually
      (gt_mem_nhds (show (majoranaFieldYRed (γ sᵢ)).2 < (majoranaFieldYRed (γ sᵢ)).2 / 2 by
        linarith))
  obtain ⟨δ₁, hδ₁, hball_γ⟩ := Metric.eventually_nhds_iff_ball.mp (hγ.and hvsnd_ev)
  obtain ⟨δ₂, hδ₂, hball_sl⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hsl_neg)
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hδ_lt1 : δ < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
  have hδ_lt2 : δ < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
  have hmem1 : ∀ s ∈ Icc (sᵢ - δ) (sᵢ + δ), s ∈ ball sᵢ δ₁ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hmem2 : ∀ s ∈ Icc (sᵢ - δ) (sᵢ + δ), s ∈ ball sᵢ δ₂ := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hdfst_pos : ∀ s ∈ Ioo (sᵢ - δ) sᵢ, 0 < deriv (Prod.fst ∘ γ) s := fun s hs ↦ by
    have hsl := hball_sl s (hmem2 s ⟨hs.1.le, hs.2.le.trans (by linarith)⟩) hs.2.ne
    have hneg : s - sᵢ < 0 := sub_neg.mpr hs.2
    have := mul_pos_of_neg_of_neg hsl hneg
    rwa [div_mul_cancel₀ _ hneg.ne] at this
  have hdfst_neg : ∀ s ∈ Ioo sᵢ (sᵢ + δ), deriv (Prod.fst ∘ γ) s < 0 := fun s hs ↦ by
    have hsl := hball_sl s (hmem2 s ⟨(by linarith : sᵢ - δ ≤ sᵢ).trans hs.1.le, hs.2.le⟩) hs.1.ne'
    have hpos : 0 < s - sᵢ := sub_pos.mpr hs.1
    have := mul_neg_of_neg_of_pos hsl hpos
    rwa [div_mul_cancel₀ _ hpos.ne'] at this
  have hγ_Icc : ∀ s ∈ Icc (sᵢ - δ) (sᵢ + δ), HasDerivAt γ (majoranaFieldYRed (γ s)) s :=
    fun s hs ↦ (hball_γ s (hmem1 s hs)).1
  have htf_cont_L : ContinuousOn (Prod.fst ∘ γ) (Icc (sᵢ - δ) sᵢ) := fun s hs ↦
    (hasDerivAt_fst (hγ_Icc s ⟨hs.1, hs.2.trans (by linarith)⟩)).continuousAt.continuousWithinAt
  have htf_cont_R : ContinuousOn (Prod.fst ∘ γ) (Icc sᵢ (sᵢ + δ)) := fun s hs ↦
    (hasDerivAt_fst
      (hγ_Icc s ⟨(by linarith : sᵢ - δ ≤ sᵢ).trans hs.1, hs.2⟩)).continuousAt.continuousWithinAt
  have hmono_L : StrictMonoOn (Prod.fst ∘ γ) (Icc (sᵢ - δ) sᵢ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) htf_cont_L
      (fun s hs ↦ hdfst_pos s (by rwa [interior_Icc] at hs))
  have hanti_R : StrictAntiOn (Prod.fst ∘ γ) (Icc sᵢ (sᵢ + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) htf_cont_R
      (fun s hs ↦ hdfst_neg s (by rwa [interior_Icc] at hs))
  have hmax : ∀ s ∈ Ioo (sᵢ - δ) (sᵢ + δ), s ≠ sᵢ → (γ s).1 < tᵢ := fun s hs hne ↦ by
    rcases hne.lt_or_gt with hlt | hgt
    · simpa [ht] using hmono_L ⟨hs.1.le, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · simpa [ht] using hanti_R ⟨le_rfl, by linarith⟩ ⟨hgt.le, hs.2.le⟩ hgt
  refine ⟨⟨δ, hδ_pos, hdfst_pos, hdfst_neg, hmax⟩, ?_⟩
  have hvsnd_anti : StrictAntiOn (Prod.snd ∘ γ) (Icc (sᵢ - δ) (sᵢ + δ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun s hs ↦ (hasDerivAt_snd (hγ_Icc s hs)).continuousAt.continuousWithinAt) (fun s hs ↦ ?_)
    have hs' : s ∈ Icc (sᵢ - δ) (sᵢ + δ) := interior_subset hs
    rw [(hasDerivAt_snd (hγ_Icc s hs')).deriv]
    linarith [(hball_γ s (hmem1 s hs')).2]
  let tL := (γ (sᵢ - δ)).1; let tR := (γ (sᵢ + δ)).1
  have htL_lt : tL < tᵢ := by
    simpa [tL, ht] using hmono_L ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have htR_lt : tR < tᵢ := by
    simpa [tR, ht] using hanti_R ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  obtain ⟨σL, hσL_cont, _, _, hσL_b, hσL_Ioo⟩ :=
    exists_local_right_inverse_Ioo (y₀ := tL) (y₁ := tᵢ)
      (by linarith : sᵢ - δ < sᵢ) htf_cont_L hmono_L rfl ht
  have htf_cont_R' : ContinuousOn (fun u ↦ (γ (2 * sᵢ - u)).1) (Icc (sᵢ - δ) sᵢ) :=
    htf_cont_R.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmono_R' : StrictMonoOn (fun u ↦ (γ (2 * sᵢ - u)).1) (Icc (sᵢ - δ) sᵢ) :=
    fun u₁ hu₁ u₂ hu₂ hlt ↦ hanti_R ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
      ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩ (by linarith)
  obtain ⟨σR0, hσR0_cont, _, _, hσR0_b, hσR0_Ioo⟩ :=
    exists_local_right_inverse_Ioo (y₀ := tR) (y₁ := tᵢ)
      (by linarith : sᵢ - δ < sᵢ) htf_cont_R' hmono_R'
      (by dsimp [tR]; rw [show 2 * sᵢ - (sᵢ - δ) = sᵢ + δ by ring])
      (by rw [show 2 * sᵢ - sᵢ = sᵢ by ring, ht])
  let σR : ℝ → ℝ := fun t ↦ 2 * sᵢ - σR0 t
  let ε : ℝ := min (tᵢ - tL) (tᵢ - tR)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr htL_lt) (sub_pos.mpr htR_lt)
  have hsubL : Ioo (tᵢ - ε) tᵢ ⊆ Ioo tL tᵢ := fun t ht' ↦
    ⟨by linarith [ht'.1, min_le_left (tᵢ - tL) (tᵢ - tR)], ht'.2⟩
  have hsubR : Ioo (tᵢ - ε) tᵢ ⊆ Ioo tR tᵢ := fun t ht' ↦
    ⟨by linarith [ht'.1, min_le_right (tᵢ - tL) (tᵢ - tR)], ht'.2⟩
  have hbranch : ∀ σ : ℝ → ℝ,
      (∀ t ∈ Ioo (tᵢ - ε) tᵢ, ContinuousAt σ t) →
      (∀ t ∈ Ioo (tᵢ - ε) tᵢ, σ t ∈ Icc (sᵢ - δ) (sᵢ + δ) ∧ σ t ≠ sᵢ ∧ (γ (σ t)).1 = t) →
      Tendsto σ (𝓝[<] tᵢ) (𝓝 sᵢ) →
      let u := fun t ↦ (γ (σ t)).2
      ContDiffOn ℝ 1 u (Ioo (tᵢ - ε) tᵢ) ∧
        (∀ t ∈ Ioo (tᵢ - ε) tᵢ, majoranaG (t, u t) * deriv u t = majoranaF (t, u t)) ∧
        Tendsto u (𝓝[<] tᵢ) (𝓝 (1 / tᵢ ^ 2)) ∧
        Tendsto (fun t ↦ |deriv u t|) (𝓝[<] tᵢ) atTop := by
    intro σ hσ_ca hσ_mem hσ_lim u
    have hdf_ne : ∀ t ∈ Ioo (tᵢ - ε) tᵢ, deriv (Prod.fst ∘ γ) (σ t) ≠ 0 := fun t ht' ↦ by
      rcases (hσ_mem t ht').2.1.lt_or_gt with hlt | hgt
      · exact (hdfst_pos (σ t) ⟨(lt_of_le_of_ne (hσ_mem t ht').1.1 fun heq ↦ by
          have := (hσ_mem t ht').2.2; rw [← heq] at this
          linarith [(hsubL ht').1]), hlt⟩).ne'
      · exact (hdfst_neg (σ t) ⟨hgt, lt_of_le_of_ne (hσ_mem t ht').1.2 fun heq ↦ by
          have := (hσ_mem t ht').2.2; rw [heq] at this
          linarith [(hsubR ht').1]⟩).ne
    have hσ_der : ∀ t ∈ Ioo (tᵢ - ε) tᵢ,
        HasDerivAt σ (deriv (Prod.fst ∘ γ) (σ t))⁻¹ t := fun t ht' ↦ by
      have hdf := (hasDerivAt_fst (hγ_Icc (σ t) (hσ_mem t ht').1)).differentiableAt.hasDerivAt
      refine hdf.of_local_left_inverse (hσ_ca t ht') (hdf_ne t ht') ?_
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with y hy
      exact (hσ_mem y hy).2.2
    have hu_der : ∀ t ∈ Ioo (tᵢ - ε) tᵢ,
        HasDerivAt u ((majoranaFieldYRed (t, u t)).2 / (majoranaFieldYRed (t, u t)).1) t := by
      intro t ht'
      have hdγ := hγ_Icc (σ t) (hσ_mem t ht').1
      have hpair : γ (σ t) = (t, u t) := Prod.ext (hσ_mem t ht').2.2 rfl
      have hdf1 : deriv (Prod.fst ∘ γ) (σ t) = (majoranaFieldYRed (t, u t)).1 := by
        rw [(hasDerivAt_fst hdγ).deriv, hpair]
      have hcomp := (hasDerivAt_snd hdγ).comp t (hσ_der t ht')
      rwa [hpair, hdf1, ← div_eq_mul_inv] at hcomp
    have hu_ne : ∀ t ∈ Ioo (tᵢ - ε) tᵢ, (majoranaFieldYRed (t, u t)).1 ≠ 0 := fun t ht' ↦ by
      have hpair : γ (σ t) = (t, u t) := Prod.ext (hσ_mem t ht').2.2 rfl
      rw [← hpair, ← (hasDerivAt_fst (hγ_Icc (σ t) (hσ_mem t ht').1)).deriv]
      exact hdf_ne t ht'
    have hu_c1 : ContDiffOn ℝ 1 u (Ioo (tᵢ - ε) tᵢ) := by
      rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
      refine ⟨fun t ht' ↦ (hu_der t ht').differentiableAt.differentiableWithinAt, ?_⟩
      have hcu : ContinuousOn u (Ioo (tᵢ - ε) tᵢ) :=
        fun t ht' ↦ (hu_der t ht').continuousAt.continuousWithinAt
      have hcn : ContinuousOn (fun t ↦ (majoranaFieldYRed (t, u t)).2) (Ioo (tᵢ - ε) tᵢ) := by
        simp only [majoranaFieldYRed_apply]; fun_prop
      have hcd : ContinuousOn (fun t ↦ (majoranaFieldYRed (t, u t)).1) (Ioo (tᵢ - ε) tᵢ) := by
        simp only [majoranaFieldYRed_apply]; fun_prop
      refine (hcn.div hcd hu_ne).congr fun t ht' ↦ ?_
      rw [derivWithin_of_isOpen isOpen_Ioo ht', (hu_der t ht').deriv, Pi.div_apply]
    have hu_ode : ∀ t ∈ Ioo (tᵢ - ε) tᵢ, majoranaG (t, u t) * deriv u t = majoranaF (t, u t) := by
      intro t ht'
      rw [(hu_der t ht').deriv]
      have hne := hu_ne t ht'
      have hg : majoranaG (t, u t) = -(majoranaFieldYRed (t, u t)).1 := by simp
      have hf : majoranaF (t, u t) = -(majoranaFieldYRed (t, u t)).2 := by simp; ring
      rw [hg, hf]; field_simp [hne]
    have hu_lim : Tendsto u (𝓝[<] tᵢ) (𝓝 (1 / tᵢ ^ 2)) := by
      simpa [u, Function.comp_def, hv] using
        ((hasDerivAt_snd hγ.self_of_nhds).continuousAt.tendsto).comp hσ_lim
    have hpair_lim : Tendsto (fun t : ℝ ↦ (t, u t)) (𝓝[<] tᵢ) (𝓝 (tᵢ, 1 / tᵢ ^ 2)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu_lim
    have hcontY : Continuous majoranaFieldYRed := by unfold majoranaFieldYRed; fun_prop
    have hnum_lim : Tendsto (fun t ↦ |(majoranaFieldYRed (t, u t)).2|) (𝓝[<] tᵢ)
        (𝓝 |(majoranaFieldYRed (tᵢ, 1 / tᵢ ^ 2)).2|) :=
      ((continuous_abs.comp (continuous_snd.comp hcontY)).tendsto _).comp hpair_lim
    have hden_lim : Tendsto (fun t ↦ |(majoranaFieldYRed (t, u t)).1|) (𝓝[<] tᵢ) (𝓝 0) :=
      ((show Continuous (fun p : ℝ × ℝ ↦ |(majoranaFieldYRed p).1|) from
          continuous_abs.comp (continuous_fst.comp hcontY)).tendsto' (tᵢ, 1 / tᵢ ^ 2) 0
        (abs_eq_zero.mpr (majoranaFieldYRed_fst_eq_zero_iff.mpr ⟨ht_pos.ne', rfl⟩))).comp hpair_lim
    have hden_pos : Tendsto (fun t ↦ |(majoranaFieldYRed (t, u t)).1|) (𝓝[<] tᵢ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim
        (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith : tᵢ - ε < tᵢ))
          fun t ht' ↦ abs_pos.mpr (hu_ne t ht'))
    have hnum_pos : 0 < |(majoranaFieldYRed (tᵢ, 1 / tᵢ ^ 2)).2| := by
      rw [← show γ sᵢ = (tᵢ, 1 / tᵢ ^ 2) from Prod.ext ht hv]
      exact abs_pos.mpr hv_snd_neg.ne
    have hblow : Tendsto (fun t ↦ |deriv u t|) (𝓝[<] tᵢ) atTop := by
      refine (Filter.Tendsto.pos_mul_atTop hnum_pos hnum_lim
        hden_pos.inv_tendsto_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by linarith : tᵢ - ε < tᵢ)] with t ht'
      rw [Pi.inv_apply, (hu_der t ht').deriv, abs_div, div_eq_mul_inv]
    exact ⟨hu_c1, hu_ode, hu_lim, hblow⟩
  have hσR_lim : Tendsto σR (𝓝[<] tᵢ) (𝓝 sᵢ) := by
    have hc0 : ContinuousWithinAt σR0 (Iic tᵢ) tᵢ :=
      (continuousWithinAt_Icc_iff_Iic htR_lt).mp (hσR0_cont tᵢ ⟨htR_lt.le, le_rfl⟩)
    have hlim0 : Tendsto σR0 (𝓝[<] tᵢ) (𝓝 sᵢ) := by
      simpa [hσR0_b] using hc0.tendsto.mono_left (nhdsWithin_mono tᵢ Iio_subset_Iic_self)
    have hsub := (tendsto_const_nhds (x := 2 * sᵢ)).sub hlim0
    rwa [show 2 * sᵢ - sᵢ = sᵢ by ring] at hsub
  have hσL_lim : Tendsto σL (𝓝[<] tᵢ) (𝓝 sᵢ) := by
    have hc : ContinuousWithinAt σL (Iic tᵢ) tᵢ :=
      (continuousWithinAt_Icc_iff_Iic htL_lt).mp (hσL_cont tᵢ ⟨htL_lt.le, le_rfl⟩)
    simpa [hσL_b] using hc.tendsto.mono_left (nhdsWithin_mono tᵢ Iio_subset_Iic_self)
  obtain ⟨hv₁_c1, hv₁_ode, hv₁_lim, hv₁_blow⟩ := hbranch σR
    (fun t ht' ↦ continuousAt_const.sub
      ((hσR0_cont t (Ioo_subset_Icc_self (hsubR ht'))).continuousAt
        (Icc_mem_nhds (hsubR ht').1 (hsubR ht').2)))
    (fun t ht' ↦ by
      have h0 := hσR0_Ioo t (hsubR ht')
      exact ⟨⟨by linarith [h0.1.2], by linarith [h0.1.1]⟩, by linarith [h0.1.2], h0.2⟩)
    hσR_lim
  obtain ⟨hv₂_c1, hv₂_ode, hv₂_lim, hv₂_blow⟩ := hbranch σL
    (fun t ht' ↦ (hσL_cont t (Ioo_subset_Icc_self (hsubL ht'))).continuousAt
      (Icc_mem_nhds (hsubL ht').1 (hsubL ht').2))
    (fun t ht' ↦ by
      have h0 := hσL_Ioo t (hsubL ht')
      exact ⟨⟨h0.1.1.le, h0.1.2.le.trans (by linarith)⟩, h0.1.2.ne, h0.2⟩)
    hσL_lim
  refine ⟨ε, hε_pos, fun t ↦ (γ (σR t)).2, fun t ↦ (γ (σL t)).2, hv₁_c1, hv₂_c1, ?_,
    hv₁_lim, hv₂_lim, hv₁_blow, hv₂_blow⟩
  intro t ht'
  have h0R := hσR0_Ioo t (hsubR ht')
  have h0L := hσL_Ioo t (hsubL ht')
  have hsᵢ_mem : sᵢ ∈ Icc (sᵢ - δ) (sᵢ + δ) := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, hv₁_ode t ht', hv₂_ode t ht'⟩
  · simpa [hv] using hvsnd_anti hsᵢ_mem
      ⟨by linarith [h0R.1.2], by linarith [h0R.1.1]⟩ (by linarith [h0R.1.2] : sᵢ < σR t)
  · simpa [hv] using hvsnd_anti
      ⟨h0L.1.1.le, h0L.1.2.le.trans (by linarith)⟩ hsᵢ_mem h0L.1.2

/-! ### 2. Saddle Linearization, Eigenvalues, Eigenvectors, and Local Analytic Separatrices -/

/-- Jacobian matrix `J = [[2, 1], [-8, -16]]` of the projected vector field `majoranaFieldYRed`
at the saddle equilibrium `(1, 1)`. -/
def majoranaJacobian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then -8 else -16)

theorem majoranaJacobian_def :
    majoranaJacobian = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then -8 else -16) := rfl

@[simp, grind =] theorem majoranaJacobian_00 : majoranaJacobian 0 0 = 2 := rfl
@[simp, grind =] theorem majoranaJacobian_01 : majoranaJacobian 0 1 = 1 := rfl
@[simp, grind =] theorem majoranaJacobian_10 : majoranaJacobian 1 0 = -8 := rfl
@[simp, grind =] theorem majoranaJacobian_11 : majoranaJacobian 1 1 = -16 := rfl

private lemma hasFDerivAt_majoranaG_one_one :
    HasFDerivAt majoranaG
      ((-2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1, 1) := by
  have hd := (hasFDerivAt_const (1 : ℝ) ((1 : ℝ), (1 : ℝ))).sub
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (1, 1))).pow 2).mul
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (1, 1))))
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p; simp

private lemma hasFDerivAt_majoranaF_one_one :
    HasFDerivAt majoranaF
      ((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1, 1) := by
  have hd := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (1, 1))).mul
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (1, 1))).pow 2)).sub
      (hasFDerivAt_const (1 : ℝ) ((1 : ℝ), (1 : ℝ)))).const_mul (8 : ℝ)
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p; simp; ring

/-- Fréchet derivative of `majoranaFieldYRed` at `(1, 1)` matches the linear action of
`majoranaJacobian` (`(u, v) ↦ (2 u + v, -8 u - 16 v)`). -/
theorem hasFDerivAt_majoranaFieldYRed_one_one :
    HasFDerivAt majoranaFieldYRed
      (((majoranaJacobian 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          majoranaJacobian 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (majoranaJacobian 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          majoranaJacobian 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))) (1, 1) := by
  have h1 := hasFDerivAt_majoranaG_one_one.neg
  have h2 := hasFDerivAt_majoranaF_one_one.neg
  have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ (-majoranaG p, -majoranaF p)) _ (1, 1) :=
    h1.prodMk h2
  have heq : (fun p : ℝ × ℝ ↦ (-majoranaG p, -majoranaF p)) = majoranaFieldYRed := by
    ext p
    · simp [majoranaFieldYRed, majoranaG]
    · simp [majoranaFieldYRed, majoranaF]; ring
  rw [heq] at hprod
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  ext <;> simp <;> ring

/-- Determinant of `majoranaJacobian` is `-24 < 0`, confirming `(1, 1)` is a hyperbolic saddle. -/
theorem majoranaJacobian_det : majoranaJacobian.det = -24 := by
  norm_num [Matrix.det_fin_two]

/-- Trace of `majoranaJacobian` is `-14`. -/
theorem majoranaJacobian_trace : majoranaJacobian.trace = -14 := by
  norm_num [Matrix.trace_fin_two]

/-- Characteristic polynomial of `majoranaJacobian` is `X ^ 2 + 14 X - 24`. -/
theorem majoranaJacobian_charpoly :
    majoranaJacobian.charpoly =
      Polynomial.X ^ 2 + Polynomial.C 14 * Polynomial.X - Polynomial.C 24 := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Fin.isValue,
    RingHom.mapMatrix_apply, Matrix.map_apply, majoranaJacobian_00, majoranaJacobian_11,
    Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, zero_sub,
    majoranaJacobian_01, one_ne_zero, majoranaJacobian_10, map_neg, neg_neg, map_ofNat, map_one]
  ring

/-- Positive (unstable) eigenvalue `-7 + √73` of `majoranaJacobian`. -/
noncomputable def majoranaPosEig : ℝ :=
  -7 + Real.sqrt 73

/-- Negative (stable) eigenvalue `-7 - √73` of `majoranaJacobian`. -/
noncomputable def majoranaNegEig : ℝ :=
  -7 - Real.sqrt 73

/-- Unstable tangent slope `-9 + √73` at `(1, 1)`. -/
noncomputable def majoranaUnstableSlope : ℝ :=
  -9 + Real.sqrt 73

/-- Stable tangent slope `-9 - √73` at `(1, 1)`. -/
noncomputable def majoranaStableSlope : ℝ :=
  -9 - Real.sqrt 73

/-- First Majorana series coefficient `a_1 = 9 - √73 = -majoranaUnstableSlope`. -/
noncomputable def majoranaA1 : ℝ :=
  9 - Real.sqrt 73

/-- Unstable eigenvector `(1, -9 + √73)` of `majoranaJacobian` for `majoranaPosEig`. -/
noncomputable def majoranaUnstableEigvec : Fin 2 → ℝ :=
  ![1, majoranaUnstableSlope]

/-- Stable eigenvector `(1, -9 - √73)` of `majoranaJacobian` for `majoranaNegEig`. -/
noncomputable def majoranaStableEigvec : Fin 2 → ℝ :=
  ![1, majoranaStableSlope]

theorem majoranaPosEig_def : majoranaPosEig = -7 + Real.sqrt 73 := rfl
theorem majoranaNegEig_def : majoranaNegEig = -7 - Real.sqrt 73 := rfl
theorem majoranaUnstableSlope_def : majoranaUnstableSlope = -9 + Real.sqrt 73 := rfl
theorem majoranaStableSlope_def : majoranaStableSlope = -9 - Real.sqrt 73 := rfl
theorem majoranaA1_def : majoranaA1 = 9 - Real.sqrt 73 := rfl

@[simp, grind =]
theorem majoranaA1_eq_neg_unstableSlope : majoranaA1 = -majoranaUnstableSlope := by
  simp [majoranaA1, majoranaUnstableSlope]; ring

private lemma sqrt73_sq : Real.sqrt 73 ^ 2 = 73 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt73_bounds : (17 / 2 : ℝ) < Real.sqrt 73 ∧ Real.sqrt 73 < 9 := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Strict sign and interval bounds for the saddle eigenvalues and characteristic slopes:
`majoranaPosEig > 0`, `majoranaNegEig < 0`, `-1/2 < majoranaUnstableSlope < 0`,
`0 < majoranaA1 < 1/2`, and `majoranaStableSlope < -17`. -/
theorem majorana_eigenvalue_and_slope_bounds :
    0 < majoranaPosEig ∧ majoranaNegEig < 0 ∧
      -1 / 2 < majoranaUnstableSlope ∧ majoranaUnstableSlope < 0 ∧
      0 < majoranaA1 ∧ majoranaA1 < 1 / 2 ∧ majoranaStableSlope < -17 := by
  obtain ⟨hlow, hhigh⟩ := sqrt73_bounds
  simp only [majoranaPosEig, majoranaNegEig, majoranaUnstableSlope, majoranaA1, majoranaStableSlope]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Roots of `majoranaJacobian.charpoly` over `ℝ` are precisely `majoranaPosEig` and
`majoranaNegEig`. -/
theorem majoranaJacobian_charpoly_eval_eq_zero_iff {μ : ℝ} :
    majoranaJacobian.charpoly.eval μ = 0 ↔ μ = majoranaPosEig ∨ μ = majoranaNegEig := by
  rw [majoranaJacobian_charpoly]
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C]
  have hfac : μ ^ 2 + 14 * μ - 24 = (μ - majoranaPosEig) * (μ - majoranaNegEig) := by
    simp only [majoranaPosEig, majoranaNegEig]
    linear_combination sqrt73_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Eigenvector equation `J * e_u = λ_+ • e_u` for `(1, -9 + √73)` and `-7 + √73`, and
`J * e_s = λ_- • e_s` for `(1, -9 - √73)` and `-7 - √73`. -/
theorem majoranaJacobian_mulVec_eigenvectors :
    majoranaJacobian.mulVec majoranaUnstableEigvec = majoranaPosEig • majoranaUnstableEigvec ∧
      majoranaJacobian.mulVec majoranaStableEigvec = majoranaNegEig • majoranaStableEigvec := by
  have hsq := sqrt73_sq
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, majoranaUnstableEigvec,
        majoranaStableEigvec, majoranaPosEig, majoranaNegEig, majoranaUnstableSlope,
        majoranaStableSlope] <;>
      nlinarith [hsq]

/-- Quadratic equation `m ^ 2 + 18 m + 8 = 0` satisfied by the two invariant-manifold slopes
`majoranaUnstableSlope` and `majoranaStableSlope` (equivalently `a_1 ^ 2 - 18 a_1 + 8 = 0`). -/
theorem majorana_slope_quadratic_iff {m : ℝ} :
    m ^ 2 + 18 * m + 8 = 0 ↔ m = majoranaUnstableSlope ∨ m = majoranaStableSlope := by
  have hfac : m ^ 2 + 18 * m + 8 = (m - majoranaUnstableSlope) * (m - majoranaStableSlope) := by
    simp only [majoranaUnstableSlope, majoranaStableSlope]
    linear_combination sqrt73_sq
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Quadratic equation `a_1 ^ 2 - 18 * a_1 + 8 = 0` for `majoranaA1`. -/
theorem majoranaA1_sq_eq : majoranaA1 ^ 2 - 18 * majoranaA1 + 8 = 0 := by
  have h : (-majoranaA1) ^ 2 + 18 * (-majoranaA1) + 8 = 0 :=
    majorana_slope_quadratic_iff.mpr (Or.inl (by simp [majoranaA1, majoranaUnstableSlope]; ring))
  linarith

/-- **Exhaustiveness of the two saddle slopes at `(1, 1)`**: any solution `v : ℝ → ℝ` of the
reduced Majorana ODE `(1 - t ^ 2 * v(t)) * v'(t) = 8 * (t * v(t) ^ 2 - 1)` on `𝓝[<] 1` continuous
within `Iic 1` at `1` with `v 1 = 1` whose derivative `v'(t)` converges to `m` as `t → 1⁻` must
have `m = majoranaUnstableSlope` or `m = majoranaStableSlope` ("there cannot exist any additional
solutions"). -/
theorem majorana_slope_trichotomy_at_one {v : ℝ → ℝ} {m : ℝ}
    (hv_cont : ContinuousWithinAt v (Iic 1) 1) (hv1 : v 1 = 1)
    (hdiff : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ v t ∧
      majoranaG (t, v t) * deriv v t = majoranaF (t, v t))
    (hderiv_lim : Tendsto (deriv v) (𝓝[<] 1) (𝓝 m)) :
    m = majoranaUnstableSlope ∨ m = majoranaStableSlope := by
  obtain ⟨δ₁, hδ₁, hsol_Ioo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hdiff
  obtain ⟨δ₂, hδ₂, _⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hderiv_lim.eventually (Metric.ball_mem_nhds m zero_lt_one))
  have hsl : Tendsto (fun t ↦ (v t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 m) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₃, hδ₃, hε_Ioo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hderiv_lim.eventually (Metric.ball_mem_nhds m (half_pos hε)))
    let b := max δ₁ (max δ₂ δ₃)
    have hb : b < 1 := max_lt hδ₁ (max_lt hδ₂ hδ₃)
    filter_upwards [Ioo_mem_nhdsLT hb] with t ht
    have ht1 : b < t := ht.1
    have ht2 : t < 1 := ht.2
    have hcont_Icc : ContinuousOn v (Icc t 1) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · exact hv_cont.mono Icc_subset_Iic_self
      · exact (hsol_Ioo ⟨(le_max_left _ _).trans_lt
          (lt_of_lt_of_le ht1 hx.1), hlt⟩).1.continuousAt.continuousWithinAt
    have hdiff_Ioo : DifferentiableOn ℝ v (Ioo t 1) := fun x hx ↦
      (hsol_Ioo ⟨(le_max_left _ _).trans_lt (ht1.trans hx.1), hx.2⟩).1.differentiableWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope v ht2 hcont_Icc hdiff_Ioo
    have hc_mem : c ∈ Ioo δ₃ 1 :=
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt (ht1.trans hc.1), hc.2⟩
    have hc_dist : dist (deriv v c) m < ε / 2 := hε_Ioo hc_mem
    have hquot : (v t - 1) / (t - 1) = deriv v c := by
      rw [hv1] at hmv
      have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht2.ne
      have hne' : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht2.ne'
      rw [hmv]; field_simp [hne, hne']; ring
    rw [hquot]
    exact hc_dist.trans (half_lt_self hε)
  have hv_lim : Tendsto v (𝓝[<] 1) (𝓝 1) := by
    simpa [hv1] using hv_cont.tendsto.mono_left (nhdsWithin_mono 1 Iio_subset_Iic_self)
  have hG_div : Tendsto (fun t ↦ majoranaG (t, v t) / (t - 1)) (𝓝[<] 1) (𝓝 (-2 - m)) := by
    have heq : ∀ᶠ t in 𝓝[<] 1, majoranaG (t, v t) / (t - 1) =
        -(t + 1) * v t - (v t - 1) / (t - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t - 1 ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp ht).ne
      simp only [majoranaG_apply]; field_simp [hne]; ring
    refine (Tendsto.sub ?_ hsl).congr' (heq.mono fun _ h ↦ h.symm)
    have ht_lim : Tendsto (fun t : ℝ ↦ -(t + 1)) (𝓝[<] 1) (𝓝 (-2)) :=
      ((show Continuous fun t : ℝ ↦ -(t + 1) by fun_prop).tendsto' 1 (-2) (by norm_num)).mono_left
        nhdsWithin_le_nhds
    simpa using ht_lim.mul hv_lim
  have hF_div : Tendsto (fun t ↦ majoranaF (t, v t) / (t - 1)) (𝓝[<] 1)
      (𝓝 (8 * (1 + 2 * m))) := by
    have heq : ∀ᶠ t in 𝓝[<] 1, majoranaF (t, v t) / (t - 1) =
        8 * (v t ^ 2 + (v t + 1) * ((v t - 1) / (t - 1))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t - 1 ≠ 0 := sub_ne_zero.mpr (mem_Iio.mp ht).ne
      simp only [majoranaF_apply]; field_simp [hne]; ring
    have hinner : Tendsto (fun t ↦ 8 * (v t ^ 2 + (v t + 1) * ((v t - 1) / (t - 1))))
        (𝓝[<] 1) (𝓝 (8 * (1 ^ 2 + (1 + 1) * m))) :=
      tendsto_const_nhds.mul ((hv_lim.pow 2).add ((hv_lim.add tendsto_const_nhds).mul hsl))
    rw [show (8 : ℝ) * (1 ^ 2 + (1 + 1) * m) = 8 * (1 + 2 * m) by ring] at hinner
    exact hinner.congr' (heq.mono fun _ h ↦ h.symm)
  have hlhs : Tendsto (fun t ↦ (majoranaG (t, v t) / (t - 1)) * deriv v t)
      (𝓝[<] 1) (𝓝 ((-2 - m) * m)) := hG_div.mul hderiv_lim
  have hrhs : Tendsto (fun t ↦ (majoranaG (t, v t) / (t - 1)) * deriv v t)
      (𝓝[<] 1) (𝓝 (8 * (1 + 2 * m))) := by
    refine hF_div.congr' ?_
    filter_upwards [hdiff] with t ht
    rw [div_mul_eq_mul_div, ht.2]
  have heq_lim : (-2 - m) * m = 8 * (1 + 2 * m) := tendsto_nhds_unique hlhs hrhs
  exact majorana_slope_quadratic_iff.mp (by linarith)

theorem analyticAt_majoranaF : ∀ p, AnalyticAt ℝ majoranaF p := fun p ↦ by
  unfold majoranaF
  exact analyticAt_const.mul ((analyticAt_fst.mul (analyticAt_snd.pow 2)).sub analyticAt_const)

theorem analyticAt_majoranaG : ∀ p, AnalyticAt ℝ majoranaG p := fun p ↦ by
  unfold majoranaG
  exact analyticAt_const.sub ((analyticAt_fst.pow 2).mul analyticAt_snd)

private lemma majorana_saddle_params_unstable :
    (-1 : ℝ) * majoranaUnstableSlope ^ 2 + (-2 - 16) * majoranaUnstableSlope - 8 = 0 ∧
      (-2 : ℝ) + (-1) * majoranaUnstableSlope ≠ 0 ∧
      ((16 : ℝ) - (-1) * majoranaUnstableSlope) /
        ((-2 : ℝ) + (-1) * majoranaUnstableSlope) < 0 := by
  have hq : majoranaUnstableSlope ^ 2 + 18 * majoranaUnstableSlope + 8 = 0 :=
    majorana_slope_quadratic_iff.mpr (Or.inl rfl)
  have hb := majorana_eigenvalue_and_slope_bounds
  refine ⟨by linarith, by linarith [hb.2.2.1, hb.2.2.2.1], ?_⟩
  exact div_neg_of_pos_of_neg (by linarith [hb.2.2.1]) (by linarith [hb.2.2.1, hb.2.2.2.1])

private lemma majorana_saddle_params_stable :
    (-1 : ℝ) * majoranaStableSlope ^ 2 + (-2 - 16) * majoranaStableSlope - 8 = 0 ∧
      (-2 : ℝ) + (-1) * majoranaStableSlope ≠ 0 ∧
      ((16 : ℝ) - (-1) * majoranaStableSlope) /
        ((-2 : ℝ) + (-1) * majoranaStableSlope) < 0 := by
  have hq : majoranaStableSlope ^ 2 + 18 * majoranaStableSlope + 8 = 0 :=
    majorana_slope_quadratic_iff.mpr (Or.inr rfl)
  have hb := majorana_eigenvalue_and_slope_bounds
  refine ⟨by linarith, by linarith [hb.2.2.2.2.2.2], ?_⟩
  exact div_neg_of_neg_of_pos (by linarith [hb.2.2.2.2.2.2]) (by linarith [hb.2.2.2.2.2.2])

/-- **Local real-analytic existence and germ uniqueness of the unstable Majorana separatrix**:
there exists a real-analytic solution `v` of `(1 - t ^ 2 * v) * v' = 8 * (t * v ^ 2 - 1)` through
`(1, 1)` with slope `majoranaUnstableSlope = -9 + √73`, unique up to equality of germs at `1`. -/
theorem exists_unique_majorana_analytic_unstable :
    ∃ v : ℝ → ℝ, ODE.IsPlanarSingularSol majoranaF majoranaG 1 1 majoranaUnstableSlope v ∧
      ∀ v' : ℝ → ℝ, ODE.IsPlanarSingularSol majoranaF majoranaG 1 1 majoranaUnstableSlope v' →
        v' =ᶠ[𝓝 1] v := by
  obtain ⟨hm, hlam, hsad⟩ := majorana_saddle_params_unstable
  exact ODE.exists_unique_analyticAt_planarSaddle_separatrix
    (analyticAt_majoranaF (1, 1)) (analyticAt_majoranaG (1, 1))
    (by simp [majoranaF]) (by simp [majoranaG])
    hasFDerivAt_majoranaG_one_one hasFDerivAt_majoranaF_one_one hm hlam hsad

/-- **Local real-analytic existence and germ uniqueness of the stable Majorana separatrix**:
there exists a real-analytic solution `v` of `(1 - t ^ 2 * v) * v' = 8 * (t * v ^ 2 - 1)` through
`(1, 1)` with slope `majoranaStableSlope = -9 - √73`, unique up to equality of germs at `1`. -/
theorem exists_unique_majorana_analytic_stable :
    ∃ v : ℝ → ℝ, ODE.IsPlanarSingularSol majoranaF majoranaG 1 1 majoranaStableSlope v ∧
      ∀ v' : ℝ → ℝ, ODE.IsPlanarSingularSol majoranaF majoranaG 1 1 majoranaStableSlope v' →
        v' =ᶠ[𝓝 1] v := by
  obtain ⟨hm, hlam, hsad⟩ := majorana_saddle_params_stable
  exact ODE.exists_unique_analyticAt_planarSaddle_separatrix
    (analyticAt_majoranaF (1, 1)) (analyticAt_majoranaG (1, 1))
    (by simp [majoranaF]) (by simp [majoranaG])
    hasFDerivAt_majoranaG_one_one hasFDerivAt_majoranaF_one_one hm hlam hsad

/-- **Left-sided `C^1` uniqueness at `t = 1⁻` for the unstable Majorana separatrix.** -/
theorem eventuallyEq_nhdsWithin_Iio_majorana_unstable {v₁ v₂ : ℝ → ℝ}
    (hsl₁ : Tendsto (fun t ↦ (v₁ t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaUnstableSlope))
    (hsol₁ : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ v₁ t ∧
      majoranaG (t, v₁ t) * deriv v₁ t = majoranaF (t, v₁ t))
    (hsl₂ : Tendsto (fun t ↦ (v₂ t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaUnstableSlope))
    (hsol₂ : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ v₂ t ∧
      majoranaG (t, v₂ t) * deriv v₂ t = majoranaF (t, v₂ t)) :
    v₁ =ᶠ[𝓝[<] 1] v₂ := by
  obtain ⟨hm, hlam, hsad⟩ := majorana_saddle_params_unstable
  exact ODE.eventuallyEq_nhdsWithin_Iio_of_planarSaddle
    ((analyticAt_majoranaF (1, 1)).contDiffAt.of_le le_top)
    ((analyticAt_majoranaG (1, 1)).contDiffAt.of_le le_top)
    (by simp [majoranaF]) (by simp [majoranaG])
    hasFDerivAt_majoranaG_one_one hasFDerivAt_majoranaF_one_one
    hm hlam hsad hsl₁ hsol₁ hsl₂ hsol₂

/-- **Left-sided `C^1` uniqueness at `t = 1⁻` for the stable Majorana separatrix.** -/
theorem eventuallyEq_nhdsWithin_Iio_majorana_stable {v₁ v₂ : ℝ → ℝ}
    (hsl₁ : Tendsto (fun t ↦ (v₁ t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaStableSlope))
    (hsol₁ : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ v₁ t ∧
      majoranaG (t, v₁ t) * deriv v₁ t = majoranaF (t, v₁ t))
    (hsl₂ : Tendsto (fun t ↦ (v₂ t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaStableSlope))
    (hsol₂ : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ v₂ t ∧
      majoranaG (t, v₂ t) * deriv v₂ t = majoranaF (t, v₂ t)) :
    v₁ =ᶠ[𝓝[<] 1] v₂ := by
  obtain ⟨hm, hlam, hsad⟩ := majorana_saddle_params_stable
  exact ODE.eventuallyEq_nhdsWithin_Iio_of_planarSaddle
    ((analyticAt_majoranaF (1, 1)).contDiffAt.of_le le_top)
    ((analyticAt_majoranaG (1, 1)).contDiffAt.of_le le_top)
    (by simp [majoranaF]) (by simp [majoranaG])
    hasFDerivAt_majoranaG_one_one hasFDerivAt_majoranaF_one_one
    hm hlam hsad hsl₁ hsol₁ hsl₂ hsol₂


end Papers.arxiv_2301_01041
