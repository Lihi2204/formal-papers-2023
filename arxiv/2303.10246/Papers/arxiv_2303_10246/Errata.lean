module

/- Source paper attribution (adapted work):
   Adapted from: P. V. Dovbush, "Generalization of Lohwater-Pommerenke's Theorem",
   arXiv:2303.10246 (v1), https://arxiv.org/abs/2303.10246.
   Copyright (c) 2023 P. V. Dovbush, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Zalcman
public import Papers.arxiv_2303_10246.Basic

import PaperLib.Analysis.SeveralComplexVariables.Marty
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Counterexamples and Remark Witness for `arXiv:2303.10246v1`

This module formalizes counterexamples on canonical open unit balls in `ℂ`, `ℂ¹`, and `ℂ²`
illustrating statement and proof discrepancies in `main.tex`
(`arXiv:2303.10246v1`), together with the remark examples on dimension-two converse failure and
rescaling speeds.

## Main declarations

* `Papers.arxiv_2303_10246.infDist_frontier_ball_zero_one`: exact boundary distance
  `Metric.infDist z (frontier (ball (0 : E) 1)) = 1 - ‖z‖` on the open unit ball of a nontrivial
  complex normed space.
* `Papers.arxiv_2303_10246.not_tendsto_of_isNormalOn_identity_finOne`: counterexample showing that
  for a normal holomorphic function on the unit disc (`f z = z 0`), an oscillating interior sequence
  `p j` with `r j / dist(p j, ∂Ω) → 0` need not yield a locally uniformly convergent rescaled
  sequence.
* `Papers.arxiv_2303_10246.not_exists_subseq_tendsto_const_of_isNormalOn_recip_finOne`:
  counterexample showing that for the normal holomorphic function `f z = (1 - z 0)⁻¹` on the unit
  disc and `p j → ∂Ω` with `r j / dist(p j, ∂Ω) → 0`, no subsequence of `f (p j + r j • ζ)`
  converges locally uniformly to a finite constant.
* `Papers.arxiv_2303_10246.exists_not_isNormalOn_finTwo_ball_with_rescaled_normal`: counterexample
  in `ℂ²` (`f z = z 1 / (1 - z 0)` on `ball 0 1`) which is holomorphic, non-constant, and
  non-normal, yet satisfies `dist(z, ∂Ω) * f^♯(z) ≤ 1`, renders every boundary-distance rescaling
  `f (p j + δ j • ζ)` normal on `ball 0 1`, and admits no Zalcman-type rescaling sequence whose
  scaled domains eventually exhaust `ℂ²`.
* `Papers.arxiv_2303_10246.exists_not_isNormalOn_finTwo_ball_satisfying_LP_conclusion`:
  counterexample in `ℂ²` (`f z = z 1 / (1 - z 0)` on `ball 0 1`) showing that the converse to
  `\label{LP}` fails for `n ≥ 2`: `f` is holomorphic and non-normal on `Ω`, yet for every choice
  of `p j ∈ Ω` and `r j > 0` with `r j / dist(p j, ∂Ω) → 0`, a subsequence of
  `f (p j + r j • ζ)` either converges locally uniformly on `ℂ²` to a finite constant or diverges
  locally uniformly on `ℂ²` to `∞`.
* `Papers.arxiv_2303_10246.remark_lohwater_pommerenke_speed_counterexample`: formalization of the
  remark example on `ball (0 : ℂ) 1` (`f z = z`, `z n = 1 - (n + 2)⁻³`, `ρ n = (n + 2)⁻²`), where
  the rescaled maps converge locally uniformly to `1` while `ρ n / (1 - ‖z n‖) → ∞`.

## Source correspondence

In `main.tex` (`arXiv:2303.10246v1`):

* `\label{LP}` (lines 154–158):
  `Papers.arxiv_2303_10246.not_tendsto_of_isNormalOn_identity_finOne` and
  `Papers.arxiv_2303_10246.not_exists_subseq_tendsto_const_of_isNormalOn_recip_finOne`.
* `\label{LP1}` (lines 94–151, proof line 138):
  `Papers.arxiv_2303_10246.exists_not_isNormalOn_finTwo_ball_with_rescaled_normal`.
* `Remark` (line 235, converse to `\label{LP}` for `n ≥ 2`):
  `Papers.arxiv_2303_10246.exists_not_isNormalOn_finTwo_ball_satisfying_LP_conclusion`.
* `Remark` (lines 233–241):
  `Papers.arxiv_2303_10246.remark_lohwater_pommerenke_speed_counterexample`.

## Formalization Notes

* In `\label{LP}`, even after replacing `dist(p_j, \Omega)` by `dist(p_j, \partial\Omega)`, the
  full sequence `{f(p_j + r_j \zeta)}` need not converge when `{p_j}` has multiple cluster points
  in `\Omega`, and even along subsequences a normal holomorphic function may diverge locally
  uniformly to `\infty` rather than converging to a finite constant.
* In the proof of `\label{LP1}` (line 138), failure of `f` to be normal on `\Omega` does not imply
  the existence of `{p_j}` in `\Omega` for which `{f(p_j + \delta_j \zeta)}` fails to be normal on
  `B(0, 1)`; in `ℂ²`, `f(z_0, z_1) = z_1 / (1 - z_0)` on `B(0, 1)` is non-normal while every such
  rescaled family is normal on `B(0, 1)` and no `z_j` with `\rho_j = 1 / f^\sharp(z_j)` allows
  `z_j + \rho_j \zeta` to exhaust `ℂ²`.
-/

public section

namespace Papers.arxiv_2303_10246

open Complex Filter Metric Set
open scoped InnerProductSpace Topology

section Helpers

/-- On the open unit ball `ball (0 : E) 1` of a nontrivial complex normed space `E`, the distance
from `z ∈ ball 0 1` to the frontier equals `1 - ‖z‖`. -/
theorem infDist_frontier_ball_zero_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] {z : E} (hz : z ∈ ball (0 : E) 1) :
    Metric.infDist z (frontier (ball (0 : E) 1)) = 1 - ‖z‖ := by
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  rw [hfr]
  refine le_antisymm ?_ ?_
  · by_cases hz0 : z = 0
    · subst hz0
      obtain ⟨y, hy⟩ := hne
      have hy_dist : dist (0 : E) y = 1 := by simpa [mem_sphere_zero_iff_norm] using hy
      exact (Metric.infDist_le_dist_of_mem hy).trans_eq (by simp [hy_dist])
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      let y : E := (‖z‖⁻¹ : ℝ) • z
      have hy_mem : y ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzpos.le),
          inv_mul_cancel₀ hzpos.ne']
      have hy_dist : dist z y = 1 - ‖z‖ := by
        have hsub : z - y = (1 - ‖z‖⁻¹) • z := by
          dsimp only [y]
          rw [sub_smul, one_smul]
        have hle0 : 1 - ‖z‖⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hzpos).mpr hzlt.le)
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos hle0]
        field_simp [hzpos.ne']
        ring
      exact (Metric.infDist_le_dist_of_mem hy_mem).trans_eq hy_dist
  · refine (Metric.le_infDist hne).mpr fun y hy ↦ ?_
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [dist_comm, dist_eq_norm, ← hy1]
    exact norm_sub_norm_le y z

private lemma one_sub_coord_ne_zero {n : ℕ} (i : Fin n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1) : 1 - z i ≠ 0 := by
  have hlt : ‖z i‖ < 1 := (PiLp.norm_apply_le z i).trans_lt (mem_ball_zero_iff.mp hz)
  intro h
  have heq : z i = 1 := (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl (1 : ℝ) hlt

private lemma norm_le_kobayashiMetric_ball_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {z : E} (hz : z ∈ ball (0 : E) 1) (v : E) :
    ‖v‖ ≤ kobayashiMetric (ball (0 : E) 1) z v := by
  rw [kobayashiMetric_ball_zero_one hz v]
  have hzlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have ha_le : 1 - ‖z‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖z‖]
  rw [le_div_iff₀ ha_pos]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (‖v‖ * (1 - ‖z‖ ^ 2)) ^ 2 = (1 - ‖z‖ ^ 2) * ((1 - ‖z‖ ^ 2) * ‖v‖ ^ 2) := by ring
  have h2 : (1 - ‖z‖ ^ 2) * ((1 - ‖z‖ ^ 2) * ‖v‖ ^ 2) ≤ 1 * ((1 - ‖z‖ ^ 2) * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_right ha_le (by positivity)
  linarith [sq_nonneg ‖⟪z, v⟫_ℂ‖]

end Helpers

section DiscrepancyOne

/-- **Full-sequence rescaling counterexample on the unit disc**: on the bounded open connected
unit disc `Ω = ball (0 : EuclideanSpace ℂ (Fin 1)) 1`, the coordinate projection `f z = z 0` is
normal on `Ω`, and the oscillating sequence `p j` with `r j = (j + 2)⁻¹` satisfies
`r j / infDist (p j) (frontier Ω) → 0`, yet `f (p j + r j • ζ)` does not converge locally
uniformly to any constant on `ℂ¹`. -/
theorem not_tendsto_of_isNormalOn_identity_finOne :
    let Ω : Set (EuclideanSpace ℂ (Fin 1)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ z 0
    let p : ℕ → EuclideanSpace ℂ (Fin 1) :=
      fun j ↦ if Even j then 0 else (1 / 2 : ℂ) • EuclideanSpace.single 0 1
    let r : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2)⁻¹
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      IsNormalOn f Ω ∧ (∀ j, p j ∈ Ω) ∧ (∀ j, 0 < r j) ∧
      Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) ∧
      ¬ ∃ c : ℂ,
        TendstoLocallyUniformlyOn (fun j ζ ↦ f (p j + (r j : ℂ) • ζ)) (fun _ ↦ c) atTop
          Set.univ := by
  let Ω : Set (EuclideanSpace ℂ (Fin 1)) := ball 0 1
  let L : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
  let f : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ z 0
  let p : ℕ → EuclideanSpace ℂ (Fin 1) :=
    fun j ↦ if Even j then 0 else (1 / 2 : ℂ) • EuclideanSpace.single 0 1
  let r : ℕ → ℝ := fun j ↦ ((j : ℝ) + 2)⁻¹
  have hf_diff : DifferentiableOn ℂ f Ω :=
    (show f = L from rfl) ▸ L.differentiable.differentiableOn
  have hnorm_f : IsNormalOn f Ω := isNormalOn_of_bounded isOpen_ball hf_diff
    ⟨1, fun z hz ↦ (PiLp.norm_apply_le z 0).trans (mem_ball_zero_iff.mp hz).le⟩
  have hp_norm : ∀ j, ‖p j‖ ≤ 1 / 2 := fun j ↦ by
    dsimp only [p]
    split_ifs
    · norm_num
    · rw [norm_smul, PiLp.norm_single]
      norm_num
  have hp_mem : ∀ j, p j ∈ Ω := fun j ↦
    mem_ball_zero_iff.mpr (lt_of_le_of_lt (hp_norm j) (by norm_num))
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp only [r]; positivity
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hratio_lim :
      Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hr_lim.const_mul 2) (fun j ↦ div_nonneg (hr_pos j).le
        Metric.infDist_nonneg) (fun j ↦ ?_)
    rw [infDist_frontier_ball_zero_one (hp_mem j)]
    have hinf : 1 / 2 ≤ 1 - ‖p j‖ := by linarith [hp_norm j]
    calc
      r j / (1 - ‖p j‖) ≤ r j / (1 / 2) :=
        div_le_div_of_nonneg_left (hr_pos j).le (by norm_num) hinf
      _ = 2 * r j := by ring
  refine ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 1)) 1).isConnected
      ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, hnorm_f, hp_mem, hr_pos, hratio_lim, ?_⟩
  rintro ⟨c, hconv⟩
  have ht0 : Tendsto (fun j ↦ f (p j)) atTop (𝓝 c) := by
    have ht := hconv.tendsto_at (mem_univ (0 : EuclideanSpace ℂ (Fin 1)))
    simpa only [smul_zero, add_zero] using ht
  have heven : Tendsto (fun k : ℕ ↦ f (p (2 * k))) atTop (𝓝 c) :=
    ht0.comp (tendsto_atTop_mono (fun k : ℕ ↦ show id k ≤ 2 * k from
      Nat.le_mul_of_pos_left k two_pos) tendsto_id)
  have hodd : Tendsto (fun k : ℕ ↦ f (p (2 * k + 1))) atTop (𝓝 c) :=
    ht0.comp (tendsto_atTop_mono (fun k : ℕ ↦ show id k ≤ 2 * k + 1 from
      (Nat.le_mul_of_pos_left k two_pos).trans (Nat.le_succ _)) tendsto_id)
  have hev_eq : (fun k : ℕ ↦ f (p (2 * k))) = fun _ ↦ (0 : ℂ) := by
    ext k; simp [f, p, even_two_mul k]
  have hodd_eq : (fun k : ℕ ↦ f (p (2 * k + 1))) = fun _ ↦ (1 / 2 : ℂ) := by
    ext k; have hnot : ¬ Even (2 * k + 1) := by simp
    simp [f, p, hnot]
  rw [hev_eq] at heven; rw [hodd_eq] at hodd
  have h01 : (0 : ℂ) = 1 / 2 :=
    (tendsto_nhds_unique tendsto_const_nhds heven).trans
      (tendsto_nhds_unique tendsto_const_nhds hodd).symm
  norm_num at h01

/-- **Subsequential finite-limit counterexample on the unit disc**: on the bounded open connected
unit disc `Ω = ball (0 : EuclideanSpace ℂ (Fin 1)) 1`, the function `f z = (1 - z 0)⁻¹` is normal
on `Ω`, and `p j = (1 - (j + 2)⁻¹) • e₀`, `r j = (j + 2)⁻²` satisfy
`r j / infDist (p j) (frontier Ω) → 0`, yet no subsequence of `f (p j + r j • ζ)` converges locally
uniformly on `ℂ¹` to any finite constant. -/
theorem not_exists_subseq_tendsto_const_of_isNormalOn_recip_finOne :
    let Ω : Set (EuclideanSpace ℂ (Fin 1)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ (1 - z 0)⁻¹
    let p : ℕ → EuclideanSpace ℂ (Fin 1) :=
      fun j ↦ ((1 - ((j : ℝ) + 2)⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 0 1
    let r : ℕ → ℝ := fun j ↦ (((j : ℝ) + 2) ^ 2)⁻¹
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      IsNormalOn f Ω ∧ (∀ j, p j ∈ Ω) ∧ (∀ j, 0 < r j) ∧
      Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ c : ℂ,
        ¬ TendstoLocallyUniformlyOn (fun k ζ ↦ f (p (φ k) + (r (φ k) : ℂ) • ζ)) (fun _ ↦ c)
            atTop Set.univ := by
  let Ω : Set (EuclideanSpace ℂ (Fin 1)) := ball 0 1
  let L : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
  let f : EuclideanSpace ℂ (Fin 1) → ℂ := fun z ↦ (1 - z 0)⁻¹
  let p : ℕ → EuclideanSpace ℂ (Fin 1) :=
    fun j ↦ ((1 - ((j : ℝ) + 2)⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 0 1
  let r : ℕ → ℝ := fun j ↦ (((j : ℝ) + 2) ^ 2)⁻¹
  have hf_at : ∀ z ∈ Ω, HasFDerivAt f ((((1 - z 0) ^ 2)⁻¹ : ℂ) • L) z := fun z hz ↦ by
    have hne : 1 - z 0 ≠ 0 := one_sub_coord_ne_zero 0 hz
    have hden : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 1) ↦ 1 - w 0) (-L) z :=
      L.hasFDerivAt.const_sub 1
    have hinv := (hasFDerivAt_inv hne).comp z hden
    refine hinv.congr_fderiv ?_
    ext v
    simp [L, smul_eq_mul, mul_comm]
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (hf_at z hz).differentiableAt.differentiableWithinAt
  have hnorm_f : IsNormalOn f Ω := by
    rw [isNormalOn_iff_spherical_ineq isOpen_ball hf_diff]
    refine ⟨1, one_pos, fun z hz v ↦ ?_⟩
    rw [Real.sqrt_one, one_mul, (hf_at z hz).fderiv]
    have hne : 1 - z 0 ≠ 0 := one_sub_coord_ne_zero 0 hz
    have hpos_den : 0 < ‖1 - z 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
    have hnum : ‖((((1 - z 0) ^ 2)⁻¹ : ℂ) • L) v‖ = ‖v 0‖ / ‖1 - z 0‖ ^ 2 := by
      simp [L, norm_inv, norm_pow, div_eq_inv_mul]
    have hden : 1 + ‖f z‖ ^ 2 = (‖1 - z 0‖ ^ 2 + 1) / ‖1 - z 0‖ ^ 2 := by
      dsimp only [f]
      rw [norm_inv, inv_pow]
      field_simp [hpos_den.ne']
    have hfrac : ‖((((1 - z 0) ^ 2)⁻¹ : ℂ) • L) v‖ / (1 + ‖f z‖ ^ 2) =
        ‖v 0‖ / (‖1 - z 0‖ ^ 2 + 1) := by
      rw [hnum, hden]
      field_simp [hpos_den.ne']
    have hle_v : ‖v 0‖ / (‖1 - z 0‖ ^ 2 + 1) ≤ ‖v‖ := calc
      ‖v 0‖ / (‖1 - z 0‖ ^ 2 + 1) ≤ ‖v 0‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one (by linarith [sq_nonneg ‖1 - z 0‖])
      _ = ‖v 0‖ := div_one _
      _ ≤ ‖v‖ := PiLp.norm_apply_le v 0
    exact hfrac ▸ hle_v.trans (norm_le_kobayashiMetric_ball_zero_one hz v)
  have hp_norm : ∀ j, ‖p j‖ = 1 - ((j : ℝ) + 2)⁻¹ := fun j ↦ by
    have hnn : 0 ≤ 1 - ((j : ℝ) + 2)⁻¹ := by
      have h2 : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hinv : ((j : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    dsimp only [p]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn, PiLp.norm_single, norm_one, mul_one]
  have hp_mem : ∀ j, p j ∈ Ω := fun j ↦ by
    rw [mem_ball_zero_iff, hp_norm j]
    have hpos : (0 : ℝ) < ((j : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp only [r]; positivity
  have hratio_eq :
      (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) = fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹ := by
    ext j
    rw [infDist_frontier_ball_zero_one (hp_mem j), hp_norm j]
    have hne : (j : ℝ) + 2 ≠ 0 := by positivity
    dsimp only [r]
    field_simp [hne]
    ring
  have hratio_lim :
      Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) := by
    rw [hratio_eq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 1)) 1).isConnected
      ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, hnorm_f, hp_mem, hr_pos, hratio_lim, ?_⟩
  intro φ hφ c hconv
  have ht0 : Tendsto (fun k ↦ f (p (φ k))) atTop (𝓝 c) := by
    have ht := hconv.tendsto_at (mem_univ (0 : EuclideanSpace ℂ (Fin 1)))
    simpa only [smul_zero, add_zero] using ht
  have hnorm_eq : (fun k ↦ ‖f (p (φ k))‖) = fun k ↦ (φ k : ℝ) + 2 := by
    ext k
    have h0 : 1 - (p (φ k)) 0 = ((((φ k : ℝ) + 2)⁻¹ : ℝ) : ℂ) := by
      simp [p]
    have hpos : 0 ≤ (φ k : ℝ) + 2 := by positivity
    dsimp only [f]
    rw [h0, ← Complex.ofReal_inv, inv_inv, Complex.norm_real, Real.norm_of_nonneg hpos]
  have hunb : Tendsto (fun k ↦ ‖f (p (φ k))‖) atTop atTop := by
    rw [hnorm_eq]
    exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop hunb ‖c‖ ht0.norm

end DiscrepancyOne

section DiscrepancyTwo

private lemma finTwo_recip_hasFDerivAt {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun w ↦ w 1 / (1 - w 0)
    let L₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
    let L₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
    HasFDerivAt f ((1 - z 0)⁻¹ • (L₁ + f z • L₀)) z := by
  let L₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)
  let L₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)
  have hne : 1 - z 0 ≠ 0 := one_sub_coord_ne_zero 0 hz
  have hnum : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) L₁ z := L₁.hasFDerivAt
  have hden : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ 1 - w 0) (-L₀) z :=
    L₀.hasFDerivAt.const_sub 1
  have hinv : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin 2) ↦ (1 - w 0)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-((1 - z 0) ^ 2)⁻¹)).comp (-L₀)) z :=
    (hasFDerivAt_inv hne).comp z hden
  have hmul := HasFDerivAt.fun_mul hnum hinv
  have hfun : (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1 / (1 - w 0)) =
      fun w ↦ w 1 * (1 - w 0)⁻¹ := by
    ext w
    exact div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, L₀, L₁, PiLp.proj_apply, smul_eq_mul]
  field_simp [hne]
  ring

private lemma finTwo_recip_sphericalDeriv_mul_infDist_le {z : EuclideanSpace ℂ (Fin 2)}
    (hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Metric.infDist z (frontier (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) *
      sphericalDeriv (fun w ↦ w 1 / (1 - w 0)) z ≤ 1 := by
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun w ↦ w 1 / (1 - w 0)
  have hne : 1 - z 0 ≠ 0 := one_sub_coord_ne_zero 0 hz
  have hnorm_den : 0 < ‖1 - z 0‖ := norm_pos_iff.mpr hne
  have hfd := (finTwo_recip_hasFDerivAt hz).fderiv
  have hdir_le : ∀ v : EuclideanSpace ℂ (Fin 2),
      ‖fderiv ℂ f z v‖ ≤ (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) * ‖v‖ := fun v ↦ by
    rw [hfd]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, norm_mul, norm_inv]
    have htri : ‖v 1 + f z * v 0‖ ≤ ‖v 1‖ + ‖f z‖ * ‖v 0‖ := by
      linarith [norm_add_le (v 1) (f z * v 0), norm_mul_le (f z) (v 0)]
    have hnorm_v : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hcs_sq : (‖v 1‖ + ‖f z‖ * ‖v 0‖) ^ 2 ≤ (1 + ‖f z‖ ^ 2) * ‖v‖ ^ 2 := by
      rw [hnorm_v]
      nlinarith [sq_nonneg (‖v 0‖ - ‖f z‖ * ‖v 1‖)]
    have hcs : ‖v 1 + f z * v 0‖ ≤ Real.sqrt (1 + ‖f z‖ ^ 2) * ‖v‖ := by
      have hsq : ‖v 1‖ + ‖f z‖ * ‖v 0‖ ≤ Real.sqrt (1 + ‖f z‖ ^ 2) * ‖v‖ := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖v 1‖ + ‖f z‖ * ‖v 0‖),
          ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hcs_sq
      exact htri.trans hsq
    calc
      ‖1 - z 0‖⁻¹ * ‖v 1 + f z * v 0‖
          ≤ ‖1 - z 0‖⁻¹ * (Real.sqrt (1 + ‖f z‖ ^ 2) * ‖v‖) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hnorm_den.le)
      _ = (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) * ‖v‖ := by ring
  have hop : ‖fderiv ℂ f z‖ ≤ Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) hdir_le
  have hsph_le : sphericalDeriv f z ≤ ‖1 - z 0‖⁻¹ := by
    rw [sphericalDeriv_def]
    have hsq_ge : 1 ≤ Real.sqrt (1 + ‖f z‖ ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖f z‖])
    have h1 : ‖fderiv ℂ f z‖ / (1 + ‖f z‖ ^ 2) ≤
        (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) / (1 + ‖f z‖ ^ 2) :=
      div_le_div_of_nonneg_right hop (by positivity)
    have h2 : (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) / (1 + ‖f z‖ ^ 2) =
        (‖1 - z 0‖ * Real.sqrt (1 + ‖f z‖ ^ 2))⁻¹ := by
      have hsq : Real.sqrt (1 + ‖f z‖ ^ 2) ^ 2 = 1 + ‖f z‖ ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hr : Real.sqrt (1 + ‖f z‖ ^ 2) ≠ 0 := by linarith
      calc
        (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) / (1 + ‖f z‖ ^ 2)
            = (Real.sqrt (1 + ‖f z‖ ^ 2) / ‖1 - z 0‖) / (Real.sqrt (1 + ‖f z‖ ^ 2) ^ 2) := by
          rw [hsq]
        _ = (‖1 - z 0‖ * Real.sqrt (1 + ‖f z‖ ^ 2))⁻¹ := by
          field_simp [hnorm_den.ne', hr]
    have h3 : (‖1 - z 0‖ * Real.sqrt (1 + ‖f z‖ ^ 2))⁻¹ ≤ ‖1 - z 0‖⁻¹ :=
      inv_anti₀ hnorm_den (le_mul_of_one_le_right hnorm_den.le hsq_ge)
    exact h1.trans (h2 ▸ h3)
  have hdist_le : Metric.infDist z (frontier (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) ≤
      ‖1 - z 0‖ := by
    rw [infDist_frontier_ball_zero_one hz]
    have h0 : ‖z 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
    have hrev : 1 - ‖z 0‖ ≤ ‖1 - z 0‖ := by simpa using norm_sub_norm_le (1 : ℂ) (z 0)
    linarith
  calc
    Metric.infDist z (frontier (ball (0 : EuclideanSpace ℂ (Fin 2)) 1)) * sphericalDeriv f z
        ≤ ‖1 - z 0‖ * ‖1 - z 0‖⁻¹ :=
      mul_le_mul hdist_le hsph_le (sphericalDeriv_nonneg _ _) hnorm_den.le
    _ = 1 := mul_inv_cancel₀ hnorm_den.ne'

private lemma finTwo_recip_not_isNormalOn :
    ¬ IsNormalOn (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 1 / (1 - z 0))
      (ball (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 1 / (1 - z 0)
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (finTwo_recip_hasFDerivAt hz).differentiableAt.differentiableWithinAt
  intro hnorm
  obtain ⟨C, hC, hbound⟩ := (isNormalOn_iff_of_differentiableOn hf_diff).mp hnorm
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let t : ℝ := ((k : ℝ) + 2)⁻¹
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_le : t ≤ 1 / 2 := by
    dsimp only [t]
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let z : EuclideanSpace ℂ (Fin 2) := ((1 - t : ℝ) : ℂ) • e₀
  have hz_norm : ‖z‖ = 1 - t := by
    dsimp only [z, e₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), PiLp.norm_single,
      norm_one, mul_one]
  have hz_mem : z ∈ Ω := by
    rw [mem_ball_zero_iff, hz_norm]
    linarith
  have hz0 : z 0 = ((1 - t : ℝ) : ℂ) := by simp [z, e₀]
  have hz1 : z 1 = 0 := by simp [z, e₀]
  have hfz : f z = 0 := by simp [f, hz1]
  have hder : fderiv ℂ f z e₁ = ((k : ℝ) + 2 : ℂ) := by
    rw [(finTwo_recip_hasFDerivAt hz_mem).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, hz0]
    have he10 : e₁ 0 = 0 := by simp [e₁]
    have he11 : e₁ 1 = 1 := by simp [e₁]
    have h1 : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [he10, he11, h1, mul_zero, add_zero, mul_one]
    dsimp only [t]
    push_cast
    rw [inv_inv]
  have hlevi : (TauCeti.leviForm (fun w ↦ Real.log (1 + ‖f w‖ ^ 2)) z e₁ e₁).re =
      ((k : ℝ) + 2) ^ 2 := by
    rw [re_leviForm_log_one_add_norm_sq_of_differentiableOn isOpen_ball hf_diff hz_mem e₁,
      hfz, hder, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, div_one]
    rw [show ((k : ℝ) + 2 : ℂ) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hin : ⟪z, e₁⟫_ℂ = 0 := by
    dsimp only [z, e₀, e₁]
    rw [inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  have hkob_sq : kobayashiMetric Ω z e₁ ^ 2 = (1 - (1 - t) ^ 2)⁻¹ := by
    rw [kobayashiMetric_ball_zero_one hz_mem e₁, hz_norm, hin]
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hden : 0 < 1 - (1 - t) ^ 2 := by nlinarith
    rw [he₁, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, mul_one, div_pow,
      Real.sq_sqrt hden.le]
    field_simp [hden.ne']
  have hkob_le : kobayashiMetric Ω z e₁ ^ 2 ≤ (k : ℝ) + 2 := by
    rw [hkob_sq]
    have hden_ge : t ≤ 1 - (1 - t) ^ 2 := by nlinarith
    have hinv : (1 - (1 - t) ^ 2)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos hden_ge
    simpa [t] using hinv
  have hstep := hbound z hz_mem e₁
  rw [hlevi] at hstep
  have hC_le : ((k : ℝ) + 2) ^ 2 ≤ C * ((k : ℝ) + 2) :=
    hstep.trans (mul_le_mul_of_nonneg_left hkob_le hC.le)
  have hpos_k : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk_le_C : (k : ℝ) + 2 ≤ C := by nlinarith
  linarith

private lemma finTwo_recip_rescaled_isNormalFamilyOn (p : ℕ → EuclideanSpace ℂ (Fin 2))
    (hp : ∀ j, p j ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier (ball (0 : EuclideanSpace ℂ (Fin 2)) 1))
    IsNormalFamilyOn (fun j ζ ↦ (p j + (δ j : ℂ) • ζ) 1 / (1 - (p j + (δ j : ℂ) • ζ) 0))
      (ball 0 1) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun w ↦ w 1 / (1 - w 0)
  let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (finTwo_recip_hasFDerivAt hz).differentiableAt.differentiableWithinAt
  have hδ_eq : ∀ j, δ j = 1 - ‖p j‖ := fun j ↦ infDist_frontier_ball_zero_one (hp j)
  have hδ_pos : ∀ j, 0 < δ j := fun j ↦ by
    rw [hδ_eq j]
    linarith [mem_ball_zero_iff.mp (hp j)]
  have hmaps : ∀ j, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1, p j + (δ j : ℂ) • ζ ∈ Ω := by
    intro j ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    have hlt : δ j * ‖ζ‖ < δ j * 1 := mul_lt_mul_of_pos_left hζ (hδ_pos j)
    calc
      ‖p j + (δ j : ℂ) • ζ‖ ≤ ‖p j‖ + ‖(δ j : ℂ) • ζ‖ := norm_add_le _ _
      _ = ‖p j‖ + δ j * ‖ζ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hδ_pos j).le]
      _ < ‖p j‖ + δ j * 1 := by linarith
      _ = 1 := by rw [mul_one, hδ_eq j]; ring
  refine isNormalFamilyOn_of_bounded_sphericalDeriv isOpen_ball
    (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isPreconnected (fun j ↦ ?_) fun K hK hKc ↦ ?_
  · intro ζ hζ
    have hmem := hmaps j ζ hζ
    have hfat := (hf_diff _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
    have haff : DifferentiableAt ℂ (fun w : EuclideanSpace ℂ (Fin 2) ↦ p j + (δ j : ℂ) • w) ζ :=
      (differentiableAt_id.const_smul (δ j : ℂ)).const_add (p j)
    exact (hfat.comp ζ haff).differentiableWithinAt
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hx ↦ hx.elim⟩
    obtain ⟨ζ₀, hζ₀K, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    have hr_lt : ‖ζ₀‖ < 1 := mem_ball_zero_iff.mp (hK hζ₀K)
    have h1r_pos : 0 < 1 - ‖ζ₀‖ := sub_pos.mpr hr_lt
    refine ⟨(1 - ‖ζ₀‖)⁻¹, fun j ζ hζK ↦ ?_⟩
    have hζ_mem := hK hζK
    have hz_mem : p j + (δ j : ℂ) • ζ ∈ Ω := hmaps j ζ hζ_mem
    have hfat := (hf_diff _ hz_mem).differentiableAt (isOpen_ball.mem_nhds hz_mem)
    have hresc := sphericalDeriv_comp_affine (δ j : ℂ) hfat
    have hnorm_δ : ‖(δ j : ℂ)‖ = δ j := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos j).le]
    have hle_norm : ‖ζ‖ ≤ ‖ζ₀‖ := hmax hζK
    have hdist_ge : δ j * (1 - ‖ζ₀‖) ≤ Metric.infDist (p j + (δ j : ℂ) • ζ) (frontier Ω) := by
      rw [infDist_frontier_ball_zero_one hz_mem]
      have hmul_le : δ j * ‖ζ‖ ≤ δ j * ‖ζ₀‖ := mul_le_mul_of_nonneg_left hle_norm (hδ_pos j).le
      have htri : ‖p j + (δ j : ℂ) • ζ‖ ≤ ‖p j‖ + δ j * ‖ζ₀‖ := calc
        ‖p j + (δ j : ℂ) • ζ‖ ≤ ‖p j‖ + ‖(δ j : ℂ) • ζ‖ := norm_add_le _ _
        _ = ‖p j‖ + δ j * ‖ζ‖ := by rw [norm_smul, hnorm_δ]
        _ ≤ ‖p j‖ + δ j * ‖ζ₀‖ := by linarith
      linarith [hδ_eq j]
    have hbound1 := finTwo_recip_sphericalDeriv_mul_infDist_le hz_mem
    have hmul : δ j * (1 - ‖ζ₀‖) * sphericalDeriv f (p j + (δ j : ℂ) • ζ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hdist_ge (sphericalDeriv_nonneg _ _)).trans hbound1
    change sphericalDeriv (fun w ↦ f (p j + (δ j : ℂ) • w)) ζ ≤ (1 - ‖ζ₀‖)⁻¹
    rw [hresc, hnorm_δ, ← one_div, le_div_iff₀ h1r_pos]
    linarith [hmul]

/-- **Non-normal holomorphic function on the unit ball of `ℂ²` with normal boundary-distance
rescalings**: on the smooth convex bounded unit ball `Ω = ball (0 : EuclideanSpace ℂ (Fin 2)) 1`,
the rational function `f z = z 1 / (1 - z 0)` is holomorphic and non-constant on `Ω`, fails to be
normal on `Ω`, satisfies `infDist z (frontier Ω) * sphericalDeriv f z ≤ 1` throughout `Ω`, gives a
normal family `f (p j + δ j • ζ)` on `ball 0 1` for every sequence `p j ∈ Ω`
(`δ j = infDist (p j) (frontier Ω)`), and admits no sequences `z j ∈ Ω`,
`ρ j = (sphericalDeriv f (z j))⁻¹` whose scaled balls eventually cover every `ball 0 R`. -/
theorem exists_not_isNormalOn_finTwo_ball_with_rescaled_normal :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 1 / (1 - z 0)
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      DifferentiableOn ℂ f Ω ∧ (∃ a ∈ Ω, ∃ b ∈ Ω, f a ≠ f b) ∧
      ¬ IsNormalOn f Ω ∧
      (∀ z ∈ Ω, Metric.infDist z (frontier Ω) * sphericalDeriv f z ≤ 1) ∧
      (∀ p : ℕ → EuclideanSpace ℂ (Fin 2), (∀ j, p j ∈ Ω) →
        let δ : ℕ → ℝ := fun j ↦ Metric.infDist (p j) (frontier Ω)
        IsNormalFamilyOn (fun j ζ ↦ f (p j + (δ j : ℂ) • ζ)) (ball 0 1)) ∧
      ¬ ∃ (z : ℕ → EuclideanSpace ℂ (Fin 2)) (ρ : ℕ → ℝ),
        (∀ j, z j ∈ Ω ∧ 0 < sphericalDeriv f (z j) ∧ ρ j = (sphericalDeriv f (z j))⁻¹) ∧
          (∀ R > 0, ∀ᶠ j in atTop, ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R,
            z j + (ρ j : ℂ) • ζ ∈ Ω) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 1 / (1 - z 0)
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (finTwo_recip_hasFDerivAt hz).differentiableAt.differentiableWithinAt
  let b : EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • EuclideanSpace.single 1 1
  have hb_mem : b ∈ Ω := by
    rw [mem_ball_zero_iff]
    dsimp only [b]
    rw [norm_smul, PiLp.norm_single]
    norm_num
  have hne : f 0 ≠ f b := by simp [f, b]
  refine ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isConnected
      ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, convex_ball 0 1, hf_diff,
      ⟨0, mem_ball_self zero_lt_one, b, hb_mem, hne⟩, finTwo_recip_not_isNormalOn,
      fun z hz ↦ finTwo_recip_sphericalDeriv_mul_infDist_le hz,
      fun p hp ↦ finTwo_recip_rescaled_isNormalFamilyOn p hp, ?_⟩
  rintro ⟨z, ρ, hz_spec, hexhaust⟩
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hexhaust 2 (by norm_num))
  obtain ⟨hzj, hsph_pos, hρ_eq⟩ := hz_spec j
  have hbound := finTwo_recip_sphericalDeriv_mul_infDist_le hzj
  have hinf_le : 1 - ‖z j‖ ≤ ρ j := by
    rw [← infDist_frontier_ball_zero_one hzj, hρ_eq]
    exact (le_div_iff₀ hsph_pos).mpr hbound |>.trans_eq (div_eq_inv_mul _ _) |>.trans_eq
      (mul_one _)
  by_cases hz0 : z j = 0
  · let ζ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    have hmem := hj j le_rfl ζ (by rw [mem_ball_zero_iff]; simp [ζ])
    rw [mem_ball_zero_iff, hz0, zero_add, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hρ_eq ▸ (inv_pos.mpr hsph_pos).le)] at hmem
    rw [hz0, norm_zero, sub_zero] at hinf_le
    simp only [ζ, PiLp.norm_single, norm_one, mul_one] at hmem
    linarith
  · have hz_pos : 0 < ‖z j‖ := norm_pos_iff.mpr hz0
    let ζ : EuclideanSpace ℂ (Fin 2) := ((‖z j‖⁻¹ : ℝ) : ℂ) • z j
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hmem := hj j le_rfl ζ (by rw [mem_ball_zero_iff, hζ_norm]; norm_num)
    have hsum : z j + (ρ j : ℂ) • ζ = ((1 + ρ j * ‖z j‖⁻¹ : ℝ) : ℂ) • z j := by
      dsimp only [ζ]; simp only [Complex.coe_smul]; module
    have hfac_nn : 0 ≤ 1 + ρ j * ‖z j‖⁻¹ := by
      have : 0 < ρ j := hρ_eq ▸ inv_pos.mpr hsph_pos; positivity
    rw [mem_ball_zero_iff, hsum, norm_smul, Complex.norm_real, Real.norm_of_nonneg hfac_nn,
      add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz_pos.ne', mul_one] at hmem
    linarith

private lemma finTwo_recip_rescaled_sphericalDeriv_le
    {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) 1)
    {r R : ℝ} (hr : 0 < r) (hR : r * R ≤ (1 - ‖p‖) / 2)
    {ζ : EuclideanSpace ℂ (Fin 2)} (hζ : ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R) :
    DifferentiableAt ℂ (fun w ↦ (p + (r : ℂ) • w) 1 / (1 - (p + (r : ℂ) • w) 0)) ζ ∧
      sphericalDeriv (fun w ↦ (p + (r : ℂ) • w) 1 / (1 - (p + (r : ℂ) • w) 0)) ζ ≤
        2 * (r / Metric.infDist p (frontier (ball (0 : EuclideanSpace ℂ (Fin 2)) 1))) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun w ↦ w 1 / (1 - w 0)
  let δ : ℝ := 1 - ‖p‖
  have hδ_pos : 0 < δ := sub_pos.mpr (mem_ball_zero_iff.mp hp)
  have hnorm_r : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hrz_le : ‖(r : ℂ) • ζ‖ ≤ δ / 2 := by
    rw [norm_smul, hnorm_r]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hζ).le hr.le).trans hR
  have hz_norm : ‖p + (r : ℂ) • ζ‖ ≤ ‖p‖ + δ / 2 :=
    (norm_add_le _ _).trans (add_le_add le_rfl hrz_le)
  have hz_mem : p + (r : ℂ) • ζ ∈ Ω := by rw [mem_ball_zero_iff]; linarith
  have hfat : DifferentiableAt ℂ f (p + (r : ℂ) • ζ) :=
    (finTwo_recip_hasFDerivAt hz_mem).differentiableAt
  refine ⟨hfat.comp ζ ((differentiableAt_id.const_smul (r : ℂ)).const_add p), ?_⟩
  have hdist_ge : δ / 2 ≤ Metric.infDist (p + (r : ℂ) • ζ) (frontier Ω) := by
    rw [infDist_frontier_ball_zero_one hz_mem]; linarith
  have hmul_le : (δ / 2) * sphericalDeriv f (p + (r : ℂ) • ζ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hdist_ge (sphericalDeriv_nonneg _ _)).trans
      (finTwo_recip_sphericalDeriv_mul_infDist_le hz_mem)
  rw [sphericalDeriv_comp_affine (r : ℂ) hfat, hnorm_r, infDist_frontier_ball_zero_one hp]
  have hid : r * sphericalDeriv f (p + (r : ℂ) • ζ) =
      (2 * (r / δ)) * ((δ / 2) * sphericalDeriv f (p + (r : ℂ) • ζ)) := by
    field_simp [hδ_pos.ne']
  exact hid ▸ mul_le_of_le_one_right (by positivity) hmul_le

/-- **Dimension-two converse counterexample to `\label{LP}` (Remark, line 235)**: on the bounded
open connected unit ball `Ω = ball (0 : EuclideanSpace ℂ (Fin 2)) 1`,
`f z = z 1 / (1 - z 0)` is holomorphic and non-normal on `Ω`, yet for every `p j ∈ Ω` and
`r j > 0` with `r j / infDist (p j) (frontier Ω) → 0`, a subsequence of `f (p j + r j • ζ)`
either converges locally uniformly on `ℂ²` to a constant or diverges locally uniformly to `∞`. -/
theorem exists_not_isNormalOn_finTwo_ball_satisfying_LP_conclusion :
    let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
    let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 1 / (1 - z 0)
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      DifferentiableOn ℂ f Ω ∧ ¬ IsNormalOn f Ω ∧
      ∀ (p : ℕ → EuclideanSpace ℂ (Fin 2)) (_hp : ∀ j, p j ∈ Ω)
        (r : ℕ → ℝ) (_hr : ∀ j, 0 < r j),
        Tendsto (fun j ↦ r j / Metric.infDist (p j) (frontier Ω)) atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          ((∃ c : ℂ, TendstoLocallyUniformlyOn
              (fun k ζ ↦ f (p (φ k) + (r (φ k) : ℂ) • ζ)) (fun _ ↦ c) atTop Set.univ) ∨
            (∀ M : ℝ, ∀ K : Set (EuclideanSpace ℂ (Fin 2)), IsCompact K →
              ∀ᶠ k in atTop, ∀ ζ ∈ K, M ≤ ‖f (p (φ k) + (r (φ k) : ℂ) • ζ)‖)) := by
  let Ω : Set (EuclideanSpace ℂ (Fin 2)) := ball 0 1
  let f : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ z 1 / (1 - z 0)
  have hf_diff : DifferentiableOn ℂ f Ω := fun z hz ↦
    (finTwo_recip_hasFDerivAt hz).differentiableAt.differentiableWithinAt
  refine ⟨isOpen_ball, (convex_ball (0 : EuclideanSpace ℂ (Fin 2)) 1).isConnected
      ⟨0, mem_ball_self zero_lt_one⟩, isBounded_ball, hf_diff, finTwo_recip_not_isNormalOn, ?_⟩
  intro p hp r hr hratio
  let F : ℕ → EuclideanSpace ℂ (Fin 2) → ℂ := fun j ζ ↦ f (p j + (r j : ℂ) • ζ)
  have hratio_mul : ∀ R > 0, ∀ᶠ j in atTop, r j * R ≤ (1 - ‖p j‖) / 2 := fun R hR ↦ by
    have hlim : Tendsto (fun j ↦ (r j / Metric.infDist (p j) (frontier Ω)) * R)
        atTop (𝓝 0) := by simpa using hratio.mul_const R
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
    have hδ_pos : 0 < 1 - ‖p j‖ := sub_pos.mpr (mem_ball_zero_iff.mp (hp j))
    rw [infDist_frontier_ball_zero_one (hp j)] at hj
    have hid : r j * R = ((r j / (1 - ‖p j‖)) * R) * (1 - ‖p j‖) := by
      field_simp [hδ_pos.ne']
    exact hid ▸ (mul_le_mul_of_nonneg_right hj.le hδ_pos.le).trans_eq (by ring)
  have hF_ball : ∀ R > 0, ∃ M : ℝ, ∀ᶠ j in atTop,
      DifferentiableOn ℂ (F j) (ball (0 : EuclideanSpace ℂ (Fin 2)) R) ∧
        ∀ ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R, sphericalDeriv (F j) ζ ≤ M := fun R hR ↦ by
    refine ⟨1, ?_⟩
    have h2 : Tendsto (fun j ↦ 2 * (r j / Metric.infDist (p j) (frontier Ω)))
        atTop (𝓝 0) := by simpa using hratio.const_mul 2
    filter_upwards [hratio_mul R hR, h2.eventually (gt_mem_nhds zero_lt_one)] with j hjR hj1
    exact ⟨fun ζ hζ ↦
        (finTwo_recip_rescaled_sphericalDeriv_le (hp j) (hr j) hjR hζ).1.differentiableWithinAt,
      fun ζ hζ ↦
        (finTwo_recip_rescaled_sphericalDeriv_le (hp j) (hr j) hjR hζ).2.trans hj1.le⟩
  obtain ⟨φ, hφ, ⟨g, hg_diff, hconv⟩ | hdiv⟩ := exists_subseq_marty_entire_of_eventually hF_ball
  · have hsph_zero : ∀ ζ : EuclideanSpace ℂ (Fin 2), sphericalDeriv g ζ = 0 := fun ζ ↦ by
      let R : ℝ := ‖ζ‖ + 1
      have hζ : ζ ∈ ball (0 : EuclideanSpace ℂ (Fin 2)) R := mem_ball_zero_iff.mpr (by linarith)
      have hFk_diff : ∀ᶠ k in atTop,
          DifferentiableOn ℂ (F (φ k)) (ball (0 : EuclideanSpace ℂ (Fin 2)) R) :=
        (hφ.tendsto_atTop.eventually (hF_ball R (by positivity)).choose_spec).mono
          fun _ h ↦ h.1
      have hsph_lim : Tendsto (fun k ↦ sphericalDeriv (F (φ k)) ζ) atTop
          (𝓝 (sphericalDeriv g ζ)) :=
        tendsto_sphericalDeriv_of_tendstoLocallyUniformlyOn isOpen_ball hFk_diff
          (hconv.mono (subset_univ _)) hζ
      have hsph_le : ∀ᶠ k in atTop,
          sphericalDeriv (F (φ k)) ζ ≤
            2 * (r (φ k) / Metric.infDist (p (φ k)) (frontier Ω)) :=
        (hφ.tendsto_atTop.eventually (hratio_mul R (by positivity))).mono fun k hkR ↦
          (finTwo_recip_rescaled_sphericalDeriv_le (hp (φ k)) (hr (φ k)) hkR hζ).2
      have hupper : Tendsto (fun k ↦ 2 * (r (φ k) / Metric.infDist (p (φ k)) (frontier Ω)))
          atTop (𝓝 0) := by
        simpa using (hratio.comp hφ.tendsto_atTop).const_mul 2
      exact tendsto_nhds_unique hsph_lim
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun _ ↦ sphericalDeriv_nonneg _ _) hsph_le)
    obtain ⟨c, hc⟩ := eqOn_const_of_sphericalDeriv_eq_zero isOpen_univ
      convex_univ.isPreconnected hg_diff.differentiableOn fun ζ _ ↦ hsph_zero ζ
    exact ⟨φ, hφ, Or.inl ⟨c, (funext fun ζ ↦ hc ζ (mem_univ ζ)) ▸ hconv⟩⟩
  · exact ⟨φ, hφ, Or.inr hdiv⟩

end DiscrepancyTwo

section RemarkWitness

/-- **Rescaling-speed counterexample on the unit disc**: on `Ω = ball (0 : ℂ) 1`, `f z = z` is
normal on `Ω`, `z n = 1 - (n + 2)⁻³ ∈ Ω`, and `ρ n = (n + 2)⁻² → 0` satisfy
`f (z n + ρ n * ζ) → 1` locally uniformly on `ℂ`, while `ρ n / (1 - ‖z n‖) → ∞`. -/
theorem remark_lohwater_pommerenke_speed_counterexample :
    let Ω : Set ℂ := ball 0 1
    let f : ℂ → ℂ := fun z ↦ z
    let z : ℕ → ℂ := fun n ↦ ((1 - (((n : ℝ) + 2) ^ 3)⁻¹ : ℝ) : ℂ)
    let ρ : ℕ → ℝ := fun n ↦ (((n : ℝ) + 2) ^ 2)⁻¹
    IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
      IsNormalOn f Ω ∧ (∀ n, z n ∈ Ω) ∧ (∀ n, 0 < ρ n) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      TendstoLocallyUniformlyOn (fun n ζ ↦ f (z n + (ρ n : ℂ) * ζ)) (fun _ ↦ 1) atTop Set.univ ∧
      Tendsto (fun n ↦ ρ n / (1 - ‖z n‖)) atTop atTop := by
  let Ω : Set ℂ := ball 0 1
  let f : ℂ → ℂ := fun z ↦ z
  let z : ℕ → ℂ := fun n ↦ ((1 - (((n : ℝ) + 2) ^ 3)⁻¹ : ℝ) : ℂ)
  let ρ : ℕ → ℝ := fun n ↦ (((n : ℝ) + 2) ^ 2)⁻¹
  have hnorm_f : IsNormalOn f Ω :=
    isNormalOn_of_bounded isOpen_ball differentiable_id.differentiableOn
      ⟨1, fun w hw ↦ (mem_ball_zero_iff.mp hw).le⟩
  have hz_norm : ∀ n, ‖z n‖ = 1 - (((n : ℝ) + 2) ^ 3)⁻¹ := fun n ↦ by
    have hpow : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hinv : (((n : ℝ) + 2) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hz_mem : ∀ n, z n ∈ Ω := fun n ↦ by
    rw [mem_ball_zero_iff, hz_norm n]
    linarith [show (0 : ℝ) < (((n : ℝ) + 2) ^ 3)⁻¹ by positivity]
  have hρ_pos : ∀ n, 0 < ρ n := fun n ↦ by positivity
  have hpow_lim : ∀ k ≠ 0, Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) ^ k)⁻¹) atTop (𝓝 0) :=
    fun k hk ↦ tendsto_inv_atTop_zero.comp <| (tendsto_pow_atTop hk).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hconv :
      TendstoLocallyUniformlyOn (fun n ζ ↦ f (z n + (ρ n : ℂ) * ζ)) (fun _ ↦ 1) atTop
        Set.univ := by
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x _ ↦ ?_
    refine ⟨ball x 1, nhdsWithin_le_nhds (ball_mem_nhds x one_pos), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have herr : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) ^ 3)⁻¹ + ρ n * (‖x‖ + 1)) atTop (𝓝 0) := by
      simpa using (hpow_lim 3 (by norm_num)).add ((hpow_lim 2 two_ne_zero).mul_const (‖x‖ + 1))
    filter_upwards [herr.eventually (gt_mem_nhds hε)] with n hn ζ hζ
    have hζ_norm : ‖ζ‖ < ‖x‖ + 1 := by
      have hdx : ‖ζ - x‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hζ
      have htri := norm_add_le (ζ - x) x; rw [sub_add_cancel] at htri; linarith
    have hdist : dist (1 : ℂ) (f (z n + (ρ n : ℂ) * ζ)) ≤
        (((n : ℝ) + 2) ^ 3)⁻¹ + ρ n * (‖x‖ + 1) := by
      have hdiff : (1 : ℂ) - f (z n + (ρ n : ℂ) * ζ) =
          (((((n : ℝ) + 2) ^ 3)⁻¹ : ℝ) : ℂ) - (ρ n : ℂ) * ζ := by
        dsimp only [f, z]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
      rw [dist_eq_norm, hdiff]
      have h1 : ‖(((((n : ℝ) + 2) ^ 3)⁻¹ : ℝ) : ℂ)‖ = (((n : ℝ) + 2) ^ 3)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖(ρ n : ℂ) * ζ‖ = ρ n * ‖ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
      linarith [norm_sub_le (((((n : ℝ) + 2) ^ 3)⁻¹ : ℝ) : ℂ) ((ρ n : ℂ) * ζ),
        mul_le_mul_of_nonneg_left hζ_norm.le (hρ_pos n).le]
    exact lt_of_le_of_lt hdist hn
  have hspeed : Tendsto (fun n ↦ ρ n / (1 - ‖z n‖)) atTop atTop := by
    have heq : (fun n ↦ ρ n / (1 - ‖z n‖)) = fun n : ℕ ↦ (n : ℝ) + 2 := by
      ext n; rw [hz_norm n]; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp only [ρ]; field_simp [hne]; ring
    exact heq ▸ tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ⟨isOpen_ball, (convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self zero_lt_one⟩,
    isBounded_ball, hnorm_f, hz_mem, hρ_pos, hpow_lim 2 two_ne_zero, hconv, hspeed⟩

end RemarkWitness

end Papers.arxiv_2303_10246
