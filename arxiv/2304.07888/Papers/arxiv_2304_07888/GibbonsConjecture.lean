module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2304_07888.AsymptoticWitnesses
public import Papers.arxiv_2304_07888.Defs
public import Papers.arxiv_2304_07888.ExteriorDensity
public import Papers.arxiv_2304_07888.SlidingMonotonicity

import PaperLib.Analysis.PDE.ParabolicHolderBounds

/-!
# Gibbons' Conjecture for Entire Solutions of Master Equations (Theorem 1.1)

This module completes Section 4 Step 3 of `arXiv:2304.07888` (`\label{Mainresult}`,
`main.tex:447-472`, `1369-1378`) under standard Lean axioms, establishing one-dimensional
symmetry `u(x', x_n, t) = u(0, x_n, t)` alongside strict monotonicity in `x_n`, the
time-independent specialization (`ContinuousOn f (Set.Icc (-1) 1)`), the De Giorgi remark
nonlinearity `f(u) = u - u^3`, and joint non-vacuity on `(gibbonsWitnessU, gibbonsWitnessF)`.

## Main declarations

* `Papers.«arxiv-2304.07888».oneDimSymmetry_of_masterEquation`: Section 4 Step 3 angular limit
  argument showing `u(x, t) = u((0, x_n), t)` for every `(x, t) ∈ ℝ^n × ℝ`.
* `Papers.«arxiv-2304.07888».gibbons_conjecture_master_equation`: Theorem 1.1
  (`\label{Mainresult}`), combining `strictMono_lastCoord_of_masterEquation` and
  `oneDimSymmetry_of_masterEquation` under the repaired uniform-in-`t` boundedness and
  equicontinuity hypotheses on `f(t, ·)`.
* `Papers.«arxiv-2304.07888».gibbons_conjecture_master_equation_autonomous`: autonomous
  time-independent specialization of Theorem 1.1 where continuity on `[-1, 1]` yields
  boundedness and equicontinuity automatically.
* `Papers.«arxiv-2304.07888».gibbons_conjecture_deGiorgi_nonlinearity`: Remark 1.1 verification
  that `f(t, u) = u - u^3` satisfies all nonlinearity hypotheses of Theorem 1.1 (`δ = 1 / 4`),
  with specialization of `gibbons_conjecture_master_equation_autonomous`.
* `Papers.«arxiv-2304.07888».gibbons_conjecture_master_equation_nonvacuity`: joint instantiation
  of every hypothesis of `gibbons_conjecture_master_equation` on the explicit `s = 1 / 2` entire
  solution `(gibbonsWitnessU, gibbonsWitnessF)` across every dimension `n ≥ 1`.

## Source correspondence

* Theorem 1.1 (`\label{Mainresult}`): `main.tex:447-468`.
* Remark 1.1 (De Giorgi nonlinearity `f = u - u^3`): `main.tex:470-472`.
* Section 4 Step 3 (acute-angle tilting and `θ → 0⁺` limit): `main.tex:1369-1378`.

## Formalization notes

* See `README.md#formalization-notes` for the uniform-in-`t` boundedness and equicontinuity
  repair of Theorem 1.1 (`AsymptoticWitnesses.lean`).
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Section 4 Step 3: Horizontal Invariance and One-Dimensional Symmetry -/

private theorem le_along_horizontal {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    {w : EuclideanSpace ℝ (Fin n)} (hw0 : lastCoord w = 0)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    u (x, t) ≤ u (x + w, t) := by
  by_cases hw : w = 0
  · subst hw
    simp
  have hw_norm := horizontal_unit_normalization hw0 hw
  set v : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hv0 : lastCoord v = 0 := hw_norm.2.1
  have hu_cont : Continuous u := continuousOn_univ.mp hu_loc.continuousOn
  have hθ_ineq : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      u (x, t) ≤ u (x + ‖w‖ • tiltedDir v θ, t) := fun θ hθ ↦ by
    have hdir_pos : 0 < lastCoord (tiltedDir v θ) := by
      rw [tiltedDir_apply]
      exact lastCoord_cos_smul_add_sin_smul_basisLast_pos hv0 hθ
    have hlt := slideDiff_neg hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde
      hdir_pos hw_norm.1 (x, t)
    rw [slideDiff_apply] at hlt
    linarith
  have htend_dir : Tendsto (fun θ : ℝ ↦ tiltedDir v θ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 v) := by
    simpa only [tiltedDir_apply] using tendsto_cos_smul_add_sin_smul_basisLast v
  have htend_arg :
      Tendsto (fun θ : ℝ ↦ (x + ‖w‖ • tiltedDir v θ, t))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (x + w, t)) := by
    have hx_tend : Tendsto (fun θ : ℝ ↦ x + ‖w‖ • tiltedDir v θ)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (x + ‖w‖ • v)) :=
      tendsto_const_nhds.add (htend_dir.const_smul ‖w‖)
    rw [hw_norm.2.2.2] at hx_tend
    exact hx_tend.prodMk_nhds tendsto_const_nhds
  have htend_u :
      Tendsto (fun θ : ℝ ↦ u (x + ‖w‖ • tiltedDir v θ, t))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (u (x + w, t))) :=
    hu_cont.continuousAt.tendsto.comp htend_arg
  have hev : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0),
      u (x, t) ≤ u (x + ‖w‖ • tiltedDir v θ, t) := by
    have hmem : Set.Iio (Real.pi / 2) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by positivity)
    have hnhds : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ hmem
    exact Filter.Eventually.mono hnhds fun θ hθ ↦ hθ_ineq θ ⟨hθ.1, hθ.2⟩
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact ge_of_tendsto htend_u hev

/-- **Section 4 Step 3 (one-dimensional symmetry)**: under the repaired hypotheses of
`slideDiff_neg`, every entire solution `u` of `(∂_t - Δ)^s u = f(t, u)` depends only on
`(x_n, t)`, i.e. `u(x, t) = u(splitCoords 0 (lastCoord x), t)`. -/
theorem oneDimSymmetry_of_masterEquation {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    u (x, t) = u (splitCoords 0 (lastCoord x), t) := by
  let w : EuclideanSpace ℝ (Fin n) := splitCoords 0 (lastCoord x) - x
  have hw0 : lastCoord w = 0 := by
    simp [w, lastCoord_sub, lastCoord_splitCoords]
  have h1 := le_along_horizontal hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde
    hw0 x t
  have hw_neg0 : lastCoord (-w) = 0 := by
    rw [lastCoord_neg, hw0, neg_zero]
  have h2 := le_along_horizontal hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde
    hw_neg0 (splitCoords 0 (lastCoord x)) t
  have hsum1 : x + w = splitCoords 0 (lastCoord x) := by
    dsimp only [w]
    abel
  have hsum2 : splitCoords 0 (lastCoord x) + -w = x := by
    dsimp only [w]
    abel
  rw [hsum1] at h1
  rw [hsum2] at h2
  exact le_antisymm h1 h2

/-! ### 2. Main Theorem 1.1, Autonomous Case, De Giorgi Nonlinearity, and Non-Vacuity -/

/-- **Theorem 1.1 (`\label{Mainresult}`, repaired)**: if `0 < s < 1`, `s < α`, and
`u ∈ C_{x, t, loc}^{2s + ε, s + ε}(ℝ^n × ℝ)` satisfies `(∂_t - Δ)^s u = f(t, u)` everywhere,
`|u| ≤ 1`, and `u(x', x_n, t) → ±1` uniformly as `x_n → ±∞`, where `f` is bounded on
`ℝ × [-1, 1]`, uniformly equicontinuous in `u ∈ [-1, 1]` with respect to `t ∈ ℝ`, and
nonincreasing on `[-1, -1 + δ] ∪ [1 - δ, 1]` for some `δ > 0`, then:
1. `x_n ↦ u(x', x_n, t)` is strictly increasing for every `(x', t) ∈ ℝ^{n-1} × ℝ`; and
2. `u(x, t) = u(splitCoords 0 (lastCoord x), t)` depends only on `(x_n, t)`. -/
theorem gibbons_conjecture_master_equation {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_bdd : BddAbove ((fun q : ℝ × ℝ ↦ |f q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)))
    (hf_equi : UniformEquicontinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hf_tail : IsTailNonincreasing f δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f p.2 (u p)) :
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      StrictMono (fun xn : ℝ ↦ u (splitCoords x' xn, t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        u (x, t) = u (splitCoords 0 (lastCoord x), t)) :=
  ⟨strictMono_lastCoord_of_masterEquation hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail
    h_pde,
   oneDimSymmetry_of_masterEquation hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi hf_tail h_pde⟩

/-- **Autonomous specialization of Theorem 1.1**: when `f : ℝ → ℝ` is independent of `t`,
continuity of `f` on the compact interval `[-1, 1]` automatically yields both uniform
boundedness and uniform equicontinuity of `(t, u) ↦ f u`. -/
theorem gibbons_conjecture_master_equation_autonomous {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    {δ : ℝ} (hf_tail : IsTailNonincreasing (fun _ ↦ f) δ)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = f (u p)) :
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      StrictMono (fun xn : ℝ ↦ u (splitCoords x' xn, t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        u (x, t) = u (splitCoords 0 (lastCoord x), t)) := by
  have hf_comp : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  have hf_bdd_img : BddAbove (|f| '' Set.Icc (-1 : ℝ) 1) :=
    (hf_comp.image_of_continuousOn hf_cont.abs).bddAbove
  have hf_bdd : BddAbove
      ((fun q : ℝ × ℝ ↦ |f q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    rcases hf_bdd_img with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hM ⟨q.2, hq.2, rfl⟩
  have hf_unif : UniformContinuousOn f (Set.Icc (-1 : ℝ) 1) :=
    hf_comp.uniformContinuousOn_of_continuous hf_cont
  have hf_equi : UniformEquicontinuousOn (fun _ : ℝ ↦ f) (Set.Icc (-1 : ℝ) 1) := by
    rw [← uniformEquicontinuous_restrict_iff, Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp hf_unif ε hε
    exact ⟨η, hη, fun x y hxy _ ↦ hmod x.1 x.2 y.1 y.2 hxy⟩
  exact gibbons_conjecture_master_equation hs₀ hs₁ hα hu_loc hu_bdd hu_lim hf_bdd hf_equi
    hf_tail h_pde

/-- **Remark 1.1 (`main.tex:470-472`)**: the De Giorgi nonlinearity `u ↦ u - u^3` is continuous on
`[-1, 1]` and tail-nonincreasing with `δ = 1 / 4`, hence any entire solution of
`(∂_t - Δ)^s u = u - u^3` satisfying the hypotheses of Theorem 1.1 is strictly monotone in `x_n`
and one-dimensional. -/
theorem gibbons_conjecture_deGiorgi_nonlinearity :
    ContinuousOn (fun u : ℝ ↦ u - u ^ 3) (Set.Icc (-1 : ℝ) 1) ∧
      IsTailNonincreasing (fun _ u : ℝ ↦ u - u ^ 3) (1 / 4) := by
  refine ⟨by fun_prop, ?_⟩
  rw [isTailNonincreasing_iff]
  refine ⟨by norm_num, fun _ ↦ ⟨?_, ?_⟩⟩ <;> intro u hu v hv huv <;> dsimp only
  · have hdiff : (u - u ^ 3) - (v - v ^ 3) = (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) := by ring
    have hu' : u ≤ -3 / 4 := by linarith [hu.2]
    have hv' : v ≤ -3 / 4 := by linarith [hv.2]
    have hnonneg : 0 ≤ (u - u ^ 3) - (v - v ^ 3) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
    linarith
  · have hdiff : (u - u ^ 3) - (v - v ^ 3) = (v - u) * (u ^ 2 + u * v + v ^ 2 - 1) := by ring
    have hu' : 3 / 4 ≤ u := by linarith [hu.1]
    have hv' : 3 / 4 ≤ v := by linarith [hv.1]
    have hnonneg : 0 ≤ (u - u ^ 3) - (v - v ^ 3) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr huv) (by nlinarith)
    linarith

/-- Autonomous Theorem 1.1 specialized directly to the De Giorgi nonlinearity `f(u) = u - u^3`. -/
theorem gibbons_conjecture_deGiorgi {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_bdd : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |u p| ≤ 1)
    (hu_lim : TendstoUniformlyLastCoord u)
    (h_pde : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      FractionalHeat.masterOperator s u p = u p - (u p) ^ 3) :
    (∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      StrictMono (fun xn : ℝ ↦ u (splitCoords x' xn, t))) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        u (x, t) = u (splitCoords 0 (lastCoord x), t)) :=
  gibbons_conjecture_master_equation_autonomous hs₀ hs₁ hα hu_loc hu_bdd hu_lim
    gibbons_conjecture_deGiorgi_nonlinearity.1 gibbons_conjecture_deGiorgi_nonlinearity.2 h_pde

/-- **Non-vacuity witness for Theorem 1.1**: in every spatial dimension `n ≥ 1`, the entire
`s = 1 / 2` profile `gibbonsWitnessU(x, t) = (2 / π) arctan(x_n)` and nonlinearity
`gibbonsWitnessF(t, u) = (1 / π) sin(π u)` jointly satisfy every hypothesis and conclusion of
`gibbons_conjecture_master_equation` (together with joint continuity of `gibbonsWitnessF`). -/
theorem gibbons_conjecture_master_equation_nonvacuity (n : ℕ) [NeZero n] :
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 / 2 : ℝ) < 1) ∧
      ParabolicHolder.IsLocalParabolicHolder 1 Set.univ (gibbonsWitnessU (n := n)) ∧
      (∀ p : EuclideanSpace ℝ (Fin n) × ℝ, |gibbonsWitnessU p| ≤ 1) ∧
      TendstoUniformlyLastCoord (gibbonsWitnessU (n := n)) ∧
      Continuous (fun p : ℝ × ℝ ↦ gibbonsWitnessF p.1 p.2) ∧
      BddAbove ((fun q : ℝ × ℝ ↦ |gibbonsWitnessF q.1 q.2|) '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) ∧
      UniformEquicontinuousOn gibbonsWitnessF (Set.Icc (-1 : ℝ) 1) ∧
      IsTailNonincreasing gibbonsWitnessF (1 / 2) ∧
      (∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
        FractionalHeat.masterOperator (1 / 2) (gibbonsWitnessU (n := n)) p =
          gibbonsWitnessF p.2 (gibbonsWitnessU p)) ∧
      ((∀ (x' : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
        StrictMono (fun xn : ℝ ↦ gibbonsWitnessU (splitCoords x' xn, t))) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          gibbonsWitnessU (n := n) (x, t) =
            gibbonsWitnessU (n := n) (splitCoords 0 (lastCoord x), t))) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    isLocalParabolicHolder_gibbonsWitnessU zero_lt_one,
    abs_gibbonsWitnessU_le_one,
    tendstoUniformlyLastCoord_gibbonsWitnessU,
    continuous_gibbonsWitnessF,
    bddAbove_gibbonsWitnessF,
    uniformEquicontinuousOn_gibbonsWitnessF,
    isTailNonincreasing_gibbonsWitnessF,
    masterOperator_gibbonsWitnessU, ?_⟩
  exact gibbons_conjecture_master_equation (by norm_num) (by norm_num) (by norm_num)
    (isLocalParabolicHolder_gibbonsWitnessU zero_lt_one)
    abs_gibbonsWitnessU_le_one
    tendstoUniformlyLastCoord_gibbonsWitnessU
    bddAbove_gibbonsWitnessF
    uniformEquicontinuousOn_gibbonsWitnessF
    isTailNonincreasing_gibbonsWitnessF
    masterOperator_gibbonsWitnessU

end

end Papers.arxiv_2304_07888
