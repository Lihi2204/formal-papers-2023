module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adeel Muneer, Tobias Schikarski, and Lukas Pflug, "Exact Method of Moments for multi-dimensional
population balance equations", arXiv:2304.10761 (2023-04-21), https://arxiv.org/abs/2304.10761v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2304_10761.CoprecipitationKinetics

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Characteristic Jacobian and Inner-Particle Radial Structure

Lean 4 formalization (under standard Lean axioms) of the analytical characteristic Jacobian
determinant (Sections 3 & 5, Eqs. (9)–(10) and (19)–(20)) and the inner-particle radial
composition profile (Section 6, Eq. (21)) of Adeel Muneer, Tobias Schikarski, and Lukas Pflug,
*Exact Method of Moments for multi-dimensional population balance equations*
(`main.tex`, `arXiv:2304.10761v1`).

## Main declarations

- **Analytical characteristic Jacobian determinant (Sections 3 & 5, Eqs. (9)–(10) & (19)–(20))**:
  - `Papers.arxiv_2304_10761.differentiableAt_coprecipCharFlow`,
    `Papers.arxiv_2304_10761.det_fderiv_coprecipCharFlow`,
    `Papers.arxiv_2304_10761.det_fderiv_coprecipCharFlow_eq_rpow`.
- **Coprecipitation mass-balance and eMoM equivalence (Sections 2 & 3)**:
  - `Papers.arxiv_2304_10761.isMassBalanceOn_coprecip_iff_isConcentrationFixedPoint`.
- **Inner-particle radial composition profile (Section 6, Eq. (21))**:
  - `Papers.arxiv_2304_10761.innerRadialComposition`,
    `Papers.arxiv_2304_10761.innerRadialComposition_def`,
    `Papers.arxiv_2304_10761.innerRadialComposition_apply`,
    `Papers.arxiv_2304_10761.innerRadialComposition_mem_Icc`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_eq_shell_integral`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_eq_half_of_balanced_shell`.

## Source correspondence

- `main.tex` (`arXiv:2304.10761v1`):
  - Section 3, Eqs. (9)–(10) and Section 5, Eqs. (19)–(20) (, ,
    lines 171–183 & 281–292):
    `Papers.arxiv_2304_10761.det_fderiv_coprecipCharFlow`,
    `Papers.arxiv_2304_10761.det_fderiv_coprecipCharFlow_eq_rpow`,
    `Papers.arxiv_2304_10761.isMassBalanceOn_coprecip_iff_isConcentrationFixedPoint`.
  - Section 6, Eq. (21) radial composition profile and Figure 5 equal-fraction shell balance
    (lines 338–355):
    `Papers.arxiv_2304_10761.innerRadialComposition`,
    `Papers.arxiv_2304_10761.innerRadialComposition_mem_Icc`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_eq_shell_integral`,
    `Papers.arxiv_2304_10761.coprecipCharFraction_eq_half_of_balanced_shell`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10761

open Filter Function MeasureTheory Set
open scoped Interval Topology

/-! ### Analytical Characteristic Jacobian Determinant (Sections 3 & 5) -/

section CharacteristicJacobian

private lemma differentiableAt_coprecipCharRadius_zero
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} {c : ℝ → Fin 2 → ℝ}
    {t τ r₀ : ℝ} (hr₀ : 0 < r₀) (hbase : 0 < coprecipRadiusBase G₁ G₂ n c t r₀ τ) :
    DifferentiableAt ℝ (fun r : ℝ ↦ (coprecipRadiusBase G₁ G₂ n c t r τ) ^ (1 / (1 - n))) r₀ := by
  let C₀ : ℝ := (1 - n) * ∫ s in t..τ, (G₁ (c s 0) + G₂ (c s 1))
  have hr_pow : HasDerivAt (fun r : ℝ ↦ r ^ (1 - n) + C₀) ((1 - n) * r₀ ^ ((1 - n) - 1)) r₀ :=
    (Real.hasDerivAt_rpow_const (x := r₀) (p := 1 - n) (Or.inl hr₀.ne')).add_const C₀
  exact (hr_pow.rpow_const (p := 1 / (1 - n)) (Or.inl hbase.ne')).differentiableAt

private lemma differentiableAt_coprecipCharFraction_zero
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0)
    (hbase_uIcc : ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :
    DifferentiableAt ℝ (fun r : ℝ ↦ coprecipCharFraction G₁ G₂ n c t !₂[r, x 1] τ) (x 0) := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  have hbase_cont : Continuous (fun ω ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t))
  obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := isCompact_uIcc.exists_isMinOn
    (nonempty_uIcc (a := t) (b := τ)) hbase_cont.continuousOn
  have hm_pos : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ := hbase_uIcc ω₀ hω₀_mem
  have hrpow_cont : ContinuousAt (fun r : ℝ ↦ r ^ (1 - n)) (x 0) :=
    Real.continuousAt_rpow_const (x 0) (1 - n) (Or.inl hx0.ne')
  have hball_nhds : ∀ᶠ r in 𝓝 (x 0),
      0 < r ∧ |(x 0) ^ (1 - n) - r ^ (1 - n)| < coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ / 2 := by
    have hd' : Tendsto (fun r : ℝ ↦ |(x 0) ^ (1 - n) - r ^ (1 - n)|) (𝓝 (x 0)) (𝓝 0) := by
      have hsub : Tendsto (fun r : ℝ ↦ (x 0) ^ (1 - n) - r ^ (1 - n)) (𝓝 (x 0))
          (𝓝 ((x 0) ^ (1 - n) - (x 0) ^ (1 - n))) := tendsto_const_nhds.sub hrpow_cont
      rw [sub_self] at hsub
      simpa only [Real.norm_eq_abs, abs_zero] using hsub.norm
    have hdiff_ev : ∀ᶠ r in 𝓝 (x 0),
        |(x 0) ^ (1 - n) - r ^ (1 - n)| < coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ / 2 :=
      ((Metric.tendsto_nhds.mp hd') (coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ / 2)
        (half_pos hm_pos)).mono fun r hr ↦ by simpa [Real.dist_eq] using hr
    exact Filter.Eventually.and (Ioi_mem_nhds hx0) hdiff_ev
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_nhds
  let u : Set ℝ := Metric.ball (x 0) ε
  have hu_nhds : u ∈ 𝓝 (x 0) := Metric.ball_mem_nhds (x 0) hε_pos
  have hu_pos : ∀ r ∈ u, ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t r ω := by
    intro r hr ω hω
    obtain ⟨_, hdiff⟩ := hε_sub hr
    have hmin_le : coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ ≤
        coprecipRadiusBase G₁ G₂ n c t (x 0) ω := hω₀_min hω
    have hrel :
        coprecipRadiusBase G₁ G₂ n c t (x 0) ω - coprecipRadiusBase G₁ G₂ n c t r ω =
          (x 0) ^ (1 - n) - r ^ (1 - n) := by
      simp only [coprecipRadiusBase_apply]; ring
    linarith [(abs_lt.mp hdiff).2]
  let R : ℝ → ℝ → ℝ := fun r ω ↦ (coprecipRadiusBase G₁ G₂ n c t r ω) ^ (1 / (1 - n))
  let dR : ℝ → ℝ → ℝ := fun r ω ↦ (R r ω / r) ^ n
  have hR_deriv : ∀ r ∈ u, ∀ ω ∈ uIcc t τ, HasDerivAt (fun z ↦ R z ω) (dR r ω) r := by
    intro r hr ω hω
    obtain ⟨hr_pos, _⟩ := hε_sub hr
    have hb_pos := hu_pos r hr ω hω
    let C₀ : ℝ := (1 - n) * ∫ s in t..ω, (G₁ (c s 0) + G₂ (c s 1))
    have hr_pow : HasDerivAt (fun z : ℝ ↦ z ^ (1 - n) + C₀) ((1 - n) * r ^ ((1 - n) - 1)) r :=
      (Real.hasDerivAt_rpow_const (x := r) (p := 1 - n) (Or.inl hr_pos.ne')).add_const C₀
    have hphi : HasDerivAt (fun z ↦ R z ω)
        (((1 - n) * r ^ ((1 - n) - 1)) * (1 / (1 - n)) *
          (coprecipRadiusBase G₁ G₂ n c t r ω) ^ (1 / (1 - n) - 1)) r :=
      hr_pow.rpow_const (p := 1 / (1 - n)) (Or.inl hb_pos.ne')
    have hval :
        ((1 - n) * r ^ ((1 - n) - 1)) * (1 / (1 - n)) *
            (coprecipRadiusBase G₁ G₂ n c t r ω) ^ (1 / (1 - n) - 1) = dR r ω := by
      dsimp only [dR, R]
      rw [Real.div_rpow (Real.rpow_nonneg hb_pos.le _) hr_pos.le,
        ← Real.rpow_mul hb_pos.le,
        div_eq_mul_inv (coprecipRadiusBase G₁ G₂ n c t r ω ^ (1 / (1 - n) * n)) (r ^ n),
        ← Real.rpow_neg hr_pos.le n]
      have he1 : 1 / (1 - n) - 1 = (1 / (1 - n)) * n := by field_simp; ring
      have he2 : (1 - n) - 1 = -n := by ring
      rw [he1, he2]
      field_simp
    rwa [hval] at hphi
  let F : ℝ → ℝ → ℝ := fun r ω ↦ G₁ (c ω 0) * (R r ω ^ (n + 2) / R r τ ^ 3)
  let F' : ℝ → ℝ → ℝ := fun r ω ↦
    G₁ (c ω 0) *
      (((n + 2) * R r ω ^ (n + 2 - 1) * dR r ω * R r τ ^ 3 -
          R r ω ^ (n + 2) * (3 * R r τ ^ (3 - 1) * dR r τ)) / (R r τ ^ 3) ^ 2)
  have hF_deriv : ∀ r ∈ u, ∀ ω ∈ uIcc t τ, HasDerivAt (fun z ↦ F z ω) (F' r ω) r := by
    intro r hr ω hω
    have hRω_pos : 0 < R r ω := Real.rpow_pos_of_pos (hu_pos r hr ω hω) _
    have hRτ_pos : 0 < R r τ := Real.rpow_pos_of_pos (hu_pos r hr τ right_mem_uIcc) _
    have hd_num := (hR_deriv r hr ω hω).rpow_const (p := n + 2) (Or.inl hRω_pos.ne')
    have hd_den : HasDerivAt (fun z ↦ R z τ ^ 3) (3 * R r τ ^ (3 - 1) * dR r τ) r := by
      have hdτ := hR_deriv r hr τ right_mem_uIcc
      convert hdτ.mul (hdτ.mul hdτ) using 1
      · ext z; dsimp; ring
      · dsimp; ring
    have hd_quot := hd_num.div hd_den (pow_ne_zero 3 hRτ_pos.ne')
    exact (hd_quot.const_mul (G₁ (c ω 0))).congr_deriv (by dsimp [F']; ring)
  have hbase_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coprecipRadiusBase G₁ G₂ n c t p.1 p.2)
      (u ×ˢ uIcc t τ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (1 - n)) (u ×ˢ uIcc t τ) :=
      ContinuousOn.rpow_const continuous_fst.continuousOn
        fun p hp ↦ Or.inl (hε_sub hp.1).1.ne'
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in t..p.2, (G₁ (c s 0) + G₂ (c s 1)))
        (u ×ˢ uIcc t τ) :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t).comp_continuousOn
          continuous_snd.continuousOn
    exact h1.add (continuousOn_const.mul h2)
  have hR_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 p.2) (u ×ˢ uIcc t τ) :=
    hbase_joint_cont.rpow_const fun p hp ↦ Or.inl (hu_pos p.1 hp.1 p.2 hp.2).ne'
  have hRτ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 τ) (u ×ˢ uIcc t τ) :=
    (hbase_joint_cont.comp (f := fun p : ℝ × ℝ ↦ (p.1, τ))
      (continuous_fst.continuousOn.prodMk continuousOn_const)
      (by intro p hp; exact ⟨hp.1, right_mem_uIcc⟩)).rpow_const
      fun p hp ↦ Or.inl (hu_pos p.1 hp.1 τ right_mem_uIcc).ne'
  have hdR_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dR p.1 p.2) (u ×ˢ uIcc t τ) :=
    (hR_joint_cont.div continuous_fst.continuousOn (fun p hp ↦ (hε_sub hp.1).1.ne')).rpow_const
      fun p hp ↦ Or.inl (div_ne_zero
        (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 p.2 hp.2) _).ne' (hε_sub hp.1).1.ne')
  have hdRτ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ dR p.1 τ) (u ×ˢ uIcc t τ) :=
    (hRτ_cont.div continuous_fst.continuousOn (fun p hp ↦ (hε_sub hp.1).1.ne')).rpow_const
      fun p hp ↦ Or.inl (div_ne_zero
        (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 τ right_mem_uIcc) _).ne' (hε_sub hp.1).1.ne')
  have hF_joint_cont : ContinuousOn F.uncurry (u ×ˢ uIcc t τ) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 p.2 ^ (n + 2)) (u ×ˢ uIcc t τ) :=
      hR_joint_cont.rpow_const fun p hp ↦
        Or.inl (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 p.2 hp.2) _).ne'
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ R p.1 τ ^ 3) (u ×ˢ uIcc t τ) :=
      hRτ_cont.pow 3
    exact (hG₁_cont.comp_continuousOn continuous_snd.continuousOn).mul
      (hnum.div hden fun p hp ↦
        pow_ne_zero 3 (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 τ right_mem_uIcc) _).ne')
  have hF'_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (u ×ˢ uIcc t τ) := by
    have hR_pos_all : ∀ p ∈ u ×ˢ uIcc t τ, R p.1 p.2 ≠ 0 :=
      fun p hp ↦ (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 p.2 hp.2) _).ne'
    have hRτ_pos_all : ∀ p ∈ u ×ˢ uIcc t τ, R p.1 τ ≠ 0 :=
      fun p hp ↦ (Real.rpow_pos_of_pos (hu_pos p.1 hp.1 τ right_mem_uIcc) _).ne'
    refine (hG₁_cont.comp_continuousOn continuous_snd.continuousOn).mul
      (ContinuousOn.div ?_ ((hRτ_cont.pow 3).pow 2) fun p hp ↦
        pow_ne_zero 2 (pow_ne_zero 3 (hRτ_pos_all p hp)))
    refine ContinuousOn.sub ?_ ?_
    · exact (((continuousOn_const.mul
          (hR_joint_cont.rpow_const fun p hp ↦ Or.inl (hR_pos_all p hp))).mul
        hdR_joint_cont).mul (hRτ_cont.pow 3))
    · exact ((hR_joint_cont.rpow_const fun p hp ↦ Or.inl (hR_pos_all p hp)).mul
        ((continuousOn_const.mul (hRτ_cont.pow 2)).mul hdRτ_cont))
  have hint_fderiv :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) hu_nhds
      hF_joint_cont
    (fun ω hω r hr ↦ (hF_deriv r hr ω hω).differentiableAt.differentiableWithinAt)
    (by
      refine (hF'_joint_cont.smul
        (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (1 : ℝ →L[ℝ] ℝ)) (u ×ˢ uIcc t τ))).congr
        fun p hp ↦ ?_
      rw [(hF_deriv p.1 hp.1 p.2 hp.2).hasFDerivAt.fderiv]
      ext
      simp)
  have hF_eq : (fun r : ℝ ↦ coprecipCharFraction G₁ G₂ n c t !₂[r, x 1] τ) =ᶠ[𝓝 (x 0)]
      fun r : ℝ ↦ 3 * (∫ ω in t..τ, F r ω) +
        x 1 * ((r / R r τ) ^ 3) := by
    filter_upwards [hu_nhds] with r hr
    obtain ⟨hr_pos, _⟩ := hε_sub hr
    rw [coprecipCharFraction_apply]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcube_tτ := exp_neg_three_integral_eq_rpow_cube hn hG_sum_cont
      (x := !₂[r, x 1]) (fun η hη ↦ hu_pos r hr η hη)
    have hr_pos' : 0 < (!₂[r, x 1] : EuclideanSpace ℝ (Fin 2)) 0 := by simpa using hr_pos
    rw [coprecipCharRadius_self hn c t hr_pos'] at hcube_tτ
    simp only [Matrix.cons_val_zero] at hcube_tτ
    rw [hcube_tτ, coprecipCharRadius_apply]
    congr 2
    refine intervalIntegral.integral_congr fun ω hω ↦ ?_
    have hcube_ωτ := exp_neg_three_integral_eq_rpow_cube hn hG_sum_cont
      (x := !₂[r, x 1]) (fun η hη ↦ hu_pos r hr η (uIcc_subset_uIcc hω right_mem_uIcc hη))
    rw [hcube_ωτ, coprecipCharRadius_apply, coprecipCharRadius_apply]
    simp only [Matrix.cons_val_zero]
    dsimp only [F, R]
    have hRω : 0 < (coprecipRadiusBase G₁ G₂ n c t r ω) ^ (1 / (1 - n)) :=
      Real.rpow_pos_of_pos (hu_pos r hr ω hω) _
    rw [div_pow, show G₁ (c ω 0) / (coprecipRadiusBase G₁ G₂ n c t r ω ^ (1 / (1 - n))) ^ (1 - n) *
        ((coprecipRadiusBase G₁ G₂ n c t r ω ^ (1 / (1 - n))) ^ 3 /
          (coprecipRadiusBase G₁ G₂ n c t r τ ^ (1 / (1 - n))) ^ 3) =
      G₁ (c ω 0) * (((coprecipRadiusBase G₁ G₂ n c t r ω ^ (1 / (1 - n))) ^ 3 /
        (coprecipRadiusBase G₁ G₂ n c t r ω ^ (1 / (1 - n))) ^ (1 - n)) /
          (coprecipRadiusBase G₁ G₂ n c t r τ ^ (1 / (1 - n))) ^ 3) by ring,
      ← Real.rpow_natCast _ 3, ← Real.rpow_sub hRω]
    congr 3
    norm_num
    ring
  have htail_diff : DifferentiableAt ℝ (fun r : ℝ ↦ x 1 * ((r / R r τ) ^ 3)) (x 0) := by
    have hRτ_ne : R (x 0) τ ≠ 0 :=
      (Real.rpow_pos_of_pos (hu_pos (x 0) (Metric.mem_ball_self hε_pos) τ right_mem_uIcc) _).ne'
    have hR_diff := differentiableAt_coprecipCharRadius_zero hx0
      (hu_pos (x 0) (Metric.mem_ball_self hε_pos) τ right_mem_uIcc)
    have hq_diff : DifferentiableAt ℝ (fun r : ℝ ↦ r / R r τ) (x 0) :=
      differentiableAt_id.div hR_diff hRτ_ne
    exact ((hq_diff.mul (hq_diff.mul hq_diff)).const_mul (x 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by dsimp; ring)
  exact ((hint_fderiv.differentiableAt.const_mul 3).add htail_diff).congr_of_eventuallyEq hF_eq

private lemma hasFDerivAt_coprecipCharFlow_aux
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0)
    (hbase_uIcc : ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :
    ∃ a b : ℝ,
      HasFDerivAt (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ)
        (ContinuousLinearMap.smulRight
            (((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) •
              EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
            (EuclideanSpace.single 0 1) +
          ContinuousLinearMap.smulRight
            (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
              b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
            (EuclideanSpace.single 1 1)) x ∧
      b = Real.exp (-3 * ∫ η in t..τ,
        (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) := by
  have hbase_τ : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) τ := hbase_uIcc τ right_mem_uIcc
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 := hasFDerivAt_coprecipCharRadius hn hx0 hbase_τ (G₁ := G₁) (G₂ := G₂) (c := c)
  let g : ℝ → ℝ := fun r ↦
    3 * ∫ ω in t..τ,
      (G₁ (c ω 0) / (coprecipCharRadius G₁ G₂ n c t !₂[r, x 1] ω) ^ (1 - n)) *
        Real.exp (-3 * ∫ η in ω..τ,
          (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t !₂[r, x 1] η) ^ (1 - n))
  let h : ℝ → ℝ := fun r ↦
    Real.exp (-3 * ∫ η in t..τ,
      (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t !₂[r, x 1] η) ^ (1 - n))
  have hfrac_split : ∀ y : EuclideanSpace ℝ (Fin 2),
      coprecipCharFraction G₁ G₂ n c t y τ = g (y 0) + y 1 * h (y 0) := by
    intro y
    have hrad_y : ∀ s : ℝ, coprecipCharRadius G₁ G₂ n c t !₂[y 0, x 1] s =
        coprecipCharRadius G₁ G₂ n c t y s := by
      intro s; simp [coprecipCharRadius_apply, coprecipRadiusBase_apply]
    simp only [coprecipCharFraction_apply, g, h, hrad_y]
  have hh_diff : DifferentiableAt ℝ h (x 0) := by
    have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
    have hR_diff := differentiableAt_coprecipCharRadius_zero hx0 hbase_τ
      (G₁ := G₁) (G₂ := G₂) (c := c) (t := t) (τ := τ)
    have hR_ne : (coprecipRadiusBase G₁ G₂ n c t (x 0) τ) ^ (1 / (1 - n)) ≠ 0 :=
      (Real.rpow_pos_of_pos hbase_τ _).ne'
    have hev_h : h =ᶠ[𝓝 (x 0)]
        fun r : ℝ ↦ (r / (coprecipRadiusBase G₁ G₂ n c t r τ) ^ (1 / (1 - n))) ^ 3 := by
      have hbase_cont : Continuous (fun ω ↦ coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :=
        continuous_const.add (continuous_const.mul
          (intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) t))
      obtain ⟨ω₀, hω₀_mem, hω₀_min⟩ := isCompact_uIcc.exists_isMinOn
        (nonempty_uIcc (a := t) (b := τ)) hbase_cont.continuousOn
      have hm_pos : 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ := hbase_uIcc ω₀ hω₀_mem
      have hrpow_cont : ContinuousAt (fun r : ℝ ↦ r ^ (1 - n)) (x 0) :=
        Real.continuousAt_rpow_const (x 0) (1 - n) (Or.inl hx0.ne')
      have hd' : Tendsto (fun r : ℝ ↦ |(x 0) ^ (1 - n) - r ^ (1 - n)|) (𝓝 (x 0)) (𝓝 0) := by
        have hsub : Tendsto (fun r : ℝ ↦ (x 0) ^ (1 - n) - r ^ (1 - n)) (𝓝 (x 0))
            (𝓝 ((x 0) ^ (1 - n) - (x 0) ^ (1 - n))) := tendsto_const_nhds.sub hrpow_cont
        rw [sub_self] at hsub
        simpa only [Real.norm_eq_abs, abs_zero] using hsub.norm
      have hdiff_ev : ∀ᶠ r in 𝓝 (x 0),
          |(x 0) ^ (1 - n) - r ^ (1 - n)| < coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ / 2 :=
        ((Metric.tendsto_nhds.mp hd') (coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ / 2)
          (half_pos hm_pos)).mono fun r hr ↦ by simpa [Real.dist_eq] using hr
      filter_upwards [Ioi_mem_nhds hx0, hdiff_ev] with r hr_pos hdiff
      have hcube := exp_neg_three_integral_eq_rpow_cube hn hG_sum_cont
        (x := !₂[r, x 1]) (t := t) (ω := t) (τ := τ) (fun η hη ↦ by
          have hmin_le : coprecipRadiusBase G₁ G₂ n c t (x 0) ω₀ ≤
              coprecipRadiusBase G₁ G₂ n c t (x 0) η := hω₀_min hη
          have hb_diff :
              coprecipRadiusBase G₁ G₂ n c t (x 0) η - coprecipRadiusBase G₁ G₂ n c t r η =
                (x 0) ^ (1 - n) - r ^ (1 - n) := by
            simp only [coprecipRadiusBase_apply]; ring
          simp only [Matrix.cons_val_zero]
          linarith [(abs_lt.mp hdiff).2])
      dsimp only [h]
      rw [hcube]
      have hr_pos' : 0 < (!₂[r, x 1] : EuclideanSpace ℝ (Fin 2)) 0 := by simpa using hr_pos
      rw [coprecipCharRadius_self hn c t hr_pos']
      simp only [Matrix.cons_val_zero, coprecipCharRadius_apply]
    have hq_diff : DifferentiableAt ℝ (fun r : ℝ ↦
        r / (coprecipRadiusBase G₁ G₂ n c t r τ) ^ (1 / (1 - n))) (x 0) :=
      differentiableAt_id.div hR_diff hR_ne
    exact (hq_diff.mul (hq_diff.mul hq_diff)).congr_of_eventuallyEq
      (hev_h.mono fun r hr ↦ by rw [hr]; dsimp; ring)
  have hg_diff : DifferentiableAt ℝ g (x 0) := by
    have htot := differentiableAt_coprecipCharFraction_zero hn hG₁_cont hG₂_cont hx0 hbase_uIcc
    have heq : g = fun r : ℝ ↦ coprecipCharFraction G₁ G₂ n c t !₂[r, x 1] τ - x 1 * h r := by
      ext r
      have h1 := hfrac_split !₂[r, x 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith
    rw [heq]
    exact htot.sub (hh_diff.const_mul (x 1))
  have hd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ coprecipCharFraction G₁ G₂ n c t y τ)
      ((deriv g (x 0) + x 1 * deriv h (x 0)) • p0 + h (x 0) • p1) x := by
    have hg_at : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y 0))
        (deriv g (x 0) • p0) x :=
      hg_diff.hasDerivAt.comp_hasFDerivAt (f := p0) x p0.hasFDerivAt
    have hh_at : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ h (y 0))
        (deriv h (x 0) • p0) x :=
      hh_diff.hasDerivAt.comp_hasFDerivAt (f := p0) x p0.hasFDerivAt
    have hmul := p1.hasFDerivAt.mul hh_at
    have hsum := hg_at.add hmul
    have hL_eq :
        deriv g (x 0) • p0 + (p1 x • (deriv h (x 0) • p0) + h (x 0) • p1) =
          (deriv g (x 0) + x 1 * deriv h (x 0)) • p0 + h (x 0) • p1 := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      change deriv g (x 0) * p0 v + (p1 x * (deriv h (x 0) * p0 v) + h (x 0) * p1 v) = _
      change deriv g (x 0) * p0 v + (x 1 * (deriv h (x 0) * p0 v) + h (x 0) * p1 v) = _
      ring
    rw [hL_eq] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hfrac_split)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hL_pi :
      HasFDerivAt (fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦
          (coprecipCharFlow G₁ G₂ n c t y τ).ofLp i)
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          Fin.cases (((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) • p0)
            (fun _ ↦ (deriv g (x 0) + x 1 * deriv h (x 0)) • p0 + h (x 0) • p1) i) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hd0
    · exact hd1
  have hL_vec : HasFDerivAt (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ)
      (ContinuousLinearMap.smulRight
          (((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) • p0) e0 +
        ContinuousLinearMap.smulRight
          ((deriv g (x 0) + x 1 * deriv h (x 0)) • p0 + h (x 0) • p1) e1) x := by
    have hcomp :=
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.symm.hasFDerivAt.comp x hL_pi
    refine hcomp.congr_fderiv ?_
    ext v i
    fin_cases i
    · simp [e0, e1]
    · simp only [Fin.isValue, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_pi',
        ContinuousLinearEquiv.coe_coe, LinearEquiv.coe_toContinuousLinearEquiv_symm',
        WithLp.linearEquiv_symm_apply, AddEquiv.toEquiv_eq_coe, Equiv.invFun_as_coe,
        AddEquiv.coe_toEquiv_symm, WithLp.addEquiv_symm_apply, Fin.mk_one, add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.add_apply,
        PiLp.smul_apply]
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
      simp [e0, e1]
  have hh_x : h (x 0) = Real.exp (-3 * ∫ η in t..τ,
      (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) := by
    have hrad_x : ∀ s : ℝ, coprecipCharRadius G₁ G₂ n c t !₂[x 0, x 1] s =
        coprecipCharRadius G₁ G₂ n c t x s := by
      intro s; simp [coprecipCharRadius_apply, coprecipRadiusBase_apply]
    simp only [h, hrad_x]
  exact ⟨deriv g (x 0) + x 1 * deriv h (x 0), h (x 0), hL_vec, hh_x⟩

/-- Spatial Fréchet differentiability of `y ↦ coprecipCharFlow G₁ G₂ n c t y τ` at `x` when
`x 0 > 0` and `coprecipRadiusBase` remains positive on `uIcc t τ`. -/
theorem differentiableAt_coprecipCharFlow
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0)
    (hbase_uIcc : ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :
    DifferentiableAt ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x := by
  obtain ⟨_, _, hfd, _⟩ := hasFDerivAt_coprecipCharFlow_aux hn hG₁_cont hG₂_cont hx0 hbase_uIcc
  exact hfd.differentiableAt

/-- **Exact Jacobian determinant of the analytical coprecipitation characteristic flow**
(Section 3, Eqs. (9)–(10) and Section 5, Eqs. (19)–(20)):
for `n ≠ 1`, `x 0 > 0`, continuous `G₁, G₂`, and `coprecipRadiusBase > 0` on `uIcc t τ`,
`(fderiv ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x).det =`
`(coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n *`
`Real.exp`
`  (-3 * ∫ η in t..τ, (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n))`.
-/
theorem det_fderiv_coprecipCharFlow
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0)
    (hbase_uIcc : ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :
    (fderiv ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x).det =
      (coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n *
        Real.exp (-3 * ∫ η in t..τ,
          (G₁ (c η 0) + G₂ (c η 1)) / (coprecipCharRadius G₁ G₂ n c t x η) ^ (1 - n)) := by
  obtain ⟨a, b, hfd, hb⟩ := hasFDerivAt_coprecipCharFlow_aux hn hG₁_cont hG₂_cont hx0 hbase_uIcc
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x
  have hL_eq : L =
      ContinuousLinearMap.smulRight (((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n) • p0) e0 +
        ContinuousLinearMap.smulRight (a • p0 + b • p1) e1 := hfd.fderiv
  have hmat :
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap =
      !![(coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ n, 0; a, b] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [ContinuousLinearMap.coe_coe, L, hL_eq]
    fin_cases i <;> fin_cases j <;>
      simp [e0, e1, p0, p1, EuclideanSpace.basisFun_apply]
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap,
    hmat, Matrix.det_fin_two, ← hb]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Simplified power-law Jacobian determinant** of `coprecipCharFlow`:
`(fderiv ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x).det =`
`(coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ (n - 3)`. -/
theorem det_fderiv_coprecipCharFlow_eq_rpow
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t τ : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x 0)
    (hbase_uIcc : ∀ ω ∈ uIcc t τ, 0 < coprecipRadiusBase G₁ G₂ n c t (x 0) ω) :
    (fderiv ℝ (fun y ↦ coprecipCharFlow G₁ G₂ n c t y τ) x).det =
      (coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ (n - 3) := by
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  rw [det_fderiv_coprecipCharFlow hn hG₁_cont hG₂_cont hx0 hbase_uIcc,
    exp_neg_three_integral_eq_rpow_cube hn hG_sum_cont hbase_uIcc,
    coprecipCharRadius_self hn c t hx0]
  have hr_pos : 0 < coprecipCharRadius G₁ G₂ n c t x τ / x 0 :=
    div_pos (coprecipCharRadius_pos (hbase_uIcc τ right_mem_uIcc)) hx0
  have hinv3 :
      (x 0 / coprecipCharRadius G₁ G₂ n c t x τ) ^ 3 =
        ((coprecipCharRadius G₁ G₂ n c t x τ / x 0) ^ (3 : ℝ))⁻¹ := by
    rw [← inv_div, inv_pow, ← Real.rpow_natCast _ 3]
    norm_num
  rw [hinv3, ← Real.rpow_neg hr_pos.le 3, ← Real.rpow_add hr_pos]
  congr 1

/-- **Coprecipitation mass-balance and eMoM fixed-point equivalence** (Sections 2 & 3):
for the analytical coprecipitation flow `coprecipCharFlow G₁ G₂ n c`, Eulerian mass balance for
`TauCeti.PDE.charDensity q₀ (coprecipCharFlow G₁ G₂ n c)` holds on `I` if and only if `c` solves
`IsConcentrationFixedPoint` on `I`. -/
theorem isMassBalanceOn_coprecip_iff_isConcentrationFixedPoint
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    {shapeDomain : Set (EuclideanSpace ℝ (Fin 2))} {reactorVol : ℝ}
    {speciesDensity : Fin 2 → ℝ} {precipMass : ℝ → Fin 2 → ℝ}
    {componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {I : Set ℝ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    {q₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ → Fin 2 → ℝ}
    (h0 : 0 ∈ I) (hU : IsOpen U)
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    (hU_pos : ∀ x ∈ U, 0 < x 0)
    (hinv : ∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, coprecipCharFlow G₁ G₂ n c t x τ ∈ U)
    (hbase_all : ∀ t ∈ I, ∀ x ∈ U, ∀ τ ∈ I, ∀ s ∈ uIcc t τ,
      0 < coprecipRadiusBase G₁ G₂ n c t (x 0) s)
    (h𝒳_meas : MeasurableSet shapeDomain) (h𝒳_sub : shapeDomain ⊆ U)
    (hV : ∀ i : Fin 2, ∀ x ∉ shapeDomain, componentVol i x = 0)
    (hq₀ : ∀ y ∉ shapeDomain, q₀ y = 0) :
    IsMassBalanceOn shapeDomain reactorVol speciesDensity precipMass componentVol I c
        (TauCeti.PDE.charDensity q₀ (coprecipCharFlow G₁ G₂ n c)) ↔
      IsConcentrationFixedPoint shapeDomain reactorVol speciesDensity precipMass componentVol I
        q₀ (coprecipCharFlow G₁ G₂ n c) c := by
  refine isMassBalanceOn_charDensity_iff_isConcentrationFixedPoint h0 hU
    (isCharFlowOn_coprecipCharFlow hn hG₁_cont hG₂_cont hU_pos hinv hbase_all)
    (fun a ha b hb τ hτ x hx ↦ ?_)
    h𝒳_meas h𝒳_sub
    (fun t ht x hx ↦ differentiableAt_coprecipCharFlow hn hG₁_cont hG₂_cont
      (hU_pos x hx) (hbase_all t ht x hx 0 h0))
    (fun t ht x hx ↦ ?_) hV hq₀
  · have hbtau : ∀ η ∈ uIcc b τ, 0 < coprecipRadiusBase G₁ G₂ n c a (x 0) η := by
      intro η hη
      rcases le_total b τ with hbτ | hτb
      · rw [uIcc_of_le hbτ] at hη
        rcases le_total η a with hηa | haη
        · exact hbase_all a ha x hx b hb η (Icc_subset_uIcc' ⟨hη.1, hηa⟩)
        · exact hbase_all a ha x hx τ hτ η (Icc_subset_uIcc ⟨haη, hη.2⟩)
      · rw [uIcc_of_ge hτb] at hη
        rcases le_total η a with hηa | haη
        · exact hbase_all a ha x hx τ hτ η (Icc_subset_uIcc' ⟨hη.1, hηa⟩)
        · exact hbase_all a ha x hx b hb η (Icc_subset_uIcc ⟨haη, hη.2⟩)
    exact coprecipCharFlow_comp hn hG₁_cont hG₂_cont (hbase_all a ha x hx b hb) hbtau
  · rw [det_fderiv_coprecipCharFlow_eq_rpow hn hG₁_cont hG₂_cont (hU_pos x hx)
      (hbase_all t ht x hx 0 h0)]
    exact Real.rpow_nonneg
      (div_nonneg (coprecipCharRadius_pos (hbase_all t ht x hx 0 h0 0 right_mem_uIcc)).le
        (hU_pos x hx).le) _

end CharacteristicJacobian

/-! ### Inner-Particle Radial Composition Profile (Section 6, Eq. (21)) -/

section RadialCompositionProfile

/-- Local deposited volume fraction `𝓕(τ) = G₁(c₁(τ)) / (G₁(c₁(τ)) + G₂(c₂(τ)))` at radial
shell position `ξ₁ᶜ(0, x0, τ)` (Section 6, Eq. (21)). -/
def innerRadialComposition (G₁ G₂ : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (τ : ℝ) : ℝ :=
  G₁ (c τ 0) / (G₁ (c τ 0) + G₂ (c τ 1))

/-- Definitional equality unfolding `innerRadialComposition`. -/
theorem innerRadialComposition_def (G₁ G₂ : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (τ : ℝ) :
    innerRadialComposition G₁ G₂ c τ = G₁ (c τ 0) / (G₁ (c τ 0) + G₂ (c τ 1)) := rfl

/-- Pointwise evaluation formula for `innerRadialComposition`. -/
@[simp, grind =]
theorem innerRadialComposition_apply (G₁ G₂ : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (τ : ℝ) :
    innerRadialComposition G₁ G₂ c τ = G₁ (c τ 0) / (G₁ (c τ 0) + G₂ (c τ 1)) := rfl

/-- When `G₁ (c τ 0) ≥ 0` and `G₂ (c τ 1) ≥ 0` with positive sum, `innerRadialComposition` lies
in `[0, 1]`. -/
theorem innerRadialComposition_mem_Icc {G₁ G₂ : ℝ → ℝ} {c : ℝ → Fin 2 → ℝ} {τ : ℝ}
    (hG₁ : 0 ≤ G₁ (c τ 0)) (hG₂ : 0 ≤ G₂ (c τ 1)) (hsum : 0 < G₁ (c τ 0) + G₂ (c τ 1)) :
    innerRadialComposition G₁ G₂ c τ ∈ Icc 0 1 := by
  rw [innerRadialComposition_apply]
  refine ⟨div_nonneg hG₁ hsum.le, ?_⟩
  rw [div_le_one hsum]
  linarith

/-- **Spherical-shell composition conservation identity** (Section 6, Eq. (21) & Section 3,
Eq. (10)): along `r(τ) = coprecipCharRadius G₁ G₂ n c 0 x0 τ`, the total volume of component 1
at time `t` equals the seed core volume `(4 / 3) * π * (x0 0) ^ 3 * x0 1` plus the spherical-shell
integral of `innerRadialComposition G₁ G₂ c τ`:
`sphereTotalVol (r t) * coprecipCharFraction G₁ G₂ n c 0 x0 t =`
`sphereTotalVol (x0 0) * x0 1 +`
`∫ τ in (0 : ℝ)..t,`
`  innerRadialComposition G₁ G₂ c τ * (4 * π * r(τ) ^ (n + 2) * (G₁(c₁(τ)) + G₂(c₂(τ))))`.
-/
theorem coprecipCharFraction_eq_shell_integral
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t : ℝ} {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x0 0)
    (hG_sum_ne : ∀ τ ∈ uIcc (0 : ℝ) t, G₁ (c τ 0) + G₂ (c τ 1) ≠ 0)
    (hbase_uIcc : ∀ τ ∈ uIcc (0 : ℝ) t, 0 < coprecipRadiusBase G₁ G₂ n c 0 (x0 0) τ) :
    sphereTotalVol (coprecipCharRadius G₁ G₂ n c 0 x0 t) *
        coprecipCharFraction G₁ G₂ n c 0 x0 t =
      sphereTotalVol (x0 0) * x0 1 +
        ∫ τ in (0 : ℝ)..t,
          innerRadialComposition G₁ G₂ c τ *
            (4 * Real.pi * (coprecipCharRadius G₁ G₂ n c 0 x0 τ) ^ (n + 2) *
              (G₁ (c τ 0) + G₂ (c τ 1))) := by
  have hG_sum_cont : Continuous (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) := hG₁_cont.add hG₂_cont
  let r : ℝ → ℝ := fun τ ↦ coprecipCharRadius G₁ G₂ n c 0 x0 τ
  let f : ℝ → ℝ := fun τ ↦ coprecipCharFraction G₁ G₂ n c 0 x0 τ
  have hr_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt r ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n) τ := by
    intro τ hτ
    have hd := hasDerivAt_coprecipCharRadius hn hG_sum_cont (hbase_uIcc τ hτ)
    have hr_pos : 0 < r τ := coprecipCharRadius_pos (hbase_uIcc τ hτ)
    have heq : (G₁ (c τ 0) + G₂ (c τ 1)) / r τ ^ (-n) =
        (G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n := by
      rw [Real.rpow_neg hr_pos.le n, div_inv_eq_mul]
    rwa [heq] at hd
  have hf_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt f ((3 * G₁ (c τ 0) - 3 * (G₁ (c τ 0) + G₂ (c τ 1)) * f τ) / r τ ^ (1 - n)) τ := by
    intro τ hτ
    have hd := hasDerivAt_coprecipCharFraction hn hG₁_cont hG₂_cont
      (fun s hs ↦ hbase_uIcc s (uIcc_subset_uIcc left_mem_uIcc hτ hs))
    simpa [coprecipGrowthRate_apply_one, r, f] using hd
  have hprod_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ sphereTotalVol (r s) * f s)
        (innerRadialComposition G₁ G₂ c τ *
          (4 * Real.pi * r τ ^ (n + 2) * (G₁ (c τ 0) + G₂ (c τ 1)))) τ := by
    intro τ hτ
    have hr_pos : 0 < r τ := coprecipCharRadius_pos (hbase_uIcc τ hτ)
    have hvol_d : HasDerivAt (fun s ↦ sphereTotalVol (r s))
        (4 * Real.pi * r τ ^ 2 * ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n)) τ := by
      have hdr := hr_deriv τ hτ
      have hp : HasDerivAt (fun s ↦ r s ^ 3)
          (3 * r τ ^ 2 * ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n)) τ := by
        convert hdr.mul (hdr.mul hdr) using 1
        · ext s; dsimp; ring
        · dsimp; ring
      have hcoeff : ((4 / 3) * Real.pi) * (3 * r τ ^ 2 * ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n)) =
          4 * Real.pi * r τ ^ 2 * ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n) := by ring
      simpa only [sphereTotalVol_def, hcoeff] using hp.const_mul ((4 / 3) * Real.pi)
    have hm := hvol_d.mul (hf_deriv τ hτ)
    have hrpow_n2 : r τ ^ (n + 2) = r τ ^ n * r τ ^ 2 := by
      rw [Real.rpow_add hr_pos, Real.rpow_two]
    have hrpow_3 : r τ ^ 3 / r τ ^ (1 - n) = r τ ^ (n + 2) := by
      have hr3 : r τ ^ (3 : ℝ) = r τ ^ 3 := Real.rpow_natCast (r τ) 3
      rw [← hr3, ← Real.rpow_sub hr_pos]
      congr 1; ring
    have hr1n_ne : r τ ^ (1 - n) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    have hsum_ne : G₁ (c τ 0) + G₂ (c τ 1) ≠ 0 := hG_sum_ne τ hτ
    have heq_rhs :
        4 * Real.pi * r τ ^ 2 * ((G₁ (c τ 0) + G₂ (c τ 1)) * r τ ^ n) * f τ +
            sphereTotalVol (r τ) *
              ((3 * G₁ (c τ 0) - 3 * (G₁ (c τ 0) + G₂ (c τ 1)) * f τ) / r τ ^ (1 - n)) =
          innerRadialComposition G₁ G₂ c τ *
            (4 * Real.pi * r τ ^ (n + 2) * (G₁ (c τ 0) + G₂ (c τ 1))) := by
      rw [sphereTotalVol_apply, innerRadialComposition_apply]
      have hterm2 :
          (4 / 3) * Real.pi * r τ ^ 3 *
              ((3 * G₁ (c τ 0) - 3 * (G₁ (c τ 0) + G₂ (c τ 1)) * f τ) / r τ ^ (1 - n)) =
            4 * Real.pi * (r τ ^ 3 / r τ ^ (1 - n)) *
              (G₁ (c τ 0) - (G₁ (c τ 0) + G₂ (c τ 1)) * f τ) := by
        field_simp
      rw [hterm2, hrpow_3, hrpow_n2]
      field_simp
      ring
    rwa [heq_rhs] at hm
  have hbase_cont : Continuous (fun s ↦ coprecipRadiusBase G₁ G₂ n c 0 (x0 0) s) :=
    continuous_const.add (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b ↦ hG_sum_cont.intervalIntegrable a b) 0))
  have hr_cont : ContinuousOn r (uIcc (0 : ℝ) t) :=
    hbase_cont.continuousOn.rpow_const fun s hs ↦ Or.inl (hbase_uIcc s hs).ne'
  have hint_cont : ContinuousOn
      (fun τ ↦ innerRadialComposition G₁ G₂ c τ *
        (4 * Real.pi * r τ ^ (n + 2) * (G₁ (c τ 0) + G₂ (c τ 1)))) (uIcc (0 : ℝ) t) := by
    refine (hG₁_cont.continuousOn.div hG_sum_cont.continuousOn hG_sum_ne).mul ?_
    refine ((continuousOn_const.mul (hr_cont.rpow_const fun s hs ↦
      Or.inl (coprecipCharRadius_pos (hbase_uIcc s hs)).ne')).mul hG_sum_cont.continuousOn)
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hint_cont.intervalIntegrable
  have hr0 : r 0 = x0 0 := coprecipCharRadius_self hn c 0 hx0
  have hf0 : f 0 = x0 1 := coprecipCharFraction_self G₁ G₂ n c 0 x0
  dsimp only [r, f] at hftc hr0 hf0
  rw [hr0, hf0] at hftc
  linarith

/-- **Equal-average-fraction shell conservation** (Section 6, Figure 5 caption, line 353):
if a seed starts at volume fraction `x0 1 = 1 / 2` and the shell-deposited volume of component 1
equals `(1 / 2)` of the added spherical shell volume `sphereTotalVol r(t) - sphereTotalVol (x0 0)`
with `0 < r(t)`, then the final particle volume fraction remains `1 / 2`. -/
theorem coprecipCharFraction_eq_half_of_balanced_shell
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) {c : ℝ → Fin 2 → ℝ}
    (hG₁_cont : Continuous (fun s ↦ G₁ (c s 0)))
    (hG₂_cont : Continuous (fun s ↦ G₂ (c s 1)))
    {t : ℝ} {x0 : EuclideanSpace ℝ (Fin 2)}
    (hx0 : 0 < x0 0) (hx0_half : x0 1 = 1 / 2)
    (hG_sum_ne : ∀ τ ∈ uIcc (0 : ℝ) t, G₁ (c τ 0) + G₂ (c τ 1) ≠ 0)
    (hbase_uIcc : ∀ τ ∈ uIcc (0 : ℝ) t, 0 < coprecipRadiusBase G₁ G₂ n c 0 (x0 0) τ)
    (hshell_bal :
      (∫ τ in (0 : ℝ)..t,
        innerRadialComposition G₁ G₂ c τ *
          (4 * Real.pi * (coprecipCharRadius G₁ G₂ n c 0 x0 τ) ^ (n + 2) *
            (G₁ (c τ 0) + G₂ (c τ 1)))) =
        (1 / 2) * (sphereTotalVol (coprecipCharRadius G₁ G₂ n c 0 x0 t) -
          sphereTotalVol (x0 0))) :
    coprecipCharFraction G₁ G₂ n c 0 x0 t = 1 / 2 := by
  have hshell := coprecipCharFraction_eq_shell_integral hn hG₁_cont hG₂_cont hx0 hG_sum_ne
    hbase_uIcc
  rw [hshell_bal, hx0_half] at hshell
  have hvol_pos : 0 < sphereTotalVol (coprecipCharRadius G₁ G₂ n c 0 x0 t) :=
    sphereTotalVol_pos (coprecipCharRadius_pos (hbase_uIcc t right_mem_uIcc))
  apply mul_left_cancel₀ hvol_pos.ne'
  linarith

end RadialCompositionProfile

end Papers.arxiv_2304_10761
