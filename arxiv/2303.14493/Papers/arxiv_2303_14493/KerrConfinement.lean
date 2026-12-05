module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14493.KerrHomoclinic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Case (c) Trajectory Confinement and Bifurcation Collision of the Kerr Dimer

Case (c) (`0 < R < 1 / √(1 + γ²)`) and borderline `R = 1 / √(1 + γ²)` analysis of Section 3.4
of Barashenkov–Smuts–Chernyavsky (`arXiv:2303.14493v1`) under standard Lean axioms: parameter
accessibility (`ξ > ξ_c`), potential-well periodicity from turning points, global confinement and
complete disappearance of aperiodic trajectories for arbitrary polar ODE solutions on `‖S‖ = R`,
thickets of closed orbits surrounding both equatorial centres `S_±`, and the focus-saddle
collision and nilpotent degeneracy at `R = 1 / √(1 + γ²)`.

## Main declarations

- `kerrDimer_smallR_accessible`: `[0, 2π]` turning-point accessibility (`ξ > ξ_c`) in Case (c).
- `kerrDimer_smallR_turning_periodic`: potential-well equilibrium/periodic dichotomy from rest.
- `kerrDimer_smallR_all_confined_and_periodic`: global confinement inside `(2πk, 2π(k+1))` and
  complete disappearance of aperiodic orbits for all polar solutions on `‖S‖ = R` with
  `0 < R < 1 / √(1 + γ²)`.
- `kerrDimer_smallR_two_centres_surrounded`: arbitrary-neighborhood periodic orbits around both
  equatorial centres `S_-` and `S_+` for `0 < R < 1 / √(1 + γ²)`.
- `kerrDimer_critR_collision`: convergence of the latitudinal foci `\eqref{J1}` to `S_+`,
  nilpotent tangent-plane degeneracy at `S_+`, and persistence of the centre `S_-` at
  `R = 1 / √(1 + γ²)`.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L966–1013): Case (c) accessibility and potential-well trapping (L966–973),
  disappearance of aperiodic solutions and two families of closed orbits (L974–980, Fig. 4b), and
  collision of the latitudinal foci `\eqref{J1}` with `S_+` at `R = (1 + γ²)^{-1/2}` (L975–978,
  Fig. 4a).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Private Helpers for Well Turning and Sign Constancy -/

private lemma cont_of_hasDerivAt_c {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt

private lemma continuous_deriv_kerrPot_c (γ ξ : ℝ) : Continuous (deriv (kerrPotential γ ξ)) := by
  have hfn : deriv (kerrPotential γ ξ) = fun θ ↦ -2 * Real.exp (-kerrEta γ ξ θ) *
      (γ * Real.exp (-kerrEta γ ξ θ) + Real.sin (θ + 2 * kerrBeta γ)) :=
    funext (deriv_kerrPotential γ ξ)
  rw [hfn]
  have hη : Continuous (kerrEta γ ξ) := by
    have : kerrEta γ ξ = fun θ ↦ γ * (θ + kerrBeta γ) + ξ := funext (kerrEta_apply γ ξ)
    rw [this]; fun_prop
  fun_prop

private lemma spin_horiz_dist_sq_c (γ η θ Z : ℝ) :
    let S := !₂[(kerrPolarToSpin γ η θ).1, (kerrPolarToSpin γ η θ).2, Z]
    (S 0 - 1 / (1 + γ ^ 2)) ^ 2 + (S 1 + γ / (1 + γ ^ 2)) ^ 2 = Real.exp (-2 * η) := by
  intro S
  have h1 : S 0 - 1 / (1 + γ ^ 2) = Real.exp (-η) * Real.cos θ := by
    simp [S, kerrPolarToSpin_apply]
  have h2 : S 1 + γ / (1 + γ ^ 2) = Real.exp (-η) * Real.sin θ := by
    simp [S, kerrPolarToSpin_apply]; ring
  rw [h1, h2, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
    ← Real.exp_nat_mul]
  congr 1; ring

private lemma polarSpin_inj_of_eq_c {γ η₁ θ₁ Z₁ η₂ θ₂ Z₂ : ℝ} (hγ : 0 < γ)
    (hxi : kerrConservedXi γ η₁ θ₁ = kerrConservedXi γ η₂ θ₂)
    (hS : (!₂[(kerrPolarToSpin γ η₁ θ₁).1, (kerrPolarToSpin γ η₁ θ₁).2, Z₁] :
        EuclideanSpace ℝ (Fin 3)) =
      !₂[(kerrPolarToSpin γ η₂ θ₂).1, (kerrPolarToSpin γ η₂ θ₂).2, Z₂]) :
    η₁ = η₂ ∧ θ₁ = θ₂ ∧ Z₁ = Z₂ := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hS
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hS
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hS
  have hZ : Z₁ = Z₂ := h2
  have hexp : Real.exp (-2 * η₁) = Real.exp (-2 * η₂) := by
    have hs1 := spin_horiz_dist_sq_c γ η₁ θ₁ Z₁
    have hs2 := spin_horiz_dist_sq_c γ η₂ θ₂ Z₂
    dsimp only at hs1 hs2
    rw [← hs1, ← hs2]
    congr 2
    · exact congrArg (· - 1 / (1 + γ ^ 2)) h0
    · exact congrArg (· + γ / (1 + γ ^ 2)) h1
  have hη : η₁ = η₂ := by linarith [Real.exp_injective hexp]
  have hθ : θ₁ = θ₂ := by
    simp only [kerrConservedXi_apply] at hxi
    apply mul_left_cancel₀ hγ.ne'
    linarith [hxi, hη]
  exact ⟨hη, hθ, hZ⟩

private lemma deriv_kerrPotential_pos_mid_c {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ₁ : kerrMinTheta γ ξ < θ) (hθ₂ : θ < kerrMaxTheta γ ξ) :
    0 < deriv (kerrPotential γ ξ) θ := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  have hlt : kerrCritAux γ θ < -γ * Real.exp (-ξ) := by
    rcases le_or_gt θ (3 * Real.pi / 2 - kerrBeta γ) with hle | hgt
    · rw [← kerrCritAux_kerrMinTheta hγ hξ]
      exact kerrCritAux_strictAntiOn hγ ⟨h1.1.le, h1.2.le⟩ ⟨h1.1.le.trans hθ₁.le, hle⟩ hθ₁
    · rw [← kerrCritAux_kerrMaxTheta hγ hξ]
      exact kerrCritAux_strictMonoOn hγ ⟨hgt.le, (hθ₂.trans h2.2).le⟩ ⟨h2.1.le, h2.2.le⟩ hθ₂
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul - γ * hexp

private lemma exists_turning_of_well_pos {γ ξ R θ_R : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hxi : ∀ t : ℝ, kerrConservedXi γ (η t) (θ t) = ξ)
    (hnorm : ∀ t : ℝ, (kerrPolarToSpin γ (η t) (θ t)).1 ^ 2 +
      (kerrPolarToSpin γ (η t) (θ t)).2 ^ 2 + Z t ^ 2 = R ^ 2)
    (hZ0 : 0 < Z 0) (hθ0_lt : θ 0 < θ_R) (hpot_R : kerrPotential γ ξ θ_R = R ^ 2)
    (hIoo : ∀ θ' ∈ Set.Ioo (θ 0) θ_R, kerrPotential γ ξ θ' < R ^ 2)
    (hderivR : 0 < deriv (kerrPotential γ ξ) θ_R) :
    ∃ t₀ > 0, Z t₀ = 0 := by
  have hZ_cont : Continuous Z := cont_of_hasDerivAt_c (fun t ↦ (hODE t).2.2)
  have hθ_cont : Continuous θ := cont_of_hasDerivAt_c (fun t ↦ (hODE t).2.1)
  by_contra hno
  push Not at hno
  have hZ_pos : ∀ t : ℝ, 0 ≤ t → 0 < Z t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact hZ0
    · by_contra! hle
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc' ht hZ_cont.continuousOn ⟨hle, hZ0.le⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
        rw [← h] at hs_eq; linarith only [hZ0, hs_eq]
      exact hno s hs_pos hs_eq
  have hθ_lt : ∀ t : ℝ, 0 ≤ t → θ t < θ_R := fun t ht ↦ by
    by_contra! hge
    obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht hθ_cont.continuousOn
      ⟨hθ0_lt.le, hge⟩
    have hlaw := kerrPotential_energy_law (hxi s) (hnorm s)
    rw [hs_eq, hpot_R] at hlaw
    have hZs0 : Z s = 0 := sq_eq_zero_iff.mp (by linarith only [hlaw])
    linarith only [hZ_pos s hs_mem.1, hZs0]
  have hθ_mono : StrictMonoOn θ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos t ht.le
  have hne_set : (θ '' Ici 0).Nonempty := ⟨θ 0, 0, le_rfl, rfl⟩
  have hbdd : BddAbove (θ '' Ici 0) := ⟨θ_R, by rintro _ ⟨t, ht, rfl⟩; exact (hθ_lt t ht).le⟩
  let L := sSup (θ '' Ici 0)
  have hL_gt : θ 0 < L := (hθ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
    zero_lt_one).trans_le (le_csSup hbdd ⟨1, zero_le_one, rfl⟩)
  have hL_le : L ≤ θ_R := csSup_le hne_set (by rintro _ ⟨t, ht, rfl⟩; exact (hθ_lt t ht).le)
  have hlaw : ∀ t : ℝ, Z t ^ 2 + kerrPotential γ ξ (θ t) = R ^ 2 := fun t ↦
    kerrPotential_energy_law (hxi t) (hnorm t)
  have hθ_top : Tendsto θ atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨T, hT_nn, rfl⟩, hT_gt⟩ :=
      exists_lt_of_lt_csSup hne_set (by linarith only [hε] : L - ε < L)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hle := le_csSup hbdd ⟨t, hT_nn.trans ht, rfl⟩
    have hge := hθ_mono.monotoneOn hT_nn (hT_nn.trans ht) ht
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [hT_gt, hge]
  have hpot_L_le : kerrPotential γ ξ L ≤ R ^ 2 :=
    le_of_tendsto ((contDiff_kerrPotential γ ξ).continuous.continuousAt.tendsto.comp hθ_top)
      (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply]; linarith only [hlaw t, sq_nonneg (Z t)])
  have hpot_L : kerrPotential γ ξ L = R ^ 2 := by
    by_contra hne
    have hpot_lt : kerrPotential γ ξ L < R ^ 2 := lt_of_le_of_ne hpot_L_le hne
    set c := Real.sqrt (R ^ 2 - kerrPotential γ ξ L)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (sub_pos.mpr hpot_lt)
    have hZ_cont_lim : ContinuousAt (fun x ↦ Real.sqrt (R ^ 2 - kerrPotential γ ξ x)) L :=
      (continuous_const.sub (contDiff_kerrPotential γ ξ).continuous).sqrt.continuousAt
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      (hZ_cont_lim.tendsto.eventually (Ioi_mem_nhds (by linarith only [hc_pos] : c / 2 < c)))
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ :=
      exists_lt_of_lt_csSup hne_set (by linarith only [hε_pos] : L - ε < L)
    have hZ_ge : ∀ t ≥ t₀, c / 2 ≤ deriv θ t := fun t ht ↦ by
      have ht_ici : t ∈ Ici (0 : ℝ) := ht₀.trans ht
      have hle_L : θ t ≤ L := le_csSup hbdd ⟨t, ht_ici, rfl⟩
      have hge_t₀ : θ t₀ ≤ θ t := hθ_mono.monotoneOn ht₀ ht_ici ht
      have hdist : dist (θ t) L < ε := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_L)]; linarith only [ht₀_gt, hge_t₀]
      rw [(hODE t).2.1.deriv, ← Real.sqrt_sq (hZ_pos t ht_ici).le,
        show Z t ^ 2 = R ^ 2 - kerrPotential γ ξ (θ t) by linarith only [hlaw t]]
      exact (hε hdist).le
    let t₁ := t₀ + 4 * (L - θ t₀ + 1) / c
    have hL_ge : θ t₀ ≤ L := le_csSup hbdd ⟨t₀, ht₀, rfl⟩
    have ht₁_gt : t₀ < t₁ := by
      dsimp [t₁]; linarith [div_pos (by linarith : 0 < 4 * (L - θ t₀ + 1)) hc_pos]
    obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope θ Z ht₁_gt
      hθ_cont.continuousOn (fun t _ ↦ (hODE t).2.1)
    have hZ_u : c / 2 ≤ Z u := (hODE u).2.1.deriv ▸ hZ_ge u hu.1.le
    rw [eq_div_iff (sub_pos.mpr ht₁_gt).ne'] at hslope
    have hmul := mul_le_mul_of_nonneg_right hZ_u (sub_pos.mpr ht₁_gt).le
    have hcalc : (c / 2) * (t₁ - t₀) = 2 * (L - θ t₀ + 1) := by
      dsimp [t₁]; field_simp [hc_pos.ne']; ring
    have hθ_gt_L : L < θ t₁ := by linarith only [hslope, hmul, hcalc, hL_ge]
    exact absurd (le_csSup hbdd ⟨t₁, ht₀.trans ht₁_gt.le, rfl⟩) (not_le.mpr hθ_gt_L)
  have hL_eq : L = θ_R := le_antisymm hL_le <| by
    by_contra! hlt
    exact (hIoo L ⟨hL_gt, hlt⟩).ne hpot_L
  rw [hL_eq] at hθ_top
  have hZd_lim : Tendsto (fun t ↦ -(1 / 2) * deriv (kerrPotential γ ξ) (θ t)) atTop
      (𝓝 (-(1 / 2) * deriv (kerrPotential γ ξ) θ_R)) :=
    tendsto_const_nhds.mul ((continuous_deriv_kerrPot_c γ ξ).continuousAt.tendsto.comp hθ_top)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hZd_lim.eventually
    (Iio_mem_nhds (by linarith only [hderivR] :
      -(1 / 2) * deriv (kerrPotential γ ξ) θ_R < -(1 / 4) * deriv (kerrPotential γ ξ) θ_R)))
  set T₁ := max T₀ 1
  set d := (1 / 4) * deriv (kerrPotential γ ξ) θ_R
  have hd_pos : 0 < d := by dsimp [d]; linarith only [hderivR]
  set T₂ := T₁ + (Z T₁ + 1) / d
  have hZT₁_pos : 0 < Z T₁ := hZ_pos T₁ (by positivity)
  have hT₂_gt : T₁ < T₂ := by dsimp [T₂]; linarith [div_pos (by linarith : 0 < Z T₁ + 1) hd_pos]
  have hZd : ∀ t : ℝ, HasDerivAt Z (-(1 / 2) * deriv (kerrPotential γ ξ) (θ t)) t := fun t ↦ by
    have h := hasDerivAt_Z_of_kerrPolarODE hODE t
    rwa [hxi 0] at h
  obtain ⟨u, hu, hslope⟩ := exists_hasDerivAt_eq_slope Z
    (fun t ↦ -(1 / 2) * deriv (kerrPotential γ ξ) (θ t)) hT₂_gt hZ_cont.continuousOn
    (fun t _ ↦ hZd t)
  have hu_ge : T₀ ≤ u := (le_max_left T₀ 1).trans hu.1.le
  have hderiv_le : -(1 / 2) * deriv (kerrPotential γ ξ) (θ u) ≤ -d := by
    dsimp only [d]; linarith only [hT₀ u hu_ge]
  rw [eq_div_iff (sub_pos.mpr hT₂_gt).ne'] at hslope
  have hmul := mul_le_mul_of_nonneg_right hderiv_le (sub_pos.mpr hT₂_gt).le
  have hcalc : -d * (T₂ - T₁) = -(Z T₁ + 1) := by dsimp [T₂]; field_simp [hd_pos.ne']; ring
  have hZT₂_neg : Z T₂ ≤ -1 := by linarith only [hslope, hmul, hcalc]
  have hZT₂_pos : 0 < Z T₂ := hZ_pos T₂ (by linarith [le_max_right T₀ 1, hT₂_gt])
  linarith only [hZT₂_neg, hZT₂_pos]

private lemma const_pos_on_Ioo_of_ne_zero {f : ℝ → ℝ} {a b m : ℝ}
    (hf : Continuous f) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) (hm : m ∈ Set.Ioo a b) (hfm : 0 < f m) :
    ∀ x ∈ Set.Ioo a b, 0 < f x := fun x hx ↦ by
  by_contra! hle
  rcases le_total m x with hmx | hxm
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hmx hf.continuousOn ⟨hle, hfm.le⟩
    exact hne u ⟨hm.1.trans_le hu.1, hu.2.trans_lt hx.2⟩ hu0
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hxm hf.continuousOn ⟨hle, hfm.le⟩
    exact hne u ⟨hx.1.trans_le hu.1, hu.2.trans_lt hm.2⟩ hu0

private lemma const_neg_on_Ioo_of_ne_zero {f : ℝ → ℝ} {a b m : ℝ}
    (hf : Continuous f) (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) (hm : m ∈ Set.Ioo a b) (hfm : f m < 0) :
    ∀ x ∈ Set.Ioo a b, f x < 0 := fun x hx ↦ by
  have h := const_pos_on_Ioo_of_ne_zero hf.neg (fun y hy hy0 ↦ hne y hy (neg_eq_zero.mp hy0))
    hm (neg_pos.mpr hfm) x hx
  exact neg_pos.mp h

/-! ### 2. Case (c): Accessibility, Turning-Point Periodicity, and Global Confinement -/

/-- Case (c) parameter accessibility (`0 ≤ R < 1 / √(1 + γ²)`, L967–969): any `[0, 2π]` value
satisfying `U_ξ(θ₀) ≤ R²` (in particular any turning point `U_ξ(θ₀) = R²` with `θ₀ ∈ [0, 2π)`)
necessarily satisfies `ξ > ξ_c`. -/
theorem kerrDimer_smallR_accessible {γ ξ θ₀ R : ℝ} (hγ : 0 < γ)
    (hR_pos : 0 ≤ R) (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2))
    (hθ₀ : θ₀ ∈ Set.Icc 0 (2 * Real.pi)) (hpot : kerrPotential γ ξ θ₀ ≤ R ^ 2) :
    kerrCritXi γ < ξ := by
  by_contra! hξ_le
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hR2_lt : R ^ 2 < 1 / (1 + γ ^ 2) := by
    nlinarith only [hR_pos, hR_lt, hsq, div_pos one_pos (Real.sqrt_pos.mpr hpos)]
  have h2pi_le : kerrPotential γ ξ (2 * Real.pi) ≤ kerrPotential γ ξ θ₀ :=
    (kerrPotential_strictAntiOn_of_le_critXi hγ hξ_le).antitoneOn hθ₀ ⟨by positivity, le_rfl⟩ hθ₀.2
  linarith only [hpot, hR2_lt, h2pi_le, inv_one_add_sq_lt_kerrPotential_two_pi γ ξ]

/-- Case (c) potential-well periodicity from a turning point (`0 < R < 1 / √(1 + γ²)`, L970–972):
any polar ODE solution starting from rest (`Z 0 = 0`, `θ 0 = θ₀ ∈ [0, 2π)`) with `U_ξ(θ₀) = R²`
automatically has `ξ > ξ_c`, `θ₀ ∈ (0, θ^{(2)}(ξ))`, and is either one of the two constant
equatorial centres `S_±` (`\eqref{J2}`) or a non-constant periodic oscillation in `(0, θ^{(2)}(ξ))`
with exact minimal period `T = 2 |∫_{θ₀}^{θ_turn} (R² - U_ξ(θ'))^{-1/2} dθ'| > 0`. -/
theorem kerrDimer_smallR_turning_periodic {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_pos : 0 < R) (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2))
    (hθ₀_mem : θ₀ ∈ Set.Ico 0 (2 * Real.pi))
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    kerrCritXi γ < ξ ∧ θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) ∧
    ((θ₀ = kerrMinTheta γ ξ ∧ (∀ τ : ℝ, η τ = η 0 ∧ θ τ = θ₀ ∧ Z τ = 0) ∧
        ((∀ τ : ℝ, S τ = S_neg) ∨ (∀ τ : ℝ, S τ = S_pos))) ∨
      (kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 ∧
        ∃ θ_turn ∈ Set.Ioo 0 (kerrMaxTheta γ ξ), θ_turn ≠ θ₀ ∧ kerrPotential γ ξ θ_turn = R ^ 2 ∧
        IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
          MeasureTheory.volume θ₀ θ_turn ∧
        let T := 2 * |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
        0 < T ∧ (∀ τ : ℝ, θ τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ)) ∧
        IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
        (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
        (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0))) := by
  intro ξ S S_neg S_pos
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hR2_lt : R ^ 2 < 1 / (1 + γ ^ 2) := by nlinarith only [hR_pos, hR_lt, hsq]
  have hξ_crit : kerrCritXi γ < ξ :=
    kerrDimer_smallR_accessible hγ hR_pos.le hR_lt ⟨hθ₀_mem.1, hθ₀_mem.2.le⟩ hR0.le
  have hmax_gt : R ^ 2 < kerrMaxPotential γ ξ :=
    hR2_lt.trans (inv_one_add_sq_lt_kerrMaxPotential hγ hξ_crit).1
  have h0_gt : R ^ 2 < kerrPotential γ ξ 0 :=
    hmax_gt.trans (kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit)
  have h2pi_gt : R ^ 2 < kerrPotential γ ξ (2 * Real.pi) :=
    hR2_lt.trans (inv_one_add_sq_lt_kerrPotential_two_pi γ ξ)
  have hθ₀_pos : 0 < θ₀ := lt_of_le_of_ne hθ₀_mem.1 fun h ↦ by
    have hR0' : kerrPotential γ ξ θ₀ = R ^ 2 := hR0
    rw [← h] at hR0'; linarith only [hR0', h0_gt]
  have hθ₀_lt_max : θ₀ < kerrMaxTheta γ ξ := by
    by_contra! hle
    have hge := (kerrPotential_strictAntiOn_right hγ hξ_crit).antitoneOn
      ⟨hle, hθ₀_mem.2.le⟩ ⟨(kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit).2.2.le, le_rfl⟩ hθ₀_mem.2.le
    linarith only [hR0, hge, h2pi_gt]
  have hmin_le : kerrPotential γ ξ (kerrMinTheta γ ξ) ≤ R ^ 2 := by
    have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
    rw [← hR0]
    rcases le_total θ₀ (kerrMinTheta γ ξ) with hle | hge
    · exact (kerrPotential_strictAntiOn_left hγ hξ_crit).antitoneOn
        ⟨hθ₀_mem.1, hle⟩ ⟨hord.1.le, le_rfl⟩ hle
    · exact (kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
        ⟨le_rfl, hord.2.1.le⟩ ⟨hge, hθ₀_lt_max.le⟩ hge
  refine ⟨hξ_crit, ⟨hθ₀_pos, hθ₀_lt_max⟩, ?_⟩
  rcases eq_or_lt_of_le hmin_le with heq | hlt
  · left
    have hθ0_eq : θ₀ = kerrMinTheta γ ξ := by
      have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
      have hR0' : kerrPotential γ ξ θ₀ = R ^ 2 := hR0
      rcases lt_trichotomy θ₀ (kerrMinTheta γ ξ) with hlt1 | heq_m | hgt1
      · have h := (kerrPotential_strictAntiOn_left hγ hξ_crit)
          ⟨hθ₀_mem.1, hlt1.le⟩ ⟨hord.1.le, le_rfl⟩ hlt1
        linarith only [h, hR0', heq]
      · exact heq_m
      · have h := (kerrPotential_strictMonoOn_mid hγ hξ_crit)
          ⟨le_rfl, hord.2.1.le⟩ ⟨hgt1.le, hθ₀_lt_max.le⟩ hgt1
        linarith only [h, hR0', heq]
    have hderiv0 : deriv (kerrPotential γ ξ) θ₀ = 0 :=
      hθ0_eq ▸ deriv_kerrPotential_kerrMinTheta hγ hξ_crit
    have hZ_rhs : (kerrPolarToSpin γ (η 0) θ₀).2 + γ *
        ((kerrPolarToSpin γ (η 0) θ₀).1 ^ 2 + (kerrPolarToSpin γ (η 0) θ₀).2 ^ 2) = 0 := by
      have h := kerrPolar_Z_rhs_eq_neg_half_deriv γ (η 0) θ₀
      dsimp only at h; change _ = -(1 / 2) * deriv (kerrPotential γ ξ) θ₀ at h
      rw [hderiv0, mul_zero] at h; exact h
    let η_c : ℝ → ℝ := fun _ ↦ η 0; let θ_c : ℝ → ℝ := fun _ ↦ θ₀; let Z_c : ℝ → ℝ := fun _ ↦ 0
    have hODE_c : ∀ t : ℝ, HasDerivAt η_c (γ * Z_c t) t ∧ HasDerivAt θ_c (Z_c t) t ∧
        HasDerivAt Z_c ((kerrPolarToSpin γ (η_c t) (θ_c t)).2 + γ *
          ((kerrPolarToSpin γ (η_c t) (θ_c t)).1 ^ 2 +
            (kerrPolarToSpin γ (η_c t) (θ_c t)).2 ^ 2)) t := fun t ↦
      ⟨by dsimp only [η_c, Z_c]; rw [mul_zero]; exact hasDerivAt_const t (η 0),
       by dsimp only [θ_c, Z_c]; exact hasDerivAt_const t θ₀,
       by dsimp only [η_c, θ_c, Z_c]; rw [hZ_rhs]; exact hasDerivAt_const t (0 : ℝ)⟩
    obtain ⟨hη_c, hθ_c, hZ_c⟩ := kerrPolarODE_eq_of_init_eq hODE hODE_c rfl hθ0 hZ0
    have hη_c' : ∀ τ : ℝ, η τ = η 0 := congrFun hη_c
    have hθ_c' : ∀ τ : ℝ, θ τ = θ₀ := congrFun hθ_c
    have hZ_c' : ∀ τ : ℝ, Z τ = 0 := congrFun hZ_c
    have hR_eq : Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R := by
      rw [heq, Real.sqrt_sq hR_pos.le]
    have hη_eq : η 0 = kerrEta γ ξ (kerrMinTheta γ ξ) := by
      rw [← hθ0_eq]; exact (kerrEta_kerrConservedXi γ (η 0) θ₀).symm
    have hSτ : ∀ τ : ℝ, S τ = S 0 := fun τ ↦ by
      dsimp only [S]; rw [kerrPolarSpinCurve_apply, kerrPolarSpinCurve_apply,
        hη_c' τ, hθ_c' τ, hZ_c' τ, hθ0, hZ0]
    refine ⟨hθ0_eq, fun τ ↦ ⟨hη_c' τ, hθ_c' τ, hZ_c' τ⟩, ?_⟩
    rcases le_or_gt (Real.sin (kerrMinTheta γ ξ + kerrBeta γ)) 0 with hneg | hpos_s
    · left
      have hpol := kerrPolarToSpin_kerrMinTheta_neg hγ hξ_crit hneg
      dsimp only at hpol; rw [hR_eq] at hpol
      have hS0 : S 0 = S_neg := by
        dsimp only [S, S_neg]
        rw [kerrPolarSpinCurve_apply, hZ0, hθ0, hθ0_eq, hη_eq, hpol]
      exact fun τ ↦ (hSτ τ).trans hS0
    · right
      have hpol := kerrPolarToSpin_kerrMinTheta_pos hγ hξ_crit hpos_s.le
      dsimp only at hpol; rw [hR_eq] at hpol
      have hS0 : S 0 = S_pos := by
        dsimp only [S, S_pos]
        rw [kerrPolarSpinCurve_apply, hZ0, hθ0, hθ0_eq, hη_eq, hpol]
      exact fun τ ↦ (hSτ τ).trans hS0
  · right
    obtain ⟨θ_turn, hθt_mem, hne, hRt, _, hint, _, _, _, _, hrange, hSc, hSn, hper, hmin_p⟩ :=
      kerrPotential_well_periodic hγ hR_pos hξ_crit hODE hZ0 hθ0 ⟨hθ₀_pos.le, hθ₀_lt_max⟩ hR0
        ⟨hlt, hmax_gt⟩
    exact ⟨hlt, θ_turn, hθt_mem, hne, hRt, hint, by positivity, fun τ ↦ (hrange τ).2,
      hSc, hSn, hper, hmin_p⟩

/-- Global confinement and complete disappearance of aperiodic trajectories in Case (c)
(`0 < R < 1 / √(1 + γ²)`, L974–980): for ANY global polar ODE solution `(η, θ, Z)` on `‖S‖ = R`
(with arbitrary initial angle `θ 0 : ℝ` and arbitrary initial `Z 0 : ℝ`), setting
`k = ⌊θ 0 / (2π)⌋` and `ξ' = kerrConservedXi γ (η 0) (θ 0 - 2πk)`:
1. `ξ' > ξ_c`, and `θ(τ)` remains strictly confined inside
   `(2πk, 2πk + θ^{(2)}(ξ')) ⊂ (2πk, 2π(k+1))` for all `τ : ℝ` (so neither `θ` nor `η` can escape
   to `±∞`).
2. `S = kerrPolarSpinCurve γ η θ Z` is either constant at one of the two equatorial centres `S_±`
   (`\eqref{J2}`) or non-constant and periodic with exact minimal period `T > 0` (`S T' ≠ S 0` for
   all `T' ∈ (0, T)`). -/
theorem kerrDimer_smallR_all_confined_and_periodic {γ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_pos : 0 < R) (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2))
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hnorm0 : (kerrPolarToSpin γ (η 0) (θ 0)).1 ^ 2 +
      (kerrPolarToSpin γ (η 0) (θ 0)).2 ^ 2 + Z 0 ^ 2 = R ^ 2) :
    let k : ℤ := ⌊θ 0 / (2 * Real.pi)⌋
    let ξ' := kerrConservedXi γ (η 0) (θ 0 - 2 * Real.pi * k)
    let S := kerrPolarSpinCurve γ η θ Z
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    kerrCritXi γ < ξ' ∧
    (∀ τ : ℝ, θ τ ∈ Set.Ioo (2 * Real.pi * k) (2 * Real.pi * k + kerrMaxTheta γ ξ')) ∧
    IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    ((∀ τ : ℝ, η τ = η 0 ∧ θ τ = θ 0 ∧ Z τ = 0) ∧
        ((∀ τ : ℝ, S τ = S_neg) ∨ (∀ τ : ℝ, S τ = S_pos)) ∨
      ∃ T > 0, (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧
          S (τ + T) = S τ) ∧
        (∀ T' ∈ Set.Ioo 0 T, S T' ≠ S 0)) := by
  intro k ξ' S S_neg S_pos
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hR2_lt : R ^ 2 < 1 / (1 + γ ^ 2) := by nlinarith only [hR_pos, hR_lt, hsq]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hshift := (kerrPolarODE_shift_two_pi hODE).1 k
  obtain ⟨hODE', hpol, _⟩ := hshift
  let θ' : ℝ → ℝ := fun τ ↦ θ τ - 2 * Real.pi * k
  have hnorm0' : (kerrPolarToSpin γ (η 0) (θ' 0)).1 ^ 2 +
      (kerrPolarToSpin γ (η 0) (θ' 0)).2 ^ 2 + Z 0 ^ 2 = R ^ 2 := by
    dsimp [θ']; rw [hpol 0]; exact hnorm0
  have henergy' := fun τ ↦ kerrPolarODE_energy hODE' hnorm0' τ
  have hθ'_0_mem : θ' 0 ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp only [θ']
    have hlo : 2 * Real.pi * k ≤ θ 0 := by
      rw [mul_comm]; exact (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hhi : θ 0 < 2 * Real.pi * (k + 1) := by
      rw [mul_comm]; exact (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hξ_crit : kerrCritXi γ < ξ' :=
    kerrDimer_smallR_accessible hγ hR_pos.le hR_lt
      ⟨hθ'_0_mem.1, hθ'_0_mem.2.le⟩ (henergy' 0).2.2.2.2
  have hθ'_0_gt : 0 < θ' 0 := lt_of_le_of_ne hθ'_0_mem.1 fun h ↦ by
    have h0 : kerrPotential γ ξ' (θ' 0) ≤ R ^ 2 := (henergy' 0).2.2.2.2
    rw [← h] at h0
    have hlt := (inv_one_add_sq_lt_kerrMaxPotential hγ hξ_crit).1.trans
      (kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit)
    linarith only [h0, hlt, hR2_lt]
  have hθ'_cont : Continuous θ' := cont_of_hasDerivAt_c (fun t ↦ (hODE' t).2.1)
  have hθ'_Ioo_2pi : ∀ τ : ℝ, θ' τ ∈ Set.Ioo 0 (2 * Real.pi) := fun τ ↦ by
    have hne0 : ∀ s : ℝ, θ' s ≠ 0 := fun s hs ↦ by
      have h0 : kerrPotential γ ξ' (θ' s) ≤ R ^ 2 := (henergy' s).2.2.2.2
      rw [hs] at h0
      have hlt := (inv_one_add_sq_lt_kerrMaxPotential hγ hξ_crit).1.trans
        (kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit)
      linarith only [h0, hlt, hR2_lt]
    have hne2 : ∀ s : ℝ, θ' s ≠ 2 * Real.pi := fun s hs ↦ by
      have h0 : kerrPotential γ ξ' (θ' s) ≤ R ^ 2 := (henergy' s).2.2.2.2
      rw [hs] at h0
      linarith only [h0, inv_one_add_sq_lt_kerrPotential_two_pi γ ξ', hR2_lt]
    refine ⟨?_, ?_⟩
    · by_contra! hle
      rcases le_total 0 τ with hnn | hnp
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hnn hθ'_cont.continuousOn ⟨hle, hθ'_0_gt.le⟩
        exact hne0 s hs
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hnp hθ'_cont.continuousOn ⟨hle, hθ'_0_gt.le⟩
        exact hne0 s hs
    · by_contra! hle
      rcases le_total 0 τ with hnn | hnp
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hnn hθ'_cont.continuousOn
          ⟨hθ'_0_mem.2.le, hle⟩
        exact hne2 s hs
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hnp hθ'_cont.continuousOn
          ⟨hθ'_0_mem.2.le, hle⟩
        exact hne2 s hs
  have hmax_gt : R ^ 2 < kerrMaxPotential γ ξ' :=
    hR2_lt.trans (inv_one_add_sq_lt_kerrMaxPotential hγ hξ_crit).1
  have hθ'_Ioo_max : ∀ τ : ℝ, θ' τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ') := fun τ ↦ by
    refine ⟨(hθ'_Ioo_2pi τ).1, ?_⟩
    by_contra! hle
    have hge := (kerrPotential_strictAntiOn_right hγ hξ_crit).antitoneOn
      ⟨hle, (hθ'_Ioo_2pi τ).2.le⟩ ⟨(kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit).2.2.le, le_rfl⟩
      (hθ'_Ioo_2pi τ).2.le
    linarith only [(henergy' τ).2.2.2.2, hge, inv_one_add_sq_lt_kerrPotential_two_pi γ ξ', hR2_lt]
  have hθ_range : ∀ τ : ℝ, θ τ ∈ Set.Ioo (2 * Real.pi * k) (2 * Real.pi * k + kerrMaxTheta γ ξ') :=
    fun τ ↦ by
      have h := hθ'_Ioo_max τ; dsimp only [θ'] at h
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  obtain ⟨hSc, hSn⟩ := kerrPolarSpinCurve_isIntegralCurve hODE hR_pos.le hnorm0
  refine ⟨hξ_crit, hθ_range, hSc, hSn, ?_⟩
  have hmin_le : kerrPotential γ ξ' (kerrMinTheta γ ξ') ≤ R ^ 2 := by
    have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
    have hle := (henergy' 0).2.2.2.2
    rcases le_total (θ' 0) (kerrMinTheta γ ξ') with hle' | hge'
    · exact ((kerrPotential_strictAntiOn_left hγ hξ_crit).antitoneOn
        ⟨(hθ'_Ioo_max 0).1.le, hle'⟩ ⟨hord.1.le, le_rfl⟩ hle').trans hle
    · exact ((kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
        ⟨le_rfl, hord.2.1.le⟩ ⟨hge', (hθ'_Ioo_max 0).2.le⟩ hge').trans hle
  rcases eq_or_lt_of_le hmin_le with heq | hlt
  · left
    have hlaw0 : Z 0 ^ 2 + kerrPotential γ ξ' (θ' 0) = R ^ 2 := (henergy' 0).2.2.2.1
    have hmin_pot0 : kerrPotential γ ξ' (kerrMinTheta γ ξ') ≤ kerrPotential γ ξ' (θ' 0) := by
      have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
      rcases le_total (θ' 0) (kerrMinTheta γ ξ') with hle' | hge'
      · exact (kerrPotential_strictAntiOn_left hγ hξ_crit).antitoneOn
          ⟨(hθ'_Ioo_max 0).1.le, hle'⟩ ⟨hord.1.le, le_rfl⟩ hle'
      · exact (kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
          ⟨le_rfl, hord.2.1.le⟩ ⟨hge', (hθ'_Ioo_max 0).2.le⟩ hge'
    have hZ0 : Z 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith only [hlaw0, hmin_pot0, heq, sq_nonneg (Z 0)])
    have hR0' : kerrPotential γ (kerrConservedXi γ (η 0) (θ' 0)) (θ' 0) = R ^ 2 := by
      change kerrPotential γ ξ' (θ' 0) = R ^ 2
      rw [← hlaw0, hZ0, zero_pow two_ne_zero, zero_add]
    obtain ⟨_, _, (⟨_, hconst, hS_cases⟩ | ⟨hlt', _⟩)⟩ :=
      kerrDimer_smallR_turning_periodic hγ hR_pos hR_lt hθ'_0_mem hODE' hZ0 rfl hR0'
    · refine ⟨fun τ ↦ ⟨(hconst τ).1, ?_, (hconst τ).2.2⟩, ?_⟩
      · have h := (hconst τ).2.1; dsimp only [θ'] at h; linarith only [h]
      · have hS_eq : kerrPolarSpinCurve γ η θ' Z = S := funext fun τ ↦ by
          dsimp only [S]
          rw [kerrPolarSpinCurve_apply, kerrPolarSpinCurve_apply, hpol τ]
        have hS_cases' :
            (∀ τ : ℝ, kerrPolarSpinCurve γ η θ' Z τ = S_neg) ∨
            (∀ τ : ℝ, kerrPolarSpinCurve γ η θ' Z τ = S_pos) := hS_cases
        rwa [hS_eq] at hS_cases'
    · exfalso; linarith only [heq, hlt']
  · right
    have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
    have h0_gt : R ^ 2 < kerrPotential γ ξ' 0 :=
      hmax_gt.trans (kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit)
    have hcont : Continuous (kerrPotential γ ξ') := (contDiff_kerrPotential γ ξ').continuous
    obtain ⟨θ_L, hθL_icc, hθL_eq⟩ := intermediate_value_Icc' hord.1.le hcont.continuousOn
      ⟨hlt.le, h0_gt.le⟩
    obtain ⟨θ_R, hθR_icc, hθR_eq⟩ := intermediate_value_Icc hord.2.1.le hcont.continuousOn
      ⟨hlt.le, by rw [kerrMaxPotential_apply] at hmax_gt; exact hmax_gt.le⟩
    have hθL_mem : θ_L ∈ Set.Ioo 0 (kerrMinTheta γ ξ') :=
      ⟨lt_of_le_of_ne hθL_icc.1 fun h ↦ by rw [h, hθL_eq] at h0_gt; exact lt_irrefl _ h0_gt,
       lt_of_le_of_ne hθL_icc.2 fun h ↦ by rw [← h, hθL_eq] at hlt; exact lt_irrefl _ hlt⟩
    have hθR_mem : θ_R ∈ Set.Ioo (kerrMinTheta γ ξ') (kerrMaxTheta γ ξ') :=
      ⟨lt_of_le_of_ne hθR_icc.1 fun h ↦ by rw [h, hθR_eq] at hlt; exact lt_irrefl _ hlt,
       lt_of_le_of_ne hθR_icc.2 fun h ↦ by
         rw [kerrMaxPotential_apply, ← h, hθR_eq] at hmax_gt; exact lt_irrefl _ hmax_gt⟩
    have hIoo_LR : ∀ θ'' ∈ Set.Ioo θ_L θ_R, kerrPotential γ ξ' θ'' < R ^ 2 := fun θ'' hθ'' ↦ by
      rcases le_total θ'' (kerrMinTheta γ ξ') with hle | hge
      · exact hθL_eq ▸ (kerrPotential_strictAntiOn_left hγ hξ_crit)
          ⟨hθL_mem.1.le, hθL_mem.2.le⟩ ⟨hθL_mem.1.le.trans hθ''.1.le, hle⟩ hθ''.1
      · exact hθR_eq ▸ (kerrPotential_strictMonoOn_mid hγ hξ_crit)
          ⟨hge, hθ''.2.le.trans hθR_mem.2.le⟩ ⟨hθR_mem.1.le, hθR_mem.2.le⟩ hθ''.2
    have hderivR : 0 < deriv (kerrPotential γ ξ') θ_R :=
      deriv_kerrPotential_pos_mid_c hγ hξ_crit hθR_mem.1 hθR_mem.2
    have hturning : ∃ t₀ : ℝ, Z t₀ = 0 := by
      rcases lt_trichotomy (Z 0) 0 with hZ_neg | hZ_zero | hZ_pos
      · let η_r : ℝ → ℝ := fun t ↦ η (-t)
        let θ_r : ℝ → ℝ := fun t ↦ θ' (-t)
        let Z_r : ℝ → ℝ := fun t ↦ -Z (-t)
        have hODE_r : ∀ t : ℝ, HasDerivAt η_r (γ * Z_r t) t ∧ HasDerivAt θ_r (Z_r t) t ∧
            HasDerivAt Z_r ((kerrPolarToSpin γ (η_r t) (θ_r t)).2 + γ *
              ((kerrPolarToSpin γ (η_r t) (θ_r t)).1 ^ 2 +
                (kerrPolarToSpin γ (η_r t) (θ_r t)).2 ^ 2)) t := fun t ↦
          ⟨((hODE' (-t)).1.scomp t (hasDerivAt_neg t)).congr_deriv (by dsimp [Z_r]; simp),
           ((hODE' (-t)).2.1.scomp t (hasDerivAt_neg t)).congr_deriv (by dsimp [Z_r]; simp),
           (((hODE' (-t)).2.2.scomp t (hasDerivAt_neg t)).neg).congr_deriv
              (by dsimp [η_r, θ_r]; simp; ring)⟩
        have hθr0_lt : θ_r 0 < θ_R := by
          dsimp [θ_r]; rw [neg_zero]
          by_contra! hle
          have hge := (kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
            ⟨hθR_mem.1.le, hθR_mem.2.le⟩ ⟨hθR_mem.1.le.trans hle, (hθ'_Ioo_max 0).2.le⟩ hle
          have hpot0 := (henergy' 0).2.2.2.1
          linarith only [hge, hθR_eq, hpot0, sq_pos_of_ne_zero hZ_neg.ne]
        obtain ⟨s₀, _, hs₀⟩ := exists_turning_of_well_pos hODE_r
          (fun t ↦ by dsimp [η_r, θ_r]; exact (henergy' (-t)).1)
          (fun t ↦ by dsimp [η_r, θ_r, Z_r]; rw [neg_sq]; exact (henergy' (-t)).2.2.1)
          (by dsimp [Z_r]; rw [neg_zero]; exact neg_pos.mpr hZ_neg) hθr0_lt hθR_eq
          (fun θ'' hθ'' ↦ hIoo_LR θ'' ⟨by
            by_contra! hle
            have hpot0 := (henergy' 0).2.2.2.1
            have hlt_R : kerrPotential γ ξ' (θ' 0) < R ^ 2 :=
              by linarith only [hpot0, sq_pos_of_ne_zero hZ_neg.ne]
            have hge' : kerrPotential γ ξ' θ_L ≤ kerrPotential γ ξ' (θ' 0) := by
              by_contra! hlt_L
              have hlt1 := (kerrPotential_strictAntiOn_left hγ hξ_crit)
                ⟨(hθ'_Ioo_max 0).1.le, by
                  dsimp [θ_r] at hθ''; rw [neg_zero] at hθ''
                  linarith only [hθ''.1, hle, hθL_mem.2]⟩
                ⟨hθL_mem.1.le, hθL_mem.2.le⟩
                (by dsimp [θ_r] at hθ''; rw [neg_zero] at hθ''; linarith only [hle, hθ''.1])
              linarith only [hlt1, hlt_L]
            linarith only [hge', hlt_R, hθL_eq], hθ''.2⟩) hderivR
        exact ⟨-s₀, by dsimp [Z_r] at hs₀; linarith only [hs₀]⟩
      · exact ⟨0, hZ_zero⟩
      · have hθ0_lt : θ' 0 < θ_R := by
          by_contra! hle
          have hge := (kerrPotential_strictMonoOn_mid hγ hξ_crit).monotoneOn
            ⟨hθR_mem.1.le, hθR_mem.2.le⟩ ⟨hθR_mem.1.le.trans hle, (hθ'_Ioo_max 0).2.le⟩ hle
          have hpot0 := (henergy' 0).2.2.2.1
          linarith only [hge, hθR_eq, hpot0, sq_pos_of_ne_zero hZ_pos.ne']
        have hθL_lt : θ_L < θ' 0 := by
          by_contra! hle
          have hge := (kerrPotential_strictAntiOn_left hγ hξ_crit).antitoneOn
            ⟨(hθ'_Ioo_max 0).1.le, hle.trans hθL_mem.2.le⟩ ⟨hθL_mem.1.le, hθL_mem.2.le⟩ hle
          have hpot0 := (henergy' 0).2.2.2.1
          linarith only [hge, hθL_eq, hpot0, sq_pos_of_ne_zero hZ_pos.ne']
        obtain ⟨t₀, _, ht₀⟩ := exists_turning_of_well_pos hODE'
          (fun t ↦ (henergy' t).1) (fun t ↦ (henergy' t).2.2.1) hZ_pos hθ0_lt hθR_eq
          (fun θ'' hθ'' ↦ hIoo_LR θ'' ⟨hθL_lt.trans hθ''.1, hθ''.2⟩) hderivR
        exact ⟨t₀, ht₀⟩
    obtain ⟨t₀, ht₀⟩ := hturning
    let η_s : ℝ → ℝ := fun s ↦ η (t₀ + s)
    let θ_s : ℝ → ℝ := fun s ↦ θ' (t₀ + s)
    let Z_s : ℝ → ℝ := fun s ↦ Z (t₀ + s)
    have hODE_s : ∀ s : ℝ, HasDerivAt η_s (γ * Z_s s) s ∧ HasDerivAt θ_s (Z_s s) s ∧
        HasDerivAt Z_s ((kerrPolarToSpin γ (η_s s) (θ_s s)).2 + γ *
          ((kerrPolarToSpin γ (η_s s) (θ_s s)).1 ^ 2 +
            (kerrPolarToSpin γ (η_s s) (θ_s s)).2 ^ 2)) s := fun s ↦
      ⟨((hODE' (t₀ + s)).1.scomp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (one_smul ℝ _),
       ((hODE' (t₀ + s)).2.1.scomp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (one_smul ℝ _),
       ((hODE' (t₀ + s)).2.2.scomp s ((hasDerivAt_id s).const_add t₀)).congr_deriv (one_smul ℝ _)⟩
    have hxi_s0 : kerrConservedXi γ (η_s 0) (θ_s 0) = ξ' := by
      dsimp [η_s, θ_s]; rw [add_zero]; exact (henergy' t₀).1
    have hR0_s : kerrPotential γ (kerrConservedXi γ (η_s 0) (θ_s 0)) (θ_s 0) = R ^ 2 := by
      rw [hxi_s0]
      have hlaw : Z t₀ ^ 2 + kerrPotential γ ξ' (θ' t₀) = R ^ 2 := (henergy' t₀).2.2.2.1
      rw [ht₀, zero_pow two_ne_zero, zero_add] at hlaw
      dsimp only [θ_s]; rw [add_zero]; exact hlaw
    have hθs0_mem : θ_s 0 ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η_s 0) (θ_s 0))) := by
      rw [hxi_s0]; dsimp [θ_s]; rw [add_zero]; exact ⟨(hθ'_Ioo_max t₀).1.le, (hθ'_Ioo_max t₀).2⟩
    obtain ⟨θ_turn, _, hne_s, _, _, _, hτ₁_pos, hθs_τ₁, hZs_τ₁, _, _, _, _, hper_s, hmin_ps⟩ :=
      kerrPotential_well_periodic hγ hR_pos (by rw [hxi_s0]; exact hξ_crit) hODE_s
        (by simpa [Z_s] using ht₀) rfl hθs0_mem hR0_s
        ⟨by rw [hxi_s0]; exact hlt, by rw [hxi_s0]; exact hmax_gt⟩
    set τ₁ := |∫ θ'' in (θ_s 0)..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ' θ'')|
    have hτ₁_eq : τ₁ = |∫ θ'' in (θ_s 0)..θ_turn,
        1 / Real.sqrt (R ^ 2 - kerrPotential γ (kerrConservedXi γ (η_s 0) (θ_s 0)) θ'')| := by
      rw [hxi_s0]
    rw [← hτ₁_eq] at hτ₁_pos hθs_τ₁ hZs_τ₁ hper_s hmin_ps
    set T := 2 * τ₁
    have hT_pos : 0 < T := by positivity
    have hper : ∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ :=
      fun τ ↦ by
        have hp := hper_s (τ - t₀)
        have h1 : t₀ + (τ - t₀ + T) = τ + T := by ring
        have h2 : t₀ + (τ - t₀) = τ := by ring
        dsimp [η_s, θ_s, Z_s] at hp; rw [h1, h2] at hp
        have hθ_per : θ (τ + T) = θ τ := by dsimp [θ'] at hp; linarith only [hp.2.1]
        refine ⟨hp.1, hθ_per, hp.2.2.1, ?_⟩
        simp only [S, kerrPolarSpinCurve_apply, hp.1, hθ_per, hp.2.2.1]
    have hZ_s0 : Z_s 0 = 0 := by simpa [Z_s] using ht₀
    have hZ_half_ne : ∀ s ∈ Set.Ioo 0 τ₁, Z_s s ≠ 0 := fun s hs hzs ↦ by
      have hODE_sh : ∀ t : ℝ, HasDerivAt (fun u ↦ η_s (s + u)) (γ * Z_s (s + t)) t ∧
          HasDerivAt (fun u ↦ θ_s (s + u)) (Z_s (s + t)) t ∧
          HasDerivAt (fun u ↦ Z_s (s + u))
            ((kerrPolarToSpin γ (η_s (s + t)) (θ_s (s + t))).2 + γ *
              ((kerrPolarToSpin γ (η_s (s + t)) (θ_s (s + t))).1 ^ 2 +
                (kerrPolarToSpin γ (η_s (s + t)) (θ_s (s + t))).2 ^ 2)) t := fun t ↦
        ⟨((hODE_s (s + t)).1.scomp t ((hasDerivAt_id t).const_add s)).congr_deriv (one_smul ℝ _),
         ((hODE_s (s + t)).2.1.scomp t ((hasDerivAt_id t).const_add s)).congr_deriv (one_smul ℝ _),
         ((hODE_s (s + t)).2.2.scomp t ((hasDerivAt_id t).const_add s)).congr_deriv (one_smul ℝ _)⟩
      have hr := (kerrPolarODE_time_reversal hODE_sh (by simpa using hzs) s).2.1
      rw [add_neg_cancel, show s + s = 2 * s by ring] at hr
      have hmem : 2 * s ∈ Set.Ioo 0 T := ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      exact (hmin_ps (2 * s) hmem).1 hr.symm
    have hsym_hi : ∀ s : ℝ, θ_s s = θ_s (T - s) ∧ Z_s s = -Z_s (T - s) := fun s ↦ by
      have hr := kerrPolarODE_time_reversal hODE_s hZ_s0 (T - s)
      have hp := hper_s (s - T)
      have h1 : s - T + T = s := by ring
      have h2 : -(T - s) = s - T := by ring
      rw [h1] at hp; rw [h2] at hr
      exact ⟨hp.2.1.trans hr.2.1, by linarith only [hp.2.2.1, hr.2.2]⟩
    have hZ_cont_s : Continuous Z_s := cont_of_hasDerivAt_c (fun t ↦ (hODE_s t).2.2)
    have hθ_cont_s : Continuous θ_s := cont_of_hasDerivAt_c (fun t ↦ (hODE_s t).2.1)
    have hs_inj_Ico : ∀ s₁ ∈ Set.Ico 0 T, ∀ s₂ ∈ Set.Ico 0 T,
        θ_s s₁ = θ_s s₂ → Z_s s₁ = Z_s s₂ → s₁ = s₂ := by
      have hm_mem : τ₁ / 2 ∈ Set.Ioo 0 τ₁ := ⟨half_pos hτ₁_pos, half_lt_self hτ₁_pos⟩
      have hZ_upper_ne : ∀ s ∈ Set.Ioo τ₁ T, Z_s s ≠ 0 := fun s hs hzs ↦ by
        have h := (hsym_hi s).2
        rw [hzs, zero_eq_neg] at h
        exact hZ_half_ne (T - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩ h
      have hzero_case : ∀ s ∈ Set.Ico 0 T, Z_s s = 0 → s = 0 ∨ s = τ₁ := fun s hs hzs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hpos_s
        · exact Or.inl rfl
        · rcases lt_trichotomy s τ₁ with hlt1 | rfl | hgt1
          · exact absurd hzs (hZ_half_ne s ⟨hpos_s, hlt1⟩)
          · exact Or.inr rfl
          · exact absurd hzs (hZ_upper_ne s ⟨hgt1, hs.2⟩)
      intro s₁ hs₁ s₂ hs₂ hθ_eq hZ_eq
      rcases eq_or_ne (Z_s s₁) 0 with hZ0' | hZ_ne'
      · have hZ20 : Z_s s₂ = 0 := hZ_eq.symm.trans hZ0'
        rcases hzero_case s₁ hs₁ hZ0' with rfl | rfl <;>
          rcases hzero_case s₂ hs₂ hZ20 with rfl | rfl
        · rfl
        · exfalso; exact hne_s (hθs_τ₁.symm.trans hθ_eq.symm)
        · exfalso; exact hne_s (hθs_τ₁.symm.trans hθ_eq)
        · rfl
      · rcases lt_or_gt_of_ne (hZ_half_ne (τ₁ / 2) hm_mem) with hm_neg | hm_pos
        · have hlo_neg : ∀ s ∈ Set.Ioo 0 τ₁, Z_s s < 0 :=
            const_neg_on_Ioo_of_ne_zero hZ_cont_s hZ_half_ne hm_mem hm_neg
          have hhi_pos : ∀ s ∈ Set.Ioo τ₁ T, 0 < Z_s s := fun s hs ↦ by
            have h := (hsym_hi s).2
            have hlt := hlo_neg (T - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
            linarith only [h, hlt]
          have hanti_lo : StrictAntiOn θ_s (Set.Ioo 0 τ₁) :=
            strictAntiOn_of_deriv_neg (convex_Ioo 0 τ₁) hθ_cont_s.continuousOn fun t ht ↦ by
              rw [interior_Ioo] at ht; rw [(hODE_s t).2.1.deriv]; exact hlo_neg t ht
          have hmono_hi : StrictMonoOn θ_s (Set.Ioo τ₁ T) :=
            strictMonoOn_of_deriv_pos (convex_Ioo τ₁ T) hθ_cont_s.continuousOn fun t ht ↦ by
              rw [interior_Ioo] at ht; rw [(hODE_s t).2.1.deriv]; exact hhi_pos t ht
          rcases lt_or_gt_of_ne hZ_ne' with hs1_neg | hs1_pos
          · have h1 : s₁ ∈ Set.Ioo 0 τ₁ := by
              rcases lt_trichotomy s₁ τ₁ with hlt1 | rfl | hgt1
              · exact ⟨lt_of_le_of_ne hs₁.1 (fun h ↦ by subst h; linarith only [hZ_s0, hs1_neg]),
                  hlt1⟩
              · exfalso; linarith only [hZs_τ₁, hs1_neg]
              · exfalso; linarith only [hhi_pos s₁ ⟨hgt1, hs₁.2⟩, hs1_neg]
            have h2 : s₂ ∈ Set.Ioo 0 τ₁ := by
              have hs2_neg : Z_s s₂ < 0 := hZ_eq ▸ hs1_neg
              rcases lt_trichotomy s₂ τ₁ with hlt2 | rfl | hgt2
              · exact ⟨lt_of_le_of_ne hs₂.1 (fun h ↦ by subst h; linarith only [hZ_s0, hs2_neg]),
                  hlt2⟩
              · exfalso; linarith only [hZs_τ₁, hs2_neg]
              · exfalso; linarith only [hhi_pos s₂ ⟨hgt2, hs₂.2⟩, hs2_neg]
            exact ((hanti_lo.eq_iff_eq h1 h2).mp hθ_eq).symm
          · have h1 : s₁ ∈ Set.Ioo τ₁ T := by
              rcases lt_trichotomy s₁ τ₁ with hlt1 | rfl | hgt1
              · exfalso
                rcases eq_or_lt_of_le hs₁.1 with rfl | hp
                · linarith only [hZ_s0, hs1_pos]
                · linarith only [hlo_neg s₁ ⟨hp, hlt1⟩, hs1_pos]
              · exfalso; linarith only [hZs_τ₁, hs1_pos]
              · exact ⟨hgt1, hs₁.2⟩
            have h2 : s₂ ∈ Set.Ioo τ₁ T := by
              have hs2_pos : 0 < Z_s s₂ := hZ_eq ▸ hs1_pos
              rcases lt_trichotomy s₂ τ₁ with hlt2 | rfl | hgt2
              · exfalso
                rcases eq_or_lt_of_le hs₂.1 with rfl | hp
                · linarith only [hZ_s0, hs2_pos]
                · linarith only [hlo_neg s₂ ⟨hp, hlt2⟩, hs2_pos]
              · exfalso; linarith only [hZs_τ₁, hs2_pos]
              · exact ⟨hgt2, hs₂.2⟩
            exact (hmono_hi.eq_iff_eq h1 h2).mp hθ_eq
        · have hlo_pos : ∀ s ∈ Set.Ioo 0 τ₁, 0 < Z_s s :=
            const_pos_on_Ioo_of_ne_zero hZ_cont_s hZ_half_ne hm_mem hm_pos
          have hhi_neg : ∀ s ∈ Set.Ioo τ₁ T, Z_s s < 0 := fun s hs ↦ by
            have h := (hsym_hi s).2
            have hgt := hlo_pos (T - s) ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
            linarith only [h, hgt]
          have hmono_lo : StrictMonoOn θ_s (Set.Ioo 0 τ₁) :=
            strictMonoOn_of_deriv_pos (convex_Ioo 0 τ₁) hθ_cont_s.continuousOn fun t ht ↦ by
              rw [interior_Ioo] at ht; rw [(hODE_s t).2.1.deriv]; exact hlo_pos t ht
          have hanti_hi : StrictAntiOn θ_s (Set.Ioo τ₁ T) :=
            strictAntiOn_of_deriv_neg (convex_Ioo τ₁ T) hθ_cont_s.continuousOn fun t ht ↦ by
              rw [interior_Ioo] at ht; rw [(hODE_s t).2.1.deriv]; exact hhi_neg t ht
          rcases lt_or_gt_of_ne hZ_ne' with hs1_neg | hs1_pos
          · have h1 : s₁ ∈ Set.Ioo τ₁ T := by
              rcases lt_trichotomy s₁ τ₁ with hlt1 | rfl | hgt1
              · exfalso
                rcases eq_or_lt_of_le hs₁.1 with rfl | hp
                · linarith only [hZ_s0, hs1_neg]
                · linarith only [hlo_pos s₁ ⟨hp, hlt1⟩, hs1_neg]
              · exfalso; linarith only [hZs_τ₁, hs1_neg]
              · exact ⟨hgt1, hs₁.2⟩
            have h2 : s₂ ∈ Set.Ioo τ₁ T := by
              have hs2_neg : Z_s s₂ < 0 := hZ_eq ▸ hs1_neg
              rcases lt_trichotomy s₂ τ₁ with hlt2 | rfl | hgt2
              · exfalso
                rcases eq_or_lt_of_le hs₂.1 with rfl | hp
                · linarith only [hZ_s0, hs2_neg]
                · linarith only [hlo_pos s₂ ⟨hp, hlt2⟩, hs2_neg]
              · exfalso; linarith only [hZs_τ₁, hs2_neg]
              · exact ⟨hgt2, hs₂.2⟩
            exact ((hanti_hi.eq_iff_eq h1 h2).mp hθ_eq).symm
          · have h1 : s₁ ∈ Set.Ioo 0 τ₁ := by
              rcases lt_trichotomy s₁ τ₁ with hlt1 | rfl | hgt1
              · exact ⟨lt_of_le_of_ne hs₁.1 (fun h ↦ by subst h; linarith only [hZ_s0, hs1_pos]),
                  hlt1⟩
              · exfalso; linarith only [hZs_τ₁, hs1_pos]
              · exfalso; linarith only [hhi_neg s₁ ⟨hgt1, hs₁.2⟩, hs1_pos]
            have h2 : s₂ ∈ Set.Ioo 0 τ₁ := by
              have hs2_pos : 0 < Z_s s₂ := hZ_eq ▸ hs1_pos
              rcases lt_trichotomy s₂ τ₁ with hlt2 | rfl | hgt2
              · exact ⟨lt_of_le_of_ne hs₂.1 (fun h ↦ by subst h; linarith only [hZ_s0, hs2_pos]),
                  hlt2⟩
              · exfalso; linarith only [hZs_τ₁, hs2_pos]
              · exfalso; linarith only [hhi_neg s₂ ⟨hgt2, hs₂.2⟩, hs2_pos]
            exact (hmono_lo.eq_iff_eq h1 h2).mp hθ_eq
    have hmin_S : ∀ T' ∈ Set.Ioo 0 T, S T' ≠ S 0 := fun T' hT' heq ↦ by
      have hS_inj := polarSpin_inj_of_eq_c hγ
        ((henergy' T').1.trans (henergy' 0).1.symm)
        (by
          have heq' := heq
          dsimp only [S] at heq'
          rw [kerrPolarSpinCurve_apply, kerrPolarSpinCurve_apply, ← hpol T', ← hpol 0] at heq'
          exact heq')
      have hθs_eq : θ_s (T' - t₀) = θ_s (-t₀) := by
        dsimp [θ_s]; rw [add_sub_cancel, add_neg_cancel]; exact hS_inj.2.1
      have hZs_eq : Z_s (T' - t₀) = Z_s (-t₀) := by
        dsimp [Z_s]; rw [add_sub_cancel, add_neg_cancel]; exact hS_inj.2.2
      have hper_Z : ∀ x : ℝ, Z_s (x + T) = Z_s x := fun x ↦ (hper_s x).2.2.1
      have hper_θ : ∀ x : ℝ, θ_s (x + T) = θ_s x := fun x ↦ (hper_s x).2.1
      have hnat : ∀ n : ℕ, ∀ y : ℝ, θ_s (y + n * T) = θ_s y ∧ Z_s (y + n * T) = Z_s y := fun n ↦ by
        induction n with
        | zero => intro y; simp
        | succ n ih =>
          intro y
          have hid : y + ((n + 1 : ℕ) : ℝ) * T = (y + (n : ℕ) * T) + T := by push_cast; ring
          rw [hid, hper_θ, hper_Z]; exact ih y
      have hz : ∀ m : ℤ, ∀ y : ℝ, θ_s (y + m * T) = θ_s y ∧ Z_s (y + m * T) = Z_s y := fun m y ↦ by
        cases m with
        | ofNat n => simpa using hnat n y
        | negSucc n =>
          have h := hnat (n + 1) (y + (Int.negSucc n : ℤ) * T)
          have hid : y + (Int.negSucc n : ℤ) * T + ((n + 1 : ℕ) : ℝ) * T = y := by
            rw [Int.negSucc_eq]; push_cast; ring
          rw [hid] at h; exact ⟨h.1.symm, h.2.symm⟩
      let m₁ : ℤ := ⌊(-t₀) / T⌋
      let m₂ : ℤ := ⌊(T' - t₀) / T⌋
      let r₁ : ℝ := (-t₀) - m₁ * T
      let r₂ : ℝ := (T' - t₀) - m₂ * T
      have hr₁_mem : r₁ ∈ Set.Ico 0 T :=
        ⟨by linarith only [(le_div_iff₀ hT_pos).mp (Int.floor_le ((-t₀) / T))],
         by linarith only [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one ((-t₀) / T))]⟩
      have hr₂_mem : r₂ ∈ Set.Ico 0 T :=
        ⟨by linarith only [(le_div_iff₀ hT_pos).mp (Int.floor_le ((T' - t₀) / T))],
         by linarith only [(div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one ((T' - t₀) / T))]⟩
      have hr_θ : θ_s r₁ = θ_s r₂ := by
        have h1 := (hz (-m₁) (-t₀)).1
        have h2 := (hz (-m₂) (T' - t₀)).1
        simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
        rw [h1, h2, hθs_eq]
      have hr_Z : Z_s r₁ = Z_s r₂ := by
        have h1 := (hz (-m₁) (-t₀)).2
        have h2 := (hz (-m₂) (T' - t₀)).2
        simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
        rw [h1, h2, hZs_eq]
      have hr_eq : r₁ = r₂ := hs_inj_Ico r₁ hr₁_mem r₂ hr₂_mem hr_θ hr_Z
      have hT'_eq : T' = ((m₂ - m₁ : ℤ) : ℝ) * T := by
        dsimp [r₁, r₂] at hr_eq; push_cast; linarith only [hr_eq]
      rcases le_or_gt (m₂ - m₁) 0 with hm_le | hm_gt
      · have hle0 : ((m₂ - m₁ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hm_le
        nlinarith only [hT'_eq, hT_pos, hle0, hT'.1]
      · have hge1 : (1 : ℝ) ≤ ((m₂ - m₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m₂ - m₁)
        nlinarith only [hT'_eq, hT_pos, hge1, hT'.2]
    exact ⟨T, hT_pos, hper, hmin_S⟩

/-- Thickets of closed orbits surrounding BOTH equatorial centres `S_-` and `S_+` in Case (c)
(`0 < R < 1 / √(1 + γ²)`, L978–980, Fig. 4b): for every `ε > 0`, both the `ε`-ball around
`S_-` and the `ε`-ball around `S_+` contain non-constant periodic trajectories on `‖S‖ = R`
disjoint from the corresponding centre with minimal period `T > 0`. -/
theorem kerrDimer_smallR_two_centres_surrounded {γ R ε : ℝ} (hγ : 0 < γ)
    (hR_pos : 0 < R) (hR_lt : R < 1 / Real.sqrt (1 + γ ^ 2)) (hε : 0 < ε) :
    let S_neg : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    let S_pos : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    (∃ ξ > kerrCritXi γ, ∃ θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ),
      ∃ η θ Z : ℝ → ℝ, ∃ T > 0,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 ∧ θ₀ ≠ kerrMinTheta γ ξ ∧
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
      (∀ τ : ℝ, S τ ∈ Metric.ball S_neg ε ∧ S τ ≠ S_neg) ∧
      (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
      (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0)) ∧
    (∃ ξ > kerrCritXi γ, ∃ θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ),
      ∃ η θ Z : ℝ → ℝ, ∃ T > 0,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 ∧ θ₀ ≠ kerrMinTheta γ ξ ∧
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
      (∀ τ : ℝ, S τ ∈ Metric.ball S_pos ε ∧ S τ ≠ S_pos) ∧
      (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
      (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0)) := by
  intro S_neg S_pos
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hlo_lt : 1 / Real.sqrt (1 + γ ^ 2) < γ⁻¹ := by
    rw [one_div, inv_lt_inv₀ (Real.sqrt_pos.mpr hpos) hγ]
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ < Real.sqrt (1 + γ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith only)
  have hR_inv : R < γ⁻¹ := hR_lt.trans hlo_lt
  constructor
  · obtain ⟨ξ₁, hξ₁, hR_eq, hpol⟩ := exists_xi_kerrMinTheta_neg hγ hR_pos hR_inv
    have hsin_ne : Real.sin (kerrMinTheta γ ξ₁ + kerrBeta γ) ≠ 0 := fun h0 ↦ by
      have hpot := kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ₁)
      rw [h0, zero_pow two_ne_zero, zero_div] at hpot
      have hR2 : R ^ 2 = 0 := by rw [← hR_eq, Real.sq_sqrt (kerrPotential_nonneg _ _ _), hpot]
      linarith only [sq_pos_of_pos hR_pos, hR2]
    have hS_eq :
        !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
        (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] =
      S_neg := by rw [hpol]
    have hcen_eq : kerrSpinVF γ R
        !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
          (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] = 0 := by
      rw [hS_eq]
      exact ((kerrSpinVF_smallR_equilibria hγ hR_pos hR_lt S_neg).mpr (Or.inr rfl)).2
    obtain ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, _, _, hODE, hZ0, hθ0, hxi0, hR0, hθ_ne,
        _, hSc, hSn, hball, hper, hmin_p⟩ :=
      kerrDimer_periodic_near_centre hγ hR_pos hξ₁ hR_eq hsin_ne hcen_eq hε
    rw [hS_eq] at hball
    exact ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, hODE, hZ0, hθ0, hxi0, hR0, hθ_ne,
      hSc, hSn, hball, hper, hmin_p⟩
  · obtain ⟨ξ₁, hξ₁, hR_eq, hpol⟩ := exists_xi_kerrMinTheta_pos hγ hR_pos hR_lt
    have hsin_ne : Real.sin (kerrMinTheta γ ξ₁ + kerrBeta γ) ≠ 0 := fun h0 ↦ by
      have hpot := kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ₁)
      rw [h0, zero_pow two_ne_zero, zero_div] at hpot
      have hR2 : R ^ 2 = 0 := by rw [← hR_eq, Real.sq_sqrt (kerrPotential_nonneg _ _ _), hpot]
      linarith only [sq_pos_of_pos hR_pos, hR2]
    have hS_eq :
        !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
          (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] =
        S_pos := by rw [hpol]
    have hcen_eq : kerrSpinVF γ R
        !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
          (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] = 0 := by
      rw [hS_eq]
      exact ((kerrSpinVF_smallR_equilibria hγ hR_pos hR_lt S_pos).mpr (Or.inl rfl)).2
    obtain ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, _, _, hODE, hZ0, hθ0, hxi0, hR0, hθ_ne,
        _, hSc, hSn, hball, hper, hmin_p⟩ :=
      kerrDimer_periodic_near_centre hγ hR_pos hξ₁ hR_eq hsin_ne hcen_eq hε
    rw [hS_eq] at hball
    exact ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, hODE, hZ0, hθ0, hxi0, hR0, hθ_ne,
      hSc, hSn, hball, hper, hmin_p⟩

/-! ### 3. Borderline `R = (1 + γ²)^{-1/2}` Focus-Saddle Collision -/

/-- Borderline focus-saddle collision at `R_c = 1 / √(1 + γ²)` (`γ > 0`, L975–978, Fig. 4a):
as `r → R_c⁺`, the two latitudinal foci `\eqref{J1}` coalesce with the positive-`X` equatorial
point `S_+ = (1/(1+γ²), -γ/(1+γ²), 0)`, where the tangent-plane linearization `A` is nilpotent
of index `2` (`A² v = 0` on `⟪S_+, v⟫ = 0`, `A v ≠ 0` for `v = (γ, 1, 0)`), while `S_-` remains
a nondegenerate linear centre. -/
theorem kerrDimer_critR_collision {γ : ℝ} (hγ : 0 < γ) :
    let R_c := 1 / Real.sqrt (1 + γ ^ 2)
    let S_plus : EuclideanSpace ℝ (Fin 3) := !₂[1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), 0]
    let S_minus : EuclideanSpace ℝ (Fin 3) := !₂[-(1 / (1 + γ ^ 2)), -γ / (1 + γ ^ 2), 0]
    let A := fderiv ℝ (kerrSpinVF γ R_c) S_plus
    Tendsto (fun r ↦ kerrLatitudinalFocus γ r 1) (𝓝[>] R_c) (𝓝 S_plus) ∧
    Tendsto (fun r ↦ kerrLatitudinalFocus γ r (-1)) (𝓝[>] R_c) (𝓝 S_plus) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_plus, v⟫ = 0 → A (A v) = 0) ∧
    (∃ v : EuclideanSpace ℝ (Fin 3), ⟪S_plus, v⟫ = 0 ∧ A v ≠ 0) ∧
    (∃ lam : ℝ, 0 < lam ∧ ∀ v : EuclideanSpace ℝ (Fin 3), ⟪S_minus, v⟫ = 0 →
      fderiv ℝ (kerrSpinVF γ R_c) S_minus (fderiv ℝ (kerrSpinVF γ R_c) S_minus v) =
        -(lam ^ 2) • v) := by
  intro R_c S_plus S_minus A
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hR_pos : 0 < R_c := div_pos one_pos (Real.sqrt_pos.mpr hpos)
  have hR_sq : R_c ^ 2 = 1 / (1 + γ ^ 2) := by
    dsimp [R_c]; rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  have hγR_sq : γ ^ 2 * R_c ^ 2 = γ ^ 2 / (1 + γ ^ 2) := by rw [hR_sq]; ring
  have hγR_le : γ ^ 2 * R_c ^ 2 ≤ 1 := by
    rw [hγR_sq, div_le_one hpos]; linarith only
  have hsqrt_rad : Real.sqrt (1 - γ ^ 2 * R_c ^ 2) = R_c := by
    have h1 : 1 - γ ^ 2 * R_c ^ 2 = R_c ^ 2 := by rw [hR_sq]; field_simp [hpos.ne']; ring
    rw [h1, Real.sqrt_sq hR_pos.le]
  have hS_plus_eq : (!₂[(1 : ℝ) * R_c * Real.sqrt (1 - γ ^ 2 * R_c ^ 2), -γ * R_c ^ 2, 0] :
      EuclideanSpace ℝ (Fin 3)) = S_plus := by
    rw [hsqrt_rad, one_mul, ← sq, hR_sq]
    ext i; fin_cases i <;> simp [S_plus]; ring
  have hlin_plus := fderiv_kerrSpinVF_equatorial hR_pos (Or.inl rfl) hγR_le
  rw [hS_plus_eq, hsqrt_rad, one_mul, sub_self, mul_zero] at hlin_plus
  have hlim_z (s : ℝ) : Tendsto (fun r : ℝ ↦ s * Real.sqrt (r ^ 2 - 1 / (1 + γ ^ 2)))
      (𝓝[>] R_c) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ s * Real.sqrt (r ^ 2 - 1 / (1 + γ ^ 2))) := by fun_prop
    have ht := (hc.continuousAt (x := R_c)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] R_c ≤ 𝓝 R_c)
    simpa [hR_sq] using ht
  have hlim (s : ℝ) : Tendsto (fun r ↦ kerrLatitudinalFocus γ r s) (𝓝[>] R_c) (𝓝 S_plus) := by
    have he : Continuous (EuclideanSpace.equiv (Fin 3) ℝ).symm :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    have hpi : Tendsto (fun r (i : Fin 3) ↦ kerrLatitudinalFocus γ r s i)
        (𝓝[>] R_c) (𝓝 ![1 / (1 + γ ^ 2), -γ / (1 + γ ^ 2), 0]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simp [kerrLatitudinalFocus_apply]
      · simp [kerrLatitudinalFocus_apply]
      · simpa [kerrLatitudinalFocus_apply] using hlim_z s
    exact (he.continuousAt.tendsto.comp hpi).congr fun r ↦ by ext i; rfl
  have hv_tan : ⟪S_plus, (!₂[γ, 1, 0] : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [S_plus]; ring
  have hv_ne : A !₂[γ, 1, 0] ≠ 0 := fun h0 ↦ by
    have h2 : (A !₂[γ, 1, 0]) 2 = 0 := by rw [h0]; rfl
    have h1 := (hlin_plus !₂[γ, 1, 0] hv_tan).1
    have hv2 : (!₂[γ, 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 1 := rfl
    linarith only [h1, h2, hv2]
  have hlo_lt : R_c < γ⁻¹ := by
    dsimp [R_c]; rw [one_div, inv_lt_inv₀ (Real.sqrt_pos.mpr hpos) hγ]
    calc γ = Real.sqrt (γ ^ 2) := (Real.sqrt_sq hγ.le).symm
      _ < Real.sqrt (1 + γ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg γ) (by linarith only)
  obtain ⟨hlam_pos, hcen⟩ := fderiv_kerrSpinVF_equatorial_neg_centre hγ hR_pos hlo_lt
  have hS_minus_eq : (!₂[-R_c * Real.sqrt (1 - γ ^ 2 * R_c ^ 2), -γ * R_c ^ 2, 0] :
      EuclideanSpace ℝ (Fin 3)) = S_minus := by
    rw [hsqrt_rad, neg_mul, ← sq, hR_sq]
    ext i; fin_cases i <;> simp [S_minus]; ring
  rw [hS_minus_eq] at hcen
  let lam :=
    Real.sqrt (Real.sqrt (1 - γ ^ 2 * R_c ^ 2) * (R_c + Real.sqrt (1 - γ ^ 2 * R_c ^ 2)))
  exact ⟨hlim 1, hlim (-1),
    fun v hv ↦ by have h := (hlin_plus v hv).2.2.2; rwa [zero_smul] at h,
    ⟨!₂[γ, 1, 0], hv_tan, hv_ne⟩, lam, hlam_pos, fun v hv ↦ (hcen v hv).2.2⟩

end Papers.arxiv_2303_14493
