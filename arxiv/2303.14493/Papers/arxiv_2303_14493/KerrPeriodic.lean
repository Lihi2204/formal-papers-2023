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

public import Papers.arxiv_2303_14493.KerrEscape

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Orbits and Erratum 3 Repair of the Kerr Dimer

Trapped potential-well periodic trajectories, minimal-period quadrature `\eqref{J7}`, and Erratum 3
disproof and repair (the missing factor `2` in the Case (b) period formula at L922) under standard
Lean axioms.

## Main declarations

- `kerrPotential_well_periodic`: potential-well trapping, minimal period `2 τ₁`, exact quadrature,
  and non-periodicity at `τ₁`.
- `kerrDimer_midR_trapped`, `kerrDimer_midR_period_disproof`, `kerrDimer_midR_period_repaired`:
  Case (b) trapped equilibria and periodic orbits, and Erratum 3 disproof and repair.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L915–926): Case (b) trapped periodic orbits and period formula.

## Formalization Notes

- Case 1 discrepancy at L922 (Case (b) trapped-orbit period): the text writes
  `T = |∫_{θ₀}^{θ_{turn}} (R² - U_ξ(θ'))^{-1/2} dθ'|`, omitting a factor of `2`. The integral
  gives the half-period `τ₁` (`θ(τ₁) = θ_{turn} ≠ θ₀`, `S(τ₁) ≠ S(0)`), refuted in
  `kerrDimer_midR_period_disproof`, while `T = 2 τ₁` is the exact minimal period
  (`kerrDimer_midR_period_repaired`).
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Potential Sign Estimates and Well Periodicity Engine -/

private lemma cont_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt

private lemma continuous_deriv_kerrPot (γ ξ : ℝ) : Continuous (deriv (kerrPotential γ ξ)) := by
  have hfn : deriv (kerrPotential γ ξ) = fun θ ↦ -2 * Real.exp (-kerrEta γ ξ θ) *
      (γ * Real.exp (-kerrEta γ ξ θ) + Real.sin (θ + 2 * kerrBeta γ)) :=
    funext (deriv_kerrPotential γ ξ)
  rw [hfn]
  have hη : Continuous (kerrEta γ ξ) := by
    have : kerrEta γ ξ = fun θ ↦ γ * (θ + kerrBeta γ) + ξ := funext (kerrEta_apply γ ξ)
    rw [this]; fun_prop
  fun_prop

private lemma deriv_kerrPotential_neg_of_lt_aux {γ ξ θ : ℝ}
    (hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ) : deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

private lemma deriv_kerrPotential_pos_of_aux_lt {γ ξ θ : ℝ}
    (hlt : kerrCritAux γ θ < -γ * Real.exp (-ξ)) : 0 < deriv (kerrPotential γ ξ) θ := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul - γ * hexp

private lemma deriv_kerrPotential_neg_left {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < kerrMinTheta γ ξ) : deriv (kerrPotential γ ξ) θ < 0 := by
  refine deriv_kerrPotential_neg_of_lt_aux ?_
  rcases le_or_gt θ (Real.pi - 2 * kerrBeta γ) with hle | hgt
  · have hnn : 0 ≤ kerrCritAux γ θ := by
      rw [kerrCritAux_apply]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith only [hθ₀, kerrBeta_pos hγ]) (by linarith only [hle]))
    have hneg : -γ * Real.exp (-ξ) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
    linarith only [hnn, hneg]
  · have h1 := kerrMinTheta_mem_Ioo hγ hξ
    rw [← kerrCritAux_kerrMinTheta hγ hξ]
    exact kerrCritAux_strictAntiOn hγ ⟨hgt.le, (hθ₁.trans h1.2).le⟩ ⟨h1.1.le, h1.2.le⟩ hθ₁

private lemma deriv_kerrPotential_pos_mid {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ₁ : kerrMinTheta γ ξ < θ) (hθ₂ : θ < kerrMaxTheta γ ξ) :
    0 < deriv (kerrPotential γ ξ) θ := by
  refine deriv_kerrPotential_pos_of_aux_lt ?_
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  rcases le_or_gt θ (3 * Real.pi / 2 - kerrBeta γ) with hle | hgt
  · rw [← kerrCritAux_kerrMinTheta hγ hξ]
    exact kerrCritAux_strictAntiOn hγ ⟨h1.1.le, h1.2.le⟩ ⟨h1.1.le.trans hθ₁.le, hle⟩ hθ₁
  · rw [← kerrCritAux_kerrMaxTheta hγ hξ]
    exact kerrCritAux_strictMonoOn hγ ⟨hgt.le, (hθ₂.trans h2.2).le⟩ ⟨h2.1.le, h2.2.le⟩ hθ₂

private lemma kerrPotential_well_turning_points {γ ξ R : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ < ξ) (hmin : kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2)
    (hmax : R ^ 2 < kerrMaxPotential γ ξ) :
    ∃ θ_L ∈ Set.Ioo 0 (kerrMinTheta γ ξ), ∃ θ_R ∈ Set.Ioo (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ),
      kerrPotential γ ξ θ_L = R ^ 2 ∧ kerrPotential γ ξ θ_R = R ^ 2 ∧
      (∀ θ' ∈ Set.Ioo θ_L θ_R, kerrPotential γ ξ θ' < R ^ 2) ∧
      (∀ θ' ∈ Set.Icc 0 θ_L, θ' ≠ θ_L → R ^ 2 < kerrPotential γ ξ θ') ∧
      (∀ θ' ∈ Set.Icc θ_R (kerrMaxTheta γ ξ), θ' ≠ θ_R → R ^ 2 < kerrPotential γ ξ θ') ∧
      (∀ θ' ∈ Set.Ico 0 (kerrMaxTheta γ ξ),
        kerrPotential γ ξ θ' = R ^ 2 → θ' = θ_L ∨ θ' = θ_R) := by
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ
  have h0_gt : R ^ 2 < kerrPotential γ ξ 0 :=
    hmax.trans (kerrMaxPotential_lt_kerrPotential_zero hγ hξ)
  have hcont : Continuous (kerrPotential γ ξ) := (contDiff_kerrPotential γ ξ).continuous
  obtain ⟨θ_L, hθL_icc, hθL_eq⟩ :=
    intermediate_value_Icc' hord.1.le hcont.continuousOn ⟨hmin.le, h0_gt.le⟩
  obtain ⟨θ_R, hθR_icc, hθR_eq⟩ := intermediate_value_Icc hord.2.1.le hcont.continuousOn
    ⟨hmin.le, by rw [kerrMaxPotential_apply] at hmax; exact hmax.le⟩
  have hθL_mem : θ_L ∈ Set.Ioo 0 (kerrMinTheta γ ξ) :=
    ⟨lt_of_le_of_ne hθL_icc.1 fun h ↦ by rw [h, hθL_eq] at h0_gt; exact lt_irrefl _ h0_gt,
     lt_of_le_of_ne hθL_icc.2 fun h ↦ by rw [← h, hθL_eq] at hmin; exact lt_irrefl _ hmin⟩
  have hθR_mem : θ_R ∈ Set.Ioo (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ) :=
    ⟨lt_of_le_of_ne hθR_icc.1 fun h ↦ by rw [h, hθR_eq] at hmin; exact lt_irrefl _ hmin,
     lt_of_le_of_ne hθR_icc.2 fun h ↦ by
       rw [kerrMaxPotential_apply, ← h, hθR_eq] at hmax; exact lt_irrefl _ hmax⟩
  have hanti := kerrPotential_strictAntiOn_left hγ hξ
  have hmono := kerrPotential_strictMonoOn_mid hγ hξ
  have hIoo : ∀ θ' ∈ Set.Ioo θ_L θ_R, kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
    rcases le_total θ' (kerrMinTheta γ ξ) with hle | hge
    · exact hθL_eq ▸ hanti ⟨hθL_mem.1.le, hθL_mem.2.le⟩ ⟨hθL_mem.1.le.trans hθ'.1.le, hle⟩ hθ'.1
    · exact hθR_eq ▸ hmono ⟨hge, hθ'.2.le.trans hθR_mem.2.le⟩ ⟨hθR_mem.1.le, hθR_mem.2.le⟩ hθ'.2
  have hL_gt : ∀ θ' ∈ Set.Icc 0 θ_L, θ' ≠ θ_L → R ^ 2 < kerrPotential γ ξ θ' := fun θ' hθ' hne ↦
    hθL_eq ▸ hanti ⟨hθ'.1, hθ'.2.trans hθL_mem.2.le⟩ ⟨hθL_mem.1.le, hθL_mem.2.le⟩
      (lt_of_le_of_ne hθ'.2 hne)
  have hR_gt : ∀ θ' ∈ Set.Icc θ_R (kerrMaxTheta γ ξ),
      θ' ≠ θ_R → R ^ 2 < kerrPotential γ ξ θ' := fun θ' hθ' hne ↦
    hθR_eq ▸ hmono ⟨hθR_mem.1.le, hθR_mem.2.le⟩ ⟨hθR_mem.1.le.trans hθ'.1, hθ'.2⟩
      (lt_of_le_of_ne hθ'.1 hne.symm)
  refine ⟨θ_L, hθL_mem, θ_R, hθR_mem, hθL_eq, hθR_eq, hIoo, hL_gt, hR_gt, fun θ' hθ' heq ↦ ?_⟩
  rcases lt_trichotomy θ' θ_L with hlt1 | rfl | hgt1
  · exact absurd heq (hL_gt θ' ⟨hθ'.1, hlt1.le⟩ hlt1.ne).ne'
  · exact Or.inl rfl
  · rcases lt_trichotomy θ' θ_R with hlt2 | rfl | hgt2
    · exact absurd heq (hIoo θ' ⟨hgt1, hlt2⟩).ne
    · exact Or.inr rfl
    · exact absurd heq (hR_gt θ' ⟨hgt2.le, hθ'.2.le⟩ hgt2.ne').ne'

private lemma spin_horiz_dist_sq (γ η θ Z : ℝ) :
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

private lemma polarSpin_inj_of_eq {γ η₁ θ₁ Z₁ η₂ θ₂ Z₂ : ℝ} (hγ : 0 < γ)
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
    have hs1 := spin_horiz_dist_sq γ η₁ θ₁ Z₁
    have hs2 := spin_horiz_dist_sq γ η₂ θ₂ Z₂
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

private lemma sSup_potential_eq_of_strictMono_pos {γ ξ R M : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hxi : ∀ t : ℝ, kerrConservedXi γ (η t) (θ t) = ξ)
    (hnorm : ∀ t : ℝ, (kerrPolarToSpin γ (η t) (θ t)).1 ^ 2 +
      (kerrPolarToSpin γ (η t) (θ t)).2 ^ 2 + Z t ^ 2 = R ^ 2)
    (hZ_pos : ∀ t : ℝ, 0 < t → 0 < Z t)
    (hθ_lt : ∀ t : ℝ, 0 ≤ t → θ t < M) :
    let L := sSup (θ '' Set.Ici 0)
    θ 0 < L ∧ L ≤ M ∧ Tendsto θ atTop (𝓝 L) ∧ kerrPotential γ ξ L = R ^ 2 := by
  have hθ_cont : Continuous θ := cont_of_hasDerivAt (fun t ↦ (hODE t).2.1)
  have hθ_mono : StrictMonoOn θ (Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos t ht
  have hne_set : (θ '' Ici 0).Nonempty := ⟨θ 0, 0, le_rfl, rfl⟩
  have hbdd : BddAbove (θ '' Ici 0) := ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact (hθ_lt t ht).le⟩
  let L := sSup (θ '' Ici 0)
  have h01 : θ 0 < θ 1 := hθ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  have h1L : θ 1 ≤ L := le_csSup hbdd ⟨1, zero_le_one, rfl⟩
  have hL_gt : θ 0 < L := h01.trans_le h1L
  have hL_le : L ≤ M := csSup_le hne_set (by rintro _ ⟨t, ht, rfl⟩; exact (hθ_lt t ht).le)
  have hlaw : ∀ t : ℝ, Z t ^ 2 + kerrPotential γ ξ (θ t) = R ^ 2 := fun t ↦
    kerrPotential_energy_law (hxi t) (hnorm t)
  have hpot_L_le : kerrPotential γ ξ L ≤ R ^ 2 := by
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
    exact le_of_tendsto ((contDiff_kerrPotential γ ξ).continuous.continuousAt.tendsto.comp hθ_top)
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
      have hpos_t : 0 ≤ Z t := by
        rcases eq_or_lt_of_le ht_ici with rfl | hpos
        · have hZt : ContinuousAt Z 0 := (cont_of_hasDerivAt fun s ↦ (hODE s).2.2).continuousAt
          exact ge_of_tendsto (hZt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
            (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs; exact (hZ_pos s hs.1).le)
        · exact (hZ_pos t hpos).le
      rw [(hODE t).2.1.deriv, ← Real.sqrt_sq hpos_t,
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
  refine ⟨hL_gt, hL_le, ?_, hpot_L⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨T, hT_nn, rfl⟩, hT_gt⟩ :=
    exists_lt_of_lt_csSup hne_set (by linarith only [hε] : L - ε < L)
  refine ⟨T, fun t ht ↦ ?_⟩
  have hle := le_csSup hbdd ⟨t, hT_nn.trans ht, rfl⟩
  have hge := hθ_mono.monotoneOn hT_nn (hT_nn.trans ht) ht
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith only [hT_gt, hge]

private lemma kerrPolarODE_well_half_left {γ R θ_L θ_R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ_L)
    (hξ : kerrCritXi γ < kerrConservedXi γ (η 0) θ_L)
    (hθL_mem : θ_L ∈ Set.Ioo 0 (kerrMinTheta γ (kerrConservedXi γ (η 0) θ_L)))
    (hθR_mem : θ_R ∈ Set.Ioo (kerrMinTheta γ (kerrConservedXi γ (η 0) θ_L))
      (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ_L)))
    (hpot_L : kerrPotential γ (kerrConservedXi γ (η 0) θ_L) θ_L = R ^ 2)
    (hpot_R : kerrPotential γ (kerrConservedXi γ (η 0) θ_L) θ_R = R ^ 2)
    (hIoo : ∀ θ' ∈ Set.Ioo θ_L θ_R,
      kerrPotential γ (kerrConservedXi γ (η 0) θ_L) θ' < R ^ 2) :
    ∃ τ₁ > 0,
      (∀ t ∈ Set.Ioo 0 τ₁, 0 < Z t ∧ θ t ∈ Set.Ioo θ_L θ_R) ∧
      θ τ₁ = θ_R ∧ Z τ₁ = 0 ∧ StrictMonoOn θ (Set.Icc 0 τ₁) ∧
      IntervalIntegrable (fun θ' ↦
          1 / Real.sqrt (R ^ 2 - kerrPotential γ (kerrConservedXi γ (η 0) θ_L) θ'))
        MeasureTheory.volume θ_L θ_R ∧
      τ₁ = ∫ θ' in θ_L..θ_R,
        1 / Real.sqrt (R ^ 2 - kerrPotential γ (kerrConservedXi γ (η 0) θ_L) θ') := by
  set ξ := kerrConservedXi γ (η 0) θ_L
  have hθ_LR : θ_L < θ_R := hθL_mem.2.trans hθR_mem.1
  have hderivL : deriv (kerrPotential γ ξ) θ_L < 0 :=
    deriv_kerrPotential_neg_left hγ hξ hθL_mem.1.le hθL_mem.2
  have hderivR : 0 < deriv (kerrPotential γ ξ) θ_R :=
    deriv_kerrPotential_pos_mid hγ hξ hθR_mem.1 hθR_mem.2
  have hZ_cont : Continuous Z := cont_of_hasDerivAt (fun t ↦ (hODE t).2.2)
  have hθ_cont : Continuous θ := cont_of_hasDerivAt (fun t ↦ (hODE t).2.1)
  let B := {t : ℝ | 0 < t ∧ Z t ≤ 0}
  have hB_ne : B.Nonempty := by
    by_contra hB_empty
    rw [Set.not_nonempty_iff_eq_empty] at hB_empty
    have hZ_pos : ∀ t : ℝ, 0 < t → 0 < Z t := fun t ht ↦ by
      by_contra! hle
      have : t ∈ B := ⟨ht, hle⟩
      rw [hB_empty] at this; exact this
    have hθ_lt_R : ∀ t : ℝ, 0 ≤ t → θ t < θ_R := fun t ht ↦ by
      by_contra! hge
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht
        hθ_cont.continuousOn ⟨hθ0 ▸ hθ_LR.le, hge⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
        rw [← h, hθ0] at hs_eq; exact hθ_LR.ne hs_eq
      have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L s).2.2.2.1
      rw [hs_eq, hpot_R] at hlaw
      have hZs0 : Z s = 0 := sq_eq_zero_iff.mp (by linarith only [hlaw])
      linarith only [hZ_pos s hs_pos, hZs0]
    obtain ⟨hL_gt, hL_le, hθ_top, hL_pot⟩ := sSup_potential_eq_of_strictMono_pos (ξ := ξ) hODE
      (fun t ↦ (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L t).1)
      (fun t ↦ (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L t).2.2.1) hZ_pos hθ_lt_R
    have hL_eq : sSup (θ '' Set.Ici 0) = θ_R := le_antisymm hL_le <| by
      by_contra! hlt
      exact (hIoo _ ⟨hθ0 ▸ hL_gt, hlt⟩).ne hL_pot
    rw [hL_eq] at hθ_top
    have hZd_lim : Tendsto (fun t ↦ -(1 / 2) * deriv (kerrPotential γ ξ) (θ t)) atTop
        (𝓝 (-(1 / 2) * deriv (kerrPotential γ ξ) θ_R)) :=
      (tendsto_const_nhds.mul ((continuous_deriv_kerrPot γ ξ).continuousAt.tendsto.comp hθ_top))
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
      rwa [hθ0] at h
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
  have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.le⟩
  let τ₁ := sInf B
  obtain ⟨δ, hδ_pos, hδ⟩ := (kerrPolarODE_emerge_hemisphere hODE hZ0 hθ0).1 hderivL |>.2
  have hτ₁_pos : 0 < τ₁ := by
    obtain ⟨t₀, ht₀⟩ := id hB_ne
    have hle_δ : min (δ / 2) t₀ ≤ τ₁ := le_csInf hB_ne fun t ht ↦ by
      by_contra! hlt
      have hmem : t ∈ Ioo 0 δ :=
        ⟨ht.1, hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)⟩
      linarith only [(hδ t hmem).1, ht.2]
    exact (lt_min (half_pos hδ_pos) ht₀.1).trans_le hle_δ
  have hZ_pos_lt : ∀ t ∈ Ioo 0 τ₁, 0 < Z t := fun t ht ↦ by
    by_contra! hzt
    exact (csInf_le hB_bdd ⟨ht.1, hzt⟩).not_gt ht.2
  have hZ_τ₁ : Z τ₁ = 0 := by
    have hle0 : Z τ₁ ≤ 0 := by
      by_contra! hgt
      obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp (hZ_cont.continuousAt (x := τ₁))
        (Z τ₁ / 2) (half_pos hgt)
      obtain ⟨t, htB, ht_lt⟩ := exists_lt_of_csInf_lt hB_ne
        (lt_add_of_pos_right τ₁ hε_pos : sInf B < τ₁ + ε)
      have ht_ge : τ₁ ≤ t := csInf_le hB_bdd htB
      have hdist := hε (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith only [ht_lt])
      rw [Real.dist_eq, abs_lt] at hdist
      linarith only [hdist.1, htB.2, hgt]
    have hge0 : 0 ≤ Z τ₁ := ge_of_tendsto (hZ_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] τ₁ ≤ 𝓝 τ₁)) (by
        filter_upwards [Ioo_mem_nhdsLT hτ₁_pos] with t ht
        exact (hZ_pos_lt t ht).le)
    linarith only [hle0, hge0]
  have hθ_mono : StrictMonoOn θ (Icc 0 τ₁) := strictMonoOn_of_deriv_pos (convex_Icc 0 τ₁)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos_lt t ht
  have hθ_lt_R_on : ∀ t ∈ Ico 0 τ₁, θ t < θ_R := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rwa [hθ0]
    · by_contra! hge
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1
        hθ_cont.continuousOn ⟨hθ0 ▸ hθ_LR.le, hge⟩
      have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by
        rw [← h, hθ0] at hs_eq; exact hθ_LR.ne hs_eq
      have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L s).2.2.2.1
      rw [hs_eq, hpot_R] at hlaw
      have hZs0 : Z s = 0 := sq_eq_zero_iff.mp (by linarith only [hlaw])
      linarith only [hZ_pos_lt s ⟨hs_pos, hs_mem.2.trans_lt ht.2⟩, hZs0]
  have hθ_τ₁ : θ τ₁ = θ_R := by
    have hle : θ τ₁ ≤ θ_R := le_of_tendsto (hθ_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] τ₁ ≤ 𝓝 τ₁)) (by
        filter_upwards [Ioo_mem_nhdsLT hτ₁_pos] with t ht
        exact (hθ_lt_R_on t ⟨ht.1.le, ht.2⟩).le)
    by_contra hne
    have hlt : θ τ₁ < θ_R := lt_of_le_of_ne hle hne
    have hgt : θ_L < θ τ₁ := hθ0 ▸ hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L τ₁).2.2.2.1
    rw [hZ_τ₁, zero_pow two_ne_zero, zero_add] at hlaw
    linarith only [hIoo (θ τ₁) ⟨hgt, hlt⟩, hlaw]
  have hIoo_t : ∀ t ∈ Ioo 0 τ₁, 0 < Z t ∧ θ t ∈ Ioo θ_L θ_R := fun t ht ↦
    ⟨hZ_pos_lt t ht,
     ⟨hθ0 ▸ hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1,
      hθ_lt_R_on t ⟨ht.1.le, ht.2⟩⟩⟩
  have hsqrt_d : ∀ t ∈ Icc 0 τ₁,
      HasDerivAt θ (1 * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t))) t := fun t ht ↦ by
    have hZ_nn : 0 ≤ Z t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · rw [hZ0]
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [hZ_τ₁]
        · exact (hZ_pos_lt t ⟨hgt, hlt⟩).le
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hpot_L t).2.2.2.1
    have hsqrt : 1 * Real.sqrt (R ^ 2 - kerrPotential γ ξ (θ t)) = Z t := by
      rw [one_mul, show R ^ 2 - kerrPotential γ ξ (θ t) = Z t ^ 2 by linarith only [hlaw],
        Real.sqrt_sq hZ_nn]
    exact hsqrt ▸ (hODE t).2.1
  obtain ⟨hint, hint_eq⟩ := kerrImplicitIntegral_from_turning hτ₁_pos (Or.inl rfl) hθ0 hpot_L
    hderivL.ne (fun t ht ↦ hIoo (θ t) (hIoo_t t ht).2) hsqrt_d
  rw [hθ_τ₁] at hint; rw [hθ_τ₁, one_mul] at hint_eq
  exact ⟨τ₁, hτ₁_pos, hIoo_t, hθ_τ₁, hZ_τ₁, hθ_mono, hint, hint_eq⟩

private lemma kerrPolarODE_period_shift_mem {f : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hf : ∀ τ : ℝ, f (τ + p) = f τ) (τ : ℝ) :
    ∃ r ∈ Set.Ico 0 p, f τ = f r := by
  have hnat : ∀ n : ℕ, ∀ x : ℝ, f (x + n * p) = f x := fun n ↦ by
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℕ) : ℝ) * p = (x + (n : ℕ) * p) + p by push_cast; ring, hf, ih]
  have hz : ∀ k : ℤ, ∀ x : ℝ, f (x + k * p) = f x := fun k x ↦ by
    cases k with
    | ofNat n => simpa using hnat n x
    | negSucc n =>
      have h := hnat (n + 1) (x + (Int.negSucc n : ℤ) * p)
      have hid : x + (Int.negSucc n : ℤ) * p + ((n + 1 : ℕ) : ℝ) * p = x := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [hid] at h; exact h.symm
  let k : ℤ := ⌊τ / p⌋
  have hlo : 0 ≤ τ - k * p := by
    have := (le_div_iff₀ hp).mp (Int.floor_le (τ / p))
    linarith only [this]
  have hhi : τ - k * p < p := by
    have := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (τ / p))
    linarith only [this]
  refine ⟨τ - k * p, ⟨hlo, hhi⟩, ?_⟩
  have h := (hz (-k) τ).symm
  simp only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] at h
  exact h

/-- Unified potential-well periodicity theorem: whenever `ξ > ξ_c`, `U_ξ(θ^{(1)}(ξ)) < R² <
U_ξ(θ^{(2)}(ξ))`, and `(η, θ, Z)` starts from rest (`Z 0 = 0`, `θ 0 = θ₀ ∈ [0, θ^{(2)}(ξ))`,
`U_ξ(θ₀) = R²`), there is a unique second turning point `θ_turn ∈ (0, θ^{(2)}(ξ))` (`θ_turn ≠ θ₀`)
with `U_ξ(θ_turn) = R²`; the half-period `τ₁ = |∫_{θ₀}^{θ_turn} (R² - U_ξ(θ'))^{-1/2} dθ'| > 0`
satisfies `θ τ₁ = θ_turn` (`≠ θ₀`), `Z τ₁ = 0`, `S τ₁ ≠ S 0` (refuting the missing-`2` period
formula at L922), `θ(τ) ∈ [min θ₀ θ_turn, max θ₀ θ_turn] ⊂ (0, θ^{(2)}(ξ))` for all `τ`, and
`2 * τ₁` is the exact minimal period of `(η, θ, Z)` and of `S = kerrPolarSpinCurve γ η θ Z`. -/
theorem kerrPotential_well_periodic {γ R θ₀ : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR : 0 < R)
    (hξ : kerrCritXi γ < kerrConservedXi γ (η 0) θ₀)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hwell : kerrPotential γ (kerrConservedXi γ (η 0) θ₀)
      (kerrMinTheta γ (kerrConservedXi γ (η 0) θ₀)) < R ^ 2 ∧
      R ^ 2 < kerrMaxPotential γ (kerrConservedXi γ (η 0) θ₀)) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    ∃ θ_turn ∈ Set.Ioo 0 (kerrMaxTheta γ ξ), θ_turn ≠ θ₀ ∧ kerrPotential γ ξ θ_turn = R ^ 2 ∧
      (∀ θ' ∈ Set.Ico 0 (kerrMaxTheta γ ξ),
        kerrPotential γ ξ θ' = R ^ 2 → θ' = θ₀ ∨ θ' = θ_turn) ∧
      IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
        MeasureTheory.volume θ₀ θ_turn ∧
      let τ₁ := |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
      0 < τ₁ ∧ θ τ₁ = θ_turn ∧ Z τ₁ = 0 ∧ η τ₁ ≠ η 0 ∧
      (∀ τ : ℝ, θ τ ∈ Set.Icc (min θ₀ θ_turn) (max θ₀ θ_turn) ∧
        θ τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ)) ∧
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧
      (∀ τ : ℝ, ‖S τ‖ = R) ∧
      (∀ τ : ℝ, η (τ + 2 * τ₁) = η τ ∧ θ (τ + 2 * τ₁) = θ τ ∧ Z (τ + 2 * τ₁) = Z τ ∧
        S (τ + 2 * τ₁) = S τ) ∧
      (∀ T ∈ Set.Ioo 0 (2 * τ₁), θ T ≠ θ 0 ∧ S T ≠ S 0) := by
  intro ξ S
  obtain ⟨θ_L, hθL_mem, θ_R, hθR_mem, hpot_L, hpot_R, hIoo, _, _, hroots⟩ :=
    kerrPotential_well_turning_points hγ hξ hwell.1 hwell.2
  have hθ_LR : θ_L < θ_R := hθL_mem.2.trans hθR_mem.1
  have hmax_ord := kerrMinTheta_lt_kerrMaxTheta hγ hξ
  have hθL_Ioo : θ_L ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) := ⟨hθL_mem.1, hθL_mem.2.trans hmax_ord.2.1⟩
  have hθR_Ioo : θ_R ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) := ⟨hmax_ord.1.trans hθR_mem.1, hθR_mem.2⟩
  have hS_curve : ∀ {η' θ' Z' : ℝ → ℝ},
      (∀ τ : ℝ, HasDerivAt η' (γ * Z' τ) τ ∧ HasDerivAt θ' (Z' τ) τ ∧
        HasDerivAt Z' ((kerrPolarToSpin γ (η' τ) (θ' τ)).2 + γ *
          ((kerrPolarToSpin γ (η' τ) (θ' τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η' τ) (θ' τ)).2 ^ 2)) τ) →
      Z' 0 = 0 → θ' 0 = θ₀ →
      kerrConservedXi γ (η' 0) θ₀ = ξ →
      IsIntegralCurve (kerrPolarSpinCurve γ η' θ' Z') (fun _ ↦ kerrSpinVF γ R) ∧
        ∀ τ : ℝ, ‖kerrPolarSpinCurve γ η' θ' Z' τ‖ = R := by
    intro η' θ' Z' hODE' hZ'0 hθ'0 hxi'
    have hR0' : kerrPotential γ (kerrConservedXi γ (η' 0) θ₀) θ₀ = R ^ 2 := by rwa [hxi']
    refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
    · rw [show kerrPolarSpinCurve γ η' θ' Z' = fun s ↦
          !₂[(kerrPolarToSpin γ (η' s) (θ' s)).1,
            (kerrPolarToSpin γ (η' s) (θ' s)).2, Z' s] from
        funext (kerrPolarSpinCurve_apply γ η' θ' Z')]
      exact (hasDerivAt_kerrPolarToSpin (hODE' τ).1 (hODE' τ).2.1 (hODE' τ).2.2).2
        (kerrPolarODE_energy_of_turning hODE' hZ'0 hθ'0 hR0' τ).2.2.1
    · rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        kerrPolarSpinCurve_apply]
      exact (kerrPolarODE_energy_of_turning hODE' hZ'0 hθ'0 hR0' τ).2.2.1
  have hS_inj : ∀ τ T : ℝ,
      (∀ t, kerrConservedXi γ (η t) (θ t) = ξ) → θ T ≠ θ τ → S T ≠ S τ := by
    intro τ T hxi_all hθ_ne hSeq
    have h := polarSpin_inj_of_eq hγ ((hxi_all T).trans (hxi_all τ).symm)
      (by simpa [S, kerrPolarSpinCurve_apply] using hSeq)
    exact hθ_ne h.2.1
  have hperiod_of_rev : ∀ {η' θ' Z' : ℝ → ℝ} {τ₁ : ℝ},
      (∀ τ : ℝ, HasDerivAt η' (γ * Z' τ) τ ∧ HasDerivAt θ' (Z' τ) τ ∧
        HasDerivAt Z' ((kerrPolarToSpin γ (η' τ) (θ' τ)).2 + γ *
          ((kerrPolarToSpin γ (η' τ) (θ' τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η' τ) (θ' τ)).2 ^ 2)) τ) →
      Z' 0 = 0 → Z' τ₁ = 0 →
      ∀ τ : ℝ, η' (τ + 2 * τ₁) = η' τ ∧ θ' (τ + 2 * τ₁) = θ' τ ∧ Z' (τ + 2 * τ₁) = Z' τ := by
    intro η' θ' Z' τ₁ hODE' hZ0' hZ1' τ
    have hODE_s : ∀ s : ℝ, HasDerivAt (fun t ↦ η' (τ₁ + t)) (γ * Z' (τ₁ + s)) s ∧
        HasDerivAt (fun t ↦ θ' (τ₁ + t)) (Z' (τ₁ + s)) s ∧
        HasDerivAt (fun t ↦ Z' (τ₁ + t)) ((kerrPolarToSpin γ (η' (τ₁ + s)) (θ' (τ₁ + s))).2 + γ *
          ((kerrPolarToSpin γ (η' (τ₁ + s)) (θ' (τ₁ + s))).1 ^ 2 +
            (kerrPolarToSpin γ (η' (τ₁ + s)) (θ' (τ₁ + s))).2 ^ 2)) s := fun s ↦ by
      exact ⟨((hODE' (τ₁ + s)).1.scomp s ((hasDerivAt_id s).const_add τ₁)).congr_deriv
          (one_smul ℝ _),
        ((hODE' (τ₁ + s)).2.1.scomp s ((hasDerivAt_id s).const_add τ₁)).congr_deriv (one_smul ℝ _),
        ((hODE' (τ₁ + s)).2.2.scomp s ((hasDerivAt_id s).const_add τ₁)).congr_deriv (one_smul ℝ _)⟩
    have hr0 := kerrPolarODE_time_reversal hODE' hZ0' τ
    have hr1 := kerrPolarODE_time_reversal hODE_s (by simpa using hZ1') (τ + τ₁)
    have hid1 : τ₁ + (τ + τ₁) = τ + 2 * τ₁ := by ring
    have hid2 : τ₁ + -(τ + τ₁) = -τ := by ring
    rw [hid1, hid2] at hr1
    refine ⟨hr1.1.symm.trans hr0.1, hr1.2.1.symm.trans hr0.2.1, ?_⟩
    linarith only [hr1.2.2, hr0.2.2]
  rcases hroots θ₀ hθ0_mem hR0 with h_eqL | h_eqR
  · have hθ0' : θ 0 = θ_L := hθ0.trans h_eqL
    have hxi0 : kerrConservedXi γ (η 0) θ_L = ξ :=
      congrArg (kerrConservedXi γ (η 0)) h_eqL.symm
    obtain ⟨τ₁, hτ₁_pos, hIoo_t, hθ_τ₁, hZ_τ₁, hθ_mono, hint, hint_eq⟩ :=
      kerrPolarODE_well_half_left hγ hODE hZ0 hθ0' (by rw [hxi0]; exact hξ)
        (by rw [hxi0]; exact hθL_mem) (by rw [hxi0]; exact hθR_mem)
        (by rw [hxi0]; exact hpot_L) (by rw [hxi0]; exact hpot_R)
        (by rw [hxi0]; exact hIoo)
    rw [hxi0] at hint hint_eq
    have hτ₁_eq : |∫ θ' in θ₀..θ_R, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')| = τ₁ := by
      rw [h_eqL, ← hint_eq, abs_of_pos hτ₁_pos]
    have hper : ∀ τ : ℝ, η (τ + 2 * τ₁) = η τ ∧ θ (τ + 2 * τ₁) = θ τ ∧ Z (τ + 2 * τ₁) = Z τ :=
      fun τ ↦ hperiod_of_rev hODE hZ0 hZ_τ₁ τ
    have hξ_all : ∀ τ, kerrConservedXi γ (η τ) (θ τ) = ξ := fun τ ↦
      (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).1
    have hη_ne : η τ₁ ≠ η 0 := fun h ↦ by
      have h1 := hξ_all τ₁; have h0 := hξ_all 0
      simp only [kerrConservedXi_apply, h, hθ0, h_eqL, hθ_τ₁] at h1 h0
      have : γ * (θ_R - θ_L) = 0 := by linarith only [h1, h0]
      nlinarith only [this, hγ, hθ_LR]
    have hθ_range : ∀ τ : ℝ, θ τ ∈ Set.Icc (min θ₀ θ_R) (max θ₀ θ_R) ∧
        θ τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) := fun τ ↦ by
      obtain ⟨r, hr, hr_eq⟩ := kerrPolarODE_period_shift_mem (by linarith only [hτ₁_pos])
        (fun t ↦ (hper t).2.1) τ
      have hr_icc : θ r ∈ Set.Icc θ_L θ_R := by
        rcases le_or_gt r τ₁ with hle | hgt
        · exact ⟨hθ0' ▸ hθ_mono.monotoneOn ⟨le_rfl, hτ₁_pos.le⟩ ⟨hr.1, hle⟩ hr.1,
            hθ_τ₁ ▸ hθ_mono.monotoneOn ⟨hr.1, hle⟩ ⟨hτ₁_pos.le, le_rfl⟩ hle⟩
        · have hrev : θ r = θ (2 * τ₁ - r) := by
            have h1 := (hperiod_of_rev hODE hZ0 hZ_τ₁ (-r)).2.1
            have h2 := (kerrPolarODE_time_reversal hODE hZ0 r).2.1
            have hid : -r + 2 * τ₁ = 2 * τ₁ - r := by ring
            rw [hid] at h1; exact (h1.trans h2).symm
          have hmem' : 2 * τ₁ - r ∈ Set.Ioo 0 τ₁ :=
            ⟨by linarith only [hr.2], by linarith only [hgt]⟩
          exact hrev ▸ ⟨(hIoo_t _ hmem').2.1.le, (hIoo_t _ hmem').2.2.le⟩
      rw [hr_eq, h_eqL, min_eq_left hθ_LR.le, max_eq_right hθ_LR.le]
      exact ⟨hr_icc, ⟨hθL_Ioo.1.trans_le hr_icc.1, hr_icc.2.trans_lt hθR_Ioo.2⟩⟩
    obtain ⟨hSc, hSn⟩ := hS_curve hODE hZ0 hθ0 rfl
    refine ⟨θ_R, hθR_Ioo, (h_eqL ▸ hθ_LR.ne'), hpot_R,
      fun θ' hθ' h ↦ (hroots θ' hθ' h).imp_left fun h' ↦ h'.trans h_eqL.symm,
      by rw [h_eqL]; exact hint, ?_⟩
    rw [hτ₁_eq]
    refine ⟨hτ₁_pos, hθ_τ₁, hZ_τ₁, hη_ne, hθ_range, hSc, hSn, fun τ ↦ ?_, fun T hT ↦ ?_⟩
    · refine ⟨(hper τ).1, (hper τ).2.1, (hper τ).2.2, ?_⟩
      simp only [S, kerrPolarSpinCurve_apply, (hper τ).1, (hper τ).2.1, (hper τ).2.2]
    · have hθ_ne : θ T ≠ θ 0 := by
        rcases le_or_gt T τ₁ with hle | hgt
        · exact (hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hT.1.le, hle⟩ hT.1).ne'
        · have hrev : θ T = θ (2 * τ₁ - T) := by
            have h1 := (hperiod_of_rev hODE hZ0 hZ_τ₁ (-T)).2.1
            have h2 := (kerrPolarODE_time_reversal hODE hZ0 T).2.1
            have hid : -T + 2 * τ₁ = 2 * τ₁ - T := by ring
            rw [hid] at h1; exact (h1.trans h2).symm
          have hmem' : 2 * τ₁ - T ∈ Set.Ioo 0 τ₁ :=
            ⟨by linarith only [hT.2], by linarith only [hgt]⟩
          rw [hrev]
          exact (hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hmem'.1.le, hmem'.2.le⟩ hmem'.1).ne'
      exact ⟨hθ_ne, hS_inj 0 T hξ_all hθ_ne⟩
  · obtain ⟨ηL, θL_fn, ZL, hηL0, hθL0, hZL0, hODE_L, _⟩ :=
      existsUnique_global_kerrPolarODE γ (kerrEta γ ξ θ_L) θ_L 0
    have hxi_L : kerrConservedXi γ (ηL 0) θ_L = ξ := by rw [hηL0, kerrConservedXi_kerrEta]
    obtain ⟨τ₁, hτ₁_pos, hIoo_L, hθL_τ₁, hZL_τ₁, hθL_mono, hint_L, hint_eq_L⟩ :=
      kerrPolarODE_well_half_left hγ hODE_L hZL0 hθL0 (by rw [hxi_L]; exact hξ)
        (by rw [hxi_L]; exact hθL_mem) (by rw [hxi_L]; exact hθR_mem)
        (by rw [hxi_L]; exact hpot_L) (by rw [hxi_L]; exact hpot_R)
        (by rw [hxi_L]; exact hIoo)
    rw [hxi_L] at hint_L hint_eq_L
    have hηL_τ₁ : ηL τ₁ = η 0 := by
      have h1 :=
        (kerrPolarODE_energy_of_turning hODE_L hZL0 hθL0 (by rw [hxi_L]; exact hpot_L) τ₁).2.1
      have h2 := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 0).2.1
      rw [hxi_L, hθL_τ₁, ← h_eqR] at h1
      rw [hθ0] at h2
      exact h1.trans h2.symm
    let η' := fun t ↦ ηL (τ₁ - t); let θ' := fun t ↦ θL_fn (τ₁ - t); let Z' := fun t ↦ -ZL (τ₁ - t)
    have hODE' : ∀ t : ℝ, HasDerivAt η' (γ * Z' t) t ∧ HasDerivAt θ' (Z' t) t ∧
        HasDerivAt Z' ((kerrPolarToSpin γ (η' t) (θ' t)).2 + γ *
          ((kerrPolarToSpin γ (η' t) (θ' t)).1 ^ 2 +
            (kerrPolarToSpin γ (η' t) (θ' t)).2 ^ 2)) t := fun t ↦ by
      have hd := hODE_L (τ₁ - t)
      have hsub := (hasDerivAt_id t).const_sub τ₁
      refine ⟨?_, ?_, ?_⟩
      · exact (hd.1.scomp t hsub).congr_deriv (by simp only [Z', smul_eq_mul]; ring)
      · exact (hd.2.1.scomp t hsub).congr_deriv (by simp only [Z', smul_eq_mul]; ring)
      · exact ((hd.2.2.scomp t hsub).neg).congr_deriv (by simp only [η', θ', smul_eq_mul]; ring)
    obtain ⟨_, hθ_eq, _⟩ := kerrPolarODE_eq_of_init_eq hODE hODE'
      (by simp [η', hηL_τ₁]) (by simp [θ', hθ0, h_eqR, hθL_τ₁]) (by simp [Z', hZ0, hZL_τ₁])
    have hθ_τ₁ : θ τ₁ = θ_L := by rw [hθ_eq]; simp [θ', hθL0]
    have hZ_τ₁ : Z τ₁ = 0 := by
      have h := (kerrPolarODE_eq_of_init_eq hODE hODE'
        (by simp [η', hηL_τ₁]) (by simp [θ', hθ0, h_eqR, hθL_τ₁])
        (by simp [Z', hZ0, hZL_τ₁])).2.2
      rw [h]; simp [Z', hZL0]
    have hξ_all : ∀ τ, kerrConservedXi γ (η τ) (θ τ) = ξ := fun τ ↦
      (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0 τ).1
    have hη_ne : η τ₁ ≠ η 0 := fun h ↦ by
      have h1 := hξ_all τ₁; have h0 := hξ_all 0
      simp only [kerrConservedXi_apply, h, hθ0, h_eqR, hθ_τ₁] at h1 h0
      have : γ * (θ_L - θ_R) = 0 := by linarith only [h1, h0]
      nlinarith only [this, hγ, hθ_LR]
    have hper : ∀ τ : ℝ, η (τ + 2 * τ₁) = η τ ∧ θ (τ + 2 * τ₁) = θ τ ∧ Z (τ + 2 * τ₁) = Z τ :=
      fun τ ↦ hperiod_of_rev hODE hZ0 hZ_τ₁ τ
    have hθ_range : ∀ τ : ℝ, θ τ ∈ Set.Icc (min θ₀ θ_L) (max θ₀ θ_L) ∧
        θ τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) := fun τ ↦ by
      obtain ⟨r, hr, hr_eq⟩ := kerrPolarODE_period_shift_mem (by linarith only [hτ₁_pos])
        (fun t ↦ (hper t).2.1) τ
      have hr_icc : θ r ∈ Set.Icc θ_L θ_R := by
        rw [hθ_eq]; dsimp only [θ']
        rcases le_or_gt r τ₁ with hle | hgt
        · have hmem' : τ₁ - r ∈ Set.Icc 0 τ₁ := ⟨by linarith only [hle], by linarith only [hr.1]⟩
          exact ⟨hθL0 ▸ hθL_mono.monotoneOn ⟨le_rfl, hτ₁_pos.le⟩ hmem' hmem'.1,
            hθL_τ₁ ▸ hθL_mono.monotoneOn hmem' ⟨hτ₁_pos.le, le_rfl⟩ hmem'.2⟩
        · have hrev : θL_fn (τ₁ - r) = θL_fn (r - τ₁) := by
            have h := (kerrPolarODE_time_reversal hODE_L hZL0 (r - τ₁)).2.1
            simpa [neg_sub] using h
          have hmem' : r - τ₁ ∈ Set.Ioo 0 τ₁ := ⟨by linarith only [hgt], by linarith only [hr.2]⟩
          rw [hrev]
          exact ⟨(hIoo_L _ hmem').2.1.le, (hIoo_L _ hmem').2.2.le⟩
      rw [hr_eq, h_eqR, min_eq_right hθ_LR.le, max_eq_left hθ_LR.le]
      exact ⟨hr_icc, ⟨hθL_Ioo.1.trans_le hr_icc.1, hr_icc.2.trans_lt hθR_Ioo.2⟩⟩
    have hint : IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
        MeasureTheory.volume θ₀ θ_L := h_eqR ▸ hint_L.symm
    have hτ₁_eq : |∫ θ' in θ₀..θ_L, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')| = τ₁ := by
      rw [h_eqR, intervalIntegral.integral_symm θ_L θ_R, abs_neg, ← hint_eq_L, abs_of_pos hτ₁_pos]
    obtain ⟨hSc, hSn⟩ := hS_curve hODE hZ0 hθ0 rfl
    refine ⟨θ_L, hθL_Ioo, (h_eqR ▸ hθ_LR.ne), hpot_L,
      fun θ' hθ' h ↦ (hroots θ' hθ' h).symm.imp_left fun h' ↦ h'.trans h_eqR.symm, hint, ?_⟩
    rw [hτ₁_eq]
    refine ⟨hτ₁_pos, hθ_τ₁, hZ_τ₁, hη_ne, hθ_range, hSc, hSn, fun τ ↦ ?_, fun T hT ↦ ?_⟩
    · refine ⟨(hper τ).1, (hper τ).2.1, (hper τ).2.2, ?_⟩
      simp only [S, kerrPolarSpinCurve_apply, (hper τ).1, (hper τ).2.1, (hper τ).2.2]
    · have hθ_ne : θ T ≠ θ 0 := by
        rw [hθ0, h_eqR, hθ_eq]; dsimp only [θ']
        have hrev : θL_fn (τ₁ - T) = θL_fn |T - τ₁| := by
          rcases le_total T τ₁ with hle | hge
          · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
          · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
            have h := (kerrPolarODE_time_reversal hODE_L hZL0 (T - τ₁)).2.1
            simpa [neg_sub] using h
        have habs_lt : |T - τ₁| < τ₁ :=
          abs_lt.mpr ⟨by linarith only [hT.1], by linarith only [hT.2]⟩
        rw [hrev, ← hθL_τ₁]
        exact (hθL_mono ⟨abs_nonneg _, habs_lt.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ habs_lt).ne
      exact ⟨hθ_ne, hS_inj 0 T hξ_all hθ_ne⟩

/-! ### 2. Case (b) Trapped Equilibria, Periodic Orbits, and Erratum 3 -/

/-- Case (b) trapped dichotomy (`1 / √(1 + γ²) < R < γ⁻¹`, `ξ_c < ξ < ξ_d(R)`, L915–926): for
any turning point `θ₀ ∈ [0, θ^{(2)}(ξ))` with `U_ξ(θ₀) = R²`, either `θ₀ = θ^{(1)}(ξ)` (constant
equatorial centre `S_-` of `\eqref{J2}`) or `U_ξ(θ^{(1)}(ξ)) < R²` (the trajectory oscillates
periodically around `S_-` inside `(0, θ^{(2)}(ξ))` with exact minimal period
`2 |∫_{θ₀}^{θ_turn} (R² - U_ξ(θ'))^{-1/2} dθ'|`). -/
theorem kerrDimer_midR_trapped {γ θ₀ R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hxi_lo : kerrCritXi γ < kerrConservedXi γ (η 0) θ₀)
    (hxi_hi : kerrConservedXi γ (η 0) θ₀ < kerrXiD γ R) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    let S_cen : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) ∧
    ((θ₀ = kerrMinTheta γ ξ ∧ (∀ τ : ℝ, η τ = η 0 ∧ θ τ = θ₀ ∧ Z τ = 0 ∧ S τ = S_cen)) ∨
      (kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 ∧
        ∃ θ_turn ∈ Set.Ioo 0 (kerrMaxTheta γ ξ), θ_turn ≠ θ₀ ∧ kerrPotential γ ξ θ_turn = R ^ 2 ∧
        IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
          MeasureTheory.volume θ₀ θ_turn ∧
        let T := 2 * |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
        0 < T ∧ (∀ τ : ℝ, θ τ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ)) ∧
        IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
        (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
        (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0))) := by
  intro ξ S S_cen
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have hmax_gt : R ^ 2 < kerrMaxPotential γ ξ := by
    rw [← kerrMaxPotential_kerrXiD hγ hR_lo hR_hi]
    exact strictAntiOn_kerrMaxPotential hγ hxi_lo (kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi) hxi_hi
  have h0_gt : R ^ 2 < kerrPotential γ ξ 0 :=
    hmax_gt.trans (kerrMaxPotential_lt_kerrPotential_zero hγ hxi_lo)
  have hθ0_pos : 0 < θ₀ := lt_of_le_of_ne hθ0_mem.1 fun h ↦ by
    have h0_eq : kerrPotential γ ξ 0 = R ^ 2 := by rw [h, hR0]
    linarith only [h0_gt, h0_eq]
  refine ⟨⟨hθ0_pos, hθ0_mem.2⟩, ?_⟩
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hxi_lo
  have hmin_le : kerrPotential γ ξ (kerrMinTheta γ ξ) ≤ R ^ 2 := by
    rw [← hR0]
    rcases le_total θ₀ (kerrMinTheta γ ξ) with hle | hge
    · exact (kerrPotential_strictAntiOn_left hγ hxi_lo).antitoneOn
        ⟨hθ0_mem.1, hle⟩ ⟨hord.1.le, le_rfl⟩ hle
    · exact (kerrPotential_strictMonoOn_mid hγ hxi_lo).monotoneOn
        ⟨le_rfl, hord.2.1.le⟩ ⟨hge, hθ0_mem.2.le⟩ hge
  rcases eq_or_lt_of_le hmin_le with heq | hlt
  · left
    have hθ0_eq : θ₀ = kerrMinTheta γ ξ := by
      rcases lt_trichotomy θ₀ (kerrMinTheta γ ξ) with hlt1 | heq1 | hgt1
      · have h := (kerrPotential_strictAntiOn_left hγ hxi_lo)
          ⟨hθ0_mem.1, hlt1.le⟩ ⟨hord.1.le, le_rfl⟩ hlt1
        linarith only [h, hR0, heq]
      · exact heq1
      · have h := (kerrPotential_strictMonoOn_mid hγ hxi_lo)
          ⟨le_rfl, hord.2.1.le⟩ ⟨hgt1.le, hθ0_mem.2.le⟩ hgt1
        linarith only [h, hR0, heq]
    have hconst_ODE : ∀ τ : ℝ, HasDerivAt (fun _ : ℝ ↦ η 0) (γ * 0) τ ∧
        HasDerivAt (fun _ : ℝ ↦ θ₀) (0 : ℝ) τ ∧
        HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((kerrPolarToSpin γ (η 0) θ₀).2 + γ *
          ((kerrPolarToSpin γ (η 0) θ₀).1 ^ 2 +
            (kerrPolarToSpin γ (η 0) θ₀).2 ^ 2)) τ := fun τ ↦ by
      rw [mul_zero]
      refine ⟨hasDerivAt_const τ _, hasDerivAt_const τ _, ?_⟩
      have hcrit := kerrPolar_Z_rhs_eq_neg_half_deriv γ (η 0) θ₀
      have hderiv0 : deriv (kerrPotential γ ξ) θ₀ = 0 := by
        rw [hθ0_eq]; exact deriv_kerrPotential_kerrMinTheta hγ hxi_lo
      change (kerrPolarToSpin γ (η 0) θ₀).2 + γ *
          ((kerrPolarToSpin γ (η 0) θ₀).1 ^ 2 + (kerrPolarToSpin γ (η 0) θ₀).2 ^ 2) =
          -(1 / 2) * deriv (kerrPotential γ ξ) θ₀ at hcrit
      rw [hderiv0, mul_zero] at hcrit
      rw [hcrit]; exact hasDerivAt_const τ 0
    obtain ⟨hη_c, hθ_c, hZ_c⟩ := kerrPolarODE_eq_of_init_eq hODE hconst_ODE rfl hθ0 hZ0
    have hR_eq : Real.sqrt (kerrPotential γ ξ (kerrMinTheta γ ξ)) = R := by
      rw [heq, Real.sqrt_sq hR_pos.le]
    have hsin_neg : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) ≤ 0 := by
      by_contra! hsin_pos
      have h1 := kerrMinTheta_mem_Ioo hγ hxi_lo
      have hlt_pi : kerrMinTheta γ ξ + kerrBeta γ < Real.pi := by
        by_contra! hpi_le
        have hsin_le : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) ≤ 0 := by
          rw [show kerrMinTheta γ ξ + kerrBeta γ =
              (kerrMinTheta γ ξ + kerrBeta γ - Real.pi) + Real.pi by ring, Real.sin_add_pi,
            neg_nonpos]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hpi_le])
            (by linarith only [h1.2, Real.pi_pos])
        linarith only [hsin_pos, hsin_le]
      have hlt_β : Real.pi - (kerrMinTheta γ ξ + kerrBeta γ) < kerrBeta γ := by
        linarith only [h1.1]
      have hsin_lt : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) < Real.sin (kerrBeta γ) := by
        rw [← Real.sin_pi_sub]
        exact Real.strictMonoOn_sin
          ⟨by linarith only [Real.pi_pos, hlt_pi],
            by linarith only [hlt_β, kerrBeta_lt_pi_div_two γ]⟩
          ⟨by linarith only [kerrBeta_pos hγ, Real.pi_pos], (kerrBeta_lt_pi_div_two γ).le⟩ hlt_β
      have hpot_eq : R ^ 2 = Real.sin (kerrMinTheta γ ξ + kerrBeta γ) ^ 2 / γ ^ 2 := by
        rw [← heq,
          kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hxi_lo)]
      have hsin_sq : Real.sin (kerrMinTheta γ ξ + kerrBeta γ) ^ 2 < Real.sin (kerrBeta γ) ^ 2 := by
        nlinarith only [hsin_pos, hsin_lt]
      have hpos1 : 0 < 1 + γ ^ 2 := by positivity
      have hR2_lo : 1 / (1 + γ ^ 2) < R ^ 2 := by
        have hsq : (1 / Real.sqrt (1 + γ ^ 2)) ^ 2 = 1 / (1 + γ ^ 2) := by
          rw [div_pow, one_pow, Real.sq_sqrt hpos1.le]
        nlinarith only [hR_lo, hsq, div_pos one_pos (Real.sqrt_pos.mpr hpos1)]
      have hsinβ_div : Real.sin (kerrBeta γ) ^ 2 / γ ^ 2 = 1 / (1 + γ ^ 2) := by
        rw [sin_kerrBeta]; field_simp [hγ.ne', hpos1.ne']; rw [Real.sq_sqrt hpos1.le]
      have hlt_div := div_lt_div_of_pos_right hsin_sq (sq_pos_of_pos hγ)
      linarith only [hpot_eq, hlt_div, hsinβ_div, hR2_lo]
    have hpol := kerrPolarToSpin_kerrMinTheta_neg hγ hxi_lo hsin_neg
    dsimp only at hpol; rw [hR_eq] at hpol
    have hpol0 : (kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ)).1 =
        -R * Real.sqrt (1 - γ ^ 2 * R ^ 2) := congrArg Prod.fst hpol
    have hpol1 : (kerrPolarToSpin γ (kerrEta γ ξ (kerrMinTheta γ ξ)) (kerrMinTheta γ ξ)).2 =
        -γ * R ^ 2 := congrArg Prod.snd hpol
    have hη_eq : η 0 = kerrEta γ ξ (kerrMinTheta γ ξ) := by
      rw [← hθ0_eq]; exact (kerrEta_kerrConservedXi γ (η 0) θ₀).symm
    have hS0 : S 0 = S_cen := by
      dsimp only [S, S_cen]; rw [kerrPolarSpinCurve_apply, hZ0, hθ0, hθ0_eq, hη_eq, hpol0, hpol1]
    have hη_c' : ∀ τ : ℝ, η τ = η 0 := congrFun hη_c
    have hθ_c' : ∀ τ : ℝ, θ τ = θ₀ := congrFun hθ_c
    have hZ_c' : ∀ τ : ℝ, Z τ = 0 := congrFun hZ_c
    refine ⟨hθ0_eq, fun τ ↦ ⟨hη_c' τ, hθ_c' τ, hZ_c' τ, ?_⟩⟩
    have hSτ : S τ = S 0 := by
      dsimp only [S]
      rw [kerrPolarSpinCurve_apply, kerrPolarSpinCurve_apply,
        hη_c' τ, hθ_c' τ, hZ_c' τ, hθ0, hZ0]
    exact hSτ.trans hS0
  · right
    obtain ⟨θ_turn, hθt_mem, hne, hRt, _, hint, hτ₁_pos, _, _, _, hrange, hSc, hSn, hper, hmin_p⟩ :=
      kerrPotential_well_periodic hγ hR_pos hxi_lo hODE hZ0 hθ0 hθ0_mem hR0 ⟨hlt, hmax_gt⟩
    refine ⟨hlt, θ_turn, hθt_mem, hne, hRt, hint, ?_⟩
    exact ⟨by positivity, fun τ ↦ (hrange τ).2, hSc, hSn, hper, hmin_p⟩

private lemma kerrDimer_midR_period_core {γ θ₀ θ_turn R : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hξ_lo : kerrCritXi γ < kerrConservedXi γ (η 0) θ₀)
    (hξ_hi : kerrConservedXi γ (η 0) θ₀ < kerrXiD γ R)
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hθt_mem : θ_turn ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hne : θ_turn ≠ θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hRt : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ_turn = R ^ 2) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    let τ₁ := |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
    IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
      MeasureTheory.volume θ₀ θ_turn ∧
    0 < τ₁ ∧ θ τ₁ = θ_turn ∧ η τ₁ ≠ η 0 ∧
    IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    (∀ τ : ℝ, η (τ + 2 * τ₁) = η τ ∧ θ (τ + 2 * τ₁) = θ τ ∧ Z (τ + 2 * τ₁) = Z τ ∧
      S (τ + 2 * τ₁) = S τ) ∧
    (∀ T' ∈ Set.Ioo 0 (2 * τ₁), θ T' ≠ θ 0 ∧ S T' ≠ S 0) := by
  intro ξ S τ₁
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have htrapped := kerrDimer_midR_trapped hγ hR_lo hR_hi hODE hZ0 hθ0 hθ0_mem hR0 hξ_lo hξ_hi
  rcases htrapped.2 with ⟨heq_min, _⟩ | ⟨hlt, _⟩
  · exfalso
    have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_lo
    rcases lt_trichotomy θ_turn (kerrMinTheta γ ξ) with hlt1 | heq1 | hgt1
    · have h := (kerrPotential_strictAntiOn_left hγ hξ_lo)
        ⟨hθt_mem.1, hlt1.le⟩ ⟨hord.1.le, le_rfl⟩ hlt1
      rw [← heq_min] at h
      linarith only [h, hR0, hRt]
    · exact hne (heq1.trans heq_min.symm)
    · have h := (kerrPotential_strictMonoOn_mid hγ hξ_lo)
        ⟨le_rfl, hord.2.1.le⟩ ⟨hgt1.le, hθt_mem.2.le⟩ hgt1
      rw [← heq_min] at h
      linarith only [h, hR0, hRt]
  · have hmax_gt : R ^ 2 < kerrMaxPotential γ ξ := by
      rw [← kerrMaxPotential_kerrXiD hγ hR_lo hR_hi]
      exact strictAntiOn_kerrMaxPotential hγ hξ_lo (kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi) hξ_hi
    obtain ⟨θ_t', _, _, _, hroots, hint', hτ₁_pos, hθ_τ₁, _, hη_ne, _, hSc, hSn, hper, hmin_p⟩ :=
      kerrPotential_well_periodic hγ hR_pos hξ_lo hODE hZ0 hθ0 hθ0_mem hR0 ⟨hlt, hmax_gt⟩
    have hturn_eq : θ_turn = θ_t' := (hroots θ_turn hθt_mem hRt).resolve_left hne
    subst hturn_eq
    exact ⟨hint', hτ₁_pos, hθ_τ₁, hη_ne, hSc, hSn, hper, hmin_p⟩

/-- **Erratum 3 disproof (L922, Case (b) period missing factor `2`)**: for every `γ > 0`,
`1 / √(1 + γ²) < R < γ⁻¹`, `ξ ∈ (ξ_c, ξ_d(R))`, and distinct turning points
`θ₀, θ_turn ∈ [0, θ^{(2)}(ξ))` with `U_ξ(θ₀) = U_ξ(θ_turn) = R²`, the verbatim integral
`T_paper = |∫_{θ₀}^{θ_turn} (R² - U_ξ(θ'))^{-1/2} dθ'|` is strictly positive and is NOT a
period of `θ` or of the Bloch-sphere spin trajectory `S`: in fact `θ(T_paper) = θ_turn ≠ θ₀`,
`η(T_paper) ≠ η(0)`, and `S(T_paper) ≠ S(0)`. -/
theorem kerrDimer_midR_period_disproof {γ R θ₀ θ_turn : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hξ_mem : kerrConservedXi γ (η 0) θ₀ ∈ Set.Ioo (kerrCritXi γ) (kerrXiD γ R))
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hθt_mem : θ_turn ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hne : θ_turn ≠ θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hRt : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ_turn = R ^ 2)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    let T_paper := |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
    IntervalIntegrable (fun θ' ↦ 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ'))
      MeasureTheory.volume θ₀ θ_turn ∧
    0 < T_paper ∧ θ T_paper = θ_turn ∧ θ T_paper ≠ θ 0 ∧ η T_paper ≠ η 0 ∧
      S T_paper ≠ S 0 := by
  intro ξ S T_paper
  obtain ⟨hint, hpos, hθ_τ₁, hη_ne, _, _, _, hmin_p⟩ := kerrDimer_midR_period_core hγ hR_lo hR_hi
    hODE hZ0 hθ0 hξ_mem.1 hξ_mem.2 hθ0_mem hθt_mem hne hR0 hRt
  have hmem : T_paper ∈ Set.Ioo 0 (2 * T_paper) := ⟨hpos, by linarith only [hpos]⟩
  exact ⟨hint, hpos, hθ_τ₁, (hmin_p T_paper hmem).1, hη_ne, (hmin_p T_paper hmem).2⟩

/-- **Repaired Case (b) period (L922)**: for `γ > 0`, `1 / √(1 + γ²) < R < γ⁻¹`,
`ξ ∈ (ξ_c, ξ_d(R))`, and distinct turning points `θ₀, θ_turn ∈ [0, θ^{(2)}(ξ))` with
`U_ξ(θ₀) = U_ξ(θ_turn) = R²`, `T = 2 * |∫_{θ₀}^{θ_turn} (R² - U_ξ(θ'))^{-1/2} dθ'| > 0` is the
exact minimal period of `(η, θ, Z)` and of `S = kerrPolarSpinCurve γ η θ Z`. -/
theorem kerrDimer_midR_period_repaired {γ R : ℝ} {θ₀ θ_turn : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hξ_lo : kerrCritXi γ < kerrConservedXi γ (η 0) θ₀)
    (hξ_hi : kerrConservedXi γ (η 0) θ₀ < kerrXiD γ R)
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hθt_mem : θ_turn ∈ Set.Ico 0 (kerrMaxTheta γ (kerrConservedXi γ (η 0) θ₀)))
    (hne : θ_turn ≠ θ₀)
    (hR0 : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2)
    (hRt : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ_turn = R ^ 2)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) :
    let ξ := kerrConservedXi γ (η 0) θ₀
    let S := kerrPolarSpinCurve γ η θ Z
    let T := 2 * |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
    0 < T ∧ IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
    (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0) := by
  intro ξ S T
  obtain ⟨_, hpos, _, _, hSc, hSn, hper, hmin_p⟩ := kerrDimer_midR_period_core hγ hR_lo hR_hi
    hODE hZ0 hθ0 hξ_lo hξ_hi hθ0_mem hθt_mem hne hR0 hRt
  exact ⟨by positivity, hSc, hSn, hper, hmin_p⟩

end Papers.arxiv_2303_14493
