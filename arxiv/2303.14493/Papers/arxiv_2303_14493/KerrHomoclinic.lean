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

public import Papers.arxiv_2303_14493.KerrPeriodic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Case (b) Homoclinic Orbit and Closed-Orbit Thickets of the Kerr Dimer

Completion of Section 3.4(b) (`1 / √(1 + γ²) < R < γ⁻¹`) of Barashenkov–Smuts–Chernyavsky
(`arXiv:2303.14493v1`) under standard Lean axioms: general polar energy and Bloch-sphere integral
curve lemmas, non-constant periodic orbits in arbitrary neighborhoods of nondegenerate equatorial
centres, joint non-vacuity for Case (b) trapped periodic orbits, thickets of closed orbits
surrounding the equatorial centre `S_-`, and the Case (b) homoclinic separatrix at `ξ = ξ_d(R)`
connecting `S_+` to itself as `τ → ±∞`.

## Main declarations

- `kerrPolarODE_energy`: conservation of `ξ`, `η = kerrEta γ ξ θ`, `‖S‖ = R`, and
  `Z² + U_ξ(θ) = R²` for arbitrary global polar ODE solutions.
- `kerrDimer_periodic_near_centre`: perturbation producing non-constant periodic orbits in every
  `ε`-ball around a nondegenerate equatorial centre on `‖S‖ = R`.
- `kerrDimer_midR_trapped_nonempty`: joint non-vacuity witness for `kerrDimer_midR_trapped`,
  `kerrDimer_midR_period_disproof`, and `kerrDimer_midR_period_repaired`.
- `kerrDimer_midR_centre_surrounded`: thickets of closed orbits surrounding `S_-` in Case (b).
- `kerrDimer_midR_homoclinic`, `kerrDimer_midR_homoclinic_nonempty`: homoclinic trajectory at
  `ξ = ξ_d(R)` connecting `S_+` to itself as `τ → ±∞`, with joint non-vacuity witness.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.4 (L915–960): Case (b) closed orbits around `S_-` (L940–945, Fig. 3b) and the
  homoclinic separatrix at `ξ = ξ_d(R)` (L953–959, Fig. 3b).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. General Polar Energy, Sup Limits, and Centre Perturbation -/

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

/-- Global conservation laws (`ξ`, `η = kerrEta γ ξ θ`, Bloch-sphere radius `R`, and energy law
`Z² + U_ξ(θ) = R²`) for arbitrary global Kerr polar ODE solutions without assuming `Z 0 = 0`. -/
theorem kerrPolarODE_energy {γ R : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hnorm0 : (kerrPolarToSpin γ (η 0) (θ 0)).1 ^ 2 +
      (kerrPolarToSpin γ (η 0) (θ 0)).2 ^ 2 + Z 0 ^ 2 = R ^ 2) (τ : ℝ) :
    let ξ := kerrConservedXi γ (η 0) (θ 0)
    kerrConservedXi γ (η τ) (θ τ) = ξ ∧
    η τ = kerrEta γ ξ (θ τ) ∧
    (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 =
      R ^ 2 ∧
    Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 ∧
    kerrPotential γ ξ (θ τ) ≤ R ^ 2 := by
  intro ξ
  have hξ_eq : kerrConservedXi γ (η τ) (θ τ) = ξ :=
    kerrConservedXi_const isPreconnected_univ
      (fun t _ ↦ ⟨(hODE t).1.hasDerivWithinAt, (hODE t).2.1.hasDerivWithinAt⟩)
      (mem_univ 0) (mem_univ τ)
  have hη_eq : η τ = kerrEta γ ξ (θ τ) := by rw [← hξ_eq, kerrEta_kerrConservedXi]
  have hnorm : (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 +
      Z τ ^ 2 = R ^ 2 := by
    have hc := norm_sq_eq_of_kerrPolarODE hODE 0 τ
    dsimp only at hc
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hc
    exact hc.trans hnorm0
  have hlaw : Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 := kerrPotential_energy_law hξ_eq hnorm
  exact ⟨hξ_eq, hη_eq, hnorm, hlaw, by linarith only [hlaw, sq_nonneg (Z τ)]⟩

/-- Any global Kerr polar ODE solution with `0 ≤ R` and initial squared norm `R²` induces an
integral curve of `kerrSpinVF γ R` on `‖S τ‖ = R`. -/
theorem kerrPolarSpinCurve_isIntegralCurve {γ R : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hR_nn : 0 ≤ R)
    (hnorm0 : (kerrPolarToSpin γ (η 0) (θ 0)).1 ^ 2 +
      (kerrPolarToSpin γ (η 0) (θ 0)).2 ^ 2 + Z 0 ^ 2 = R ^ 2) :
    let S := kerrPolarSpinCurve γ η θ Z
    IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ ∀ τ : ℝ, ‖S τ‖ = R := by
  intro S
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · rw [show S = fun s ↦ !₂[(kerrPolarToSpin γ (η s) (θ s)).1,
        (kerrPolarToSpin γ (η s) (θ s)).2, Z s] from funext (kerrPolarSpinCurve_apply γ η θ Z)]
    exact (hasDerivAt_kerrPolarToSpin (hODE τ).1 (hODE τ).2.1 (hODE τ).2.2).2
      (kerrPolarODE_energy hODE hnorm0 τ).2.2.1
  · rw [← sq_eq_sq₀ (norm_nonneg _) hR_nn, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp only [S]
    simp only [kerrPolarSpinCurve_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    exact (kerrPolarODE_energy hODE hnorm0 τ).2.2.1

private lemma spin_horiz_dist_sq_h (γ η θ Z : ℝ) :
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

private lemma polarSpin_inj_of_eq_h {γ η₁ θ₁ Z₁ η₂ θ₂ Z₂ : ℝ} (hγ : 0 < γ)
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
    have hs1 := spin_horiz_dist_sq_h γ η₁ θ₁ Z₁
    have hs2 := spin_horiz_dist_sq_h γ η₂ θ₂ Z₂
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

private lemma sSup_potential_eq_of_strictMono_pos_h {γ ξ R M : ℝ} {η θ Z : ℝ → ℝ}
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
  exact ⟨hL_gt, hL_le, hθ_top, hpot_L⟩

private lemma deriv_kerrPotential_neg_left_h {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < kerrMinTheta γ ξ) : deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ := by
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
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

/-- Arbitrary-neighborhood perturbation theorem around a nondegenerate equatorial centre: given
`ξ₁ > ξ_c` with `√(U_{ξ₁}(θ^{(1)}(ξ₁))) = R > 0`, `sin(θ^{(1)}(ξ₁) + β) ≠ 0`, and equilibrium
`S_cen`, every `ε`-ball around `S_cen` contains a non-constant periodic solution on `‖S‖ = R`
disjoint from `S_cen` with minimal period `T > 0` and `R² < kerrMaxPotential γ ξ`. -/
theorem kerrDimer_periodic_near_centre {γ R ξ₁ ε : ℝ}
    (hγ : 0 < γ) (hR_pos : 0 < R) (hξ₁ : kerrCritXi γ < ξ₁)
    (hR_eq : Real.sqrt (kerrPotential γ ξ₁ (kerrMinTheta γ ξ₁)) = R)
    (hsin_ne : Real.sin (kerrMinTheta γ ξ₁ + kerrBeta γ) ≠ 0)
    (hcen_eq : kerrSpinVF γ R
      !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
        (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] = 0)
    (hε : 0 < ε) :
    let θ₁ := kerrMinTheta γ ξ₁
    let η₁ := kerrEta γ ξ₁ θ₁
    let S_cen : EuclideanSpace ℝ (Fin 3) :=
      !₂[(kerrPolarToSpin γ η₁ θ₁).1, (kerrPolarToSpin γ η₁ θ₁).2, 0]
    ∃ ξ > kerrCritXi γ, ∃ θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ),
      ∃ η θ Z : ℝ → ℝ, ∃ T > 0,
      R ^ 2 < kerrMaxPotential γ ξ ∧
      kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 ∧
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 ∧
      θ₀ ≠ kerrMinTheta γ ξ ∧
      (∃ θ_turn ∈ Set.Ioo 0 (kerrMaxTheta γ ξ),
        θ_turn ≠ θ₀ ∧ kerrPotential γ ξ θ_turn = R ^ 2 ∧
        T = 2 * |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|) ∧
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
      (∀ τ : ℝ, S τ ∈ Metric.ball S_cen ε ∧ S τ ≠ S_cen) ∧
      (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
      (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0) := by
  intro θ₁ η₁ S_cen
  have hpot_eq : kerrPotential γ ξ₁ θ₁ = R ^ 2 := by
    calc kerrPotential γ ξ₁ θ₁
        = Real.sqrt (kerrPotential γ ξ₁ θ₁) ^ 2 := (Real.sq_sqrt (kerrPotential_nonneg _ _ _)).symm
      _ = R ^ 2 := by rw [hR_eq]
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![(kerrPolarToSpin γ (kerrEta γ p.1 p.2) p.2).1,
        (kerrPolarToSpin γ (kerrEta γ p.1 p.2) p.2).2, 0]
  have hF_eq : F (ξ₁, θ₁) = S_cen := by ext i; fin_cases i <;> rfl
  have hF_cont : Continuous F := by
    have he : Continuous (EuclideanSpace.equiv (Fin 3) ℝ).symm :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    have hη_c : Continuous (fun p : ℝ × ℝ ↦ kerrEta γ p.1 p.2) := by
      have : (fun p : ℝ × ℝ ↦ kerrEta γ p.1 p.2) = fun p ↦ γ * (p.2 + kerrBeta γ) + p.1 :=
        funext fun p ↦ kerrEta_apply γ p.1 p.2
      rw [this]; fun_prop
    have hpol : Continuous (fun p : ℝ × ℝ ↦ kerrPolarToSpin γ (kerrEta γ p.1 p.2) p.2) :=
      (contDiff_kerrPolarToSpin γ).continuous.comp (hη_c.prodMk continuous_snd)
    refine he.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst.comp hpol
    · exact continuous_snd.comp hpol
    · exact continuous_const
  have hpot_cont2 : Continuous (fun p : ℝ × ℝ ↦ kerrPotential γ p.1 p.2) := by
    have hrew : (fun p : ℝ × ℝ ↦ kerrPotential γ p.1 p.2) = fun p ↦
        1 / (1 + γ ^ 2) + Real.exp (-2 * (γ * (p.2 + kerrBeta γ) + p.1)) +
          2 * Real.exp (-(γ * (p.2 + kerrBeta γ) + p.1)) *
            Real.cos (p.2 + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
      funext fun p ↦ by simp only [kerrPotential_apply, kerrEta_apply]
    rw [hrew]; fun_prop
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ R ^ 2 - kerrPotential γ p.1 p.2) :=
    continuous_const.sub hpot_cont2
  obtain ⟨δF, hδF_pos, hδF⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := (ξ₁, θ₁)))
    (ε / 2) (half_pos hε)
  obtain ⟨δG, hδG_pos, hδG⟩ := Metric.continuousAt_iff.mp (hG_cont.continuousAt (x := (ξ₁, θ₁)))
    ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  set δ₀ := min δF δG
  have hδ₀_pos : 0 < δ₀ := lt_min hδF_pos hδG_pos
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ₁
  set ρ := min (δ₀ / 2) (min (θ₁ / 2) ((kerrMaxTheta γ ξ₁ - θ₁) / 2))
  have hρ_pos : 0 < ρ :=
    lt_min (half_pos hδ₀_pos) (lt_min (half_pos hord.1) (half_pos (sub_pos.mpr hord.2.1)))
  have hρ_lt_δ₀ : ρ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hθL_pos : 0 < θ₁ - ρ := by
    have hle1 : ρ ≤ θ₁ / 2 :=
      (min_le_right (δ₀ / 2) (min (θ₁ / 2) ((kerrMaxTheta γ ξ₁ - θ₁) / 2))).trans (min_le_left _ _)
    linarith only [hle1, hord.1]
  have hθR_lt : θ₁ + ρ < kerrMaxTheta γ ξ₁ := by
    have hle2 : ρ ≤ (kerrMaxTheta γ ξ₁ - θ₁) / 2 :=
      (min_le_right (δ₀ / 2) (min (θ₁ / 2) ((kerrMaxTheta γ ξ₁ - θ₁) / 2))).trans (min_le_right _ _)
    linarith only [hle2, hord.2.1]
  have hL_gt : R ^ 2 < kerrPotential γ ξ₁ (θ₁ - ρ) :=
    hpot_eq ▸ (kerrPotential_strictAntiOn_left hγ hξ₁) ⟨hθL_pos.le, by linarith only [hρ_pos]⟩
      ⟨hord.1.le, le_rfl⟩ (by linarith only [hρ_pos])
  have hR_gt : R ^ 2 < kerrPotential γ ξ₁ (θ₁ + ρ) :=
    hpot_eq ▸ (kerrPotential_strictMonoOn_mid hγ hξ₁) ⟨le_rfl, hord.2.1.le⟩
      ⟨by linarith only [hρ_pos], hθR_lt.le⟩ (by linarith only [hρ_pos])
  have hpot_ξ_cont : ∀ θ_f : ℝ, Continuous (fun ξ' ↦ kerrPotential γ ξ' θ_f) := fun θ_f ↦
    hpot_cont2.comp (continuous_id.prodMk continuous_const)
  have hev_max := ((hasDerivAt_kerrMaxTheta hγ hξ₁).continuousAt).tendsto.eventually
    (Ioi_mem_nhds hθR_lt)
  have hev_L := ((hpot_ξ_cont (θ₁ - ρ)).continuousAt (x := ξ₁)).tendsto.eventually
    (Ioi_mem_nhds hL_gt)
  have hev_R := ((hpot_ξ_cont (θ₁ + ρ)).continuousAt (x := ξ₁)).tendsto.eventually
    (Ioi_mem_nhds hR_gt)
  obtain ⟨δ_ev, hδ_ev_pos, hδ_ev⟩ := Metric.eventually_nhds_iff.mp ((hev_max.and hev_L).and hev_R)
  set δ₁ := min δ₀ (min δ_ev (ξ₁ - kerrCritXi γ))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (lt_min hδ_ev_pos (sub_pos.mpr hξ₁))
  let A : ℝ := Real.exp (-η₁) + Real.cos (θ₁ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2)
  have hA_eq : A = -Real.sin (θ₁ + kerrBeta γ) / (γ * Real.sqrt (1 + γ ^ 2)) := by
    have hderiv0 := (deriv_kerrPotential_eq_zero_iff γ ξ₁ θ₁).mp
      (deriv_kerrPotential_kerrMinTheta hγ hξ₁)
    have hη_exp : Real.exp (-η₁) = -Real.sin (θ₁ + 2 * kerrBeta γ) / γ := by
      dsimp only [η₁]; rw [hderiv0]; field_simp [hγ.ne']
    have hsin2 : Real.sin (θ₁ + 2 * kerrBeta γ) =
        (Real.sin (θ₁ + kerrBeta γ) + γ * Real.cos (θ₁ + kerrBeta γ)) / Real.sqrt (1 + γ ^ 2) := by
      rw [show θ₁ + 2 * kerrBeta γ = (θ₁ + kerrBeta γ) + kerrBeta γ by ring, Real.sin_add,
        cos_kerrBeta, sin_kerrBeta]; ring
    have hpos : 0 < 1 + γ ^ 2 := by positivity
    have hsq_ne : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp only [A]; rw [hη_exp, hsin2]; field_simp [hγ.ne', hsq_ne]; ring
  have hA_ne : A ≠ 0 := by
    rw [hA_eq]
    exact div_ne_zero (neg_ne_zero.mpr hsin_ne)
      (mul_ne_zero hγ.ne' (Real.sqrt_pos.mpr (by positivity)).ne')
  have hA_abs : 0 < |A| := abs_pos.mpr hA_ne
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun y : ℝ ↦ Real.exp (-y) - 1) 0)
    (|A| / Real.exp (-η₁)) (div_pos hA_abs (Real.exp_pos _))
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)
  set σ : ℝ := if 0 < A then 1 else -1
  set d : ℝ := σ * δ
  have hd_abs : |d| = δ := by
    dsimp [d]; rw [abs_mul, abs_of_pos hδ_pos]
    rcases lt_or_gt_of_ne hA_ne with hlt | hgt
    · simp [σ, not_lt_of_gt hlt]
    · simp [σ, hgt]
  have hd_lt1 : |d| < δ₁ := hd_abs.symm ▸ (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hd_lt2 : |d| < δ₂ := hd_abs.symm ▸ (min_le_right _ _).trans_lt (half_lt_self hδ₂_pos)
  set ξ := ξ₁ + d
  have hξ_dist_ev : dist ξ ξ₁ < δ_ev := by
    rw [Real.dist_eq]; simpa [ξ] using hd_lt1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hξ_dist_δ₀ : |ξ - ξ₁| < δ₀ := by
    simpa [ξ] using hd_lt1.trans_le (min_le_left _ _)
  have hξ_gt : kerrCritXi γ < ξ := by
    have h1 : |d| < ξ₁ - kerrCritXi γ :=
      hd_lt1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := (abs_lt.mp h1).1
    dsimp [ξ]; linarith only [h2]
  obtain ⟨⟨hθR_lt', hL_gt'⟩, hR_gt'⟩ := hδ_ev hξ_dist_ev
  have hpot_ξ_lt : kerrPotential γ ξ θ₁ < R ^ 2 := by
    set u := Real.exp (-d)
    have hη_eq : kerrEta γ ξ θ₁ = η₁ + d := by simp only [kerrEta_apply, ξ, η₁]; ring
    have hexp1 : Real.exp (-kerrEta γ ξ θ₁) = u * Real.exp (-η₁) := by
      rw [hη_eq, neg_add, Real.exp_add]; ring
    have hexp2 : Real.exp (-2 * kerrEta γ ξ θ₁) = u ^ 2 * Real.exp (-2 * η₁) := by
      have he2 : Real.exp (-2 * η₁) = Real.exp (-η₁) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he2' : Real.exp (-2 * kerrEta γ ξ θ₁) = Real.exp (-kerrEta γ ξ θ₁) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [he2', hexp1, mul_pow, he2]
    have hdiff_eq : kerrPotential γ ξ θ₁ - R ^ 2 =
        (u - 1) * Real.exp (-η₁) * (2 * A + (u - 1) * Real.exp (-η₁)) := by
      rw [← hpot_eq, kerrPotential_apply, kerrPotential_apply, hexp2, hexp1]
      have he2 : Real.exp (-2 * η₁) = Real.exp (-η₁) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      dsimp only [A]; rw [he2]; ring
    have hu_close : |u - 1| * Real.exp (-η₁) < |A| := by
      have hdist_d : dist d 0 < δ₂ := by simpa [Real.dist_eq] using hd_lt2
      have h := hδ₂ hdist_d
      simp only [neg_zero, Real.exp_zero, sub_self, Real.dist_eq, sub_zero] at h
      change |u - 1| < |A| / Real.exp (-η₁) at h
      exact (lt_div_iff₀ (Real.exp_pos (-η₁))).mp h
    have hprod_neg : (u - 1) * Real.exp (-η₁) * (2 * A + (u - 1) * Real.exp (-η₁)) < 0 := by
      rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
      · have hd_neg : d < 0 := by
          have : σ = -1 := by simp [σ, hA_neg.not_gt]
          dsimp [d]; rw [this]; linarith only [hδ_pos]
        have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (neg_pos.mpr hd_neg)
        have hu1_pos : 0 < u - 1 := sub_pos.mpr hu_gt
        have hsum_neg : 2 * A + (u - 1) * Real.exp (-η₁) < 0 := by
          rw [abs_of_neg hA_neg, abs_of_pos hu1_pos] at hu_close
          linarith only [hu_close, hA_neg]
        exact mul_neg_of_pos_of_neg (mul_pos hu1_pos (Real.exp_pos _)) hsum_neg
      · have hd_pos : 0 < d := by
          have : σ = 1 := by simp [σ, hA_pos]
          dsimp [d]; rw [this]; linarith only [hδ_pos]
        have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd_pos)
        have hu1_neg : u - 1 < 0 := sub_neg.mpr hu_lt
        have hsum_pos : 0 < 2 * A + (u - 1) * Real.exp (-η₁) := by
          rw [abs_of_pos hA_pos, abs_of_neg hu1_neg] at hu_close
          linarith only [hu_close, hA_pos]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hu1_neg (Real.exp_pos _)) hsum_pos
    linarith only [hdiff_eq, hprod_neg]
  have hord' := kerrMinTheta_lt_kerrMaxTheta hγ hξ_gt
  have hmin_mem : kerrMinTheta γ ξ ∈ Set.Ioo (θ₁ - ρ) (θ₁ + ρ) := by
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have h1 : θ₁ - ρ ∈ Set.Icc (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ) :=
        ⟨hle, by linarith only [hρ_pos, hθR_lt']⟩
      have h2 : θ₁ ∈ Set.Icc (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ) :=
        ⟨by linarith only [hρ_pos, hle], by linarith only [hρ_pos, hθR_lt']⟩
      have hinc := (kerrPotential_strictMonoOn_mid hγ hξ_gt) h1 h2 (by linarith only [hρ_pos])
      linarith only [hinc, hpot_ξ_lt, hL_gt']
    · by_contra! hle
      have h1 : θ₁ ∈ Set.Icc 0 (kerrMinTheta γ ξ) :=
        ⟨hord.1.le, by linarith only [hρ_pos, hle]⟩
      have h2 : θ₁ + ρ ∈ Set.Icc 0 (kerrMinTheta γ ξ) :=
        ⟨by linarith only [hord.1, hρ_pos], hle⟩
      have hdec := (kerrPotential_strictAntiOn_left hγ hξ_gt) h1 h2 (by linarith only [hρ_pos])
      linarith only [hdec, hpot_ξ_lt, hR_gt']
  have hmin_lt : kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 := by
    rcases le_total θ₁ (kerrMinTheta γ ξ) with hle | hge
    · exact ((kerrPotential_strictAntiOn_left hγ hξ_gt).antitoneOn
        ⟨hord.1.le, hle⟩ ⟨hord'.1.le, le_rfl⟩ hle).trans_lt hpot_ξ_lt
    · exact ((kerrPotential_strictMonoOn_mid hγ hξ_gt).monotoneOn
        ⟨le_rfl, hord'.2.1.le⟩ ⟨hge, (by linarith only [hρ_pos, hθR_lt'])⟩ hge).trans_lt hpot_ξ_lt
  have hmax_gt : R ^ 2 < kerrMaxPotential γ ξ := by
    rw [kerrMaxPotential_apply]
    exact hR_gt'.trans ((kerrPotential_strictMonoOn_mid hγ hξ_gt)
      ⟨hmin_mem.2.le, hθR_lt'.le⟩ ⟨hord'.2.1.le, le_rfl⟩ hθR_lt')
  obtain ⟨θ₀, hθ₀_icc, hθ₀_eq⟩ := intermediate_value_Icc' (by linarith only [hρ_pos] : θ₁ - ρ ≤ θ₁)
    (contDiff_kerrPotential γ ξ).continuous.continuousOn ⟨hpot_ξ_lt.le, hL_gt'.le⟩
  have hθ₀_mem : θ₀ ∈ Set.Ioo (θ₁ - ρ) θ₁ :=
    ⟨lt_of_le_of_ne hθ₀_icc.1 fun h ↦ by rw [← h] at hθ₀_eq; linarith only [hθ₀_eq, hL_gt'],
     lt_of_le_of_ne hθ₀_icc.2 fun h ↦ by rw [h] at hθ₀_eq; linarith only [hθ₀_eq, hpot_ξ_lt]⟩
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ) :=
    ⟨hθL_pos.trans hθ₀_mem.1, hθ₀_mem.2.trans (by linarith only [hρ_pos, hθR_lt'])⟩
  have hθ₀_ne_min : θ₀ ≠ kerrMinTheta γ ξ := fun h ↦ by
    rw [h] at hθ₀_eq; linarith only [hθ₀_eq, hmin_lt]
  obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
    existsUnique_global_kerrPolarODE γ (kerrEta γ ξ θ₀) θ₀ 0
  have hxi0 : kerrConservedXi γ (η 0) θ₀ = ξ := by rw [hη0, kerrConservedXi_kerrEta]
  obtain ⟨θ_turn, hθt_mem, hne, hRt, _, _, hτ₁_pos, _, _, _, hrange, hSc, hSn, hper, hmin_p⟩ :=
    kerrPotential_well_periodic hγ hR_pos (by rw [hxi0]; exact hξ_gt) hODE hZ0 hθ0
      (by rw [hxi0]; exact ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2⟩) (by rw [hxi0]; exact hθ₀_eq)
      ⟨by rw [hxi0]; exact hmin_lt, by rw [hxi0]; exact hmax_gt⟩
  rw [hxi0] at hθt_mem hRt hrange
  set τ₁ := |∫ θ' in θ₀..θ_turn, 1 / Real.sqrt (R ^ 2 - kerrPotential γ ξ θ')|
  have hθt_in_ball : θ_turn ∈ Set.Ioo (θ₁ - ρ) (θ₁ + ρ) := by
    refine ⟨?_, ?_⟩
    · by_contra! hle
      have hge := (kerrPotential_strictAntiOn_left hγ hξ_gt).antitoneOn
        ⟨hθt_mem.1.le, hle.trans hmin_mem.1.le⟩ ⟨hθL_pos.le, hmin_mem.1.le⟩ hle
      linarith only [hge, hRt, hL_gt']
    · by_contra! hle
      have hge := (kerrPotential_strictMonoOn_mid hγ hξ_gt).monotoneOn
        ⟨hmin_mem.2.le, hθR_lt'.le⟩ ⟨hmin_mem.2.le.trans hle, hθt_mem.2.le⟩ hle
      linarith only [hge, hRt, hR_gt']
  have hθ_in_ball : ∀ τ : ℝ, |θ τ - θ₁| < ρ := fun τ ↦ by
    have hmem := (hrange τ).1
    have hlo : θ₁ - ρ < min θ₀ θ_turn := lt_min hθ₀_mem.1 hθt_in_ball.1
    have hhi : max θ₀ θ_turn < θ₁ + ρ :=
      max_lt (hθ₀_mem.2.trans (by linarith only [hρ_pos])) hθt_in_ball.2
    exact abs_lt.mpr ⟨by linarith only [hlo, hmem.1], by linarith only [hhi, hmem.2]⟩
  set S := kerrPolarSpinCurve γ η θ Z
  have hS_ball : ∀ τ : ℝ, S τ ∈ Metric.ball S_cen ε := fun τ ↦ by
    have hp_dist : dist (ξ, θ τ) (ξ₁, θ₁) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt hξ_dist_δ₀ ((hθ_in_ball τ).trans hρ_lt_δ₀)
    have hFd := hδF (hp_dist.trans_le (min_le_left _ _)); rw [hF_eq] at hFd
    have hGd := hδG (hp_dist.trans_le (min_le_right _ _))
    simp only [Real.dist_eq, hpot_eq, sub_self, sub_zero] at hGd
    have hlaw_all := kerrPolarODE_energy_of_turning hODE hZ0 hθ0
      (by rw [hxi0]; exact hθ₀_eq) τ
    have hη_eq : η τ = kerrEta γ ξ (θ τ) := by
      have h := hlaw_all.2.1; rwa [hxi0] at h
    have hlaw : Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 := by
      have h := hlaw_all.2.2.2.1; rwa [hxi0] at h
    have hZ_lt : |Z τ| < ε / 2 := by
      have hZ_sq : Z τ ^ 2 = R ^ 2 - kerrPotential γ ξ (θ τ) := by linarith only [hlaw]
      rw [← Real.sqrt_sq_eq_abs, hZ_sq, ← Real.sqrt_sq (half_pos hε).le]
      exact Real.sqrt_lt_sqrt (hZ_sq ▸ sq_nonneg (Z τ)) (lt_of_abs_lt hGd)
    have hdiff : S τ - S_cen = (F (ξ, θ τ) - S_cen) + !₂[0, 0, Z τ] := by
      ext i; fin_cases i
      · simp [S, kerrPolarSpinCurve_apply, F, hη_eq]
      · simp [S, kerrPolarSpinCurve_apply, F, hη_eq]
      · simp [S, kerrPolarSpinCurve_apply, F, S_cen]
    have hnorm_z : ‖(!₂[0, 0, Z τ] : EuclideanSpace ℝ (Fin 3))‖ = |Z τ| := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [Real.sqrt_sq_eq_abs]
    rw [Metric.mem_ball, dist_eq_norm, hdiff]
    calc ‖(F (ξ, θ τ) - S_cen) + !₂[0, 0, Z τ]‖
        ≤ ‖F (ξ, θ τ) - S_cen‖ + ‖(!₂[0, 0, Z τ] : EuclideanSpace ℝ (Fin 3))‖ := norm_add_le _ _
      _ = dist (F (ξ, θ τ)) S_cen + |Z τ| := by rw [dist_eq_norm, hnorm_z]
      _ < ε / 2 + ε / 2 := add_lt_add hFd hZ_lt
      _ = ε := add_halves ε
  have hS_ne_cen : ∀ τ : ℝ, S τ ≠ S_cen := fun τ heq ↦ by
    have hcen_norm : ‖S_cen‖ = R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hR_pos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change (kerrPolarToSpin γ η₁ θ₁).1 ^ 2 + (kerrPolarToSpin γ η₁ θ₁).2 ^ 2 + 0 ^ 2 = R ^ 2
      dsimp only [η₁]
      rw [← kerrPotential_eq_sum_sq_polar, hpot_eq]; ring
    obtain ⟨_, _, _, _, hS_uniq⟩ := existsUnique_global_kerrSpin γ R S_cen hcen_norm
    have hc_curve : IsIntegralCurve (fun _ : ℝ ↦ S_cen) (fun _ ↦ kerrSpinVF γ R) := fun t ↦ by
      change HasDerivAt (fun _ : ℝ ↦ S_cen) (kerrSpinVF γ R S_cen) t
      dsimp only [S_cen]; rw [hcen_eq]; exact hasDerivAt_const t _
    have hshift_curve : IsIntegralCurve (fun t ↦ S (τ + t)) (fun _ ↦ kerrSpinVF γ R) :=
      fun t ↦ ((hSc (τ + t)).scomp t ((hasDerivAt_id t).const_add τ)).congr_deriv (one_smul ℝ _)
    have hEq1 := hS_uniq (fun _ ↦ S_cen) rfl hc_curve
    have hEq2 := hS_uniq (fun t ↦ S (τ + t)) (by simpa only [add_zero] using heq) hshift_curve
    have hS_const : ∀ t : ℝ, S t = S_cen := fun t ↦ by
      have h := congrFun (hEq2.trans hEq1.symm) (t - τ)
      simpa [add_sub_cancel] using h
    have hτ₁_eq : τ₁ = |∫ θ' in θ₀..θ_turn,
        1 / Real.sqrt (R ^ 2 - kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ')| := by
      rw [hxi0]
    rw [← hτ₁_eq] at hτ₁_pos hmin_p
    have hmem : τ₁ ∈ Set.Ioo 0 (2 * τ₁) := ⟨hτ₁_pos, by linarith only [hτ₁_pos]⟩
    exact (hmin_p τ₁ hmem).2 ((hS_const τ₁).trans (hS_const 0).symm)
  have hτ₁_eq : τ₁ = |∫ θ' in θ₀..θ_turn,
      1 / Real.sqrt (R ^ 2 - kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ')| := by
    rw [hxi0]
  rw [← hτ₁_eq] at hτ₁_pos hper hmin_p
  exact ⟨ξ, hξ_gt, θ₀, hθ₀_Ioo, η, θ, Z, 2 * τ₁, mul_pos two_pos hτ₁_pos, hmax_gt, hmin_lt, hODE,
    hZ0, hθ0, hxi0, hθ₀_eq, hθ₀_ne_min,
    ⟨θ_turn, hθt_mem, hne, hRt, rfl⟩,
    hSc, hSn, fun τ ↦ ⟨hS_ball τ, hS_ne_cen τ⟩, hper, hmin_p⟩

/-! ### 2. Case (b): Trapped Non-Vacuity, Surrounded Centre, and Homoclinic Orbit -/

/-- Joint non-vacuity witness for Case (b) trapped periodic orbits (`kerrDimer_midR_trapped`,
`kerrDimer_midR_period_disproof`, and `kerrDimer_midR_period_repaired`). -/
theorem kerrDimer_midR_trapped_nonempty {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) :
    ∃ ξ ∈ Set.Ioo (kerrCritXi γ) (kerrXiD γ R),
      ∃ θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ ξ), ∃ θ_turn ∈ Set.Ico 0 (kerrMaxTheta γ ξ),
      ∃ η θ Z : ℝ → ℝ,
      θ_turn ≠ θ₀ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 ∧ kerrPotential γ ξ θ_turn = R ^ 2 ∧
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ := by
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  obtain ⟨ξ₁, hξ₁, hR_eq, hpol⟩ := exists_xi_kerrMinTheta_neg hγ hR_pos hR_hi
  have hsin_ne : Real.sin (kerrMinTheta γ ξ₁ + kerrBeta γ) ≠ 0 := fun h0 ↦ by
    have hpot := kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ₁)
    rw [h0, zero_pow two_ne_zero, zero_div] at hpot
    have hR2 : R ^ 2 = 0 := by rw [← hR_eq, Real.sq_sqrt (kerrPotential_nonneg _ _ _), hpot]
    linarith only [sq_pos_of_pos hR_pos, hR2]
  have hcen_eq : kerrSpinVF γ R
      !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
        (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] = 0 := by
    rw [hpol]
    exact ((kerrSpinVF_midR_equilibria hγ hR_lo hR_hi _).mpr
      (Or.inr (Or.inr (Or.inr rfl)))).2
  obtain ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, _, _, hmax_gt, _, hODE, hZ0, hθ0, hxi0, hR0, _,
      ⟨θ_turn, hθt_mem, hne, hRt, _⟩, _⟩ :=
    kerrDimer_periodic_near_centre hγ hR_pos hξ₁ hR_eq hsin_ne hcen_eq zero_lt_one
  have hξ_lt_d : ξ < kerrXiD γ R := by
    rw [← kerrMaxPotential_kerrXiD hγ hR_lo hR_hi] at hmax_gt
    exact ((strictAntiOn_kerrMaxPotential hγ).lt_iff_gt
      (kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi) hξ_gt).mp hmax_gt
  exact ⟨ξ, ⟨hξ_gt, hξ_lt_d⟩, θ₀, ⟨hθ₀_mem.1.le, hθ₀_mem.2⟩,
    θ_turn, ⟨hθt_mem.1.le, hθt_mem.2⟩, η, θ, Z, hne, hR0, hRt, hODE, hZ0, hθ0, hxi0⟩

/-- Thicket of closed orbits surrounding the negative-`X` equatorial centre `S_-` in Case (b)
(`1 / √(1 + γ²) < R < γ⁻¹`, L943–945, Fig. 3b): every `ε`-neighborhood of `S_-` contains a
non-constant periodic trajectory oscillating strictly inside `(0, θ^{(2)}(ξ))` (`ξ ∈ (ξ_c, ξ_d(R))`)
with minimal period `T > 0` and disjoint from `S_-`. -/
theorem kerrDimer_midR_centre_surrounded {γ R ε : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) (hε : 0 < ε) :
    let S_cen : EuclideanSpace ℝ (Fin 3) := !₂[-R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    ∃ ξ ∈ Set.Ioo (kerrCritXi γ) (kerrXiD γ R), ∃ θ₀ ∈ Set.Ioo 0 (kerrMaxTheta γ ξ),
      ∃ η θ Z : ℝ → ℝ, ∃ T > 0,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = ξ ∧
      kerrPotential γ ξ θ₀ = R ^ 2 ∧ θ₀ ≠ kerrMinTheta γ ξ ∧
      let S := kerrPolarSpinCurve γ η θ Z
      IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
      (∀ τ : ℝ, S τ ∈ Metric.ball S_cen ε ∧ S τ ≠ S_cen) ∧
      (∀ τ : ℝ, η (τ + T) = η τ ∧ θ (τ + T) = θ τ ∧ Z (τ + T) = Z τ ∧ S (τ + T) = S τ) ∧
      (∀ T' ∈ Set.Ioo 0 T, θ T' ≠ θ 0 ∧ S T' ≠ S 0) := by
  intro S_cen
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  obtain ⟨ξ₁, hξ₁, hR_eq, hpol⟩ := exists_xi_kerrMinTheta_neg hγ hR_pos hR_hi
  have hsin_ne : Real.sin (kerrMinTheta γ ξ₁ + kerrBeta γ) ≠ 0 := fun h0 ↦ by
    have hpot := kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMinTheta hγ hξ₁)
    rw [h0, zero_pow two_ne_zero, zero_div] at hpot
    have hR2 : R ^ 2 = 0 := by rw [← hR_eq, Real.sq_sqrt (kerrPotential_nonneg _ _ _), hpot]
    linarith only [sq_pos_of_pos hR_pos, hR2]
  have hS_cen_eq :
      !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
        (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] =
      S_cen := by
    rw [hpol]
  have hcen_eq : kerrSpinVF γ R
      !₂[(kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).1,
        (kerrPolarToSpin γ (kerrEta γ ξ₁ (kerrMinTheta γ ξ₁)) (kerrMinTheta γ ξ₁)).2, 0] = 0 := by
    rw [hS_cen_eq]
    exact ((kerrSpinVF_midR_equilibria hγ hR_lo hR_hi S_cen).mpr
      (Or.inr (Or.inr (Or.inr rfl)))).2
  obtain ⟨ξ, hξ_gt, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, hmax_gt, _, hODE, hZ0, hθ0, hxi0, hR0,
      hθ_ne, _, hSc, hSn, hball, hper, hmin_p⟩ :=
    kerrDimer_periodic_near_centre hγ hR_pos hξ₁ hR_eq hsin_ne hcen_eq hε
  have hξ_lt_d : ξ < kerrXiD γ R := by
    rw [← kerrMaxPotential_kerrXiD hγ hR_lo hR_hi] at hmax_gt
    exact ((strictAntiOn_kerrMaxPotential hγ).lt_iff_gt
      (kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi) hξ_gt).mp hmax_gt
  rw [hS_cen_eq] at hball
  exact ⟨ξ, ⟨hξ_gt, hξ_lt_d⟩, θ₀, hθ₀_mem, η, θ, Z, T, hT_pos, hODE, hZ0, hθ0, hxi0, hR0,
    hθ_ne, hSc, hSn, hball, hper, hmin_p⟩

/-- Case (b) homoclinic separatrix at `ξ = ξ_d(R)` (`1 / √(1 + γ²) < R < γ⁻¹`, L953–959, Fig. 3b):
starting from rest (`Z 0 = 0`, `θ 0 = θ₀ ∈ [0, θ^{(2)}(ξ_d))`) with `U_{ξ_d}(θ₀) = R²`, necessarily
`θ₀ ∈ (0, θ^{(1)}(ξ_d))`, `θ` stays strictly inside `[θ₀, θ^{(2)}(ξ_d))`, and `S(τ)` connects
the positive-`X` saddle `S_+` (`\eqref{J2}`) to itself as `τ → ±∞`. -/
theorem kerrDimer_midR_homoclinic {γ R θ₀ : ℝ} {η θ Z : ℝ → ℝ}
    (hγ : 0 < γ) (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹)
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
          (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hZ0 : Z 0 = 0) (hθ0 : θ 0 = θ₀)
    (hθ0_mem : θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrXiD γ R)))
    (hξ : kerrConservedXi γ (η 0) θ₀ = kerrXiD γ R)
    (hR0 : kerrPotential γ (kerrXiD γ R) θ₀ = R ^ 2) :
    let ξ := kerrXiD γ R
    let θ_R := kerrMaxTheta γ ξ
    let S := kerrPolarSpinCurve γ η θ Z
    let S_sad : EuclideanSpace ℝ (Fin 3) := !₂[R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2, 0]
    θ₀ ∈ Set.Ioo 0 (kerrMinTheta γ ξ) ∧
    (∀ τ : ℝ, θ τ ∈ Set.Ico θ₀ θ_R ∧ S τ ≠ S_sad) ∧
    (∀ τ : ℝ, 0 < τ → 0 < Z τ) ∧ (∀ τ : ℝ, τ < 0 → Z τ < 0) ∧
    StrictMonoOn θ (Set.Ici 0) ∧ StrictAntiOn θ (Set.Iic 0) ∧
    IsIntegralCurve S (fun _ ↦ kerrSpinVF γ R) ∧ (∀ τ : ℝ, ‖S τ‖ = R) ∧
    Tendsto θ atTop (𝓝 θ_R) ∧ Tendsto θ atBot (𝓝 θ_R) ∧
    Tendsto η atTop (𝓝 (kerrEta γ ξ θ_R)) ∧ Tendsto η atBot (𝓝 (kerrEta γ ξ θ_R)) ∧
    Tendsto S atTop (𝓝 S_sad) ∧ Tendsto S atBot (𝓝 S_sad) := by
  intro ξ θ_R S S_sad
  have hR_pos : 0 < R := (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))).trans hR_lo
  have hξ_crit : kerrCritXi γ < ξ := kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi
  have hmax_eq : kerrPotential γ ξ θ_R = R ^ 2 := by
    rw [← kerrMaxPotential_apply]; exact kerrMaxPotential_kerrXiD hγ hR_lo hR_hi
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
  have h0_gt : R ^ 2 < kerrPotential γ ξ 0 := by
    rw [← hmax_eq, ← kerrMaxPotential_apply]
    exact kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit
  have hmin_lt : kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 := by
    rw [← hmax_eq]
    exact (kerrPotential_strictMonoOn_mid hγ hξ_crit) ⟨le_rfl, hord.2.1.le⟩ ⟨hord.2.1.le, le_rfl⟩
      hord.2.1
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo 0 (kerrMinTheta γ ξ) := by
    refine ⟨lt_of_le_of_ne hθ0_mem.1 fun h ↦ by rw [← h] at hR0; linarith only [hR0, h0_gt], ?_⟩
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith only [hR0, hmin_lt]
    · have hlt := (kerrPotential_strictMonoOn_mid hγ hξ_crit) ⟨hgt.le, hθ0_mem.2.le⟩
        ⟨hord.2.1.le, le_rfl⟩ hθ0_mem.2
      linarith only [hR0, hlt, hmax_eq]
  have hIoo_lt : ∀ θ' ∈ Set.Ioo θ₀ θ_R, kerrPotential γ ξ θ' < R ^ 2 := fun θ' hθ' ↦ by
    rcases le_total θ' (kerrMinTheta γ ξ) with hle | hge
    · exact hR0 ▸ (kerrPotential_strictAntiOn_left hγ hξ_crit) ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩
        ⟨hθ₀_Ioo.1.le.trans hθ'.1.le, hle⟩ hθ'.1
    · exact hmax_eq ▸ (kerrPotential_strictMonoOn_mid hγ hξ_crit) ⟨hge, hθ'.2.le⟩
        ⟨hord.2.1.le, le_rfl⟩ hθ'.2
  have hderiv0 : deriv (kerrPotential γ ξ) θ₀ < 0 :=
    deriv_kerrPotential_neg_left_h hγ hξ_crit hθ₀_Ioo.1.le hθ₀_Ioo.2
  have hR0' : kerrPotential γ (kerrConservedXi γ (η 0) θ₀) θ₀ = R ^ 2 := by rwa [hξ]
  have hZ_cont : Continuous Z := cont_of_hasDerivAt (fun t ↦ (hODE t).2.2)
  have hθ_cont : Continuous θ := cont_of_hasDerivAt (fun t ↦ (hODE t).2.1)
  have hθ_lt_R : ∀ τ : ℝ, θ τ < θ_R := fun τ ↦ by
    by_contra! hge
    have hreach : ∃ τ_r : ℝ, θ τ_r = θ_R := by
      rcases eq_or_lt_of_le hge with h | hlt
      · exact ⟨τ, h.symm⟩
      · rcases le_total 0 τ with hnn | hnp
        · exact intermediate_value_Icc hnn hθ_cont.continuousOn
            ⟨hθ0 ▸ hθ0_mem.2.le, hlt.le⟩ |>.imp fun s hs ↦ hs.2
        · exact intermediate_value_Icc' hnp hθ_cont.continuousOn
            ⟨hθ0 ▸ hθ0_mem.2.le, hlt.le⟩ |>.imp fun s hs ↦ hs.2
    obtain ⟨τ_r, hτ_r⟩ := hreach
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ_r).2.2.2.1
    rw [hξ, hτ_r, hmax_eq] at hlaw
    have hZr0 : Z τ_r = 0 := sq_eq_zero_iff.mp (by linarith only [hlaw])
    have hη_r : η τ_r = kerrEta γ ξ θ_R := by
      rw [(kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ_r).2.1]
      dsimp only [ξ]; rw [hξ, hτ_r]
    let η_s : ℝ → ℝ := fun _ ↦ kerrEta γ ξ θ_R
    let θ_s : ℝ → ℝ := fun _ ↦ θ_R
    let Z_s : ℝ → ℝ := fun _ ↦ 0
    have hODE_s : ∀ t : ℝ, HasDerivAt η_s (γ * Z_s t) t ∧ HasDerivAt θ_s (Z_s t) t ∧
        HasDerivAt Z_s ((kerrPolarToSpin γ (η_s t) (θ_s t)).2 + γ *
          ((kerrPolarToSpin γ (η_s t) (θ_s t)).1 ^ 2 +
            (kerrPolarToSpin γ (η_s t) (θ_s t)).2 ^ 2)) t := fun t ↦ by
      have hz : (kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R).2 + γ *
          ((kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R).1 ^ 2 +
            (kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R).2 ^ 2) = 0 := by
        have h := kerrPolar_Z_rhs_eq_neg_half_deriv γ (kerrEta γ ξ θ_R) θ_R
        dsimp only at h
        rw [kerrConservedXi_kerrEta, deriv_kerrPotential_kerrMaxTheta hγ hξ_crit, mul_zero] at h
        exact h
      refine ⟨by simpa [η_s, Z_s] using hasDerivAt_const t (kerrEta γ ξ θ_R),
        by simpa [θ_s, Z_s] using hasDerivAt_const t θ_R, ?_⟩
      rw [hz]; exact hasDerivAt_const t (0 : ℝ)
    have hODE_sh : ∀ t : ℝ, HasDerivAt (fun s ↦ η (τ_r + s)) (γ * Z (τ_r + t)) t ∧
        HasDerivAt (fun s ↦ θ (τ_r + s)) (Z (τ_r + t)) t ∧
        HasDerivAt (fun s ↦ Z (τ_r + s)) ((kerrPolarToSpin γ (η (τ_r + t)) (θ (τ_r + t))).2 + γ *
          ((kerrPolarToSpin γ (η (τ_r + t)) (θ (τ_r + t))).1 ^ 2 +
            (kerrPolarToSpin γ (η (τ_r + t)) (θ (τ_r + t))).2 ^ 2)) t := fun t ↦
      ⟨((hODE (τ_r + t)).1.scomp t ((hasDerivAt_id t).const_add τ_r)).congr_deriv (one_smul ℝ _),
       ((hODE (τ_r + t)).2.1.scomp t ((hasDerivAt_id t).const_add τ_r)).congr_deriv (one_smul ℝ _),
       ((hODE (τ_r + t)).2.2.scomp t ((hasDerivAt_id t).const_add τ_r)).congr_deriv (one_smul ℝ _)⟩
    obtain ⟨_, hθ_eq, _⟩ := kerrPolarODE_eq_of_init_eq hODE_sh hODE_s
      (by simpa [η_s] using hη_r) (by simpa [θ_s] using hτ_r) (by simpa [Z_s] using hZr0)
    have h0_eq := congrFun hθ_eq (-τ_r)
    simp only [add_neg_cancel, θ_s, hθ0] at h0_eq
    linarith only [h0_eq, hθ0_mem.2]
  have hZ_pos : ∀ τ : ℝ, 0 < τ → 0 < Z τ := fun τ hτ ↦ by
    by_contra! hle
    obtain ⟨δ, hδ_pos, hδ⟩ := (kerrPolarODE_emerge_hemisphere hODE hZ0 hθ0).1
      (by rw [hξ]; exact hderiv0) |>.2
    let B := {t : ℝ | 0 < t ∧ Z t ≤ 0}
    have hB_ne : B.Nonempty := ⟨τ, hτ, hle⟩
    have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.le⟩
    let τ₁ := sInf B
    have hτ₁_pos : 0 < τ₁ := by
      have hle_δ : min (δ / 2) τ ≤ τ₁ := le_csInf hB_ne fun t ht ↦ by
        by_contra! hlt
        have hmem : t ∈ Ioo 0 δ :=
          ⟨ht.1, hlt.trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)⟩
        linarith only [(hδ t hmem).1, ht.2]
      exact (lt_min (half_pos hδ_pos) hτ).trans_le hle_δ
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
    have hθ_gt : θ₀ < θ τ₁ := hθ0 ▸ hθ_mono ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ₁).2.2.2.1
    rw [hξ, hZ_τ₁, zero_pow two_ne_zero, zero_add] at hlaw
    exact (hIoo_lt (θ τ₁) ⟨hθ_gt, hθ_lt_R τ₁⟩).ne hlaw
  have hZ_neg : ∀ τ : ℝ, τ < 0 → Z τ < 0 := fun τ hτ ↦ by
    have hr := (kerrPolarODE_time_reversal hODE hZ0 (-τ)).2.2
    simp only [neg_neg] at hr
    linarith only [hr, hZ_pos (-τ) (neg_pos.mpr hτ)]
  have hθ_mono : StrictMonoOn θ (Set.Ici 0) := strictMonoOn_of_deriv_pos (convex_Ici 0)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hODE t).2.1.deriv]; exact hZ_pos t ht
  have hθ_anti : StrictAntiOn θ (Set.Iic 0) := strictAntiOn_of_deriv_neg (convex_Iic 0)
    hθ_cont.continuousOn fun t ht ↦ by
      rw [interior_Iic] at ht; rw [(hODE t).2.1.deriv]; exact hZ_neg t ht
  have hθ_range : ∀ τ : ℝ, θ τ ∈ Set.Ico θ₀ θ_R := fun τ ↦ by
    refine ⟨?_, hθ_lt_R τ⟩
    rcases le_total 0 τ with hnn | hnp
    · exact hθ0 ▸ hθ_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hnn) hnn
    · exact hθ0 ▸ hθ_anti.antitoneOn (mem_Iic.mpr hnp) (mem_Iic.mpr le_rfl) hnp
  obtain ⟨hL_gt, hL_le, hθ_top, hL_pot⟩ := sSup_potential_eq_of_strictMono_pos_h hODE
    (fun t ↦ hξ ▸ (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' t).1)
    (fun t ↦ (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' t).2.2.1)
    hZ_pos (fun t _ ↦ hθ_lt_R t)
  have hL_eq : sSup (θ '' Set.Ici 0) = θ_R := le_antisymm hL_le <| by
    by_contra! hlt
    exact (hIoo_lt _ ⟨hθ0 ▸ hL_gt, hlt⟩).ne hL_pot
  rw [hL_eq] at hθ_top
  have hθ_bot : Tendsto θ atBot (𝓝 θ_R) := by
    have heq : θ = fun τ ↦ θ (-τ) :=
      funext fun τ ↦ (kerrPolarODE_time_reversal hODE hZ0 τ).2.1.symm
    rw [heq]; exact hθ_top.comp tendsto_neg_atBot_atTop
  have hη_rew : ∀ τ : ℝ, η τ = kerrEta γ ξ (θ τ) := fun τ ↦ by
    rw [(kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ).2.1, hξ]
  have hη_cont : Continuous (kerrEta γ ξ) := by
    have : kerrEta γ ξ = fun θ' ↦ γ * (θ' + kerrBeta γ) + ξ := funext (kerrEta_apply γ ξ)
    rw [this]; fun_prop
  have hη_top : Tendsto η atTop (𝓝 (kerrEta γ ξ θ_R)) := by
    rw [funext hη_rew]; exact hη_cont.continuousAt.tendsto.comp hθ_top
  have hη_bot : Tendsto η atBot (𝓝 (kerrEta γ ξ θ_R)) := by
    rw [funext hη_rew]; exact hη_cont.continuousAt.tendsto.comp hθ_bot
  have hZ_top : Tendsto Z atTop (𝓝 0) := by
    have hZsq : Tendsto (fun τ ↦ Z τ ^ 2) atTop (𝓝 0) := by
      have hrew : (fun τ ↦ Z τ ^ 2) = fun τ ↦ R ^ 2 - kerrPotential γ ξ (θ τ) := funext fun τ ↦ by
        have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ).2.2.2.1
        rw [hξ] at hlaw; linarith only [hlaw]
      rw [hrew, show (0 : ℝ) = R ^ 2 - kerrPotential γ ξ θ_R by linarith only [hmax_eq]]
      exact tendsto_const_nhds.sub
        ((contDiff_kerrPotential γ ξ).continuous.continuousAt.tendsto.comp hθ_top)
    have hsqrt : Tendsto Z atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hZsq).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
        exact Real.sqrt_sq (hZ_pos τ hτ).le)
    simpa [Real.sqrt_zero] using hsqrt
  have hZ_bot : Tendsto Z atBot (𝓝 0) := by
    have heq : Z = fun τ ↦ -Z (-τ) := funext fun τ ↦ by
      have hr := (kerrPolarODE_time_reversal hODE hZ0 τ).2.2
      linarith only [hr]
    rw [heq]; simpa using (hZ_top.comp tendsto_neg_atBot_atTop).neg
  have hpol_R := kerrPolarToSpin_kerrMaxTheta hγ hξ_crit
  rw [sqrt_kerrMaxPotential_kerrXiD hγ hR_lo hR_hi] at hpol_R
  have hS_cont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ (!₂[p.1.1, p.1.2, p.2] :
      EuclideanSpace ℝ (Fin 3))) := by
    have he : Continuous (EuclideanSpace.equiv (Fin 3) ℝ).symm :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
    refine he.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  have hpol_lim : ∀ {l : Filter ℝ}, Tendsto η l (𝓝 (kerrEta γ ξ θ_R)) →
      Tendsto θ l (𝓝 θ_R) → Tendsto Z l (𝓝 0) → Tendsto S l (𝓝 S_sad) := by
    intro l hlη hlθ hlZ
    have hcomb : Tendsto (fun τ ↦ (kerrPolarToSpin γ (η τ) (θ τ), Z τ)) l
        (𝓝 (kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R, 0)) :=
      ((contDiff_kerrPolarToSpin γ).continuous.continuousAt.tendsto.comp
        (hlη.prodMk_nhds hlθ)).prodMk_nhds hlZ
    have hlim := hS_cont.continuousAt.tendsto.comp hcomb
    rw [hpol_R.2.2] at hlim
    exact hlim.congr fun τ ↦ by simp [S, kerrPolarSpinCurve_apply]
  have hS_ne_sad : ∀ τ : ℝ, S τ ≠ S_sad := fun τ heq ↦ by
    have h2 : S τ 2 = S_sad 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    have hZτ : Z τ = 0 := by simpa [S, S_sad, kerrPolarSpinCurve_apply] using h2
    have hlaw := (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' τ).2.2.2.1
    rw [hξ, hZτ, zero_pow two_ne_zero, zero_add] at hlaw
    have hlt := (hθ_range τ).2
    rcases le_or_gt (θ τ) θ₀ with hle | hgt
    · have hτ_eq : θ τ = θ₀ := le_antisymm hle (hθ_range τ).1
      have hX_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
      have hY_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
      have hX' : (kerrPolarToSpin γ (η τ) (θ τ)).1 = R * Real.sqrt (1 - γ ^ 2 * R ^ 2) := by
        simpa [S, S_sad, kerrPolarSpinCurve_apply] using hX_eq
      have hY' : (kerrPolarToSpin γ (η τ) (θ τ)).2 = -γ * R ^ 2 := by
        simpa [S, S_sad, kerrPolarSpinCurve_apply] using hY_eq
      have hpol_eq : kerrPolarToSpin γ (η τ) (θ τ) =
          (R * Real.sqrt (1 - γ ^ 2 * R ^ 2), -γ * R ^ 2) := Prod.ext hX' hY'
      have hη_eq' : η τ = kerrEta γ ξ θ_R := by
        have := polarSpin_inj_of_eq_h hγ (by
          rw [hη_rew τ, kerrConservedXi_kerrEta, kerrConservedXi_kerrEta])
          (show (!₂[(kerrPolarToSpin γ (η τ) (θ τ)).1,
              (kerrPolarToSpin γ (η τ) (θ τ)).2, 0] : EuclideanSpace ℝ (Fin 3)) =
            !₂[(kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R).1,
              (kerrPolarToSpin γ (kerrEta γ ξ θ_R) θ_R).2, 0] by
            dsimp only [θ_R]; rw [hpol_eq, hpol_R.2.2])
        exact this.1
      rw [hη_rew τ, hτ_eq] at hη_eq'
      simp only [kerrEta_apply, add_left_inj, mul_eq_mul_left_iff] at hη_eq'
      have : θ₀ = θ_R := hη_eq'.resolve_right hγ.ne'
      linarith only [this, hlt, hτ_eq]
    · exact (hIoo_lt (θ τ) ⟨hgt, hlt⟩).ne hlaw
  obtain ⟨hSc, hSn⟩ := kerrPolarSpinCurve_isIntegralCurve hODE hR_pos.le
    (kerrPolarODE_energy_of_turning hODE hZ0 hθ0 hR0' 0).2.2.1
  exact ⟨hθ₀_Ioo, fun τ ↦ ⟨hθ_range τ, hS_ne_sad τ⟩, hZ_pos, hZ_neg, hθ_mono, hθ_anti,
    hSc, hSn, hθ_top, hθ_bot, hη_top, hη_bot, hpol_lim hη_top hθ_top hZ_top,
    hpol_lim hη_bot hθ_bot hZ_bot⟩

/-- Joint non-vacuity witness for the Case (b) homoclinic orbit `kerrDimer_midR_homoclinic`. -/
theorem kerrDimer_midR_homoclinic_nonempty {γ R : ℝ} (hγ : 0 < γ)
    (hR_lo : 1 / Real.sqrt (1 + γ ^ 2) < R) (hR_hi : R < γ⁻¹) :
    ∃ θ₀ ∈ Set.Ico 0 (kerrMaxTheta γ (kerrXiD γ R)), ∃ η θ Z : ℝ → ℝ,
      (∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
        HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
          ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
            (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ) ∧
      Z 0 = 0 ∧ θ 0 = θ₀ ∧ kerrConservedXi γ (η 0) θ₀ = kerrXiD γ R ∧
      kerrPotential γ (kerrXiD γ R) θ₀ = R ^ 2 := by
  set ξ := kerrXiD γ R
  have hξ_crit := kerrCritXi_lt_kerrXiD hγ hR_lo hR_hi
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ_crit
  have hmax_eq : kerrPotential γ ξ (kerrMaxTheta γ ξ) = R ^ 2 := by
    rw [← kerrMaxPotential_apply]; exact kerrMaxPotential_kerrXiD hγ hR_lo hR_hi
  have h0_gt : R ^ 2 < kerrPotential γ ξ 0 := by
    rw [← hmax_eq, ← kerrMaxPotential_apply]
    exact kerrMaxPotential_lt_kerrPotential_zero hγ hξ_crit
  have hmin_lt : kerrPotential γ ξ (kerrMinTheta γ ξ) < R ^ 2 := by
    rw [← hmax_eq]
    exact (kerrPotential_strictMonoOn_mid hγ hξ_crit) ⟨le_rfl, hord.2.1.le⟩ ⟨hord.2.1.le, le_rfl⟩
      hord.2.1
  obtain ⟨θ₀, hθ₀_icc, hθ₀_eq⟩ := intermediate_value_Icc' hord.1.le
    (contDiff_kerrPotential γ ξ).continuous.continuousOn ⟨hmin_lt.le, h0_gt.le⟩
  obtain ⟨η, θ, Z, hη0, hθ0, hZ0, hODE, _⟩ :=
    existsUnique_global_kerrPolarODE γ (kerrEta γ ξ θ₀) θ₀ 0
  refine ⟨θ₀, ⟨hθ₀_icc.1, hθ₀_icc.2.trans_lt hord.2.1⟩, η, θ, Z, hODE, hZ0, hθ0, ?_, hθ₀_eq⟩
  rw [hη0, kerrConservedXi_kerrEta]

end Papers.arxiv_2303_14493
