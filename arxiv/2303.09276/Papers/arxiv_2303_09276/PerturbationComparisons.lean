module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2303_09276.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Perturbation Comparisons and 2nd-Order Stokes Waves

Formalization of Sections 3.2 and 6.1.1 of Yan Li's *On coupled envelope evolution equations in
the Hamiltonian theory of nonlinear surface gravity waves* (`arXiv:2303.09276v1`), under standard
Lean axioms. (See `Papers/arxiv_2303_09276/BroadbandComparisons.lean` for Sections 6.1.2 and 6.2.)

## Main declarations
- Section 3.2 (`sub:tra_pertb`, L584–696):
  - `trad_taylor_kin_second_order`, `trad_taylor_dyn_second_order`: derivation of the repaired
    2nd-order still-water BCs (`eq:bc_sf_prime`) via Taylor expansion around `z = 0`.
  - `erratum_bc_sf_prime_kin_L621_false`, `erratum_bc_sf_prime_dyn_L623_false`,
    `erratum_sfbc_li21_phase_L636_false`, `erratum_ABp_22_L671_L673_false`,
    `erratum_ABp_20_L682_L684_false`: confirmed source discrepancies in L621–685.
  - `trad_reconstruct_kin_of_ABp`, `trad_reconstruct_dyn_of_ABp`: reconstruction of the repaired
    2nd-order still-water BCs from the repaired Li & Li (2021) envelope equations.
- Section 6.1.1 (`sub:nls_stokes`, L1848–1975):
  - `stokesNA22`, `stokesNB22`, `stokesBp22`, `stokesA2`, `stokesBs2`.
  - `stokes_linear_dispersion_iff`, `stokes_NA22_NB22_from_ceee`,
    `stokes_second_order_ceee_iff_trad`, `stokes_second_order_solution`.
  - `erratum_stokes_linear_L1949_false`, `erratum_stokes_NA22_L1919_false`,
    `erratum_stokes_dyn_L1959_false`: confirmed source discrepancies in L1919, L1949, L1959.

## Formalization Notes
- `production.tex` L621 (`eq:bc_sf_prime`a): extraneous factor `g` on `ζ'_{11} ∂_{zz} Φ'_{11}`.
- `production.tex` L623 (`eq:bc_sf_prime`b): wrong `+` sign on `ζ'_{11} ∂_{tz} Φ'_{11}`.
- `production.tex` L636, L638, L642, L643 (`eq:sfbc_li21`a,b): extraneous `i` before `ω₀ t` in
  `exp(i(k₀·x - i ω₀ t))`.
- `production.tex` L671–674 (`eq:ABp_22`) & L682–685 (`eq:ABp_20`): extraneous `g` in L671/L682,
  `B'_{22}` instead of `B'_{11}` in L682/L684, `+` instead of `-` and missing `-i ω₀` carrier time
  derivative on `∂_{tz} B'_{11}` in L673/L684, and `-1/2` instead of `-1/4` on quadratic terms.
- `production.tex` L1919 (`eqs:mnAB_22stokes`a): `N_A^{(22)}` omits `+(1/2) k₀² A₁ B_{s,1}`.
- `production.tex` L1949: `-i ω₀ B_{s,1} - g A₁ = 0` has wrong sign `- g A₁` (should be `+ g A₁`).
- `production.tex` L1959 (`bvps:eps0sq`b): `2 i ω₀ B_{s,2} + g A₂ = -N_B^{(22)}` has flipped signs
  (should be `-2 i ω₀ B_{s,2} + g A₂ = N_B^{(22)}`).
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace

public section

/-! ### Section 3.2: Traditional 2nd-Order Perturbation Method (`sub:tra_pertb`) -/

private lemma coeff_eps2_eq_zero_of_littleO {R r : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hR : Asymptotics.IsLittleO (nhds 0) R (fun ε : ℝ ↦ ε ^ 2))
    (hsplit : ∀ ε : ℝ, R ε = ε * c₁ + ε ^ 2 * c₂ + ε ^ 2 * r ε)
    (hr : Filter.Tendsto r (nhds 0) (nhds 0)) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hc₁ : c₁ = 0 := by
    have ht1 : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * R ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hR1 : ∀ᶠ ε : ℝ in nhds 0, |R ε| ≤ 1 * |ε ^ 2| := by
        simpa only [Real.norm_eq_abs] using Asymptotics.isLittleO_iff.mp hR zero_lt_one
      have hε_lt : ∀ᶠ ε : ℝ in nhds 0, |ε| < δ := by
        have hc : ContinuousAt (fun ε : ℝ ↦ |ε|) 0 := by fun_prop
        exact hc.eventually (gt_mem_nhds (by simpa only [abs_zero] using hδ))
      filter_upwards [hR1.filter_mono nhdsWithin_le_nhds,
        hε_lt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hRε hεlt hne
      have hne0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hne
      rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
      calc |ε|⁻¹ * |R ε| ≤ |ε|⁻¹ * (1 * |ε ^ 2|) := by gcongr
        _ = |ε| := by
          rw [one_mul, abs_pow, sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hne0), one_mul]
        _ < δ := hεlt
    have ht1c : Filter.Tendsto (fun ε : ℝ ↦ ε⁻¹ * R ε) (nhdsWithin 0 {0}ᶜ) (nhds c₁) := by
      have hsub : Filter.Tendsto (fun ε : ℝ ↦ c₁ + ε * (c₂ + r ε)) (nhds 0) (nhds c₁) := by
        simpa using tendsto_const_nhds.add
          (continuousAt_id.tendsto.mul (tendsto_const_nhds.add hr))
      refine (hsub.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
      rw [hsplit ε]
      field_simp [hne]
      ring
    exact tendsto_nhds_unique ht1c ht1
  refine ⟨hc₁, ?_⟩
  have ht2 : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * R ε) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hRδ : ∀ᶠ ε : ℝ in nhds 0, |R ε| ≤ (δ / 2) * |ε ^ 2| := by
      simpa only [Real.norm_eq_abs] using Asymptotics.isLittleO_iff.mp hR (half_pos hδ)
    filter_upwards [hRδ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hRε hne
    have hne0 : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hne
    have hsq_ne : |ε ^ 2| ≠ 0 := abs_ne_zero.mpr (pow_ne_zero 2 hne0)
    rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
    calc |ε ^ 2|⁻¹ * |R ε| ≤ |ε ^ 2|⁻¹ * ((δ / 2) * |ε ^ 2|) := by gcongr
      _ = δ / 2 := by
        rw [← mul_assoc, mul_comm |ε ^ 2|⁻¹ _, mul_assoc, inv_mul_cancel₀ hsq_ne, mul_one]
      _ < δ := half_lt_self hδ
  have ht2c : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * R ε) (nhdsWithin 0 {0}ᶜ) (nhds c₂) := by
    have hsub : Filter.Tendsto (fun ε : ℝ ↦ c₂ + r ε) (nhds 0) (nhds c₂) := by
      simpa using tendsto_const_nhds.add hr
    refine (hsub.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε
    rw [hsplit ε, hc₁, mul_zero, zero_add]
    field_simp [hne]
  exact tendsto_nhds_unique ht2c ht2

private lemma tendsto_taylor2_rem {f : ℝ → ℝ} {f0 df a b : ℝ}
    (hf0 : f 0 = f0) (hdf : HasDerivAt f df 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if ε = 0 then 0 else
        ε⁻¹ * (f (ε * a + ε ^ 2 * b) - f0 - (ε * a + ε ^ 2 * b) * df))
      (nhds 0) (nhds 0) := by
  let zε : ℝ → ℝ := fun ε ↦ ε * a + ε ^ 2 * b
  have hz_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * a + ε ^ 2 * b) 0
    fun_prop
  have hz_tendsto : Filter.Tendsto zε (nhds 0) (nhds 0) := by
    simpa [zε] using hz_cont.tendsto
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hslope := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdf)
  obtain ⟨M, hMpos, hMlt⟩ : ∃ M > 0, (|a| + 1) * M < δ := by
    refine ⟨δ / (2 * (|a| + 1)), by positivity, ?_⟩
    have hpos : (0 : ℝ) < |a| + 1 := by positivity
    calc (|a| + 1) * (δ / (2 * (|a| + 1))) = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hs_ev : ∀ᶠ z in nhds 0, z ≠ 0 → ‖(z - 0)⁻¹ • (f z - f 0) - df‖ < M := by
    have h := hslope M hMpos
    rw [eventually_nhdsWithin_iff] at h
    filter_upwards [h] with z hz hzne
    exact hz (Set.mem_compl_singleton_iff.mpr hzne)
  have hlin_ev : ∀ᶠ ε : ℝ in nhds 0, |a + ε * b| < |a| + 1 := by
    have hc : ContinuousAt (fun ε : ℝ ↦ |a + ε * b|) 0 := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simp : |a + (0 : ℝ) * b| < |a| + 1))
  filter_upwards [hz_tendsto.eventually hs_ev, hlin_ev] with ε hzε hlinε
  rw [Real.dist_eq, sub_zero]
  by_cases hε : ε = 0
  · simp [hε, hδ]
  · simp only [hε, ↓reduceIte]
    by_cases hze : zε ε = 0
    · have hze' : ε * a + ε ^ 2 * b = 0 := hze
      rw [hze', hf0]
      have h0 : ε⁻¹ * (f0 - f0 - 0 * df) = 0 := by ring
      rw [h0, abs_zero]
      exact hδ
    · have hbnd := hzε hze
      simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, hf0] at hbnd
      have hid : ε⁻¹ * (f (ε * a + ε ^ 2 * b) - f0 - (ε * a + ε ^ 2 * b) * df) =
          (a + ε * b) * ((zε ε)⁻¹ * (f (zε ε) - f0) - df) := by
        have hze' : ε * a + ε ^ 2 * b ≠ 0 := hze
        have hlin' : a + ε * b ≠ 0 := fun h0 ↦
          hze' (by calc ε * a + ε ^ 2 * b = ε * (a + ε * b) := by ring
            _ = 0 := by rw [h0, mul_zero])
        dsimp [zε]
        field_simp [hε, hze', hlin']
      rw [hid, abs_mul]
      calc |a + ε * b| * |(zε ε)⁻¹ * (f (zε ε) - f0) - df|
          ≤ (|a| + 1) * M := by gcongr
        _ < δ := hMlt

private lemma tendsto_sq_sub_eps2 {g₁ g₂ : ℝ → ℝ} {g0 a b : ℝ}
    (hg1_val : g₁ 0 = g0) (hg1 : ContinuousAt g₁ 0) (hg2 : ContinuousAt g₂ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (g₁ (ε * a + ε ^ 2 * b) + ε * g₂ (ε * a + ε ^ 2 * b)) ^ 2 - g0 ^ 2)
      (nhds 0) (nhds 0) := by
  let zε : ℝ → ℝ := fun ε ↦ ε * a + ε ^ 2 * b
  have hz_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * a + ε ^ 2 * b) 0
    fun_prop
  have hz_tendsto : Filter.Tendsto zε (nhds 0) (nhds 0) := by
    simpa [zε] using hz_cont.tendsto
  have h1 : Filter.Tendsto (fun ε ↦ g₁ (zε ε)) (nhds 0) (nhds g0) :=
    hg1_val ▸ hg1.tendsto.comp hz_tendsto
  have h2 : Filter.Tendsto (fun ε ↦ ε * g₂ (zε ε)) (nhds 0) (nhds 0) := by
    simpa using continuousAt_id.tendsto.mul (hg2.tendsto.comp hz_tendsto)
  have hsq : Filter.Tendsto (fun ε ↦ (g₁ (zε ε) + ε * g₂ (zε ε)) ^ 2)
      (nhds 0) (nhds (g0 ^ 2)) := by
    simpa using (h1.add h2).pow 2
  have hsub := hsq.sub_const (g0 ^ 2)
  rwa [sub_self] at hsub

/-- **Repaired 2nd-order kinematic still-water boundary condition** (`eq:bc_sf_prime`a, L621
repaired): expanding `∂_t ζ + ∇_x ζ · ∇_x Φ(x, ζ(x, t), t) - ∂_z Φ(x, ζ(x, t), t) = o(ε₀²)`
around `z = 0` from actual smooth fields `ζ = ε ζ₁ + ε² ζ₂` and `Φ = ε Φ₁ + ε² Φ₂` gives
`∂_t ζ₂ - ∂_z Φ₂ = ζ₁ ∂_{zz} Φ₁ - ∇_x ζ₁ · ∇_x Φ₁` (without the extraneous factor `g` printed in
L621). -/
theorem trad_taylor_kin_second_order
    {ζ₁ ζ₂ : Vec2 → ℝ → ℝ} {Φ₁ Φ₂ : Vec2 → ℝ → ℝ → ℝ} {x : Vec2} {t : ℝ}
    {dtζ₁ dtζ₂ dΦ₁z dΦ₁zz dΦ₂z : ℝ} {gζ₁ gζ₂ gΦ₁ dgΦ₁z : Fin 2 → ℝ}
    (hζ_t : ∀ ε : ℝ, HasDerivAt (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s)
      (ε * dtζ₁ + ε ^ 2 * dtζ₂) t)
    (hζ_x : ∀ ε : ℝ, ∀ l : Fin 2,
      HasDerivAt (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
        ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t)
        (ε * gζ₁ l + ε ^ 2 * gζ₂ l) 0)
    (hΦ₁_z0 : HasDerivAt (fun z ↦ Φ₁ x z t) dΦ₁z 0)
    (hΦ₁_zz0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₁ x w t) z) dΦ₁zz 0)
    (hΦ₂_z0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z)
      (deriv (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z) 0) 0)
    (hΦ₂_z0_val : deriv (fun z ↦ Φ₂ x z t) 0 = dΦ₂z)
    (hΦ₁_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) (dgΦ₁z l) 0)
    (hΦ₁_x0 : ∀ l : Fin 2,
      deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) 0 t) 0 = gΦ₁ l)
    (hΦ₂_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0)
        (deriv (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) 0) 0)
    (hbc : Asymptotics.IsLittleO (nhds (0 : ℝ))
      (fun ε : ℝ ↦
        deriv (fun s ↦ ε * ζ₁ x s + ε ^ 2 * ζ₂ x s) t +
          (∑ l : Fin 2,
            deriv (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
              ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) 0 *
            deriv (fun s : ℝ ↦
              ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ))
                (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
              ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
                (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0) -
          deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t))
      (fun ε : ℝ ↦ ε ^ 2))
    (hgradΦ_eps : ∀ᶠ ε in nhds (0 : ℝ), ∀ l : Fin 2,
      deriv (fun s : ℝ ↦
        ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
        ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
          (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 =
      ε * deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 +
      ε ^ 2 * deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0)
    (hW_eps : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) =
      ε * deriv (fun w ↦ Φ₁ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) +
      ε ^ 2 * deriv (fun w ↦ Φ₂ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t)) :
    dtζ₂ - dΦ₂z = ζ₁ x t * dΦ₁zz - (gζ₁ 0 * gΦ₁ 0 + gζ₁ 1 * gΦ₁ 1) := by
  let zε : ℝ → ℝ := fun ε ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t
  let W₁ : ℝ → ℝ := fun z ↦ deriv (fun w ↦ Φ₁ x w t) z
  let W₂ : ℝ → ℝ := fun z ↦ deriv (fun w ↦ Φ₂ x w t) z
  let G₁ : Fin 2 → ℝ → ℝ := fun l z ↦
    deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0
  let G₂ : Fin 2 → ℝ → ℝ := fun l z ↦
    deriv (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0
  let qW₁ : ℝ → ℝ := fun ε ↦
    if ε = 0 then 0 else ε⁻¹ * (W₁ (zε ε) - dΦ₁z - zε ε * dΦ₁zz)
  let R : ℝ → ℝ := fun ε ↦
    (ε * dtζ₁ + ε ^ 2 * dtζ₂) +
      (∑ l : Fin 2, (ε * gζ₁ l + ε ^ 2 * gζ₂ l) * (ε * G₁ l (zε ε) + ε ^ 2 * G₂ l (zε ε))) -
      (ε * W₁ (zε ε) + ε ^ 2 * W₂ (zε ε))
  let c₁ : ℝ := dtζ₁ - dΦ₁z
  let c₂ : ℝ := dtζ₂ + (gζ₁ 0 * gΦ₁ 0 + gζ₁ 1 * gΦ₁ 1) - (dΦ₂z + ζ₁ x t * dΦ₁zz)
  let r : ℝ → ℝ := fun ε ↦
    -qW₁ ε - ε * (ζ₂ x t * dΦ₁zz) - (W₂ (zε ε) - dΦ₂z) +
      (∑ l : Fin 2, (gζ₁ l + ε * gζ₂ l) * (G₁ l (zε ε) - gΦ₁ l + ε * G₂ l (zε ε))) +
      ε * (gζ₂ 0 * gΦ₁ 0 + gζ₂ 1 * gΦ₁ 1)
  have hz_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) 0; fun_prop
  have hz_tendsto : Filter.Tendsto zε (nhds 0) (nhds 0) := by simpa [zε] using hz_cont.tendsto
  have hqW₁_lim : Filter.Tendsto qW₁ (nhds 0) (nhds 0) :=
    tendsto_taylor2_rem hΦ₁_z0.deriv hΦ₁_zz0
  have hr_lim : Filter.Tendsto r (nhds 0) (nhds 0) := by
    have hW₂_lim : Filter.Tendsto (fun ε ↦ W₂ (zε ε) - dΦ₂z) (nhds 0) (nhds 0) := by
      have hc : Filter.Tendsto (fun ε ↦ W₂ (zε ε)) (nhds 0) (nhds dΦ₂z) :=
        hΦ₂_z0_val ▸ hΦ₂_z0.continuousAt.tendsto.comp hz_tendsto
      simpa using hc.sub_const dΦ₂z
    have hsum_lim : Filter.Tendsto
        (fun ε ↦ ∑ l : Fin 2, (gζ₁ l + ε * gζ₂ l) * (G₁ l (zε ε) - gΦ₁ l + ε * G₂ l (zε ε)))
        (nhds 0) (nhds 0) := by
      have hterm : ∀ l : Fin 2, Filter.Tendsto
          (fun ε ↦ (gζ₁ l + ε * gζ₂ l) * (G₁ l (zε ε) - gΦ₁ l + ε * G₂ l (zε ε)))
          (nhds 0) (nhds 0) := fun l ↦ by
        have hc1 : ContinuousAt (fun ε : ℝ ↦ gζ₁ l + ε * gζ₂ l) 0 := by fun_prop
        have hcG1 : Filter.Tendsto (fun ε ↦ G₁ l (zε ε)) (nhds 0) (nhds (gΦ₁ l)) :=
          hΦ₁_x0 l ▸ (hΦ₁_x l).continuousAt.tendsto.comp hz_tendsto
        have hcG2 : Filter.Tendsto (fun ε ↦ G₂ l (zε ε)) (nhds 0) (nhds (G₂ l 0)) :=
          (hΦ₂_x l).continuousAt.tendsto.comp hz_tendsto
        simpa using
          hc1.tendsto.mul ((hcG1.sub_const (gΦ₁ l)).add (continuousAt_id.tendsto.mul hcG2))
      simpa using (hterm 0).add (hterm 1)
    have hlin1 : Filter.Tendsto (fun ε : ℝ ↦ ε * (ζ₂ x t * dΦ₁zz)) (nhds 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ ε * (ζ₂ x t * dΦ₁zz)) 0 := by fun_prop
      simpa using hc.tendsto
    have hlin2 : Filter.Tendsto (fun ε : ℝ ↦ ε * (gζ₂ 0 * gΦ₁ 0 + gζ₂ 1 * gΦ₁ 1))
        (nhds 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ ε * (gζ₂ 0 * gΦ₁ 0 + gζ₂ 1 * gΦ₁ 1)) 0 := by fun_prop
      simpa using hc.tendsto
    convert (((hqW₁_lim.neg.sub hlin1).sub hW₂_lim).add hsum_lim).add hlin2 using 1
    ring
  have hsplit : ∀ ε : ℝ, R ε = ε * c₁ + ε ^ 2 * c₂ + ε ^ 2 * r ε := fun ε ↦ by
    by_cases hε : ε = 0
    · simp [R, c₁, c₂, r, qW₁, hε]
    · simp only [R, c₁, c₂, r, qW₁, hε, ↓reduceIte, zε, Fin.sum_univ_two, Fin.isValue]
      field_simp [hε]; ring
  have hR_littleO : Asymptotics.IsLittleO (nhds 0) R (fun ε : ℝ ↦ ε ^ 2) := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [hbc.def hc, hgradΦ_eps, hW_eps] with ε hb hg hw
    dsimp [R]
    rw [(hζ_t ε).deriv] at hb
    have hsum_eq :
        (∑ l : Fin 2,
          deriv (fun s : ℝ ↦ ε * ζ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) t +
            ε ^ 2 * ζ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) t) 0 *
          deriv (fun s : ℝ ↦
            ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
            ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0) =
        ∑ l : Fin 2, (ε * gζ₁ l + ε ^ 2 * gζ₂ l) * (ε * G₁ l (zε ε) + ε ^ 2 * G₂ l (zε ε)) :=
      Finset.sum_congr rfl fun l _ ↦ by rw [(hζ_x ε l).deriv, hg l]
    rw [hsum_eq, hw] at hb
    exact hb
  have hc2 : c₂ = 0 := (coeff_eps2_eq_zero_of_littleO hR_littleO hsplit hr_lim).2
  linarith

/-- **Repaired 2nd-order dynamic still-water boundary condition** (`eq:bc_sf_prime`b, L623
repaired): expanding `∂_t Φ(x, ζ(x, t), t) + g ζ + (1/2)(|∇_x Φ|² + (∂_z Φ)²) = o(ε₀²)` to
`O(ε₀²)` around `z = 0` gives `∂_t Φ₂ + g ζ₂ = -ζ₁ ∂_{tz} Φ₁ - (1/2)(|∇_x Φ₁|² + (∂_z Φ₁)²)`
(with a minus sign on `ζ₁ ∂_{tz} Φ₁`, correcting the wrong `+` sign printed in L623). -/
theorem trad_taylor_dyn_second_order
    {ζ₁ ζ₂ : Vec2 → ℝ → ℝ} {Φ₁ Φ₂ : Vec2 → ℝ → ℝ → ℝ} {g : ℝ} {x : Vec2} {t : ℝ}
    {dtΦ₁z dtΦ₁tz dtΦ₂z dΦ₁z dΦ₁zz : ℝ} {gΦ₁ dgΦ₁z : Fin 2 → ℝ}
    (hΦ₁_tz0 : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₁ x z s) t) dtΦ₁tz 0)
    (hΦ₁_tz0_val : deriv (fun s ↦ Φ₁ x 0 s) t = dtΦ₁z)
    (hΦ₂_t0 : HasDerivAt (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t)
      (deriv (fun z ↦ deriv (fun s ↦ Φ₂ x z s) t) 0) 0)
    (hΦ₂_t0_val : deriv (fun s ↦ Φ₂ x 0 s) t = dtΦ₂z)
    (hΦ₁_z0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₁ x w t) z) dΦ₁zz 0)
    (hΦ₁_z0_val : deriv (fun w ↦ Φ₁ x w t) 0 = dΦ₁z)
    (hΦ₂_z0 : HasDerivAt (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z)
      (deriv (fun z ↦ deriv (fun w ↦ Φ₂ x w t) z) 0) 0)
    (hΦ₁_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) (dgΦ₁z l) 0)
    (hΦ₁_x0 : ∀ l : Fin 2,
      deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) 0 t) 0 = gΦ₁ l)
    (hΦ₂_x : ∀ l : Fin 2,
      HasDerivAt (fun z ↦ deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0)
        (deriv (fun z ↦ deriv (fun s : ℝ ↦
          Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0) 0) 0)
    (hbc : Asymptotics.IsLittleO (nhds (0 : ℝ))
      (fun ε : ℝ ↦
        deriv (fun s ↦
          ε * Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s +
          ε ^ 2 * Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t +
          g * (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) +
          (1 / 2 : ℝ) *
            ((∑ l : Fin 2,
              deriv (fun s : ℝ ↦
                ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ))
                  (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
                ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
                  (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 ^ 2) +
             deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t)
               (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) ^ 2))
      (fun ε : ℝ ↦ ε ^ 2))
    (hdtΦ_eps : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun s ↦
        ε * Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s +
        ε ^ 2 * Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t =
      ε * deriv (fun s ↦ Φ₁ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t +
      ε ^ 2 * deriv (fun s ↦ Φ₂ x (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) s) t)
    (hgradΦ_eps : ∀ᶠ ε in nhds (0 : ℝ), ∀ l : Fin 2,
      deriv (fun s : ℝ ↦
        ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t +
        ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ))
          (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 =
      ε * deriv (fun s : ℝ ↦
        Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0 +
      ε ^ 2 * deriv (fun s : ℝ ↦
        Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) t) 0)
    (hW_eps : ∀ᶠ ε in nhds (0 : ℝ),
      deriv (fun z ↦ ε * Φ₁ x z t + ε ^ 2 * Φ₂ x z t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) =
      ε * deriv (fun w ↦ Φ₁ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) +
      ε ^ 2 * deriv (fun w ↦ Φ₂ x w t) (ε * ζ₁ x t + ε ^ 2 * ζ₂ x t)) :
    dtΦ₂z + g * ζ₂ x t =
      -ζ₁ x t * dtΦ₁tz - (1 / 2 : ℝ) * (gΦ₁ 0 ^ 2 + gΦ₁ 1 ^ 2 + dΦ₁z ^ 2) := by
  let zε : ℝ → ℝ := fun ε ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t
  let T₁ : ℝ → ℝ := fun z ↦ deriv (fun s ↦ Φ₁ x z s) t
  let T₂ : ℝ → ℝ := fun z ↦ deriv (fun s ↦ Φ₂ x z s) t
  let W₁ : ℝ → ℝ := fun z ↦ deriv (fun w ↦ Φ₁ x w t) z
  let W₂ : ℝ → ℝ := fun z ↦ deriv (fun w ↦ Φ₂ x w t) z
  let G₁ : Fin 2 → ℝ → ℝ := fun l z ↦
    deriv (fun s : ℝ ↦ Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0
  let G₂ : Fin 2 → ℝ → ℝ := fun l z ↦
    deriv (fun s : ℝ ↦ Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) z t) 0
  let qT₁ : ℝ → ℝ := fun ε ↦ if ε = 0 then 0 else ε⁻¹ * (T₁ (zε ε) - dtΦ₁z - zε ε * dtΦ₁tz)
  let R : ℝ → ℝ := fun ε ↦
    (ε * T₁ (zε ε) + ε ^ 2 * T₂ (zε ε)) + g * zε ε +
      (1 / 2 : ℝ) * ((∑ l : Fin 2, (ε * G₁ l (zε ε) + ε ^ 2 * G₂ l (zε ε)) ^ 2) +
        (ε * W₁ (zε ε) + ε ^ 2 * W₂ (zε ε)) ^ 2)
  let c₁ : ℝ := dtΦ₁z + g * ζ₁ x t
  let c₂ : ℝ := dtΦ₂z + g * ζ₂ x t + ζ₁ x t * dtΦ₁tz +
    (1 / 2 : ℝ) * (gΦ₁ 0 ^ 2 + gΦ₁ 1 ^ 2 + dΦ₁z ^ 2)
  let r : ℝ → ℝ := fun ε ↦
    qT₁ ε + ε * (ζ₂ x t * dtΦ₁tz) + (T₂ (zε ε) - dtΦ₂z) +
      (1 / 2 : ℝ) * ((W₁ (zε ε) + ε * W₂ (zε ε)) ^ 2 - dΦ₁z ^ 2 +
        ∑ l : Fin 2, ((G₁ l (zε ε) + ε * G₂ l (zε ε)) ^ 2 - gΦ₁ l ^ 2))
  have hz_cont : ContinuousAt zε 0 := by
    change ContinuousAt (fun ε : ℝ ↦ ε * ζ₁ x t + ε ^ 2 * ζ₂ x t) 0; fun_prop
  have hz_tendsto : Filter.Tendsto zε (nhds 0) (nhds 0) := by simpa [zε] using hz_cont.tendsto
  have hqT₁_lim : Filter.Tendsto qT₁ (nhds 0) (nhds 0) :=
    tendsto_taylor2_rem hΦ₁_tz0_val hΦ₁_tz0
  have hr_lim : Filter.Tendsto r (nhds 0) (nhds 0) := by
    have hT₂_lim : Filter.Tendsto (fun ε ↦ T₂ (zε ε) - dtΦ₂z) (nhds 0) (nhds 0) := by
      have hc : Filter.Tendsto (fun ε ↦ T₂ (zε ε)) (nhds 0) (nhds dtΦ₂z) :=
        hΦ₂_t0_val ▸ hΦ₂_t0.continuousAt.tendsto.comp hz_tendsto
      simpa using hc.sub_const dtΦ₂z
    have hW_lim : Filter.Tendsto (fun ε ↦ (W₁ (zε ε) + ε * W₂ (zε ε)) ^ 2 - dΦ₁z ^ 2)
        (nhds 0) (nhds 0) :=
      tendsto_sq_sub_eps2 hΦ₁_z0_val hΦ₁_z0.continuousAt hΦ₂_z0.continuousAt
    have hsum_lim : Filter.Tendsto
        (fun ε ↦ ∑ l : Fin 2, ((G₁ l (zε ε) + ε * G₂ l (zε ε)) ^ 2 - gΦ₁ l ^ 2))
        (nhds 0) (nhds 0) := by
      have hterm : ∀ l : Fin 2, Filter.Tendsto
          (fun ε ↦ (G₁ l (zε ε) + ε * G₂ l (zε ε)) ^ 2 - gΦ₁ l ^ 2) (nhds 0) (nhds 0) := fun l ↦
        tendsto_sq_sub_eps2 (hΦ₁_x0 l) (hΦ₁_x l).continuousAt (hΦ₂_x l).continuousAt
      have heq_sum : (fun ε ↦ ∑ l : Fin 2, ((G₁ l (zε ε) + ε * G₂ l (zε ε)) ^ 2 - gΦ₁ l ^ 2)) =
          fun ε ↦ ((G₁ 0 (zε ε) + ε * G₂ 0 (zε ε)) ^ 2 - gΦ₁ 0 ^ 2) +
            ((G₁ 1 (zε ε) + ε * G₂ 1 (zε ε)) ^ 2 - gΦ₁ 1 ^ 2) := by
        funext ε; simp [Fin.sum_univ_two]; ring
      rw [heq_sum]; simpa using (hterm 0).add (hterm 1)
    have hlin_lim : Filter.Tendsto (fun ε : ℝ ↦ ε * (ζ₂ x t * dtΦ₁tz)) (nhds 0) (nhds 0) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ ε * (ζ₂ x t * dtΦ₁tz)) 0 := by fun_prop
      simpa using hc.tendsto
    have hcomb := ((hqT₁_lim.add hlin_lim).add hT₂_lim).add
      ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (nhds 0) (nhds (1 / 2))).mul
        (hW_lim.add hsum_lim))
    convert hcomb using 1; ring
  have hsplit : ∀ ε : ℝ, R ε = ε * c₁ + ε ^ 2 * c₂ + ε ^ 2 * r ε := fun ε ↦ by
    by_cases hε : ε = 0
    · simp [R, c₁, c₂, r, qT₁, hε, zε]
    · simp only [R, c₁, c₂, r, qT₁, hε, ↓reduceIte, zε, Fin.sum_univ_two, Fin.isValue]
      field_simp [hε]; ring
  have hR_littleO : Asymptotics.IsLittleO (nhds 0) R (fun ε : ℝ ↦ ε ^ 2) := by
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [hbc.def hc, hdtΦ_eps, hgradΦ_eps, hW_eps] with ε hb ht hg hw
    dsimp [R]
    have hsum_eq :
        (∑ l : Fin 2,
          deriv (fun s : ℝ ↦
            ε * Φ₁ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t +
            ε ^ 2 * Φ₂ (x + s • EuclideanSpace.single l (1 : ℝ)) (zε ε) t) 0 ^ 2) =
        ∑ l : Fin 2, (ε * G₁ l (zε ε) + ε ^ 2 * G₂ l (zε ε)) ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hg l]
    rw [ht, hsum_eq, hw] at hb
    exact hb
  have hc2 : c₂ = 0 := (coeff_eps2_eq_zero_of_littleO hR_littleO hsplit hr_lim).2
  dsimp [c₂] at hc2; linarith

/-- **Erratum L621 (`eq:bc_sf_prime`a) disproof**: the literal L621 equation inserts an extraneous
factor `g` on `ζ₁ ∂_{zz} Φ₁`. At `g = 2, ζ₁ = 1, ∂_{zz} Φ₁ = 1, ∇ζ₁ = ∇Φ₁ = 0`, `1 ≠ 2`. -/
theorem erratum_bc_sf_prime_kin_L621_false :
    let g : ℝ := 2
    let ζ₁ : ℝ := 1
    let dΦ₁zz : ℝ := 1
    let dtζ₂_sub_dΦ₂z : ℝ := ζ₁ * dΦ₁zz - 0
    dtζ₂_sub_dΦ₂z ≠ g * ζ₁ * dΦ₁zz - 0 := by
  norm_num

/-- **Erratum L623 (`eq:bc_sf_prime`b) disproof**: the literal L623 equation writes `+ ζ₁ ∂_{tz} Φ₁`
instead of `- ζ₁ ∂_{tz} Φ₁`. At `ζ₁ = 1, ∂_{tz} Φ₁ = 1, ∇_3 Φ₁ = 0`, `-1 ≠ 1`. -/
theorem erratum_bc_sf_prime_dyn_L623_false :
    let ζ₁ : ℝ := 1
    let dtΦ₁tz : ℝ := 1
    let dtΦ₂_add_gζ₂ : ℝ := -ζ₁ * dtΦ₁tz - 0
    dtΦ₂_add_gζ₂ ≠ ζ₁ * dtΦ₁tz - 0 := by
  norm_num

/-- **Erratum L636 (`eq:sfbc_li21`a,b) disproof**: the literal L636, L638, L642, L643 equations
write `exp (i (k₀ · x - i ω₀ t))` with an extraneous imaginary unit `i` before `ω₀ t`. At
`k₀ = 0, ω₀ = 1, x = 0, t = 1`, `‖exp(i(0 - i·1))‖ = exp 1 ≠ 1 = ‖carrierPhase 0 1 1 1 0 1‖`. -/
theorem erratum_sfbc_li21_phase_L636_false :
    let k₀ : Vec2 := 0
    let ω₀ : ℝ := 1
    let x : Vec2 := 0
    let t : ℝ := 1
    Complex.exp (Complex.I * ((⟪k₀, x⟫_ℝ : ℂ) - Complex.I * (ω₀ : ℂ) * (t : ℂ))) ≠
      carrierPhase k₀ ω₀ 1 1 x t := by
  intro k₀ ω₀ x t h
  have hnorm : ‖Complex.exp (Complex.I * ((⟪k₀, x⟫_ℝ : ℂ) - Complex.I * (ω₀ : ℂ) * (t : ℂ)))‖ =
      ‖carrierPhase k₀ ω₀ 1 1 x t‖ := congrArg norm h
  have hlhs : ‖Complex.exp (Complex.I * ((⟪k₀, x⟫_ℝ : ℂ) - Complex.I * (ω₀ : ℂ) * (t : ℂ)))‖ =
      Real.exp 1 := by
    have heq : Complex.I * ((⟪k₀, x⟫_ℝ : ℂ) - Complex.I * (ω₀ : ℂ) * (t : ℂ)) = (1 : ℂ) := by
      simp [k₀, ω₀, t]
    rw [heq, ← Complex.ofReal_one, Complex.norm_exp_ofReal]
  have hrhs : ‖carrierPhase k₀ ω₀ 1 1 x t‖ = 1 := by
    rw [carrierPhase_apply, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [hlhs, hrhs] at hnorm
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

/-- **Erratum L671 & L673 (`eq:ABp_22`) disproof**: literal `eq:ABp_22` has an extraneous `g` in
L671, wrong `+` sign and missing `-i ω₀` carrier derivative on `∂_{tz} B'_{11}` in L673, and
`-1/2` instead of `-1/4` on the quadratic velocity terms in L673–674. -/
theorem erratum_ABp_22_L671_L673_false :
    let g : ℝ := 2
    let ω₀ : ℝ := 1
    let A11 : ℂ := 1
    let dzB11 : ℂ := 1
    let dzzB11 : ℂ := 1
    let dtzB11 : ℂ := 0
    let gradB11_sq : ℂ := -1
    let rhs22_kin_repaired : ℂ := (1 / 2 : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * (-1 : ℂ)
    let rhs22_kin_L671 : ℂ := (1 / 2 : ℂ) * (g : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * (-1 : ℂ)
    let rhs22_dyn_repaired : ℂ :=
      -(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
        (1 / 4 : ℂ) * (gradB11_sq + dzB11 ^ 2)
    let rhs22_dyn_L673 : ℂ :=
      (1 / 2 : ℂ) * A11 * dtzB11 - (1 / 2 : ℂ) * gradB11_sq - (1 / 2 : ℂ) * dzB11 ^ 2
    rhs22_kin_repaired ≠ rhs22_kin_L671 ∧ rhs22_dyn_repaired ≠ rhs22_dyn_L673 := by
  constructor
  · norm_num
  · intro h
    have him := congrArg Complex.im h
    norm_num at him

/-- **Erratum L682 & L684 (`eq:ABp_20`) disproof**: literal `eq:ABp_20` has an extraneous `g` in
L682, `B'_{22}` instead of `B'_{11}` in L682/L684, wrong `+` sign and missing `-i ω₀` in L684,
and `-1/2` instead of `-1/4` on the squared velocity modulus in L684–685. -/
theorem erratum_ABp_20_L682_L684_false :
    let g : ℝ := 2
    let A11 : ℂ := 1
    let dzzB11 : ℂ := 1
    let dzzB22 : ℂ := 0
    let gradB11_absSq : ℝ := 1
    let dzB11_absSq : ℝ := 1
    let rhs20_kin_repaired : ℝ := ((1 / 2 : ℂ) * star A11 * dzzB11).re - (1 / 2 : ℝ) * 1
    let rhs20_kin_L682 : ℝ := ((1 / 2 : ℂ) * (g : ℂ) * star A11 * dzzB22).re - (1 / 2 : ℝ) * 1
    let rhs20_dyn_repaired : ℝ := -(1 / 4 : ℝ) * (gradB11_absSq + dzB11_absSq)
    let rhs20_dyn_L684 : ℝ := -(1 / 2 : ℝ) * gradB11_absSq - (1 / 2 : ℝ) * dzB11_absSq
    rhs20_kin_repaired ≠ rhs20_kin_L682 ∧ rhs20_dyn_repaired ≠ rhs20_dyn_L684 := by
  norm_num

private lemma re_mul_eq_half_sum (u v : ℂ) :
    u.re * v.re = ((1 / 2 : ℂ) * u * v + (1 / 2 : ℂ) * star u * v).re := by
  rw [Complex.add_re]
  simp only [Complex.mul_re, Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
  norm_num
  ring

private lemma re_sq_eq_half_sum (u : ℂ) :
    u.re ^ 2 = ((1 / 2 : ℂ) * u ^ 2 + (1 / 2 : ℂ) * star u * u).re := by
  rw [sq, re_mul_eq_half_sum u u]
  congr 1
  ring

/-- **Reconstruction of repaired 2nd-order kinematic still-water BC from `eq:ABp_22`a and
`eq:ABp_20`a** (`sub:tra_pertb`, L636–688): given envelopes satisfying the repaired superharmonic
and subharmonic kinematic equations (`eq:ABp_22`a and `eq:ABp_20`a repaired), the reconstructed
real fields `ζ'_2 = Re(A'_{22} Ξ² + A'_{20})` and `Φ'_2 = Re(B'_{22} Ξ² + B'_{20})` satisfy
`∂_t ζ'_2 - ∂_z Φ'_2 = ζ'_1 ∂_{zz} Φ'_1 - ∇ζ'_1 · ∇Φ'_1`. -/
theorem trad_reconstruct_kin_of_ABp
    (k₀ : Vec2) (ω₀ : ℝ) (x : Vec2) (t : ℝ)
    (A11 A22 dtA22 dtA20 : ℂ)
    (dzzB11 dzB22 dzB20 : ℂ)
    (gA11 gB11 : Fin 2 → ℂ)
    (hABp22 : (dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - dzB22 =
      (1 / 2 : ℂ) * A11 * dzzB11 - (1 / 2 : ℂ) * cdot2 gA11 gB11)
    (hABp20 : dtA20 - dzB20 =
      (((1 / 2 : ℂ) * star A11 * dzzB11 -
        (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gA11 l)) gB11).re : ℂ)) :
    let Ξ := carrierPhase k₀ ω₀ 1 1 x t
    let dtζ2 := (dtA22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 * Ξ ^ 2 + dtA20).re
    let dzΦ2 := (dzB22 * Ξ ^ 2 + dzB20).re
    let ζ1 := (A11 * Ξ).re
    let dzzΦ1 := (dzzB11 * Ξ).re
    let gradζ1 : Fin 2 → ℝ := fun l ↦ (gA11 l * Ξ).re
    let gradΦ1 : Fin 2 → ℝ := fun l ↦ (gB11 l * Ξ).re
    dtζ2 - dzΦ2 = ζ1 * dzzΦ1 - (gradζ1 0 * gradΦ1 0 + gradζ1 1 * gradΦ1 1) := by
  intro Ξ dtζ2 dzΦ2 ζ1 dzzΦ1 gradζ1 gradΦ1
  have hΞ : Ξ * star Ξ = 1 := carrierPhase_mul_star k₀ ω₀ 1 1 x t
  have h22 : ((dtA22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 * Ξ ^ 2) - dzB22 * Ξ ^ 2).re =
      ((1 / 2 : ℂ) * (A11 * Ξ) * (dzzB11 * Ξ) -
        (1 / 2 : ℂ) * ((gA11 0 * Ξ) * (gB11 0 * Ξ) + (gA11 1 * Ξ) * (gB11 1 * Ξ))).re := by
    have heq : (dtA22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 * Ξ ^ 2) - dzB22 * Ξ ^ 2 =
        ((dtA22 - 2 * Complex.I * (ω₀ : ℂ) * A22) - dzB22) * Ξ ^ 2 := by ring
    rw [heq, hABp22, cdot2_apply]
    congr 1
    ring
  have h20 : (dtA20 - dzB20).re =
      ((1 / 2 : ℂ) * star (A11 * Ξ) * (dzzB11 * Ξ) -
        (1 / 2 : ℂ) * (star (gA11 0 * Ξ) * (gB11 0 * Ξ) +
          star (gA11 1 * Ξ) * (gB11 1 * Ξ))).re := by
    have heq : (dtA20 - dzB20).re =
        ((1 / 2 : ℂ) * star A11 * dzzB11 -
          (1 / 2 : ℂ) * cdot2 (fun l ↦ star (gA11 l)) gB11).re := by
      simpa using congrArg Complex.re hABp20
    rw [heq, cdot2_apply]; congr 1; simp only [star_mul']
    calc (1 / 2 : ℂ) * star A11 * dzzB11 -
          (1 / 2 : ℂ) * (star (gA11 0) * gB11 0 + star (gA11 1) * gB11 1)
        = ((1 / 2 : ℂ) * star A11 * dzzB11 -
            (1 / 2 : ℂ) * (star (gA11 0) * gB11 0 + star (gA11 1) * gB11 1)) * (Ξ * star Ξ) := by
          rw [hΞ, mul_one]
      _ = (1 / 2 : ℂ) * (star A11 * star Ξ) * (dzzB11 * Ξ) -
            (1 / 2 : ℂ) * ((star (gA11 0) * star Ξ) * (gB11 0 * Ξ) +
              (star (gA11 1) * star Ξ) * (gB11 1 * Ξ)) := by ring
  dsimp only [dtζ2, dzΦ2, ζ1, dzzΦ1, gradζ1, gradΦ1]
  have hsub : (dtA22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 * Ξ ^ 2 + dtA20).re -
      (dzB22 * Ξ ^ 2 + dzB20).re =
      ((dtA22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * A22 * Ξ ^ 2) - dzB22 * Ξ ^ 2).re +
        (dtA20 - dzB20).re := by simp only [Complex.add_re, Complex.sub_re]; ring
  rw [hsub, h22, h20, re_mul_eq_half_sum (A11 * Ξ) (dzzB11 * Ξ),
    re_mul_eq_half_sum (gA11 0 * Ξ) (gB11 0 * Ξ), re_mul_eq_half_sum (gA11 1 * Ξ) (gB11 1 * Ξ)]
  repeat rw [← Complex.add_re]
  repeat rw [← Complex.sub_re]
  congr 1; ring

/-- **Reconstruction of repaired 2nd-order dynamic still-water BC from `eq:ABp_22`b and
`eq:ABp_20`b** (`sub:tra_pertb`, L636–688). -/
theorem trad_reconstruct_dyn_of_ABp
    (k₀ : Vec2) (ω₀ g : ℝ) (x : Vec2) (t : ℝ)
    (A11 A22 A20 : ℂ)
    (dzB11 dtzB11 B22 dtB22 dtB20 : ℂ)
    (gB11 : Fin 2 → ℂ)
    (hABp22 : (dtB22 - 2 * Complex.I * (ω₀ : ℂ) * B22) + (g : ℂ) * A22 =
      -(1 / 2 : ℂ) * A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
        (1 / 4 : ℂ) * (cdot2 gB11 gB11 + dzB11 ^ 2))
    (hABp20 : dtB20 + (g : ℂ) * A20 =
      ((-(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
        (1 / 4 : ℂ) * ((cnormSq2 gB11 : ℂ) + (Complex.normSq dzB11 : ℂ))).re : ℂ)) :
    let Ξ := carrierPhase k₀ ω₀ 1 1 x t
    let dtΦ2 := (dtB22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * B22 * Ξ ^ 2 + dtB20).re
    let ζ2 := (A22 * Ξ ^ 2 + A20).re
    let ζ1 := (A11 * Ξ).re
    let dtzΦ1 := ((dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) * Ξ).re
    let gradΦ1 : Fin 2 → ℝ := fun l ↦ (gB11 l * Ξ).re
    let dzΦ1 := (dzB11 * Ξ).re
    dtΦ2 + g * ζ2 =
      -ζ1 * dtzΦ1 - (1 / 2 : ℝ) * (gradΦ1 0 ^ 2 + gradΦ1 1 ^ 2 + dzΦ1 ^ 2) := by
  intro Ξ dtΦ2 ζ2 ζ1 dtzΦ1 gradΦ1 dzΦ1
  have hΞ : Ξ * star Ξ = 1 := carrierPhase_mul_star k₀ ω₀ 1 1 x t
  have h22 : ((dtB22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * B22 * Ξ ^ 2) +
      (g : ℂ) * (A22 * Ξ ^ 2)).re =
      (-(1 / 2 : ℂ) * (A11 * Ξ) * ((dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) * Ξ) -
        (1 / 4 : ℂ) * ((gB11 0 * Ξ) ^ 2 + (gB11 1 * Ξ) ^ 2 + (dzB11 * Ξ) ^ 2)).re := by
    have heq : (dtB22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * B22 * Ξ ^ 2) +
        (g : ℂ) * (A22 * Ξ ^ 2) =
        ((dtB22 - 2 * Complex.I * (ω₀ : ℂ) * B22) + (g : ℂ) * A22) * Ξ ^ 2 := by ring
    rw [heq, hABp22, cdot2_apply]; congr 1; ring
  have h20 : (dtB20 + (g : ℂ) * A20).re =
      (-(1 / 2 : ℂ) * star (A11 * Ξ) * ((dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) * Ξ) -
        (1 / 4 : ℂ) * (star (gB11 0 * Ξ) * (gB11 0 * Ξ) +
          star (gB11 1 * Ξ) * (gB11 1 * Ξ) + star (dzB11 * Ξ) * (dzB11 * Ξ))).re := by
    have heq : (dtB20 + (g : ℂ) * A20).re =
        (-(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * ((cnormSq2 gB11 : ℂ) + (Complex.normSq dzB11 : ℂ))).re := by
      simpa using congrArg Complex.re hABp20
    rw [heq, cnormSq2_apply]; congr 1
    have hnsq : ∀ w : ℂ, (Complex.normSq w : ℂ) = star w * w := fun w ↦ by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    rw [Complex.ofReal_add, hnsq (gB11 0), hnsq (gB11 1), hnsq dzB11]; simp only [star_mul']
    calc -(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
          (1 / 4 : ℂ) * (star (gB11 0) * gB11 0 + star (gB11 1) * gB11 1 + star dzB11 * dzB11)
        = (-(1 / 2 : ℂ) * star A11 * (dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) -
            (1 / 4 : ℂ) * (star (gB11 0) * gB11 0 + star (gB11 1) * gB11 1 +
              star dzB11 * dzB11)) * (Ξ * star Ξ) := by rw [hΞ, mul_one]
      _ = -(1 / 2 : ℂ) * (star A11 * star Ξ) * ((dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) * Ξ) -
            (1 / 4 : ℂ) * ((star (gB11 0) * star Ξ) * (gB11 0 * Ξ) +
              (star (gB11 1) * star Ξ) * (gB11 1 * Ξ) + (star dzB11 * star Ξ) * (dzB11 * Ξ)) := by
          ring
  dsimp only [dtΦ2, ζ2, ζ1, dtzΦ1, gradΦ1, dzΦ1]
  have hlhs : (dtB22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * B22 * Ξ ^ 2 + dtB20).re +
      g * (A22 * Ξ ^ 2 + A20).re =
      ((dtB22 * Ξ ^ 2 - 2 * Complex.I * (ω₀ : ℂ) * B22 * Ξ ^ 2) +
        (g : ℂ) * (A22 * Ξ ^ 2)).re + (dtB20 + (g : ℂ) * A20).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]; ring
  rw [hlhs, h22, h20, neg_mul (A11 * Ξ).re,
    re_mul_eq_half_sum (A11 * Ξ) ((dtzB11 - Complex.I * (ω₀ : ℂ) * dzB11) * Ξ),
    re_sq_eq_half_sum (gB11 0 * Ξ), re_sq_eq_half_sum (gB11 1 * Ξ), re_sq_eq_half_sum (dzB11 * Ξ)]
  have hhalf : ∀ w : ℂ, (1 / 2 : ℝ) * w.re = ((1 / 2 : ℂ) * w).re := fun w ↦ by
    simp [Complex.mul_re]
  repeat rw [← Complex.add_re]
  rw [hhalf, ← Complex.neg_re, ← Complex.sub_re]
  congr 1; ring

/-! ### Section 6.1.1: Train of Stokes Waves up to 2nd Order (`sub:nls_stokes`) -/

/-- Repaired 2nd-order Stokes superharmonic kinematic CEEE forcing (`eqs:mnAB_22stokes`a repaired,
L1919): `N_A^{(22)} = (1 - tanh(k₀ h) tanh(2 k₀ h)) k₀² A₁ B_{s,1}`, including the
`+(1/2) k₀² A₁ B_{s,1}` contribution omitted in literal L1919. -/
noncomputable def stokesNA22 (k₀ h : ℝ) (A₁ Bs₁ : ℂ) : ℂ :=
  ((1 - Real.tanh (k₀ * h) * Real.tanh (2 * k₀ * h)) * k₀ ^ 2 : ℝ) * A₁ * Bs₁

theorem stokesNA22_eq (k₀ h : ℝ) (A₁ Bs₁ : ℂ) :
    stokesNA22 k₀ h A₁ Bs₁ =
      (((1 - Real.tanh (k₀ * h) * Real.tanh (2 * k₀ * h)) * k₀ ^ 2 : ℝ) : ℂ) * A₁ * Bs₁ := by
  rfl

/-- 2nd-order Stokes superharmonic dynamic CEEE forcing (`eqs:mnAB_22stokes`b, L1924):
`N_B^{(22)} = (1/4) k₀² (1 + tanh²(k₀ h)) B_{s,1}²`. -/
noncomputable def stokesNB22 (k₀ h : ℝ) (Bs₁ : ℂ) : ℂ :=
  ((1 / 4 : ℝ) * k₀ ^ 2 * (1 + Real.tanh (k₀ * h) ^ 2) : ℝ) * Bs₁ ^ 2

theorem stokesNB22_eq (k₀ h : ℝ) (Bs₁ : ℂ) :
    stokesNB22 k₀ h Bs₁ =
      (((1 / 4 : ℝ) * k₀ ^ 2 * (1 + Real.tanh (k₀ * h) ^ 2) : ℝ) : ℂ) * Bs₁ ^ 2 := by
  rfl

/-- Traditional 2nd-order Stokes potential envelope `B'_{22} = B_{s,2} - (1/2) k₀ tanh(k₀ h)
A₁ B_{s,1}` (`stokes:AB_ABprime`c, L1968). -/
noncomputable def stokesBp22 (k₀ h : ℝ) (A₁ Bs₁ Bs₂ : ℂ) : ℂ :=
  Bs₂ - ((1 / 2 : ℝ) * k₀ * Real.tanh (k₀ * h) : ℝ) * A₁ * Bs₁

theorem stokesBp22_eq (k₀ h : ℝ) (A₁ Bs₁ Bs₂ : ℂ) :
    stokesBp22 k₀ h A₁ Bs₁ Bs₂ =
      Bs₂ - (((1 / 2 : ℝ) * k₀ * Real.tanh (k₀ * h) : ℝ) : ℂ) * A₁ * Bs₁ := by
  rfl

/-- Classical 2nd-order Stokes surface elevation amplitude
`A₂ = (k₀ A₁² / 4) (3 - tanh²(k₀ h)) / tanh³(k₀ h)` (Fenton 1985 / Stokes 1847). -/
noncomputable def stokesA2 (k₀ h : ℝ) (A₁ : ℂ) : ℂ :=
  ((k₀ / 4 : ℝ) * (3 - Real.tanh (k₀ * h) ^ 2) / Real.tanh (k₀ * h) ^ 3 : ℝ) * A₁ ^ 2

theorem stokesA2_eq (k₀ h : ℝ) (A₁ : ℂ) :
    stokesA2 k₀ h A₁ =
      (((k₀ / 4 : ℝ) * (3 - Real.tanh (k₀ * h) ^ 2) / Real.tanh (k₀ * h) ^ 3 : ℝ) : ℂ) *
        A₁ ^ 2 := by
  rfl

/-- Classical 2nd-order Stokes free-surface potential envelope
`B_{s,2} = -i (g k₀ / (8 ω₀)) (3 + tanh⁴(k₀ h)) / tanh³(k₀ h) A₁²` (`bvps:eps0sq` repaired). -/
noncomputable def stokesBs2 (g k₀ h ω₀ : ℝ) (A₁ : ℂ) : ℂ :=
  -Complex.I * ((g * k₀ / (8 * ω₀) : ℝ) *
    (3 + Real.tanh (k₀ * h) ^ 4) / Real.tanh (k₀ * h) ^ 3 : ℝ) * A₁ ^ 2

theorem stokesBs2_eq (g k₀ h ω₀ : ℝ) (A₁ : ℂ) :
    stokesBs2 g k₀ h ω₀ A₁ =
      -Complex.I * (((g * k₀ / (8 * ω₀) : ℝ) *
        (3 + Real.tanh (k₀ * h) ^ 4) / Real.tanh (k₀ * h) ^ 3 : ℝ) : ℂ) * A₁ ^ 2 := by
  rfl

/-- **1st-order monochromatic Stokes dispersion consistency** (`O(ε₀)`, L1948–1949 repaired):
the linear monochromatic CEEE system `-i ω₀ A₁ - k₀ tanh(k₀ h) B_{s,1} = 0` and
`-i ω₀ B_{s,1} + g A₁ = 0` admits a nontrivial solution `(A₁, B_{s,1}) ≠ (0, 0)` iff
`ω₀² = g k₀ tanh(k₀ h)`. -/
theorem stokes_linear_dispersion_iff {g k₀ h ω₀ : ℝ} (hω : ω₀ ≠ 0) :
    (∃ A₁ Bs₁ : ℂ, (A₁ ≠ 0 ∨ Bs₁ ≠ 0) ∧
      -Complex.I * (ω₀ : ℂ) * A₁ - (k₀ : ℂ) * (Real.tanh (k₀ * h) : ℂ) * Bs₁ = 0 ∧
      -Complex.I * (ω₀ : ℂ) * Bs₁ + (g : ℂ) * A₁ = 0) ↔
    ω₀ ^ 2 = g * k₀ * Real.tanh (k₀ * h) := by
  generalize Real.tanh (k₀ * h) = T₁
  have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  constructor
  · rintro ⟨A₁, Bs₁, hne, h1, h2⟩
    have hBs : Bs₁ = -Complex.I * ((g : ℂ) / (ω₀ : ℂ)) * A₁ := by
      have h' : Complex.I * (ω₀ : ℂ) * Bs₁ = (g : ℂ) * A₁ := by linear_combination -h2
      field_simp [hωc]
      calc Bs₁ * (ω₀ : ℂ) = -Complex.I * (Complex.I * (ω₀ : ℂ) * Bs₁) := by
            linear_combination (ω₀ : ℂ) * Bs₁ * Complex.I_sq
        _ = -Complex.I * ((g : ℂ) * A₁) := by rw [h']
        _ = -(Complex.I * (g : ℂ) * A₁) := by ring
    have hA_ne : A₁ ≠ 0 := by
      intro hA0
      rw [hA0, mul_zero] at hBs
      rcases hne with h | h <;> exact h (by assumption)
    rw [hBs] at h1
    have hcoeff : (-Complex.I * (ω₀ : ℂ) +
        Complex.I * (k₀ : ℂ) * (T₁ : ℂ) * ((g : ℂ) / (ω₀ : ℂ))) = 0 :=
      (mul_eq_zero.mp (by linear_combination h1 :
        ((-Complex.I * (ω₀ : ℂ) +
          Complex.I * (k₀ : ℂ) * (T₁ : ℂ) * ((g : ℂ) / (ω₀ : ℂ)))) * A₁ = 0)).resolve_right
        hA_ne
    have hdiv : ((ω₀ - k₀ * T₁ * (g / ω₀) : ℝ) : ℂ) = 0 := by
      push_cast
      calc (ω₀ : ℂ) - (k₀ : ℂ) * (T₁ : ℂ) * ((g : ℂ) / (ω₀ : ℂ))
          = Complex.I * (-Complex.I * (ω₀ : ℂ) +
              Complex.I * (k₀ : ℂ) * (T₁ : ℂ) * ((g : ℂ) / (ω₀ : ℂ))) +
              ((ω₀ : ℂ) - (k₀ : ℂ) * (T₁ : ℂ) * ((g : ℂ) / (ω₀ : ℂ))) *
                (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [hcoeff, Complex.I_sq]; ring
    have hreal : ω₀ - k₀ * T₁ * (g / ω₀) = 0 := Complex.ofReal_eq_zero.mp hdiv
    field_simp [hω] at hreal; linarith
  · intro hdisp
    refine ⟨1, -Complex.I * ((g : ℂ) / (ω₀ : ℂ)), Or.inl one_ne_zero, ?_, ?_⟩
    · have hdispc : (ω₀ : ℂ) ^ 2 = (g : ℂ) * (k₀ : ℂ) * (T₁ : ℂ) := by exact_mod_cast hdisp
      field_simp [hωc]; linear_combination -Complex.I * hdispc
    · field_simp [hωc]; linear_combination (g : ℂ) * Complex.I_sq

/-- **Erratum L1949 disproof**: the literal L1949 equation writes `-i ω₀ B_{s,1} - g A₁ = 0`
(with `- g A₁` instead of `+ g A₁`), which forces `A₁ = 0 ∧ B_{s,1} = 0` for `g, k₀, h > 0`. -/
theorem erratum_stokes_linear_L1949_false {g k₀ h ω₀ : ℝ}
    (hg : 0 < g) (hk₀ : 0 < k₀) (hh : 0 < h) (A₁ Bs₁ : ℂ)
    (h1 : -Complex.I * (ω₀ : ℂ) * A₁ - (k₀ : ℂ) * (Real.tanh (k₀ * h) : ℂ) * Bs₁ = 0)
    (h2_lit : -Complex.I * (ω₀ : ℂ) * Bs₁ - (g : ℂ) * A₁ = 0) :
    A₁ = 0 ∧ Bs₁ = 0 := by
  have htanh : 0 < Real.tanh (k₀ * h) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hk₀ hh)) (Real.cosh_pos _)
  generalize Real.tanh (k₀ * h) = T₁ at h1 htanh
  have hkt : 0 < k₀ * T₁ := mul_pos hk₀ htanh
  have hsum_sq_c : ((ω₀ ^ 2 + g * (k₀ * T₁) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hA : ((ω₀ ^ 2 + g * (k₀ * T₁) : ℝ) : ℂ) * A₁ = 0 := by
    push_cast
    calc ((ω₀ : ℂ) ^ 2 + (g : ℂ) * ((k₀ : ℂ) * (T₁ : ℂ))) * A₁
        = Complex.I * (ω₀ : ℂ) * (-Complex.I * (ω₀ : ℂ) * A₁ - (k₀ : ℂ) * (T₁ : ℂ) * Bs₁) -
            (k₀ : ℂ) * (T₁ : ℂ) * (-Complex.I * (ω₀ : ℂ) * Bs₁ - (g : ℂ) * A₁) +
            (ω₀ : ℂ) ^ 2 * A₁ * (Complex.I ^ 2 + 1) := by ring
      _ = 0 := by rw [h1, h2_lit, Complex.I_sq]; ring
  have hA0 : A₁ = 0 := (mul_eq_zero.mp hA).resolve_left hsum_sq_c
  rw [hA0, mul_zero, zero_sub, neg_eq_zero] at h1
  have hkt_c : (k₀ : ℂ) * (T₁ : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk₀.ne') (Complex.ofReal_ne_zero.mpr htanh.ne')
  exact ⟨hA0, (mul_eq_zero.mp (by linear_combination h1 :
    (k₀ : ℂ) * (T₁ : ℂ) * Bs₁ = 0)).resolve_left hkt_c⟩

/-- **Derivation of `N_A^{(22)}` and `N_B^{(22)}` from the CEEE formulas** (`sub:nls_stokes`,
L1908–1925). -/
theorem stokes_NA22_NB22_from_ceee (k₀ h : ℝ) (A₁ Bs₁ : ℂ) :
    let dzB1 : ℂ := (k₀ * Real.tanh (k₀ * h) : ℝ) * Bs₁
    let dzzB1 : ℂ := (k₀ ^ 2 : ℝ) * Bs₁
    let B22_0 : ℂ := -(1 / 2 : ℂ) * A₁ * dzB1
    let dzB22 : ℂ := (2 * k₀ * Real.tanh (2 * k₀ * h) : ℝ) * B22_0
    let Wbar22 : ℂ := dzB22 + (1 / 2 : ℂ) * A₁ * dzzB1
    let dxPlusIkA : ℂ := Complex.I * (k₀ : ℂ) * A₁
    let dxPlusIkBs : ℂ := Complex.I * (k₀ : ℂ) * Bs₁
    Wbar22 - (1 / 2 : ℂ) * dxPlusIkBs * dxPlusIkA = stokesNA22 k₀ h A₁ Bs₁ ∧
    -(1 / 4 : ℂ) * (dxPlusIkBs ^ 2 - dzB1 ^ 2) = stokesNB22 k₀ h Bs₁ := by
  intro dzB1 dzzB1 B22_0 dzB22 Wbar22 dxPlusIkA dxPlusIkBs
  dsimp only [Wbar22, dzB22, B22_0, dzB1, dzzB1, dxPlusIkBs, dxPlusIkA]
  rw [stokesNA22_eq, stokesNB22_eq]
  generalize Real.tanh (k₀ * h) = T₁; generalize Real.tanh (2 * k₀ * h) = T₂
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  exact ⟨by linear_combination -(1 / 2 : ℂ) * (k₀ : ℂ) ^ 2 * A₁ * Bs₁ * hI2,
    by linear_combination -(1 / 4 : ℂ) * (k₀ : ℂ) ^ 2 * Bs₁ ^ 2 * hI2⟩

/-- **Erratum L1919 (`eqs:mnAB_22stokes`a) disproof**: literal L1919 prints
`N_A^{(22)} = (1/2)(1 - 2 tanh(k₀ h) tanh(2 k₀ h)) k₀² A₁ B_{s,1}`, omitting the
`+(1/2) k₀² A₁ B_{s,1}` horizontal-gradient product term. -/
theorem erratum_stokes_NA22_L1919_false :
    let k₀ : ℝ := 1
    let h : ℝ := 1
    let A₁ : ℂ := 1
    let Bs₁ : ℂ := 1
    let literal_L1919 : ℂ :=
      ((1 / 2 : ℝ) * (1 - 2 * Real.tanh (k₀ * h) * Real.tanh (2 * k₀ * h)) * k₀ ^ 2 : ℝ) *
        A₁ * Bs₁
    literal_L1919 ≠ stokesNA22 k₀ h A₁ Bs₁ := by
  intro k₀ h A₁ Bs₁ literal_L1919 heq
  have hre := congrArg Complex.re heq
  dsimp [literal_L1919] at hre
  rw [stokesNA22_eq] at hre
  simp only [k₀, h, A₁, Bs₁, one_pow, mul_one, Complex.ofReal_re] at hre
  linarith

/-- **Erratum L1959 (`bvps:eps0sq`b) disproof**: literal L1959 writes
`2 i ω₀ B_{s,2} Ξ + g A₂ Ξ = -N_B^{(22)} Ξ` instead of
`-2 i ω₀ B_{s,2} Ξ + g A₂ Ξ = N_B^{(22)} Ξ`. -/
theorem erratum_stokes_dyn_L1959_false :
    ∀ ω₀ g : ℝ, ∀ A₂ Bs₂ NB22 : ℂ,
      ω₀ = 1 → g = 1 → A₂ = 1 → Bs₂ = 1 → NB22 = 1 - 2 * Complex.I →
      -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ = NB22 ∧
        2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ ≠ -NB22 := by
  rintro ω₀ g A₂ Bs₂ NB22 rfl rfl rfl rfl rfl
  constructor
  · norm_num; ring
  · intro h
    have hre := congrArg Complex.re h
    simp at hre
    norm_num at hre

/-- **Equivalence between 2nd-order Stokes CEEEs (`bvps:eps0sq` repaired) and traditional
perturbation equations (`eq:ABp_22` repaired)** (`stokes:AB_ABprime`, L1955–1974). -/
theorem stokes_second_order_ceee_iff_trad {g k₀ h ω₀ : ℝ} (hω : ω₀ ≠ 0)
    (A₁ Bs₁ A₂ Bs₂ : ℂ)
    (hlin : -Complex.I * (ω₀ : ℂ) * A₁ - (k₀ : ℂ) * (Real.tanh (k₀ * h) : ℂ) * Bs₁ = 0) :
    let Bp22 := stokesBp22 k₀ h A₁ Bs₁ Bs₂
    let dzBp22 := (2 * k₀ * Real.tanh (2 * k₀ * h) : ℝ) * Bp22
    let dzBp11 := (k₀ * Real.tanh (k₀ * h) : ℝ) * Bs₁
    let dzzBp11 := (k₀ ^ 2 : ℝ) * Bs₁
    let gAp11 : Fin 2 → ℂ := ![Complex.I * (k₀ : ℂ) * A₁, 0]
    let gBp11 : Fin 2 → ℂ := ![Complex.I * (k₀ : ℂ) * Bs₁, 0]
    (A₂ - (Complex.I * ((k₀ * Real.tanh (2 * k₀ * h) / ω₀ : ℝ) : ℂ)) * Bs₂ =
        (Complex.I / (2 * ω₀) : ℂ) * stokesNA22 k₀ h A₁ Bs₁ ∧
      -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ = stokesNB22 k₀ h Bs₁) ↔
    (-2 * Complex.I * (ω₀ : ℂ) * A₂ - dzBp22 =
        (1 / 2 : ℂ) * A₁ * dzzBp11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11 ∧
      -2 * Complex.I * (ω₀ : ℂ) * Bp22 + (g : ℂ) * A₂ =
        -(1 / 2 : ℂ) * A₁ * (-Complex.I * (ω₀ : ℂ) * dzBp11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzBp11 ^ 2)) := by
  intro Bp22 dzBp22 dzBp11 dzzBp11 gAp11 gBp11
  have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hkin_iff :
      (A₂ - (Complex.I * ((k₀ * Real.tanh (2 * k₀ * h) / ω₀ : ℝ) : ℂ)) * Bs₂ =
        (Complex.I / (2 * ω₀) : ℂ) * stokesNA22 k₀ h A₁ Bs₁) ↔
      (-2 * Complex.I * (ω₀ : ℂ) * A₂ - dzBp22 =
        (1 / 2 : ℂ) * A₁ * dzzBp11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11) := by
    have hdiff :
        (-2 * Complex.I * (ω₀ : ℂ) * A₂ - dzBp22) -
          ((1 / 2 : ℂ) * A₁ * dzzBp11 - (1 / 2 : ℂ) * cdot2 gAp11 gBp11) =
        (-2 * Complex.I * (ω₀ : ℂ)) *
          ((A₂ - (Complex.I * ((k₀ * Real.tanh (2 * k₀ * h) / ω₀ : ℝ) : ℂ)) * Bs₂) -
            (Complex.I / (2 * ω₀) : ℂ) * stokesNA22 k₀ h A₁ Bs₁) := by
      dsimp only [dzBp22, Bp22, dzzBp11, gAp11, gBp11]
      rw [stokesBp22_eq, stokesNA22_eq, cdot2_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      generalize Real.tanh (k₀ * h) = T₁; generalize Real.tanh (2 * k₀ * h) = T₂
      push_cast; field_simp [hωc]
      linear_combination
        -(4 * (k₀ : ℂ) * (T₂ : ℂ) * Bs₂ - 2 * (k₀ : ℂ) ^ 2 * (T₁ : ℂ) * (T₂ : ℂ) * A₁ * Bs₁ +
          (k₀ : ℂ) ^ 2 * A₁ * Bs₁) * hI2
    have hcoeff_ne : (-2 * Complex.I * (ω₀ : ℂ)) ≠ 0 := by simp [Complex.I_ne_zero, hωc]
    rw [← sub_eq_zero, ← sub_eq_zero (a := -2 * Complex.I * (ω₀ : ℂ) * A₂ - dzBp22),
      hdiff, mul_eq_zero, or_iff_right hcoeff_ne, eq_comm]
  have hdyn_eq :
      (-2 * Complex.I * (ω₀ : ℂ) * Bp22 + (g : ℂ) * A₂) -
        (-(1 / 2 : ℂ) * A₁ * (-Complex.I * (ω₀ : ℂ) * dzBp11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzBp11 ^ 2)) =
      (-2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂) - stokesNB22 k₀ h Bs₁ := by
    dsimp only [Bp22, dzBp11, gBp11]
    rw [stokesBp22_eq, stokesNB22_eq, cdot2_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    generalize Real.tanh (k₀ * h) = T₁ at hlin ⊢
    have hlin' : -Complex.I * (ω₀ : ℂ) * A₁ = (k₀ : ℂ) * (T₁ : ℂ) * Bs₁ := by
      linear_combination hlin
    push_cast
    calc -2 * Complex.I * (ω₀ : ℂ) *
            (Bs₂ - (1 / 2 : ℂ) * (k₀ : ℂ) * (T₁ : ℂ) * A₁ * Bs₁) + (g : ℂ) * A₂ -
          (-(1 / 2 : ℂ) * A₁ * (-Complex.I * (ω₀ : ℂ) * ((k₀ : ℂ) * (T₁ : ℂ) * Bs₁)) -
            (1 / 4 : ℂ) * ((Complex.I * (k₀ : ℂ) * Bs₁) * (Complex.I * (k₀ : ℂ) * Bs₁) +
              ((k₀ : ℂ) * (T₁ : ℂ) * Bs₁) ^ 2))
        = -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ -
            (1 / 2 : ℂ) * (k₀ : ℂ) * (T₁ : ℂ) * (-Complex.I * (ω₀ : ℂ) * A₁) * Bs₁ +
            (1 / 4 : ℂ) * (Complex.I ^ 2 + (T₁ : ℂ) ^ 2) * (k₀ : ℂ) ^ 2 * Bs₁ ^ 2 := by ring
      _ = -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ -
            (1 / 2 : ℂ) * (k₀ : ℂ) * (T₁ : ℂ) * ((k₀ : ℂ) * (T₁ : ℂ) * Bs₁) * Bs₁ +
            (1 / 4 : ℂ) * (-1 + (T₁ : ℂ) ^ 2) * (k₀ : ℂ) ^ 2 * Bs₁ ^ 2 := by rw [hlin', hI2]
      _ = -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ -
            (1 / 4 : ℂ) * (k₀ : ℂ) ^ 2 * (1 + (T₁ : ℂ) ^ 2) * Bs₁ ^ 2 := by ring
  have hdyn_iff :
      (-2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ = stokesNB22 k₀ h Bs₁) ↔
      (-2 * Complex.I * (ω₀ : ℂ) * Bp22 + (g : ℂ) * A₂ =
        -(1 / 2 : ℂ) * A₁ * (-Complex.I * (ω₀ : ℂ) * dzBp11) -
          (1 / 4 : ℂ) * (cdot2 gBp11 gBp11 + dzBp11 ^ 2)) := by
    rw [← sub_eq_zero, ← hdyn_eq, sub_eq_zero, eq_comm]
  exact and_congr hkin_iff hdyn_iff

private lemma tanh_two_mul_eq (x : ℝ) :
    Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul, Real.cosh_two_mul]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h1 : Real.cosh x ^ 2 + Real.sinh x ^ 2 ≠ 0 := by positivity
  field_simp

/-- **Closed-form classical 2nd-order Stokes wave solution** (Fenton 1985 / Stokes 1847):
under `ω₀² = g k₀ tanh(k₀ h)` and `-i ω₀ A₁ - k₀ tanh(k₀ h) B_{s,1} = 0`, `A₂ = stokesA2 k₀ h A₁`
and `B_{s,2} = stokesBs2 g k₀ h ω₀ A₁` solve the repaired 2nd-order Stokes CEEEs (`bvps:eps0sq`). -/
theorem stokes_second_order_solution {g k₀ h ω₀ : ℝ}
    (hk₀ : k₀ ≠ 0) (hω : ω₀ ≠ 0) (htanh : Real.tanh (k₀ * h) ≠ 0)
    (hdisp : ω₀ ^ 2 = g * k₀ * Real.tanh (k₀ * h))
    (A₁ Bs₁ : ℂ)
    (hlin : -Complex.I * (ω₀ : ℂ) * A₁ - (k₀ : ℂ) * (Real.tanh (k₀ * h) : ℂ) * Bs₁ = 0) :
    let A₂ := stokesA2 k₀ h A₁
    let Bs₂ := stokesBs2 g k₀ h ω₀ A₁
    A₂ - (Complex.I * ((k₀ * Real.tanh (2 * k₀ * h) / ω₀ : ℝ) : ℂ)) * Bs₂ =
        (Complex.I / (2 * ω₀) : ℂ) * stokesNA22 k₀ h A₁ Bs₁ ∧
      -2 * Complex.I * (ω₀ : ℂ) * Bs₂ + (g : ℂ) * A₂ = stokesNB22 k₀ h Bs₁ := by
  intro A₂ Bs₂
  have hT2 : Real.tanh (2 * k₀ * h) =
      2 * Real.tanh (k₀ * h) / (1 + Real.tanh (k₀ * h) ^ 2) := by
    rw [mul_assoc]; exact tanh_two_mul_eq (k₀ * h)
  dsimp only [A₂, Bs₂]
  rw [stokesA2_eq, stokesBs2_eq, stokesNA22_eq, stokesNB22_eq, hT2]
  generalize Real.tanh (k₀ * h) = T₁ at htanh hdisp hlin ⊢
  have hk₀c : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
  have hωc : (ω₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hTc : (T₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htanh
  have hg : g ≠ 0 := fun hg0 ↦ hω (sq_eq_zero_iff.mp (by simpa [hg0] using hdisp))
  have hgc : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  have h1Tc : (1 : ℂ) + (T₁ : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + T₁ ^ 2).ne'
  have hdispc : (ω₀ : ℂ) ^ 2 = (g : ℂ) * (k₀ : ℂ) * (T₁ : ℂ) := by exact_mod_cast hdisp
  have hBs : Bs₁ = -Complex.I * ((ω₀ : ℂ) / ((k₀ : ℂ) * (T₁ : ℂ))) * A₁ := by
    field_simp [hk₀c, hTc]; linear_combination -hlin
  rw [hBs]; push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · have hlhs :
        ((k₀ : ℂ) / 4 * (3 - (T₁ : ℂ) ^ 2) / (T₁ : ℂ) ^ 3 * A₁ ^ 2 -
          Complex.I * ((k₀ : ℂ) * (2 * (T₁ : ℂ) / (1 + (T₁ : ℂ) ^ 2)) / (ω₀ : ℂ)) *
            (-Complex.I * ((g : ℂ) * (k₀ : ℂ) / (8 * (ω₀ : ℂ)) *
              (3 + (T₁ : ℂ) ^ 4) / (T₁ : ℂ) ^ 3) * A₁ ^ 2)) =
        (k₀ : ℂ) / 2 * (1 - (T₁ : ℂ) ^ 2) / ((T₁ : ℂ) * (1 + (T₁ : ℂ) ^ 2)) * A₁ ^ 2 := by
      field_simp [hωc, hk₀c, hgc, hTc, h1Tc]; rw [hdispc, hI2]; ring
    have hrhs :
        Complex.I / (2 * (ω₀ : ℂ)) *
          ((1 - (T₁ : ℂ) * (2 * (T₁ : ℂ) / (1 + (T₁ : ℂ) ^ 2))) * (k₀ : ℂ) ^ 2 * A₁ *
            (-Complex.I * ((ω₀ : ℂ) / ((k₀ : ℂ) * (T₁ : ℂ))) * A₁)) =
        (k₀ : ℂ) / 2 * (1 - (T₁ : ℂ) ^ 2) / ((T₁ : ℂ) * (1 + (T₁ : ℂ) ^ 2)) * A₁ ^ 2 := by
      field_simp [hωc, hk₀c, hTc, h1Tc]; rw [hI2]; ring
    exact hlhs.trans hrhs.symm
  · have hlhs :
        -2 * Complex.I * (ω₀ : ℂ) *
            (-Complex.I * ((g : ℂ) * (k₀ : ℂ) / (8 * (ω₀ : ℂ)) *
              (3 + (T₁ : ℂ) ^ 4) / (T₁ : ℂ) ^ 3) * A₁ ^ 2) +
          (g : ℂ) * ((k₀ : ℂ) / 4 * (3 - (T₁ : ℂ) ^ 2) / (T₁ : ℂ) ^ 3 * A₁ ^ 2) =
        -((g : ℂ) * (k₀ : ℂ) / 4) * (1 + (T₁ : ℂ) ^ 2) / (T₁ : ℂ) * A₁ ^ 2 := by
      field_simp [hωc, hTc]; rw [hI2]; ring
    have hrhs :
        1 / 4 * (k₀ : ℂ) ^ 2 * (1 + (T₁ : ℂ) ^ 2) *
          (-Complex.I * ((ω₀ : ℂ) / ((k₀ : ℂ) * (T₁ : ℂ))) * A₁) ^ 2 =
        -((g : ℂ) * (k₀ : ℂ) / 4) * (1 + (T₁ : ℂ) ^ 2) / (T₁ : ℂ) * A₁ ^ 2 := by
      field_simp [hk₀c, hTc]; rw [hI2, hdispc]; ring
    exact hlhs.trans hrhs.symm

end
end Papers.arxiv_2303_09276
