module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08522.Characteristics

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 3: Lower-Layer Solution and Flat-Surface Corollary

Formalization of Section 3 Theorem 3.1 (lines 147–244 of
`3D_wave_8_Aug-2023.tex`) and Remark 3.2 (Chu–Yang single-layer
flat-surface corollary, lines 246–248) of `arXiv:2307.08522v2`: quadratic-in-$(x, y, z)$ pressure
integration for zonal flows $u = (a(t), 0, 0)$, deduction of the zonal speed
$a(t) = -\Omega^2/\beta$ from bounded $y$-variation of the surface or interior pressure, the
complete lower-layer velocity and hydrostatic-rotational pressure formula, and flatness of a
constant-pressure single-layer free surface.

## Main declarations

* `Papers.«arxiv-2307.08522».zonalFlow_pressure_quadratic`
* `Papers.«arxiv-2307.08522».zonalFlow_pressure_quadratic_on_layerClosure`
* `Papers.«arxiv-2307.08522».zonalFlow_speed_of_bounded_surface_pressure_yDeriv`
* `Papers.«arxiv-2307.08522».zonalFlow_speed_of_bounded_interior_pressure_yDeriv`
* `Papers.«arxiv-2307.08522».theorem1_lowerLayer_solution`
* `Papers.«arxiv-2307.08522».theorem1_lowerLayer_solution_of_interior_pressure_bdd`
* `Papers.«arxiv-2307.08522».remark32_singleLayer_flat_surface`

## Source correspondence

* Section 3, proof of Theorem 3.1 (lines 214–225 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».zonalFlow_pressure_quadratic`,
  `Papers.«arxiv-2307.08522».zonalFlow_pressure_quadratic_on_layerClosure`.
* Section 3, proof of Theorem 3.1 (lines 226–238 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».zonalFlow_speed_of_bounded_surface_pressure_yDeriv`,
  `Papers.«arxiv-2307.08522».zonalFlow_speed_of_bounded_interior_pressure_yDeriv`.
* Section 3, Theorem 3.1 and Eq. (3.5) (lines 147–156 and 239–243 of
  `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».theorem1_lowerLayer_solution`,
  `Papers.«arxiv-2307.08522».theorem1_lowerLayer_solution_of_interior_pressure_bdd`.
* Section 3, Remark 3.2 (lines 246–248 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».remark32_singleLayer_flat_surface`.

## Formalization notes

* In Section 3 (`arXiv:2307.08522v2`, lines 150, 154, 225, 228, 238, and Eq. (3.5)), the
  displayed formulas write $u_1 = -\Omega^2/\beta$ alongside $+\frac{\Omega^2}{2} y^2$ in $P_1$,
  $a(t) = \Omega^2/\beta$, and $P_1 = \rho_1 (k z + c_1(t))$ with $+k$ instead of $-k$.
  With the corrected modified pressure `modifiedPressure`, $a(t) = -\Omega^2/\beta$ yields
  $P_1(p, t) = \rho_1 (-k z + c_1(t))$, which is proved in `theorem1_lowerLayer_solution` (and the
  literal $+k$ sign is disproved in `Errata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Topology

/-! ### Private directional-derivative and growth-bound helpers -/

private lemma fderiv_eq_zero_of_basis {f : Vec3 → ℝ} {p : Vec3}
    (h0 : fderiv ℝ f p (single 0 1) = 0) (h1 : fderiv ℝ f p (single 1 1) = 0)
    (h2 : fderiv ℝ f p (single 2 1) = 0) : fderiv ℝ f p = 0 := by
  ext v
  have hv : v = v 0 • single (0 : Fin 3) 1 + v 1 • single (1 : Fin 3) 1 +
      v 2 • single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]; simp

private lemma quadPotential_contDiff (ρ α₀ α₁ α₂ : ℝ) :
    ContDiff ℝ ⊤ (fun q : Vec3 ↦ ρ * (α₀ * q 0 + α₁ * (q 1) ^ 2 + α₂ * q 2)) := by
  have hp0 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 0) := (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 1) := (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 2) := (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul
    (((contDiff_const.mul hp0).add (contDiff_const.mul (hp1.pow 2))).add
      (contDiff_const.mul hp2))

private lemma quadPotential_fderiv_single (ρ α₀ α₁ α₂ : ℝ) (p : Vec3) (i : Fin 3) :
    fderiv ℝ (fun q : Vec3 ↦ ρ * (α₀ * q 0 + α₁ * (q 1) ^ 2 + α₂ * q 2)) p (single i 1) =
      if i = 0 then ρ * α₀ else if i = 1 then 2 * ρ * α₁ * p 1 else ρ * α₂ := by
  have hp0 : HasFDerivAt (fun q : Vec3 ↦ q 0) (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Vec3 ↦ q 1) (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun q : Vec3 ↦ α₁ * (q 1 * q 1))
      (α₁ • (p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ))) p :=
    (hp1.mul hp1).const_mul α₁
  have hd : HasFDerivAt (fun q : Vec3 ↦ ρ * (α₀ * q 0 + α₁ * (q 1 * q 1) + α₂ * q 2))
      (ρ • ((α₀ • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        α₁ • (p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
          p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ))) +
        α₂ • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ))) p :=
    (((hp0.const_mul α₀).add hsq).add (hp2.const_mul α₂)).const_mul ρ
  have hfn : (fun q : Vec3 ↦ ρ * (α₀ * q 0 + α₁ * (q 1) ^ 2 + α₂ * q 2)) =
      fun q : Vec3 ↦ ρ * (α₀ * q 0 + α₁ * (q 1 * q 1) + α₂ * q 2) := by
    ext q; ring
  rw [hfn, hd.fderiv]
  fin_cases i <;> simp
  ring

private lemma eq_zero_of_linear_plus_bounded {A C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ y : ℝ, |A * y| < C) : A = 0 := by
  by_contra hA
  have hA_pos : 0 < |A| := abs_pos.mpr hA
  have hy_pos : 0 < (C + 1) / |A| := div_pos (by linarith) hA_pos
  have h := hbdd ((C + 1) / |A|)
  rw [abs_mul, abs_of_pos hy_pos, mul_div_cancel₀ _ hA_pos.ne'] at h
  linarith

private lemma zonal_speed_eq_of_coeff_zero {Ω β ρ a : ℝ} (hβ : β ≠ 0) (hρ : 0 < ρ)
    (hcoeff : -ρ * (Ω ^ 2 + β * a) = 0) : a = -(Ω ^ 2 / β) := by
  have hsum : Ω ^ 2 + β * a = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_left (neg_ne_zero.mpr hρ.ne')
  field_simp [hβ]
  linarith

/-! ### 1. Quadratic-in-$(x, y, z)$ pressure integration for zonal flows -/

section PressureIntegration

/-- Quadratic-in-$(x, y, z)$ pressure integration for a zonal velocity field
$u(p, t) = (a(t), 0, 0)$ solving the $\beta$-plane Euler equations on open connected spatial
slices `D t` (`arXiv:2307.08522v2`, Section 3, lines 214–225): integrating
$\nabla \widetilde{P} = \rho (-a'(t), -\beta y a(t), 2\Omega a(t))$ on each connected slice `D t`
and undoing the modified pressure transformation yields
$$P(p, t) = \rho \left(-a'(t) p_0 - \left(\frac{\Omega^2}{2} + \frac{\beta}{2} a(t)\right) p_1^2
  + \left(2\Omega a(t) + \Omega^2 R - g\right) p_2 + c(t)\right).$$ -/
theorem zonalFlow_pressure_quadratic {Ω β R g ρ : ℝ} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} {a : ℝ → ℝ}
    (hEuler : IsBetaPlaneEulerOn Ω β R g ρ I D vel P)
    (hconn : ∀ t ∈ I, IsConnected (D t))
    (ha : ∀ t ∈ I, DifferentiableAt ℝ a t)
    (hvel : ∀ t ∈ I, ∀ p ∈ D t, vel p t = spatialPos (a t) 0 0) :
    ∃ c : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ D t,
      P p t = ρ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c t) := by
  classical
  have hρ : 0 < ρ := hEuler.1
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hTr : IsTransformedBetaPlaneEulerOn Ω β ρ I D vel (modifiedPressure Ω R g ρ P) :=
    (isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn hρ).mp hEuler
  rw [isTransformedBetaPlaneEulerOn_iff_coords] at hTr
  obtain ⟨_, hOpenST, _, hspace, hmom⟩ := hTr
  let Φ : ℝ → Vec3 → ℝ := fun t q ↦
    ρ * (-deriv a t * q 0 + (-(β / 2 * a t)) * (q 1) ^ 2 + (2 * Ω * a t) * q 2)
  have hPtilde_eq : ∀ t (ht : t ∈ I), ∀ p ∈ D t,
      modifiedPressure Ω R g ρ P p t - Φ t p =
        modifiedPressure Ω R g ρ P ((hconn t ht).nonempty.some) t -
          Φ t ((hconn t ht).nonempty.some) := by
    intro t ht p hp
    obtain ⟨hopen, _, hPt_cd⟩ := hspace t ht
    have hdiff_on : DifferentiableOn ℝ (fun q ↦ modifiedPressure Ω R g ρ P q t - Φ t q) (D t) :=
      (hPt_cd.differentiableOn (by norm_num)).sub
        ((quadPotential_contDiff ρ (-deriv a t) (-(β / 2 * a t)) (2 * Ω * a t)).differentiable
          (by simp)).differentiableOn
    have hfderiv_zero : ∀ q ∈ D t,
        fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t - Φ t r) q = 0 := by
      intro q hq
      have hq_nhds : D t ∈ 𝓝 q := hopen.mem_nhds hq
      have hPt_diff : DifferentiableAt ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t) q :=
        (hPt_cd.contDiffAt hq_nhds).differentiableAt (by norm_num)
      have hΦ_diff : DifferentiableAt ℝ (Φ t) q :=
        ((quadPotential_contDiff ρ (-deriv a t) (-(β / 2 * a t)) (2 * Ω * a t)).differentiable
          (by simp)) q
      have hu0_ev : (fun r ↦ vel r t 0) =ᶠ[𝓝 q] fun _ ↦ a t := by
        filter_upwards [hq_nhds] with r hr
        rw [hvel t ht r hr, spatialPos_apply_zero]
      have hu1_ev : (fun r ↦ vel r t 1) =ᶠ[𝓝 q] fun _ ↦ 0 := by
        filter_upwards [hq_nhds] with r hr
        rw [hvel t ht r hr, spatialPos_apply_one]
      have hu2_ev : (fun r ↦ vel r t 2) =ᶠ[𝓝 q] fun _ ↦ 0 := by
        filter_upwards [hq_nhds] with r hr
        rw [hvel t ht r hr, spatialPos_apply_two]
      have hslice_open : IsOpen {s : ℝ | (q, s) ∈ layerSpacetime I D} :=
        hOpenST.preimage (continuous_const.prodMk continuous_id)
      have hvel_t_ev : (fun s ↦ vel q s) =ᶠ[𝓝 t] fun s ↦ spatialPos (a s) 0 0 := by
        filter_upwards [hslice_open.mem_nhds (mem_layerSpacetime_iff.mpr ⟨ht, hq⟩)] with s hs
        rw [mem_layerSpacetime_iff] at hs
        exact hvel s hs.1 q hs.2
      have hda_vec : HasDerivAt (fun s : ℝ ↦ spatialPos (a s) 0 0)
          (spatialPos (deriv a t) 0 0) t := by
        have h1 := ((ha t ht).hasDerivAt).smul_const (single (0 : Fin 3) (1 : ℝ) : Vec3)
        have hfn : (fun s : ℝ ↦ a s • (single (0 : Fin 3) (1 : ℝ) : Vec3)) =
            fun s ↦ spatialPos (a s) 0 0 := by
          ext s i; fin_cases i <;> simp [spatialPos_def]
        rw [hfn] at h1
        convert h1 using 1
        ext i; fin_cases i <;> simp [spatialPos_def]
      have hderiv_vel : deriv (fun s ↦ vel q s) t = spatialPos (deriv a t) 0 0 := by
        rw [hvel_t_ev.deriv_eq, hda_vec.deriv]
      obtain ⟨_, hm0, hm1, hm2⟩ := hmom t ht q hq
      rw [hvel t ht q hq, hderiv_vel] at hm0 hm1 hm2
      rw [hu0_ev.fderiv_eq] at hm0
      rw [hu1_ev.fderiv_eq] at hm1
      rw [hu2_ev.fderiv_eq] at hm2
      simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two,
        fderiv_const_apply, zero_apply, mul_zero, add_zero, sub_zero] at hm0 hm1 hm2
      have hsub_fd : ∀ i : Fin 3,
          fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t - Φ t r) q (single i 1) =
            fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t) q (single i 1) -
              fderiv ℝ (Φ t) q (single i 1) := fun i ↦ by
        rw [fderiv_fun_sub hPt_diff hΦ_diff, sub_apply]
      apply fderiv_eq_zero_of_basis
      · rw [hsub_fd 0, quadPotential_fderiv_single]
        simp only [↓reduceIte]
        have h0 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t) q (single 0 1) =
            -ρ * deriv a t := by
          have := congr_arg (fun x ↦ -ρ * x) hm0
          field_simp [hρ_ne] at this; linarith
        rw [h0]; ring
      · rw [hsub_fd 1, quadPotential_fderiv_single]
        simp only [one_ne_zero, ↓reduceIte]
        have h1 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t) q (single 1 1) =
            -ρ * β * q 1 * a t := by
          have := congr_arg (fun x ↦ -ρ * x) hm1
          field_simp [hρ_ne] at this; linarith
        rw [h1]; ring
      · rw [hsub_fd 2, quadPotential_fderiv_single]
        simp only [Fin.reduceEq, ↓reduceIte]
        have h2 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ P r t) q (single 2 1) =
            2 * ρ * Ω * a t := by
          have := congr_arg (fun x ↦ -ρ * x) hm2
          field_simp [hρ_ne] at this; linarith
        rw [h2]; ring
    exact IsOpen.is_const_of_fderiv_eq_zero hopen (hconn t ht).isPreconnected hdiff_on hfderiv_zero
      hp (hconn t ht).nonempty.some_mem
  refine ⟨fun t ↦ if ht : t ∈ I then
      (modifiedPressure Ω R g ρ P ((hconn t ht).nonempty.some) t -
        Φ t ((hconn t ht).nonempty.some)) / ρ else 0, fun t ht p hp ↦ ?_⟩
  simp only [ht, ↓reduceDIte]
  have heq := hPtilde_eq t ht p hp
  have hmul : ρ * ((modifiedPressure Ω R g ρ P ((hconn t ht).nonempty.some) t -
      Φ t ((hconn t ht).nonempty.some)) / ρ) =
      modifiedPressure Ω R g ρ P p t - Φ t p := by
    rw [heq, mul_div_cancel₀ _ hρ_ne]
  have hmp : P p t = modifiedPressure Ω R g ρ P p t -
      ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2) := by
    simp [modifiedPressure_def]
  rw [hmp]
  dsimp only [Φ] at hmul
  linarith

/-- Continuous extension of `zonalFlow_pressure_quadratic` from the open layer domain
`layerDomain η_low η_high t` to the closed strip `layerClosure η_low η_high t`. -/
theorem zonalFlow_pressure_quadratic_on_layerClosure {Ω β R g ρ : ℝ} {I : Set ℝ}
    {η_low η_high : ℝ → ℝ → ℝ → ℝ} {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} {a : ℝ → ℝ}
    (hEuler : IsBetaPlaneEulerOn Ω β R g ρ I (layerDomain η_low η_high) vel P)
    (h_low : ∀ t ∈ I, Continuous fun q : ℝ × ℝ ↦ η_low q.1 q.2 t)
    (h_high : ∀ t ∈ I, Continuous fun q : ℝ × ℝ ↦ η_high q.1 q.2 t)
    (hlt : ∀ t ∈ I, ∀ x y : ℝ, η_low x y t < η_high x y t)
    (hP_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ P p t) (layerClosure η_low η_high t))
    (ha : ∀ t ∈ I, DifferentiableAt ℝ a t)
    (hvel : ∀ t ∈ I, ∀ p ∈ layerDomain η_low η_high t, vel p t = spatialPos (a t) 0 0) :
    ∃ c : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t,
      P p t = ρ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c t) := by
  obtain ⟨c, hc⟩ := zonalFlow_pressure_quadratic hEuler
    (fun t ht ↦ isConnected_layerDomain (h_low t ht) (h_high t ht) (hlt t ht)) ha hvel
  refine ⟨c, fun t ht p hp ↦ ?_⟩
  have : (𝓝[layerDomain η_low η_high t] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (layerClosure_subset_closure_layerDomain (hlt t ht) hp)
  have ht_lhs : Filter.Tendsto (fun q ↦ P q t)
      (𝓝[layerDomain η_low η_high t] p) (𝓝 (P p t)) :=
    (hP_cont t ht p hp).mono_left (nhdsWithin_mono p fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩)
  have ht_rhs : Continuous fun q : Vec3 ↦
      ρ * (-deriv a t * q 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (q 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * q 2 + c t) := by
    have hp0 : Continuous fun q : Vec3 ↦ q 0 := (proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hp1 : Continuous fun q : Vec3 ↦ q 1 := (proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hp2 : Continuous fun q : Vec3 ↦ q 2 := (proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_const.mul
      ((((continuous_const.mul hp0).sub (continuous_const.mul (hp1.pow 2))).add
        (continuous_const.mul hp2)).add continuous_const)
  exact tendsto_nhds_unique_of_eventuallyEq ht_lhs ht_rhs.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun q hq ↦ hc t ht q hq)

end PressureIntegration

/-! ### 2. Bounded $y$-variation deduction of the zonal speed -/

section BoundedPressureVariation

/-- Bounded $y$-variation of the surface pressure trace $y \mapsto P(x, y, \eta_+(x, y, t), t)$
and bounded $\eta_{+y}$ force the quadratic $y^2$-coefficient of $P$ to vanish, determining
$a(t) = -\Omega^2/\beta$ (`arXiv:2307.08522v2`, Section 3, lines 226–238). -/
theorem zonalFlow_speed_of_bounded_surface_pressure_yDeriv {Ω β R g ρ : ℝ}
    (hβ : β ≠ 0) (hρ : 0 < ρ) {I : Set ℝ} {η_low η_high : ℝ → ℝ → ℝ → ℝ}
    {P : Vec3 → ℝ → ℝ} {a c : ℝ → ℝ}
    (hle : ∀ t ∈ I, ∀ x y : ℝ, η_low x y t ≤ η_high x y t)
    (hquad : ∀ t ∈ I, ∀ p ∈ layerClosure η_low η_high t,
      P p t = ρ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c t))
    (hη_bdd : HasBoundedYDeriv η_high I)
    (hP_bdd : HasBoundedSurfacePressureYDeriv P η_high I) :
    ∀ t ∈ I, a t = -(Ω ^ 2 / β) := by
  intro t ht
  obtain ⟨hη_diff, M_η, _, hη_M⟩ := hη_bdd t ht
  obtain ⟨_, M_P, _, hP_M⟩ := hP_bdd t ht
  set A : ℝ := -ρ * (Ω ^ 2 + β * a t)
  set B : ℝ := ρ * (2 * Ω * a t + Ω ^ 2 * R - g)
  have hderiv_surf : ∀ y : ℝ,
      deriv (fun s ↦ P (spatialPos 0 s (η_high 0 s t)) t) y =
        A * y + B * deriv (fun s ↦ η_high 0 s t) y := fun y ↦ by
    have hfn : (fun s : ℝ ↦ P (spatialPos 0 s (η_high 0 s t)) t) =
        fun s : ℝ ↦ -(ρ * (Ω ^ 2 / 2 + β / 2 * a t)) * (s * s) +
          B * η_high 0 s t + ρ * c t := by
      ext s
      have hs_mem : spatialPos 0 s (η_high 0 s t) ∈ layerClosure η_low η_high t :=
        ⟨hle t ht 0 s, le_rfl⟩
      rw [hquad t ht _ hs_mem]
      simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two, B]
      ring
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(ρ * (Ω ^ 2 / 2 + β / 2 * a t)) * (s * s))
        (-(ρ * (Ω ^ 2 / 2 + β / 2 * a t)) * (1 * y + y * 1)) y :=
      ((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul _
    have hd2 : HasDerivAt (fun s : ℝ ↦ B * η_high 0 s t)
        (B * deriv (fun s ↦ η_high 0 s t) y) y :=
      ((hη_diff 0 y).hasDerivAt).const_mul B
    rw [hfn, ((hd1.fun_add hd2).add_const (ρ * c t)).deriv]
    dsimp only [A]; ring
  have hlin_bdd : ∀ y : ℝ, |A * y| < M_P + |B| * M_η + 1 := fun y ↦ by
    have hp := hP_M 0 y
    rw [hderiv_surf y] at hp
    have htri : |A * y| ≤
        |A * y + B * deriv (fun s ↦ η_high 0 s t) y| +
          |B * deriv (fun s ↦ η_high 0 s t) y| := by
      have hsub : A * y = (A * y + B * deriv (fun s ↦ η_high 0 s t) y) -
          B * deriv (fun s ↦ η_high 0 s t) y := by ring
      calc |A * y| = |(A * y + B * deriv (fun s ↦ η_high 0 s t) y) -
            B * deriv (fun s ↦ η_high 0 s t) y| := by rw [← hsub]
        _ ≤ |A * y + B * deriv (fun s ↦ η_high 0 s t) y| +
            |B * deriv (fun s ↦ η_high 0 s t) y| := abs_sub _ _
    have hb_term : |B * deriv (fun s ↦ η_high 0 s t) y| ≤ |B| * M_η := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hη_M 0 y).le (abs_nonneg B)
    linarith
  have hA_zero : A = 0 := eq_zero_of_linear_plus_bounded (by positivity) hlin_bdd
  exact zonal_speed_eq_of_coeff_zero hβ hρ hA_zero

/-- Bounded interior $y$-partial derivative $\partial_y P$ along a horizontal line
$(0, y, z_0) \in D(t)$ ($y \in \mathbb{R}$) forces $a(t) = -\Omega^2/\beta$. -/
theorem zonalFlow_speed_of_bounded_interior_pressure_yDeriv {Ω β R g ρ : ℝ}
    (hβ : β ≠ 0) (hρ : 0 < ρ) {I : Set ℝ} {D : ℝ → Set Vec3}
    {P : Vec3 → ℝ → ℝ} {a c : ℝ → ℝ}
    (hopen : ∀ t ∈ I, IsOpen (D t))
    (hquad : ∀ t ∈ I, ∀ p ∈ D t,
      P p t = ρ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c t))
    (hP_bdd : HasBoundedInteriorPressureYDeriv P I D)
    (hz₀ : ∀ t ∈ I, ∃ z₀ : ℝ, ∀ y : ℝ, spatialPos 0 y z₀ ∈ D t) :
    ∀ t ∈ I, a t = -(Ω ^ 2 / β) := by
  intro t ht
  obtain ⟨M, hM, hP_M⟩ := hP_bdd t ht
  obtain ⟨z₀, hz₀_mem⟩ := hz₀ t ht
  set A : ℝ := -ρ * (Ω ^ 2 + β * a t)
  have hA_bdd : ∀ y : ℝ, |A * y| < M := fun y ↦ by
    set p : Vec3 := spatialPos 0 y z₀
    have hp : p ∈ D t := hz₀_mem y
    have hev : (fun q ↦ P q t) =ᶠ[𝓝 p]
        fun q : Vec3 ↦ ρ * (-deriv a t * q 0 + (-(Ω ^ 2 / 2 + β / 2 * a t)) * (q 1) ^ 2 +
          (2 * Ω * a t + Ω ^ 2 * R - g) * q 2 + c t) := by
      filter_upwards [(hopen t ht).mem_nhds hp] with q hq
      rw [hquad t ht q hq]; ring
    have hfd : fderiv ℝ (fun q ↦ P q t) p (single 1 1) = A * y := by
      have hfn : (fun q : Vec3 ↦ ρ * (-deriv a t * q 0 + (-(Ω ^ 2 / 2 + β / 2 * a t)) * (q 1) ^ 2 +
          (2 * Ω * a t + Ω ^ 2 * R - g) * q 2 + c t)) =
          fun q : Vec3 ↦ ρ * (-deriv a t * q 0 + (-(Ω ^ 2 / 2 + β / 2 * a t)) * (q 1) ^ 2 +
            (2 * Ω * a t + Ω ^ 2 * R - g) * q 2) + ρ * c t := by
        ext q; ring
      rw [hev.fderiv_eq, hfn, fderiv_add_const, quadPotential_fderiv_single]
      simp only [one_ne_zero, ↓reduceIte, p, spatialPos_apply_one, A]; ring
    have hp_bdd := hP_M p hp
    rwa [hfd] at hp_bdd
  have hA_zero : A = 0 := eq_zero_of_linear_plus_bounded hM.le hA_bdd
  exact zonal_speed_eq_of_coeff_zero hβ hρ hA_zero

end BoundedPressureVariation

/-! ### 3. Theorem 3.1 (lower-layer solution) and Remark 3.2 (single-layer flat surface) -/

section LowerLayerAndSingleLayer

private lemma lowerLayer_zonal_quadratic {Ω β R g ρ₁ d : ℝ} {Λ₁ : Vec3} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel₁ : Vec3 → ℝ → Vec3} {P₁ : Vec3 → ℝ → ℝ}
    (hflow : IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁) :
    Λ₁ = 0 ∧
    ∃ a c₁ : ℝ → ℝ, ∀ t ∈ I,
      DifferentiableAt ℝ a t ∧
      (∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t, vel₁ p t = spatialPos (a t) 0 0) ∧
      ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
        P₁ p t = ρ₁ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
          (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c₁ t) := by
  rw [isLowerLayerBetaPlaneFlow_iff] at hflow
  obtain ⟨_, hI_ne, hβ, hα, hη_cont, hη_gt, hEuler, hVort, hvel_cont, hP_cont, hbc⟩ := hflow
  have hη_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hpde : IsLinearizedVorticityPDEOn Ω β Λ₁ I (layerDomain (fun _ _ _ ↦ -d) η₁) vel₁ :=
    hEuler.isLinearizedVorticityPDEOn hVort
  obtain ⟨hΛ₁, a, ha_vel⟩ := constantVorticity_flatBed_structure hEuler.2.1 hη_cont hη_gt
    hEuler.2.2.1 hvel_cont (fun t ht p hp ↦ (hEuler.2.2.2.1 t ht).2.1 p hp)
    hVort hpde hbc hI_ne hβ hα
  obtain ⟨c₁, hc₁⟩ := zonalFlow_pressure_quadratic_on_layerClosure hEuler
    (fun _ _ ↦ continuous_const) (fun t _ ↦ hη_slice t) hη_gt hP_cont
    (fun t ht ↦ (ha_vel t ht).1)
    (fun t ht p hp ↦ (ha_vel t ht).2 p ⟨hp.1.le, hp.2.le⟩)
  exact ⟨hΛ₁, a, c₁, fun t ht ↦ ⟨(ha_vel t ht).1, (ha_vel t ht).2, hc₁ t ht⟩⟩

private lemma lowerLayer_conclude_of_speed {Ω β R g ρ₁ d : ℝ} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel₁ : Vec3 → ℝ → Vec3} {P₁ : Vec3 → ℝ → ℝ} {a c₁ : ℝ → ℝ}
    (hI_open : IsOpen I) (hβ : β ≠ 0)
    (hvel : ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t, vel₁ p t = spatialPos (a t) 0 0)
    (hquad : ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = ρ₁ * (-deriv a t * p 0 - (Ω ^ 2 / 2 + β / 2 * a t) * (p 1) ^ 2 +
        (2 * Ω * a t + Ω ^ 2 * R - g) * p 2 + c₁ t))
    (ha_eq : ∀ t ∈ I, a t = -(Ω ^ 2 / β)) :
    (∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      vel₁ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    ∃ c₁' : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = ρ₁ * (-pressureCoeffK Ω β R g * p 2 + c₁' t) := by
  have hda_zero : ∀ t ∈ I, deriv a t = 0 := fun t ht ↦ by
    have hev : a =ᶠ[𝓝 t] fun _ ↦ -(Ω ^ 2 / β) :=
      Filter.eventuallyEq_of_mem (hI_open.mem_nhds ht) ha_eq
    rw [hev.deriv_eq, deriv_const]
  refine ⟨fun t ht p hp ↦ by rw [hvel t ht p hp, ha_eq t ht], c₁, fun t ht p hp ↦ ?_⟩
  rw [hquad t ht p hp, ha_eq t ht, hda_zero t ht, pressureCoeffK_def]
  congr 1
  field_simp [hβ]
  ring

/-- Theorem 3.1 and Eq. (3.5) (`arXiv:2307.08522v2`, Section 3): in a
lower-layer $\beta$-plane constant-vorticity water wave flow over a flat bed $z = -d$ with
bounded $y$-derivatives of the interface $\eta_1$ and of the interfacial pressure trace
$P_1(x, y, \eta_1(x, y, t), t)$, the lower-layer vorticity vanishes ($\Lambda_1 = 0$), the velocity
is the steady zonal current $u_1 = (-\Omega^2/\beta, 0, 0)$, and the pressure is
$P_1(p, t) = \rho_1 (-k z + c_1(t))$ where $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$. -/
theorem theorem1_lowerLayer_solution {Ω β R g ρ₁ d : ℝ} {Λ₁ : Vec3} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel₁ : Vec3 → ℝ → Vec3} {P₁ : Vec3 → ℝ → ℝ}
    (hflow : IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁)
    (hη₁_bdd : HasBoundedYDeriv η₁ I)
    (hP₁_bdd : HasBoundedSurfacePressureYDeriv P₁ η₁ I) :
    Λ₁ = 0 ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      vel₁ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    ∃ c₁ : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = ρ₁ * (-pressureCoeffK Ω β R g * p 2 + c₁ t) := by
  obtain ⟨hΛ₁, a, c₁, hac⟩ := lowerLayer_zonal_quadratic hflow
  have hI_open : IsOpen I := hflow.1
  have hβ : β ≠ 0 := hflow.2.2.1
  have hη_gt : ∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t := hflow.2.2.2.2.2.1
  have hρ₁ : 0 < ρ₁ := hflow.2.2.2.2.2.2.1.1
  have ha_eq : ∀ t ∈ I, a t = -(Ω ^ 2 / β) :=
    zonalFlow_speed_of_bounded_surface_pressure_yDeriv hβ hρ₁
      (fun t ht x y ↦ (hη_gt t ht x y).le) (fun t ht ↦ (hac t ht).2.2) hη₁_bdd hP₁_bdd
  exact ⟨hΛ₁, lowerLayer_conclude_of_speed hI_open hβ (fun t ht ↦ (hac t ht).2.1)
    (fun t ht ↦ (hac t ht).2.2) ha_eq⟩

/-- Interior-pressure variant of Theorem 3.1 (`arXiv:2307.08522v2`, Section 3): when
$\partial_y P_1$ is bounded throughout the open lower layer and each slice $D_1(t)$ contains a
meridional line $(0, y, z_0)$ ($y \in \mathbb{R}$), the same conclusion $\Lambda_1 = 0$,
$u_1 = (-\Omega^2/\beta, 0, 0)$, and $P_1(p, t) = \rho_1 (-k z + c_1(t))$ holds. -/
theorem theorem1_lowerLayer_solution_of_interior_pressure_bdd {Ω β R g ρ₁ d : ℝ}
    {Λ₁ : Vec3} {I : Set ℝ} {η₁ : ℝ → ℝ → ℝ → ℝ}
    {vel₁ : Vec3 → ℝ → Vec3} {P₁ : Vec3 → ℝ → ℝ}
    (hflow : IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁)
    (hP₁_bdd : HasBoundedInteriorPressureYDeriv P₁ I (layerDomain (fun _ _ _ ↦ -d) η₁))
    (hz₀ : ∀ t ∈ I, ∃ z₀ : ℝ, ∀ y : ℝ, spatialPos 0 y z₀ ∈ layerDomain (fun _ _ _ ↦ -d) η₁ t) :
    Λ₁ = 0 ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      vel₁ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    ∃ c₁ : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = ρ₁ * (-pressureCoeffK Ω β R g * p 2 + c₁ t) := by
  obtain ⟨hΛ₁, a, c₁, hac⟩ := lowerLayer_zonal_quadratic hflow
  have hI_open : IsOpen I := hflow.1
  have hβ : β ≠ 0 := hflow.2.2.1
  have hη_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) := hflow.2.2.2.2.1
  have hρ₁ : 0 < ρ₁ := hflow.2.2.2.2.2.2.1.1
  have hη_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have ha_eq : ∀ t ∈ I, a t = -(Ω ^ 2 / β) :=
    zonalFlow_speed_of_bounded_interior_pressure_yDeriv hβ hρ₁
      (fun t _ ↦ isOpen_layerDomain continuous_const (hη_slice t))
      (fun t ht p hp ↦ (hac t ht).2.2 p ⟨hp.1.le, hp.2.le⟩) hP₁_bdd hz₀
  exact ⟨hΛ₁, lowerLayer_conclude_of_speed hI_open hβ (fun t ht ↦ (hac t ht).2.1)
    (fun t ht ↦ (hac t ht).2.2) ha_eq⟩

/-- Remark 3.2 of `arXiv:2307.08522v2` (Chu–Yang single-layer flat-surface corollary): if a
lower-layer $\beta$-plane constant-vorticity flow satisfies the free-surface kinematic boundary
condition on $z = \eta_1(x, y, t)$ and constant atmospheric pressure $P_1 = P_{\mathrm{atm}}$ on
$z = \eta_1(x, y, t)$ with $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g \ne 0$ over a connected
open time set $I$, then the free surface $\eta_1$ is completely flat (constant on
$\mathbb{R} \times \mathbb{R} \times I$). -/
theorem remark32_singleLayer_flat_surface {Ω β R g ρ₁ d P_atm : ℝ} {Λ₁ : Vec3} {I : Set ℝ}
    {η₁ : ℝ → ℝ → ℝ → ℝ} {vel₁ : Vec3 → ℝ → Vec3} {P₁ : Vec3 → ℝ → ℝ}
    (hflow : IsLowerLayerBetaPlaneFlow Ω β R g ρ₁ d Λ₁ I η₁ vel₁ P₁)
    (hη₁_bdd : HasBoundedYDeriv η₁ I)
    (hP₁_bdd : HasBoundedSurfacePressureYDeriv P₁ η₁ I)
    (hkin : HasInterfaceKinematicBC η₁ I vel₁)
    (hpatm : ∀ t ∈ I, ∀ x y : ℝ, P₁ (spatialPos x y (η₁ x y t)) t = P_atm)
    (hk : pressureCoeffK Ω β R g ≠ 0)
    (hIconn : IsConnected I) :
    ∃ η₀ : ℝ, ∀ t ∈ I, ∀ x y : ℝ, η₁ x y t = η₀ := by
  obtain ⟨_, hvel, c₁, hP₁⟩ := theorem1_lowerLayer_solution hflow hη₁_bdd hP₁_bdd
  have hI_open : IsOpen I := hflow.1
  have hη_gt : ∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t := hflow.2.2.2.2.2.1
  have hρ₁ : 0 < ρ₁ := hflow.2.2.2.2.2.2.1.1
  have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'
  have hη_indep : ∀ t ∈ I, ∀ x y : ℝ, η₁ x y t = η₁ 0 0 t := by
    intro t ht x y
    have hxy_mem : spatialPos x y (η₁ x y t) ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t :=
      ⟨(hη_gt t ht x y).le, le_rfl⟩
    have h00_mem : spatialPos 0 0 (η₁ 0 0 t) ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t :=
      ⟨(hη_gt t ht 0 0).le, le_rfl⟩
    have heq1 := hP₁ t ht _ hxy_mem
    have heq2 := hP₁ t ht _ h00_mem
    rw [hpatm t ht x y] at heq1
    rw [hpatm t ht 0 0] at heq2
    simp only [spatialPos_apply_two] at heq1 heq2
    have hdiff : ρ₁ * pressureCoeffK Ω β R g * (η₁ x y t - η₁ 0 0 t) = 0 := by linarith
    have hprod_ne : ρ₁ * pressureCoeffK Ω β R g ≠ 0 := mul_ne_zero hρ₁_ne hk
    have hsub : η₁ x y t - η₁ 0 0 t = 0 := (mul_eq_zero.mp hdiff).resolve_left hprod_ne
    linarith
  let φ : ℝ → ℝ := fun t ↦ η₁ 0 0 t
  have hφ_diff : DifferentiableOn ℝ φ I := fun t ht ↦
    (hkin t ht 0 0).1.differentiableWithinAt
  have hφ_fderiv : ∀ t ∈ I, fderiv ℝ φ t = 0 := by
    intro t ht
    obtain ⟨_, _, _, hbc_eq⟩ := hkin t ht 0 0
    have hdx : deriv (fun s ↦ η₁ s 0 t) 0 = 0 := by
      have hfn : (fun s ↦ η₁ s 0 t) = fun _ ↦ η₁ 0 0 t := funext fun s ↦ hη_indep t ht s 0
      rw [hfn, deriv_const]
    have hdy : deriv (fun s ↦ η₁ 0 s t) 0 = 0 := by
      have hfn : (fun s ↦ η₁ 0 s t) = fun _ ↦ η₁ 0 0 t := funext fun s ↦ hη_indep t ht 0 s
      rw [hfn, deriv_const]
    have hw0 : vel₁ (spatialPos 0 0 (η₁ 0 0 t)) t 2 = 0 := by
      rw [hvel t ht _ ⟨(hη_gt t ht 0 0).le, le_rfl⟩, spatialPos_apply_two]
    rw [hdx, hdy, hw0, mul_zero, mul_zero, add_zero, add_zero] at hbc_eq
    rw [HasFDerivAt.fderiv (hkin t ht 0 0).1.hasDerivAt]
    simp [hbc_eq]
  set t₀ : ℝ := hIconn.nonempty.some
  have ht₀ : t₀ ∈ I := hIconn.nonempty.some_mem
  refine ⟨φ t₀, fun t ht x y ↦ ?_⟩
  rw [hη_indep t ht x y]
  exact IsOpen.is_const_of_fderiv_eq_zero hI_open hIconn.isPreconnected hφ_diff hφ_fderiv ht ht₀

end LowerLayerAndSingleLayer

end Papers.arxiv_2307_08522
end
