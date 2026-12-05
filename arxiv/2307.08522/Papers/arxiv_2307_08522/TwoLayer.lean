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

public import Papers.arxiv_2307_08522.LowerLayer

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 3: Two-Layer Water Wave Solution and Equal-Density Reduction

Formalization of Section 3 Theorem 3.3 (lines 250–303 of
`3D_wave_8_Aug-2023.tex`) and Remark 3.4 ($\rho_1 = \rho_2$,
lines 305–307) of `arXiv:2307.08522v2`: interfacial kinematic transfer forcing vanishing upper-layer
vorticity ($\Lambda_2 = 0$) and steady zonal velocity $u_2 = (-\Omega^2/\beta, 0, 0)$, the explicit
hydrostatic-rotational pressure profiles $P_2$ and $P_1$ in both fluid layers, and independence of
$P_1$ from the internal interface $\eta_1$ when $\rho_1 = \rho_2$.

## Main declarations

* `Papers.«arxiv-2307.08522».upperLayer_vorticity_and_transverse_velocity_eq_zero`
* `Papers.«arxiv-2307.08522».theorem2_twoLayer_solution`
* `Papers.«arxiv-2307.08522».remark33_equalDensity_twoLayer`

## Source correspondence

* Section 3, proof of Theorem 3.3 (lines 264–281 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».upperLayer_vorticity_and_transverse_velocity_eq_zero`.
* Section 3, Theorem 3.3 (lines 250–303 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».theorem2_twoLayer_solution`.
* Section 3, Remark 3.4 (lines 305–307 of `arXiv:2307.08522v2`):
  `Papers.«arxiv-2307.08522».remark33_equalDensity_twoLayer`.

## Formalization notes

* In Theorem 3.3 (`arXiv:2307.08522v2`, lines 256, 260, 297, 301), the displayed pressure formulas
  write $+k$ instead of $-k$ (where $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$) and line 260
  omits $+ P_{\mathrm{atm}}$ in $P_1$. In Remark 3.4 (`arXiv:2307.08522v2`, line 306), the formula
  for $P_1$ under $\rho_1 = \rho_2$ writes $+k$ instead of $-k$ and omits the density factor
  $\rho_1$. Both corrected formulas are proved in `theorem2_twoLayer_solution` and
  `remark33_equalDensity_twoLayer`, while the literal expressions are disproved in `Errata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Topology

/-! ### Private directional-derivative and upper-layer integration helpers -/

private lemma fderiv_eq_zero_of_basis {f : Vec3 → ℝ} {p : Vec3}
    (h0 : fderiv ℝ f p (single 0 1) = 0) (h1 : fderiv ℝ f p (single 1 1) = 0)
    (h2 : fderiv ℝ f p (single 2 1) = 0) : fderiv ℝ f p = 0 := by
  ext v
  have hv : v = v 0 • single (0 : Fin 3) 1 + v 1 • single (1 : Fin 3) 1 +
      v 2 • single (2 : Fin 3) 1 := by ext i; fin_cases i <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]; simp

private lemma eq_zero_of_linear_plus_bounded {A C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ y : ℝ, |A * y| < C) : A = 0 := by
  by_contra hA
  have hA_pos : 0 < |A| := abs_pos.mpr hA
  have hy_pos : 0 < (C + 1) / |A| := div_pos (by linarith) hA_pos
  have h := hbdd ((C + 1) / |A|)
  rw [abs_mul, abs_of_pos hy_pos, mul_div_cancel₀ _ hA_pos.ne'] at h
  linarith

private lemma upperPotential_contDiff (ρ α₀ αxx αyy γ : ℝ) :
    ContDiff ℝ ⊤
      (fun q : Vec3 ↦ ρ * (α₀ * q 0 + αxx * (q 0) ^ 2 + αyy * (q 1) ^ 2 + γ * q 2)) := by
  have hp0 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 0) := (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 1) := (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun q : Vec3 ↦ q 2) := (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul
    ((((contDiff_const.mul hp0).add (contDiff_const.mul (hp0.pow 2))).add
      (contDiff_const.mul (hp1.pow 2))).add (contDiff_const.mul hp2))

private lemma upperPotential_fderiv_single (ρ α₀ αxx αyy γ : ℝ) (p : Vec3) (i : Fin 3) :
    fderiv ℝ (fun q : Vec3 ↦ ρ * (α₀ * q 0 + αxx * (q 0) ^ 2 + αyy * (q 1) ^ 2 + γ * q 2)) p
      (single i 1) =
      if i = 0 then ρ * (α₀ + 2 * αxx * p 0)
      else if i = 1 then 2 * ρ * αyy * p 1 else ρ * γ := by
  have hp0 : HasFDerivAt (fun q : Vec3 ↦ q 0) (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp1 : HasFDerivAt (fun q : Vec3 ↦ q 1) (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hsq0 : HasFDerivAt (fun q : Vec3 ↦ αxx * (q 0 * q 0))
      ((αxx * (p 0 + p 0)) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    convert (hp0.mul hp0).const_mul αxx using 1
    ext v; simp [smul_eq_mul]; ring
  have hsq1 : HasFDerivAt (fun q : Vec3 ↦ αyy * (q 1 * q 1))
      ((αyy * (p 1 + p 1)) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p := by
    convert (hp1.mul hp1).const_mul αyy using 1
    ext v; simp [smul_eq_mul]; ring
  have hd := ((((hp0.const_mul α₀).add hsq0).add hsq1).add (hp2.const_mul γ)).const_mul ρ
  have hfderiv : fderiv ℝ
      (fun q : Vec3 ↦ ρ * (α₀ * q 0 + αxx * (q 0) ^ 2 + αyy * (q 1) ^ 2 + γ * q 2)) p =
      ρ • ((α₀ • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        (αxx * (p 0 + p 0)) • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)) +
        (αyy * (p 1 + p 1)) • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        γ • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) := by
    convert hd.fderiv using 2
    ext q; simp only [Pi.add_apply]; ring
  rw [hfderiv]
  fin_cases i <;> simp <;> ring

private lemma upperLayer_velocity_on_closure {Ω β R g ρ₁ ρ₂ d P_atm : ℝ} {Λ₁ Λ₂ : Vec3}
    {I : Set ℝ} {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {vel₁ vel₂ : Vec3 → ℝ → Vec3}
    {P₁ P₂ : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂) :
    ∃ a₂ b₂ : ℝ → ℝ,
      ∀ t ∈ I,
        DifferentiableAt ℝ a₂ t ∧
        DifferentiableAt ℝ b₂ t ∧
        Λ₂ 2 = 0 ∧
        ∀ p ∈ layerClosure η₁ η₂ t,
          vel₂ p t = spatialPos (a₂ t) (2 * Ω * Λ₂ 0 / β)
            (b₂ t - Λ₂ 1 * p 0 + Λ₂ 0 * p 1) := by
  obtain ⟨hlower, hα₂, hη₂_cont, hη₁₂_lt, hEuler₂, hVort₂, hvel₂_cont, _⟩ := hflow
  have hβ : β ≠ 0 := hlower.2.2.1
  have hη₁_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) := hlower.2.2.2.2.1
  have hη₁_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη₁_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hη₂_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₂ q.1 q.2 t := fun t ↦
    hη₂_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨a₂, b₂, hvel⟩ := constantVorticity_velocity_structure hEuler₂.2.1
    (fun t _ ↦ isOpen_layerDomain (hη₁_slice t) (hη₂_slice t))
    (fun t ht ↦ isConnected_layerDomain (hη₁_slice t) (hη₂_slice t) (hη₁₂_lt t ht))
    hEuler₂.2.2.1 (fun t ht p hp ↦ (hEuler₂.2.2.2.1 t ht).2.1 p hp)
    hVort₂ (hEuler₂.isLinearizedVorticityPDEOn hVort₂) hβ hα₂
  refine ⟨a₂, b₂, fun t ht ↦ ?_⟩
  obtain ⟨ha, hb, hΛ₂, hdom⟩ := hvel t ht
  refine ⟨ha, hb, hΛ₂, fun p hp ↦ ?_⟩
  have : (𝓝[layerDomain η₁ η₂ t] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (layerClosure_subset_closure_layerDomain (hη₁₂_lt t ht) hp)
  have ht_vel : Filter.Tendsto (fun q ↦ vel₂ q t)
      (𝓝[layerDomain η₁ η₂ t] p) (𝓝 (vel₂ p t)) :=
    (hvel₂_cont t ht p hp).mono_left (nhdsWithin_mono p fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩)
  have ht_rhs : Continuous fun q : Vec3 ↦
      spatialPos (a₂ t) (2 * Ω * Λ₂ 0 / β) (b₂ t - Λ₂ 1 * q 0 + Λ₂ 0 * q 1) := by
    have h0 : Continuous fun _ : Vec3 ↦ a₂ t := continuous_const
    have h1 : Continuous fun _ : Vec3 ↦ 2 * Ω * Λ₂ 0 / β := continuous_const
    have h2 : Continuous fun q : Vec3 ↦ b₂ t - Λ₂ 1 * q 0 + Λ₂ 0 * q 1 :=
      (continuous_const.sub (continuous_const.mul (proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).add
        (continuous_const.mul (proj (𝕜 := ℝ) (1 : Fin 3)).continuous)
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2])
  refine tendsto_nhds_unique_of_eventuallyEq ht_vel ht_rhs.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun q hq ↦ ?_)
  obtain ⟨hv0, hv1, hv2⟩ := hdom q hq
  ext i; fin_cases i <;> simp [hv0, hv1, hv2]

private lemma upperLayer_pressure_quadratic_on_closure {Ω β R g ρ₂ : ℝ} {Λ₂ : Vec3}
    {I : Set ℝ} {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {vel₂ : Vec3 → ℝ → Vec3} {P₂ : Vec3 → ℝ → ℝ}
    {a₂ b₂ : ℝ → ℝ}
    (hβ : β ≠ 0)
    (hEuler₂ : IsBetaPlaneEulerOn Ω β R g ρ₂ I (layerDomain η₁ η₂) vel₂ P₂)
    (hη₁_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2))
    (hη₂_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₂ q.1 q.2.1 q.2.2))
    (hη₁₂_lt : ∀ t ∈ I, ∀ x y : ℝ, η₁ x y t < η₂ x y t)
    (hP₂_cont : ∀ t ∈ I, ContinuousOn (fun p ↦ P₂ p t) (layerClosure η₁ η₂ t))
    (ha₂ : ∀ t ∈ I, DifferentiableAt ℝ a₂ t)
    (hb₂ : ∀ t ∈ I, DifferentiableAt ℝ b₂ t)
    (hvel₂ : ∀ t ∈ I, ∀ p ∈ layerDomain η₁ η₂ t,
      vel₂ p t = spatialPos (a₂ t) (2 * Ω * Λ₂ 0 / β) (b₂ t - Λ₂ 1 * p 0 + Λ₂ 0 * p 1)) :
    ∃ α₀ γ₂ c₂ : ℝ → ℝ, ∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      P₂ p t = ρ₂ * (α₀ t * p 0 + Ω * Λ₂ 1 * (p 0) ^ 2 -
        (Ω ^ 2 / 2 + β / 2 * a₂ t) * (p 1) ^ 2 + γ₂ t * p 2 + c₂ t) := by
  classical
  have hρ₂ : 0 < ρ₂ := hEuler₂.1
  have hρ₂_ne : ρ₂ ≠ 0 := hρ₂.ne'
  have hη₁_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη₁_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hη₂_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₂ q.1 q.2 t := fun t ↦
    hη₂_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hconn : ∀ t ∈ I, IsConnected (layerDomain η₁ η₂ t) := fun t ht ↦
    isConnected_layerDomain (hη₁_slice t) (hη₂_slice t) (hη₁₂_lt t ht)
  have hTr := (isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn hρ₂).mp hEuler₂
  rw [isTransformedBetaPlaneEulerOn_iff_coords] at hTr
  obtain ⟨_, hOpenST, _, hspace, hmom⟩ := hTr
  let α₀ : ℝ → ℝ := fun t ↦ -(deriv a₂ t + 2 * Ω * b₂ t)
  let γ₂ : ℝ → ℝ := fun t ↦
    -(deriv b₂ t - a₂ t * Λ₂ 1 + (2 * Ω * Λ₂ 0 / β) * Λ₂ 0 - 2 * Ω * a₂ t) + Ω ^ 2 * R - g
  let Φ : ℝ → Vec3 → ℝ := fun t q ↦
    ρ₂ * (α₀ t * q 0 + (Ω * Λ₂ 1) * (q 0) ^ 2 + (-(β / 2 * a₂ t)) * (q 1) ^ 2 +
      (-(deriv b₂ t - a₂ t * Λ₂ 1 + (2 * Ω * Λ₂ 0 / β) * Λ₂ 0 - 2 * Ω * a₂ t)) * q 2)
  have hPtilde_eq : ∀ t (ht : t ∈ I), ∀ p ∈ layerDomain η₁ η₂ t,
      modifiedPressure Ω R g ρ₂ P₂ p t - Φ t p =
        modifiedPressure Ω R g ρ₂ P₂ ((hconn t ht).nonempty.some) t -
          Φ t ((hconn t ht).nonempty.some) := by
    intro t ht p hp
    obtain ⟨hopen, _, hPt_cd⟩ := hspace t ht
    have hΦ_cd := upperPotential_contDiff ρ₂ (α₀ t) (Ω * Λ₂ 1) (-(β / 2 * a₂ t))
      (-(deriv b₂ t - a₂ t * Λ₂ 1 + (2 * Ω * Λ₂ 0 / β) * Λ₂ 0 - 2 * Ω * a₂ t))
    have hdiff_on : DifferentiableOn ℝ (fun q ↦ modifiedPressure Ω R g ρ₂ P₂ q t - Φ t q)
        (layerDomain η₁ η₂ t) :=
      (hPt_cd.differentiableOn (by norm_num)).sub (hΦ_cd.differentiable (by simp)).differentiableOn
    have hfderiv_zero : ∀ q ∈ layerDomain η₁ η₂ t,
        fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t - Φ t r) q = 0 := by
      intro q hq
      have hq_nhds : layerDomain η₁ η₂ t ∈ 𝓝 q := hopen.mem_nhds hq
      have hPt_diff : DifferentiableAt ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q :=
        (hPt_cd.contDiffAt hq_nhds).differentiableAt (by norm_num)
      have hΦ_diff : DifferentiableAt ℝ (Φ t) q := (hΦ_cd.differentiable (by simp)) q
      have hu0_ev : (fun r ↦ vel₂ r t 0) =ᶠ[𝓝 q] fun _ ↦ a₂ t := by
        filter_upwards [hq_nhds] with r hr; rw [hvel₂ t ht r hr, spatialPos_apply_zero]
      have hu1_ev : (fun r ↦ vel₂ r t 1) =ᶠ[𝓝 q] fun _ ↦ 2 * Ω * Λ₂ 0 / β := by
        filter_upwards [hq_nhds] with r hr; rw [hvel₂ t ht r hr, spatialPos_apply_one]
      have hu2_ev : (fun r ↦ vel₂ r t 2) =ᶠ[𝓝 q]
          fun r ↦ b₂ t - Λ₂ 1 * r 0 + Λ₂ 0 * r 1 := by
        filter_upwards [hq_nhds] with r hr; rw [hvel₂ t ht r hr, spatialPos_apply_two]
      have hdu2 : ∀ i : Fin 3, fderiv ℝ (fun r ↦ vel₂ r t 2) q (single i 1) =
          if i = 0 then -Λ₂ 1 else if i = 1 then Λ₂ 0 else 0 := fun i ↦ by
        have hd0 := ((hasFDerivAt_const (b₂ t) q).sub
          ((proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ₂ 1))).add
          ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul (Λ₂ 0))
        have hd : HasFDerivAt (fun r : Vec3 ↦ b₂ t - Λ₂ 1 * r 0 + Λ₂ 0 * r 1)
            (-Λ₂ 1 • (proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
              Λ₂ 0 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) q := by
          convert hd0 using 1
          · ext r; rfl
          · ext v; simp
        rw [hu2_ev.fderiv_eq, hd.fderiv]; fin_cases i <;> simp
      have hslice_open : IsOpen {s : ℝ | (q, s) ∈ layerSpacetime I (layerDomain η₁ η₂)} :=
        hOpenST.preimage (continuous_const.prodMk continuous_id)
      have hvel_t_ev : (fun s ↦ vel₂ q s) =ᶠ[𝓝 t]
          fun s ↦ spatialPos (a₂ s) (2 * Ω * Λ₂ 0 / β) (b₂ s - Λ₂ 1 * q 0 + Λ₂ 0 * q 1) := by
        filter_upwards [hslice_open.mem_nhds (mem_layerSpacetime_iff.mpr ⟨ht, hq⟩)] with s hs
        rw [mem_layerSpacetime_iff] at hs; exact hvel₂ s hs.1 q hs.2
      have hd_vec : HasDerivAt
          (fun s : ℝ ↦ spatialPos (a₂ s) (2 * Ω * Λ₂ 0 / β) (b₂ s - Λ₂ 1 * q 0 + Λ₂ 0 * q 1))
          (spatialPos (deriv a₂ t) 0 (deriv b₂ t)) t := by
        have h0 := ((ha₂ t ht).hasDerivAt).smul_const (single (0 : Fin 3) (1 : ℝ) : Vec3)
        have h2 :=
          (((hb₂ t ht).hasDerivAt.sub_const (Λ₂ 1 * q 0)).add_const (Λ₂ 0 * q 1)).smul_const
            (single (2 : Fin 3) (1 : ℝ) : Vec3)
        have hsum := (h0.add (hasDerivAt_const t
          ((2 * Ω * Λ₂ 0 / β) • (single (1 : Fin 3) (1 : ℝ) : Vec3)))).add h2
        convert hsum using 1
        · ext s i; fin_cases i <;> simp [spatialPos_def]
        · ext i; fin_cases i <;> simp [spatialPos_def]
      have hderiv_vel : deriv (fun s ↦ vel₂ q s) t = spatialPos (deriv a₂ t) 0 (deriv b₂ t) := by
        rw [hvel_t_ev.deriv_eq, hd_vec.deriv]
      obtain ⟨_, hm0, hm1, hm2⟩ := hmom t ht q hq
      rw [hvel₂ t ht q hq, hderiv_vel] at hm0 hm1 hm2
      rw [hu0_ev.fderiv_eq] at hm0
      rw [hu1_ev.fderiv_eq] at hm1
      rw [hdu2 0, hdu2 1, hdu2 2] at hm2
      simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two,
        fderiv_const_apply, zero_apply, mul_zero, add_zero,
        ↓reduceIte, one_ne_zero, Fin.reduceEq] at hm0 hm1 hm2
      have hsub_fd : ∀ i : Fin 3,
          fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t - Φ t r) q (single i 1) =
            fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single i 1) -
              fderiv ℝ (Φ t) q (single i 1) := fun i ↦ by
        rw [fderiv_fun_sub hPt_diff hΦ_diff, sub_apply]
      apply fderiv_eq_zero_of_basis
      · rw [hsub_fd 0, upperPotential_fderiv_single]; simp only [↓reduceIte, α₀]
        have h0 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 0 1) =
            -ρ₂ * (deriv a₂ t + 2 * Ω * (b₂ t - Λ₂ 1 * q 0 + Λ₂ 0 * q 1) -
              β * q 1 * (2 * Ω * Λ₂ 0 / β)) := by
          calc fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 0 1)
              = -ρ₂ * -(ρ₂⁻¹ *
                  fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 0 1)) := by
                field_simp [hρ₂_ne]
            _ = -ρ₂ * (deriv a₂ t + 2 * Ω * (b₂ t - Λ₂ 1 * q 0 + Λ₂ 0 * q 1) -
                  β * q 1 * (2 * Ω * Λ₂ 0 / β)) := by rw [← hm0]
        rw [h0]; field_simp [hβ]; ring
      · rw [hsub_fd 1, upperPotential_fderiv_single]; simp only [one_ne_zero, ↓reduceIte]
        have h1 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 1 1) =
            -ρ₂ * β * q 1 * a₂ t := by
          have := congr_arg (fun x ↦ -ρ₂ * x) hm1; field_simp [hρ₂_ne] at this; linarith
        rw [h1]; ring
      · rw [hsub_fd 2, upperPotential_fderiv_single]; simp only [Fin.reduceEq, ↓reduceIte]
        have h2 : fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 2 1) =
            -ρ₂ * (deriv b₂ t + a₂ t * -Λ₂ 1 + 2 * Ω * Λ₂ 0 / β * Λ₂ 0 - 2 * Ω * a₂ t) := by
          calc fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 2 1)
              = -ρ₂ * -(ρ₂⁻¹ *
                  fderiv ℝ (fun r ↦ modifiedPressure Ω R g ρ₂ P₂ r t) q (single 2 1)) := by
                field_simp [hρ₂_ne]
            _ = -ρ₂ * (deriv b₂ t + a₂ t * -Λ₂ 1 + 2 * Ω * Λ₂ 0 / β * Λ₂ 0 -
                  2 * Ω * a₂ t) := by rw [← hm2]
        rw [h2]; ring
    exact IsOpen.is_const_of_fderiv_eq_zero hopen (hconn t ht).isPreconnected hdiff_on hfderiv_zero
      hp (hconn t ht).nonempty.some_mem
  let c₂ : ℝ → ℝ := fun t ↦ if ht : t ∈ I then
    (modifiedPressure Ω R g ρ₂ P₂ ((hconn t ht).nonempty.some) t -
      Φ t ((hconn t ht).nonempty.some)) / ρ₂ else 0
  have hdom_quad : ∀ t ∈ I, ∀ p ∈ layerDomain η₁ η₂ t,
      P₂ p t = ρ₂ * (α₀ t * p 0 + Ω * Λ₂ 1 * (p 0) ^ 2 -
        (Ω ^ 2 / 2 + β / 2 * a₂ t) * (p 1) ^ 2 + γ₂ t * p 2 + c₂ t) := by
    intro t ht p hp
    have heq := hPtilde_eq t ht p hp
    have hmul : ρ₂ * c₂ t = modifiedPressure Ω R g ρ₂ P₂ p t - Φ t p := by
      simp only [c₂, ht, ↓reduceDIte]; rw [heq, mul_div_cancel₀ _ hρ₂_ne]
    have hmp : P₂ p t = modifiedPressure Ω R g ρ₂ P₂ p t -
        ρ₂ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2) := by
      simp [modifiedPressure_def]
    rw [hmp]; dsimp only [Φ, γ₂] at hmul ⊢; linarith
  refine ⟨α₀, γ₂, c₂, fun t ht p hp ↦ ?_⟩
  have : (𝓝[layerDomain η₁ η₂ t] p).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (layerClosure_subset_closure_layerDomain (hη₁₂_lt t ht) hp)
  have ht_lhs : Filter.Tendsto (fun q ↦ P₂ q t) (𝓝[layerDomain η₁ η₂ t] p) (𝓝 (P₂ p t)) :=
    (hP₂_cont t ht p hp).mono_left (nhdsWithin_mono p fun _ hq ↦ ⟨hq.1.le, hq.2.le⟩)
  have ht_rhs : Continuous fun q : Vec3 ↦
      ρ₂ * (α₀ t * q 0 + Ω * Λ₂ 1 * (q 0) ^ 2 -
        (Ω ^ 2 / 2 + β / 2 * a₂ t) * (q 1) ^ 2 + γ₂ t * q 2 + c₂ t) := by
    have hp0 : Continuous fun q : Vec3 ↦ q 0 := (proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hp1 : Continuous fun q : Vec3 ↦ q 1 := (proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have hp2 : Continuous fun q : Vec3 ↦ q 2 := (proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact continuous_const.mul
      (((((continuous_const.mul hp0).add (continuous_const.mul (hp0.pow 2))).sub
        (continuous_const.mul (hp1.pow 2))).add (continuous_const.mul hp2)).add continuous_const)
  exact tendsto_nhds_unique_of_eventuallyEq ht_lhs ht_rhs.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun q hq ↦ hdom_quad t ht q hq)

private lemma upperLayer_zonal_speed_eq {Ω β ρ₂ : ℝ} {Λ₂ : Vec3} {I : Set ℝ}
    {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {P₂ : Vec3 → ℝ → ℝ} {a₂ α₀ γ₂ c₂ : ℝ → ℝ}
    (hβ : β ≠ 0) (hρ₂ : 0 < ρ₂)
    (hη₁₂_lt : ∀ t ∈ I, ∀ x y : ℝ, η₁ x y t < η₂ x y t)
    (hquad : ∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      P₂ p t = ρ₂ * (α₀ t * p 0 + Ω * Λ₂ 1 * (p 0) ^ 2 -
        (Ω ^ 2 / 2 + β / 2 * a₂ t) * (p 1) ^ 2 + γ₂ t * p 2 + c₂ t))
    (hη₂_bdd : HasBoundedYDeriv η₂ I)
    (hP₂_bdd : HasBoundedSurfacePressureYDeriv P₂ η₂ I) :
    ∀ t ∈ I, a₂ t = -(Ω ^ 2 / β) := by
  intro t ht
  obtain ⟨hη_diff, M_η, _, hη_M⟩ := hη₂_bdd t ht
  obtain ⟨_, M_P, _, hP_M⟩ := hP₂_bdd t ht
  set A : ℝ := -ρ₂ * (Ω ^ 2 + β * a₂ t)
  set B : ℝ := ρ₂ * γ₂ t
  have hderiv_surf : ∀ y : ℝ,
      deriv (fun s ↦ P₂ (spatialPos 0 s (η₂ 0 s t)) t) y =
        A * y + B * deriv (fun s ↦ η₂ 0 s t) y := fun y ↦ by
    have hfn : (fun s : ℝ ↦ P₂ (spatialPos 0 s (η₂ 0 s t)) t) =
        fun s : ℝ ↦ -(ρ₂ * (Ω ^ 2 / 2 + β / 2 * a₂ t)) * (s * s) +
          B * η₂ 0 s t + ρ₂ * c₂ t := by
      ext s
      rw [hquad t ht _ ⟨(hη₁₂_lt t ht 0 s).le, le_rfl⟩]
      simp only [spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two, B]; ring
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(ρ₂ * (Ω ^ 2 / 2 + β / 2 * a₂ t)) * (s * s))
        (-(ρ₂ * (Ω ^ 2 / 2 + β / 2 * a₂ t)) * (1 * y + y * 1)) y :=
      ((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_mul _
    have hd2 : HasDerivAt (fun s : ℝ ↦ B * η₂ 0 s t) (B * deriv (fun s ↦ η₂ 0 s t) y) y :=
      ((hη_diff 0 y).hasDerivAt).const_mul B
    rw [hfn, ((hd1.fun_add hd2).add_const (ρ₂ * c₂ t)).deriv]; dsimp only [A]; ring
  have hlin_bdd : ∀ y : ℝ, |A * y| < M_P + |B| * M_η + 1 := fun y ↦ by
    have hp := hP_M 0 y
    rw [hderiv_surf y] at hp
    have htri : |A * y| ≤
        |A * y + B * deriv (fun s ↦ η₂ 0 s t) y| + |B * deriv (fun s ↦ η₂ 0 s t) y| := by
      have hsub : A * y = (A * y + B * deriv (fun s ↦ η₂ 0 s t) y) -
          B * deriv (fun s ↦ η₂ 0 s t) y := by ring
      calc |A * y| = |(A * y + B * deriv (fun s ↦ η₂ 0 s t) y) -
            B * deriv (fun s ↦ η₂ 0 s t) y| := by rw [← hsub]
        _ ≤ |A * y + B * deriv (fun s ↦ η₂ 0 s t) y| +
            |B * deriv (fun s ↦ η₂ 0 s t) y| := abs_sub _ _
    have hb_term : |B * deriv (fun s ↦ η₂ 0 s t) y| ≤ |B| * M_η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hη_M 0 y).le (abs_nonneg B)
    linarith
  have hA_zero : A = 0 := eq_zero_of_linear_plus_bounded (by positivity) hlin_bdd
  have hsum : Ω ^ 2 + β * a₂ t = 0 :=
    (mul_eq_zero.mp hA_zero).resolve_left (neg_ne_zero.mpr hρ₂.ne')
  field_simp [hβ]; linarith

/-! ### 1. Interfacial kinematic transfer and upper-layer velocity classification -/

section UpperLayerClassification

/-- Interfacial kinematic transfer (`arXiv:2307.08522v2`, Section 3, proof of Theorem 3.3):
combining Theorem 3.1 in the lower layer with bounded $y$-variation of $\eta_2$ and the upper-layer
surface pressure trace forces $a_2(t) = -\Omega^2/\beta$; subtracting the upper- and lower-layer
kinematic boundary conditions on $z = \eta_1(x, y, t)$ then yields
$\frac{2\Omega\Lambda_{2,1}}{\beta}\eta_{1y} = b_2(t) - \Lambda_{2,2} x + \Lambda_{2,1} y$, so
boundedness of $\eta_{1y}$ forces $\Lambda_2 = 0$, $b_2(t) = 0$, and
$u_2 = (-\Omega^2/\beta, 0, 0)$ throughout $\overline{D}_2(t)$. -/
theorem upperLayer_vorticity_and_transverse_velocity_eq_zero {Ω β R g ρ₁ ρ₂ d P_atm : ℝ}
    {Λ₁ Λ₂ : Vec3} {I : Set ℝ} {η₁ η₂ : ℝ → ℝ → ℝ → ℝ}
    {vel₁ vel₂ : Vec3 → ℝ → Vec3} {P₁ P₂ : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂)
    (hη₁_bdd : HasBoundedYDeriv η₁ I)
    (hη₂_bdd : HasBoundedYDeriv η₂ I)
    (hP₁_bdd : HasBoundedSurfacePressureYDeriv P₁ η₁ I)
    (hP₂_bdd : HasBoundedSurfacePressureYDeriv P₂ η₂ I) :
    Λ₂ = 0 ∧
    ∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t, vel₂ p t = spatialPos (-(Ω ^ 2 / β)) 0 0 := by
  obtain ⟨_, hvel₁, _⟩ := theorem1_lowerLayer_solution hflow.1 hη₁_bdd hP₁_bdd
  obtain ⟨a₂, b₂, hvel₂_struct⟩ := upperLayer_velocity_on_closure hflow
  obtain ⟨hlower, _, hη₂_cont, hη₁₂_lt, hEuler₂, _, _, hP₂_cont, hkin₁, hkin₂, _⟩ := hflow
  have hβ : β ≠ 0 := hlower.2.2.1
  have hη₁_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) := hlower.2.2.2.2.1
  have hη₁_gt : ∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t := hlower.2.2.2.2.2.1
  obtain ⟨α₀, γ₂, c₂, hquad₂⟩ := upperLayer_pressure_quadratic_on_closure hβ hEuler₂
    hη₁_cont hη₂_cont hη₁₂_lt hP₂_cont (fun t ht ↦ (hvel₂_struct t ht).1)
    (fun t ht ↦ (hvel₂_struct t ht).2.1)
    (fun t ht p hp ↦ (hvel₂_struct t ht).2.2.2 p ⟨hp.1.le, hp.2.le⟩)
  have ha₂_eq : ∀ t ∈ I, a₂ t = -(Ω ^ 2 / β) :=
    upperLayer_zonal_speed_eq hβ hEuler₂.1 hη₁₂_lt hquad₂ hη₂_bdd hP₂_bdd
  have hkin_diff : ∀ t ∈ I, ∀ x y : ℝ,
      (2 * Ω * Λ₂ 0 / β) * deriv (fun s ↦ η₁ x s t) y =
        b₂ t - Λ₂ 1 * x + Λ₂ 0 * y := by
    intro t ht x y
    let p_int : Vec3 := spatialPos x y (η₁ x y t)
    have hp_low : p_int ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t :=
      ⟨(hη₁_gt t ht x y).le, le_rfl⟩
    have hp_up : p_int ∈ layerClosure η₁ η₂ t := ⟨le_rfl, (hη₁₂_lt t ht x y).le⟩
    have hv1 := hvel₁ t ht p_int hp_low
    have hv2 := (hvel₂_struct t ht).2.2.2 p_int hp_up
    rw [ha₂_eq t ht] at hv2
    obtain ⟨_, _, _, hbc₁⟩ := hkin₁ t ht x y
    obtain ⟨_, _, _, hbc₂⟩ := hkin₂ t ht x y
    change deriv (fun s ↦ η₁ x y s) t +
      vel₁ p_int t 0 * deriv (fun s ↦ η₁ s y t) x +
      vel₁ p_int t 1 * deriv (fun s ↦ η₁ x s t) y = vel₁ p_int t 2 at hbc₁
    change deriv (fun s ↦ η₁ x y s) t +
      vel₂ p_int t 0 * deriv (fun s ↦ η₁ s y t) x +
      vel₂ p_int t 1 * deriv (fun s ↦ η₁ x s t) y = vel₂ p_int t 2 at hbc₂
    rw [hv1, spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two] at hbc₁
    rw [hv2, spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two] at hbc₂
    simp only [p_int, spatialPos_apply_zero, spatialPos_apply_one] at hbc₂
    linarith
  obtain ⟨t₀, ht₀⟩ := hlower.2.1
  obtain ⟨_, M₁, hM₁_pos, hM₁⟩ := hη₁_bdd t₀ ht₀
  have hΛ₂_1 : Λ₂ 1 = 0 := by
    apply eq_zero_of_linear_plus_bounded (C := |b₂ t₀| + |2 * Ω * Λ₂ 0 / β| * M₁ + 1)
      (by positivity)
    intro x
    have hk := hkin_diff t₀ ht₀ x 0
    have h1 : Λ₂ 1 * x = b₂ t₀ - (2 * Ω * Λ₂ 0 / β) * deriv (fun s ↦ η₁ x s t₀) 0 := by linarith
    have hb : |2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ x s t₀) 0| ≤
        |2 * Ω * Λ₂ 0 / β| * M₁ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₁ x 0).le (abs_nonneg _)
    calc |Λ₂ 1 * x| = |b₂ t₀ - 2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ x s t₀) 0| := by rw [h1]
      _ ≤ |b₂ t₀| + |2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ x s t₀) 0| := abs_sub _ _
      _ < |b₂ t₀| + |2 * Ω * Λ₂ 0 / β| * M₁ + 1 := by linarith
  have hΛ₂_0 : Λ₂ 0 = 0 := by
    apply eq_zero_of_linear_plus_bounded (C := |2 * Ω * Λ₂ 0 / β| * M₁ + |b₂ t₀| + 1)
      (by positivity)
    intro y
    have hk := hkin_diff t₀ ht₀ 0 y
    rw [hΛ₂_1] at hk
    have h0 : Λ₂ 0 * y = 2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ 0 s t₀) y - b₂ t₀ := by linarith
    have hb : |2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ 0 s t₀) y| ≤
        |2 * Ω * Λ₂ 0 / β| * M₁ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₁ 0 y).le (abs_nonneg _)
    calc |Λ₂ 0 * y| = |2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ 0 s t₀) y - b₂ t₀| := by rw [h0]
      _ ≤ |2 * Ω * Λ₂ 0 / β * deriv (fun s ↦ η₁ 0 s t₀) y| + |b₂ t₀| := abs_sub _ _
      _ < |2 * Ω * Λ₂ 0 / β| * M₁ + |b₂ t₀| + 1 := by linarith
  have hΛ₂_2 : Λ₂ 2 = 0 := (hvel₂_struct t₀ ht₀).2.2.1
  have hΛ₂_eq : Λ₂ = 0 := by ext i; fin_cases i <;> simp [hΛ₂_0, hΛ₂_1, hΛ₂_2]
  refine ⟨hΛ₂_eq, fun t ht p hp ↦ ?_⟩
  have hb₂_t : b₂ t = 0 := by
    have hk := hkin_diff t ht 0 0
    rw [hΛ₂_0, hΛ₂_1] at hk
    simp at hk
    exact hk.symm
  rw [(hvel₂_struct t ht).2.2.2 p hp, ha₂_eq t ht, hb₂_t, hΛ₂_0, hΛ₂_1]
  ext i; fin_cases i <;> simp

end UpperLayerClassification

/-! ### 2. Theorem 3.3 (two-layer solution) and Remark 3.4 ($\rho_1 = \rho_2$) -/

section TwoLayerAndEqualDensity

/-- Theorem 3.3 of `arXiv:2307.08522v2` (Section 3, lines 250–303): in a two-layer $\beta$-plane
constant-vorticity water wave flow with bounded $y$-derivatives of $\eta_1, \eta_2$ and of the
interfacial and free-surface pressure traces, both layers have vanishing vorticity
($\Lambda_1 = \Lambda_2 = 0$) and steady zonal velocity $u_1 = u_2 = (-\Omega^2/\beta, 0, 0)$, and
the pressures are
$$P_2(p, t) = -k \rho_2 (z - \eta_2(x, y, t)) + P_{\mathrm{atm}},$$
$$P_1(p, t) = -\rho_1 k z - (\rho_2 - \rho_1) k \eta_1(x, y, t) + \rho_2 k \eta_2(x, y, t) +
  P_{\mathrm{atm}},$$
where $k = \frac{2\Omega^3}{\beta} - \Omega^2 R + g$. -/
theorem theorem2_twoLayer_solution {Ω β R g ρ₁ ρ₂ d P_atm : ℝ} {Λ₁ Λ₂ : Vec3} {I : Set ℝ}
    {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {vel₁ vel₂ : Vec3 → ℝ → Vec3} {P₁ P₂ : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂)
    (hη₁_bdd : HasBoundedYDeriv η₁ I)
    (hη₂_bdd : HasBoundedYDeriv η₂ I)
    (hP₁_bdd : HasBoundedSurfacePressureYDeriv P₁ η₁ I)
    (hP₂_bdd : HasBoundedSurfacePressureYDeriv P₂ η₂ I) :
    (Λ₁ = 0 ∧ Λ₂ = 0) ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      vel₁ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      vel₂ p t = spatialPos (-(Ω ^ 2 / β)) 0 0) ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      P₂ p t = -pressureCoeffK Ω β R g * ρ₂ * (p 2 - η₂ (p 0) (p 1) t) + P_atm) ∧
    (∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = -ρ₁ * pressureCoeffK Ω β R g * p 2 -
        (ρ₂ - ρ₁) * pressureCoeffK Ω β R g * η₁ (p 0) (p 1) t +
        ρ₂ * pressureCoeffK Ω β R g * η₂ (p 0) (p 1) t + P_atm) := by
  obtain ⟨hΛ₁, hvel₁, c₁, hP₁_c⟩ := theorem1_lowerLayer_solution hflow.1 hη₁_bdd hP₁_bdd
  obtain ⟨hΛ₂, hvel₂⟩ := upperLayer_vorticity_and_transverse_velocity_eq_zero
    hflow hη₁_bdd hη₂_bdd hP₁_bdd hP₂_bdd
  obtain ⟨hlower, _, hη₂_cont, hη₁₂_lt, hEuler₂, _, _, hP₂_cont, _, _, hp_match, hp_atm⟩ := hflow
  have hβ : β ≠ 0 := hlower.2.2.1
  have hη₁_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ η₁ q.1 q.2.1 q.2.2) := hlower.2.2.2.2.1
  have hη₁_gt : ∀ t ∈ I, ∀ x y : ℝ, -d < η₁ x y t := hlower.2.2.2.2.2.1
  have hη₁_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₁ q.1 q.2 t := fun t ↦
    hη₁_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hη₂_slice : ∀ t : ℝ, Continuous fun q : ℝ × ℝ ↦ η₂ q.1 q.2 t := fun t ↦
    hη₂_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  obtain ⟨c₂, hP₂_c⟩ := zonalFlow_pressure_quadratic_on_layerClosure hEuler₂
    (fun t _ ↦ hη₁_slice t) (fun t _ ↦ hη₂_slice t) hη₁₂_lt hP₂_cont
    (fun t _ ↦ differentiableAt_const (-(Ω ^ 2 / β)))
    (fun t ht p hp ↦ hvel₂ t ht p ⟨hp.1.le, hp.2.le⟩)
  have hP₂_lin : ∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      P₂ p t = ρ₂ * (-pressureCoeffK Ω β R g * p 2 + c₂ t) := by
    intro t ht p hp
    rw [hP₂_c t ht p hp, deriv_const, pressureCoeffK_def]
    congr 1; field_simp [hβ]; ring
  have hP₂_exact : ∀ t ∈ I, ∀ p ∈ layerClosure η₁ η₂ t,
      P₂ p t = -pressureCoeffK Ω β R g * ρ₂ * (p 2 - η₂ (p 0) (p 1) t) + P_atm := by
    intro t ht p hp
    have hsurf_mem : spatialPos (p 0) (p 1) (η₂ (p 0) (p 1) t) ∈ layerClosure η₁ η₂ t :=
      ⟨(hη₁₂_lt t ht (p 0) (p 1)).le, le_rfl⟩
    have hsurf := hP₂_lin t ht _ hsurf_mem
    rw [hp_atm t ht (p 0) (p 1), spatialPos_apply_two] at hsurf
    have hp_eq := hP₂_lin t ht p hp
    linarith
  have hP₁_exact : ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = -ρ₁ * pressureCoeffK Ω β R g * p 2 -
        (ρ₂ - ρ₁) * pressureCoeffK Ω β R g * η₁ (p 0) (p 1) t +
        ρ₂ * pressureCoeffK Ω β R g * η₂ (p 0) (p 1) t + P_atm := by
    intro t ht p hp
    let p_int : Vec3 := spatialPos (p 0) (p 1) (η₁ (p 0) (p 1) t)
    have hint_low : p_int ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t :=
      ⟨(hη₁_gt t ht (p 0) (p 1)).le, le_rfl⟩
    have hint_up : p_int ∈ layerClosure η₁ η₂ t := ⟨le_rfl, (hη₁₂_lt t ht (p 0) (p 1)).le⟩
    have h1 := hP₁_c t ht p_int hint_low
    have h2 := hP₂_exact t ht p_int hint_up
    have hm : P₁ p_int t = P₂ p_int t := hp_match t ht (p 0) (p 1)
    simp only [p_int, spatialPos_apply_zero, spatialPos_apply_one, spatialPos_apply_two] at h1 h2
    have hp_eq := hP₁_c t ht p hp
    linarith
  exact ⟨⟨hΛ₁, hΛ₂⟩, hvel₁, hvel₂, hP₂_exact, hP₁_exact⟩

/-- Remark 3.4 of `arXiv:2307.08522v2` (Section 3, lines 305–307): when both fluid layers have the
same density ($\rho_1 = \rho_2$), the internal interface term $(\rho_2 - \rho_1) k \eta_1$ cancels
and the lower-layer pressure reduces to
$P_1(p, t) = -k \rho_1 (z - \eta_2(x, y, t)) + P_{\mathrm{atm}}$, depending only on depth $z$ and
the upper free surface $\eta_2$. -/
theorem remark33_equalDensity_twoLayer {Ω β R g ρ₁ ρ₂ d P_atm : ℝ} {Λ₁ Λ₂ : Vec3} {I : Set ℝ}
    {η₁ η₂ : ℝ → ℝ → ℝ → ℝ} {vel₁ vel₂ : Vec3 → ℝ → Vec3} {P₁ P₂ : Vec3 → ℝ → ℝ}
    (hflow : IsTwoLayerBetaPlaneFlow Ω β R g ρ₁ ρ₂ d P_atm Λ₁ Λ₂ I η₁ η₂ vel₁ vel₂ P₁ P₂)
    (hη₁_bdd : HasBoundedYDeriv η₁ I)
    (hη₂_bdd : HasBoundedYDeriv η₂ I)
    (hP₁_bdd : HasBoundedSurfacePressureYDeriv P₁ η₁ I)
    (hP₂_bdd : HasBoundedSurfacePressureYDeriv P₂ η₂ I)
    (hρ : ρ₁ = ρ₂) :
    ∀ t ∈ I, ∀ p ∈ layerClosure (fun _ _ _ ↦ -d) η₁ t,
      P₁ p t = -pressureCoeffK Ω β R g * ρ₁ * (p 2 - η₂ (p 0) (p 1) t) + P_atm := by
  obtain ⟨_, _, _, _, hP₁⟩ := theorem2_twoLayer_solution hflow hη₁_bdd hη₂_bdd hP₁_bdd hP₂_bdd
  intro t ht p hp
  rw [hP₁ t ht p hp, ← hρ]
  ring

end TwoLayerAndEqualDensity

end Papers.arxiv_2307_08522
end
