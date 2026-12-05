module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.MainTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Corollaries 1 and 2

This module formalizes Corollaries 1 and 2 in Section 4.2 of Schütz (`arXiv:2306.14825v1`)
under standard Lean axioms:

- **Corollary 1** (`coro1RHS`, `coro_1`): explicit formula for the
  mesoscopic Laplace-domain DSF $\tilde{S}^\ast(p, \omega) = \lim_{\varepsilon \to 0^+}
  \varepsilon^\chi \tilde{S}_\varepsilon(\varepsilon p, \varepsilon^\chi \omega)$, collapsing to
  $0$ in the relaxation regime $\chi > \mathring{\chi}$.
- **Time-integral scaling identities** (`mul_sCheckStar_zero_right`, `mul_sCheckStar_zero_left`,
  `inv_mul_sCheckStar_scalVarTildeU`, `inv_mul_sCheckStar_scalVarTildeU_eq_integral`): the three
  identities following `\label{cspm}` used to evaluate $\omega \to 0^+$ of $S^\diamond(p, \omega)$.
- **Corollary 2** (`coro2RHS`, `coro_2`): for $\chi > \mathring{\chi}$, the
  time-integrated mesoscopic DSF $\check{S}^\ast(p) = \lim_{\varepsilon \to 0^+}
  \varepsilon^{\mathring{\chi}} \int_0^\infty S_\varepsilon(\varepsilon p, \tau)\,\mathrm{d}\tau$
  and the zero-frequency limit $\lim_{\omega \to 0^+} S^\diamond(p, \omega)$ both equal
  `coro2RHS K g D κ s p`.

## Main declarations

- `Papers.arxiv_2306_14825.coro1RHS`, `Papers.arxiv_2306_14825.coro1RHS_def`,
  `Papers.arxiv_2306_14825.coro_1`
- `Papers.arxiv_2306_14825.mul_sCheckStar_zero_right`,
  `Papers.arxiv_2306_14825.mul_sCheckStar_zero_left`,
  `Papers.arxiv_2306_14825.inv_mul_sCheckStar_scalVarTildeU`,
  `Papers.arxiv_2306_14825.inv_mul_sCheckStar_scalVarTildeU_eq_integral`
- `Papers.arxiv_2306_14825.coro2RHS`, `Papers.arxiv_2306_14825.coro2RHS_def`,
  `Papers.arxiv_2306_14825.coro_2`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- Corollary 1 (`\label{Coro:1}`, lines 1727–1755): `coro1RHS`, `coro_1`.
- Corollary 2 (`\label{Coro:2}`, lines 1757–1795):
  `mul_sCheckStar_zero_right`, `mul_sCheckStar_zero_left`, `inv_mul_sCheckStar_scalVarTildeU`,
  `inv_mul_sCheckStar_scalVarTildeU_eq_integral`, `coro2RHS`, `coro_2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Corollary 1 -/

section CorollaryOne

/-- Right-hand side of `\label{DSFcoro1}` in Corollary 1 for $\tilde{S}^\ast(p, \omega)$. -/
def coro1RHS (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) : ℝ :=
  let u₁ := scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω
  let u₂ := scalVarTildeU D 2 p ω
  (K / Real.sqrt (2 * Real.pi)) / ω *
    if χ < chiRing (3 / 2 + κ) 2 then 1
    else if χ = chiRing (3 / 2 + κ) 2 then
      if 3 / 2 + κ < 2 then sTildeStar (3 / 2) 2 s u₁ 0
      else if 3 / 2 + κ = 2 then sTildeStar (3 / 2) 2 s u₁ u₂
      else sTildeStar (3 / 2) 2 s 0 u₂
    else 0

/-- Definitional expansion of `coro1RHS`. -/
theorem coro1RHS_def (K g D κ χ : ℝ) (s : ℝ → ℝ → ℝ) (p ω : ℝ) :
    coro1RHS K g D κ χ s p ω =
      (K / Real.sqrt (2 * Real.pi)) / ω *
        if χ < chiRing (3 / 2 + κ) 2 then 1
        else if χ = chiRing (3 / 2 + κ) 2 then
          if 3 / 2 + κ < 2 then
            sTildeStar (3 / 2) 2 s (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω) 0
          else if 3 / 2 + κ = 2 then
            sTildeStar (3 / 2) 2 s (scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω)
              (scalVarTildeU D 2 p ω)
          else sTildeStar (3 / 2) 2 s 0 (scalVarTildeU D 2 p ω)
        else 0 := by rfl

/-- **Corollary 1**: mesoscopic Fourier-Laplace DSF limit
$\tilde{S}^\ast(p, \omega) = \lim_{\varepsilon \to 0^+} \varepsilon^\chi
\tilde{S}_\varepsilon(\varepsilon p, \varepsilon^\chi \omega)$, vanishing identically for
$\chi > \mathring{\chi}$. -/
theorem coro_1 {K D g κ χ p ω M : ℝ} {s : ℝ → ℝ → ℝ}
    {S sε : ℝ → ℝ → ℝ → ℝ} {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hs_init : s 0 0 = 1)
    (hsε_cont : ∀ ε > 0, Continuous (Function.uncurry (sε ε)))
    (hs_lim : ∀ u v, Tendsto (fun q : ℝ × ℝ × ℝ ↦ sε q.1 q.2.1 q.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hM : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ M)
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_int : chiRing (3 / 2 + κ) 2 < χ → 3 / 2 + κ ≤ 2 →
      IntegrableOn (fun τ ↦ b₁ ((scalVarTildeU (Real.sqrt 2 * |g|) (3 / 2) p ω * τ) ^
        (1 / (3 / 2 : ℝ)))) (Set.Ioi 0))
    (hb₂_int : chiRing (3 / 2 + κ) 2 < χ → 2 ≤ 3 / 2 + κ →
      IntegrableOn (fun τ ↦ b₂ ((scalVarTildeU D 2 p ω * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hscale : ∀ ε > 0, ∀ t > 0, S ε (ε * p) t =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) *
            scalVarU (Real.sqrt 2 * |g|) (3 / 2) p (ε ^ χ * t))
          (ε ^ ((2 - χ) / 2) * scalVarU D 2 p (ε ^ χ * t))) :
    Tendsto (fun ε ↦ ε ^ χ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω))
      (𝓝[>] (0 : ℝ)) (𝓝 (coro1RHS K g D κ χ s p ω)) ∧
      mesoscopicDSFLap χ S p ω = coro1RHS K g D κ χ s p ω := by
  have hdiam := (sDiamondLap_theo_1 hD hg hp hω hs_init hsε_cont hs_lim hM hb₁_bound hb₂_bound
    hb₁_int hb₂_int hscale).1
  have htend : Tendsto
      (fun ε ↦ ε ^ χ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω))
      (𝓝[>] (0 : ℝ)) (𝓝 (coro1RHS K g D κ χ s p ω)) := by
    rcases lt_trichotomy χ (chiRing (3 / 2 + κ) 2) with hlt | heq | hgt
    · have hθ : thetaRing χ (3 / 2 + κ) 2 = χ := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using hlt.le)
      have hrhs : sDiamondTheo1RHS K g D κ χ s p ω = coro1RHS K g D κ χ s p ω := by
        rw [sDiamondTheo1RHS_def, coro1RHS_def, sTildeDiamond_lt hlt]
        simp only [eq_true hlt, ite_true]
      simpa only [hθ, hrhs] using hdiam
    · have hθ : thetaRing χ (3 / 2 + κ) 2 = χ := by
        rw [thetaRing_def]
        exact min_eq_left (by simpa [chiRing_def] using heq.le)
      have hrhs : sDiamondTheo1RHS K g D κ χ s p ω = coro1RHS K g D κ χ s p ω := by
        rw [sDiamondTheo1RHS_def, coro1RHS_def, sTildeDiamond_def, heq]
        simp only [lt_self_iff_false, ite_false, ite_true]
      simpa only [hθ, hrhs] using hdiam
    · have hrhs : coro1RHS K g D κ χ s p ω = 0 := by
        rw [coro1RHS_def]
        simp only [eq_false (not_lt_of_gt hgt), eq_false (ne_of_gt hgt), ite_false, mul_zero]
      rw [hrhs]
      have hpow_pos : 0 < χ - thetaRing χ (3 / 2 + κ) 2 := by
        rw [thetaRing_def, chiRing_def] at *
        have hmin : min (3 / 2 + κ) 2 ≤ χ := by simpa [chiRing_def] using hgt.le
        rw [min_eq_right hmin]
        simpa [chiRing_def] using sub_pos.mpr hgt
      have hpow_lim : Tendsto (fun ε : ℝ ↦ ε ^ (χ - thetaRing χ (3 / 2 + κ) 2))
          (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hpow_pos
      have heq_fun : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ε ^ χ * LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω) =
            ε ^ (χ - thetaRing χ (3 / 2 + κ) 2) *
              (ε ^ thetaRing χ (3 / 2 + κ) 2 *
                LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω)) := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
        rw [← mul_assoc, ← Real.rpow_add hε_pos, sub_add_cancel]
      have hmul : Tendsto (fun ε : ℝ ↦
            ε ^ (χ - thetaRing χ (3 / 2 + κ) 2) *
              (ε ^ thetaRing χ (3 / 2 + κ) 2 *
                LaplaceTransform.realLaplaceTransform (S ε (ε * p)) (ε ^ χ * ω)))
          (𝓝[>] (0 : ℝ)) (𝓝 (0 * sDiamondTheo1RHS K g D κ χ s p ω)) :=
        hpow_lim.mul hdiam
      rw [zero_mul] at hmul
      exact hmul.congr' (heq_fun.mono fun _ h ↦ h.symm)
  exact ⟨htend, by rw [mesoscopicDSFLap_def]; exact htend.limUnder_eq⟩

end CorollaryOne

/-! ### Scaling identities for $\check{s}^\ast$ and Corollary 2 -/

section CorollaryTwo

/-- Identity $x \check{s}^\ast(x, 0) = \check{s}^\ast(1, 0)$ for $x > 0$. -/
theorem mul_sCheckStar_zero_right {z₁ z₂ x : ℝ} {s : ℝ → ℝ → ℝ}
    (hx : 0 < x) :
    x * sCheckStar z₁ z₂ s x 0 = sCheckStar z₁ z₂ s 1 0 := by
  rw [sCheckStar_def, sCheckStar_def]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := x)
    (fun τ ↦ s (τ ^ (1 / z₁)) ((0 * τ) ^ (1 / z₂))) hx
  simp only [mul_zero, zero_mul, smul_eq_mul] at hsub
  have hmul : x * ∫ τ in Set.Ioi (0 : ℝ), s ((x * τ) ^ (1 / z₁)) (0 ^ (1 / z₂)) =
      x * (x⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), s (τ ^ (1 / z₁)) (0 ^ (1 / z₂))) :=
    congrArg (x * ·) hsub
  have hleft : x * (x⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), s (τ ^ (1 / z₁)) (0 ^ (1 / z₂))) =
      ∫ τ in Set.Ioi (0 : ℝ), s (τ ^ (1 / z₁)) (0 ^ (1 / z₂)) := by
    field_simp [hx.ne']
  have hcongr_rhs : (∫ τ in Set.Ioi (0 : ℝ), s (τ ^ (1 / z₁)) (0 ^ (1 / z₂))) =
      ∫ τ in Set.Ioi (0 : ℝ), s ((1 * τ) ^ (1 / z₁)) ((0 * τ) ^ (1 / z₂)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    simp only [one_mul, zero_mul]
  calc x * ∫ τ in Set.Ioi (0 : ℝ), s ((x * τ) ^ (1 / z₁)) ((0 * τ) ^ (1 / z₂))
      = x * ∫ τ in Set.Ioi (0 : ℝ), s ((x * τ) ^ (1 / z₁)) (0 ^ (1 / z₂)) := by
          simp only [zero_mul]
    _ = ∫ τ in Set.Ioi (0 : ℝ), s (τ ^ (1 / z₁)) (0 ^ (1 / z₂)) := hmul.trans hleft
    _ = ∫ τ in Set.Ioi (0 : ℝ), s ((1 * τ) ^ (1 / z₁)) ((0 * τ) ^ (1 / z₂)) := hcongr_rhs

/-- Identity $y \check{s}^\ast(0, y) = \check{s}^\ast(0, 1)$ for $y > 0$. -/
theorem mul_sCheckStar_zero_left {z₁ z₂ y : ℝ} {s : ℝ → ℝ → ℝ}
    (hy : 0 < y) :
    y * sCheckStar z₁ z₂ s 0 y = sCheckStar z₁ z₂ s 0 1 := by
  let s' : ℝ → ℝ → ℝ := fun v u ↦ s u v
  have h := mul_sCheckStar_zero_right (z₁ := z₂) (z₂ := z₁) (x := y) (s := s') hy
  simpa only [sCheckStar_def, s'] using h

/-- Identity $\omega^{-1} \check{s}^\ast(\tilde{u}_1, \tilde{u}_2) =
\check{s}^\ast(l_1 |p|^{z_1}, l_2 |p|^{z_2})$ for $\omega > 0$. -/
theorem inv_mul_sCheckStar_scalVarTildeU {z₁ z₂ l₁ l₂ p ω : ℝ} {s : ℝ → ℝ → ℝ}
    (hω : 0 < ω) :
    ω⁻¹ * sCheckStar z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
      sCheckStar z₁ z₂ s (l₁ * |p| ^ z₁) (l₂ * |p| ^ z₂) := by
  rw [sCheckStar_def, sCheckStar_def, scalVarTildeU_def, scalVarTildeU_def]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ω)
    (fun τ ↦ s (((l₁ * |p| ^ z₁ / ω) * τ) ^ (1 / z₁)) (((l₂ * |p| ^ z₂ / ω) * τ) ^ (1 / z₂)))
    hω
  simp only [mul_zero, smul_eq_mul] at hsub
  have hcongr : (∫ τ in Set.Ioi (0 : ℝ),
        s (((l₁ * |p| ^ z₁ / ω) * (ω * τ)) ^ (1 / z₁))
          (((l₂ * |p| ^ z₂ / ω) * (ω * τ)) ^ (1 / z₂))) =
      ∫ τ in Set.Ioi (0 : ℝ), s ((l₁ * |p| ^ z₁ * τ) ^ (1 / z₁)) ((l₂ * |p| ^ z₂ * τ) ^ (1 / z₂)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ by
      rw [show (l₁ * |p| ^ z₁ / ω) * (ω * τ) = l₁ * |p| ^ z₁ * τ by field_simp [hω.ne'],
        show (l₂ * |p| ^ z₂ / ω) * (ω * τ) = l₂ * |p| ^ z₂ * τ by field_simp [hω.ne']]
  rw [← hsub, hcongr]

/-- Explicit integral representation following `\label{cspm}` (line 1790 of Schütz):
$\omega^{-1} \check{s}^\ast(\tilde{u}_1, \tilde{u}_2) = \int_0^\infty s(|p|(l_1 \tau)^{1/z_1},
|p|(l_2 \tau)^{1/z_2})\,\mathrm{d}\tau$ for $l_1, l_2 \ge 0$, $z_1, z_2 \neq 0$, and $\omega > 0$.
-/
theorem inv_mul_sCheckStar_scalVarTildeU_eq_integral {z₁ z₂ l₁ l₂ p ω : ℝ} {s : ℝ → ℝ → ℝ}
    (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hω : 0 < ω) :
    ω⁻¹ * sCheckStar z₁ z₂ s (scalVarTildeU l₁ z₁ p ω) (scalVarTildeU l₂ z₂ p ω) =
      ∫ τ in Set.Ioi (0 : ℝ), s (|p| * (l₁ * τ) ^ (1 / z₁)) (|p| * (l₂ * τ) ^ (1 / z₂)) := by
  rw [inv_mul_sCheckStar_scalVarTildeU hω, sCheckStar_def]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  have h1 : (l₁ * |p| ^ z₁ * τ) ^ (1 / z₁) = |p| * (l₁ * τ) ^ (1 / z₁) := by
    rw [show l₁ * |p| ^ z₁ * τ = |p| ^ z₁ * (l₁ * τ) by ring,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg p) z₁) (mul_nonneg hl₁ hτpos.le),
      ← Real.rpow_mul (abs_nonneg p), mul_one_div_cancel hz₁, Real.rpow_one]
  have h2 : (l₂ * |p| ^ z₂ * τ) ^ (1 / z₂) = |p| * (l₂ * τ) ^ (1 / z₂) := by
    rw [show l₂ * |p| ^ z₂ * τ = |p| ^ z₂ * (l₂ * τ) by ring,
      Real.mul_rpow (Real.rpow_nonneg (abs_nonneg p) z₂) (mul_nonneg hl₂ hτpos.le),
      ← Real.rpow_mul (abs_nonneg p), mul_one_div_cancel hz₂, Real.rpow_one]
  rw [h1, h2]

/-- Right-hand side of `\label{DSFcoro2}` in Corollary 2 for the time-integrated mesoscopic DSF
$\check{S}^\ast(p)$. -/
def coro2RHS (K g D κ : ℝ) (s : ℝ → ℝ → ℝ) (p : ℝ) : ℝ :=
  (K / Real.sqrt (2 * Real.pi)) *
    if 3 / 2 + κ < 2 then
      sCheckStar (3 / 2) 2 s 1 0 / (Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ))
    else if 3 / 2 + κ = 2 then
      sCheckStar (3 / 2) 2 s (Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ)) (D * |p| ^ (2 : ℝ))
    else
      sCheckStar (3 / 2) 2 s 0 1 / (D * |p| ^ (2 : ℝ))

/-- Definitional expansion of `coro2RHS`. -/
theorem coro2RHS_def (K g D κ : ℝ) (s : ℝ → ℝ → ℝ) (p : ℝ) :
    coro2RHS K g D κ s p =
      (K / Real.sqrt (2 * Real.pi)) *
        if 3 / 2 + κ < 2 then
          sCheckStar (3 / 2) 2 s 1 0 / (Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ))
        else if 3 / 2 + κ = 2 then
          sCheckStar (3 / 2) 2 s (Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ)) (D * |p| ^ (2 : ℝ))
        else
          sCheckStar (3 / 2) 2 s 0 1 / (D * |p| ^ (2 : ℝ)) := by rfl

/-- Exact $\omega$-independence of `sDiamondTheo1RHS K g D κ χ s p ω` for $\omega > 0$ when
$\chi > \mathring{\chi}$. -/
theorem sDiamondTheo1RHS_eq_coro2RHS {K g D κ χ p ω : ℝ} {s : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hω : 0 < ω)
    (hχ : chiRing (3 / 2 + κ) 2 < χ) :
    sDiamondTheo1RHS K g D κ χ s p ω = coro2RHS K g D κ s p := by
  rw [sDiamondTheo1RHS_def, coro2RHS_def, div_eq_mul_one_div, mul_assoc]
  have hpabs : 0 < |p| := abs_pos.mpr hp
  set l₁ := Real.sqrt 2 * |g|
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  congr 1
  rcases lt_trichotomy (3 / 2 + κ) 2 with hlt | heq | hgt
  · rw [sTildeDiamond_gt_lt hχ hlt]
    simp only [eq_true hlt, ite_true]
    set x := scalVarTildeU l₁ (3 / 2) p ω
    have hx : 0 < x := by dsimp [x]; rw [scalVarTildeU_def]; positivity
    have hmul := mul_sCheckStar_zero_right (z₁ := 3 / 2) (z₂ := 2) (s := s) hx
    have hden : ω * x = l₁ * |p| ^ (3 / 2 : ℝ) := by
      dsimp [x]
      rw [scalVarTildeU_def]
      field_simp [hω.ne']
    calc (1 / ω) * sCheckStar (3 / 2) 2 s x 0
        = (x * sCheckStar (3 / 2) 2 s x 0) / (ω * x) := by field_simp [hω.ne', hx.ne']
      _ = sCheckStar (3 / 2) 2 s 1 0 / (l₁ * |p| ^ (3 / 2 : ℝ)) := by rw [hmul, hden]
  · rw [sTildeDiamond_gt_eq hχ heq, ite_eq_right (not_lt_of_ge heq.symm.le),
      ite_eq_left heq, one_div]
    exact inv_mul_sCheckStar_scalVarTildeU (z₁ := 3 / 2) (z₂ := 2) (l₁ := l₁) (l₂ := D)
      (p := p) (s := s) hω
  · rw [sTildeDiamond_gt_gt hχ hgt]
    simp only [eq_false (not_lt_of_gt hgt), eq_false (ne_of_gt hgt), ite_false]
    set y := scalVarTildeU D 2 p ω
    have hy : 0 < y := by dsimp [y]; rw [scalVarTildeU_def]; positivity
    have hmul := mul_sCheckStar_zero_left (z₁ := 3 / 2) (z₂ := 2) (s := s) hy
    have hden : ω * y = D * |p| ^ (2 : ℝ) := by
      dsimp [y]
      rw [scalVarTildeU_def]
      field_simp [hω.ne']
    calc (1 / ω) * sCheckStar (3 / 2) 2 s 0 y
        = (y * sCheckStar (3 / 2) 2 s 0 y) / (ω * y) := by field_simp [hω.ne', hy.ne']
      _ = sCheckStar (3 / 2) 2 s 0 1 / (D * |p| ^ (2 : ℝ)) := by rw [hmul, hden]

/-- **Corollary 2**: for $\chi > \mathring{\chi}$, both the
zero-frequency limit $\lim_{\omega \to 0^+} S^\diamond(p, \omega)$ and the direct rescaled time
integral $\lim_{\varepsilon \to 0^+} \varepsilon^{\mathring{\chi}} \int_0^\infty
S_\varepsilon(\varepsilon p, \tau)\,\mathrm{d}\tau$ equal `coro2RHS K g D κ s p`. -/
theorem coro_2 {K D g κ χ p : ℝ} {s : ℝ → ℝ → ℝ} {S sε : ℝ → ℝ → ℝ → ℝ}
    {b₁ b₂ : ℝ → ℝ}
    (hD : 0 < D) (hg : g ≠ 0) (hp : p ≠ 0) (hχ : chiRing (3 / 2 + κ) 2 < χ)
    (hsε_cont : ∀ ε > 0, Continuous (Function.uncurry (sε ε)))
    (hs_lim : ∀ u v, Tendsto (fun q : ℝ × ℝ × ℝ ↦ sε q.1 q.2.1 q.2.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v)))
    (hb₁_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|)
    (hb₂_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|)
    (hb₁_int : 3 / 2 + κ ≤ 2 →
      IntegrableOn (fun τ ↦ b₁ ((Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ) * τ) ^ (1 / (3 / 2 : ℝ))))
        (Set.Ioi 0))
    (hb₂_int : 2 ≤ 3 / 2 + κ →
      IntegrableOn (fun τ ↦ b₂ ((D * |p| ^ (2 : ℝ) * τ) ^ (1 / (2 : ℝ)))) (Set.Ioi 0))
    (hscale : ∀ ε > 0, ∀ t > 0, S ε (ε * p) t =
      (K / Real.sqrt (2 * Real.pi)) *
        sε ε (ε ^ ((3 / 2 + κ - χ) / (3 / 2)) *
            scalVarU (Real.sqrt 2 * |g|) (3 / 2) p (ε ^ χ * t))
          (ε ^ ((2 - χ) / 2) * scalVarU D 2 p (ε ^ χ * t))) :
    Tendsto (fun ω ↦ sDiamondTheo1RHS K g D κ χ s p ω) (𝓝[>] (0 : ℝ))
        (𝓝 (coro2RHS K g D κ s p)) ∧
      Tendsto (fun ε ↦ ε ^ chiRing (3 / 2 + κ) 2 * ∫ τ in Set.Ioi (0 : ℝ), S ε (ε * p) τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (coro2RHS K g D κ s p)) := by
  have hω_lim : Tendsto (fun ω ↦ sDiamondTheo1RHS K g D κ χ s p ω) (𝓝[>] (0 : ℝ))
      (𝓝 (coro2RHS K g D κ s p)) := by
    refine tendsto_const_nhds.congr' (eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono ?_)
    intro ω hω
    exact (sDiamondTheo1RHS_eq_coro2RHS hD hg hp hω hχ).symm
  refine ⟨hω_lim, ?_⟩
  set χ₁ := 3 / 2 + κ
  set χ₂ := (2 : ℝ)
  set χ₀ := chiRing χ₁ χ₂
  set l₁ := Real.sqrt 2 * |g|
  set l₂ := D
  have hl₁ : 0 < l₁ := by dsimp [l₁]; positivity
  have hpabs : 0 < |p| := abs_pos.mpr hp
  set F : ℝ → ℝ → ℝ := fun ε σ ↦
    (K / Real.sqrt (2 * Real.pi)) *
      sε ε ((ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)))
        ((ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))
  have hF_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ χ₀ * (∫ τ in Set.Ioi (0 : ℝ), S ε (ε * p) τ) =
        ∫ σ in Set.Ioi (0 : ℝ), F ε σ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
    have hpow_pos : 0 < ε ^ (-χ₀) := Real.rpow_pos_of_pos hε_pos (-χ₀)
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi (a := (0 : ℝ)) (b := ε ^ (-χ₀))
      (fun τ ↦ S ε (ε * p) τ) hpow_pos
    simp only [mul_zero, smul_eq_mul] at hsub
    have heq_int : (∫ σ in Set.Ioi (0 : ℝ), S ε (ε * p) (ε ^ (-χ₀) * σ)) =
        ∫ σ in Set.Ioi (0 : ℝ), F ε σ := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
      have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
      have ht : 0 < ε ^ (-χ₀) * σ := mul_pos hpow_pos hσpos
      rw [hscale ε hε_pos (ε ^ (-χ₀) * σ) ht]
      have harg1 : ε ^ ((χ₁ - χ) / (3 / 2)) * scalVarU l₁ (3 / 2) p (ε ^ χ * (ε ^ (-χ₀) * σ)) =
          (ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)) := by
        rw [scalVarU_def, div_eq_mul_one_div, Real.rpow_mul hε_pos.le,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        have hε_exp : ε ^ (χ₁ - χ) * ε ^ χ * ε ^ (-χ₀) = ε ^ (χ₁ - χ₀) := by
          rw [← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]
          congr 1
          ring
        calc ε ^ (χ₁ - χ) * (l₁ * |p| ^ (3 / 2 : ℝ) * (ε ^ χ * (ε ^ (-χ₀) * σ)))
            = (ε ^ (χ₁ - χ) * ε ^ χ * ε ^ (-χ₀)) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ := by ring
          _ = ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ := by rw [hε_exp]
      have harg2 : ε ^ ((χ₂ - χ) / 2) * scalVarU l₂ 2 p (ε ^ χ * (ε ^ (-χ₀) * σ)) =
          (ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)) := by
        rw [scalVarU_def, div_eq_mul_one_div, Real.rpow_mul hε_pos.le,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        have hε_exp : ε ^ (χ₂ - χ) * ε ^ χ * ε ^ (-χ₀) = ε ^ (χ₂ - χ₀) := by
          rw [← Real.rpow_add hε_pos, ← Real.rpow_add hε_pos]
          congr 1
          ring
        calc ε ^ (χ₂ - χ) * (l₂ * |p| ^ (2 : ℝ) * (ε ^ χ * (ε ^ (-χ₀) * σ)))
            = (ε ^ (χ₂ - χ) * ε ^ χ * ε ^ (-χ₀)) * (l₂ * |p| ^ (2 : ℝ)) * σ := by ring
          _ = ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ := by rw [hε_exp]
      rw [harg1, harg2]
    have hneg : (ε ^ (-χ₀))⁻¹ = ε ^ χ₀ := by rw [← Real.rpow_neg hε_pos.le, neg_neg]
    rw [hneg] at hsub
    exact hsub.symm.trans heq_int
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc : Continuous (fun σ : ℝ ↦
        (K / Real.sqrt (2 * Real.pi)) *
          (Function.uncurry (sε ε))
            ((ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)),
              (ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))) := by
      refine continuous_const.mul ((hsε_cont ε hε).comp (Continuous.prodMk ?_ ?_))
      · exact (by fun_prop : Continuous fun σ : ℝ ↦
            ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ).rpow_const
          (fun _ ↦ Or.inr (by norm_num))
      · exact (by fun_prop : Continuous fun σ : ℝ ↦
            ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ).rpow_const
          (fun _ ↦ Or.inr (by norm_num))
    exact hc.aestronglyMeasurable
  have hsub_tendsto : ∀ (g_lim bound : ℝ → ℝ),
      IntegrableOn bound (Set.Ioi 0) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ σ ∂(volume.restrict (Set.Ioi 0)), ‖F ε σ‖ ≤ bound σ) →
      (∀ σ ∈ Set.Ioi (0 : ℝ), Tendsto (fun ε ↦ F ε σ) (𝓝[>] (0 : ℝ)) (𝓝 (g_lim σ))) →
      Tendsto (fun ε ↦ ε ^ χ₀ * ∫ τ in Set.Ioi (0 : ℝ), S ε (ε * p) τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ σ in Set.Ioi (0 : ℝ), g_lim σ)) := by
    intro g_lim bound hbi hbd hpt
    refine Tendsto.congr' (hF_eq.mono fun ε h ↦ h.symm) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas hbd hbi ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hpt)
  have harg_zero : ∀ {c a σ z : ℝ}, 0 < c → 0 < z →
      Tendsto (fun ε : ℝ ↦ (ε ^ c * a * σ) ^ (1 / z)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro c a σ z hc hz
    have hmul : Tendsto (fun ε : ℝ ↦ ε ^ c * a * σ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hr :=
        (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).rpow_const_nhds_zero hc
      simpa using (hr.mul_const a).mul_const σ
    exact hmul.rpow_const_nhds_zero (one_div_pos.mpr hz)
  set C : ℝ := |K / Real.sqrt (2 * Real.pi)|
  rcases lt_trichotomy χ₁ χ₂ with hlt | heq | hgt
  · have hχ₀_eq : χ₀ = χ₁ := by dsimp [χ₀]; rw [chiRing_def]; exact min_eq_left hlt.le
    have hdiff_pos : 0 < χ₂ - χ₀ := sub_pos.mpr (hχ₀_eq ▸ hlt)
    have hrhs_eq : coro2RHS K g D κ s p =
        ∫ σ in Set.Ioi (0 : ℝ), (K / Real.sqrt (2 * Real.pi)) *
          s ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ))) 0 := by
      have hlt' : 3 / 2 + κ < 2 := hlt
      rw [coro2RHS_def]
      simp only [eq_true hlt', ite_true]
      have hmul := mul_sCheckStar_zero_right (z₁ := 3 / 2) (z₂ := 2) (s := s)
        (x := l₁ * |p| ^ (3 / 2 : ℝ)) (by positivity)
      have hdiv : sCheckStar (3 / 2) 2 s 1 0 / (Real.sqrt 2 * |g| * |p| ^ (3 / 2 : ℝ)) =
          sCheckStar (3 / 2) 2 s (l₁ * |p| ^ (3 / 2 : ℝ)) 0 := by
        have hne : l₁ * |p| ^ (3 / 2 : ℝ) ≠ 0 := by positivity
        change sCheckStar (3 / 2) 2 s 1 0 / (l₁ * |p| ^ (3 / 2 : ℝ)) =
          sCheckStar (3 / 2) 2 s (l₁ * |p| ^ (3 / 2 : ℝ)) 0
        rw [← hmul]
        field_simp [hne]
      rw [hdiv, sCheckStar_def, MeasureTheory.integral_const_mul]
      refine congrArg ((K / Real.sqrt (2 * Real.pi)) * ·)
        (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_)
      simp only [zero_mul, Real.zero_rpow (by norm_num : (1 / (2 : ℝ)) ≠ 0)]
    rw [hrhs_eq]
    refine hsub_tendsto _ (fun σ ↦ C * b₁ ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ))))
      ((hb₁_int hlt.le).const_mul C) ?_ fun σ _ ↦ ?_
    · filter_upwards [hb₁_bound] with ε hb₁ε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
      have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
      have hnn : 0 ≤ (l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)) :=
        Real.rpow_nonneg
          (mul_nonneg (mul_nonneg hl₁.le (Real.rpow_nonneg (abs_nonneg p) _)) hσpos.le) _
      simp only [F, hχ₀_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hb := hb₁ε ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))
        ((ε ^ (χ₂ - χ₁) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))
      rwa [abs_of_nonneg hnn] at hb
    · have hu1 : Tendsto (fun ε : ℝ ↦
            (ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))) := by
        simp only [hχ₀_eq, sub_self, Real.rpow_zero, one_mul]
        exact tendsto_const_nhds
      have hu2 := harg_zero (a := l₂ * |p| ^ (2 : ℝ)) (σ := σ) (z := 2) hdiff_pos two_pos
      have hs0 := (hs_lim ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ))) 0).comp
        (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, Function.comp_def, id_eq] using tendsto_const_nhds.mul hs0
  · have hχ₀_1 : χ₀ = χ₁ := by dsimp [χ₀]; rw [chiRing_def, heq, min_self]
    have hχ₀_2 : χ₀ = χ₂ := hχ₀_1.trans heq
    have hrhs_eq : coro2RHS K g D κ s p =
        ∫ σ in Set.Ioi (0 : ℝ), (K / Real.sqrt (2 * Real.pi)) *
          s ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))
            ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ))) := by
      have heq' : 3 / 2 + κ = 2 := heq
      rw [coro2RHS_def]
      simp only [eq_false heq'.not_lt, eq_true heq', ite_false, ite_true, sCheckStar_def,
        MeasureTheory.integral_const_mul]
      rfl
    rw [hrhs_eq]
    refine hsub_tendsto _ (fun σ ↦ C * b₁ ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ))))
      ((hb₁_int heq.le).const_mul C) ?_ fun σ _ ↦ ?_
    · filter_upwards [hb₁_bound] with ε hb₁ε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
      have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
      have hnn : 0 ≤ (l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)) :=
        Real.rpow_nonneg
          (mul_nonneg (mul_nonneg hl₁.le (Real.rpow_nonneg (abs_nonneg p) _)) hσpos.le) _
      simp only [F, hχ₀_1, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hb := hb₁ε ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))
        ((ε ^ (χ₂ - χ₁) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))
      rwa [abs_of_nonneg hnn] at hb
    · have hu1 : Tendsto (fun ε : ℝ ↦
            (ε ^ (χ₁ - χ₀) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))) := by
        simp only [hχ₀_1, sub_self, Real.rpow_zero, one_mul]
        exact tendsto_const_nhds
      have hu2 : Tendsto (fun ε : ℝ ↦
            (ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)))) := by
        simp only [hχ₀_2, sub_self, Real.rpow_zero, one_mul]
        exact tendsto_const_nhds
      have hs0 := (hs_lim ((l₁ * |p| ^ (3 / 2 : ℝ) * σ) ^ (1 / (3 / 2 : ℝ)))
          ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)))).comp
        (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, Function.comp_def, id_eq] using tendsto_const_nhds.mul hs0
  · have hχ₀_eq : χ₀ = χ₂ := by dsimp [χ₀]; rw [chiRing_def]; exact min_eq_right hgt.le
    have hdiff_pos : 0 < χ₁ - χ₀ := sub_pos.mpr (hχ₀_eq ▸ hgt)
    have hrhs_eq : coro2RHS K g D κ s p =
        ∫ σ in Set.Ioi (0 : ℝ), (K / Real.sqrt (2 * Real.pi)) *
          s 0 ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ))) := by
      have hgt' : 2 < 3 / 2 + κ := hgt
      rw [coro2RHS_def]
      simp only [eq_false (not_lt_of_gt hgt'), eq_false (ne_of_gt hgt'), ite_false]
      have hmul := mul_sCheckStar_zero_left (z₁ := 3 / 2) (z₂ := 2) (s := s)
        (y := l₂ * |p| ^ (2 : ℝ)) (by positivity)
      have hdiv : sCheckStar (3 / 2) 2 s 0 1 / (D * |p| ^ (2 : ℝ)) =
          sCheckStar (3 / 2) 2 s 0 (l₂ * |p| ^ (2 : ℝ)) := by
        have hne : l₂ * |p| ^ (2 : ℝ) ≠ 0 := by positivity
        change sCheckStar (3 / 2) 2 s 0 1 / (l₂ * |p| ^ (2 : ℝ)) =
          sCheckStar (3 / 2) 2 s 0 (l₂ * |p| ^ (2 : ℝ))
        rw [← hmul]
        field_simp [hne]
      rw [hdiv, sCheckStar_def, MeasureTheory.integral_const_mul]
      refine congrArg ((K / Real.sqrt (2 * Real.pi)) * ·)
        (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun σ _ ↦ ?_)
      simp only [zero_mul, Real.zero_rpow (by norm_num : (1 / (3 / 2 : ℝ)) ≠ 0)]
    rw [hrhs_eq]
    refine hsub_tendsto _ (fun σ ↦ C * b₂ ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ))))
      ((hb₂_int hgt.le).const_mul C) ?_ fun σ _ ↦ ?_
    · filter_upwards [hb₂_bound] with ε hb₂ε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun σ hσ ↦ ?_)
      have hσpos : 0 < σ := Set.mem_Ioi.mp hσ
      have hnn : 0 ≤ (l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)) :=
        Real.rpow_nonneg
          (mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg (abs_nonneg p) _)) hσpos.le) _
      simp only [F, hχ₀_eq, sub_self, Real.rpow_zero, one_mul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hb := hb₂ε ((ε ^ (χ₁ - χ₂) * (l₁ * |p| ^ (3 / 2 : ℝ)) * σ) ^ (1 / (3 / 2 : ℝ)))
        ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)))
      rwa [abs_of_nonneg hnn] at hb
    · have hu1 := harg_zero (a := l₁ * |p| ^ (3 / 2 : ℝ)) (σ := σ) (z := 3 / 2)
        hdiff_pos (by norm_num)
      have hu2 : Tendsto (fun ε : ℝ ↦
            (ε ^ (χ₂ - χ₀) * (l₂ * |p| ^ (2 : ℝ)) * σ) ^ (1 / (2 : ℝ)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)))) := by
        simp only [hχ₀_eq, sub_self, Real.rpow_zero, one_mul]
        exact tendsto_const_nhds
      have hs0 := (hs_lim 0 ((l₂ * |p| ^ (2 : ℝ) * σ) ^ (1 / (2 : ℝ)))).comp
        (tendsto_id.prodMk (hu1.prodMk_nhds hu2))
      simpa only [F, Function.comp_def, id_eq] using tendsto_const_nhds.mul hs0

end CorollaryTwo

end Papers.arxiv_2306_14825

end

end
