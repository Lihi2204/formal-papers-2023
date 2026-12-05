module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jingcheng Lu and Eitan Tadmor, "Revisting high-resolution schemes with van Albada slope limiter",
arXiv:2304.00437 (v1), https://arxiv.org/abs/2304.00437. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitTVD
public import Papers.arxiv_2304_00437.CentralSchemes
public import Papers.arxiv_2304_00437.Limiters
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Semi-Discrete MUSCL–van Albada Incremental Decomposition and Periodic TVD Stability

Formalization of the incremental decomposition and periodic semi-discrete non-staggered MUSCL TVD
theory with the smooth van Albada slope limiter from Section 3.2.2 of Lu and Tadmor
(arXiv:2304.00437v1):

1. **Generalized MUSCL spatial operator and incremental decomposition (`ℤ`)**:
   `musclVanAlbadaRHS`, flux consistency `musclVanAlbadaRHS_consistent`, incremental
   coefficients `musclIncC` and `musclIncD`,
   telescoping decomposition `musclVanAlbadaRHS_eq_incremental`, nonnegativity for
   monotone-antitone fluxes, and uniform $(1 + \sqrt{2}/2) L$ bounds from Lemma 3.1.
2. **Periodic semi-discrete TVD stability and global ODE existence (`Fin N`)**:
   convexity `convexOn_periodicTotalVariation` of `NumericalAnalysis.periodicTotalVariation`,
   periodic operator `musclVanAlbadaRHSPeriodic` and coefficients `musclIncCPeriodic`,
   `musclIncDPeriodic`, right-hand total-variation dissipation
   `hasDerivWithinAt_periodicTotalVariation_musclVanAlbada` and nonpositivity
   `hasDerivWithinAt_periodicTotalVariation_musclVanAlbada_le_zero`, antitone total variation
   `periodicTotalVariation_musclVanAlbada_antitone`, global Lipschitz
   flow `exists_global_solution_musclVanAlbadaPeriodic`, and a non-constant ODE witness.

## Source correspondence

Corresponds to `Lu+Tadmor-VA_limiter-r.tex` (arXiv:2304.00437v1),
Section 3.2.2. The proof notation in
the source writes $\Delta x_j$ and $\Delta x_{j+1}$ despite the uniform spacing $\Delta x$ in
`\label{eq:generalized MUSCL scheme}`; the formalization uses the uniform spacing `dx`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00437

open NumericalAnalysis (periodicNext periodicPrev periodicTotalVariation)
open NumericalAnalysis.FiniteVolume

/-! ### 1. Generalized MUSCL Scheme and Incremental Decomposition on `ℤ` -/

section ScalarHelpers

private lemma inc_left_factor_sign {d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    (0 < d → 0 < d + (1 / 2 : ℝ) * δ) ∧ (d < 0 → d + (1 / 2 : ℝ) * δ < 0) := by
  have hsqrt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  exact ⟨fun hd ↦ by
      have hlo : -(Real.sqrt 2 * d) ≤ δ := (abs_le.mp (by simpa [abs_of_pos hd] using hδ)).1
      nlinarith,
    fun hd ↦ by
      have hhi : δ ≤ Real.sqrt 2 * (-d) := (abs_le.mp (by simpa [abs_of_neg hd] using hδ)).2
      nlinarith⟩

private lemma inc_right_factor_sign {d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    (0 < d → 0 < d - (1 / 2 : ℝ) * δ) ∧ (d < 0 → d - (1 / 2 : ℝ) * δ < 0) := by
  have h := inc_left_factor_sign (d := d) (δ := -δ) (by simpa [abs_neg] using hδ)
  exact ⟨fun hd ↦ by linarith [h.1 hd], fun hd ↦ by linarith [h.2 hd]⟩

private lemma abs_add_half_le {d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    |d + (1 / 2 : ℝ) * δ| ≤ (1 + Real.sqrt 2 / 2) * |d| := by
  calc |d + (1 / 2 : ℝ) * δ| ≤ |d| + |(1 / 2 : ℝ) * δ| := abs_add_le _ _
    _ = |d| + (1 / 2 : ℝ) * |δ| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    _ ≤ |d| + (1 / 2 : ℝ) * (Real.sqrt 2 * |d|) := by gcongr
    _ = (1 + Real.sqrt 2 / 2) * |d| := by ring

private lemma incC_scalar_nonneg {F : ℝ → ℝ → ℝ} (hF : ∀ v, Monotone (fun w ↦ F w v))
    {a v d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    0 ≤ (F (a + (d + (1 / 2 : ℝ) * δ)) v - F a v) / d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (hF v (by linarith [(inc_left_factor_sign hδ).2 hd]))) hd.le
  · simp
  · exact div_nonneg (sub_nonneg.mpr (hF v (by linarith [(inc_left_factor_sign hδ).1 hd]))) hd.le

private lemma incD_scalar_nonneg {F : ℝ → ℝ → ℝ} (hF : ∀ u, Antitone (fun w ↦ F u w))
    {u b d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    0 ≤ -(F u (b + (d - (1 / 2 : ℝ) * δ)) - F u b) / d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · exact div_nonneg_of_nonpos (by linarith [hF u (show b + (d - (1 / 2 : ℝ) * δ) ≤ b by
      linarith [(inc_right_factor_sign hδ).2 hd])]) hd.le
  · simp
  · exact div_nonneg (by linarith [hF u (show b ≤ b + (d - (1 / 2 : ℝ) * δ) by
      linarith [(inc_right_factor_sign hδ).1 hd])]) hd.le

private lemma abs_incC_scalar_le {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    {a v d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    |(F (a + (d + (1 / 2 : ℝ) * δ)) v - F a v) / d| ≤ (1 + Real.sqrt 2 / 2) * L₁ := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip 1 0 0)
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [div_zero, abs_zero]; positivity
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hd)]
    calc |F (a + (d + (1 / 2 : ℝ) * δ)) v - F a v|
        ≤ L₁ * |(a + (d + (1 / 2 : ℝ) * δ)) - a| := hLip _ _ _
      _ = L₁ * |d + (1 / 2 : ℝ) * δ| := by ring_nf
      _ ≤ L₁ * ((1 + Real.sqrt 2 / 2) * |d|) := mul_le_mul_of_nonneg_left (abs_add_half_le hδ) hL₁
      _ = (1 + Real.sqrt 2 / 2) * L₁ * |d| := by ring

private lemma abs_incD_scalar_le {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    {u b d δ : ℝ} (hδ : |δ| ≤ Real.sqrt 2 * |d|) :
    |-(F u (b + (d - (1 / 2 : ℝ) * δ)) - F u b) / d| ≤ (1 + Real.sqrt 2 / 2) * L₂ := by
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip 0 1 0)
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [div_zero, abs_zero]; positivity
  · have harg : |d - (1 / 2 : ℝ) * δ| ≤ (1 + Real.sqrt 2 / 2) * |d| := by
      simpa [sub_eq_add_neg] using abs_add_half_le (d := d) (δ := -δ) (by simpa [abs_neg] using hδ)
    rw [abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hd)]
    calc |F u (b + (d - (1 / 2 : ℝ) * δ)) - F u b|
        ≤ L₂ * |(b + (d - (1 / 2 : ℝ) * δ)) - b| := hLip _ _ _
      _ = L₂ * |d - (1 / 2 : ℝ) * δ| := by ring_nf
      _ ≤ L₂ * ((1 + Real.sqrt 2 / 2) * |d|) := mul_le_mul_of_nonneg_left harg hL₂
      _ = (1 + Real.sqrt 2 / 2) * L₂ * |d| := by ring

private lemma flux_diff_eq_incremental (F : ℝ → ℝ → ℝ) {u0 u1 u2 s0 s1 s2 : ℝ}
    (hs01 : |s1 - s0| ≤ Real.sqrt 2 * |u1 - u0|) (hs12 : |s2 - s1| ≤ Real.sqrt 2 * |u2 - u1|) :
    F (u1 + (1 / 2 : ℝ) * s1) (u2 - (1 / 2 : ℝ) * s2) -
        F (u0 + (1 / 2 : ℝ) * s0) (u1 - (1 / 2 : ℝ) * s1) =
      ((F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1) -
          F (u0 + (1 / 2 : ℝ) * s0) (u1 - (1 / 2 : ℝ) * s1)) / (u1 - u0)) * (u1 - u0) -
        (-(F (u1 + (1 / 2 : ℝ) * s1) (u2 - (1 / 2 : ℝ) * s2) -
            F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1)) / (u2 - u1)) * (u2 - u1) := by
  have hC : ((F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1) -
        F (u0 + (1 / 2 : ℝ) * s0) (u1 - (1 / 2 : ℝ) * s1)) / (u1 - u0)) * (u1 - u0) =
      F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1) -
        F (u0 + (1 / 2 : ℝ) * s0) (u1 - (1 / 2 : ℝ) * s1) := by
    by_cases h01 : u1 - u0 = 0
    · rw [h01, abs_zero, mul_zero] at hs01
      simp [sub_eq_zero.mp h01, sub_eq_zero.mp (abs_nonpos_iff.mp hs01)]
    · exact div_mul_cancel₀ _ h01
  have hD : (-(F (u1 + (1 / 2 : ℝ) * s1) (u2 - (1 / 2 : ℝ) * s2) -
        F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1)) / (u2 - u1)) * (u2 - u1) =
      -(F (u1 + (1 / 2 : ℝ) * s1) (u2 - (1 / 2 : ℝ) * s2) -
          F (u1 + (1 / 2 : ℝ) * s1) (u1 - (1 / 2 : ℝ) * s1)) := by
    by_cases h12 : u2 - u1 = 0
    · rw [h12, abs_zero, mul_zero] at hs12
      simp [sub_eq_zero.mp h12, sub_eq_zero.mp (abs_nonpos_iff.mp hs12)]
    · exact div_mul_cancel₀ _ h12
  rw [hC, hD]; ring

/-- Right-hand Dini sign selector `s ∈ {-1, 1}` for `|d|` given value `d` and right derivative
`d'`. -/
protected noncomputable def tvRightSign (d d' : ℝ) : ℝ :=
  if 0 < d then 1 else if d < 0 then -1 else if 0 ≤ d' then 1 else -1

/-- `tvRightSign d d'` takes values strictly in `{1, -1}`. -/
protected theorem tvRightSign_eq_one_or_neg_one (d d' : ℝ) :
    arxiv_2304_00437.tvRightSign d d' = 1 ∨ arxiv_2304_00437.tvRightSign d d' = -1 := by
  dsimp only [arxiv_2304_00437.tvRightSign]; split_ifs <;> simp

/-- `tvRightSign d d' ^ 2 = 1`. -/
protected theorem tvRightSign_sq (d d' : ℝ) : arxiv_2304_00437.tvRightSign d d' ^ 2 = 1 := by
  rcases arxiv_2304_00437.tvRightSign_eq_one_or_neg_one d d' with h | h <;> simp [h]

/-- Multiplying `tvRightSign d d'` by `d` yields `|d|`. -/
protected theorem tvRightSign_mul_self (d d' : ℝ) :
    arxiv_2304_00437.tvRightSign d d' * d = |d| := by
  dsimp only [arxiv_2304_00437.tvRightSign]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp [hd, not_lt.mpr hd.le, abs_of_neg hd]
  · simp
  · simp [hd, abs_of_pos hd]

/-- Pointwise algebraic identity used in summation by parts for total-variation dissipation. -/
protected theorem ibp_pointwise_identity {s0 s1 C0 D1 d0 d1 : ℝ}
    (hs0 : s0 ^ 2 = 1) (hs1 : s1 ^ 2 = 1) (hm0 : s0 * d0 = |d0|) (hm1 : s1 * d1 = |d1|) :
    (1 - s0 * s1) * (C0 * |d0| + D1 * |d1|) =
      -(s0 * (D1 * d1) - s0 * (C0 * d0) - s1 * (D1 * d1) + s1 * (C0 * d0)) := by
  rw [← hm0, ← hm1]
  have h0 : (1 - s0 * s1) * s0 = s0 - s1 := by linear_combination -s1 * hs0
  have h1 : (1 - s0 * s1) * s1 = s1 - s0 := by linear_combination -s0 * hs1
  linear_combination (C0 * d0) * h0 + (D1 * d1) * h1

/-- Right-hand derivative of `τ ↦ |g τ|` on `Set.Ici t` from
`HasDerivWithinAt g g' (Set.Ici t) t`. -/
protected theorem hasDerivWithinAt_abs_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {g' t : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ici t) t) :
    HasDerivWithinAt (fun τ ↦ |g τ|)
      (arxiv_2304_00437.tvRightSign (g t) g' * g') (Set.Ici t) t := by
  rcases lt_trichotomy (g t) 0 with hgt | hgt | hgt
  · have hev : ∀ᶠ τ in nhdsWithin t (Set.Ici t), |g τ| = -g τ := by
      filter_upwards [hg.continuousWithinAt (Iio_mem_nhds hgt)] with τ hτ; exact abs_of_neg hτ
    simpa [arxiv_2304_00437.tvRightSign, hgt, not_lt.mpr hgt.le] using
      hg.neg.congr_of_eventuallyEq hev (by simp [abs_of_neg hgt])
  · have habs_slope : Filter.Tendsto (fun τ ↦ |slope g t τ|)
        (nhdsWithin t (Set.Ici t \ {t})) (nhds |g'|) :=
      (continuous_abs.tendsto g').comp (hasDerivWithinAt_iff_tendsto_slope.mp hg)
    have hev : ∀ᶠ τ in nhdsWithin t (Set.Ici t \ {t}),
        slope (fun s ↦ |g s|) t τ = |slope g t τ| := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hpos : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne hτ.1 (Ne.symm hτ.2))
      rw [slope_def_field, slope_def_field, hgt, abs_zero, sub_zero, sub_zero, abs_div,
        abs_of_pos hpos]
    have hres : HasDerivWithinAt (fun τ ↦ |g τ|) |g'| (Set.Ici t) t :=
      hasDerivWithinAt_iff_tendsto_slope.mpr (habs_slope.congr' (hev.mono fun _ h ↦ h.symm))
    have hsign : arxiv_2304_00437.tvRightSign (g t) g' * g' = |g'| := by
      dsimp only [arxiv_2304_00437.tvRightSign]; rw [hgt]; simp only [lt_irrefl, ↓reduceIte]
      rcases le_total 0 g' with hg' | hg'
      · simp [hg', abs_of_nonneg hg']
      · rcases eq_or_lt_of_le hg' with rfl | hlt <;> simp_all [abs_of_neg]
    rwa [hsign]
  · have hev : ∀ᶠ τ in nhdsWithin t (Set.Ici t), |g τ| = g τ := by
      filter_upwards [hg.continuousWithinAt (Ioi_mem_nhds hgt)] with τ hτ; exact abs_of_pos hτ
    simpa [arxiv_2304_00437.tvRightSign, hgt] using
      hg.congr_of_eventuallyEq hev (by simp [abs_of_pos hgt])

/-- A continuous function on `[t₀, t₁]` with a nonpositive right-hand derivative at every
`t ∈ [t₀, t₁)` satisfies `G t₁ ≤ G t₀`. -/
protected theorem antitone_of_nonpos_right_deriv {G : ℝ → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hcont : ContinuousOn G (Set.Icc t₀ t₁))
    (hright : ∀ t ∈ Set.Ico t₀ t₁, ∃ g' ≤ 0, HasDerivWithinAt G g' (Set.Ici t) t) :
    G t₁ ≤ G t₀ := by
  classical
  choose g' hg'_nonpos hg'_deriv using hright
  exact image_le_of_deriv_right_le_deriv_boundary
    (f := G) (f' := fun t ↦ if ht_mem : t ∈ Set.Ico t₀ t₁ then g' t ht_mem else 0)
    (B := fun _ ↦ G t₀) (B' := fun _ ↦ 0)
    hcont (fun t ht_mem ↦ by simpa [ht_mem] using hg'_deriv t ht_mem)
    le_rfl continuousOn_const (fun t _ ↦ (hasDerivAt_const t _).hasDerivWithinAt)
    (fun t ht_mem ↦ by simpa [ht_mem] using hg'_nonpos t ht_mem) ⟨ht, le_rfl⟩

end ScalarHelpers

section IntIncremental

local notation "uL" => musclReconLeftState
local notation "uR" => musclReconRightState
local notation "va" => vanAlbadaSlope

/-- Semi-discrete right-hand side of the generalized scalar MUSCL scheme with van Albada slope
limiter on `ℤ`:
$-\frac{1}{\Delta x}\bigl[F(u^-_{j+1/2}, u^+_{j+1/2}) - F(u^-_{j-1/2}, u^+_{j-1/2})\bigr]$. -/
noncomputable def musclVanAlbadaRHS (F : ℝ → ℝ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  -(1 / dx) * (F (uL u (va u) j) (uR u (va u) j) - F (uL u (va u) (j - 1)) (uR u (va u) (j - 1)))
theorem musclVanAlbadaRHS_def (F : ℝ → ℝ → ℝ) (dx : ℝ) (u : ℤ → ℝ) :
    musclVanAlbadaRHS F dx u = fun j ↦ musclVanAlbadaRHS F dx u j := rfl
@[simp, grind =] theorem musclVanAlbadaRHS_apply (F : ℝ → ℝ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclVanAlbadaRHS F dx u j = -(1 / dx) *
      (F (uL u (va u) j) (uR u (va u) j) - F (uL u (va u) (j - 1)) (uR u (va u) (j - 1))) := rfl
/-- A spatially constant state has zero MUSCL–van Albada right-hand side on `ℤ`. -/
theorem musclVanAlbadaRHS_const (F : ℝ → ℝ → ℝ) (dx c : ℝ) (j : ℤ) :
    musclVanAlbadaRHS F dx (fun _ ↦ c) j = 0 := by
  simp [musclVanAlbadaRHS_apply, musclReconLeftState_def, musclReconRightState_def]
/-- Consistency of `musclVanAlbadaRHS` under flux consistency $F(u, u) = f(u)$: at a spatially
constant state $u \equiv c$, both reconstructed
interface fluxes reduce to $f(c)$ and the semi-discrete right-hand side vanishes. -/
theorem musclVanAlbadaRHS_consistent {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ u : ℝ, F u u = f u) (dx c : ℝ) (j : ℤ) :
    musclVanAlbadaRHS F dx (fun _ ↦ c) j = 0 := by
  simp [musclVanAlbadaRHS_apply, musclReconLeftState_def, musclReconRightState_def, hF]

/-- Incremental left-flux coefficient $C_{j+1/2}$ on `ℤ` (totalized to `0` at zero jump). -/
noncomputable def musclIncC (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (F (uL u (va u) (j + 1)) (uR u (va u) j) - F (uL u (va u) j) (uR u (va u) j)) / (u (j + 1) - u j)
theorem musclIncC_def (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) :
    musclIncC F u = fun j ↦ musclIncC F u j := rfl
@[simp, grind =] theorem musclIncC_apply (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclIncC F u j = (F (uL u (va u) (j + 1)) (uR u (va u) j) -
      F (uL u (va u) j) (uR u (va u) j)) / (u (j + 1) - u j) := rfl
/-- On a spatially constant state, `musclIncC` vanishes. -/
theorem musclIncC_const (F : ℝ → ℝ → ℝ) (c : ℝ) (j : ℤ) :
    musclIncC F (fun _ ↦ c) j = 0 := by simp [musclIncC_apply]

/-- Incremental right-flux coefficient $D_{j+1/2}$ on `ℤ` (totalized to `0` at zero jump). -/
noncomputable def musclIncD (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  -(F (uL u (va u) j) (uR u (va u) j) - F (uL u (va u) j) (uR u (va u) (j - 1))) / (u (j + 1) - u j)
theorem musclIncD_def (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) :
    musclIncD F u = fun j ↦ musclIncD F u j := rfl
@[simp, grind =] theorem musclIncD_apply (F : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclIncD F u j = -(F (uL u (va u) j) (uR u (va u) j) -
      F (uL u (va u) j) (uR u (va u) (j - 1))) / (u (j + 1) - u j) := rfl
/-- On a spatially constant state, `musclIncD` vanishes. -/
theorem musclIncD_const (F : ℝ → ℝ → ℝ) (c : ℝ) (j : ℤ) :
    musclIncD F (fun _ ↦ c) j = 0 := by simp [musclIncD_apply]

private lemma musclReconLeftState_succ_eq (u : ℤ → ℝ) (j : ℤ) :
    uL u (va u) (j + 1) = uL u (va u) j +
      ((u (j + 1) - u j) + (1 / 2 : ℝ) * (va u (j + 1) - va u j)) := by
  rw [musclReconLeftState_def, musclReconLeftState_def]; ring

private lemma musclReconRightState_self_eq (u : ℤ → ℝ) (j : ℤ) :
    uR u (va u) j = uR u (va u) (j - 1) +
      ((u (j + 1) - u j) - (1 / 2 : ℝ) * (va u (j + 1) - va u j)) := by
  rw [musclReconRightState_def, musclReconRightState_def, sub_add_cancel]; ring

/-- Exact incremental form of the semi-discrete MUSCL–van Albada operator on `ℤ`. -/
theorem musclVanAlbadaRHS_eq_incremental (F : ℝ → ℝ → ℝ) (dx : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    musclVanAlbadaRHS F dx u j =
      -(1 / dx) * musclIncC F u (j - 1) * (u j - u (j - 1)) +
        (1 / dx) * musclIncD F u j * (u (j + 1) - u j) := by
  have hs01 : |va u j - va u (j - 1)| ≤ Real.sqrt 2 * |u j - u (j - 1)| := by
    simpa [sub_add_cancel] using abs_vanAlbadaSlope_sub_le u (j - 1)
  have h := flux_diff_eq_incremental F hs01 (abs_vanAlbadaSlope_sub_le u j)
  rw [musclVanAlbadaRHS_apply, musclIncC_apply, musclIncD_apply, sub_add_cancel]
  simp only [musclReconLeftState_def, musclReconRightState_def, sub_add_cancel] at h ⊢
  rw [h]; ring

/-- Nonnegativity of `musclIncC` whenever `F` is monotone in its first argument. -/
theorem musclIncC_nonneg {F : ℝ → ℝ → ℝ} (hF : ∀ v, Monotone (fun w ↦ F w v))
    (u : ℤ → ℝ) (j : ℤ) : 0 ≤ musclIncC F u j := by
  rw [musclIncC_apply, musclReconLeftState_succ_eq]
  exact incC_scalar_nonneg hF (abs_vanAlbadaSlope_sub_le u j)

/-- Nonnegativity of `musclIncD` whenever `F` is antitone in its second argument. -/
theorem musclIncD_nonneg {F : ℝ → ℝ → ℝ} (hF : ∀ u, Antitone (fun w ↦ F u w))
    (u : ℤ → ℝ) (j : ℤ) : 0 ≤ musclIncD F u j := by
  rw [musclIncD_apply, musclReconRightState_self_eq]
  exact incD_scalar_nonneg hF (abs_vanAlbadaSlope_sub_le u j)

/-- Nonnegativity of `musclIncC` from a nonnegative partial derivative $\partial_u F \ge 0$. -/
theorem musclIncC_nonneg_of_hasDerivAt {F : ℝ → ℝ → ℝ} {Fu : ℝ → ℝ → ℝ}
    (hFu : ∀ w v, HasDerivAt (fun x ↦ F x v) (Fu w v) w ∧ 0 ≤ Fu w v)
    (u : ℤ → ℝ) (j : ℤ) : 0 ≤ musclIncC F u j :=
  musclIncC_nonneg (fun v ↦ monotone_of_hasDerivAt_nonneg (fun w ↦ (hFu w v).1)
    (fun w ↦ (hFu w v).2)) u j

/-- Nonnegativity of `musclIncD` from a nonpositive partial derivative $\partial_v F \le 0$. -/
theorem musclIncD_nonneg_of_hasDerivAt {F : ℝ → ℝ → ℝ} {Fv : ℝ → ℝ → ℝ}
    (hFv : ∀ u w, HasDerivAt (fun y ↦ F u y) (Fv u w) w ∧ Fv u w ≤ 0)
    (u : ℤ → ℝ) (j : ℤ) : 0 ≤ musclIncD F u j :=
  musclIncD_nonneg (fun x ↦ antitone_of_hasDerivAt_nonpos (fun w ↦ (hFv x w).1)
    (fun w ↦ (hFv x w).2)) u j

/-- Absolute bound `|musclIncC F u j| ≤ (1 + Real.sqrt 2 / 2) * L₁`. -/
theorem abs_musclIncC_le {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|) (u : ℤ → ℝ) (j : ℤ) :
    |musclIncC F u j| ≤ (1 + Real.sqrt 2 / 2) * L₁ := by
  rw [musclIncC_apply, musclReconLeftState_succ_eq]
  exact abs_incC_scalar_le hLip (abs_vanAlbadaSlope_sub_le u j)

/-- Upper bound `musclIncC F u j ≤ (1 + Real.sqrt 2 / 2) * L₁`. -/
theorem musclIncC_le {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|) (u : ℤ → ℝ) (j : ℤ) :
    musclIncC F u j ≤ (1 + Real.sqrt 2 / 2) * L₁ :=
  (le_abs_self _).trans (abs_musclIncC_le hLip u j)

/-- Absolute bound `|musclIncD F u j| ≤ (1 + Real.sqrt 2 / 2) * L₂`. -/
theorem abs_musclIncD_le {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|) (u : ℤ → ℝ) (j : ℤ) :
    |musclIncD F u j| ≤ (1 + Real.sqrt 2 / 2) * L₂ := by
  rw [musclIncD_apply, musclReconRightState_self_eq]
  exact abs_incD_scalar_le hLip (abs_vanAlbadaSlope_sub_le u j)

/-- Upper bound `musclIncD F u j ≤ (1 + Real.sqrt 2 / 2) * L₂`. -/
theorem musclIncD_le {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|) (u : ℤ → ℝ) (j : ℤ) :
    musclIncD F u j ≤ (1 + Real.sqrt 2 / 2) * L₂ :=
  (le_abs_self _).trans (abs_musclIncD_le hLip u j)

end IntIncremental

/-! ### 2. Periodic Semi-Discrete TVD Stability on `Fin N` and Global ODE Existence -/

section PeriodicSemiDiscrete

/-- Convexity of `NumericalAnalysis.periodicTotalVariation` on `Fin N → ℝ`. -/
theorem convexOn_periodicTotalVariation {N : ℕ} [NeZero N] :
    ConvexOn ℝ Set.univ (periodicTotalVariation (N := N)) := by
  have hterm : ∀ j : Fin N,
      ConvexOn ℝ Set.univ (fun u : Fin N → ℝ ↦ |u (periodicNext j) - u j|) := fun j ↦ by
    let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u (periodicNext j) - u j
        map_add' := fun u v ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun c u ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    convert (convexOn_norm convex_univ).comp_linearMap L using 1
    · simp
    · funext u; simp [L, Real.norm_eq_abs]
  have hsum : ∀ s : Finset (Fin N),
      ConvexOn ℝ Set.univ (fun u : Fin N → ℝ ↦ ∑ j ∈ s, |u (periodicNext j) - u j|) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using (convexOn_const (0 : ℝ) convex_univ :
        ConvexOn ℝ Set.univ (fun _ : Fin N → ℝ ↦ (0 : ℝ)))
    | insert a s ha ih =>
      rw [show (fun u : Fin N → ℝ ↦ ∑ j ∈ insert a s, |u (periodicNext j) - u j|) =
          (fun u : Fin N → ℝ ↦ |u (periodicNext a) - u a|) +
            (fun u : Fin N → ℝ ↦ ∑ j ∈ s, |u (periodicNext j) - u j|) by
        funext u; simp [Finset.sum_insert ha]]
      exact (hterm a).add ih
  rw [show (periodicTotalVariation (N := N)) = fun u ↦ ∑ j : Fin N, |u (periodicNext j) - u j| from
    funext NumericalAnalysis.periodicTotalVariation_def]
  exact hsum Finset.univ

/-- Periodic left reconstructed interface state $u^-_{j+1/2} = u_j + \frac{1}{2} u'_j$. -/
noncomputable def musclReconLeftStatePeriodic {N : ℕ} (u u' : Fin N → ℝ) (j : Fin N) : ℝ :=
  u j + (1 / 2 : ℝ) * u' j
theorem musclReconLeftStatePeriodic_def {N : ℕ} (u u' : Fin N → ℝ) :
    musclReconLeftStatePeriodic u u' = fun j ↦ musclReconLeftStatePeriodic u u' j := rfl
@[simp, grind =] theorem musclReconLeftStatePeriodic_apply {N : ℕ} (u u' : Fin N → ℝ)
    (j : Fin N) : musclReconLeftStatePeriodic u u' j = u j + (1 / 2 : ℝ) * u' j := rfl

/-- Periodic right reconstructed interface state
$u^+_{j+1/2} = u_{j+1} - \frac{1}{2} u'_{j+1}$. -/
noncomputable def musclReconRightStatePeriodic {N : ℕ} [NeZero N] (u u' : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  u (periodicNext j) - (1 / 2 : ℝ) * u' (periodicNext j)
theorem musclReconRightStatePeriodic_def {N : ℕ} [NeZero N] (u u' : Fin N → ℝ) :
    musclReconRightStatePeriodic u u' = fun j ↦ musclReconRightStatePeriodic u u' j := rfl
@[simp, grind =] theorem musclReconRightStatePeriodic_apply {N : ℕ} [NeZero N]
    (u u' : Fin N → ℝ) (j : Fin N) :
    musclReconRightStatePeriodic u u' j =
      u (periodicNext j) - (1 / 2 : ℝ) * u' (periodicNext j) := rfl

local notation "uLP" => musclReconLeftStatePeriodic
local notation "uRP" => musclReconRightStatePeriodic
local notation "vaP" => vanAlbadaSlopePeriodic

/-- Semi-discrete right-hand side of the generalized scalar MUSCL scheme with van Albada limiter
on `Fin N`. -/
noncomputable def musclVanAlbadaRHSPeriodic {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (dx : ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  -(1 / dx) * (F (uLP u (vaP u) j) (uRP u (vaP u) j) -
    F (uLP u (vaP u) (periodicPrev j)) (uRP u (vaP u) (periodicPrev j)))
theorem musclVanAlbadaRHSPeriodic_def {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (dx : ℝ)
    (u : Fin N → ℝ) :
    musclVanAlbadaRHSPeriodic F dx u = fun j ↦ musclVanAlbadaRHSPeriodic F dx u j := rfl
@[simp, grind =] theorem musclVanAlbadaRHSPeriodic_apply {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (dx : ℝ) (u : Fin N → ℝ) (j : Fin N) :
    musclVanAlbadaRHSPeriodic F dx u j = -(1 / dx) * (F (uLP u (vaP u) j) (uRP u (vaP u) j) -
      F (uLP u (vaP u) (periodicPrev j)) (uRP u (vaP u) (periodicPrev j))) := rfl
/-- A spatially constant state has zero periodic MUSCL–van Albada right-hand side. -/
theorem musclVanAlbadaRHSPeriodic_const {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (dx c : ℝ)
    (j : Fin N) : musclVanAlbadaRHSPeriodic F dx (fun _ ↦ c) j = 0 := by
  simp [musclVanAlbadaRHSPeriodic_apply]

/-- Periodic incremental left-flux coefficient $C_{j+1/2}$ on `Fin N`. -/
noncomputable def musclIncCPeriodic {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (F (uLP u (vaP u) (periodicNext j)) (uRP u (vaP u) j) -
    F (uLP u (vaP u) j) (uRP u (vaP u) j)) / (u (periodicNext j) - u j)
theorem musclIncCPeriodic_def {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (u : Fin N → ℝ) :
    musclIncCPeriodic F u = fun j ↦ musclIncCPeriodic F u j := rfl
@[simp, grind =] theorem musclIncCPeriodic_apply {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    musclIncCPeriodic F u j = (F (uLP u (vaP u) (periodicNext j)) (uRP u (vaP u) j) -
      F (uLP u (vaP u) j) (uRP u (vaP u) j)) / (u (periodicNext j) - u j) := rfl
/-- On a spatially constant state, `musclIncCPeriodic` vanishes. -/
theorem musclIncCPeriodic_const {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (c : ℝ) (j : Fin N) :
    musclIncCPeriodic F (fun _ ↦ c) j = 0 := by simp [musclIncCPeriodic_apply]

/-- Periodic incremental right-flux coefficient $D_{j+1/2}$ on `Fin N`. -/
noncomputable def musclIncDPeriodic {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  -(F (uLP u (vaP u) j) (uRP u (vaP u) j) -
    F (uLP u (vaP u) j) (uRP u (vaP u) (periodicPrev j))) / (u (periodicNext j) - u j)
theorem musclIncDPeriodic_def {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (u : Fin N → ℝ) :
    musclIncDPeriodic F u = fun j ↦ musclIncDPeriodic F u j := rfl
@[simp, grind =] theorem musclIncDPeriodic_apply {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    musclIncDPeriodic F u j = -(F (uLP u (vaP u) j) (uRP u (vaP u) j) -
      F (uLP u (vaP u) j) (uRP u (vaP u) (periodicPrev j))) / (u (periodicNext j) - u j) := rfl
/-- On a spatially constant state, `musclIncDPeriodic` vanishes. -/
theorem musclIncDPeriodic_const {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (c : ℝ) (j : Fin N) :
    musclIncDPeriodic F (fun _ ↦ c) j = 0 := by simp [musclIncDPeriodic_apply]

private lemma musclReconLeftStatePeriodic_next_eq {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    uLP u (vaP u) (periodicNext j) = uLP u (vaP u) j +
      ((u (periodicNext j) - u j) + (1 / 2 : ℝ) * (vaP u (periodicNext j) - vaP u j)) := by
  rw [musclReconLeftStatePeriodic_apply, musclReconLeftStatePeriodic_apply]; ring

private lemma musclReconRightStatePeriodic_self_eq {N : ℕ} [NeZero N] (u : Fin N → ℝ) (j : Fin N) :
    uRP u (vaP u) j = uRP u (vaP u) (periodicPrev j) +
      ((u (periodicNext j) - u j) - (1 / 2 : ℝ) * (vaP u (periodicNext j) - vaP u j)) := by
  rw [musclReconRightStatePeriodic_apply, musclReconRightStatePeriodic_apply,
    NumericalAnalysis.periodicNext_periodicPrev]; ring

/-- Exact incremental decomposition of `musclVanAlbadaRHSPeriodic` on `Fin N`. -/
theorem musclVanAlbadaRHSPeriodic_eq_incremental {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (dx : ℝ)
    (u : Fin N → ℝ) (j : Fin N) :
    musclVanAlbadaRHSPeriodic F dx u j =
      -(1 / dx) * musclIncCPeriodic F u (periodicPrev j) * (u j - u (periodicPrev j)) +
        (1 / dx) * musclIncDPeriodic F u j * (u (periodicNext j) - u j) := by
  have hs01 : |vaP u j - vaP u (periodicPrev j)| ≤
      Real.sqrt 2 * |u j - u (periodicPrev j)| := by
    simpa [NumericalAnalysis.periodicNext_periodicPrev] using
      abs_vanAlbadaSlopePeriodic_sub_le u (periodicPrev j)
  have h := flux_diff_eq_incremental F hs01 (abs_vanAlbadaSlopePeriodic_sub_le u j)
  rw [musclVanAlbadaRHSPeriodic_apply, musclIncCPeriodic_apply, musclIncDPeriodic_apply,
    NumericalAnalysis.periodicNext_periodicPrev]
  simp only [musclReconLeftStatePeriodic_apply, musclReconRightStatePeriodic_apply,
    NumericalAnalysis.periodicNext_periodicPrev] at h ⊢
  rw [h]; ring

/-- Nonnegativity of `musclIncCPeriodic` when `F` is monotone in its first argument. -/
theorem musclIncCPeriodic_nonneg {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ}
    (hF : ∀ v, Monotone (fun w ↦ F w v)) (u : Fin N → ℝ) (j : Fin N) :
    0 ≤ musclIncCPeriodic F u j := by
  rw [musclIncCPeriodic_apply, musclReconLeftStatePeriodic_next_eq]
  exact incC_scalar_nonneg hF (abs_vanAlbadaSlopePeriodic_sub_le u j)

/-- Nonnegativity of `musclIncDPeriodic` when `F` is antitone in its second argument. -/
theorem musclIncDPeriodic_nonneg {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ}
    (hF : ∀ u, Antitone (fun w ↦ F u w)) (u : Fin N → ℝ) (j : Fin N) :
    0 ≤ musclIncDPeriodic F u j := by
  rw [musclIncDPeriodic_apply, musclReconRightStatePeriodic_self_eq]
  exact incD_scalar_nonneg hF (abs_vanAlbadaSlopePeriodic_sub_le u j)

/-- Absolute bound `|musclIncCPeriodic F u j| ≤ (1 + Real.sqrt 2 / 2) * L₁`. -/
theorem abs_musclIncCPeriodic_le {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|) (u : Fin N → ℝ) (j : Fin N) :
    |musclIncCPeriodic F u j| ≤ (1 + Real.sqrt 2 / 2) * L₁ := by
  rw [musclIncCPeriodic_apply, musclReconLeftStatePeriodic_next_eq]
  exact abs_incC_scalar_le hLip (abs_vanAlbadaSlopePeriodic_sub_le u j)

/-- Upper bound `musclIncCPeriodic F u j ≤ (1 + Real.sqrt 2 / 2) * L₁`. -/
theorem musclIncCPeriodic_le {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ} {L₁ : ℝ}
    (hLip : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|) (u : Fin N → ℝ) (j : Fin N) :
    musclIncCPeriodic F u j ≤ (1 + Real.sqrt 2 / 2) * L₁ :=
  (le_abs_self _).trans (abs_musclIncCPeriodic_le hLip u j)

/-- Absolute bound `|musclIncDPeriodic F u j| ≤ (1 + Real.sqrt 2 / 2) * L₂`. -/
theorem abs_musclIncDPeriodic_le {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|) (u : Fin N → ℝ) (j : Fin N) :
    |musclIncDPeriodic F u j| ≤ (1 + Real.sqrt 2 / 2) * L₂ := by
  rw [musclIncDPeriodic_apply, musclReconRightStatePeriodic_self_eq]
  exact abs_incD_scalar_le hLip (abs_vanAlbadaSlopePeriodic_sub_le u j)

/-- Upper bound `musclIncDPeriodic F u j ≤ (1 + Real.sqrt 2 / 2) * L₂`. -/
theorem musclIncDPeriodic_le {N : ℕ} [NeZero N] {F : ℝ → ℝ → ℝ} {L₂ : ℝ}
    (hLip : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|) (u : Fin N → ℝ) (j : Fin N) :
    musclIncDPeriodic F u j ≤ (1 + Real.sqrt 2 / 2) * L₂ :=
  (le_abs_self _).trans (abs_musclIncDPeriodic_le hLip u j)

private lemma sum_periodic_ibp {N : ℕ} [NeZero N] (F : ℝ → ℝ → ℝ) (dx : ℝ)
    (u : Fin N → ℝ) (s : Fin N → ℝ) (hs_sq : ∀ j, s j ^ 2 = 1)
    (hs_mul : ∀ j, s j * (u (periodicNext j) - u j) = |u (periodicNext j) - u j|) :
    ∑ j : Fin N, s j *
        (musclVanAlbadaRHSPeriodic F dx u (periodicNext j) - musclVanAlbadaRHSPeriodic F dx u j) =
      -(1 / dx) * ∑ j : Fin N, (1 - s (periodicPrev j) * s j) *
        (musclIncCPeriodic F u (periodicPrev j) * |u j - u (periodicPrev j)| +
          musclIncDPeriodic F u j * |u (periodicNext j) - u j|) := by
  have hterm : ∀ j : Fin N, s j * (musclVanAlbadaRHSPeriodic F dx u (periodicNext j) -
        musclVanAlbadaRHSPeriodic F dx u j) =
      (1 / dx) * (s j * (musclIncDPeriodic F u (periodicNext j) *
        (u (periodicNext (periodicNext j)) - u (periodicNext j)))) -
      (1 / dx) * (s j * (musclIncCPeriodic F u j * (u (periodicNext j) - u j))) -
      (1 / dx) * (s j * (musclIncDPeriodic F u j * (u (periodicNext j) - u j))) +
      (1 / dx) * (s j * (musclIncCPeriodic F u (periodicPrev j) *
        (u j - u (periodicPrev j)))) := fun j ↦ by
    rw [musclVanAlbadaRHSPeriodic_eq_incremental, musclVanAlbadaRHSPeriodic_eq_incremental,
      NumericalAnalysis.periodicPrev_periodicNext]; ring
  simp_rw [hterm]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hshiftD : ∑ j : Fin N, s j * (musclIncDPeriodic F u (periodicNext j) *
      (u (periodicNext (periodicNext j)) - u (periodicNext j))) =
      ∑ j : Fin N, s (periodicPrev j) *
        (musclIncDPeriodic F u j * (u (periodicNext j) - u j)) := by
    simpa only [NumericalAnalysis.periodicPrev_periodicNext] using
      NumericalAnalysis.sum_periodicNext (fun k : Fin N ↦ s (periodicPrev k) *
        (musclIncDPeriodic F u k * (u (periodicNext k) - u k)))
  have hshiftC : ∑ j : Fin N, s j * (musclIncCPeriodic F u j * (u (periodicNext j) - u j)) =
      ∑ j : Fin N, s (periodicPrev j) *
        (musclIncCPeriodic F u (periodicPrev j) * (u j - u (periodicPrev j))) := by
    simpa only [NumericalAnalysis.periodicPrev_periodicNext] using
      NumericalAnalysis.sum_periodicNext (fun k : Fin N ↦ s (periodicPrev k) *
        (musclIncCPeriodic F u (periodicPrev k) * (u k - u (periodicPrev k))))
  rw [hshiftD, hshiftC]
  have hrhs : ∀ j : Fin N, (1 - s (periodicPrev j) * s j) *
      (musclIncCPeriodic F u (periodicPrev j) * |u j - u (periodicPrev j)| +
        musclIncDPeriodic F u j * |u (periodicNext j) - u j|) =
      -(s (periodicPrev j) * (musclIncDPeriodic F u j * (u (periodicNext j) - u j)) -
        s (periodicPrev j) *
          (musclIncCPeriodic F u (periodicPrev j) * (u j - u (periodicPrev j))) -
        s j * (musclIncDPeriodic F u j * (u (periodicNext j) - u j)) +
        s j * (musclIncCPeriodic F u (periodicPrev j) * (u j - u (periodicPrev j)))) := fun j ↦
    arxiv_2304_00437.ibp_pointwise_identity (hs_sq (periodicPrev j)) (hs_sq j)
      (by simpa [NumericalAnalysis.periodicNext_periodicPrev] using hs_mul (periodicPrev j))
      (hs_mul j)
  simp_rw [hrhs, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

/-- Exact right-hand total-variation dissipation formula on `Fin N` at any time `t` where `u`
solves the semi-discrete MUSCL–van Albada ODE. -/
theorem hasDerivWithinAt_periodicTotalVariation_musclVanAlbada {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {dx t : ℝ} {u : ℝ → Fin N → ℝ}
    (hode : ∀ j : Fin N, HasDerivWithinAt (fun τ ↦ u τ j)
      (musclVanAlbadaRHSPeriodic F dx (u t) j) (Set.Ici t) t) :
    ∃ s : Fin N → ℝ, (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j, s j * (u t (periodicNext j) - u t j) = |u t (periodicNext j) - u t j|) ∧
      HasDerivWithinAt (fun τ ↦ periodicTotalVariation (u τ))
        (-(1 / dx) * ∑ j : Fin N, (1 - s (periodicPrev j) * s j) *
          (musclIncCPeriodic F (u t) (periodicPrev j) * |u t j - u t (periodicPrev j)| +
            musclIncDPeriodic F (u t) j * |u t (periodicNext j) - u t j|))
        (Set.Ici t) t := by
  let d' : Fin N → ℝ := fun j ↦
    musclVanAlbadaRHSPeriodic F dx (u t) (periodicNext j) - musclVanAlbadaRHSPeriodic F dx (u t) j
  let s : Fin N → ℝ := fun j ↦
    arxiv_2304_00437.tvRightSign (u t (periodicNext j) - u t j) (d' j)
  refine ⟨s, fun j ↦ arxiv_2304_00437.tvRightSign_eq_one_or_neg_one _ _,
    fun j ↦ arxiv_2304_00437.tvRightSign_mul_self _ _, ?_⟩
  have hterm : ∀ j : Fin N,
      HasDerivWithinAt (fun τ ↦ |u τ (periodicNext j) - u τ j|) (s j * d' j) (Set.Ici t) t :=
    fun j ↦ arxiv_2304_00437.hasDerivWithinAt_abs_of_hasDerivWithinAt_Ici
      ((hode (periodicNext j)).sub (hode j))
  have hibp := sum_periodic_ibp F dx (u t) s
    (fun j ↦ arxiv_2304_00437.tvRightSign_sq _ _)
    (fun j ↦ arxiv_2304_00437.tvRightSign_mul_self _ _)
  rw [show (fun τ ↦ periodicTotalVariation (u τ)) =
      ∑ j : Fin N, fun τ ↦ |u τ (periodicNext j) - u τ j| by
    funext τ; simp [NumericalAnalysis.periodicTotalVariation_def, Finset.sum_apply]]
  rw [← hibp]; exact HasDerivWithinAt.sum (u := (Finset.univ : Finset (Fin N))) fun j _ ↦ hterm j

/-- Nonpositivity of the right-hand time derivative of `NumericalAnalysis.periodicTotalVariation`
along any solution of the semi-discrete MUSCL–van Albada scheme with a monotone-antitone numerical
flux. -/
theorem hasDerivWithinAt_periodicTotalVariation_musclVanAlbada_le_zero {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {dx t : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    {u : ℝ → Fin N → ℝ}
    (hode : ∀ j : Fin N, HasDerivWithinAt (fun τ ↦ u τ j)
      (musclVanAlbadaRHSPeriodic F dx (u t) j) (Set.Ici t) t) :
    ∃ tv' : ℝ, tv' ≤ 0 ∧
      HasDerivWithinAt (fun τ ↦ periodicTotalVariation (u τ)) tv' (Set.Ici t) t := by
  obtain ⟨s, hs, _, hderiv⟩ := hasDerivWithinAt_periodicTotalVariation_musclVanAlbada hode
  refine ⟨_, ?_, hderiv⟩
  have hsum_nn : 0 ≤ ∑ j : Fin N, (1 - s (periodicPrev j) * s j) *
      (musclIncCPeriodic F (u t) (periodicPrev j) * |u t j - u t (periodicPrev j)| +
        musclIncDPeriodic F (u t) j * |u t (periodicNext j) - u t j|) := by
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (add_nonneg
      (mul_nonneg (musclIncCPeriodic_nonneg hF_mono _ _) (abs_nonneg _))
      (mul_nonneg (musclIncDPeriodic_nonneg hF_anti _ _) (abs_nonneg _)))
    rcases hs (periodicPrev j) with h1 | h1 <;> rcases hs j with h2 | h2 <;> norm_num [h1, h2]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hsum_nn

/-- Semi-discrete TVD stability on `Fin N`: along any solution of the MUSCL–van Albada ODE
with a monotone-antitone numerical flux on `[t₀, t₁]`,
`t ↦ NumericalAnalysis.periodicTotalVariation (u t)` is antitone (`TV(u(t₁)) ≤ TV(u(t₀))`). -/
theorem periodicTotalVariation_musclVanAlbada_antitone {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {dx t₀ t₁ : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    {u : ℝ → Fin N → ℝ}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ u τ j) (musclVanAlbadaRHSPeriodic F dx (u t) j) t)
    (ht : t₀ ≤ t₁) :
    periodicTotalVariation (u t₁) ≤ periodicTotalVariation (u t₀) := by
  refine arxiv_2304_00437.antitone_of_nonpos_right_deriv ht ?_ fun t ht_mem ↦
    hasDerivWithinAt_periodicTotalVariation_musclVanAlbada_le_zero hdx hF_mono hF_anti
      fun j ↦ (hode t (Set.Ico_subset_Icc_self ht_mem) j).hasDerivWithinAt
  simp only [NumericalAnalysis.periodicTotalVariation_def]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.abs fun t ht_mem ↦ ?_
  exact (((hode t ht_mem (periodicNext j)).continuousAt).sub
    ((hode t ht_mem j).continuousAt)).continuousWithinAt

/-- Partial-derivative form of `periodicTotalVariation_musclVanAlbada_antitone` matching
$\partial_u F \ge 0$ and $\partial_v F \le 0$. -/
theorem periodicTotalVariation_musclVanAlbada_antitone_of_hasDerivAt {N : ℕ} [NeZero N]
    {F Fu Fv : ℝ → ℝ → ℝ} {dx t₀ t₁ : ℝ} (hdx : 0 < dx)
    (hFu : ∀ w v, HasDerivAt (fun x ↦ F x v) (Fu w v) w ∧ 0 ≤ Fu w v)
    (hFv : ∀ x w, HasDerivAt (fun y ↦ F x y) (Fv x w) w ∧ Fv x w ≤ 0)
    {u : ℝ → Fin N → ℝ}
    (hode : ∀ t ∈ Set.Icc t₀ t₁, ∀ j : Fin N,
      HasDerivAt (fun τ ↦ u τ j) (musclVanAlbadaRHSPeriodic F dx (u t) j) t)
    (ht : t₀ ≤ t₁) :
    periodicTotalVariation (u t₁) ≤ periodicTotalVariation (u t₀) :=
  periodicTotalVariation_musclVanAlbada_antitone hdx
    (fun v ↦ monotone_of_hasDerivAt_nonneg (fun w ↦ (hFu w v).1) (fun w ↦ (hFu w v).2))
    (fun x ↦ antitone_of_hasDerivAt_nonpos (fun w ↦ (hFv x w).1) (fun w ↦ (hFv x w).2))
    hode ht

/-- Global Lipschitz continuity of `musclVanAlbadaRHSPeriodic F dx` on the Banach space
`Fin N → ℝ` whenever `F` is Lipschitz in both arguments and `dx ≠ 0`. -/
theorem lipschitzWith_musclVanAlbadaRHSPeriodic {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ} (hdx : dx ≠ 0)
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|) :
    LipschitzWith ((2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2)).toNNReal
      (musclVanAlbadaRHSPeriodic (N := N) F dx) := by
  have hL₁ : 0 ≤ L₁ := by simpa using (abs_nonneg (F 1 0 - F 0 0)).trans (hLip₁ 1 0 0)
  have hL₂ : 0 ≤ L₂ := by simpa using (abs_nonneg (F 0 1 - F 0 0)).trans (hLip₂ 0 1 0)
  have hK_nn : 0 ≤ (2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2) := by positivity
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK_nn]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))).mpr fun j ↦ ?_
  have hpt : ∀ k : Fin N, |u k - v k| ≤ ‖u - v‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) k
  have hslope : ∀ k : Fin N, |vaP u k - vaP v k| ≤ 4 * Real.sqrt 2 * ‖u - v‖ := fun k ↦ by
    rw [vanAlbadaSlopePeriodic_def, vanAlbadaSlopePeriodic_def]
    have h1 : |(u k - u (periodicPrev k)) - (v k - v (periodicPrev k))| ≤ 2 * ‖u - v‖ := by
      rw [show (u k - u (periodicPrev k)) - (v k - v (periodicPrev k)) =
          (u k - v k) - (u (periodicPrev k) - v (periodicPrev k)) by ring]
      linarith [abs_sub (u k - v k) (u (periodicPrev k) - v (periodicPrev k)),
        hpt k, hpt (periodicPrev k)]
    have h2 : |(u (periodicNext k) - u k) - (v (periodicNext k) - v k)| ≤ 2 * ‖u - v‖ := by
      rw [show (u (periodicNext k) - u k) - (v (periodicNext k) - v k) =
          (u (periodicNext k) - v (periodicNext k)) - (u k - v k) by ring]
      linarith [abs_sub (u (periodicNext k) - v (periodicNext k)) (u k - v k),
        hpt (periodicNext k), hpt k]
    calc |vanAlbada (u k - u (periodicPrev k)) (u (periodicNext k) - u k) -
            vanAlbada (v k - v (periodicPrev k)) (v (periodicNext k) - v k)|
        ≤ Real.sqrt 2 * (|(u k - u (periodicPrev k)) - (v k - v (periodicPrev k))| +
            |(u (periodicNext k) - u k) - (v (periodicNext k) - v k)|) :=
          abs_vanAlbada_sub_le _ _ _ _
      _ ≤ Real.sqrt 2 * (2 * ‖u - v‖ + 2 * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.sqrt_nonneg 2)
      _ = 4 * Real.sqrt 2 * ‖u - v‖ := by ring
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
  have hL : ∀ k : Fin N, |uLP u (vaP u) k - uLP v (vaP v) k| ≤
      (1 + 2 * Real.sqrt 2) * ‖u - v‖ := fun k ↦ by
    rw [musclReconLeftStatePeriodic_apply, musclReconLeftStatePeriodic_apply,
      show (u k + (1 / 2 : ℝ) * vaP u k) - (v k + (1 / 2 : ℝ) * vaP v k) =
        (u k - v k) + (1 / 2 : ℝ) * (vaP u k - vaP v k) by ring]
    linarith [abs_add_le (u k - v k) ((1 / 2 : ℝ) * (vaP u k - vaP v k)),
      abs_mul (1 / 2 : ℝ) (vaP u k - vaP v k), hhalf, hpt k, hslope k]
  have hR : ∀ k : Fin N, |uRP u (vaP u) k - uRP v (vaP v) k| ≤
      (1 + 2 * Real.sqrt 2) * ‖u - v‖ := fun k ↦ by
    rw [musclReconRightStatePeriodic_apply, musclReconRightStatePeriodic_apply,
      show (u (periodicNext k) - (1 / 2 : ℝ) * vaP u (periodicNext k)) -
        (v (periodicNext k) - (1 / 2 : ℝ) * vaP v (periodicNext k)) =
        (u (periodicNext k) - v (periodicNext k)) -
          (1 / 2 : ℝ) * (vaP u (periodicNext k) - vaP v (periodicNext k)) by ring]
    linarith [abs_sub (u (periodicNext k) - v (periodicNext k))
      ((1 / 2 : ℝ) * (vaP u (periodicNext k) - vaP v (periodicNext k))),
      abs_mul (1 / 2 : ℝ) (vaP u (periodicNext k) - vaP v (periodicNext k)),
      hhalf, hpt (periodicNext k), hslope (periodicNext k)]
  have hF : ∀ k : Fin N, |F (uLP u (vaP u) k) (uRP u (vaP u) k) -
      F (uLP v (vaP v) k) (uRP v (vaP v) k)| ≤
      (L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖u - v‖ := fun k ↦ by
    set a₁ := uLP u (vaP u) k; set b₁ := uRP u (vaP u) k
    set a₂ := uLP v (vaP v) k; set b₂ := uRP v (vaP v) k
    have htri : |F a₁ b₁ - F a₂ b₂| ≤ |F a₁ b₁ - F a₂ b₁| + |F a₂ b₁ - F a₂ b₂| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (F a₁ b₁ - F a₂ b₁) (F a₂ b₁ - F a₂ b₂)
    linarith [(hLip₁ a₁ a₂ b₁).trans (mul_le_mul_of_nonneg_left (hL k) hL₁),
      (hLip₂ a₂ b₁ b₂).trans (mul_le_mul_of_nonneg_left (hR k) hL₂)]
  rw [Pi.sub_apply, Real.norm_eq_abs, musclVanAlbadaRHSPeriodic_apply,
    musclVanAlbadaRHSPeriodic_apply, ← mul_sub, abs_mul, abs_neg, abs_div, abs_one,
    show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intro a b c d; ring]
  calc (1 / |dx|) * |(F _ _ - F _ _) - (F _ _ - F _ _)|
      ≤ (1 / |dx|) * (|F _ _ - F _ _| + |F _ _ - F _ _|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (1 / |dx|) * ((L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖u - v‖ +
          (L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hF j) (hF (periodicPrev j))) (by positivity)
    _ = (2 / |dx|) * (L₁ + L₂) * (1 + 2 * Real.sqrt 2) * ‖u - v‖ := by ring

/-- Global ODE existence and semi-discrete TVD stability on `Fin N` for any Lipschitz,
monotone-antitone flux `F`, `0 < dx`, and initial datum `u₀`. -/
theorem exists_global_solution_musclVanAlbadaPeriodic {N : ℕ} [NeZero N]
    {F : ℝ → ℝ → ℝ} {dx L₁ L₂ : ℝ} (hdx : 0 < dx)
    (hF_mono : ∀ v, Monotone (fun w ↦ F w v)) (hF_anti : ∀ u, Antitone (fun w ↦ F u w))
    (hLip₁ : ∀ w₁ w₂ v, |F w₁ v - F w₂ v| ≤ L₁ * |w₁ - w₂|)
    (hLip₂ : ∀ u w₁ w₂, |F u w₁ - F u w₂| ≤ L₂ * |w₁ - w₂|)
    (u₀ : Fin N → ℝ) :
    ∃ u : ℝ → Fin N → ℝ, u 0 = u₀ ∧
      (∀ t : ℝ, ∀ j : Fin N,
        HasDerivAt (fun τ ↦ u τ j) (musclVanAlbadaRHSPeriodic F dx (u t) j) t) ∧
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → periodicTotalVariation (u t₂) ≤ periodicTotalVariation (u t₁)) := by
  have hLip := lipschitzWith_musclVanAlbadaRHSPeriodic (N := N) hdx.ne' hLip₁ hLip₂
  let φ := TauCeti.flowOfLipschitz (musclVanAlbadaRHSPeriodic F dx) hLip
  refine ⟨fun t ↦ φ t u₀, Flow.map_zero_apply φ u₀, fun t j ↦ ?_, fun t₁ t₂ ht ↦ ?_⟩
  · exact (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip u₀ t)) j
  · exact periodicTotalVariation_musclVanAlbada_antitone hdx hF_mono hF_anti
      (fun t _ j ↦ (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip u₀ t)) j) ht

/-- Non-degenerate intended-domain witness on `Fin 4`: with `dx = 1` and Rusanov advection flux
`rusanovFlux id 1`, an impulse profile of total variation `2` admits a global ODE solution whose
total variation remains bounded by `2` for all `t ≥ 0`. -/
theorem exists_nonconstant_musclVanAlbadaPeriodic_tvd_witness :
    let u₀ : Fin 4 → ℝ := fun j ↦ if j = 0 then 1 else 0
    periodicTotalVariation u₀ = 2 ∧
      ∃ u : ℝ → Fin 4 → ℝ, u 0 = u₀ ∧
        (∀ t : ℝ, ∀ j : Fin 4, HasDerivAt (fun τ ↦ u τ j)
          (musclVanAlbadaRHSPeriodic (rusanovFlux id 1) 1 (u t) j) t) ∧
        (∀ t : ℝ, 0 ≤ t → periodicTotalVariation (u t) ≤ 2) := by
  intro u₀
  have htv0 : periodicTotalVariation u₀ = 2 := by
    have hp0 : periodicNext (0 : Fin 4) = 1 := by ext; simp
    have hp1 : periodicNext (1 : Fin 4) = 2 := by ext; simp
    have hp2 : periodicNext (2 : Fin 4) = 3 := by ext; simp
    have hp3 : periodicNext (3 : Fin 4) = 0 := by ext; simp
    rw [NumericalAnalysis.periodicTotalVariation_def, Fin.sum_univ_four, hp0, hp1, hp2, hp3]
    simp [u₀]; norm_num
  have hderiv : ∀ x : ℝ, HasDerivAt (id : ℝ → ℝ) 1 x := fun x ↦ hasDerivAt_id x
  have hbound : ∀ x : ℝ, |(1 : ℝ)| ≤ 1 := fun _ ↦ by norm_num
  obtain ⟨u, hu0, hode, htv⟩ := exists_global_solution_musclVanAlbadaPeriodic (N := 4)
    one_pos (rusanovFlux_monotone_left hderiv hbound) (rusanovFlux_antitone_right hderiv hbound)
    (fun w₁ w₂ v ↦ abs_rusanovFlux_sub_left_le hderiv hbound w₁ w₂ v)
    (fun x w₁ w₂ ↦ abs_rusanovFlux_sub_right_le hderiv hbound x w₁ w₂) u₀
  refine ⟨htv0, u, hu0, hode, fun t ht ↦ ?_⟩
  simpa [hu0, htv0] using htv 0 t ht

end PeriodicSemiDiscrete

end Papers.arxiv_2304_00437
