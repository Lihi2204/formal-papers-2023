module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Price, Colm Connaughton,
   "Distinguishing Risk Preferences using Repeated Gambles", arXiv:2308.07054 (v1),
   https://arxiv.org/abs/2308.07054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Isoelastic and Yeo-Johnson Ergodicity Transforms

Formalizes Section 2 (`\label{sec2}`, `\label{eq2}`) of Price and Connaughton
(`arXiv:2308.07054v1`): the isoelastic (CRRA) utility transform, its lower-bound pathology on
`(0, ∞)`, the two-sided Yeo-Johnson transform `Ψ_γ : ℝ → ℝ` (parameterized by `γ = 1 - λ`), its
`C^2` smoothness across `0`, strict monotonicity, antisymmetric reflection law
`Ψ_{-γ}(-x) = -Ψ_γ(x)`, explicit inverse `Ψ_γ⁻¹ : ℝ → ℝ` for `γ ∈ [-1, 1]`, and
convexity/concavity of the composite map `Ψ_η ∘ Ψ_γ⁻¹`.

## Main declarations
- `isoelasticTransform`: isoelastic / CRRA power-log family on positive wealth.
- `yeoJohnson`: two-sided Yeo-Johnson transform `Ψ_γ : ℝ → ℝ`.
- `yeoJohnsonDeriv`, `yeoJohnsonDeriv2`: exact continuous first and second derivatives of `Ψ_γ`.
- `yeoJohnsonInv`: explicit two-sided inverse `Ψ_γ⁻¹ : ℝ → ℝ`.
- `yeoJohnsonOrderIso`, `yeoJohnsonHomeomorph`: bundled order isomorphism and homeomorphism `ℝ ≃ ℝ`
  for `γ ∈ [-1, 1]`.
- `yjComposite`: composite utility-ergodicity transform `Ψ_η ∘ Ψ_γ⁻¹`.
- `strictConvexOn_yjComposite_Ici`, `strictConcaveOn_yjComposite_Ici`: strict convexity/concavity of
  `Ψ_η ∘ Ψ_γ⁻¹` on `[0, ∞)` for `η < γ` and `γ < η`.

## Source correspondence
- Section 2 (`\label{sec2}`), Eqs. (4)–(5) (`\label{eq2}`), and Appendix B (`\label{appendixB}`).
-/

public section

namespace Papers.arxiv_2308_07054

open Real Set Filter Topology

/-! ### Isoelastic (CRRA) Utility Transform -/

/-- The isoelastic (CRRA) utility transform `Ψ_γ^{iso}(x) = (x^{1-γ} - 1) / (1 - γ)` for `γ ≠ 1`
and `log x` for `γ = 1`. -/
noncomputable def isoelasticTransform (γ x : ℝ) : ℝ :=
  if γ = 1 then Real.log x else (x ^ (1 - γ) - 1) / (1 - γ)

/-- Definitional unfolding of `isoelasticTransform`. -/
theorem isoelasticTransform_def (γ x : ℝ) :
    isoelasticTransform γ x =
      if γ = 1 then Real.log x else (x ^ (1 - γ) - 1) / (1 - γ) := by
  unfold isoelasticTransform
  rfl

/-- At `γ = 1`, the isoelastic transform is `Real.log`. -/
@[simp]
theorem isoelasticTransform_one (x : ℝ) : isoelasticTransform 1 x = Real.log x := by
  simp [isoelasticTransform_def]

/-- For `γ ≠ 1`, the isoelastic transform is `(x ^ (1 - γ) - 1) / (1 - γ)`. -/
theorem isoelasticTransform_of_ne_one {γ : ℝ} (hγ : γ ≠ 1) (x : ℝ) :
    isoelasticTransform γ x = (x ^ (1 - γ) - 1) / (1 - γ) := by
  simp [isoelasticTransform_def, hγ]

/-- At `γ = 0`, the isoelastic transform reduces to `x - 1`. -/
@[simp]
theorem isoelasticTransform_zero (x : ℝ) : isoelasticTransform 0 x = x - 1 := by
  simp [isoelasticTransform_def]

/-- For `γ < 1` and positive `x > 0`, the isoelastic transform is strictly bounded below by
`-1 / (1 - γ)`, so its image on `(0, ∞)` cannot cover all of `ℝ`. -/
theorem isoelasticTransform_gt_neg_inv {γ x : ℝ} (hγ : γ < 1) (hx : 0 < x) :
    -1 / (1 - γ) < isoelasticTransform γ x := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ
  rw [isoelasticTransform_of_ne_one (ne_of_lt hγ), div_lt_div_iff_of_pos_right h1]
  linarith [Real.rpow_pos_of_pos hx (1 - γ)]

/-! ### Yeo-Johnson Transform -/

/-- The Yeo-Johnson transform `Ψ_γ : ℝ → ℝ` with parameter `γ = 1 - λ` (`\label{eq2}`):
`((x + 1)^(1 - γ) - 1) / (1 - γ)` (`log(x + 1)` at `γ = 1`) for `x ≥ 0`, and
`(1 - (1 - x)^(1 + γ)) / (1 + γ)` (`-log(1 - x)` at `γ = -1`) for `x < 0`. -/
noncomputable def yeoJohnson (γ x : ℝ) : ℝ :=
  if 0 ≤ x then
    if γ = 1 then Real.log (x + 1) else ((x + 1) ^ (1 - γ) - 1) / (1 - γ)
  else
    if γ = -1 then -Real.log (1 - x) else (1 - (1 - x) ^ (1 + γ)) / (1 + γ)

/-- Definitional unfolding of `yeoJohnson`. -/
theorem yeoJohnson_def (γ x : ℝ) :
    yeoJohnson γ x =
      if 0 ≤ x then
        if γ = 1 then Real.log (x + 1) else ((x + 1) ^ (1 - γ) - 1) / (1 - γ)
      else
        if γ = -1 then -Real.log (1 - x) else (1 - (1 - x) ^ (1 + γ)) / (1 + γ) := by
  unfold yeoJohnson
  rfl

/-- Evaluation of `yeoJohnson` for `0 ≤ x` and `γ ≠ 1`. -/
theorem yeoJohnson_nonneg_of_ne_one {γ x : ℝ} (hx : 0 ≤ x) (hγ : γ ≠ 1) :
    yeoJohnson γ x = ((x + 1) ^ (1 - γ) - 1) / (1 - γ) := by
  simp [yeoJohnson_def, hx, hγ]

/-- Evaluation of `yeoJohnson` for `0 ≤ x` at `γ = 1`. -/
theorem yeoJohnson_nonneg_one {x : ℝ} (hx : 0 ≤ x) :
    yeoJohnson 1 x = Real.log (x + 1) := by
  simp [yeoJohnson_def, hx]

/-- Evaluation of `yeoJohnson` for `x < 0` and `γ ≠ -1`. -/
theorem yeoJohnson_neg_of_ne_neg_one {γ x : ℝ} (hx : x < 0) (hγ : γ ≠ -1) :
    yeoJohnson γ x = (1 - (1 - x) ^ (1 + γ)) / (1 + γ) := by
  simp [yeoJohnson_def, not_le.mpr hx, hγ]

/-- Evaluation of `yeoJohnson` for `x < 0` at `γ = -1`. -/
theorem yeoJohnson_neg_neg_one {x : ℝ} (hx : x < 0) :
    yeoJohnson (-1) x = -Real.log (1 - x) := by
  simp [yeoJohnson_def, not_le.mpr hx]

/-- `Ψ_γ(0) = 0` for every `γ ∈ ℝ`. -/
@[simp]
theorem yeoJohnson_zero_right (γ : ℝ) : yeoJohnson γ 0 = 0 := by
  simp [yeoJohnson_def]

/-- At `γ = 0`, `Ψ_0` is the identity map `x ↦ x` on all of `ℝ` (additive dynamics). -/
@[simp]
theorem yeoJohnson_zero_left (x : ℝ) : yeoJohnson 0 x = x := by
  rw [yeoJohnson_def]
  split_ifs with hx h1 h2
  · norm_num at h1
  · norm_num
  · norm_num at h2
  · norm_num

/-- Antisymmetric reflection identity `Ψ_{-γ}(-x) = -Ψ_γ(x)` for all `γ, x ∈ ℝ`. -/
theorem yeoJohnson_neg_neg (γ x : ℝ) : yeoJohnson (-γ) (-x) = -yeoJohnson γ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 ≤ -x := by linarith
    by_cases hγ : γ = -1
    · subst hγ
      rw [yeoJohnson_neg_neg_one hx]
      have h1 : -(-1 : ℝ) = 1 := by norm_num
      rw [h1, yeoJohnson_nonneg_one hnx]
      ring_nf
    · have hnγ : -γ ≠ 1 := by intro h; apply hγ; linarith
      rw [yeoJohnson_neg_of_ne_neg_one hx hγ, yeoJohnson_nonneg_of_ne_one hnx hnγ]
      have h1 : 1 - -γ = 1 + γ := by ring
      have h2 : -x + 1 = 1 - x := by ring
      rw [h1, h2]
      ring
  · simp
  · have hnx : -x < 0 := by linarith
    by_cases hγ : γ = 1
    · subst hγ
      rw [yeoJohnson_nonneg_one (le_of_lt hx), yeoJohnson_neg_neg_one hnx]
      have h1 : 1 - -x = x + 1 := by ring
      rw [h1]
    · have hnγ : -γ ≠ -1 := by intro h; apply hγ; linarith
      rw [yeoJohnson_nonneg_of_ne_one (le_of_lt hx) hγ, yeoJohnson_neg_of_ne_neg_one hnx hnγ]
      have h1 : 1 + -γ = 1 - γ := by ring
      have h2 : 1 - -x = x + 1 := by ring
      rw [h1, h2]
      ring

/-! ### First and Second Derivatives of `yeoJohnson` -/

/-- First derivative of `yeoJohnson γ`: `(x + 1)^(-γ)` for `x ≥ 0` and `(1 - x)^γ` for `x < 0`. -/
noncomputable def yeoJohnsonDeriv (γ x : ℝ) : ℝ :=
  if 0 ≤ x then (x + 1) ^ (-γ) else (1 - x) ^ γ

/-- Second derivative of `yeoJohnson γ`: `-γ * (x + 1)^(-γ - 1)` for `x ≥ 0` and
`-γ * (1 - x)^(γ - 1)` for `x < 0`. -/
noncomputable def yeoJohnsonDeriv2 (γ x : ℝ) : ℝ :=
  if 0 ≤ x then -γ * (x + 1) ^ (-γ - 1) else -γ * (1 - x) ^ (γ - 1)

/-- `yeoJohnsonDeriv γ` is strictly positive everywhere on `ℝ`. -/
theorem yeoJohnsonDeriv_pos (γ x : ℝ) : 0 < yeoJohnsonDeriv γ x := by
  unfold yeoJohnsonDeriv
  split_ifs with hx
  · exact Real.rpow_pos_of_pos (by linarith) (-γ)
  · push Not at hx
    exact Real.rpow_pos_of_pos (by linarith) γ

private lemma hasDerivAt_yeoJohnson_nonneg_branch (γ x : ℝ) (hx : -1 < x) :
    HasDerivAt (fun t ↦ if γ = 1 then Real.log (t + 1) else ((t + 1) ^ (1 - γ) - 1) / (1 - γ))
      ((x + 1) ^ (-γ)) x := by
  have hx1 : x + 1 ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  by_cases hγ : γ = 1
  · subst hγ
    simp only [↓reduceIte, Real.rpow_neg_one]
    simpa [one_div] using hd1.log hx1
  · simp only [hγ, ↓reduceIte]
    have hd2 : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (1 - γ))
        ((1 - γ) * (x + 1) ^ (1 - γ - 1) * 1) x := by
      simpa using hd1.rpow_const (p := 1 - γ) (Or.inl hx1)
    have hd3 : HasDerivAt (fun t : ℝ ↦ ((t + 1) ^ (1 - γ) - 1) / (1 - γ))
        (((1 - γ) * (x + 1) ^ (1 - γ - 1) * 1) / (1 - γ)) x :=
      (hd2.sub_const 1).div_const (1 - γ)
    have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
    have hexp : 1 - γ - 1 = -γ := by ring
    convert hd3 using 1
    rw [hexp]
    field_simp [h1γ]

private lemma hasDerivAt_yeoJohnson_neg_branch (γ x : ℝ) (hx : x < 1) :
    HasDerivAt (fun t ↦ if γ = -1 then -Real.log (1 - t) else (1 - (1 - t) ^ (1 + γ)) / (1 + γ))
      ((1 - x) ^ γ) x := by
  have hx1 : 1 - x ≠ 0 := by linarith
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  by_cases hγ : γ = -1
  · subst hγ
    simp only [↓reduceIte, Real.rpow_neg_one]
    have hdlog := (hd1.log hx1).neg
    convert hdlog using 1
    field_simp [hx1]
    ring
  · simp only [hγ, ↓reduceIte]
    have hd2 := hd1.rpow_const (p := 1 + γ) (Or.inl hx1)
    have hd3 := ((hasDerivAt_const x (1 : ℝ)).sub hd2).div_const (1 + γ)
    have h1γ : 1 + γ ≠ 0 := by intro h; apply hγ; linarith
    have hexp : 1 + γ - 1 = γ := by ring
    convert hd3 using 1
    rw [hexp]
    field_simp [h1γ]
    ring

/-- `yeoJohnson γ` is everywhere differentiable on `ℝ` with derivative `yeoJohnsonDeriv γ`. -/
theorem hasDerivAt_yeoJohnson (γ x : ℝ) :
    HasDerivAt (yeoJohnson γ) (yeoJohnsonDeriv γ x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : yeoJohnson γ =ᶠ[𝓝 x]
        fun t ↦ if γ = -1 then -Real.log (1 - t) else (1 - (1 - t) ^ (1 + γ)) / (1 + γ) := by
      filter_upwards [eventually_lt_nhds hx] with t ht
      simp [yeoJohnson_def, not_le.mpr ht]
    have hd := (hasDerivAt_yeoJohnson_neg_branch γ x (by linarith)).congr_of_eventuallyEq h_ev
    simpa [yeoJohnsonDeriv, not_le.mpr hx] using hd
  · have hdR : HasDerivWithinAt (yeoJohnson γ) (yeoJohnsonDeriv γ 0) (Ici 0) 0 := by
      have h_ev : yeoJohnson γ =ᶠ[𝓝[Ici 0] 0]
          fun t ↦ if γ = 1 then Real.log (t + 1) else ((t + 1) ^ (1 - γ) - 1) / (1 - γ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        simp [yeoJohnson_def, ht]
      have h1 : HasDerivWithinAt
          (fun t ↦ if γ = 1 then Real.log (t + 1) else ((t + 1) ^ (1 - γ) - 1) / (1 - γ))
          ((0 + 1) ^ (-γ)) (Ici 0) 0 :=
        (hasDerivAt_yeoJohnson_nonneg_branch γ 0 (by norm_num)).hasDerivWithinAt
      simpa [yeoJohnsonDeriv] using h1.congr_of_eventuallyEq h_ev (by simp [yeoJohnson_def])
    have hdL : HasDerivWithinAt (yeoJohnson γ) (yeoJohnsonDeriv γ 0) (Iic 0) 0 := by
      have h_ev : yeoJohnson γ =ᶠ[𝓝[Iic 0] 0]
          fun t ↦ if γ = -1 then -Real.log (1 - t) else (1 - (1 - t) ^ (1 + γ)) / (1 + γ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
        rcases eq_or_lt_of_le ht with rfl | hlt
        · by_cases hγ : γ = -1 <;> simp [yeoJohnson_def, hγ]
        · simp [yeoJohnson_def, not_le.mpr hlt]
      have h1 : HasDerivWithinAt
          (fun t ↦ if γ = -1 then -Real.log (1 - t) else (1 - (1 - t) ^ (1 + γ)) / (1 + γ))
          ((1 - 0) ^ γ) (Iic 0) 0 :=
        (hasDerivAt_yeoJohnson_neg_branch γ 0 (by norm_num)).hasDerivWithinAt
      have hval : yeoJohnson γ 0 =
          if γ = -1 then -Real.log (1 - 0) else (1 - (1 - 0) ^ (1 + γ)) / (1 + γ) := by
        by_cases hγ : γ = -1 <;> simp [yeoJohnson_def, hγ]
      simpa [yeoJohnsonDeriv] using h1.congr_of_eventuallyEq h_ev hval
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hdL.union hdR
  · have h_ev : yeoJohnson γ =ᶠ[𝓝 x]
        fun t ↦ if γ = 1 then Real.log (t + 1) else ((t + 1) ^ (1 - γ) - 1) / (1 - γ) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      simp [yeoJohnson_def, le_of_lt ht]
    have hd := (hasDerivAt_yeoJohnson_nonneg_branch γ x (by linarith)).congr_of_eventuallyEq h_ev
    simpa [yeoJohnsonDeriv, le_of_lt hx] using hd

/-- `yeoJohnsonDeriv γ` is everywhere differentiable on `ℝ` with derivative `yeoJohnsonDeriv2 γ`,
confirming `C^2` continuity across `x = 0`. -/
theorem hasDerivAt_yeoJohnsonDeriv (γ x : ℝ) :
    HasDerivAt (yeoJohnsonDeriv γ) (yeoJohnsonDeriv2 γ x) x := by
  have hdPos (y : ℝ) (hy : -1 < y) :
      HasDerivAt (fun t : ℝ ↦ (t + 1) ^ (-γ)) (-γ * (y + 1) ^ (-γ - 1)) y := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 y := (hasDerivAt_id y).add_const 1
    simpa using hd1.rpow_const (p := -γ) (Or.inl (by linarith : y + 1 ≠ 0))
  have hdNeg (y : ℝ) (hy : y < 1) :
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ γ) (-γ * (1 - y) ^ (γ - 1)) y := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) y :=
      (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)
    have h := hd1.rpow_const (p := γ) (Or.inl (by linarith : 1 - y ≠ 0))
    convert h using 1
    ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h_ev : yeoJohnsonDeriv γ =ᶠ[𝓝 x] fun t : ℝ ↦ (1 - t) ^ γ := by
      filter_upwards [eventually_lt_nhds hx] with t ht
      simp [yeoJohnsonDeriv, not_le.mpr ht]
    simpa [yeoJohnsonDeriv2, not_le.mpr hx] using (hdNeg x (by linarith)).congr_of_eventuallyEq h_ev
  · have hdR : HasDerivWithinAt (yeoJohnsonDeriv γ) (yeoJohnsonDeriv2 γ 0) (Ici 0) 0 := by
      have h_ev : yeoJohnsonDeriv γ =ᶠ[𝓝[Ici 0] 0] fun t : ℝ ↦ (t + 1) ^ (-γ) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 ≤ t)
        simp [yeoJohnsonDeriv, ht]
      simpa [yeoJohnsonDeriv2] using
        (hdPos 0 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq h_ev
          (by simp [yeoJohnsonDeriv])
    have hdL : HasDerivWithinAt (yeoJohnsonDeriv γ) (yeoJohnsonDeriv2 γ 0) (Iic 0) 0 := by
      have h_ev : yeoJohnsonDeriv γ =ᶠ[𝓝[Iic 0] 0] fun t : ℝ ↦ (1 - t) ^ γ := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≤ 0)
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp [yeoJohnsonDeriv]
        · simp [yeoJohnsonDeriv, not_le.mpr hlt]
      have hval : yeoJohnsonDeriv γ 0 = (1 - (0 : ℝ)) ^ γ := by simp [yeoJohnsonDeriv]
      simpa [yeoJohnsonDeriv2] using
        (hdNeg 0 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq h_ev hval
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hdL.union hdR
  · have h_ev : yeoJohnsonDeriv γ =ᶠ[𝓝 x] fun t : ℝ ↦ (t + 1) ^ (-γ) := by
      filter_upwards [eventually_gt_nhds hx] with t ht
      simp [yeoJohnsonDeriv, le_of_lt ht]
    simpa [yeoJohnsonDeriv2, le_of_lt hx] using (hdPos x (by linarith)).congr_of_eventuallyEq h_ev

/-- `yeoJohnson γ` is continuous everywhere on `ℝ`. -/
theorem continuous_yeoJohnson (γ : ℝ) : Continuous (yeoJohnson γ) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_yeoJohnson γ x).continuousAt

/-- `yeoJohnson γ` is strictly increasing on `ℝ` for every `γ ∈ ℝ`. -/
theorem yeoJohnson_strictMono (γ : ℝ) : StrictMono (yeoJohnson γ) :=
  strictMono_of_deriv_pos (fun x ↦ by
    rw [(hasDerivAt_yeoJohnson γ x).deriv]
    exact yeoJohnsonDeriv_pos γ x)

/-- Sign characterization: `0 ≤ Ψ_γ(x) ↔ 0 ≤ x`. -/
@[simp]
theorem yeoJohnson_nonneg_iff (γ x : ℝ) : 0 ≤ yeoJohnson γ x ↔ 0 ≤ x := by
  conv_lhs => rw [← yeoJohnson_zero_right γ]
  exact (yeoJohnson_strictMono γ).le_iff_le

/-- Strict negativity characterization: `Ψ_γ(x) < 0 ↔ x < 0`. -/
@[simp]
theorem yeoJohnson_lt_zero_iff (γ x : ℝ) : yeoJohnson γ x < 0 ↔ x < 0 := by
  rw [← not_le, yeoJohnson_nonneg_iff, not_le]

/-- Strict positivity characterization: `0 < Ψ_γ(x) ↔ 0 < x`. -/
@[simp]
theorem yeoJohnson_pos_iff (γ x : ℝ) : 0 < yeoJohnson γ x ↔ 0 < x := by
  conv_lhs => rw [← yeoJohnson_zero_right γ]
  exact (yeoJohnson_strictMono γ).lt_iff_lt

/-! ### Inverse Yeo-Johnson Transform -/

/-- Explicit inverse Yeo-Johnson transform `Ψ_γ⁻¹ : ℝ → ℝ` for `γ ∈ [-1, 1]`. -/
noncomputable def yeoJohnsonInv (γ y : ℝ) : ℝ :=
  if 0 ≤ y then
    if γ = 1 then Real.exp y - 1 else (1 + (1 - γ) * y) ^ (1 / (1 - γ)) - 1
  else
    if γ = -1 then 1 - Real.exp (-y) else 1 - (1 - (1 + γ) * y) ^ (1 / (1 + γ))

/-- Definitional unfolding of `yeoJohnsonInv`. -/
theorem yeoJohnsonInv_def (γ y : ℝ) :
    yeoJohnsonInv γ y =
      if 0 ≤ y then
        if γ = 1 then Real.exp y - 1 else (1 + (1 - γ) * y) ^ (1 / (1 - γ)) - 1
      else
        if γ = -1 then 1 - Real.exp (-y) else 1 - (1 - (1 + γ) * y) ^ (1 / (1 + γ)) := by
  unfold yeoJohnsonInv
  rfl

/-- `Ψ_γ⁻¹(0) = 0` for every `γ ∈ ℝ`. -/
@[simp]
theorem yeoJohnsonInv_zero_right (γ : ℝ) : yeoJohnsonInv γ 0 = 0 := by
  simp [yeoJohnsonInv_def]

/-- At `γ = 0`, `Ψ_0⁻¹` is the identity map `y ↦ y`. -/
@[simp]
theorem yeoJohnsonInv_zero_left (y : ℝ) : yeoJohnsonInv 0 y = y := by
  rw [yeoJohnsonInv_def]
  split_ifs with hy h1 h2
  · norm_num at h1
  · norm_num
  · norm_num at h2
  · norm_num

/-- Left inverse property `Ψ_γ⁻¹(Ψ_γ(x)) = x` for `γ ∈ [-1, 1]` and all `x ∈ ℝ`. -/
theorem yeoJohnsonInv_yeoJohnson {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    yeoJohnsonInv γ (yeoJohnson γ x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ yeoJohnson γ x := (yeoJohnson_nonneg_iff γ x).mpr hx
    simp only [yeoJohnsonInv_def, hy, ↓reduceIte]
    by_cases hγ1 : γ = 1
    · subst hγ1
      have hx1 : 0 < x + 1 := by linarith
      simp only [yeoJohnson_nonneg_one hx, ↓reduceIte, Real.exp_log hx1]
      ring
    · simp only [yeoJohnson_nonneg_of_ne_one hx hγ1, hγ1, ↓reduceIte]
      have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
      have hbase : 0 ≤ x + 1 := by linarith
      have harg : 1 + (1 - γ) * (((x + 1) ^ (1 - γ) - 1) / (1 - γ)) = (x + 1) ^ (1 - γ) := by
        field_simp [h1γ]
        ring
      rw [harg, ← Real.rpow_mul hbase, mul_one_div_cancel h1γ, Real.rpow_one]
      ring
  · have hy : yeoJohnson γ x < 0 := (yeoJohnson_lt_zero_iff γ x).mpr hx
    simp only [yeoJohnsonInv_def, not_le.mpr hy, ↓reduceIte]
    by_cases hγm1 : γ = -1
    · subst hγm1
      have hx1 : 0 < 1 - x := by linarith
      simp only [yeoJohnson_neg_neg_one hx, ↓reduceIte, neg_neg, Real.exp_log hx1]
      ring
    · simp only [yeoJohnson_neg_of_ne_neg_one hx hγm1, hγm1, ↓reduceIte]
      have h1γ : 1 + γ ≠ 0 := by intro h; apply hγm1; linarith
      have hbase : 0 ≤ 1 - x := by linarith
      have harg : 1 - (1 + γ) * ((1 - (1 - x) ^ (1 + γ)) / (1 + γ)) = (1 - x) ^ (1 + γ) := by
        field_simp [h1γ]
        ring
      rw [harg, ← Real.rpow_mul hbase, mul_one_div_cancel h1γ, Real.rpow_one]
      ring

/-- Right inverse property `Ψ_γ(Ψ_γ⁻¹(y)) = y` for `γ ∈ [-1, 1]` and all `y ∈ ℝ`. -/
theorem yeoJohnson_yeoJohnsonInv {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (y : ℝ) :
    yeoJohnson γ (yeoJohnsonInv γ y) = y := by
  rcases le_or_gt 0 y with hy | hy
  · by_cases hγ1 : γ = 1
    · subst hγ1
      have hx : 0 ≤ yeoJohnsonInv 1 y := by
        simp only [yeoJohnsonInv_def, hy, ↓reduceIte]
        linarith [Real.one_le_exp hy]
      rw [yeoJohnson_nonneg_one hx]
      simp only [yeoJohnsonInv_def, hy, ↓reduceIte, sub_add_cancel, Real.log_exp]
    · have h1γ_pos : 0 < 1 - γ := sub_pos.mpr (lt_of_le_of_ne hγ.2 hγ1)
      have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt h1γ_pos
      have hbase : 1 ≤ 1 + (1 - γ) * y := by nlinarith
      have hx : 0 ≤ yeoJohnsonInv γ y := by
        simp only [yeoJohnsonInv_def, hy, ↓reduceIte, hγ1]
        linarith [Real.one_le_rpow hbase (le_of_lt (one_div_pos.mpr h1γ_pos))]
      rw [yeoJohnson_nonneg_of_ne_one hx hγ1]
      simp only [yeoJohnsonInv_def, hy, ↓reduceIte, hγ1, sub_add_cancel]
      rw [← Real.rpow_mul (by linarith : 0 ≤ 1 + (1 - γ) * y),
        one_div_mul_cancel h1γ_ne, Real.rpow_one]
      field_simp [h1γ_ne]
      ring
  · by_cases hγm1 : γ = -1
    · subst hγm1
      have hx : yeoJohnsonInv (-1) y < 0 := by
        simp only [yeoJohnsonInv_def, not_le.mpr hy, ↓reduceIte]
        linarith [Real.one_lt_exp_iff.mpr (neg_pos.mpr hy)]
      rw [yeoJohnson_neg_neg_one hx]
      simp only [yeoJohnsonInv_def, not_le.mpr hy, ↓reduceIte, sub_sub_cancel, Real.log_exp,
        neg_neg]
    · have h1γ_pos : 0 < 1 + γ := by
        have := lt_of_le_of_ne hγ.1 (Ne.symm hγm1)
        linarith
      have h1γ_ne : 1 + γ ≠ 0 := ne_of_gt h1γ_pos
      have hbase : 1 < 1 - (1 + γ) * y := by nlinarith
      have hx : yeoJohnsonInv γ y < 0 := by
        simp only [yeoJohnsonInv_def, not_le.mpr hy, ↓reduceIte, hγm1]
        linarith [Real.one_lt_rpow hbase (one_div_pos.mpr h1γ_pos)]
      rw [yeoJohnson_neg_of_ne_neg_one hx hγm1]
      simp only [yeoJohnsonInv_def, not_le.mpr hy, ↓reduceIte, hγm1, sub_sub_cancel]
      rw [← Real.rpow_mul (by linarith : 0 ≤ 1 - (1 + γ) * y),
        one_div_mul_cancel h1γ_ne, Real.rpow_one]
      field_simp [h1γ_ne]
      ring

/-- For `γ ∈ [-1, 1]`, `yeoJohnson γ : ℝ → ℝ` is surjective onto `ℝ` (unbounded codomain). -/
theorem yeoJohnson_surjective {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) :
    Function.Surjective (yeoJohnson γ) :=
  fun y ↦ ⟨yeoJohnsonInv γ y, yeoJohnson_yeoJohnsonInv hγ y⟩

/-- For `γ ∈ [-1, 1]`, `yeoJohnson γ : ℝ → ℝ` is bijective. -/
theorem yeoJohnson_bijective {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) :
    Function.Bijective (yeoJohnson γ) :=
  ⟨(yeoJohnson_strictMono γ).injective, yeoJohnson_surjective hγ⟩

/-- Bundled order isomorphism `ℝ ≃o ℝ` induced by `yeoJohnson γ` for `γ ∈ [-1, 1]`. -/
noncomputable def yeoJohnsonOrderIso {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) : ℝ ≃o ℝ where
  toFun := yeoJohnson γ
  invFun := yeoJohnsonInv γ
  left_inv := yeoJohnsonInv_yeoJohnson hγ
  right_inv := yeoJohnson_yeoJohnsonInv hγ
  map_rel_iff' := (yeoJohnson_strictMono γ).le_iff_le

/-- Bundled homeomorphism `ℝ ≃ₜ ℝ` induced by `yeoJohnson γ` for `γ ∈ [-1, 1]`. -/
noncomputable def yeoJohnsonHomeomorph {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) : ℝ ≃ₜ ℝ :=
  (yeoJohnsonOrderIso hγ).toHomeomorph

/-- Derivative of `yeoJohnsonInv γ` at `y` via the inverse function theorem for `γ ∈ [-1, 1]`. -/
theorem hasDerivAt_yeoJohnsonInv {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (y : ℝ) :
    HasDerivAt (yeoJohnsonInv γ) (1 / yeoJohnsonDeriv γ (yeoJohnsonInv γ y)) y := by
  have hd : HasDerivAt (yeoJohnson γ) (yeoJohnsonDeriv γ (yeoJohnsonInv γ y))
      (yeoJohnsonInv γ y) :=
    hasDerivAt_yeoJohnson γ (yeoJohnsonInv γ y)
  have hd_ne : yeoJohnsonDeriv γ (yeoJohnsonInv γ y) ≠ 0 :=
    ne_of_gt (yeoJohnsonDeriv_pos γ _)
  have hinv := hd.of_local_left_inverse
    (yeoJohnsonHomeomorph hγ).continuous_symm.continuousAt
    hd_ne
    (Eventually.of_forall (yeoJohnson_yeoJohnsonInv hγ))
  have hfun : (⇑(yeoJohnsonHomeomorph hγ).symm) = yeoJohnsonInv γ := rfl
  rw [hfun, ← one_div] at hinv
  exact hinv

/-! ### Composite Utility-Ergodicity Map `Ψ_η ∘ Ψ_γ⁻¹` -/

/-- The composite utility-ergodicity function `Φ_{γ,η}(u) = Ψ_η(Ψ_γ⁻¹(u))`. -/
noncomputable def yjComposite (γ η u : ℝ) : ℝ :=
  yeoJohnson η (yeoJohnsonInv γ u)

/-- Definitional unfolding of `yjComposite`. -/
theorem yjComposite_def (γ η u : ℝ) :
    yjComposite γ η u = yeoJohnson η (yeoJohnsonInv γ u) := by
  unfold yjComposite
  rfl

/-- When `η = γ ∈ [-1, 1]`, `yjComposite γ γ` is the identity map. -/
@[simp]
theorem yjComposite_self {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (u : ℝ) :
    yjComposite γ γ u = u :=
  yeoJohnson_yeoJohnsonInv hγ u

/-- For `γ ∈ [-1, 1]`, `yjComposite γ η` is strictly increasing on `ℝ`. -/
theorem yjComposite_strictMono {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η : ℝ) :
    StrictMono (yjComposite γ η) :=
  (yeoJohnson_strictMono η).comp (yeoJohnsonOrderIso hγ).symm.strictMono

/-- Derivative of `yjComposite γ η` at `u` for `γ ∈ [-1, 1]`. -/
theorem hasDerivAt_yjComposite {γ : ℝ} (hγ : γ ∈ Icc (-1 : ℝ) 1) (η u : ℝ) :
    HasDerivAt (yjComposite γ η)
      (yeoJohnsonDeriv η (yeoJohnsonInv γ u) / yeoJohnsonDeriv γ (yeoJohnsonInv γ u)) u := by
  have h1 := hasDerivAt_yeoJohnson η (yeoJohnsonInv γ u)
  have h2 := hasDerivAt_yeoJohnsonInv hγ u
  convert h1.comp u h2 using 1
  · ext t; exact yjComposite_def γ η t
  · ring

/-- For `γ ∈ [0, 1)` and `η < γ`, `yjComposite γ η` is strictly convex on `[0, ∞)`
(Jensen's inequality makes the indifference threshold `λ_T` exceed `μ`). -/
theorem strictConvexOn_yjComposite_Ici {γ η : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (hηγ : η < γ) :
    StrictConvexOn ℝ (Ici 0) (yjComposite γ η) := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt h1γ
  let d1 : ℝ → ℝ := fun u ↦ (1 + (1 - γ) * u) ^ ((γ - η) / (1 - γ))
  let d2 : ℝ → ℝ := fun u ↦ (γ - η) * (1 + (1 - γ) * u) ^ ((γ - η) / (1 - γ) - 1)
  have hd1_eq : ∀ u ∈ Ici (0 : ℝ),
      deriv (yjComposite γ η) u = d1 u := by
    intro u (hu : 0 ≤ u)
    rw [(hasDerivAt_yjComposite hγ_Icc η u).deriv]
    have hx : 0 ≤ yeoJohnsonInv γ u := by
      rw [← yeoJohnson_nonneg_iff γ, yeoJohnson_yeoJohnsonInv hγ_Icc]
      exact hu
    unfold yeoJohnsonDeriv
    simp only [hx, ↓reduceIte]
    have hbase : yeoJohnsonInv γ u + 1 = (1 + (1 - γ) * u) ^ (1 / (1 - γ)) := by
      simp only [yeoJohnsonInv_def, hu, ↓reduceIte, ne_of_lt hγ.2, sub_add_cancel]
    have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
    rw [hbase, ← Real.rpow_mul (le_of_lt hb_pos), ← Real.rpow_mul (le_of_lt hb_pos),
      ← Real.rpow_sub hb_pos]
    congr 1
    field_simp [h1γ_ne]
    ring
  have hd2_has : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivAt d1 (d2 u) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + (1 - γ) * t) (1 - γ) u := by
      simpa using ((hasDerivAt_id u).const_mul (1 - γ)).const_add 1
    have hd_pow := hd_lin.rpow_const (p := (γ - η) / (1 - γ)) (Or.inl (ne_of_gt hb_pos))
    convert hd_pow using 1
    dsimp [d2]
    field_simp [h1γ_ne]
  refine strictConvexOn_of_deriv2_pos (convex_Ici 0)
    (fun u _ ↦ (hasDerivAt_yjComposite hγ_Icc η u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ici] at hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hev : deriv (yjComposite γ η) =ᶠ[𝓝 u] d1 := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact hd1_eq t (le_of_lt ht)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [(hd2_has u (by rwa [interior_Ici])).congr_of_eventuallyEq hev |>.deriv]
  dsimp [d2]
  have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
  exact mul_pos (sub_pos.mpr hηγ) (Real.rpow_pos_of_pos hb_pos _)

/-- For `γ ∈ [0, 1)` and `γ < η`, `yjComposite γ η` is strictly concave on `[0, ∞)`
(Jensen's inequality makes the indifference threshold `λ_T` lie strictly below `μ`). -/
theorem strictConcaveOn_yjComposite_Ici {γ η : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (hγη : γ < η) :
    StrictConcaveOn ℝ (Ici 0) (yjComposite γ η) := by
  have hγ_Icc : γ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hγ.1], le_of_lt hγ.2⟩
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1γ_ne : 1 - γ ≠ 0 := ne_of_gt h1γ
  let d1 : ℝ → ℝ := fun u ↦ (1 + (1 - γ) * u) ^ ((γ - η) / (1 - γ))
  let d2 : ℝ → ℝ := fun u ↦ (γ - η) * (1 + (1 - γ) * u) ^ ((γ - η) / (1 - γ) - 1)
  have hd1_eq : ∀ u ∈ Ici (0 : ℝ),
      deriv (yjComposite γ η) u = d1 u := by
    intro u (hu : 0 ≤ u)
    rw [(hasDerivAt_yjComposite hγ_Icc η u).deriv]
    have hx : 0 ≤ yeoJohnsonInv γ u := by
      rw [← yeoJohnson_nonneg_iff γ, yeoJohnson_yeoJohnsonInv hγ_Icc]
      exact hu
    unfold yeoJohnsonDeriv
    simp only [hx, ↓reduceIte]
    have hbase : yeoJohnsonInv γ u + 1 = (1 + (1 - γ) * u) ^ (1 / (1 - γ)) := by
      simp only [yeoJohnsonInv_def, hu, ↓reduceIte, ne_of_lt hγ.2, sub_add_cancel]
    have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
    rw [hbase, ← Real.rpow_mul (le_of_lt hb_pos), ← Real.rpow_mul (le_of_lt hb_pos),
      ← Real.rpow_sub hb_pos]
    congr 1
    field_simp [h1γ_ne]
    ring
  have hd2_has : ∀ u ∈ interior (Ici (0 : ℝ)), HasDerivAt d1 (d2 u) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu0 : 0 ≤ u := le_of_lt hu
    have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 1 + (1 - γ) * t) (1 - γ) u := by
      simpa using ((hasDerivAt_id u).const_mul (1 - γ)).const_add 1
    have hd_pow := hd_lin.rpow_const (p := (γ - η) / (1 - γ)) (Or.inl (ne_of_gt hb_pos))
    convert hd_pow using 1
    dsimp [d2]
    field_simp [h1γ_ne]
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
    (fun u _ ↦ (hasDerivAt_yjComposite hγ_Icc η u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ici] at hu
  have hu0 : 0 ≤ u := le_of_lt hu
  have hev : deriv (yjComposite γ η) =ᶠ[𝓝 u] d1 := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact hd1_eq t (le_of_lt ht)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [(hd2_has u (by rwa [interior_Ici])).congr_of_eventuallyEq hev |>.deriv]
  dsimp [d2]
  have hb_pos : 0 < 1 + (1 - γ) * u := by nlinarith
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hγη) (Real.rpow_pos_of_pos hb_pos _)

end Papers.arxiv_2308_07054
