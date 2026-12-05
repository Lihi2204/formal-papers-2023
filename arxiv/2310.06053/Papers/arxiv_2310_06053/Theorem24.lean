module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagesh Kale, "New Retarded Nonlinear
   Integral Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications",
   arXiv:2310.06053 (v1), https://arxiv.org/abs/2310.06053. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06053.ClassicalAndRetardedHelpers

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Theorem 2.4 (`\label{t3}`), Erratum Counterexample, and Remark 2.1 (`arXiv:2310.06053`)

Formalizes Theorem 2.4 (`\label{t3}`) of Nagesh Kale, *New Retarded Nonlinear Integral
Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications* (`arXiv:2310.06053v1`),
in both the direct `[0, δ]` form and the inverse-delay `[0, f δ]` form `\eqref{3e9}` using the
corrected constant `zeta6 γ₃ κ`, together with a counterexample to the misprinted `zeta6Paper`
step, the specialization in Remark 2.1 (Shakoor et al. 2023), and a joint non-vacuity witness
for Theorems 2.3 and 2.4.

## Main declarations
- `Papers.«arxiv-2310.06053».theorem_2_4_direct`: direct `[0, δ]` bound for Theorem 2.4
  (`\label{t3}`).
- `Papers.«arxiv-2310.06053».theorem_2_4_inv`: inverse-delay `[0, f δ]` bound `\eqref{3e9}` for
  Theorem 2.4 (`\label{t3}`).
- `Papers.«arxiv-2310.06053».theorem_2_4_zeta6Paper_step_counterexample`: counterexample to the
  misprinted `zeta6Paper` step in Theorem 2.4.
- `Papers.«arxiv-2310.06053».remark_2_1_shakoor_specialization`: Remark 2.1 specialization at
  `γ₁ = γ₂ = 1`, `γ₃ = p`, `κ = 1`.
- `Papers.«arxiv-2310.06053».integro_diff_hypotheses_inhabited`: joint non-vacuity witness for
  `theorem_2_3_inv` and `theorem_2_4_inv`.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2, Theorem 2.4 (`\label{t3}`, `\eqref{3e9}`) and Remark 2.1.
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### Theorem 2.4 (`\label{t3}`), Erratum Counterexample, and Remark 2.1 -/

section Theorem24

/-- **Theorem 2.4 (`\label{t3}`, direct `[0, δ]` bound)**: Under the hypotheses of Theorem 2.4
(`γ₁ ≥ γ₂ ≥ 1`, `γ₃ ≥ 1`, `0 < κ`, `u 0 = 0`, `1 ≤ a δ`, `0 ≤ f δ ≤ δ`, `a, f` nondecreasing
`C¹` on `[0, ∞)`), using the corrected constant `zeta6 γ₃ κ = ((γ₃ - 1) / γ₃) * κ ^ (1 / γ₃)` and
retaining the `ζ₃` factor in `ζ₃ * ζ₆ * f' s * Ψ₂ (f s)` gives the explicit exponential bound on
`[0, δ]`. -/
theorem theorem_2_4_direct {u u' a f Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ} {γ₁ γ₂ γ₃ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hu'_cont : ContinuousOn u' (Ici 0)) (hu'_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha_diff : ContDiffOn ℝ 1 a (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ici 0))
    (ha_mono : MonotoneOn a (Ici 0)) (hf_mono : MonotoneOn f (Ici 0))
    (ha1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf0 : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ f δ) (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hu0 : u 0 = 0) (hu_deriv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hγ₃ : 1 ≤ γ₃) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ),
      (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
          ((u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) ^ (1 / γ₃)) :
    ∀ δ ∈ Ici (0 : ℝ),
      let ζ₁ := zeta1 γ₁ κ
      let ζ₂ := zeta2 γ₁ κ
      let ζ₃ := zeta3 γ₁ γ₂ κ
      let ζ₄ := zeta4 γ₁ γ₂ κ
      let ζ₅ := zeta5 γ₃ κ
      let ζ₆ := zeta6 γ₃ κ
      let a' := derivWithin a (Ici 0)
      let f' := derivWithin f (Ici 0)
      let B : ℝ → ℝ := fun s ↦
        s * ζ₁ * f' s * Ψ₁ (f s) + ζ₃ * ζ₅ * f' s * Ψ₂ (f s) +
          (ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)
      let G : ℝ → ℝ := fun s ↦
        ζ₃ * a' s + ζ₂ * ζ₃ * s * f' s * Ψ₁ (f s) + ζ₃ * ζ₆ * f' s * Ψ₂ (f s) +
          s * ζ₂ * f' s * Ψ₃ (f s)
      u δ ≤ δ * ζ₂ + (ζ₁ / ζ₃) * δ *
        ((ζ₃ * a 0 + ζ₄) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
          ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) := by
  intro δ hδ
  dsimp only
  have hδ0 : 0 ≤ δ := hδ
  have hγ₂_pos : 0 < γ₂ := zero_lt_one.trans_le hγ₂
  have hγ₁ : 1 ≤ γ₁ := hγ₂.trans hγ₁₂
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans_le hγ₁
  have hγ₃_pos : 0 < γ₃ := zero_lt_one.trans_le hγ₃
  let ζ₁ := zeta1 γ₁ κ; let ζ₂ := zeta2 γ₁ κ
  let ζ₃ := zeta3 γ₁ γ₂ κ; let ζ₄ := zeta4 γ₁ γ₂ κ
  let ζ₅ := zeta5 γ₃ κ; let ζ₆ := zeta6 γ₃ κ
  have hζ₁_pos : 0 < ζ₁ := zeta1_pos hγ₁_pos hκ
  have hζ₂_nonneg : 0 ≤ ζ₂ := zeta2_nonneg hγ₁ hκ
  have hζ₃_pos : 0 < ζ₃ := zeta3_pos hγ₁_pos hγ₂_pos hκ
  have hζ₄_nonneg : 0 ≤ ζ₄ := zeta4_nonneg hγ₁_pos hγ₁₂ hκ
  have hζ₅_pos : 0 < ζ₅ := zeta5_pos hγ₃_pos hκ
  have hζ₆_nonneg : 0 ≤ ζ₆ := zeta6_nonneg hγ₃ hκ
  let Φ : ℝ → ℝ := fun θ ↦ ((u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) ^ (1 / γ₃)
  have hΦ_inner_cont :
      ContinuousOn (fun θ ↦ (u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) (Ici 0) :=
    (hu'_cont.rpow_const fun _ _ ↦ Or.inr hγ₂_pos.le).add
      (continuousOn_integral_comp_Ici (hΨ₃_cont.mul hu_cont) continuousOn_id fun _ h ↦ h)
  have hΦ_inner_nonneg : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ (u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ :=
    fun θ hθ ↦ add_nonneg (Real.rpow_nonneg (hu'_nonneg θ hθ) γ₂)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦
        mul_nonneg (hΨ₃_nonneg ξ hξ.1) (hu_nonneg ξ hξ.1))
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    hΦ_inner_cont.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hγ₃_pos.le)
  have hΦ_nonneg : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ Φ θ :=
    fun θ hθ ↦ Real.rpow_nonneg (hΦ_inner_nonneg θ hθ) _
  let v : ℝ → ℝ := retardedPotential u a f Ψ₁ Ψ₂ Φ
  let a' := derivWithin a (Ici 0); let f' := derivWithin f (Ici 0)
  let v' : ℝ → ℝ := fun s ↦ a' s + f' s * Ψ₁ (f s) * u (f s) + f' s * Ψ₂ (f s) * Φ (f s)
  obtain ⟨hv_cont, hv_mono, _, hv_nonneg, hv0, hu_lin,
    ha'_cont, hf'_cont, ha'_nonneg, hf'_nonneg, hdv⟩ :=
    retardedPotential_props hu_cont hu_nonneg hu'_cont hu'_nonneg hΨ₁_cont hΨ₁_nonneg
      hΨ₂_cont hΨ₂_nonneg ha_diff hf_diff ha_mono hf_mono ha1 hf0 hfle hu0 hu_deriv
      hΦ_cont hΦ_nonneg hγ₁ hκ hineq
  let L : ℝ → ℝ := fun ξ ↦ Ψ₃ ξ * (ξ * ζ₁ * v ξ + ξ * ζ₂)
  have hL_cont : ContinuousOn L (Ici 0) :=
    hΨ₃_cont.mul (((continuousOn_id.mul continuousOn_const).mul hv_cont).add
      (continuousOn_id.mul continuousOn_const))
  have hL_nonneg : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ L ξ := fun ξ hξ ↦
    mul_nonneg (hΨ₃_nonneg ξ hξ)
      (add_nonneg (mul_nonneg (mul_nonneg hξ hζ₁_pos.le) (hv_nonneg ξ hξ))
        (mul_nonneg hξ hζ₂_nonneg))
  let z : ℝ → ℝ := fun s ↦ ζ₃ * v s + ζ₄ + ∫ ξ in (0 : ℝ)..f s, L ξ
  let z' : ℝ → ℝ := fun s ↦ ζ₃ * v' s + f' s * L (f s)
  have hdz : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' s) (Ici 0) s := fun s hs ↦
    (((hdv s hs).const_mul ζ₃).add_const ζ₄ |>.add
      (hasDerivWithinAt_integral_comp_Ici hL_cont hf_diff hf0 hs)).congr_deriv
      (by dsimp only [z']; ring)
  have hz_ge : ∀ s ∈ Ici (0 : ℝ), ζ₃ * v s ≤ z s := fun s hs ↦ by
    have hint : 0 ≤ ∫ ξ in (0 : ℝ)..f s, L ξ :=
      intervalIntegral.integral_nonneg (hf0 s hs) fun ξ hξ ↦ hL_nonneg ξ hξ.1
    dsimp only [z]; linarith
  have hz_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ z s := fun s hs ↦
    (mul_nonneg hζ₃_pos.le (hv_nonneg s hs)).trans (hz_ge s hs)
  have hv_le_z : ∀ s ∈ Ici (0 : ℝ), v s ≤ (1 / ζ₃) * z s := fun s hs ↦ by
    have hmul := mul_le_mul_of_nonneg_left (hz_ge s hs) (one_div_nonneg.mpr hζ₃_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hζ₃_pos.ne', one_mul] at hmul
  have hΦ_le_z : ∀ s ∈ Ici (0 : ℝ), Φ (f s) ≤ ζ₅ * z s + ζ₆ := fun s hs ↦ by
    have hfs_mem : f s ∈ Ici (0 : ℝ) := hf0 s hs
    have hfs_le : f s ≤ s := hfle s hs
    have hu'f : (u' (f s)) ^ γ₂ ≤ ζ₃ * v s + ζ₄ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hu'_nonneg (f s) hfs_mem) γ₁)
        (hineq (f s) hfs_mem) (div_nonneg hγ₂_pos.le hγ₁_pos.le)
      rw [← Real.rpow_mul (hu'_nonneg (f s) hfs_mem), mul_div_cancel₀ γ₂ hγ₁_pos.ne'] at h1
      change (u' (f s)) ^ γ₂ ≤ (v (f s)) ^ (γ₂ / γ₁) at h1
      have h2 : (v (f s)) ^ (γ₂ / γ₁) ≤ ζ₃ * v (f s) + ζ₄ :=
        rpow_div_le_zeta3_zeta4 (hv_nonneg (f s) hfs_mem) hγ₂_pos.le hγ₁₂ hγ₁_pos.ne' hκ
      have h3 : ζ₃ * v (f s) ≤ ζ₃ * v s :=
        mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs hfs_le) hζ₃_pos.le
      linarith
    have hint_le : (∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * u ξ) ≤ ∫ ξ in (0 : ℝ)..f s, L ξ := by
      refine intervalIntegral.integral_mono_on (hf0 s hs)
        (((hΨ₃_cont.mul hu_cont).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (hf0 s hs))
        ((hL_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (hf0 s hs)) fun ξ hξ ↦ ?_
      have hξ_lin : u ξ ≤ ξ * ζ₁ * v ξ + ξ * ζ₂ := by have := hu_lin ξ hξ.1; linarith
      exact mul_le_mul_of_nonneg_left hξ_lin (hΨ₃_nonneg ξ hξ.1)
    have htot : (u' (f s)) ^ γ₂ + ∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * u ξ ≤ z s := by
      dsimp only [z]; linarith
    exact (Real.rpow_le_rpow (hΦ_inner_nonneg (f s) hfs_mem) htot
      (one_div_nonneg.mpr hγ₃_pos.le)).trans (rpow_inv_le_zeta5_zeta6 (hz_nonneg s hs) hγ₃ hκ)
  let B : ℝ → ℝ := fun s ↦
    s * ζ₁ * f' s * Ψ₁ (f s) + ζ₃ * ζ₅ * f' s * Ψ₂ (f s) +
      (ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)
  let G : ℝ → ℝ := fun s ↦
    ζ₃ * a' s + ζ₂ * ζ₃ * s * f' s * Ψ₁ (f s) + ζ₃ * ζ₆ * f' s * Ψ₂ (f s) +
      s * ζ₂ * f' s * Ψ₃ (f s)
  have hz_cont : ContinuousOn z (Icc 0 δ) :=
    (((hv_cont.const_mul ζ₃).add continuousOn_const).add
      (continuousOn_integral_comp_Ici hL_cont hf_diff.continuousOn hf0)).mono Icc_subset_Ici_self
  have hz'_cont : ContinuousOn z' (Icc 0 δ) := by
    have hv'_cont : ContinuousOn v' (Ici 0) :=
      (ha'_cont.add ((hf'_cont.mul (continuousOn_comp_f hΨ₁_cont hf_diff hf0)).mul
        (continuousOn_comp_f hu_cont hf_diff hf0))).add
        ((hf'_cont.mul (continuousOn_comp_f hΨ₂_cont hf_diff hf0)).mul
          (continuousOn_comp_f hΦ_cont hf_diff hf0))
    exact ((hv'_cont.const_mul ζ₃).add
      (hf'_cont.mul (continuousOn_comp_f hL_cont hf_diff hf0))).mono Icc_subset_Ici_self
  have hB_cont : ContinuousOn B (Icc 0 δ) :=
    (((((continuousOn_id.mul continuousOn_const).mul hf'_cont).mul
      (continuousOn_comp_f hΨ₁_cont hf_diff hf0)).add
      ((hf'_cont.const_mul (ζ₃ * ζ₅)).mul
        (continuousOn_comp_f hΨ₂_cont hf_diff hf0))).add
      (((continuousOn_id.const_mul (ζ₁ / ζ₃)).mul hf'_cont).mul
        (continuousOn_comp_f hΨ₃_cont hf_diff hf0))).mono Icc_subset_Ici_self
  have hG_cont : ContinuousOn G (Icc 0 δ) :=
    ((((ha'_cont.const_mul ζ₃).add
      (((continuousOn_id.const_mul (ζ₂ * ζ₃)).mul hf'_cont).mul
        (continuousOn_comp_f hΨ₁_cont hf_diff hf0))).add
      ((hf'_cont.const_mul (ζ₃ * ζ₆)).mul (continuousOn_comp_f hΨ₂_cont hf_diff hf0))).add
      (((continuousOn_id.mul continuousOn_const).mul hf'_cont).mul
        (continuousOn_comp_f hΨ₃_cont hf_diff hf0))).mono Icc_subset_Ici_self
  have hB_nonneg : ∀ s ∈ Icc 0 δ, 0 ≤ B s := fun s hs ↦ by
    have hfs_mem : f s ∈ Ici (0 : ℝ) := hf0 s hs.1
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg hs.1 hζ₁_pos.le) (hf'_nonneg s hs.1))
        (hΨ₁_nonneg (f s) hfs_mem)
    · exact mul_nonneg (mul_nonneg (mul_nonneg hζ₃_pos.le hζ₅_pos.le) (hf'_nonneg s hs.1))
        (hΨ₂_nonneg (f s) hfs_mem)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hζ₁_pos.le hζ₃_pos.le) hs.1)
        (hf'_nonneg s hs.1)) (hΨ₃_nonneg (f s) hfs_mem)
  have hdiff_ineq : ∀ s ∈ Icc 0 δ, z' s ≤ B s * z s + G s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hfs_mem : f s ∈ Ici (0 : ℝ) := hf0 s hs0
    have hfs_le : f s ≤ s := hfle s hs0
    have huf_le : u (f s) ≤ s * ζ₁ * v s + s * ζ₂ := by
      have h1 := hu_lin (f s) hfs_mem
      have h2 : ζ₁ * v (f s) + ζ₂ ≤ ζ₁ * v s + ζ₂ := by
        linarith [mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs0 hfs_le) hζ₁_pos.le]
      calc
        u (f s) ≤ f s * (ζ₁ * v (f s) + ζ₂) := h1
        _ ≤ s * (ζ₁ * v s + ζ₂) := mul_le_mul hfs_le h2
          (add_nonneg (mul_nonneg hζ₁_pos.le (hv_nonneg (f s) hfs_mem)) hζ₂_nonneg) hs0
        _ = s * ζ₁ * v s + s * ζ₂ := by ring
    have hLf_le : L (f s) ≤ Ψ₃ (f s) * (s * ζ₁ * v s + s * ζ₂) := by
      have hvm : ζ₁ * v (f s) ≤ ζ₁ * v s :=
        mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs0 hfs_le) hζ₁_pos.le
      have hprod1 : f s * (ζ₁ * v (f s)) ≤ s * (ζ₁ * v s) :=
        mul_le_mul hfs_le hvm (mul_nonneg hζ₁_pos.le (hv_nonneg (f s) hfs_mem)) hs0
      have hprod2 : f s * ζ₂ ≤ s * ζ₂ := mul_le_mul_of_nonneg_right hfs_le hζ₂_nonneg
      have h1 : f s * ζ₁ * v (f s) + f s * ζ₂ ≤ s * ζ₁ * v s + s * ζ₂ := by linarith
      exact mul_le_mul_of_nonneg_left h1 (hΨ₃_nonneg (f s) hfs_mem)
    have hv'_le : v' s ≤ a' s + f' s * Ψ₁ (f s) * (s * ζ₁ * v s + s * ζ₂) +
        f' s * Ψ₂ (f s) * (ζ₅ * z s + ζ₆) := by
      have h1 := mul_le_mul_of_nonneg_left huf_le
        (mul_nonneg (hf'_nonneg s hs0) (hΨ₁_nonneg (f s) hfs_mem))
      have h2 := mul_le_mul_of_nonneg_left (hΦ_le_z s hs0)
        (mul_nonneg (hf'_nonneg s hs0) (hΨ₂_nonneg (f s) hfs_mem))
      dsimp only [v']; linarith
    have hz'_step1 : z' s ≤ ζ₃ * (a' s + f' s * Ψ₁ (f s) * (s * ζ₁ * v s + s * ζ₂) +
        f' s * Ψ₂ (f s) * (ζ₅ * z s + ζ₆)) + f' s * Ψ₃ (f s) * (s * ζ₁ * v s + s * ζ₂) := by
      have h1 := mul_le_mul_of_nonneg_left hv'_le hζ₃_pos.le
      have h2 := mul_le_mul_of_nonneg_left hLf_le (hf'_nonneg s hs0)
      dsimp only [z']; linarith
    have hvz := hv_le_z s hs0
    have hc1 : 0 ≤ ζ₃ * f' s * Ψ₁ (f s) * s * ζ₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hζ₃_pos.le (hf'_nonneg s hs0))
        (hΨ₁_nonneg (f s) hfs_mem)) hs0) hζ₁_pos.le
    have hc2 : 0 ≤ f' s * Ψ₃ (f s) * s * ζ₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (hf'_nonneg s hs0) (hΨ₃_nonneg (f s) hfs_mem)) hs0)
        hζ₁_pos.le
    have hsub1 : ζ₃ * (f' s * Ψ₁ (f s) * (s * ζ₁ * v s)) ≤ (s * ζ₁ * f' s * Ψ₁ (f s)) * z s := by
      calc
        ζ₃ * (f' s * Ψ₁ (f s) * (s * ζ₁ * v s))
          = (ζ₃ * f' s * Ψ₁ (f s) * s * ζ₁) * v s := by ring
        _ ≤ (ζ₃ * f' s * Ψ₁ (f s) * s * ζ₁) * ((1 / ζ₃) * z s) :=
            mul_le_mul_of_nonneg_left hvz hc1
        _ = (s * ζ₁ * f' s * Ψ₁ (f s)) * z s := by field_simp [hζ₃_pos.ne']
    have hsub2 : f' s * Ψ₃ (f s) * (s * ζ₁ * v s) ≤ ((ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)) * z s := by
      calc
        f' s * Ψ₃ (f s) * (s * ζ₁ * v s)
          = (f' s * Ψ₃ (f s) * s * ζ₁) * v s := by ring
        _ ≤ (f' s * Ψ₃ (f s) * s * ζ₁) * ((1 / ζ₃) * z s) :=
            mul_le_mul_of_nonneg_left hvz hc2
        _ = ((ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)) * z s := by field_simp [hζ₃_pos.ne']
    have hexp1 : ζ₃ * (a' s + f' s * Ψ₁ (f s) * (s * ζ₁ * v s + s * ζ₂) +
        f' s * Ψ₂ (f s) * (ζ₅ * z s + ζ₆)) + f' s * Ψ₃ (f s) * (s * ζ₁ * v s + s * ζ₂) =
        ζ₃ * a' s + ζ₃ * (f' s * Ψ₁ (f s) * (s * ζ₁ * v s)) + ζ₂ * ζ₃ * s * f' s * Ψ₁ (f s) +
        (ζ₃ * ζ₅ * f' s * Ψ₂ (f s)) * z s + ζ₃ * ζ₆ * f' s * Ψ₂ (f s) +
        f' s * Ψ₃ (f s) * (s * ζ₁ * v s) + s * ζ₂ * f' s * Ψ₃ (f s) := by ring
    have hexp2 : B s * z s + G s =
        ζ₃ * a' s + (s * ζ₁ * f' s * Ψ₁ (f s)) * z s + ζ₂ * ζ₃ * s * f' s * Ψ₁ (f s) +
        (ζ₃ * ζ₅ * f' s * Ψ₂ (f s)) * z s + ζ₃ * ζ₆ * f' s * Ψ₂ (f s) +
        ((ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)) * z s + s * ζ₂ * f' s * Ψ₃ (f s) := by
      dsimp only [B, G]; ring
    linarith
  have hz_bound := le_mul_exp_add_integral_of_hasDerivAt_le hz_cont hz'_cont hB_cont hG_cont
    hB_nonneg (fun s hs ↦ (hdz s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hdiff_ineq δ ⟨hδ0, le_rfl⟩
  have hz0 : z 0 = ζ₃ * a 0 + ζ₄ := by
    dsimp only [z, v]; rw [hv0, f_zero_eq_zero hf0 hfle]; simp
  rw [hz0] at hz_bound
  have hv_bound : v δ ≤ (1 / ζ₃) * ((ζ₃ * a 0 + ζ₄) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
      ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) :=
    (hv_le_z δ hδ).trans (mul_le_mul_of_nonneg_left hz_bound (one_div_nonneg.mpr hζ₃_pos.le))
  have h1 := hu_lin δ hδ
  have h2 := mul_le_mul_of_nonneg_left hv_bound (mul_nonneg hδ0 hζ₁_pos.le)
  calc
    u δ ≤ δ * (ζ₁ * v δ + ζ₂) := h1
    _ = δ * ζ₂ + (δ * ζ₁) * v δ := by ring
    _ ≤ δ * ζ₂ + (δ * ζ₁) * ((1 / ζ₃) * ((ζ₃ * a 0 + ζ₄) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
          ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ))) := by linarith
    _ = δ * ζ₂ + (ζ₁ / ζ₃) * δ *
          ((ζ₃ * a 0 + ζ₄) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
            ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) := by ring

/-- **Theorem 2.4 (`\label{t3}`, inverse-delay `[0, f δ]` form)**: When `f` is strictly
increasing on `[0, ∞)` with `f 0 = 0`, changing variables `θ = f s` via `retardedInv f` transforms
`theorem_2_4_direct` into equation `\eqref{3e9}` with the corrected constant `zeta6 γ₃ κ` and
retaining the `ζ₃` factor in `ζ₃ * ζ₆ * Ψ₂ ξ`. -/
theorem theorem_2_4_inv {u u' a f Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ} {γ₁ γ₂ γ₃ κ : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hu'_cont : ContinuousOn u' (Ici 0)) (hu'_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha_diff : ContDiffOn ℝ 1 a (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ici 0))
    (ha_mono : MonotoneOn a (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0))
    (ha1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf0 : f 0 = 0) (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hu0 : u 0 = 0) (hu_deriv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ)
    (hγ₂ : 1 ≤ γ₂) (hγ₁₂ : γ₂ ≤ γ₁) (hγ₃ : 1 ≤ γ₃) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ),
      (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
          ((u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) ^ (1 / γ₃)) :
    ∀ δ ∈ Ici (0 : ℝ),
      let ζ₁ := zeta1 γ₁ κ
      let ζ₂ := zeta2 γ₁ κ
      let ζ₃ := zeta3 γ₁ γ₂ κ
      let ζ₄ := zeta4 γ₁ γ₂ κ
      let ζ₅ := zeta5 γ₃ κ
      let ζ₆ := zeta6 γ₃ κ
      let a' := derivWithin a (Ici 0)
      let H : ℝ → ℝ := fun θ ↦
        retardedInv f θ * ζ₁ * Ψ₁ θ + ζ₃ * ζ₅ * Ψ₂ θ + (ζ₁ / ζ₃) * retardedInv f θ * Ψ₃ θ
      let Gf : ℝ → ℝ := fun ξ ↦
        ζ₂ * ζ₃ * Ψ₁ ξ * retardedInv f ξ + ζ₃ * ζ₆ * Ψ₂ ξ + retardedInv f ξ * ζ₂ * Ψ₃ ξ
      u δ ≤ δ * ζ₂ + (ζ₁ / ζ₃) * δ *
        ((ζ₃ * a 0 + ζ₄) * Real.exp (∫ θ in (0 : ℝ)..f δ, H θ) +
          (∫ s in (0 : ℝ)..δ, (ζ₃ * a' s) * Real.exp (∫ θ in f s..f δ, H θ)) +
          ∫ ξ in (0 : ℝ)..f δ, Gf ξ * Real.exp (∫ θ in ξ..f δ, H θ)) := by
  intro δ hδ
  have hδ0 : 0 ≤ δ := hδ
  have hf_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ f s :=
    fun s hs ↦ hf0 ▸ hf_strict.monotoneOn self_mem_Ici hs hs
  have hdir := theorem_2_4_direct hu_cont hu_nonneg hu'_cont hu'_nonneg hΨ₁_cont hΨ₁_nonneg
    hΨ₂_cont hΨ₂_nonneg hΨ₃_cont hΨ₃_nonneg ha_diff hf_diff ha_mono hf_strict.monotoneOn
    ha1 hf_nonneg hfle hu0 hu_deriv hγ₂ hγ₁₂ hγ₃ hκ hineq δ hδ
  dsimp only at hdir ⊢
  set ζ₁ := zeta1 γ₁ κ; set ζ₂ := zeta2 γ₁ κ
  set ζ₃ := zeta3 γ₁ γ₂ κ; set ζ₄ := zeta4 γ₁ γ₂ κ
  set ζ₅ := zeta5 γ₃ κ; set ζ₆ := zeta6 γ₃ κ
  set a' := derivWithin a (Ici 0); set f' := derivWithin f (Ici 0)
  let B : ℝ → ℝ := fun s ↦
    s * ζ₁ * f' s * Ψ₁ (f s) + ζ₃ * ζ₅ * f' s * Ψ₂ (f s) +
      (ζ₁ / ζ₃) * s * f' s * Ψ₃ (f s)
  let G : ℝ → ℝ := fun s ↦
    ζ₃ * a' s + ζ₂ * ζ₃ * s * f' s * Ψ₁ (f s) + ζ₃ * ζ₆ * f' s * Ψ₂ (f s) +
      s * ζ₂ * f' s * Ψ₃ (f s)
  let H : ℝ → ℝ := fun θ ↦
    retardedInv f θ * ζ₁ * Ψ₁ θ + ζ₃ * ζ₅ * Ψ₂ θ + (ζ₁ / ζ₃) * retardedInv f θ * Ψ₃ θ
  let Ga : ℝ → ℝ := fun s ↦ ζ₃ * a' s
  let Gf : ℝ → ℝ := fun ξ ↦
    ζ₂ * ζ₃ * Ψ₁ ξ * retardedInv f ξ + ζ₃ * ζ₆ * Ψ₂ ξ + retardedInv f ξ * ζ₂ * Ψ₃ ξ
  have hfδ0 : 0 ≤ f δ := hf_nonneg δ hδ
  have hinv_cont : ContinuousOn (retardedInv f) (Icc 0 (f δ)) :=
    continuousOn_retardedInv hf_diff.continuousOn hf_strict hf0 hδ0
  have hH_cont : ContinuousOn H (Icc 0 (f δ)) :=
    (((hinv_cont.mul continuousOn_const).mul (hΨ₁_cont.mono Icc_subset_Ici_self)).add
      ((hΨ₂_cont.mono Icc_subset_Ici_self).const_mul (ζ₃ * ζ₅))).add
      ((hinv_cont.const_mul (ζ₁ / ζ₃)).mul (hΨ₃_cont.mono Icc_subset_Ici_self))
  have hGa_cont : ContinuousOn Ga (Icc 0 δ) :=
    ((continuousOn_derivWithin_Ici ha_diff).const_mul ζ₃).mono Icc_subset_Ici_self
  have hGf_cont : ContinuousOn Gf (Icc 0 (f δ)) :=
    ((((hΨ₁_cont.mono Icc_subset_Ici_self).const_mul (ζ₂ * ζ₃)).mul hinv_cont).add
      ((hΨ₂_cont.mono Icc_subset_Ici_self).const_mul (ζ₃ * ζ₆))).add
      ((hinv_cont.mul (continuousOn_const (c := ζ₂))).mul (hΨ₃_cont.mono Icc_subset_Ici_self))
  obtain ⟨htB, htG⟩ := retarded_inv_sum_transfer (B := B) (G := G)
    hf_diff hf_strict hf0 hδ0
    (continuousOn_const (c := (0 : ℝ))) hGa_cont hH_cont hGf_cont
    (fun s hs ↦ by dsimp only [B, H]; rw [retardedInv_apply_eq hf_strict hs.1]; ring)
    (fun s hs ↦ by dsimp only [G, Ga, Gf]; rw [retardedInv_apply_eq hf_strict hs.1]; ring)
  rw [htB, htG] at hdir
  simp only [intervalIntegral.integral_zero, zero_add] at hdir
  rwa [← add_assoc] at hdir

/-- **Counterexample to the misprinted `zeta6Paper` step in Theorem 2.4 (`\label{t3}`)**:
The paper prints `\zeta_6 = ((\gamma_3 - 1)/\gamma_1)\kappa^{1/\gamma_3}` (`zeta6Paper`) instead
of `((\gamma_3 - 1)/\gamma_3)\kappa^{1/\gamma_3}` (`zeta6`). For `ω = 2`, `γ₁ = 4`, `γ₃ = 2`,
`κ = 1`, the claimed Lemma 2.2 step `ω ^ (1 / γ₃) ≤ zeta5 γ₃ κ * ω + zeta6Paper γ₁ γ₃ κ` fails
(`√2 > 5 / 4`), whereas `zeta6 2 1` succeeds (`√2 ≤ 3 / 2`). -/
theorem theorem_2_4_zeta6Paper_step_counterexample :
    ¬ ((2 : ℝ) ^ (1 / (2 : ℝ)) ≤ zeta5 2 1 * 2 + zeta6Paper 4 2 1) ∧
      (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ zeta5 2 1 * 2 + zeta6 2 1 := by
  have hval_bad : zeta5 2 1 * 2 + zeta6Paper 4 2 1 = 5 / 4 := by
    simp [zeta5_def, zeta6Paper_def]; norm_num
  have hval_good : zeta5 2 1 * 2 + zeta6 2 1 = 3 / 2 := by
    simp [zeta5_def, zeta6_def]; norm_num
  rw [hval_bad, hval_good, ← Real.sqrt_eq_rpow]
  constructor
  · rw [not_le]
    have hlt : (5 / 4 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · have hgt : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-- **Remark 2.1**: Specializing `theorem_2_4_inv` at `γ₁ = 1`, `γ₂ = 1`, `γ₃ = p` (`1 ≤ p`), and
`κ = 1` (so `ζ₁ = ζ₃ = 1`, `ζ₂ = ζ₄ = 0`, `ζ₅ = 1 / p`, `ζ₆ = (p - 1) / p`) recovers the
retarded integro-differential inequality of Shakoor et al. (2023). -/
theorem remark_2_1_shakoor_specialization {u u' a f Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ} {p : ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (hu_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ)
    (hu'_cont : ContinuousOn u' (Ici 0)) (hu'_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ)
    (hΨ₁_cont : ContinuousOn Ψ₁ (Ici 0)) (hΨ₁_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ)
    (hΨ₂_cont : ContinuousOn Ψ₂ (Ici 0)) (hΨ₂_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ)
    (hΨ₃_cont : ContinuousOn Ψ₃ (Ici 0)) (hΨ₃_nonneg : ∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ)
    (ha_diff : ContDiffOn ℝ 1 a (Ici 0)) (hf_diff : ContDiffOn ℝ 1 f (Ici 0))
    (ha_mono : MonotoneOn a (Ici 0)) (hf_strict : StrictMonoOn f (Ici 0))
    (ha1 : ∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ)
    (hf0 : f 0 = 0) (hfle : ∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ)
    (hu0 : u 0 = 0) (hu_deriv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ)
    (hp : 1 ≤ p)
    (hineq : ∀ δ ∈ Ici (0 : ℝ),
      u' δ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ * (u' θ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) ^ (1 / p)) :
    ∀ δ ∈ Ici (0 : ℝ),
      let H : ℝ → ℝ := fun θ ↦
        retardedInv f θ * Ψ₁ θ + (1 / p) * Ψ₂ θ + retardedInv f θ * Ψ₃ θ
      u δ ≤ δ *
        (a 0 * Real.exp (∫ θ in (0 : ℝ)..f δ, H θ) +
          (∫ s in (0 : ℝ)..δ, derivWithin a (Ici 0) s * Real.exp (∫ θ in f s..f δ, H θ)) +
          ∫ ξ in (0 : ℝ)..f δ, (((p - 1) / p) * Ψ₂ ξ) * Real.exp (∫ θ in ξ..f δ, H θ)) := by
  have h := theorem_2_4_inv hu_cont hu_nonneg hu'_cont hu'_nonneg hΨ₁_cont hΨ₁_nonneg
    hΨ₂_cont hΨ₂_nonneg hΨ₃_cont hΨ₃_nonneg ha_diff hf_diff ha_mono hf_strict
    ha1 hf0 hfle hu0 hu_deriv le_rfl le_rfl hp zero_lt_one
    (fun δ hδ ↦ by simpa using hineq δ hδ)
  intro δ hδ
  have hδ := h δ hδ
  simpa [zeta1_one, zeta2_one, zeta3_one, zeta4_one, zeta5_one, zeta6_one] using hδ

end Theorem24

/-! ### Joint Non-Vacuity Witness for Theorems 2.3 and 2.4 -/

section NonVacuity

/-- **Joint non-vacuity witness**: The explicit non-degenerate data `u δ = δ`, `u' δ = 1`,
`a δ = 1 + δ`, `f δ = δ / 2`, `Ψ₁ = Ψ₂ = Ψ₃ = 1`, `γ₁ = 2`, `γ₂ = 2`, `γ₃ = 1`, `κ = 1`
jointly satisfies every hypothesis of `theorem_2_3_inv` and `theorem_2_4_inv`. -/
theorem integro_diff_hypotheses_inhabited :
    let u : ℝ → ℝ := fun δ ↦ δ
    let u' : ℝ → ℝ := fun _ ↦ 1
    let a : ℝ → ℝ := fun δ ↦ 1 + δ
    let f : ℝ → ℝ := fun δ ↦ δ / 2
    let Ψ₁ : ℝ → ℝ := fun _ ↦ 1
    let Ψ₂ : ℝ → ℝ := fun _ ↦ 1
    let Ψ₃ : ℝ → ℝ := fun _ ↦ 1
    let γ₁ : ℝ := 2
    let γ₂ : ℝ := 2
    let γ₃ : ℝ := 1
    let κ : ℝ := 1
    ContinuousOn u (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u δ) ∧
      ContinuousOn u' (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ u' δ) ∧
      ContinuousOn Ψ₁ (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₁ δ) ∧
      ContinuousOn Ψ₂ (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₂ δ) ∧
      ContinuousOn Ψ₃ (Ici 0) ∧ (∀ δ ∈ Ici (0 : ℝ), 0 ≤ Ψ₃ δ) ∧
      ContDiffOn ℝ 1 a (Ici 0) ∧ ContDiffOn ℝ 1 f (Ici 0) ∧
      MonotoneOn a (Ici 0) ∧ StrictMonoOn f (Ici 0) ∧
      (∀ δ ∈ Ici (0 : ℝ), 1 ≤ a δ) ∧ f 0 = 0 ∧ (∀ δ ∈ Ici (0 : ℝ), f δ ≤ δ) ∧
      u 0 = 0 ∧ (∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ) ∧
      (1 ≤ γ₁ ∧ 2 ≤ γ₂ ∧ 1 ≤ γ₃ ∧ γ₃ < γ₂ ∧ γ₂ ≤ γ₁ ∧ 0 < κ) ∧
      (∀ δ ∈ Ici (0 : ℝ),
        (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
          ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
            (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ∧
      (∀ δ ∈ Ici (0 : ℝ),
        (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
          ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
            ((u' θ) ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ) ^ (1 / γ₃)) := by
  refine ⟨continuousOn_id, fun _ h ↦ h, continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one, continuousOn_const, fun _ _ ↦ zero_le_one,
    continuousOn_const, fun _ _ ↦ zero_le_one,
    (contDiff_const.add contDiff_id).contDiffOn, (contDiff_id.div_const 2).contDiffOn,
    fun _ _ _ _ h ↦ by linarith, fun _ _ _ _ h ↦ by linarith,
    fun δ hδ ↦ by linarith [show (0 : ℝ) ≤ δ from hδ], by norm_num,
    fun δ hδ ↦ by linarith [show (0 : ℝ) ≤ δ from hδ], rfl,
    fun δ _ ↦ hasDerivAt_id δ, by norm_num, fun δ hδ ↦ ?_, fun δ hδ ↦ ?_⟩
  · dsimp only
    have hδ0 : 0 ≤ δ := hδ
    have hi1 : 0 ≤ ∫ θ in (0 : ℝ)..δ / 2, θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦ hθ.1
    have hi2 : 0 ≤ ∫ θ in (0 : ℝ)..δ / 2,
        (θ ^ (2 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ ^ (1 : ℝ)) ^ (1 / (2 : ℝ)) :=
      intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hθ.1 _)
          (intervalIntegral.integral_nonneg hθ.1 fun ξ hξ ↦ Real.rpow_nonneg hξ.1 _)) _
    have h1 : (1 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    simp only [one_mul] at hi2 ⊢; linarith
  · dsimp only
    have hδ0 : 0 ≤ δ := hδ
    have hi1 : 0 ≤ ∫ θ in (0 : ℝ)..δ / 2, θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦ hθ.1
    have hi2 : 0 ≤ ∫ θ in (0 : ℝ)..δ / 2,
        ((1 : ℝ) ^ (2 : ℝ) + ∫ ξ in (0 : ℝ)..θ, ξ) ^ (1 / (1 : ℝ)) :=
      intervalIntegral.integral_nonneg (by linarith) fun θ hθ ↦
        Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg zero_le_one _)
          (intervalIntegral.integral_nonneg hθ.1 fun ξ hξ ↦ hξ.1)) _
    have h1 : (1 : ℝ) ^ (2 : ℝ) = 1 := by norm_num
    simp only [one_mul] at hi2 ⊢; linarith

end NonVacuity

end

end Papers.arxiv_2310_06053
