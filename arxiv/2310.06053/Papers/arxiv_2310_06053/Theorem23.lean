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
# Theorem 2.3 (`\label{t2}`): Non-Singular Retarded Bounds & Counterexample (`arXiv:2310.06053`)

Formalizes Theorem 2.3 (`\label{t2}`) of Nagesh Kale, *New Retarded Nonlinear Integral
Inequalities of the Gronwall-Bellman-Pachpatte Type and Their Applications* (`arXiv:2310.06053v1`),
in both the direct `[0, δ]` form and the inverse-delay `[0, f δ]` form (avoiding the singular
`1 / δ` division in `\eqref{2e8}`–`\eqref{2e13}`), together with a counterexample showing that
the literal right-hand side of `\eqref{2e13}` collapses to `0`.

## Main declarations
- `Papers.«arxiv-2310.06053».theorem_2_3_direct`: direct non-singular `[0, δ]` bound for
  Theorem 2.3 (`\label{t2}`).
- `Papers.«arxiv-2310.06053».theorem_2_3_inv`: inverse-delay `[0, f δ]` bound for Theorem 2.3
  (`\label{t2}`).
- `Papers.«arxiv-2310.06053».theorem_2_3_counterexample`: counterexample showing the literal
  RHS of `\eqref{2e13}` vanishes on valid data.

## Source correspondence
- `Retarded_Integral_Inequalities_NRK.tex`, `arXiv:2310.06053v1`,
  Section 2, Theorem 2.3 (`\label{t2}`, `\eqref{2e8}`–`\eqref{2e13}`).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

namespace Papers.arxiv_2310_06053

public section

/-! ### Theorem 2.3 (`\label{t2}`): Non-Singular Retarded Bounds & Counterexample -/

section Theorem23

/-- **Theorem 2.3 (`\label{t2}`, direct non-singular `[0, δ]` bound)**: Under the hypotheses of
Theorem 2.3 (`1 ≤ γ₁`, `2 ≤ γ₂`, `1 ≤ γ₃ < γ₂`, `0 < κ`, `u 0 = 0`, `1 ≤ a δ`, `0 ≤ f δ ≤ δ`,
`a, f` nondecreasing `C¹` on `[0, ∞)`), avoiding the singular `1 / δ` division in the paper's
`\eqref{2e8}`–`\eqref{2e13}` gives an unconditional, non-vanishing upper bound on `[0, δ]`. -/
theorem theorem_2_3_direct {u u' a f Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ} {γ₁ γ₂ γ₃ κ : ℝ}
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
    (hγ₁ : 1 ≤ γ₁) (hγ₂ : 2 ≤ γ₂) (hγ₃ : 1 ≤ γ₃) (hγ₂₃ : γ₃ < γ₂) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ),
      (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
          (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) :
    ∀ δ ∈ Ici (0 : ℝ),
      let ζ₁ := zeta1 γ₁ κ
      let ζ₂ := zeta2 γ₁ κ
      let w₀ := (2 ^ (γ₂ - 1) * ((ζ₁ * a 0) ^ γ₂ + ζ₂ ^ γ₂)) ^ (1 / γ₂)
      let c₁ := max 0 ((γ₂ - γ₃ - 1) / (γ₂ - γ₃))
      let c₂ := if γ₂ - γ₃ ≤ 1 then w₀ ^ (γ₂ - γ₃ - 1) else 1 / (γ₂ - γ₃)
      let a' := derivWithin a (Ici 0)
      let f' := derivWithin f (Ici 0)
      let B : ℝ → ℝ := fun s ↦
        (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ *
          (c₁ * a' s + f' s * (c₁ * Ψ₁ (f s) * s * ζ₂ +
            Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ (f s) * max 1 s))
      let G : ℝ → ℝ := fun s ↦
        (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
          ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
            (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))
      u δ ≤ δ * 2 ^ ((1 - γ₂) / γ₂) *
        (w₀ ^ (γ₂ - γ₃) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
          ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) ^ (1 / (γ₂ - γ₃)) +
        δ * ζ₂ := by
  intro δ hδ
  dsimp only
  have hδ0 : 0 ≤ δ := hδ
  have hγ₁_pos : 0 < γ₁ := zero_lt_one.trans_le hγ₁
  have hγ₂_pos : 0 < γ₂ := by linarith
  have hγ₃_pos : 0 < γ₃ := zero_lt_one.trans_le hγ₃
  have hq_pos : 0 < γ₂ - γ₃ := sub_pos.mpr hγ₂₃
  let ζ₁ := zeta1 γ₁ κ; let ζ₂ := zeta2 γ₁ κ
  have hζ₁_pos : 0 < ζ₁ := zeta1_pos hγ₁_pos hκ
  have hζ₂_nonneg : 0 ≤ ζ₂ := zeta2_nonneg hγ₁ hκ
  let Φ : ℝ → ℝ := fun θ ↦ (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)
  have hΦ_inner_cont :
      ContinuousOn (fun θ ↦ u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) (Ici 0) :=
    (hu_cont.rpow_const fun _ _ ↦ Or.inr hγ₂_pos.le).add
      (continuousOn_integral_comp_Ici
        (hΨ₃_cont.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr hγ₃_pos.le))
        continuousOn_id fun _ h ↦ h)
  have hΦ_inner_nonneg : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃ :=
    fun θ hθ ↦ add_nonneg (Real.rpow_nonneg (hu_nonneg θ hθ) γ₂)
      (intervalIntegral.integral_nonneg hθ fun ξ hξ ↦
        mul_nonneg (hΨ₃_nonneg ξ hξ.1) (Real.rpow_nonneg (hu_nonneg ξ hξ.1) γ₃))
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    hΦ_inner_cont.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hγ₂_pos.le)
  have hΦ_nonneg : ∀ θ ∈ Ici (0 : ℝ), 0 ≤ Φ θ :=
    fun θ hθ ↦ Real.rpow_nonneg (hΦ_inner_nonneg θ hθ) _
  let v : ℝ → ℝ := retardedPotential u a f Ψ₁ Ψ₂ Φ
  let a' := derivWithin a (Ici 0); let f' := derivWithin f (Ici 0)
  let v' : ℝ → ℝ := fun s ↦ a' s + f' s * Ψ₁ (f s) * u (f s) + f' s * Ψ₂ (f s) * Φ (f s)
  obtain ⟨hv_cont, hv_mono, hv_ge_one, hv_nonneg, hv0, hu_lin,
    ha'_cont, hf'_cont, ha'_nonneg, hf'_nonneg, hdv⟩ :=
    retardedPotential_props hu_cont hu_nonneg hu'_cont hu'_nonneg hΨ₁_cont hΨ₁_nonneg
      hΨ₂_cont hΨ₂_nonneg ha_diff hf_diff ha_mono hf_mono ha1 hf0 hfle hu0 hu_deriv
      hΦ_cont hΦ_nonneg hγ₁ hκ hineq
  let K : ℝ → ℝ := fun ξ ↦ Ψ₃ ξ * (2 ^ (γ₃ - 1) * ((ξ * ζ₁ * v ξ) ^ γ₃ + (ξ * ζ₂) ^ γ₃))
  have hK_cont : ContinuousOn K (Ici 0) :=
    hΨ₃_cont.mul (continuousOn_const.mul
      ((((continuousOn_id.mul continuousOn_const).mul hv_cont).rpow_const
        fun _ _ ↦ Or.inr hγ₃_pos.le).add
        ((continuousOn_id.mul continuousOn_const).rpow_const fun _ _ ↦ Or.inr hγ₃_pos.le)))
  have hK_nonneg : ∀ ξ ∈ Ici (0 : ℝ), 0 ≤ K ξ := fun ξ hξ ↦
    mul_nonneg (hΨ₃_nonneg ξ hξ) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (Real.rpow_nonneg (mul_nonneg (mul_nonneg hξ hζ₁_pos.le) (hv_nonneg ξ hξ)) γ₃)
        (Real.rpow_nonneg (mul_nonneg hξ hζ₂_nonneg) γ₃)))
  let W : ℝ → ℝ := fun s ↦ 2 ^ (γ₂ - 1) * ((ζ₁ * v s) ^ γ₂ + ζ₂ ^ γ₂) + ∫ ξ in (0 : ℝ)..f s, K ξ
  let wt : ℝ → ℝ := fun s ↦ (W s) ^ (1 / γ₂)
  have hW_ge_first : ∀ s ∈ Ici (0 : ℝ), 2 ^ (γ₂ - 1) * (ζ₁ * v s) ^ γ₂ ≤ W s := fun s hs ↦ by
    have hint : 0 ≤ ∫ ξ in (0 : ℝ)..f s, K ξ :=
      intervalIntegral.integral_nonneg (hf0 s hs) fun ξ hξ ↦ hK_nonneg ξ hξ.1
    have hζ₂p : 0 ≤ ζ₂ ^ γ₂ := Real.rpow_nonneg hζ₂_nonneg γ₂
    have h2p : 0 < (2 : ℝ) ^ (γ₂ - 1) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [W]; nlinarith
  have hW_pos : ∀ s ∈ Ici (0 : ℝ), 0 < W s := fun s hs ↦
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (mul_pos hζ₁_pos (zero_lt_one.trans_le (hv_ge_one s hs))) _)).trans_le
      (hW_ge_first s hs)
  have hW_mono : MonotoneOn W (Ici 0) :=
    MonotoneOn.add
      (fun s₁ hs₁ s₂ hs₂ h₁₂ ↦ mul_le_mul_of_nonneg_left
        (add_le_add_left
          (Real.rpow_le_rpow (mul_nonneg hζ₁_pos.le (hv_nonneg s₁ hs₁))
            (mul_le_mul_of_nonneg_left (hv_mono hs₁ hs₂ h₁₂) hζ₁_pos.le) hγ₂_pos.le)
          (ζ₂ ^ γ₂))
        (Real.rpow_nonneg (by norm_num) _))
      (monotoneOn_integral_comp_Ici hK_cont hK_nonneg hf_mono hf0)
  have hwt_mono : MonotoneOn wt (Ici 0) := fun s₁ hs₁ s₂ hs₂ h₁₂ ↦
    Real.rpow_le_rpow (hW_pos s₁ hs₁).le (hW_mono hs₁ hs₂ h₁₂) (one_div_nonneg.mpr hγ₂_pos.le)
  have hwt_pos : ∀ s ∈ Ici (0 : ℝ), 0 < wt s := fun s hs ↦ Real.rpow_pos_of_pos (hW_pos s hs) _
  let w₀ := (2 ^ (γ₂ - 1) * ((ζ₁ * a 0) ^ γ₂ + ζ₂ ^ γ₂)) ^ (1 / γ₂)
  have hwt0 : wt 0 = w₀ := by
    dsimp only [wt, W, w₀]; rw [show v 0 = a 0 from hv0, f_zero_eq_zero hf0 hfle]; simp
  have hw₀_pos : 0 < w₀ := hwt0 ▸ hwt_pos 0 self_mem_Ici
  have hζ₁v_le_wt : ∀ s ∈ Ici (0 : ℝ), ζ₁ * v s ≤ 2 ^ ((1 - γ₂) / γ₂) * wt s := fun s hs ↦ by
    have h1 := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg hζ₁_pos.le (hv_nonneg s hs)) γ₂))
      (hW_ge_first s hs) (one_div_nonneg.mpr hγ₂_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (mul_nonneg hζ₁_pos.le (hv_nonneg s hs)) γ₂), one_div,
      Real.rpow_rpow_inv (mul_nonneg hζ₁_pos.le (hv_nonneg s hs)) hγ₂_pos.ne',
      ← Real.rpow_mul (by norm_num)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 - γ₂) / γ₂))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
    have hexp : (1 - γ₂) / γ₂ + (γ₂ - 1) * γ₂⁻¹ = 0 := by field_simp [hγ₂_pos.ne']; ring
    rw [hexp, Real.rpow_zero, one_mul] at hmul
    dsimp only [wt]; rwa [one_div]
  have hΦ_le_wt : ∀ s ∈ Ici (0 : ℝ), Φ (f s) ≤ max 1 s * wt s := fun s hs ↦ by
    have hfs_mem : f s ∈ Ici (0 : ℝ) := hf0 s hs
    have hfs_le : f s ≤ s := hfle s hs
    have hmax1 : (1 : ℝ) ≤ max 1 s := le_max_left 1 s
    have hmaxs : s ≤ max 1 s := le_max_right 1 s
    have hmax_pos : 0 < max 1 s := zero_lt_one.trans_le hmax1
    have hlin_nonneg : 0 ≤ ζ₁ * v s + ζ₂ :=
      add_nonneg (mul_nonneg hζ₁_pos.le (hv_nonneg s hs)) hζ₂_nonneg
    have huf : u (f s) ≤ s * (ζ₁ * v s + ζ₂) := by
      have h1 := hu_lin (f s) hfs_mem
      have h2 : ζ₁ * v (f s) + ζ₂ ≤ ζ₁ * v s + ζ₂ := by
        linarith [mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs hfs_le) hζ₁_pos.le]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (hf0 s hs)).trans
        (mul_le_mul_of_nonneg_right hfs_le hlin_nonneg))
    have huf_pow : u (f s) ^ γ₂ ≤
        (max 1 s) ^ γ₂ * (2 ^ (γ₂ - 1) * ((ζ₁ * v s) ^ γ₂ + ζ₂ ^ γ₂)) := by
      have h1 := Real.rpow_le_rpow (hu_nonneg (f s) hfs_mem) huf hγ₂_pos.le
      rw [Real.mul_rpow hs hlin_nonneg] at h1
      have hγ₂_ge1 : (1 : ℝ) ≤ γ₂ := by linarith
      have h2 := rpow_add_le_two_rpow_mul_add
        (mul_nonneg hζ₁_pos.le (hv_nonneg s hs)) hζ₂_nonneg hγ₂_ge1
      have hs_pow : s ^ γ₂ ≤ (max 1 s) ^ γ₂ := Real.rpow_le_rpow hs hmaxs hγ₂_pos.le
      calc
        u (f s) ^ γ₂ ≤ s ^ γ₂ * (ζ₁ * v s + ζ₂) ^ γ₂ := h1
        _ ≤ (max 1 s) ^ γ₂ * (2 ^ (γ₂ - 1) * ((ζ₁ * v s) ^ γ₂ + ζ₂ ^ γ₂)) :=
          mul_le_mul hs_pow h2 (Real.rpow_nonneg hlin_nonneg _) (Real.rpow_nonneg hmax_pos.le _)
    have hint_pow : (∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * u ξ ^ γ₃) ≤
        (max 1 s) ^ γ₂ * ∫ ξ in (0 : ℝ)..f s, K ξ := by
      have hint_le : (∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * u ξ ^ γ₃) ≤ ∫ ξ in (0 : ℝ)..f s, K ξ := by
        refine intervalIntegral.integral_mono_on (hf0 s hs)
          (((hΨ₃_cont.mul (hu_cont.rpow_const fun _ _ ↦ Or.inr hγ₃_pos.le)).mono
            Icc_subset_Ici_self).intervalIntegrable_of_Icc (hf0 s hs))
          ((hK_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (hf0 s hs)) fun ξ hξ ↦ ?_
        have hξ_lin : u ξ ≤ ξ * ζ₁ * v ξ + ξ * ζ₂ := by have := hu_lin ξ hξ.1; linarith
        have hξ_pow : u ξ ^ γ₃ ≤ 2 ^ (γ₃ - 1) * ((ξ * ζ₁ * v ξ) ^ γ₃ + (ξ * ζ₂) ^ γ₃) :=
          (Real.rpow_le_rpow (hu_nonneg ξ hξ.1) hξ_lin hγ₃_pos.le).trans
            (rpow_add_le_two_rpow_mul_add
              (mul_nonneg (mul_nonneg hξ.1 hζ₁_pos.le) (hv_nonneg ξ hξ.1))
              (mul_nonneg hξ.1 hζ₂_nonneg) hγ₃)
        exact mul_le_mul_of_nonneg_left hξ_pow (hΨ₃_nonneg ξ hξ.1)
      have hint_nonneg : 0 ≤ ∫ ξ in (0 : ℝ)..f s, K ξ :=
        intervalIntegral.integral_nonneg (hf0 s hs) fun ξ hξ ↦ hK_nonneg ξ hξ.1
      have h1_le : (1 : ℝ) ≤ (max 1 s) ^ γ₂ := Real.one_le_rpow hmax1 hγ₂_pos.le
      nlinarith
    have htot : u (f s) ^ γ₂ + ∫ ξ in (0 : ℝ)..f s, Ψ₃ ξ * u ξ ^ γ₃ ≤ (max 1 s) ^ γ₂ * W s := by
      dsimp only [W]; linarith
    have hrp :=
      Real.rpow_le_rpow (hΦ_inner_nonneg (f s) hfs_mem) htot (one_div_nonneg.mpr hγ₂_pos.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hmax_pos.le _) (hW_pos s hs).le,
      one_div, Real.rpow_rpow_inv hmax_pos.le hγ₂_pos.ne'] at hrp
    dsimp only [Φ, wt]; rw [one_div]; exact hrp
  let W' : ℝ → ℝ := fun s ↦
    2 ^ (γ₂ - 1) * (γ₂ * (ζ₁ * v s) ^ (γ₂ - 1) * (ζ₁ * v' s)) + f' s * K (f s)
  have hdW : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' s) (Ici 0) s := fun s hs ↦ by
    have hd_pow := hasDerivWithinAt_rpow_Ici ((hdv s hs).const_mul ζ₁)
      (mul_pos hζ₁_pos (zero_lt_one.trans_le (hv_ge_one s hs))) (p := γ₂)
    have hd_int := hasDerivWithinAt_integral_comp_Ici hK_cont hf_diff hf0 hs
    exact ((((hd_pow.add_const (ζ₂ ^ γ₂)).const_mul (2 ^ (γ₂ - 1)))).add
      hd_int).congr_deriv (by dsimp only [W']; ring)
  let z : ℝ → ℝ := fun s ↦ (W s) ^ ((γ₂ - γ₃) / γ₂)
  let z' : ℝ → ℝ := fun s ↦ ((γ₂ - γ₃) / γ₂) * (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) * W' s
  have hdz : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt z (z' s) (Ici 0) s := fun s hs ↦
    hasDerivWithinAt_rpow_Ici (hdW s hs) (hW_pos s hs)
  have hz_eq_wt : ∀ s ∈ Ici (0 : ℝ), z s = (wt s) ^ (γ₂ - γ₃) := fun s hs ↦ by
    dsimp only [z, wt]; rw [← Real.rpow_mul (hW_pos s hs).le]; congr 1; ring
  let c₁ := max 0 ((γ₂ - γ₃ - 1) / (γ₂ - γ₃))
  let c₂ := if γ₂ - γ₃ ≤ 1 then w₀ ^ (γ₂ - γ₃ - 1) else 1 / (γ₂ - γ₃)
  let B : ℝ → ℝ := fun s ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ *
      (c₁ * a' s + f' s * (c₁ * Ψ₁ (f s) * s * ζ₂ +
        Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ (f s) * max 1 s))
  let G : ℝ → ℝ := fun s ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
      ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
        (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))
  have hW_cont : ContinuousOn W (Ici 0) :=
    (continuousOn_const.mul ((hv_cont.const_mul ζ₁ |>.rpow_const fun _ _ ↦ Or.inr hγ₂_pos.le).add
      continuousOn_const)).add (continuousOn_integral_comp_Ici hK_cont hf_diff.continuousOn hf0)
  have hz_cont : ContinuousOn z (Icc 0 δ) :=
    (hW_cont.rpow_const fun s hs ↦ Or.inl (hW_pos s hs).ne').mono Icc_subset_Ici_self
  have hz'_cont : ContinuousOn z' (Icc 0 δ) := by
    have hv'_cont : ContinuousOn v' (Ici 0) :=
      (ha'_cont.add ((hf'_cont.mul (continuousOn_comp_f hΨ₁_cont hf_diff hf0)).mul
        (continuousOn_comp_f hu_cont hf_diff hf0))).add
        ((hf'_cont.mul (continuousOn_comp_f hΨ₂_cont hf_diff hf0)).mul
          (continuousOn_comp_f hΦ_cont hf_diff hf0))
    have hW'_cont : ContinuousOn W' (Ici 0) :=
      (continuousOn_const.mul ((continuousOn_const.mul
        ((hv_cont.const_mul ζ₁).rpow_const fun s hs ↦
          Or.inl (mul_pos hζ₁_pos (zero_lt_one.trans_le (hv_ge_one s hs))).ne')).mul
        (hv'_cont.const_mul ζ₁))).add
        (hf'_cont.mul (continuousOn_comp_f hK_cont hf_diff hf0))
    exact ((continuousOn_const.mul (hW_cont.rpow_const fun s hs ↦ Or.inl (hW_pos s hs).ne')).mul
      hW'_cont).mono Icc_subset_Ici_self
  have hB_cont : ContinuousOn B (Icc 0 δ) :=
    (continuousOn_const.mul ((ha'_cont.const_mul c₁).add (hf'_cont.mul
      (((((continuousOn_comp_f hΨ₁_cont hf_diff hf0).const_mul c₁).mul continuousOn_id).mul
        continuousOn_const).add
        (((continuousOn_comp_f hΨ₁_cont hf_diff hf0).mul continuousOn_id).mul
          continuousOn_const) |>.add
        ((continuousOn_comp_f hΨ₂_cont hf_diff hf0).mul
          (continuousOn_const.sup continuousOn_id)))))).mono
      Icc_subset_Ici_self
  have hG_cont : ContinuousOn G (Icc 0 δ) :=
    ((continuousOn_const.mul (ha'_cont.add (((hf'_cont.mul
      (continuousOn_comp_f hΨ₁_cont hf_diff hf0)).mul continuousOn_id).mul continuousOn_const))).add
      (((((hf'_cont.const_mul ((γ₂ - γ₃) / γ₂)).mul
        (continuousOn_comp_f hΨ₃_cont hf_diff hf0)).mul continuousOn_const).mul
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ₃_pos.le)).mul
        continuousOn_const)).mono Icc_subset_Ici_self
  have hB_nonneg : ∀ s ∈ Icc 0 δ, 0 ≤ B s := fun s hs ↦ by
    have hc₁ : 0 ≤ c₁ := le_max_left 0 _
    refine mul_nonneg (mul_nonneg (mul_nonneg hq_pos.le (Real.rpow_nonneg (by norm_num) _))
      hζ₁_pos.le) (add_nonneg (mul_nonneg hc₁ (ha'_nonneg s hs.1))
      (mul_nonneg (hf'_nonneg s hs.1) (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hc₁ (hΨ₁_nonneg (f s) (hf0 s hs.1))) hs.1) hζ₂_nonneg)
        (mul_nonneg (mul_nonneg (hΨ₁_nonneg (f s) (hf0 s hs.1)) hs.1)
          (Real.rpow_nonneg (by norm_num) _)))
        (mul_nonneg (hΨ₂_nonneg (f s) (hf0 s hs.1)) (zero_le_one.trans (le_max_left 1 s))))))
  have hdiff_ineq : ∀ s ∈ Icc 0 δ, z' s ≤ B s * z s + G s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hfs_mem : f s ∈ Ici (0 : ℝ) := hf0 s hs0
    have hfs_le : f s ≤ s := hfle s hs0
    have hWs : 0 < W s := hW_pos s hs0
    have hwts : 0 < wt s := hwt_pos s hs0
    have hzs : z s = (wt s) ^ (γ₂ - γ₃) := hz_eq_wt s hs0
    have hW_rel : (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) = (wt s) ^ (-γ₃) := by
      dsimp only [wt]; rw [← Real.rpow_mul hWs.le]; congr 1; field_simp [hγ₂_pos.ne']; ring
    have hv'_le : v' s ≤ a' s + f' s * Ψ₁ (f s) * s * (2 ^ ((1 - γ₂) / γ₂) * wt s + ζ₂) +
        f' s * Ψ₂ (f s) * max 1 s * wt s := by
      have huf1 : u (f s) ≤ s * (2 ^ ((1 - γ₂) / γ₂) * wt s + ζ₂) := by
        have h1 := hu_lin (f s) hfs_mem
        have h2 : ζ₁ * v (f s) ≤ 2 ^ ((1 - γ₂) / γ₂) * wt s :=
          (mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs0 hfs_le) hζ₁_pos.le).trans
            (hζ₁v_le_wt s hs0)
        exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith) (hf0 s hs0)).trans
          (mul_le_mul_of_nonneg_right hfs_le
            (add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hwts.le) hζ₂_nonneg)))
      have h1 := mul_le_mul_of_nonneg_left huf1
        (mul_nonneg (hf'_nonneg s hs0) (hΨ₁_nonneg (f s) hfs_mem))
      have h2 := mul_le_mul_of_nonneg_left (hΦ_le_wt s hs0)
        (mul_nonneg (hf'_nonneg s hs0) (hΨ₂_nonneg (f s) hfs_mem))
      dsimp only [v']; linarith
    have hterm1 : ((γ₂ - γ₃) / γ₂) * (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) *
        (2 ^ (γ₂ - 1) * (γ₂ * (ζ₁ * v s) ^ (γ₂ - 1) * (ζ₁ * v' s))) ≤
        (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * ((wt s) ^ (γ₂ - γ₃ - 1) * v' s) := by
      rw [hW_rel]
      have hpow1 : (ζ₁ * v s) ^ (γ₂ - 1) ≤
          2 ^ ((1 - γ₂) / γ₂ * (γ₂ - 1)) * (wt s) ^ (γ₂ - 1) := by
        have h := Real.rpow_le_rpow (mul_nonneg hζ₁_pos.le (hv_nonneg s hs0))
          (hζ₁v_le_wt s hs0) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ γ₂))
        rwa [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hwts.le,
          ← Real.rpow_mul (by norm_num)] at h
      have h2_comb : (2 : ℝ) ^ (γ₂ - 1) * 2 ^ ((1 - γ₂) / γ₂ * (γ₂ - 1)) = 2 ^ ((γ₂ - 1) / γ₂) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; field_simp [hγ₂_pos.ne']; ring
      have hwt_comb : (wt s) ^ (γ₂ - 1) * (wt s) ^ (-γ₃) = (wt s) ^ (γ₂ - γ₃ - 1) := by
        rw [← Real.rpow_add hwts]; congr 1; ring
      have hv'_nonneg : 0 ≤ v' s := add_nonneg (add_nonneg (ha'_nonneg s hs0)
        (mul_nonneg (mul_nonneg (hf'_nonneg s hs0) (hΨ₁_nonneg (f s) hfs_mem))
          (hu_nonneg (f s) hfs_mem)))
        (mul_nonneg (mul_nonneg (hf'_nonneg s hs0) (hΨ₂_nonneg (f s) hfs_mem))
          (hΦ_nonneg (f s) hfs_mem))
      have hcancel : ((γ₂ - γ₃) / γ₂) * (wt s) ^ (-γ₃) *
          (2 ^ (γ₂ - 1) * (γ₂ * (ζ₁ * v s) ^ (γ₂ - 1) * (ζ₁ * v' s))) =
          ((γ₂ - γ₃) * ζ₁ * v' s * 2 ^ (γ₂ - 1) * (wt s) ^ (-γ₃)) * (ζ₁ * v s) ^ (γ₂ - 1) := by
        field_simp [hγ₂_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hpow1
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hq_pos.le hζ₁_pos.le) hv'_nonneg)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (γ₂ - 1)))
          (Real.rpow_nonneg hwts.le (-γ₃)))
      have hrhs : ((γ₂ - γ₃) * ζ₁ * v' s * 2 ^ (γ₂ - 1) * (wt s) ^ (-γ₃)) *
          (2 ^ ((1 - γ₂) / γ₂ * (γ₂ - 1)) * (wt s) ^ (γ₂ - 1)) =
          (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * ((wt s) ^ (γ₂ - γ₃ - 1) * v' s) := by
        calc
          _ = (γ₂ - γ₃) * (2 ^ (γ₂ - 1) * 2 ^ ((1 - γ₂) / γ₂ * (γ₂ - 1))) * ζ₁ *
              (((wt s) ^ (γ₂ - 1) * (wt s) ^ (-γ₃)) * v' s) := by ring
          _ = _ := by rw [h2_comb, hwt_comb]
      linarith
    have hterm2 : ((γ₂ - γ₃) / γ₂) * (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) * (f' s * K (f s)) ≤
        ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
          (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃)) := by
      rw [hW_rel]
      have hvf : ζ₁ * v (f s) ≤ 2 ^ ((1 - γ₂) / γ₂) * wt s :=
        (mul_le_mul_of_nonneg_left (hv_mono hfs_mem hs0 hfs_le) hζ₁_pos.le).trans
          (hζ₁v_le_wt s hs0)
      have h1 : (f s * ζ₁ * v (f s)) ^ γ₃ ≤ s ^ γ₃ * (2 ^ (γ₃ * (1 - γ₂) / γ₂) * (wt s) ^ γ₃) := by
        have hbase : f s * ζ₁ * v (f s) ≤ s * (2 ^ ((1 - γ₂) / γ₂) * wt s) := by
          rw [mul_assoc]
          exact mul_le_mul hfs_le hvf (mul_nonneg hζ₁_pos.le (hv_nonneg (f s) hfs_mem)) hs0
        have hrp := Real.rpow_le_rpow
          (mul_nonneg (mul_nonneg (hf0 s hs0) hζ₁_pos.le) (hv_nonneg (f s) hfs_mem))
          hbase hγ₃_pos.le
        rw [Real.mul_rpow hs0 (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hwts.le),
          Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hwts.le,
          ← Real.rpow_mul (by norm_num)] at hrp
        have hexp : (1 - γ₂) / γ₂ * γ₃ = γ₃ * (1 - γ₂) / γ₂ := by ring
        rwa [hexp] at hrp
      have h2 : (f s * ζ₂) ^ γ₃ ≤ s ^ γ₃ * ζ₂ ^ γ₃ := by
        rw [← Real.mul_rpow hs0 hζ₂_nonneg]
        exact Real.rpow_le_rpow (mul_nonneg (hf0 s hs0) hζ₂_nonneg)
          (mul_le_mul_of_nonneg_right hfs_le hζ₂_nonneg) hγ₃_pos.le
      have hwt_inv : (wt s) ^ (-γ₃) ≤ w₀ ^ (-γ₃) :=
        Real.rpow_le_rpow_of_nonpos hw₀_pos (hwt0 ▸ hwt_mono self_mem_Ici hs0 hs0) (by linarith)
      have hK_mul : ((f s * ζ₁ * v (f s)) ^ γ₃ + (f s * ζ₂) ^ γ₃) * (wt s) ^ (-γ₃) ≤
          s ^ γ₃ * (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃)) := by
        have h1' : (f s * ζ₁ * v (f s)) ^ γ₃ * (wt s) ^ (-γ₃) ≤
            s ^ γ₃ * 2 ^ (γ₃ * (1 - γ₂) / γ₂) := by
          have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hwts.le (-γ₃))
          have hwt0' : (wt s) ^ γ₃ * (wt s) ^ (-γ₃) = 1 := by
            rw [← Real.rpow_add hwts, add_neg_cancel, Real.rpow_zero]
          calc
            _ ≤ s ^ γ₃ * (2 ^ (γ₃ * (1 - γ₂) / γ₂) * (wt s) ^ γ₃) * (wt s) ^ (-γ₃) := this
            _ = s ^ γ₃ * 2 ^ (γ₃ * (1 - γ₂) / γ₂) * ((wt s) ^ γ₃ * (wt s) ^ (-γ₃)) := by ring
            _ = s ^ γ₃ * 2 ^ (γ₃ * (1 - γ₂) / γ₂) := by rw [hwt0', mul_one]
        have h2' : (f s * ζ₂) ^ γ₃ * (wt s) ^ (-γ₃) ≤ s ^ γ₃ * ζ₂ ^ γ₃ * w₀ ^ (-γ₃) :=
          mul_le_mul h2 hwt_inv (Real.rpow_nonneg hwts.le (-γ₃))
            (mul_nonneg (Real.rpow_nonneg hs0 _) (Real.rpow_nonneg hζ₂_nonneg _))
        linarith [show ((f s * ζ₁ * v (f s)) ^ γ₃ + (f s * ζ₂) ^ γ₃) * (wt s) ^ (-γ₃) =
          (f s * ζ₁ * v (f s)) ^ γ₃ * (wt s) ^ (-γ₃) + (f s * ζ₂) ^ γ₃ * (wt s) ^ (-γ₃) by ring,
          show s ^ γ₃ * (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃)) =
          s ^ γ₃ * 2 ^ (γ₃ * (1 - γ₂) / γ₂) + s ^ γ₃ * ζ₂ ^ γ₃ * w₀ ^ (-γ₃) by ring]
      have hpref : 0 ≤ ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hq_pos.le hγ₂_pos.le) (hf'_nonneg s hs0))
          (hΨ₃_nonneg (f s) hfs_mem)) (Real.rpow_nonneg (by norm_num) _)
      have hmul := mul_le_mul_of_nonneg_left hK_mul hpref
      have hlhs : ((γ₂ - γ₃) / γ₂) * (wt s) ^ (-γ₃) * (f' s * K (f s)) =
          (((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1)) *
            (((f s * ζ₁ * v (f s)) ^ γ₃ + (f s * ζ₂) ^ γ₃) * (wt s) ^ (-γ₃)) := by
        dsimp only [K]; ring
      have hrhs : (((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1)) *
          (s ^ γ₃ * (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))) =
          ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
            (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃)) := by ring
      linarith
    have hwt_lin := rpow_sub_sub_one_le_linear hw₀_pos (hwt0 ▸ hwt_mono self_mem_Ici hs0 hs0) hq_pos
    rw [← hzs] at hwt_lin
    have hwt_step : (wt s) ^ (γ₂ - γ₃ - 1) * wt s = z s := by
      rw [hzs, ← Real.rpow_add_one hwts.ne']; congr 1; ring
    have hlin_comb : (wt s) ^ (γ₂ - γ₃ - 1) * v' s ≤
        (c₁ * a' s + f' s * (c₁ * Ψ₁ (f s) * s * ζ₂ +
          Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ (f s) * max 1 s)) * z s +
        c₂ * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) := by
      have hconst_nonneg : 0 ≤ a' s + f' s * Ψ₁ (f s) * s * ζ₂ :=
        add_nonneg (ha'_nonneg s hs0)
          (mul_nonneg (mul_nonneg (mul_nonneg (hf'_nonneg s hs0) (hΨ₁_nonneg (f s) hfs_mem)) hs0)
            hζ₂_nonneg)
      have hmul1 := mul_le_mul_of_nonneg_left (show v' s ≤ (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
        (f' s * Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + f' s * Ψ₂ (f s) * max 1 s) * wt s by linarith)
        (Real.rpow_nonneg hwts.le (γ₂ - γ₃ - 1))
      have hmul2 := mul_le_mul_of_nonneg_right hwt_lin hconst_nonneg
      have hexp : (c₁ * z s + c₂) * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
          (f' s * Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + f' s * Ψ₂ (f s) * max 1 s) * z s =
          (c₁ * a' s + f' s * (c₁ * Ψ₁ (f s) * s * ζ₂ +
            Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ (f s) * max 1 s)) * z s +
          c₂ * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) := by ring
      calc
        _ ≤ (wt s) ^ (γ₂ - γ₃ - 1) * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
            (f' s * Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + f' s * Ψ₂ (f s) * max 1 s) *
              ((wt s) ^ (γ₂ - γ₃ - 1) * wt s) := by linarith
        _ ≤ _ := by rw [hwt_step]; linarith
    have hpref1 : 0 ≤ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ :=
      mul_nonneg (mul_nonneg hq_pos.le (Real.rpow_nonneg (by norm_num) _)) hζ₁_pos.le
    calc
      z' s = ((γ₂ - γ₃) / γ₂) * (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) *
          (2 ^ (γ₂ - 1) * (γ₂ * (ζ₁ * v s) ^ (γ₂ - 1) * (ζ₁ * v' s))) +
          ((γ₂ - γ₃) / γ₂) * (W s) ^ ((γ₂ - γ₃) / γ₂ - 1) * (f' s * K (f s)) := by
        dsimp only [z', W']; ring
      _ ≤ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * ((wt s) ^ (γ₂ - γ₃ - 1) * v' s) +
          ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
            (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃)) := by
        linarith [hterm1, hterm2]
      _ ≤ B s * z s + G s := by
        have hmul := mul_le_mul_of_nonneg_left hlin_comb hpref1
        dsimp only [B, G]; linarith
  have hz_bound := le_mul_exp_add_integral_of_hasDerivAt_le hz_cont hz'_cont hB_cont hG_cont
    hB_nonneg (fun s hs ↦ (hdz s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) hdiff_ineq δ ⟨hδ0, le_rfl⟩
  have hz0 : z 0 = w₀ ^ (γ₂ - γ₃) := by rw [hz_eq_wt 0 self_mem_Ici, hwt0]
  rw [hz0] at hz_bound
  have hwt_bound : wt δ ≤ (w₀ ^ (γ₂ - γ₃) * Real.exp (∫ s in (0 : ℝ)..δ, B s) +
      ∫ s in (0 : ℝ)..δ, G s * Real.exp (∫ τ in s..δ, B τ)) ^ (1 / (γ₂ - γ₃)) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hwt_pos δ hδ).le (γ₂ - γ₃))
      (hz_eq_wt δ hδ ▸ hz_bound) (one_div_nonneg.mpr hq_pos.le)
    conv_lhs at h1 => rw [one_div]
    rwa [Real.rpow_rpow_inv (hwt_pos δ hδ).le hq_pos.ne'] at h1
  have hu_final : u δ ≤ δ * 2 ^ ((1 - γ₂) / γ₂) * wt δ + δ * ζ₂ := by
    have h1 := hu_lin δ hδ; have h2 := hζ₁v_le_wt δ hδ
    nlinarith [mul_nonneg hδ0 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 - γ₂) / γ₂))]
  have hpref_u : 0 ≤ δ * 2 ^ ((1 - γ₂) / γ₂) :=
    mul_nonneg hδ0 (Real.rpow_nonneg (by norm_num) _)
  nlinarith

/-- **Theorem 2.3 (`\label{t2}`, inverse-delay `[0, f δ]` form)**: When `f` is strictly
increasing on `[0, ∞)` with `f 0 = 0`, changing variables `θ = f s` via `retardedInv f` transforms
`theorem_2_3_direct` into an integral bound over `[0, f δ]` with no `1 / δ` singularity. -/
theorem theorem_2_3_inv {u u' a f Ψ₁ Ψ₂ Ψ₃ : ℝ → ℝ} {γ₁ γ₂ γ₃ κ : ℝ}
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
    (hγ₁ : 1 ≤ γ₁) (hγ₂ : 2 ≤ γ₂) (hγ₃ : 1 ≤ γ₃) (hγ₂₃ : γ₃ < γ₂) (hκ : 0 < κ)
    (hineq : ∀ δ ∈ Ici (0 : ℝ),
      (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
        ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
          (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) :
    ∀ δ ∈ Ici (0 : ℝ),
      let ζ₁ := zeta1 γ₁ κ
      let ζ₂ := zeta2 γ₁ κ
      let w₀ := (2 ^ (γ₂ - 1) * ((ζ₁ * a 0) ^ γ₂ + ζ₂ ^ γ₂)) ^ (1 / γ₂)
      let c₁ := max 0 ((γ₂ - γ₃ - 1) / (γ₂ - γ₃))
      let c₂ := if γ₂ - γ₃ ≤ 1 then w₀ ^ (γ₂ - γ₃ - 1) else 1 / (γ₂ - γ₃)
      let a' := derivWithin a (Ici 0)
      let Ba : ℝ → ℝ := fun s ↦ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₁ * a' s
      let Bf : ℝ → ℝ := fun θ ↦
        (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ *
          (c₁ * Ψ₁ θ * retardedInv f θ * ζ₂ +
            Ψ₁ θ * retardedInv f θ * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ θ * max 1 (retardedInv f θ))
      let Ga : ℝ → ℝ := fun s ↦ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * a' s
      let Gf : ℝ → ℝ := fun ξ ↦
        (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * Ψ₁ ξ * retardedInv f ξ * ζ₂ +
          ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ * 2 ^ (γ₃ - 1) * (retardedInv f ξ) ^ γ₃ *
            (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))
      u δ ≤ δ * 2 ^ ((1 - γ₂) / γ₂) *
        (w₀ ^ (γ₂ - γ₃) * Real.exp ((∫ s in (0 : ℝ)..δ, Ba s) + ∫ θ in (0 : ℝ)..f δ, Bf θ) +
          (∫ s in (0 : ℝ)..δ, Ga s * Real.exp ((∫ τ in s..δ, Ba τ) + ∫ θ in f s..f δ, Bf θ)) +
          ∫ ξ in (0 : ℝ)..f δ, Gf ξ *
            Real.exp ((∫ τ in retardedInv f ξ..δ, Ba τ) +
              ∫ θ in ξ..f δ, Bf θ)) ^ (1 / (γ₂ - γ₃)) +
        δ * ζ₂ := by
  intro δ hδ
  have hδ0 : 0 ≤ δ := hδ
  have hγ₃_pos : 0 < γ₃ := zero_lt_one.trans_le hγ₃
  have hf_nonneg : ∀ s ∈ Ici (0 : ℝ), 0 ≤ f s :=
    fun s hs ↦ hf0 ▸ hf_strict.monotoneOn self_mem_Ici hs hs
  have hdir := theorem_2_3_direct hu_cont hu_nonneg hu'_cont hu'_nonneg hΨ₁_cont hΨ₁_nonneg
    hΨ₂_cont hΨ₂_nonneg hΨ₃_cont hΨ₃_nonneg ha_diff hf_diff ha_mono hf_strict.monotoneOn
    ha1 hf_nonneg hfle hu0 hu_deriv hγ₁ hγ₂ hγ₃ hγ₂₃ hκ hineq δ hδ
  dsimp only at hdir ⊢
  set ζ₁ := zeta1 γ₁ κ; set ζ₂ := zeta2 γ₁ κ
  set w₀ := (2 ^ (γ₂ - 1) * ((ζ₁ * a 0) ^ γ₂ + ζ₂ ^ γ₂)) ^ (1 / γ₂)
  set c₁ := max 0 ((γ₂ - γ₃ - 1) / (γ₂ - γ₃))
  set c₂ := if γ₂ - γ₃ ≤ 1 then w₀ ^ (γ₂ - γ₃ - 1) else 1 / (γ₂ - γ₃)
  set a' := derivWithin a (Ici 0); set f' := derivWithin f (Ici 0)
  let B : ℝ → ℝ := fun s ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ *
      (c₁ * a' s + f' s * (c₁ * Ψ₁ (f s) * s * ζ₂ +
        Ψ₁ (f s) * s * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ (f s) * max 1 s))
  let G : ℝ → ℝ := fun s ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * (a' s + f' s * Ψ₁ (f s) * s * ζ₂) +
      ((γ₂ - γ₃) / γ₂) * f' s * Ψ₃ (f s) * 2 ^ (γ₃ - 1) * s ^ γ₃ *
        (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))
  let Ba : ℝ → ℝ := fun s ↦ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₁ * a' s
  let Bf : ℝ → ℝ := fun θ ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ *
      (c₁ * Ψ₁ θ * retardedInv f θ * ζ₂ +
        Ψ₁ θ * retardedInv f θ * 2 ^ ((1 - γ₂) / γ₂) + Ψ₂ θ * max 1 (retardedInv f θ))
  let Ga : ℝ → ℝ := fun s ↦ (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * a' s
  let Gf : ℝ → ℝ := fun ξ ↦
    (γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂ * Ψ₁ ξ * retardedInv f ξ * ζ₂ +
      ((γ₂ - γ₃) / γ₂) * Ψ₃ ξ * 2 ^ (γ₃ - 1) * (retardedInv f ξ) ^ γ₃ *
        (2 ^ (γ₃ * (1 - γ₂) / γ₂) + ζ₂ ^ γ₃ * w₀ ^ (-γ₃))
  have hfδ0 : 0 ≤ f δ := hf_nonneg δ hδ
  have hinv_cont : ContinuousOn (retardedInv f) (Icc 0 (f δ)) :=
    continuousOn_retardedInv hf_diff.continuousOn hf_strict hf0 hδ0
  have hBf_cont : ContinuousOn Bf (Icc 0 (f δ)) :=
    continuousOn_const.mul
      ((((((hΨ₁_cont.mono Icc_subset_Ici_self).const_mul c₁).mul hinv_cont).mul
        continuousOn_const).add
        (((hΨ₁_cont.mono Icc_subset_Ici_self).mul hinv_cont).mul continuousOn_const)).add
        ((hΨ₂_cont.mono Icc_subset_Ici_self).mul
          (continuousOn_const.sup hinv_cont)))
  have hBa_cont : ContinuousOn Ba (Icc 0 δ) :=
    (continuousOn_const.mul (continuousOn_derivWithin_Ici ha_diff)).mono Icc_subset_Ici_self
  have hGa_cont : ContinuousOn Ga (Icc 0 δ) :=
    (continuousOn_const.mul (continuousOn_derivWithin_Ici ha_diff)).mono Icc_subset_Ici_self
  have hGf_cont : ContinuousOn Gf (Icc 0 (f δ)) :=
    (((((hΨ₁_cont.mono Icc_subset_Ici_self).const_mul
      ((γ₂ - γ₃) * 2 ^ ((γ₂ - 1) / γ₂) * ζ₁ * c₂)).mul hinv_cont).mul
      continuousOn_const).add
      (((((hΨ₃_cont.mono Icc_subset_Ici_self).const_mul
        ((γ₂ - γ₃) / γ₂)).mul continuousOn_const).mul
        (hinv_cont.rpow_const fun _ _ ↦ Or.inr hγ₃_pos.le)).mul
        continuousOn_const))
  obtain ⟨htB, htG⟩ := retarded_inv_sum_transfer (B := B) (G := G)
    hf_diff hf_strict hf0 hδ0 hBa_cont hGa_cont hBf_cont hGf_cont
    (fun s hs ↦ by dsimp only [B, Ba, Bf]; rw [retardedInv_apply_eq hf_strict hs.1]; ring)
    (fun s hs ↦ by dsimp only [G, Ga, Gf]; rw [retardedInv_apply_eq hf_strict hs.1]; ring)
  rw [htB, htG] at hdir
  rwa [← add_assoc] at hdir

/-- **Counterexample to the literal bound `\eqref{2e13}` in Theorem 2.3**: For `u δ = δ`,
`a δ = 1`, `f δ = δ`, `Ψ₁ = Ψ₂ = Ψ₃ = 0`, `γ₁ = 1`, `γ₂ = 2`, `γ₃ = 1`, `κ = 1`, all hypotheses
of Theorem 2.3 hold, yet the literal RHS of `\eqref{2e13}` evaluates to `0` at `δ = 1`, violating
`u 1 ≤ 0`. -/
theorem theorem_2_3_counterexample :
    let u : ℝ → ℝ := fun δ ↦ δ
    let u' : ℝ → ℝ := fun _ ↦ 1
    let a : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun δ ↦ δ
    let Ψ₁ : ℝ → ℝ := fun _ ↦ 0
    let Ψ₂ : ℝ → ℝ := fun _ ↦ 0
    let Ψ₃ : ℝ → ℝ := fun _ ↦ 0
    let γ₁ : ℝ := 1
    let γ₂ : ℝ := 2
    let γ₃ : ℝ := 1
    let κ : ℝ := 1
    (∀ δ ∈ Ioi (0 : ℝ), HasDerivAt u (u' δ) δ) ∧
      (∀ δ ∈ Ici (0 : ℝ),
        (u' δ) ^ γ₁ ≤ a δ + (∫ θ in (0 : ℝ)..f δ, Ψ₁ θ * u θ) +
          ∫ θ in (0 : ℝ)..f δ, Ψ₂ θ *
            (u θ ^ γ₂ + ∫ ξ in (0 : ℝ)..θ, Ψ₃ ξ * u ξ ^ γ₃) ^ (1 / γ₂)) ∧
      ¬ (u 1 ≤ 1 * zeta2 γ₁ κ + 2 ^ ((1 - γ₂) / γ₂) *
        (((γ₂ - γ₃) / γ₂) * ∫ ξ in (0 : ℝ)..f 1, Ψ₃ ξ * 2 ^ ((γ₃ - γ₂) / γ₂) *
          Real.exp ((γ₂ - γ₃) * ∫ θ in ξ..f 1,
            (2 ^ ((γ₂ - 1) / γ₂) * θ * zeta1 γ₁ κ * 0 +
              2 ^ (γ₂ - 1) * θ ^ (γ₂ - 1) * (zeta2 γ₁ κ) ^ γ₂ +
              (1 / γ₂) * Ψ₃ θ * 2 ^ (γ₃ - 1) * θ ^ γ₃ * (zeta2 γ₁ κ) ^ γ₃ +
              θ * zeta1 γ₁ κ * Ψ₁ θ +
              2 ^ ((γ₂ - 1) / γ₂) * θ ^ 2 * zeta1 γ₁ κ * zeta2 γ₁ κ * Ψ₁ θ +
              2 ^ ((γ₂ - 1) / γ₂) * θ * zeta1 γ₁ κ * Ψ₂ θ + 1 / θ))) ^ (1 / (γ₂ - γ₃))) := by
  refine ⟨fun δ _ ↦ hasDerivAt_id δ, fun δ _ ↦ by simp, ?_⟩
  simp; norm_num

end Theorem23

end

end Papers.arxiv_2310_06053
