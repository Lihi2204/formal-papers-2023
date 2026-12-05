module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
public import Papers.arxiv_2303_02383.WellPosedness

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Closeness Estimates and Dynamical Transitivity Between DGL, DNLS, and AL Lattices

Quantitative finite-time error bounds and dynamical transitivity on `ℓ²(ℤ, ℂ)` connecting the
scaled complex discrete Ginzburg–Landau (DGL) lattice, the scaled discrete nonlinear Schrödinger
(DNLS) lattice, and the integrable Ablowitz–Ladik (AL) lattice in `arXiv:2303.02383v1`:

1. **Sqrt-regularized Grönwall comparison (`norm_le_gronwallBound_of_inner_deriv_le`)**:
   desingularized energy comparison via `f_δ(t) = √(‖Δ(t)‖^2 + δ^2)` (`δ > 0`) and `δ → 0^+`,
   handling vanishing `Δ(t) = 0` and zero linear growth `b = 0` without division-by-zero issues.
2. **DGL–DNLS closeness and inviscid limit (`dgl_dnls_closeness`, `dgl_dnls_inviscid_limit`)**:
   finite-time `O(ε)` closeness on `[0, T_f]` between DGL solutions (`|εᵢ| ≤ ε`) and global DNLS
   solutions for `O(ε)`-close initial data, together with uniform small-`ε` existence on
   `[0, T_f]` and convergence as `ε → 0^+`.
3. **DNLS–AL closeness (`dnls_al_closeness`)**: unconditional proof on `ℓ²(ℤ, ℂ)` of finite-time
   `O(ε^3)` closeness between global DNLS and global AL solutions for `O(ε)`-sized initial data
   that are `O(ε^3)`-close, covering both focusing (`κ ≤ 0`) and subcritical defocusing (`κ > 0`)
   regimes.
4. **DGL–AL transitivity and equal-initial-data corollary (`dgl_al_closeness`,
   `dgl_al_inviscid_limit`, `dgl_al_closeness_same_init`,
   `dgl_al_closeness_same_init_of_small`)**: triangle-inequality transitivity yielding `O(ε)`
   closeness between DGL and AL lattices over `[0, T_f]`.

## Main declarations

* `Papers.arxiv_2303_02383.gronwallBound_le_add_mul_exp`,
  `Papers.arxiv_2303_02383.norm_le_gronwallBound_of_inner_deriv_le`
* `Papers.arxiv_2303_02383.dgl_dnls_closeness`,
  `Papers.arxiv_2303_02383.dgl_dnls_inviscid_limit`
* `Papers.arxiv_2303_02383.norm_alNonlin_sub_cubicNonlin_le`,
  `Papers.arxiv_2303_02383.dnls_al_closeness`
* `Papers.arxiv_2303_02383.dgl_al_closeness`,
  `Papers.arxiv_2303_02383.dgl_al_inviscid_limit`,
  `Papers.arxiv_2303_02383.dgl_al_closeness_same_init`,
  `Papers.arxiv_2303_02383.dgl_al_closeness_same_init_of_small`,
  `Papers.arxiv_2303_02383.dgl_al_inviscid_limit_same_init`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Theorem `\ref{Theorem:scaledcloseness}` and
  `\eqref{eq:delta0}`–`\eqref{CD}` (L198–270): `dgl_dnls_closeness`, `dgl_dnls_inviscid_limit`.
- `DGL_Solitons_V27_ARXIV.tex` Theorem `\ref{Lemma:closeness}` and
  `\eqref{eq:distance0}`–`\eqref{eq:boundy}` (L295–321, citing `[DNJ2022, Theorem 1.1]`):
  `dnls_al_closeness`.
- `DGL_Solitons_V27_ARXIV.tex` Theorem `\ref{Theorem:scaledclosenessAL}` and
  `\eqref{eq:scaledboundAL}` (L327–352): `dgl_al_closeness`, `dgl_al_inviscid_limit`.
- `DGL_Solitons_V27_ARXIV.tex` Corollary `\ref{JQ}` (L357–368): `dgl_al_closeness_same_init`,
  `dgl_al_closeness_same_init_of_small`.
-/

noncomputable section

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal Topology

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Sqrt-Regularized Grönwall Comparison Inequality -/

section SqrtGronwall

private lemma hasDerivWithinAt_norm_sq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Δ : ℝ → E} {Δ' : E} {s : Set ℝ} {t : ℝ}
    (hΔ : HasDerivWithinAt Δ Δ' s t) :
    HasDerivWithinAt (fun τ ↦ ‖Δ τ‖ ^ 2) (2 * (⟪Δ t, Δ'⟫_ℂ).re) s t := by
  have h1 := HasDerivWithinAt.inner ℂ hΔ hΔ
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h1
  have hfn : (Complex.reCLM ∘ fun τ ↦ ⟪Δ τ, Δ τ⟫_ℂ) = fun τ ↦ ‖Δ τ‖ ^ 2 := by
    ext τ
    change (⟪Δ τ, Δ τ⟫_ℂ).re = ‖Δ τ‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hfn] at h2
  refine h2.congr_deriv ?_
  change (⟪Δ t, Δ'⟫_ℂ + ⟪Δ', Δ t⟫_ℂ).re = 2 * (⟪Δ t, Δ'⟫_ℂ).re
  have hconj : (⟪Δ', Δ t⟫_ℂ).re = (⟪Δ t, Δ'⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [Complex.add_re, hconj, two_mul]

private lemma gronwallBound_continuous_init (K ε t : ℝ) :
    Continuous fun x₀ : ℝ ↦ gronwallBound x₀ K ε t := by
  by_cases hK : K = 0
  · simp only [gronwallBound_K0, hK]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hK]
    fun_prop

/-- Elementary exponential upper bound on `gronwallBound`: for `K, ε ≥ 0`,
`gronwallBound x₀ K ε t ≤ (x₀ + ε * t) * Real.exp (K * t)`. -/
theorem gronwallBound_le_add_mul_exp {x₀ K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound x₀ K ε t ≤ (x₀ + ε * t) * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp [gronwallBound_K0]
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]
    have hexp_sub : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by
      have h1 : -(K * t) + 1 ≤ Real.exp (-(K * t)) := Real.add_one_le_exp (-(K * t))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * t)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
    have hdiv : ε / K * (Real.exp (K * t) - 1) ≤ ε * t * Real.exp (K * t) := by
      calc ε / K * (Real.exp (K * t) - 1)
        _ ≤ ε / K * (K * t * Real.exp (K * t)) :=
            mul_le_mul_of_nonneg_left hexp_sub (div_nonneg hε hK)
        _ = ε * t * Real.exp (K * t) := by field_simp [hK_pos.ne']
    linarith [show (x₀ + ε * t) * Real.exp (K * t) =
      x₀ * Real.exp (K * t) + ε * t * Real.exp (K * t) by ring]

/-- **Sqrt-regularized Grönwall comparison lemma**: if `Δ : ℝ → E` is continuous on `[0, T_f]`,
right-differentiable with derivative `Δ' t` on `[0, T_f)`, and satisfies
`(⟪Δ t, Δ' t⟫_ℂ).re ≤ a * ‖Δ t‖ + b * ‖Δ t‖ ^ 2` (`0 ≤ a`, `0 ≤ b`), then
`‖Δ t‖ ≤ gronwallBound ‖Δ 0‖ b a t` for all `t ∈ [0, T_f]`. -/
theorem norm_le_gronwallBound_of_inner_deriv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T_f a b : ℝ} (_hTf : 0 ≤ T_f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {Δ Δ' : ℝ → E} (hΔ_cont : ContinuousOn Δ (Icc 0 T_f))
    (hΔ_deriv : ∀ t ∈ Ico 0 T_f, HasDerivWithinAt Δ (Δ' t) (Ici t) t)
    (hinner : ∀ t ∈ Ico 0 T_f, (⟪Δ t, Δ' t⟫_ℂ).re ≤ a * ‖Δ t‖ + b * ‖Δ t‖ ^ 2) :
    ∀ t ∈ Icc 0 T_f, ‖Δ t‖ ≤ gronwallBound ‖Δ 0‖ b a t := by
  have hδ_bound : ∀ δ > (0 : ℝ), ∀ t ∈ Icc 0 T_f,
      ‖Δ t‖ ≤ gronwallBound (Real.sqrt (‖Δ 0‖ ^ 2 + δ ^ 2)) b a t := by
    intro δ hδ t ht
    let f : ℝ → ℝ := fun s ↦ Real.sqrt (‖Δ s‖ ^ 2 + δ ^ 2)
    let f' : ℝ → ℝ := fun s ↦ (⟪Δ s, Δ' s⟫_ℂ).re / f s
    have hf_pos : ∀ s : ℝ, 0 < f s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
    have hf_cont : ContinuousOn f (Icc 0 T_f) :=
      ((hΔ_cont.norm.pow 2).add continuousOn_const).sqrt
    have hf_deriv : ∀ s ∈ Ico 0 T_f, HasDerivWithinAt f (f' s) (Ici s) s := fun s hs ↦ by
      have hsq := (hasDerivWithinAt_norm_sq_inner (hΔ_deriv s hs)).add_const (δ ^ 2)
      have hne : ‖Δ s‖ ^ 2 + δ ^ 2 ≠ 0 := by positivity
      refine (hsq.sqrt hne).congr_deriv ?_
      dsimp only [f', f]
      exact mul_div_mul_left _ _ two_ne_zero
    have hf_ineq : ∀ s ∈ Ico 0 T_f, f' s ≤ b * f s + a := fun s hs ↦ by
      have hfs_pos : 0 < f s := hf_pos s
      have hnorm_le : ‖Δ s‖ ≤ f s := by
        calc ‖Δ s‖ = Real.sqrt (‖Δ s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (‖Δ s‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      have hsq_le : ‖Δ s‖ ^ 2 ≤ f s ^ 2 := by
        dsimp only [f]
        rw [Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg δ]
      rw [div_le_iff₀ hfs_pos]
      calc (⟪Δ s, Δ' s⟫_ℂ).re
        _ ≤ a * ‖Δ s‖ + b * ‖Δ s‖ ^ 2 := hinner s hs
        _ ≤ a * f s + b * f s ^ 2 := by gcongr
        _ = (b * f s + a) * f s := by ring
    have hgron := le_gronwallBound_of_liminf_deriv_right_le hf_cont
      (fun s hs _ hr ↦ (hf_deriv s hs).liminf_right_slope_le hr) le_rfl hf_ineq t ht
    rw [sub_zero] at hgron
    have hnorm_t : ‖Δ t‖ ≤ f t := by
      calc ‖Δ t‖ = Real.sqrt (‖Δ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖Δ t‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    exact hnorm_t.trans hgron
  intro t ht
  have hlim_init : Tendsto (fun δ : ℝ ↦ Real.sqrt (‖Δ 0‖ ^ 2 + δ ^ 2)) (𝓝[>] 0) (𝓝 ‖Δ 0‖) := by
    have hc : Continuous fun δ : ℝ ↦ Real.sqrt (‖Δ 0‖ ^ 2 + δ ^ 2) := by fun_prop
    have h0 : Real.sqrt (‖Δ 0‖ ^ 2 + (0 : ℝ) ^ 2) = ‖Δ 0‖ := by
      rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
    have hcw : Tendsto (fun δ : ℝ ↦ Real.sqrt (‖Δ 0‖ ^ 2 + δ ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (‖Δ 0‖ ^ 2 + (0 : ℝ) ^ 2))) :=
      hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)
    simpa only [h0] using hcw
  have hlim : Tendsto (fun δ : ℝ ↦ gronwallBound (Real.sqrt (‖Δ 0‖ ^ 2 + δ ^ 2)) b a t)
      (𝓝[>] 0) (𝓝 (gronwallBound ‖Δ 0‖ b a t)) :=
    (gronwallBound_continuous_init b a t).continuousAt.tendsto.comp hlim_init
  refine ge_of_tendsto hlim ?_
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall fun δ hδ ↦ hδ_bound δ hδ t ht

end SqrtGronwall

/-! ## 2. DGL–DNLS Closeness and Inviscid Limit -/

section DGLDNLSCloseness

private lemma dglField_sub_dnlsField_eq (ε₁ ε₂ ε₃ κ : ℝ) (u φ : ℓ²(ℤ, ℂ)) :
    dglField ε₁ ε₂ ε₃ κ u - dnlsField κ φ =
      (ε₁ : ℂ) • u + ((ε₂ : ℂ) + I) • discreteLaplacian (u - φ) +
        (ε₂ : ℂ) • discreteLaplacian φ - (ε₃ : ℂ) • cubicNonlin u -
        (I * (κ : ℂ)) • (cubicNonlin u - cubicNonlin φ) := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, dglField_apply, dnlsField_apply, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, discreteLaplacian_apply, cubicNonlin_apply,
    smul_eq_mul]
  ring

private lemma re_inner_dglField_sub_dnlsField_le {ε₁ ε₂ ε₃ ε κ M R : ℝ}
    (hε : 0 ≤ ε) (hε_lt : ε ≤ 1) (hε₁ : |ε₁| ≤ ε) (hε₂ : |ε₂| ≤ ε) (hε₃ : |ε₃| ≤ ε)
    {u φ : ℓ²(ℤ, ℂ)} (hu : ‖u‖ ≤ M) (hφ : ‖φ‖ ≤ R) :
    (⟪u - φ, dglField ε₁ ε₂ ε₃ κ u - dnlsField κ φ⟫_ℂ).re ≤
      (ε * (M + 4 * R + M ^ 3)) * ‖u - φ‖ +
        (4 + |κ| * (M ^ 2 + M * R + R ^ 2)) * ‖u - φ‖ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg u).trans hu
  have hR0 : 0 ≤ R := (norm_nonneg φ).trans hφ
  set Δ : ℓ²(ℤ, ℂ) := u - φ
  change (⟪Δ, dglField ε₁ ε₂ ε₃ κ u - dnlsField κ φ⟫_ℂ).re ≤ _
  rw [dglField_sub_dnlsField_eq, inner_sub_right, inner_sub_right, inner_add_right,
    inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.add_re]
  have h1 : (((ε₁ : ℂ) * ⟪Δ, u⟫_ℂ).re) ≤ ε * M * ‖Δ‖ := by
    rw [Complex.re_ofReal_mul]
    calc ε₁ * (⟪Δ, u⟫_ℂ).re
      _ ≤ |ε₁| * |(⟪Δ, u⟫_ℂ).re| := (le_abs_self _).trans (by rw [abs_mul])
      _ ≤ |ε₁| * ‖⟪Δ, u⟫_ℂ‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ ≤ |ε₁| * (‖Δ‖ * ‖u‖) := by gcongr; exact norm_inner_le_norm Δ u
      _ ≤ ε * (‖Δ‖ * M) := by gcongr
      _ = ε * M * ‖Δ‖ := by ring
  have hlap : ⟪Δ, discreteLaplacian Δ⟫_ℂ = -((‖shiftLeftCLM Δ - Δ‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg conj (inner_discreteLaplacian_self_eq Δ)
    simpa only [inner_conj_symm, map_neg, Complex.conj_ofReal] using h
  have h2 : ((((ε₂ : ℂ) + I) * ⟪Δ, discreteLaplacian Δ⟫_ℂ).re) ≤ 4 * ‖Δ‖ ^ 2 := by
    rw [hlap]
    have hre : (((ε₂ : ℂ) + I) * -((‖shiftLeftCLM Δ - Δ‖ ^ 2 : ℝ) : ℂ)).re =
        -ε₂ * ‖shiftLeftCLM Δ - Δ‖ ^ 2 := by
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [hre]
    have hsq := neg_re_inner_discreteLaplacian_self_le Δ
    calc -ε₂ * ‖shiftLeftCLM Δ - Δ‖ ^ 2
      _ ≤ |ε₂| * ‖shiftLeftCLM Δ - Δ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (neg_le.mp (neg_abs_le ε₂)) (sq_nonneg _)
      _ ≤ ε * (4 * ‖Δ‖ ^ 2) := by gcongr
      _ ≤ 1 * (4 * ‖Δ‖ ^ 2) := by gcongr
      _ = 4 * ‖Δ‖ ^ 2 := one_mul _
  have h3 : (((ε₂ : ℂ) * ⟪Δ, discreteLaplacian φ⟫_ℂ).re) ≤ ε * (4 * R) * ‖Δ‖ := by
    rw [Complex.re_ofReal_mul]
    calc ε₂ * (⟪Δ, discreteLaplacian φ⟫_ℂ).re
      _ ≤ |ε₂| * |(⟪Δ, discreteLaplacian φ⟫_ℂ).re| :=
          (le_abs_self _).trans (by rw [abs_mul])
      _ ≤ |ε₂| * ‖⟪Δ, discreteLaplacian φ⟫_ℂ‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ ≤ |ε₂| * (‖Δ‖ * ‖discreteLaplacian φ‖) := by gcongr; exact norm_inner_le_norm _ _
      _ ≤ ε * (‖Δ‖ * (4 * R)) := by
          gcongr
          exact (norm_discreteLaplacian_le φ).trans (by gcongr)
      _ = ε * (4 * R) * ‖Δ‖ := by ring
  have h4 : -(((ε₃ : ℂ) * ⟪Δ, cubicNonlin u⟫_ℂ).re) ≤ ε * M ^ 3 * ‖Δ‖ := by
    rw [Complex.re_ofReal_mul]
    calc -(ε₃ * (⟪Δ, cubicNonlin u⟫_ℂ).re)
      _ ≤ |ε₃ * (⟪Δ, cubicNonlin u⟫_ℂ).re| := neg_le_abs _
      _ = |ε₃| * |(⟪Δ, cubicNonlin u⟫_ℂ).re| := abs_mul _ _
      _ ≤ |ε₃| * ‖⟪Δ, cubicNonlin u⟫_ℂ‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ ≤ |ε₃| * (‖Δ‖ * ‖cubicNonlin u‖) := by gcongr; exact norm_inner_le_norm _ _
      _ ≤ ε * (‖Δ‖ * M ^ 3) := by
          gcongr
          exact (norm_cubicNonlin_le u).trans (by gcongr)
      _ = ε * M ^ 3 * ‖Δ‖ := by ring
  have h5 : -((I * (κ : ℂ) * ⟪Δ, cubicNonlin u - cubicNonlin φ⟫_ℂ).re) ≤
      |κ| * (M ^ 2 + M * R + R ^ 2) * ‖Δ‖ ^ 2 := by
    calc -((I * (κ : ℂ) * ⟪Δ, cubicNonlin u - cubicNonlin φ⟫_ℂ).re)
      _ ≤ |(I * (κ : ℂ) * ⟪Δ, cubicNonlin u - cubicNonlin φ⟫_ℂ).re| := neg_le_abs _
      _ ≤ ‖I * (κ : ℂ) * ⟪Δ, cubicNonlin u - cubicNonlin φ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = |κ| * ‖⟪Δ, cubicNonlin u - cubicNonlin φ⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |κ| * (‖Δ‖ * ‖cubicNonlin u - cubicNonlin φ‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ |κ| * (‖Δ‖ * ((M ^ 2 + M * R + R ^ 2) * ‖Δ‖)) := by
          gcongr
          refine (norm_cubicNonlin_sub_le u φ).trans ?_
          have hpoly : ‖u‖ ^ 2 + ‖u‖ * ‖φ‖ + ‖φ‖ ^ 2 ≤ M ^ 2 + M * R + R ^ 2 := by gcongr
          exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = |κ| * (M ^ 2 + M * R + R ^ 2) * ‖Δ‖ ^ 2 := by ring
  linarith

private lemma hasDerivWithinAt_Ici_of_isLocalForwardODESol {v : ℓ²(ℤ, ℂ) → ℓ²(ℤ, ℂ)}
    {x₀ : ℓ²(ℤ, ℂ)} {T_f : ℝ} {x : ℝ → ℓ²(ℤ, ℂ)}
    (hx : ODE.IsLocalForwardODESol v Set.univ x₀ T_f x) {t : ℝ} (ht : t ∈ Ico 0 T_f) :
    HasDerivWithinAt x (v (x t)) (Ici t) t := by
  refine (hx.hasDerivWithinAt (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Iio T_f, isOpen_Iio, ht.2, fun s hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩

private def dglDnlsClosenessConst (κ T_f K₀ M R : ℝ) : ℝ :=
  (K₀ + (M + 4 * R + M ^ 3) * T_f) * Real.exp ((4 + |κ| * (M ^ 2 + M * R + R ^ 2)) * T_f)

private lemma dglDnlsClosenessConst_pos {κ T_f K₀ M R : ℝ} (hTf : 0 < T_f) (hK₀ : 0 < K₀)
    (hM : 0 < M) (hR : 0 ≤ R) : 0 < dglDnlsClosenessConst κ T_f K₀ M R := by
  unfold dglDnlsClosenessConst
  positivity

private lemma dglDnlsClosenessConst_mono_time {κ T' T_f K₀ M R : ℝ} (hT' : 0 ≤ T')
    (hT'_le : T' ≤ T_f) (hK₀ : 0 ≤ K₀) (hM : 0 ≤ M) (hR : 0 ≤ R) :
    dglDnlsClosenessConst κ T' K₀ M R ≤ dglDnlsClosenessConst κ T_f K₀ M R := by
  have hTf : 0 ≤ T_f := hT'.trans hT'_le
  unfold dglDnlsClosenessConst
  gcongr

private lemma dgl_dnls_closeness_explicit (κ : ℝ) {T_f K₀ M : ℝ} (hTf : 0 ≤ T_f)
    (hK₀ : 0 ≤ K₀) (hM : 0 ≤ M) {φ₀ : ℓ²(ℤ, ℂ)} {φ : ℝ → ℓ²(ℤ, ℂ)}
    (hφ : IsGlobalDNLSSol κ φ₀ φ) {ε₁ ε₂ ε₃ ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε₁ : |ε₁| ≤ ε) (hε₂ : |ε₂| ≤ ε) (hε₃ : |ε₃| ≤ ε)
    {u₀ : ℓ²(ℤ, ℂ)} {u : ℝ → ℓ²(ℤ, ℂ)} (hinit : ‖u₀ - φ₀‖ ≤ K₀ * ε)
    (hu : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u) (huM : ∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ M) :
    ∀ t ∈ Icc 0 T_f, ‖u t - φ t‖ ≤ dglDnlsClosenessConst κ T_f K₀ M ‖φ₀‖ * ε := by
  intro t ht
  let R : ℝ := ‖φ₀‖
  have hR0 : 0 ≤ R := norm_nonneg _
  let M₁ : ℝ := M + 4 * R + M ^ 3
  let M₂ : ℝ := 4 + |κ| * (M ^ 2 + M * R + R ^ 2)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hM₂ : 0 ≤ M₂ := by positivity
  have hu' := isDGLSolOn_iff.mp hu
  have hφ' := isGlobalDNLSSol_iff.mp hφ
  have hφ_norm : ∀ s ≥ (0 : ℝ), ‖φ s‖ ≤ R := fun s hs ↦ by
    have hsq := dnls_norm_sq_const κ (hφ'.restrict_Icc hs) ⟨hs, le_rfl⟩
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  have hgron := norm_le_gronwallBound_of_inner_deriv_le hTf
    (mul_nonneg hε hM₁) hM₂
    (hu'.continuousOn.sub (hφ'.continuousOn.mono Icc_subset_Ici_self))
    (fun s hs ↦ (hasDerivWithinAt_Ici_of_isLocalForwardODESol hu' hs).sub
      ((hφ'.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)))
    (fun s hs ↦ re_inner_dglField_sub_dnlsField_le hε hε1 hε₁ hε₂ hε₃
      (huM s (Ico_subset_Icc_self hs)) (hφ_norm s hs.1))
    t ht
  have hΔ0 : ‖u 0 - φ 0‖ ≤ K₀ * ε := by
    rwa [hu'.apply_zero, hφ'.apply_zero]
  calc ‖u t - φ t‖
    _ ≤ gronwallBound ‖u 0 - φ 0‖ M₂ (ε * M₁) t := hgron
    _ ≤ (‖u 0 - φ 0‖ + ε * M₁ * t) * Real.exp (M₂ * t) :=
        gronwallBound_le_add_mul_exp hM₂ (mul_nonneg hε hM₁)
    _ ≤ (K₀ * ε + ε * M₁ * T_f) * Real.exp (M₂ * T_f) := by
        gcongr <;> exact ht.2
    _ = dglDnlsClosenessConst κ T_f K₀ M R * ε := by
        unfold dglDnlsClosenessConst
        dsimp only [M₁, M₂]
        ring

/-- **Finite-time `O(ε)` closeness between DGL and DNLS solutions**: given `κ ∈ ℝ`, `T_f > 0`,
`K₀ > 0`, `M > 0`, and a global DNLS solution `φ` starting at `φ₀`, there exists `C > 0`
(depending only on `κ, T_f, K₀, M, ‖φ₀‖`) such that for every `ε ∈ (0, 1)`, all dissipation/gain
parameters `|ε₁|, |ε₂|, |ε₃| ≤ ε`, and every local DGL solution `u` on `[0, T_f]` satisfying
`‖u₀ - φ₀‖ ≤ K₀ * ε` and `sup_{t ∈ [0, T_f]} ‖u t‖ ≤ M`, we have
`‖u t - φ t‖ ≤ C * ε` for all `t ∈ [0, T_f]`. -/
theorem dgl_dnls_closeness (κ : ℝ) {T_f K₀ M : ℝ} (hTf : 0 < T_f) (hK₀ : 0 < K₀) (hM : 0 < M)
    {φ₀ : ℓ²(ℤ, ℂ)} {φ : ℝ → ℓ²(ℤ, ℂ)} (hφ : IsGlobalDNLSSol κ φ₀ φ) :
    ∃ C > (0 : ℝ), ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < 1 → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
      ∀ {u₀ : ℓ²(ℤ, ℂ)} {u : ℝ → ℓ²(ℤ, ℂ)}, ‖u₀ - φ₀‖ ≤ K₀ * ε →
        IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u → (∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ M) →
          ∀ t ∈ Icc 0 T_f, ‖u t - φ t‖ ≤ C * ε :=
  ⟨dglDnlsClosenessConst κ T_f K₀ M ‖φ₀‖,
    dglDnlsClosenessConst_pos hTf hK₀ hM (norm_nonneg _),
    fun {_ _ _ _} hε hε1 hε₁ hε₂ hε₃ {_ _} hinit hu huM ↦
      dgl_dnls_closeness_explicit κ hTf.le hK₀.le hM.le hφ hε.le hε1.le hε₁ hε₂ hε₃ hinit hu huM⟩

private lemma dgl_norm_bootstrap_on_Icc {ε₁ ε₂ ε₃ ε κ T_f K₀ C : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hε₁ : |ε₁| ≤ ε) (hε₂ : |ε₂| ≤ ε) (hε₃ : |ε₃| ≤ ε)
    (hK₀ : 0 < K₀) (hK₀_eps : K₀ * ε ≤ 1 / 2) (hC_eps : C * ε ≤ 1 / 2)
    {φ₀ : ℓ²(ℤ, ℂ)} {φ : ℝ → ℓ²(ℤ, ℂ)} (hφ : IsGlobalDNLSSol κ φ₀ φ)
    (hC_mon : ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T_f →
      dglDnlsClosenessConst κ T' K₀ (‖φ₀‖ + 1) ‖φ₀‖ ≤ C)
    {u₀ : ℓ²(ℤ, ℂ)} (hinit : ‖u₀ - φ₀‖ ≤ K₀ * ε)
    {T : ℝ} (hT : T ≤ T_f) {u : ℝ → ℓ²(ℤ, ℂ)} (hu : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T u) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ ‖φ₀‖ + 1 := by
  have hu' := isDGLSolOn_iff.mp hu
  have hφ' := isGlobalDNLSSol_iff.mp hφ
  have hM_pos : 0 < ‖φ₀‖ + 1 := by positivity
  have hφ_norm : ∀ s ≥ (0 : ℝ), ‖φ s‖ ≤ ‖φ₀‖ := fun s hs ↦ by
    have hsq := dnls_norm_sq_const κ (hφ'.restrict_Icc hs) ⟨hs, le_rfl⟩
    exact (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
  have hu0_bound : ‖u 0‖ < ‖φ₀‖ + 1 := by
    rw [hu'.apply_zero]
    have htri : ‖u₀‖ ≤ ‖u₀ - φ₀‖ + ‖φ₀‖ := norm_le_norm_sub_add u₀ φ₀
    linarith
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Icc 0 T | ‖φ₀‖ + 1 < ‖u t‖}
  have hS_ne : S.Nonempty := hnot
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let tstar : ℝ := sInf S
  have htstar0 : 0 ≤ tstar := le_csInf hS_ne fun _ h ↦ h.1.1
  have htstarT : tstar ≤ T := by
    obtain ⟨t₁, ht₁⟩ := hS_ne
    exact (csInf_le hS_bdd ht₁).trans ht₁.1.2
  have hle_Ico : ∀ s ∈ Ico 0 tstar, ‖u s‖ ≤ ‖φ₀‖ + 1 := by
    intro s hs
    by_contra hgt
    exact (not_le_of_gt hs.2)
      (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans htstarT⟩, not_le.mp hgt⟩)
  have hle_Icc : ∀ s ∈ Icc 0 tstar, ‖u s‖ ≤ ‖φ₀‖ + 1 := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hlt
    · rcases htstar0.eq_or_lt with h0 | hpos
      · rw [← h0]; exact hu0_bound.le
      · have hcont := hu'.continuousOn.norm
        have hlim : Tendsto (fun τ ↦ ‖u τ‖) (𝓝[Ioo 0 tstar] tstar) (𝓝 ‖u tstar‖) :=
          (hcont tstar ⟨htstar0, htstarT⟩).tendsto.mono_left
            (nhdsWithin_mono tstar fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans htstarT⟩)
        have : (𝓝[Ioo (0 : ℝ) tstar] tstar).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT hpos]; infer_instance
        refine le_of_tendsto hlim ?_
        rw [eventually_nhdsWithin_iff]
        exact Filter.Eventually.of_forall fun τ hτ ↦ hle_Ico τ ⟨hτ.1.le, hτ.2⟩
    · exact hle_Ico s ⟨hs.1, hlt⟩
  have hge_star : ‖φ₀‖ + 1 ≤ ‖u tstar‖ := by
    by_contra hlt
    have hcont := hu'.continuousOn.norm
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hcont tstar ⟨htstar0, htstarT⟩) ((‖φ₀‖ + 1 - ‖u tstar‖) / 2) (by linarith)
    have hno_near : ∀ s ∈ S, tstar + δ ≤ s := by
      intro s hs
      have hts : tstar ≤ s := csInf_le hS_bdd hs
      by_contra hnear
      have hdist : dist s tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
        linarith
      have hdiff := hδ hs.1 hdist
      rw [Real.dist_eq, abs_lt] at hdiff
      linarith [hs.2]
    linarith [le_csInf hS_ne hno_near]
  have hdiff_star : ‖u tstar - φ tstar‖ ≤ C * ε := by
    have h1 := dgl_dnls_closeness_explicit κ htstar0 hK₀.le hM_pos.le hφ hε.le hε1.le
      hε₁ hε₂ hε₃ hinit (isDGLSolOn_iff.mpr (hu'.restrict_Icc htstar0 htstarT))
      hle_Icc tstar ⟨htstar0, le_rfl⟩
    have hC' : dglDnlsClosenessConst κ tstar K₀ (‖φ₀‖ + 1) ‖φ₀‖ ≤ C :=
      hC_mon htstar0 (htstarT.trans hT)
    exact h1.trans (mul_le_mul_of_nonneg_right hC' hε.le)
  have htri : ‖u tstar‖ ≤ ‖u tstar - φ tstar‖ + ‖φ tstar‖ :=
    norm_le_norm_sub_add (u tstar) (φ tstar)
  linarith [hφ_norm tstar htstar0]

/-- **Uniform small-`ε` inviscid limit for DGL**: for any `κ ∈ ℝ`, `T_f > 0`, `K₀ > 0`, and
global DNLS solution `φ` starting at `φ₀`, there exist `ε₀ ∈ (0, 1)` and `C > 0` such that for
all `0 < ε < ε₀`, `|ε₁|, |ε₂|, |ε₃| ≤ ε`, and all `u₀ ∈ ℓ²(ℤ, ℂ)` with `‖u₀ - φ₀‖ ≤ K₀ * ε`,
the unique local DGL solution `u` exists on `[0, T_f]` and satisfies `‖u t - φ t‖ ≤ C * ε` for
all `t ∈ [0, T_f]`. -/
theorem dgl_dnls_inviscid_limit (κ : ℝ) {T_f K₀ : ℝ} (hTf : 0 < T_f) (hK₀ : 0 < K₀)
    {φ₀ : ℓ²(ℤ, ℂ)} {φ : ℝ → ℓ²(ℤ, ℂ)} (hφ : IsGlobalDNLSSol κ φ₀ φ) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < ε₀ → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
        ∀ {u₀ : ℓ²(ℤ, ℂ)}, ‖u₀ - φ₀‖ ≤ K₀ * ε →
          ∃ u : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u ∧
            ∀ t ∈ Icc 0 T_f, ‖u t - φ t‖ ≤ C * ε := by
  let M : ℝ := ‖φ₀‖ + 1
  have hM : 0 < M := by positivity
  let C : ℝ := dglDnlsClosenessConst κ T_f K₀ M ‖φ₀‖
  have hC_pos : 0 < C := dglDnlsClosenessConst_pos hTf hK₀ hM (norm_nonneg _)
  let ε₀ : ℝ := min (1 / 2) (min (1 / (2 * C)) (1 / (2 * K₀)))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, C, hC_pos, fun {ε₁ ε₂ ε₃ ε} hε hε₀ hε₁ hε₂ hε₃ {u₀} hinit ↦ ?_⟩
  have hε1 : ε < 1 := hε₀.trans hε₀_lt1
  have hK₀_eps : K₀ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * K₀) := hε₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K₀ * ε ≤ K₀ * (1 / (2 * K₀)) := mul_le_mul_of_nonneg_left h1 hK₀.le
      _ = 1 / 2 := by field_simp [hK₀.ne']
  have hC_eps : C * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * C) := hε₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C * ε ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  have hC_mon : ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T_f →
      dglDnlsClosenessConst κ T' K₀ (‖φ₀‖ + 1) ‖φ₀‖ ≤ C := fun hT' hT'_le ↦
    dglDnlsClosenessConst_mono_time hT' hT'_le hK₀.le hM.le (norm_nonneg _)
  rcases dgl_local_wellPosedness ε₁ ε₂ ε₃ κ u₀ with
    ⟨u, hu, _⟩ | ⟨T_max, hT_max_pos, u, _, hu_ico, _, _, hblow⟩
  · have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u :=
      isDGLSolOn_iff.mpr ((isGlobalDGLSol_iff.mp hu).restrict_Icc hTf.le)
    have huM := dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps hφ hC_mon
      hinit le_rfl hu_loc
    exact ⟨u, hu_loc, dgl_dnls_closeness_explicit κ hTf.le hK₀.le hM.le hφ hε.le hε1.le
      hε₁ hε₂ hε₃ hinit hu_loc huM⟩
  · have hTf_lt : T_f < T_max := by
      by_contra hle
      push Not at hle
      obtain ⟨t₁, ht₁_gt, ht₁_Ioo⟩ :=
        ((Filter.tendsto_atTop.mp hblow (‖φ₀‖ + 2)).and (Ioo_mem_nhdsLT hT_max_pos)).exists
      have hu_t₁ : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ t₁ u :=
        isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc ht₁_Ioo.1.le ht₁_Ioo.2)
      have huM := dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps hφ hC_mon
        hinit (ht₁_Ioo.2.le.trans hle) hu_t₁
      linarith [huM t₁ ⟨ht₁_Ioo.1.le, le_rfl⟩]
    have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u :=
      isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc hTf.le hTf_lt)
    have huM := dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps hφ hC_mon
      hinit le_rfl hu_loc
    exact ⟨u, hu_loc, dgl_dnls_closeness_explicit κ hTf.le hK₀.le hM.le hφ hε.le hε1.le
      hε₁ hε₂ hε₃ hinit hu_loc huM⟩

end DGLDNLSCloseness

/-! ## 3. DNLS–AL Closeness -/

section DNLSALCloseness

/-- Cubic `ℓ²` bound on the difference between the Ablowitz–Ladik and DNLS nonlinearities:
`‖alNonlin ψ - cubicNonlin ψ‖ ≤ 3 * ‖ψ‖ ^ 3`. -/
theorem norm_alNonlin_sub_cubicNonlin_le (ψ : ℓ²(ℤ, ℂ)) :
    ‖alNonlin ψ - cubicNonlin ψ‖ ≤ 3 * ‖ψ‖ ^ 3 := by
  let S : ℓ²(ℤ, ℂ) := shiftLeftCLM ψ + shiftRightCLM ψ - ψ
  have hS_norm : ‖S‖ ≤ 3 * ‖ψ‖ := by
    dsimp only [S]
    calc ‖shiftLeftCLM ψ + shiftRightCLM ψ - ψ‖
      _ ≤ ‖shiftLeftCLM ψ + shiftRightCLM ψ‖ + ‖ψ‖ := norm_sub_le _ _
      _ ≤ (‖shiftLeftCLM ψ‖ + ‖shiftRightCLM ψ‖) + ‖ψ‖ := by gcongr; exact norm_add_le _ _
      _ = ‖ψ‖ + ‖ψ‖ + ‖ψ‖ := by rw [norm_shiftLeftCLM, norm_shiftRightCLM]
      _ = 3 * ‖ψ‖ := by ring
  have hpt : ∀ n : ℤ, ‖(alNonlin ψ - cubicNonlin ψ) n‖ ≤ ‖(‖ψ‖ ^ 2 • S) n‖ := fun n ↦ by
    rw [lp.coeFn_sub, Pi.sub_apply, alNonlin_apply, cubicNonlin_apply,
      lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    have hid : (ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ) -
        ((‖ψ n‖ ^ 2 : ℝ) : ℂ) * ψ n =
        ((‖ψ n‖ ^ 2 : ℝ) : ℂ) * (S n) := by
      simp only [S, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply,
        shiftLeftCLM_apply, shiftRightCLM_apply]
      ring
    rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact norm_apply_le_l2 ψ n
  calc ‖alNonlin ψ - cubicNonlin ψ‖
    _ ≤ ‖‖ψ‖ ^ 2 • S‖ := lp.norm_mono (by simp) hpt
    _ = ‖ψ‖ ^ 2 * ‖S‖ := by rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    _ ≤ ‖ψ‖ ^ 2 * (3 * ‖ψ‖) := by gcongr
    _ = 3 * ‖ψ‖ ^ 3 := by ring

private lemma dnlsField_sub_alField_eq (κ : ℝ) (φ ψ : ℓ²(ℤ, ℂ)) :
    dnlsField κ φ - alField κ ψ =
      I • discreteLaplacian (φ - ψ) -
        (I * (κ : ℂ)) • (cubicNonlin φ - cubicNonlin ψ) +
        (I * (κ : ℂ)) • (alNonlin ψ - cubicNonlin ψ) := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, dnlsField_apply, alField_apply, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, discreteLaplacian_apply, cubicNonlin_apply,
    alNonlin_apply, smul_eq_mul]
  ring

private lemma re_inner_dnlsField_sub_alField_le {κ R_φ R_ψ : ℝ}
    {φ ψ : ℓ²(ℤ, ℂ)} (hφ : ‖φ‖ ≤ R_φ) (hψ : ‖ψ‖ ≤ R_ψ) :
    (⟪φ - ψ, dnlsField κ φ - alField κ ψ⟫_ℂ).re ≤
      (3 * |κ| * R_ψ ^ 3) * ‖φ - ψ‖ +
        (|κ| * (R_φ ^ 2 + R_φ * R_ψ + R_ψ ^ 2)) * ‖φ - ψ‖ ^ 2 := by
  have hRφ0 : 0 ≤ R_φ := (norm_nonneg φ).trans hφ
  have hRψ0 : 0 ≤ R_ψ := (norm_nonneg ψ).trans hψ
  set Δ : ℓ²(ℤ, ℂ) := φ - ψ
  change (⟪Δ, dnlsField κ φ - alField κ ψ⟫_ℂ).re ≤ _
  rw [dnlsField_sub_alField_eq, inner_add_right, inner_sub_right, inner_smul_right,
    inner_smul_right, inner_smul_right, Complex.add_re, Complex.sub_re]
  have hlap : ⟪Δ, discreteLaplacian Δ⟫_ℂ = -((‖shiftLeftCLM Δ - Δ‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrArg conj (inner_discreteLaplacian_self_eq Δ)
    simpa only [inner_conj_symm, map_neg, Complex.conj_ofReal] using h
  have h1 : (I * ⟪Δ, discreteLaplacian Δ⟫_ℂ).re = 0 := by
    rw [hlap]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : -((I * (κ : ℂ) * ⟪Δ, cubicNonlin φ - cubicNonlin ψ⟫_ℂ).re) ≤
      |κ| * (R_φ ^ 2 + R_φ * R_ψ + R_ψ ^ 2) * ‖Δ‖ ^ 2 := by
    calc -((I * (κ : ℂ) * ⟪Δ, cubicNonlin φ - cubicNonlin ψ⟫_ℂ).re)
      _ ≤ |(I * (κ : ℂ) * ⟪Δ, cubicNonlin φ - cubicNonlin ψ⟫_ℂ).re| := neg_le_abs _
      _ ≤ ‖I * (κ : ℂ) * ⟪Δ, cubicNonlin φ - cubicNonlin ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = |κ| * ‖⟪Δ, cubicNonlin φ - cubicNonlin ψ⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |κ| * (‖Δ‖ * ‖cubicNonlin φ - cubicNonlin ψ‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ |κ| * (‖Δ‖ * ((R_φ ^ 2 + R_φ * R_ψ + R_ψ ^ 2) * ‖Δ‖)) := by
          gcongr
          refine (norm_cubicNonlin_sub_le φ ψ).trans ?_
          have hpoly : ‖φ‖ ^ 2 + ‖φ‖ * ‖ψ‖ + ‖ψ‖ ^ 2 ≤ R_φ ^ 2 + R_φ * R_ψ + R_ψ ^ 2 := by gcongr
          exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = |κ| * (R_φ ^ 2 + R_φ * R_ψ + R_ψ ^ 2) * ‖Δ‖ ^ 2 := by ring
  have h3 : ((I * (κ : ℂ) * ⟪Δ, alNonlin ψ - cubicNonlin ψ⟫_ℂ).re) ≤
      (3 * |κ| * R_ψ ^ 3) * ‖Δ‖ := by
    calc ((I * (κ : ℂ) * ⟪Δ, alNonlin ψ - cubicNonlin ψ⟫_ℂ).re)
      _ ≤ |(I * (κ : ℂ) * ⟪Δ, alNonlin ψ - cubicNonlin ψ⟫_ℂ).re| := le_abs_self _
      _ ≤ ‖I * (κ : ℂ) * ⟪Δ, alNonlin ψ - cubicNonlin ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = |κ| * ‖⟪Δ, alNonlin ψ - cubicNonlin ψ⟫_ℂ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |κ| * (‖Δ‖ * ‖alNonlin ψ - cubicNonlin ψ‖) := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ |κ| * (‖Δ‖ * (3 * R_ψ ^ 3)) := by
          gcongr
          exact (norm_alNonlin_sub_cubicNonlin_le ψ).trans (by gcongr)
      _ = (3 * |κ| * R_ψ ^ 3) * ‖Δ‖ := by ring
  linarith

private lemma al_norm_le_of_subcritical {κ c B₀ : ℝ} (hc : c < 1) (hB₀ : 0 ≤ B₀)
    {ψ₀ : ℓ²(ℤ, ℂ)} (hψ₀ : ‖ψ₀‖ ≤ B₀) (hsub : ∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c)
    {ψ : ℝ → ℓ²(ℤ, ℂ)} (hψ : IsGlobalALSol κ ψ₀ ψ) {t : ℝ} (ht : 0 ≤ t) :
    ‖ψ t‖ ≤ B₀ * max (Real.exp (|κ| * B₀ ^ 2 / 2)) (Real.sqrt (max (1 - c)⁻¹ 0)) := by
  have hψ' := (isGlobalALSol_iff.mp hψ).restrict_Icc ht
  rcases le_or_gt κ 0 with hκ | hκ
  · have hsq := al_norm_sq_le_of_nonpos hκ hψ' ⟨ht, le_rfl⟩
    have hsq_exp : ‖ψ t‖ ^ 2 ≤ ‖ψ₀‖ ^ 2 * Real.exp (|κ| * ‖ψ₀‖ ^ 2) := by
      split_ifs at hsq with hκ0
      · subst hκ0
        simpa using hsq
      · have habs_pos : 0 < |κ| := abs_pos.mpr hκ0
        have hy_nonneg : 0 ≤ |κ| * ‖ψ₀‖ ^ 2 := by positivity
        have hexp_sub : Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1 ≤
            (|κ| * ‖ψ₀‖ ^ 2) * Real.exp (|κ| * ‖ψ₀‖ ^ 2) := by
          have h1 : -(|κ| * ‖ψ₀‖ ^ 2) + 1 ≤ Real.exp (-(|κ| * ‖ψ₀‖ ^ 2)) :=
            Real.add_one_le_exp _
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (|κ| * ‖ψ₀‖ ^ 2)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          linarith
        have hdiv : (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ| ≤
            ‖ψ₀‖ ^ 2 * Real.exp (|κ| * ‖ψ₀‖ ^ 2) := by
          calc (Real.exp (|κ| * ‖ψ₀‖ ^ 2) - 1) / |κ|
            _ ≤ ((|κ| * ‖ψ₀‖ ^ 2) * Real.exp (|κ| * ‖ψ₀‖ ^ 2)) / |κ| :=
                div_le_div_of_nonneg_right hexp_sub habs_pos.le
            _ = ‖ψ₀‖ ^ 2 * Real.exp (|κ| * ‖ψ₀‖ ^ 2) := by field_simp [habs_pos.ne']
        exact hsq.trans hdiv
    have hsq_B₀ : ‖ψ t‖ ^ 2 ≤ (B₀ * Real.exp (|κ| * B₀ ^ 2 / 2)) ^ 2 := by
      have hexp_sq : (Real.exp (|κ| * B₀ ^ 2 / 2)) ^ 2 = Real.exp (|κ| * B₀ ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      calc ‖ψ t‖ ^ 2
        _ ≤ ‖ψ₀‖ ^ 2 * Real.exp (|κ| * ‖ψ₀‖ ^ 2) := hsq_exp
        _ ≤ B₀ ^ 2 * Real.exp (|κ| * B₀ ^ 2) := by gcongr
        _ = (B₀ * Real.exp (|κ| * B₀ ^ 2 / 2)) ^ 2 := by rw [mul_pow, hexp_sq]
    have hnorm1 : ‖ψ t‖ ≤ B₀ * Real.exp (|κ| * B₀ ^ 2 / 2) := by
      calc ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((B₀ * Real.exp (|κ| * B₀ ^ 2 / 2)) ^ 2) := Real.sqrt_le_sqrt hsq_B₀
        _ = B₀ * Real.exp (|κ| * B₀ ^ 2 / 2) := Real.sqrt_sq (by positivity)
    exact hnorm1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hB₀)
  · have hsq := (al_norm_sq_le_of_pos hκ ⟨c, hc, hsub⟩ hψ' ⟨ht, le_rfl⟩).2.2 c hc hsub
    have hc_pos : 0 < 1 - c := sub_pos.mpr hc
    have hinv_nonneg : 0 ≤ (1 - c)⁻¹ := inv_nonneg.mpr hc_pos.le
    have hsq_B₀ : ‖ψ t‖ ^ 2 ≤ (B₀ * Real.sqrt (max (1 - c)⁻¹ 0)) ^ 2 := by
      calc ‖ψ t‖ ^ 2
        _ ≤ (1 - c)⁻¹ * ‖ψ₀‖ ^ 2 := hsq
        _ ≤ max (1 - c)⁻¹ 0 * B₀ ^ 2 := by gcongr; exact le_max_left _ _
        _ = (B₀ * Real.sqrt (max (1 - c)⁻¹ 0)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_max_right _ _), mul_comm]
    have hnorm2 : ‖ψ t‖ ≤ B₀ * Real.sqrt (max (1 - c)⁻¹ 0) := by
      calc ‖ψ t‖ = Real.sqrt (‖ψ t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((B₀ * Real.sqrt (max (1 - c)⁻¹ 0)) ^ 2) := Real.sqrt_le_sqrt hsq_B₀
        _ = B₀ * Real.sqrt (max (1 - c)⁻¹ 0) := Real.sqrt_sq (by positivity)
    exact hnorm2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hB₀)

/-- **Finite-time `O(ε^3)` closeness between DNLS and AL solutions**: given `κ ∈ ℝ`, `T_f > 0`,
`C₀ > 0`, `C_φ > 0`, and a subcriticality threshold `c < 1` (take `c = 0` when `κ ≤ 0`), there
exists `C_tilde > 0` (independent of `ε`) such that for every `ε ∈ (0, 1)` and any global DNLS
solution `φ` and global AL solution `ψ` whose initial data satisfy `‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3`,
`‖φ₀‖ ≤ C_φ * ε`, and `∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c`, we have
`‖φ t - ψ t‖ ≤ C_tilde * ε ^ 3` for all `t ∈ [0, T_f]`. -/
theorem dnls_al_closeness (κ : ℝ) {T_f C₀ C_φ c : ℝ} (hTf : 0 < T_f) (hC₀ : 0 < C₀)
    (hC_φ : 0 < C_φ) (hc : c < 1) :
    ∃ C_tilde > (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {φ₀ ψ₀ : ℓ²(ℤ, ℂ)} {φ ψ : ℝ → ℓ²(ℤ, ℂ)},
        IsGlobalDNLSSol κ φ₀ φ → IsGlobalALSol κ ψ₀ ψ →
        ‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3 → ‖φ₀‖ ≤ C_φ * ε → (∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) →
          ∀ t ∈ Icc 0 T_f, ‖φ t - ψ t‖ ≤ C_tilde * ε ^ 3 := by
  let B₀ : ℝ := C_φ + C₀
  have hB₀ : 0 < B₀ := by positivity
  let S_AL : ℝ := max (Real.exp (|κ| * B₀ ^ 2 / 2)) (Real.sqrt (max (1 - c)⁻¹ 0))
  have hS_AL : 0 < S_AL := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  let B_AL : ℝ := B₀ * S_AL
  have hB_AL : 0 < B_AL := mul_pos hB₀ hS_AL
  let K_AL : ℝ := |κ| * (C_φ ^ 2 + C_φ * B_AL + B_AL ^ 2)
  have hK_AL : 0 ≤ K_AL := by positivity
  let C_tilde : ℝ := (C₀ + 3 * |κ| * B_AL ^ 3 * T_f) * Real.exp (K_AL * T_f)
  have hC_tilde_pos : 0 < C_tilde := by positivity
  refine ⟨C_tilde, hC_tilde_pos, fun {ε} hε hε1 {φ₀ ψ₀ φ ψ} hφ hψ hinit hφ₀ hsub t ht ↦ ?_⟩
  have hφ' := isGlobalDNLSSol_iff.mp hφ
  have hψ' := isGlobalALSol_iff.mp hψ
  have hε3_le_ε : ε ^ 3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1.le (by norm_num : 1 ≤ 3)
  have hψ₀_norm : ‖ψ₀‖ ≤ B₀ * ε := by
    have htri : ‖ψ₀‖ ≤ ‖ψ₀ - φ₀‖ + ‖φ₀‖ := norm_le_norm_sub_add ψ₀ φ₀
    rw [norm_sub_rev] at htri
    calc ‖ψ₀‖ ≤ C₀ * ε ^ 3 + C_φ * ε := by linarith
      _ ≤ C₀ * ε + C_φ * ε := by gcongr
      _ = B₀ * ε := by dsimp only [B₀]; ring
  have hφ_bound : ∀ s ≥ (0 : ℝ), ‖φ s‖ ≤ C_φ := fun s hs ↦ by
    have hsq := dnls_norm_sq_const κ (hφ'.restrict_Icc hs) ⟨hs, le_rfl⟩
    have hnorm : ‖φ s‖ ≤ ‖φ₀‖ :=
      (abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _)).2
    calc ‖φ s‖ ≤ C_φ * ε := hnorm.trans hφ₀
      _ ≤ C_φ * 1 := by gcongr
      _ = C_φ := mul_one _
  have hψ_eps_bound : ∀ s ≥ (0 : ℝ), ‖ψ s‖ ≤ B_AL * ε := fun s hs ↦ by
    have h1 := al_norm_le_of_subcritical hc (by positivity) hψ₀_norm hsub hψ hs
    have hsq_le : (B₀ * ε) ^ 2 ≤ B₀ ^ 2 := by
      have : B₀ * ε ≤ B₀ * 1 := by gcongr
      nlinarith [mul_nonneg hB₀.le hε.le]
    have hexp_le : Real.exp (|κ| * (B₀ * ε) ^ 2 / 2) ≤ Real.exp (|κ| * B₀ ^ 2 / 2) := by
      gcongr
    have hmax_le :
        max (Real.exp (|κ| * (B₀ * ε) ^ 2 / 2)) (Real.sqrt (max (1 - c)⁻¹ 0)) ≤ S_AL :=
      max_le (hexp_le.trans (le_max_left _ _)) (le_max_right _ _)
    calc ‖ψ s‖
      _ ≤ (B₀ * ε) * max (Real.exp (|κ| * (B₀ * ε) ^ 2 / 2))
            (Real.sqrt (max (1 - c)⁻¹ 0)) := h1
      _ ≤ (B₀ * ε) * S_AL := mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = B_AL * ε := by dsimp only [B_AL]; ring
  have hinner : ∀ s ∈ Ico 0 T_f,
      (⟪φ s - ψ s, dnlsField κ (φ s) - alField κ (ψ s)⟫_ℂ).re ≤
        (3 * |κ| * B_AL ^ 3 * ε ^ 3) * ‖φ s - ψ s‖ + K_AL * ‖φ s - ψ s‖ ^ 2 := by
    intro s hs
    have h2 := re_inner_dnlsField_sub_alField_le (κ := κ) (hφ_bound s hs.1) (hψ_eps_bound s hs.1)
    have hpoly : C_φ ^ 2 + C_φ * (B_AL * ε) + (B_AL * ε) ^ 2 ≤
        C_φ ^ 2 + C_φ * B_AL + B_AL ^ 2 := by
      have : B_AL * ε ≤ B_AL * 1 := by gcongr
      nlinarith [mul_nonneg hB_AL.le hε.le]
    calc (⟪φ s - ψ s, dnlsField κ (φ s) - alField κ (ψ s)⟫_ℂ).re
      _ ≤ (3 * |κ| * (B_AL * ε) ^ 3) * ‖φ s - ψ s‖ +
            (|κ| * (C_φ ^ 2 + C_φ * (B_AL * ε) + (B_AL * ε) ^ 2)) * ‖φ s - ψ s‖ ^ 2 := h2
      _ ≤ (3 * |κ| * B_AL ^ 3 * ε ^ 3) * ‖φ s - ψ s‖ + K_AL * ‖φ s - ψ s‖ ^ 2 := by
          have heq : 3 * |κ| * (B_AL * ε) ^ 3 = 3 * |κ| * B_AL ^ 3 * ε ^ 3 := by ring
          rw [heq]
          dsimp only [K_AL]
          gcongr
  have hgron := norm_le_gronwallBound_of_inner_deriv_le hTf.le
    (by positivity) hK_AL
    ((hφ'.continuousOn.mono Icc_subset_Ici_self).sub (hψ'.continuousOn.mono Icc_subset_Ici_self))
    (fun s hs ↦ ((hφ'.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)).sub
      ((hψ'.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)))
    hinner t ht
  have hΔ0 : ‖φ 0 - ψ 0‖ ≤ C₀ * ε ^ 3 := by
    rwa [hφ'.apply_zero, hψ'.apply_zero]
  calc ‖φ t - ψ t‖
    _ ≤ gronwallBound ‖φ 0 - ψ 0‖ K_AL (3 * |κ| * B_AL ^ 3 * ε ^ 3) t := hgron
    _ ≤ (‖φ 0 - ψ 0‖ + 3 * |κ| * B_AL ^ 3 * ε ^ 3 * t) * Real.exp (K_AL * t) :=
        gronwallBound_le_add_mul_exp hK_AL (by positivity)
    _ ≤ (C₀ * ε ^ 3 + 3 * |κ| * B_AL ^ 3 * ε ^ 3 * T_f) * Real.exp (K_AL * T_f) := by
        gcongr <;> exact ht.2
    _ = C_tilde * ε ^ 3 := by dsimp only [C_tilde]; ring

end DNLSALCloseness

/-! ## 4. DGL–AL Transitivity Closeness and Equal-Initial-Data Corollary -/

section DGLALTransitivity

/-- **Finite-time `O(ε)` closeness between DGL and AL solutions via DNLS transitivity**:
combining `dgl_dnls_closeness` and `dnls_al_closeness` yields positive constants `K₁, C₁ > 0`
such that `‖u₀ - ψ₀‖ ≤ K₁ * ε` and `‖u t - ψ t‖ ≤ C₁ * ε` for all `t ∈ [0, T_f]`. -/
theorem dgl_al_closeness (κ : ℝ) {T_f K₀ C₀ C_φ M c : ℝ} (hTf : 0 < T_f) (hK₀ : 0 < K₀)
    (hC₀ : 0 < C₀) (hC_φ : 0 < C_φ) (hM : 0 < M) (hc : c < 1) :
    ∃ K₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < 1 → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
        ∀ {u₀ φ₀ ψ₀ : ℓ²(ℤ, ℂ)} {u φ ψ : ℝ → ℓ²(ℤ, ℂ)},
          IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u → IsGlobalDNLSSol κ φ₀ φ → IsGlobalALSol κ ψ₀ ψ →
          ‖u₀ - φ₀‖ ≤ K₀ * ε → ‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3 → ‖φ₀‖ ≤ C_φ * ε →
          (∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) → (∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ M) →
            ‖u₀ - ψ₀‖ ≤ K₁ * ε ∧ ∀ t ∈ Icc 0 T_f, ‖u t - ψ t‖ ≤ C₁ * ε := by
  let C : ℝ := dglDnlsClosenessConst κ T_f K₀ M C_φ
  have hC_pos : 0 < C := dglDnlsClosenessConst_pos hTf hK₀ hM hC_φ.le
  obtain ⟨C_tilde, hCt_pos, hclose_al⟩ := dnls_al_closeness κ hTf hC₀ hC_φ hc
  refine ⟨K₀ + C₀, by positivity, C + C_tilde, by positivity,
    fun {ε₁ ε₂ ε₃ ε} hε hε1 hε₁ hε₂ hε₃ {u₀ φ₀ ψ₀ u φ ψ}
      hu hφ hψ hinit1 hinit2 hφ₀ hsub huM ↦ ?_⟩
  have hε3_le_ε : ε ^ 3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1.le (by norm_num : 1 ≤ 3)
  have hφ₀_le : ‖φ₀‖ ≤ C_φ := by
    calc ‖φ₀‖ ≤ C_φ * ε := hφ₀
      _ ≤ C_φ * 1 := by gcongr
      _ = C_φ := mul_one _
  have hC_mon : dglDnlsClosenessConst κ T_f K₀ M ‖φ₀‖ ≤ C := by
    dsimp only [C, dglDnlsClosenessConst]
    have hR0 : 0 ≤ ‖φ₀‖ := norm_nonneg _
    gcongr
  refine ⟨?_, fun t ht ↦ ?_⟩
  · have htri : ‖u₀ - ψ₀‖ ≤ ‖u₀ - φ₀‖ + ‖φ₀ - ψ₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    calc ‖u₀ - ψ₀‖ ≤ K₀ * ε + C₀ * ε ^ 3 := by linarith
      _ ≤ K₀ * ε + C₀ * ε := by gcongr
      _ = (K₀ + C₀) * ε := by ring
  · have h1 := (dgl_dnls_closeness_explicit κ hTf.le hK₀.le hM.le hφ hε.le hε1.le
      hε₁ hε₂ hε₃ hinit1 hu huM t ht).trans (mul_le_mul_of_nonneg_right hC_mon hε.le)
    have h2 := hclose_al hε hε1 hφ hψ hinit2 hφ₀ hsub t ht
    have htri : ‖u t - ψ t‖ ≤ ‖u t - φ t‖ + ‖φ t - ψ t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    calc ‖u t - ψ t‖ ≤ C * ε + C_tilde * ε ^ 3 := by linarith
      _ ≤ C * ε + C_tilde * ε := by gcongr
      _ = (C + C_tilde) * ε := by ring

/-- **Uniform small-`ε` inviscid limit between DGL and AL lattices**: combining
`dgl_norm_bootstrap_on_Icc` and `dnls_al_closeness` yields `ε₀ ∈ (0, 1)` and `C₁ > 0`
(depending only on `κ, T_f, K₀, C₀, C_φ, c`) such that for all `0 < ε < ε₀` and `|εᵢ| ≤ ε`,
the DGL solution `u` exists on `[0, T_f]` and satisfies `‖u t - ψ t‖ ≤ C₁ * ε` on `[0, T_f]`. -/
theorem dgl_al_inviscid_limit (κ : ℝ) {T_f K₀ C₀ C_φ c : ℝ} (hTf : 0 < T_f) (hK₀ : 0 < K₀)
    (hC₀ : 0 < C₀) (hC_φ : 0 < C_φ) (hc : c < 1) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ),
      ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < ε₀ → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
        ∀ {u₀ φ₀ ψ₀ : ℓ²(ℤ, ℂ)} {φ ψ : ℝ → ℓ²(ℤ, ℂ)},
          IsGlobalDNLSSol κ φ₀ φ → IsGlobalALSol κ ψ₀ ψ → ‖u₀ - φ₀‖ ≤ K₀ * ε →
          ‖φ₀ - ψ₀‖ ≤ C₀ * ε ^ 3 → ‖φ₀‖ ≤ C_φ * ε → (∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) →
            ∃ u : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u ∧
              ∀ t ∈ Icc 0 T_f, ‖u t - ψ t‖ ≤ C₁ * ε := by
  let C_dgl : ℝ := dglDnlsClosenessConst κ T_f K₀ (C_φ + 1) C_φ
  have hC_dgl_pos : 0 < C_dgl := dglDnlsClosenessConst_pos hTf hK₀ (by positivity) hC_φ.le
  obtain ⟨C_tilde, hCt_pos, hclose_al⟩ := dnls_al_closeness κ hTf hC₀ hC_φ hc
  let ε₀ : ℝ := min (1 / 2) (min (1 / (2 * C_dgl)) (1 / (2 * K₀)))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, C_dgl + C_tilde, by positivity,
    fun {ε₁ ε₂ ε₃ ε} hε hε₀ hε₁ hε₂ hε₃ {u₀ φ₀ ψ₀ φ ψ} hφ hψ hinit1 hinit2 hφ₀ hsub ↦ ?_⟩
  have hε1 : ε < 1 := hε₀.trans hε₀_lt1
  have hφ₀_le : ‖φ₀‖ ≤ C_φ := by
    calc ‖φ₀‖ ≤ C_φ * ε := hφ₀
      _ ≤ C_φ * 1 := by gcongr
      _ = C_φ := mul_one _
  have hK₀_eps : K₀ * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * K₀) := hε₀.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K₀ * ε ≤ K₀ * (1 / (2 * K₀)) := mul_le_mul_of_nonneg_left h1 hK₀.le
      _ = 1 / 2 := by field_simp [hK₀.ne']
  have hC_eps : C_dgl * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * C_dgl) := hε₀.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc C_dgl * ε ≤ C_dgl * (1 / (2 * C_dgl)) := mul_le_mul_of_nonneg_left h1 hC_dgl_pos.le
      _ = 1 / 2 := by field_simp [hC_dgl_pos.ne']
  have hC_mon : ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T_f →
      dglDnlsClosenessConst κ T' K₀ (‖φ₀‖ + 1) ‖φ₀‖ ≤ C_dgl := fun {T'} hT' hT'_le ↦ by
    have h1 : dglDnlsClosenessConst κ T' K₀ (‖φ₀‖ + 1) ‖φ₀‖ ≤
        dglDnlsClosenessConst κ T_f K₀ (‖φ₀‖ + 1) ‖φ₀‖ :=
      dglDnlsClosenessConst_mono_time hT' hT'_le hK₀.le (by positivity) (norm_nonneg _)
    refine h1.trans ?_
    dsimp only [C_dgl, dglDnlsClosenessConst]
    have hR0 : 0 ≤ ‖φ₀‖ := norm_nonneg _
    gcongr
  have hε3_le_ε : ε ^ 3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1.le (by norm_num : 1 ≤ 3)
  have hbuild : ∃ u : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u ∧
      ∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ ‖φ₀‖ + 1 := by
    rcases dgl_local_wellPosedness ε₁ ε₂ ε₃ κ u₀ with
      ⟨u, hu, _⟩ | ⟨T_max, hT_max_pos, u, _, hu_ico, _, _, hblow⟩
    · have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u :=
        isDGLSolOn_iff.mpr ((isGlobalDGLSol_iff.mp hu).restrict_Icc hTf.le)
      exact ⟨u, hu_loc, dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps
        hφ hC_mon hinit1 le_rfl hu_loc⟩
    · have hTf_lt : T_f < T_max := by
        by_contra hle
        push Not at hle
        obtain ⟨t₁, ht₁_gt, ht₁_Ioo⟩ :=
          ((Filter.tendsto_atTop.mp hblow (‖φ₀‖ + 2)).and (Ioo_mem_nhdsLT hT_max_pos)).exists
        have hu_t₁ : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ t₁ u :=
          isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc ht₁_Ioo.1.le ht₁_Ioo.2)
        have huM := dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps hφ
          hC_mon hinit1 (ht₁_Ioo.2.le.trans hle) hu_t₁
        linarith [huM t₁ ⟨ht₁_Ioo.1.le, le_rfl⟩]
      have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ u₀ T_f u :=
        isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc hTf.le hTf_lt)
      exact ⟨u, hu_loc, dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ hK₀ hK₀_eps hC_eps
        hφ hC_mon hinit1 le_rfl hu_loc⟩
  obtain ⟨u, hu_loc, huM⟩ := hbuild
  refine ⟨u, hu_loc, fun t ht ↦ ?_⟩
  have h1 := (dgl_dnls_closeness_explicit κ hTf.le hK₀.le (by positivity) hφ hε.le hε1.le
    hε₁ hε₂ hε₃ hinit1 hu_loc huM t ht).trans
    (mul_le_mul_of_nonneg_right (hC_mon hTf.le le_rfl) hε.le)
  have h2 := hclose_al hε hε1 hφ hψ hinit2 hφ₀ hsub t ht
  have htri : ‖u t - ψ t‖ ≤ ‖u t - φ t‖ + ‖φ t - ψ t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ‖u t - ψ t‖ ≤ C_dgl * ε + C_tilde * ε ^ 3 := by linarith
    _ ≤ C_dgl * ε + C_tilde * ε := by gcongr
    _ = (C_dgl + C_tilde) * ε := by ring

/-- **DGL–AL closeness for identical initial data `u₀ = ψ₀` under subcriticality**: taking the
auxiliary DNLS initial condition `φ₀ = ψ₀` in `dgl_al_closeness` yields `‖u t - ψ t‖ ≤ C₁ * ε`
on `[0, T_f]` whenever `‖ψ₀‖ ≤ C_ψ * ε` and `∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c` (`c < 1`). -/
theorem dgl_al_closeness_same_init (κ : ℝ) {T_f C_ψ M c : ℝ} (hTf : 0 < T_f) (hC_ψ : 0 < C_ψ)
    (hM : 0 < M) (hc : c < 1) :
    ∃ C₁ > (0 : ℝ), ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < 1 → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
      ∀ {ψ₀ : ℓ²(ℤ, ℂ)} {u ψ : ℝ → ℓ²(ℤ, ℂ)},
        IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u → IsGlobalALSol κ ψ₀ ψ →
        ‖ψ₀‖ ≤ C_ψ * ε → (∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c) → (∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ M) →
          ∀ t ∈ Icc 0 T_f, ‖u t - ψ t‖ ≤ C₁ * ε := by
  obtain ⟨_, _, C₁, hC₁_pos, htrans⟩ :=
    dgl_al_closeness κ hTf zero_lt_one zero_lt_one hC_ψ hM hc
  refine ⟨C₁, hC₁_pos, fun {ε₁ ε₂ ε₃ ε} hε hε1 hε₁ hε₂ hε₃ {ψ₀ u ψ} hu hψ hψ₀ hsub huM ↦ ?_⟩
  obtain ⟨φ, hφ, _⟩ := dnls_global_wellPosedness κ ψ₀
  exact (htrans hε hε1 hε₁ hε₂ hε₃ hu hφ hψ (by simp [hε.le]) (by simp [pow_nonneg hε.le])
    hψ₀ hsub huM).2

/-- **DGL–AL closeness for identical small initial data `u₀ = ψ₀`**: when `κ ≤ 0` or
`C_ψ ^ 2 * κ < 1`, the smallness bound `‖ψ₀‖ ≤ C_ψ * ε` (`0 < ε < 1`) automatically implies
uniform subcriticality `κ * ‖ψ₀ n‖ ^ 2 ≤ max 0 (C_ψ ^ 2 * κ) < 1`, giving
`‖u t - ψ t‖ ≤ C₁ * ε` on `[0, T_f]`. -/
theorem dgl_al_closeness_same_init_of_small (κ : ℝ) {T_f C_ψ M : ℝ} (hTf : 0 < T_f)
    (hC_ψ : 0 < C_ψ) (hM : 0 < M) (hregime : κ ≤ 0 ∨ C_ψ ^ 2 * κ < 1) :
    ∃ C₁ > (0 : ℝ), ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < 1 → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
      ∀ {ψ₀ : ℓ²(ℤ, ℂ)} {u ψ : ℝ → ℓ²(ℤ, ℂ)},
        IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u → IsGlobalALSol κ ψ₀ ψ →
        ‖ψ₀‖ ≤ C_ψ * ε → (∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ M) →
          ∀ t ∈ Icc 0 T_f, ‖u t - ψ t‖ ≤ C₁ * ε := by
  let c : ℝ := max 0 (C_ψ ^ 2 * κ)
  have hc : c < 1 := by
    dsimp only [c]
    rcases hregime with hκ | hsmall
    · have : C_ψ ^ 2 * κ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hκ
      rw [max_eq_left this]
      exact zero_lt_one
    · exact max_lt zero_lt_one hsmall
  obtain ⟨C₁, hC₁_pos, hclose⟩ := dgl_al_closeness_same_init κ hTf hC_ψ hM hc
  refine ⟨C₁, hC₁_pos, fun {ε₁ ε₂ ε₃ ε} hε hε1 hε₁ hε₂ hε₃ {ψ₀ u ψ} hu hψ hψ₀ huM ↦ ?_⟩
  have hsub : ∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c := fun n ↦ by
    rcases le_or_gt κ 0 with hκ | hκ
    · have : κ * ‖ψ₀ n‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg _)
      exact this.trans (le_max_left _ _)
    · have h1 : ‖ψ₀ n‖ ≤ C_ψ := by
        calc ‖ψ₀ n‖ ≤ ‖ψ₀‖ := norm_apply_le_l2 ψ₀ n
          _ ≤ C_ψ * ε := hψ₀
          _ ≤ C_ψ * 1 := by gcongr
          _ = C_ψ := mul_one _
      have h2 : κ * ‖ψ₀ n‖ ^ 2 ≤ C_ψ ^ 2 * κ := by
        have : ‖ψ₀ n‖ ^ 2 ≤ C_ψ ^ 2 := by gcongr
        nlinarith
      exact h2.trans (le_max_right _ _)
  exact hclose hε hε1 hε₁ hε₂ hε₃ hu hψ hψ₀ hsub huM

/-- **Uniform small-`ε` inviscid limit for Corollary `\ref{JQ}` (`u₀ = ψ₀`, small amplitude)**:
for every `κ : ℝ`, `T_f > 0`, and `C_ψ > 0`, there exist `ε₀ ∈ (0, 1)` and `C₁ > 0` depending only
on `κ, T_f, C_ψ` such that for all `0 < ε < ε₀`, `|ε₁|, |ε₂|, |ε₃| ≤ ε`, and every global AL
solution `ψ` with `‖ψ₀‖ ≤ C_ψ * ε`, the DGL initial value problem starting at `u₀ = ψ₀` admits
a local solution `u` on `[0, T_f]` satisfying `‖u t - ψ t‖ ≤ C₁ * ε` for all `t ∈ [0, T_f]`. -/
theorem dgl_al_inviscid_limit_same_init (κ : ℝ) {T_f C_ψ : ℝ} (hTf : 0 < T_f) (hC_ψ : 0 < C_ψ) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ),
      ∀ {ε₁ ε₂ ε₃ ε : ℝ}, 0 < ε → ε < ε₀ → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
        ∀ {ψ₀ : ℓ²(ℤ, ℂ)} {ψ : ℝ → ℓ²(ℤ, ℂ)},
          IsGlobalALSol κ ψ₀ ψ → ‖ψ₀‖ ≤ C_ψ * ε →
            ∃ u : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u ∧
              ∀ t ∈ Icc 0 T_f, ‖u t - ψ t‖ ≤ C₁ * ε := by
  let c : ℝ := 1 / 2
  have hc : c < 1 := by norm_num
  let C_dgl : ℝ := dglDnlsClosenessConst κ T_f 1 (C_ψ + 1) C_ψ
  have hC_dgl_pos : 0 < C_dgl := dglDnlsClosenessConst_pos hTf zero_lt_one (by positivity) hC_ψ.le
  obtain ⟨C_tilde, hCt_pos, hclose_al⟩ := dnls_al_closeness κ hTf zero_lt_one hC_ψ hc
  have hmax_pos : 0 < 2 * max κ 1 := by positivity
  let ε₀ : ℝ := min (min (1 / 2) (1 / (2 * C_dgl))) (1 / (C_ψ * Real.sqrt (2 * max κ 1)))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt1⟩, C_dgl + C_tilde, by positivity,
    fun {ε₁ ε₂ ε₃ ε} hε hε₀ hε₁ hε₂ hε₃ {ψ₀ ψ} hψ hψ₀ ↦ ?_⟩
  have hε1 : ε < 1 := hε₀.trans hε₀_lt1
  have hψ₀_le : ‖ψ₀‖ ≤ C_ψ := by
    calc ‖ψ₀‖ ≤ C_ψ * ε := hψ₀
      _ ≤ C_ψ * 1 := by gcongr
      _ = C_ψ := mul_one _
  have hK₀_eps : (1 : ℝ) * ε ≤ 1 / 2 := by
    rw [one_mul]; exact hε₀.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hC_eps : C_dgl * ε ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * C_dgl) := hε₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc C_dgl * ε ≤ C_dgl * (1 / (2 * C_dgl)) := mul_le_mul_of_nonneg_left h1 hC_dgl_pos.le
      _ = 1 / 2 := by field_simp [hC_dgl_pos.ne']
  obtain ⟨φ, hφ, _⟩ := dnls_global_wellPosedness κ ψ₀
  have hinit : ‖ψ₀ - ψ₀‖ ≤ 1 * ε := by simp [hε.le]
  have hC_mon : ∀ {T' : ℝ}, 0 ≤ T' → T' ≤ T_f →
      dglDnlsClosenessConst κ T' 1 (‖ψ₀‖ + 1) ‖ψ₀‖ ≤ C_dgl := fun {T'} hT' hT'_le ↦ by
    have h1 : dglDnlsClosenessConst κ T' 1 (‖ψ₀‖ + 1) ‖ψ₀‖ ≤
        dglDnlsClosenessConst κ T_f 1 (‖ψ₀‖ + 1) ‖ψ₀‖ :=
      dglDnlsClosenessConst_mono_time hT' hT'_le zero_le_one (by positivity) (norm_nonneg _)
    refine h1.trans ?_
    dsimp only [C_dgl, dglDnlsClosenessConst]
    have h2 : 0 ≤ ‖ψ₀‖ := norm_nonneg _
    gcongr
  have hsub : ∀ n : ℤ, κ * ‖ψ₀ n‖ ^ 2 ≤ c := fun n ↦ by
    rcases le_or_gt κ 0 with hκ | hκ
    · have hnonpos : κ * ‖ψ₀ n‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ (sq_nonneg _)
      exact hnonpos.trans (by norm_num [c])
    · have hε_cap : ε ≤ 1 / (C_ψ * Real.sqrt (2 * max κ 1)) := hε₀.le.trans (min_le_right _ _)
      have hψn_le : ‖ψ₀ n‖ ≤ 1 / Real.sqrt (2 * max κ 1) := by
        calc ‖ψ₀ n‖ ≤ ‖ψ₀‖ := norm_apply_le_l2 ψ₀ n
          _ ≤ C_ψ * ε := hψ₀
          _ ≤ C_ψ * (1 / (C_ψ * Real.sqrt (2 * max κ 1))) := by gcongr
          _ = 1 / Real.sqrt (2 * max κ 1) := by field_simp [hC_ψ.ne']
      have hsq_le : ‖ψ₀ n‖ ^ 2 ≤ 1 / (2 * max κ 1) := by
        have h1 : ‖ψ₀ n‖ ^ 2 ≤ (1 / Real.sqrt (2 * max κ 1)) ^ 2 := by gcongr
        rwa [div_pow, one_pow, Real.sq_sqrt hmax_pos.le] at h1
      have hκ_le : κ ≤ max κ 1 := le_max_left κ 1
      calc κ * ‖ψ₀ n‖ ^ 2 ≤ max κ 1 * (1 / (2 * max κ 1)) := by gcongr
        _ = c := by dsimp only [c]; field_simp [(lt_of_lt_of_le hκ hκ_le).ne']
  have hε3_le_ε : ε ^ 3 ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1.le (by norm_num : 1 ≤ 3)
  have hbuild : ∃ u : ℝ → ℓ²(ℤ, ℂ), IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u ∧
      ∀ t ∈ Icc 0 T_f, ‖u t‖ ≤ ‖ψ₀‖ + 1 := by
    rcases dgl_local_wellPosedness ε₁ ε₂ ε₃ κ ψ₀ with
      ⟨u, hu, _⟩ | ⟨T_max, hT_max_pos, u, _, hu_ico, _, _, hblow⟩
    · have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u :=
        isDGLSolOn_iff.mpr ((isGlobalDGLSol_iff.mp hu).restrict_Icc hTf.le)
      exact ⟨u, hu_loc, dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ zero_lt_one hK₀_eps hC_eps
        hφ hC_mon hinit le_rfl hu_loc⟩
    · have hTf_lt : T_f < T_max := by
        by_contra hle
        push Not at hle
        obtain ⟨t₁, ht₁_gt, ht₁_Ioo⟩ :=
          ((Filter.tendsto_atTop.mp hblow (‖ψ₀‖ + 2)).and (Ioo_mem_nhdsLT hT_max_pos)).exists
        have hu_t₁ : IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ t₁ u :=
          isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc ht₁_Ioo.1.le ht₁_Ioo.2)
        have huM := dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ zero_lt_one hK₀_eps hC_eps hφ
          hC_mon hinit (ht₁_Ioo.2.le.trans hle) hu_t₁
        linarith [huM t₁ ⟨ht₁_Ioo.1.le, le_rfl⟩]
      have hu_loc : IsDGLSolOn ε₁ ε₂ ε₃ κ ψ₀ T_f u :=
        isDGLSolOn_iff.mpr ((isDGLSolIco_iff.mp hu_ico).restrict_Icc hTf.le hTf_lt)
      exact ⟨u, hu_loc, dgl_norm_bootstrap_on_Icc hε hε1 hε₁ hε₂ hε₃ zero_lt_one hK₀_eps hC_eps
        hφ hC_mon hinit le_rfl hu_loc⟩
  obtain ⟨u, hu_loc, huM⟩ := hbuild
  refine ⟨u, hu_loc, fun t ht ↦ ?_⟩
  have h1 := (dgl_dnls_closeness_explicit κ hTf.le zero_le_one (by positivity) hφ hε.le hε1.le
    hε₁ hε₂ hε₃ hinit hu_loc huM t ht).trans
    (mul_le_mul_of_nonneg_right (hC_mon hTf.le le_rfl) hε.le)
  have h2 := hclose_al hε hε1 hφ hψ (by simp [pow_nonneg hε.le]) hψ₀ hsub t ht
  have htri : ‖u t - ψ t‖ ≤ ‖u t - φ t‖ + ‖φ t - ψ t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  calc ‖u t - ψ t‖ ≤ C_dgl * ε + C_tilde * ε ^ 3 := by linarith
    _ ≤ C_dgl * ε + C_tilde * ε := by gcongr
    _ = (C_dgl + C_tilde) * ε := by ring

end DGLALTransitivity

end

end Papers.arxiv_2303_02383
