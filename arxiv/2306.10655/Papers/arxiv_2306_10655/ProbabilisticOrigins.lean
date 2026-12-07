module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
N. S. Witte, "An Infinite Product of the Incomplete Beta Function-type Hypergeometric Function and
its Probabilistic Origins", arXiv:2306.10655v2, https://arxiv.org/abs/2306.10655. Original
paper copyright (c) 2023 N. S. Witte, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_10655.HypergeometricTransforms
public import Papers.arxiv_2306_10655.InterpolatingProduct

import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# The $\alpha$-Sun Mellin Transform, Density, and Integral Equation (`arXiv:2306.10655v2`)

Formalization of the probabilistic origins and Mellin--Barnes analysis of the $\alpha$-Sun density
$h(x; \alpha, \gamma)$ from N. S. Witte, *An Infinite Product of the Incomplete Beta Function-type
Hypergeometric Function and its Probabilistic Origins*
(`2f1_products_v-4.tex`, `arXiv:2306.10655v2`, Section 1, lines
137--226, and Eq. `\label{G_defn}`, lines 255--261):

1. **The Mellin transform $H(s)$ (`alphaSunMellin`)**: definition via $\Gamma((1 + \gamma - s) /
   \gamma)\, G((1 - s) / \gamma)$, normalization $H(1) = 1$, link to $G(t)$,
   functional equation, holomorphicity and analyticity on
   $\mathrm{Re}(s) < 1 + \gamma$, conjugate symmetry, and vertical exponential decay on compact
   sub-strips.
2. **The Mellin--Barnes density $h(x)$ (`alphaSunDensityC`, `alphaSunDensity`)**: contour integral
   representation, identification with `mellinInv` along
   $\sigma = 1 + \gamma c$, contour independence for $c < 1$, real-valuedness, real analyticity on
   $(0, \infty)$, forward Mellin transform `HasMellin`, probability
   normalization $\int_0^\infty h(x)\,dx = 1$, and Fr\'echet specialization at $\alpha = 0$.
3. **The Greenwood--Hooghiemstra integral equation (`ghOp`)**: multiplicative Mellin convolution
   decomposition via `ghKernel`, Mellin transform of `ghKernel` and `ghOp`, continuity of
   `ghOp α γ (alphaSunDensity α γ)` on $(0, \infty)$, and the integral equation
   `\label{integral_eqn}` for $h(x; \alpha, \gamma)$.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `alphaSunMellin`, `alphaSunMellin_one`, `gFun_eq_alphaSunMellin_div_Gamma`,
  `alphaSunMellin_functional`, `differentiableOn_alphaSunMellin`, `analyticOnNhd_alphaSunMellin`,
  `exists_norm_alphaSunMellin_strip_exp_decay`, `verticalIntegrable_alphaSunMellin`.
- `alphaSunDensityC`, `alphaSunDensityC_eq_mellinInv`, `alphaSunDensity`,
  `alphaSunDensityC_contour_indep`, `alphaSunDensityC_eq_ofReal`, `analyticOnNhd_alphaSunDensity`,
  `hasMellin_alphaSunDensity`, `integral_Ioi_alphaSunDensity_eq_one`, `alphaSunDensity_alpha_zero`.
- `ghOp`, `ghKernel`, `ghOp_eq_mellinMulConv`, `hasMellin_ghKernel`, `hasMellin_ghOp`,
  `continuousOn_ghOp_alphaSunDensity`, `alphaSunDensity_eq_ghOp`,
  `alphaSunDensity_eq_integral_eqn`.

## Source correspondence

Source file: `2f1_products_v-4.tex` (`arXiv:2306.10655v2`):
- `\label{integral_eqn}`: `ghOp`, `ghOp_eq_mellinMulConv`, `hasMellin_ghOp`,
  `alphaSunDensity_eq_ghOp`, `alphaSunDensity_eq_integral_eqn`.
- `\label{MBdensity}`: `alphaSunDensityC`, `alphaSunDensityC_eq_mellinInv`, `alphaSunDensity`,
  `alphaSunDensityC_contour_indep`, `alphaSunDensityC_eq_ofReal`, `analyticOnNhd_alphaSunDensity`.
- `\label{MT_defn}`: `alphaSunMellin`, `hasMellin_alphaSunDensity`, `mellin_alphaSunDensity`,
  `integral_Ioi_alphaSunDensity_eq_one`, `alphaSunDensity_alpha_zero`.
- `\label{MT_functional}`: `alphaSunMellin_functional`.
- `\label{G_defn}`: `alphaSunMellin_one_sub_mul`, `gFun_eq_alphaSunMellin_div_Gamma`.
-/

public section

namespace Papers.arxiv_2306_10655

open Complex Real Filter Set Topology MeasureTheory
open scoped Nat Interval

/-! ### 1. The $\alpha$-Sun Mellin Transform $H(s)$ -/

section AlphaSunMellin

/-- The Mellin transform $H(s; \alpha, \gamma)$ of the $\alpha$-Sun density, expressed via
$\Gamma((1 + \gamma - s) / \gamma)\, G((1 - s) / \gamma)$. -/
noncomputable def alphaSunMellin (α γ : ℝ) (s : ℂ) : ℂ :=
  Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ)) * gFun α γ ((1 - s) / (γ : ℂ))

/-- Definitional unfolding of `alphaSunMellin`. -/
theorem alphaSunMellin_def (α γ : ℝ) (s : ℂ) :
    alphaSunMellin α γ s =
      Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ)) * gFun α γ ((1 - s) / (γ : ℂ)) := by
  rfl

/-- Normalization `H(1) = 1` for `0 ≤ α < 1` and `0 < γ`. -/
theorem alphaSunMellin_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    alphaSunMellin α γ 1 = 1 := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [alphaSunMellin_def, show (1 : ℂ) + (γ : ℂ) - 1 = (γ : ℂ) by ring, div_self hγC,
    Complex.Gamma_one, sub_self, zero_div, gFun_zero hα0 hα1 hγ, mul_one]

/-- Specialization at `α = 0`: `H(s; 0, γ) = Γ((1 + γ - s) / γ)`. -/
@[simp, grind =]
theorem alphaSunMellin_alpha_zero (γ : ℝ) (s : ℂ) :
    alphaSunMellin 0 γ s = Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ)) := by
  rw [alphaSunMellin_def, gFun_alpha_zero, mul_one]

/-- Evaluation `H(1 - γ * t) = Γ(1 + t) * G(t)` when `γ ≠ 0`. -/
theorem alphaSunMellin_one_sub_mul (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (t : ℂ) :
    alphaSunMellin α γ (1 - (γ : ℂ) * t) = Complex.Gamma (1 + t) * gFun α γ t := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  rw [alphaSunMellin_def,
    show (1 + (γ : ℂ) - (1 - (γ : ℂ) * t)) / (γ : ℂ) = 1 + t by field_simp [hγC]; ring,
    show (1 - (1 - (γ : ℂ) * t)) / (γ : ℂ) = t by field_simp [hγC]; ring]

/-- Identification `G(t) = (Γ(1 + t))⁻¹ * H(1 - γ * t)` when `γ ≠ 0` and `1 + t ∉ -ℕ`. -/
theorem gFun_eq_alphaSunMellin_div_Gamma (α : ℝ) {γ : ℝ} (hγ : γ ≠ 0) {t : ℂ}
    (ht : ∀ m : ℕ, 1 + t ≠ -(m : ℂ)) :
    gFun α γ t = (Complex.Gamma (1 + t))⁻¹ * alphaSunMellin α γ (1 - (γ : ℂ) * t) := by
  rw [alphaSunMellin_one_sub_mul α hγ t, inv_mul_cancel_left₀ (Complex.Gamma_ne_zero ht)]

/-- Linear homogeneous functional equation for `H(s)` on `Re(s) < 1 + γ`:
`H(s) = (γ / (1 + γ - s)) * sFactorC α γ s * H(s - γ)`. -/
theorem alphaSunMellin_functional {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1 + γ) :
    alphaSunMellin α γ s =
      ((γ : ℂ) / (1 + (γ : ℂ) - s)) * sFactorC α γ s * alphaSunMellin α γ (s - (γ : ℂ)) := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  let u : ℂ := (1 + (γ : ℂ) - s) / (γ : ℂ)
  let t : ℂ := (1 - s) / (γ : ℂ)
  have hu_re : 0 < u.re := by
    have hre : u.re = (1 + γ - s.re) / γ := by
      dsimp only [u]; rw [Complex.div_ofReal_re]; simp
    rw [hre]; exact div_pos (by linarith) hγ
  have hu_ne : u ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have hu_eq : u = t + 1 := by dsimp only [u, t]; field_simp [hγC]; ring
  have hu1 : (1 + (γ : ℂ) - (s - (γ : ℂ))) / (γ : ℂ) = u + 1 := by
    dsimp only [u]; field_simp [hγC]; ring
  have ht1 : (1 - (s - (γ : ℂ))) / (γ : ℂ) = t + 1 := by
    dsimp only [t]; field_simp [hγC]; ring
  have hGamma : Complex.Gamma (u + 1) = u * Complex.Gamma u := Complex.Gamma_add_one u hu_ne
  have hg : gFun α γ t = hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1) :=
    gFun_eq_hypergeomFactorC_mul hα0 hα1 hγ t
  have hF : sFactorC α γ s = hypergeomFactorC α γ (t + 1) := by
    rw [sFactorC_eq_hypergeomFactorC α hγ.ne' s]; exact congrArg (hypergeomFactorC α γ) hu_eq
  have hden_ne : 1 + (γ : ℂ) - s ≠ 0 := fun h ↦ hu_ne (by dsimp only [u]; rw [h, zero_div])
  have hinv : ((γ : ℂ) / (1 + (γ : ℂ) - s)) * u = 1 := by
    dsimp only [u]; field_simp [hγC, hden_ne]
  rw [alphaSunMellin_def, alphaSunMellin_def, hu1, ht1]
  change Complex.Gamma u * gFun α γ t =
    ((γ : ℂ) / (1 + (γ : ℂ) - s)) * sFactorC α γ s *
      (Complex.Gamma (u + 1) * gFun α γ (t + 1))
  rw [hGamma, hg, hF]
  calc Complex.Gamma u * (hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1))
      = 1 * (Complex.Gamma u * (hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1))) :=
        (one_mul _).symm
    _ = ((γ : ℂ) / (1 + (γ : ℂ) - s) * u) *
          (Complex.Gamma u * (hypergeomFactorC α γ (t + 1) * gFun α γ (t + 1))) := by
        rw [hinv]
    _ = ((γ : ℂ) / (1 + (γ : ℂ) - s)) * hypergeomFactorC α γ (t + 1) *
          (u * Complex.Gamma u * gFun α γ (t + 1)) := by ring

/-- Holomorphicity of `alphaSunMellin α γ` on the half-plane `{s : ℂ | s.re < 1 + γ}`. -/
theorem differentiableOn_alphaSunMellin {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    DifferentiableOn ℂ (alphaSunMellin α γ) {s : ℂ | s.re < 1 + γ} := by
  have hGamma : DifferentiableOn ℂ
      (fun s : ℂ ↦ Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ))) {s : ℂ | s.re < 1 + γ} := by
    intro s hs
    have hre : 0 < ((1 + (γ : ℂ) - s) / (γ : ℂ)).re := by
      change s.re < 1 + γ at hs
      rw [Complex.div_ofReal_re]; simp only [sub_re, add_re, one_re, ofReal_re]
      exact div_pos (by linarith) hγ
    have hne : ∀ m : ℕ, (1 + (γ : ℂ) - s) / (γ : ℂ) ≠ -(m : ℂ) := fun m hm ↦ by
      have hrm := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hrm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ (1 + (γ : ℂ) - z) / (γ : ℂ)) s :=
      ((differentiableAt_const _).sub differentiableAt_id).div_const _
    exact ((Complex.differentiableAt_Gamma _ hne).comp s hlin).differentiableWithinAt
  have hg : DifferentiableOn ℂ
      (fun s : ℂ ↦ gFun α γ ((1 - s) / (γ : ℂ))) {s : ℂ | s.re < 1 + γ} := by
    have hlin : DifferentiableOn ℂ (fun z : ℂ ↦ (1 - z) / (γ : ℂ)) {s : ℂ | s.re < 1 + γ} :=
      ((differentiableOn_const _).sub differentiableOn_id).div_const _
    refine (differentiableOn_gFun hα0 hα1 hγ).comp hlin fun s hs ↦ ?_
    change s.re < 1 + γ at hs
    change -1 < ((1 - s) / (γ : ℂ)).re
    rw [Complex.div_ofReal_re, sub_re, one_re, lt_div_iff₀ hγ]
    linarith
  exact (hGamma.mul hg).congr fun s _ ↦ (alphaSunMellin_def α γ s).symm

/-- Complex analyticity of `alphaSunMellin α γ` on `{s : ℂ | s.re < 1 + γ}`. -/
theorem analyticOnNhd_alphaSunMellin {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    AnalyticOnNhd ℂ (alphaSunMellin α γ) {s : ℂ | s.re < 1 + γ} :=
  (differentiableOn_alphaSunMellin hα0 hα1 hγ).analyticOnNhd
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma cpow_ofReal_pos_conj {r : ℝ} (hr : 0 < r) (w : ℂ) :
    (r : ℂ) ^ (starRingEnd ℂ w) = starRingEnd ℂ ((r : ℂ) ^ w) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero hrC, Complex.cpow_def_of_ne_zero hrC, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hr.le, Complex.conj_ofReal]

private lemma ascPochhammer_eval_ofReal_conj (γ : ℝ) (l : ℕ) :
    starRingEnd ℂ ((ascPochhammer ℂ l).eval (γ : ℂ)) = (ascPochhammer ℂ l).eval (γ : ℂ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ascPochhammer_succ_eval, map_mul, ih, map_add, Complex.conj_ofReal, map_natCast]

private lemma hypergeomFactorC_conj {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {u : ℂ} (hu : 0 < u.re) :
    hypergeomFactorC α γ (starRingEnd ℂ u) = starRingEnd ℂ (hypergeomFactorC α γ u) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  have hne : ∀ (z : ℂ), 0 < z.re → ∀ l : ℕ, z * (γ : ℂ) + (l : ℂ) ≠ 0 := fun z hz l h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, natCast_re, zero_re] at hre
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have h1 := hasSum_hypergeomFactorC hα (hne (starRingEnd ℂ u) (by simpa using hu))
  have h2 := (hasSum_hypergeomFactorC hα (hne u hu)).map (starRingEnd ℂ).toAddMonoidHom
    Complex.continuous_conj
  refine h1.unique (h2.congr_fun fun l ↦ ?_)
  change _ = starRingEnd ℂ _
  simp only [map_mul, map_pow, map_div₀, map_add, map_natCast, Complex.conj_ofReal,
    ascPochhammer_eval_ofReal_conj]

private lemma gFun_conj {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {t : ℂ} (ht : -1 < t.re) :
    gFun α γ (starRingEnd ℂ t) = starRingEnd ℂ (gFun α γ t) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  rw [gFun_def, gFun_def, map_mul]
  have hpref : ((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * starRingEnd ℂ t) =
      starRingEnd ℂ (((1 - α : ℝ) : ℂ) ^ ((γ : ℂ) * t)) := by
    rw [← cpow_ofReal_pos_conj h1α, map_mul, Complex.conj_ofReal]
  have hprod : ∏' j : ℕ, (hypergeomFactorC α γ ((j + 1 : ℕ) + starRingEnd ℂ t) /
        (hypergeomFactor α γ (j + 1) : ℂ)) =
      starRingEnd ℂ (∏' j : ℕ, (hypergeomFactorC α γ ((j + 1 : ℕ) + t) /
        (hypergeomFactor α γ (j + 1) : ℂ))) := by
    have hL := (multipliable_gFun_ratio hα0 hα1 hγ (starRingEnd ℂ t)).hasProd.tendsto_prod_nat
    have hR := (Complex.continuous_conj.tendsto _).comp
      (multipliable_gFun_ratio hα0 hα1 hγ t).hasProd.tendsto_prod_nat
    refine tendsto_nhds_unique hL (hR.congr fun N ↦ ?_)
    simp only [Function.comp_apply, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj_re : 0 < (((j + 1 : ℕ) : ℂ) + t).re := by
      simp only [add_re, natCast_re]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [map_div₀, Complex.conj_ofReal, ← hypergeomFactorC_conj hα0 hα1 hγ hj_re, map_add,
      map_natCast]
  rw [hpref, hprod]

/-- Conjugate symmetry `H(conj s) = conj (H s)` on `Re(s) < 1 + γ`. -/
theorem alphaSunMellin_conj {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1 + γ) :
    alphaSunMellin α γ (starRingEnd ℂ s) = starRingEnd ℂ (alphaSunMellin α γ s) := by
  have ht_re : -1 < ((1 - s) / (γ : ℂ)).re := by
    rw [Complex.div_ofReal_re, sub_re, one_re, lt_div_iff₀ hγ]; linarith
  rw [alphaSunMellin_def, alphaSunMellin_def, map_mul, ← Complex.Gamma_conj,
    ← gFun_conj hα0 hα1 hγ ht_re]
  congr 2 <;> simp only [map_div₀, map_sub, map_add, map_one, Complex.conj_ofReal]

/-- Uniform vertical exponential decay of `alphaSunMellin α γ` on every compact vertical sub-strip
`σ₀ ≤ Re(s) ≤ σ₁ < 1 + γ`, for every decay rate `θ₀ < π / (2 * γ)`. -/
theorem exists_norm_alphaSunMellin_strip_exp_decay {α γ σ₀ σ₁ θ₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (hσ₁ : σ₁ < 1 + γ) (hθ₀ : θ₀ < Real.pi / (2 * γ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
      ‖alphaSunMellin α γ s‖ ≤ M * Real.exp (-θ₀ * |s.im|) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let p : ℝ := α / (1 - α)
  have hp : 0 ≤ p := div_nonneg hα0 h1α.le
  let a₀ : ℝ := (1 + γ - σ₁) / γ
  let a₁ : ℝ := (1 + γ - σ₀) / γ
  obtain ⟨K, hK_pos, hK⟩ := exists_norm_gFun_le_strip (σ₀ := (1 - σ₁) / γ) (σ₁ := (1 - σ₀) / γ)
    hα0 hα1 hγ (by rw [lt_div_iff₀ hγ]; linarith)
  obtain ⟨_, c₂, _, hc₂_pos, hc₂⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  let R : Set ℂ := Icc σ₀ σ₁ ×ℂ Icc (-γ) γ
  have hR_comp : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hR_sub : R ⊆ {s : ℂ | s.re < 1 + γ} := fun s hs ↦ hs.1.2.trans_lt hσ₁
  have hR_cont : ContinuousOn (fun s ↦ ‖alphaSunMellin α γ s‖) R :=
    ((differentiableOn_alphaSunMellin hα0 hα1 hγ).continuousOn.mono hR_sub).norm
  obtain ⟨M₁, hM₁⟩ := hR_comp.exists_bound_of_continuousOn hR_cont
  let M_low : ℝ := (max M₁ 1) * Real.exp (|θ₀| * γ)
  have hM_low_pos : 0 < M_low := by positivity
  let q : ℝ := max (a₁ - 1 / 2) 0 + p
  have hq_nn : 0 ≤ q := add_nonneg (le_max_right _ _) hp
  let N : ℕ := ⌈q⌉₊
  let δ : ℝ := Real.pi / 2 - θ₀ * γ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hlt : θ₀ * (2 * γ) < Real.pi := (lt_div_iff₀ (by positivity)).mp hθ₀
    linarith
  let M_hi : ℝ := c₂ * K * (2 : ℝ) ^ p * ((N.factorial : ℝ) / δ ^ N)
  have hM_hi_pos : 0 < M_hi := by
    dsimp only [M_hi]
    have hfac : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
    positivity
  refine ⟨max M_low M_hi, lt_max_of_lt_left hM_low_pos, fun s hs₀ hs₁ ↦ ?_⟩
  by_cases him : |s.im| ≤ γ
  · have hsR : s ∈ R := ⟨⟨hs₀, hs₁⟩, abs_le.mp him⟩
    have hbd1 : ‖alphaSunMellin α γ s‖ ≤ max M₁ 1 := by
      have h := hM₁ s hsR
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (|θ₀| * γ) * Real.exp (-θ₀ * |s.im|) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have h1 : θ₀ * |s.im| ≤ |θ₀| * |s.im| :=
        mul_le_mul_of_nonneg_right (le_abs_self θ₀) (abs_nonneg _)
      have h2 : |θ₀| * |s.im| ≤ |θ₀| * γ :=
        mul_le_mul_of_nonneg_left him (abs_nonneg _)
      linarith
    calc ‖alphaSunMellin α γ s‖
        ≤ max M₁ 1 * 1 := by linarith
      _ ≤ max M₁ 1 * (Real.exp (|θ₀| * γ) * Real.exp (-θ₀ * |s.im|)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = M_low * Real.exp (-θ₀ * |s.im|) := by dsimp only [M_low]; ring
      _ ≤ max M_low M_hi * Real.exp (-θ₀ * |s.im|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at him
    let a : ℝ := (1 + γ - s.re) / γ
    let b : ℝ := -s.im / γ
    have ha_mem : a ∈ Icc a₀ a₁ :=
      ⟨div_le_div_of_nonneg_right (by linarith) hγ.le,
       div_le_div_of_nonneg_right (by linarith) hγ.le⟩
    have hb_abs : |b| = |s.im| / γ := by
      dsimp only [b]; rw [abs_div, abs_neg, abs_of_pos hγ]
    have hb_ge : 1 ≤ |b| := by
      rw [hb_abs, one_le_div hγ]; exact him.le
    have hz_eq : (1 + (γ : ℂ) - s) / (γ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [a, Complex.div_ofReal_re, sub_re, add_re, one_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      · simp only [b, Complex.div_ofReal_im, sub_im, add_im, one_im, ofReal_im, add_zero, zero_sub,
          mul_im, I_re, mul_zero, I_im, mul_one, zero_add, ofReal_re]
    have hGam_bd : ‖Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ))‖ ≤
        c₂ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2) := by
      rw [hz_eq]; exact (hc₂ a ha_mem b hb_ge).2
    have hGam_pow : |b| ^ (a - 1 / 2) ≤ |b| ^ (max (a₁ - 1 / 2) 0) :=
      Real.rpow_le_rpow_of_exponent_le hb_ge ((sub_le_sub_right ha_mem.2 _).trans (le_max_left _ _))
    have ht_lo : (1 - σ₁) / γ ≤ ((1 - s) / (γ : ℂ)).re := by
      rw [Complex.div_ofReal_re, sub_re, one_re]
      exact div_le_div_of_nonneg_right (by linarith) hγ.le
    have ht_hi : ((1 - s) / (γ : ℂ)).re ≤ (1 - σ₀) / γ := by
      rw [Complex.div_ofReal_re, sub_re, one_re]
      exact div_le_div_of_nonneg_right (by linarith) hγ.le
    have ht_im : |((1 - s) / (γ : ℂ)).im| = |b| := by
      rw [Complex.div_ofReal_im, sub_im, one_im, zero_sub, abs_div, abs_neg, abs_of_pos hγ,
        ← hb_abs]
    have hg_bd : ‖gFun α γ ((1 - s) / (γ : ℂ))‖ ≤ K * (2 : ℝ) ^ p * |b| ^ p := by
      have hg0 := hK ((1 - s) / (γ : ℂ)) ht_lo ht_hi
      rw [ht_im] at hg0
      have h1b : (1 + |b|) ^ p ≤ (2 * |b|) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith) hp
      rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at h1b
      calc ‖gFun α γ ((1 - s) / (γ : ℂ))‖
          ≤ K * (1 + |b|) ^ p := hg0
        _ ≤ K * ((2 : ℝ) ^ p * |b| ^ p) := mul_le_mul_of_nonneg_left h1b hK_pos.le
        _ = K * (2 : ℝ) ^ p * |b| ^ p := by ring
    have hb_pos : 0 < |b| := lt_of_lt_of_le zero_lt_one hb_ge
    have hpoly_exp : |b| ^ q * Real.exp (-δ * |b|) ≤ (N.factorial : ℝ) / δ ^ N := by
      have hpow_le : |b| ^ q ≤ |b| ^ N := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hb_ge (Nat.le_ceil q)
      have hfac := Real.pow_div_factorial_le_exp (δ * |b|) (by positivity) N
      have hmul : |b| ^ N * Real.exp (-δ * |b|) ≤ (N.factorial : ℝ) / δ ^ N := by
        rw [show -δ * |b| = -(δ * |b|) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.exp_pos _) (pow_pos hδ_pos N)]
        have hfac' : (δ * |b|) ^ N ≤ Real.exp (δ * |b|) * (N.factorial : ℝ) :=
          (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))).mp hfac
        rw [mul_pow, mul_comm (δ ^ N)] at hfac'
        linarith
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le).trans hmul
    have hexp_split : Real.exp (-Real.pi * |b| / 2) =
        Real.exp (-δ * |b|) * Real.exp (-θ₀ * |s.im|) := by
      rw [← Real.exp_add]; congr 1
      have hs_im : |s.im| = |b| * γ := by rw [hb_abs, div_mul_cancel₀ _ hγ.ne']
      rw [hs_im]; dsimp only [δ]; ring
    rw [alphaSunMellin_def, norm_mul]
    calc ‖Complex.Gamma ((1 + (γ : ℂ) - s) / (γ : ℂ))‖ * ‖gFun α γ ((1 - s) / (γ : ℂ))‖
        ≤ (c₂ * |b| ^ (a - 1 / 2) * Real.exp (-Real.pi * |b| / 2)) *
            (K * (2 : ℝ) ^ p * |b| ^ p) :=
          mul_le_mul hGam_bd hg_bd (norm_nonneg _) (by positivity)
      _ ≤ (c₂ * |b| ^ (max (a₁ - 1 / 2) 0) * Real.exp (-Real.pi * |b| / 2)) *
            (K * (2 : ℝ) ^ p * |b| ^ p) := by gcongr
      _ = (c₂ * K * (2 : ℝ) ^ p) * (|b| ^ q * Real.exp (-δ * |b|)) *
            Real.exp (-θ₀ * |s.im|) := by
          rw [hexp_split, show |b| ^ q = |b| ^ (max (a₁ - 1 / 2) 0) * |b| ^ p from
            Real.rpow_add hb_pos _ _]; ring
      _ ≤ (c₂ * K * (2 : ℝ) ^ p) * ((N.factorial : ℝ) / δ ^ N) * Real.exp (-θ₀ * |s.im|) := by
          gcongr
      _ = M_hi * Real.exp (-θ₀ * |s.im|) := by dsimp only [M_hi]
      _ ≤ max M_low M_hi * Real.exp (-θ₀ * |s.im|) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma exists_norm_alphaSunMellin_strip_quarter_decay {α γ σ₀ σ₁ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) (hσ₁ : σ₁ < 1 + γ) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ →
      ‖alphaSunMellin α γ s‖ ≤ M * Real.exp (-(Real.pi / (4 * γ)) * |s.im|) :=
  exists_norm_alphaSunMellin_strip_exp_decay hα0 hα1 hγ hσ₁
    (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))

private lemma uniform_horiz_decay_alphaSunMellin {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) :
    ∀ σ₁ σ₂ : ℝ, σ₂ < 1 + γ → ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc σ₁ σ₂, ‖alphaSunMellin α γ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  intro σ₁ σ₂ hσ₂ ε hε
  have hθ₀_pos : 0 < Real.pi / (4 * γ) := by positivity
  obtain ⟨M, hM_pos, hM⟩ :=
    exists_norm_alphaSunMellin_strip_quarter_decay (σ₀ := σ₁) (σ₁ := σ₂) hα0 hα1 hγ hσ₂
  refine ⟨max 0 (Real.log (M / ε) / (Real.pi / (4 * γ))), fun t ht σ hσ ↦ ?_⟩
  have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hbd := hM ((σ : ℂ) + (t : ℂ) * Complex.I) (by rw [hre]; exact hσ.1) (by rw [hre]; exact hσ.2)
  rw [him] at hbd
  refine hbd.trans ?_
  have hle : Real.log (M / ε) ≤ (Real.pi / (4 * γ)) * |t| := by
    rw [mul_comm]; exact (div_le_iff₀ hθ₀_pos).mp ((le_max_right _ _).trans ht)
  rw [show -(Real.pi / (4 * γ)) * |t| = -((Real.pi / (4 * γ)) * |t|) by ring, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hexp : M / ε ≤ Real.exp ((Real.pi / (4 * γ)) * |t|) := by
    rw [← Real.exp_log (div_pos hM_pos hε)]; exact Real.exp_le_exp.mpr hle
  have hmul := (div_le_iff₀ hε).mp hexp
  linarith

/-- Vertical integrability of `alphaSunMellin α γ` on every line `Re(s) = σ < 1 + γ`. -/
theorem verticalIntegrable_alphaSunMellin {α γ σ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hσ : σ < 1 + γ) :
    Complex.VerticalIntegrable (alphaSunMellin α γ) σ := by
  have hθ₀_pos : 0 < Real.pi / (4 * γ) := by positivity
  obtain ⟨M, _, hM⟩ :=
    exists_norm_alphaSunMellin_strip_quarter_decay (σ₀ := σ) (σ₁ := σ) hα0 hα1 hγ hσ
  have hdom : Integrable (fun t : ℝ ↦ M * Real.exp (-(Real.pi / (4 * γ)) * |t|)) volume := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / (4 * γ)) * |t|)) volume := by
      have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-(Real.pi / (4 * γ)) * t)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (by linarith) 0
      have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp ((Real.pi / (4 * γ)) * t)) (Iic 0) volume :=
        integrableOn_exp_mul_Iic hθ₀_pos 0
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      refine ⟨hneg.congr_fun (fun t ht ↦ ?_) measurableSet_Iic,
        hpos.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi⟩
      · rw [abs_of_nonpos ht]; ring_nf
      · rw [abs_of_pos ht]
    exact h1.const_mul M
  have hcont : Continuous (fun t : ℝ ↦ alphaSunMellin α γ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have hline : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
    exact (differentiableOn_alphaSunMellin hα0 hα1 hγ).continuousOn.comp_continuous hline
      fun t ↦ by change ((σ : ℂ) + (t : ℂ) * Complex.I).re < 1 + γ; simpa using hσ
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  simpa using hM ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)

end AlphaSunMellin

/-! ### 2. The Mellin--Barnes Density $h(x; \alpha, \gamma)$ -/

section AlphaSunDensity

/-- Complex Mellin--Barnes contour integral representation of the $\alpha$-Sun density along the
vertical line `Re(t) = c` (`c < 1`). -/
noncomputable def alphaSunDensityC (α γ c x : ℝ) : ℂ :=
  ((γ : ℂ) / (2 * (Real.pi : ℂ) * (x : ℂ))) *
    ∫ y : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) *
      Complex.Gamma (1 - ((c : ℂ) + (y : ℂ) * Complex.I)) *
      gFun α γ (-((c : ℂ) + (y : ℂ) * Complex.I))

/-- Definitional unfolding of `alphaSunDensityC`. -/
theorem alphaSunDensityC_def (α γ c x : ℝ) :
    alphaSunDensityC α γ c x =
      ((γ : ℂ) / (2 * (Real.pi : ℂ) * (x : ℂ))) *
        ∫ y : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) *
          Complex.Gamma (1 - ((c : ℂ) + (y : ℂ) * Complex.I)) *
          gFun α γ (-((c : ℂ) + (y : ℂ) * Complex.I)) := by
  rfl

/-- Identification of the Mellin--Barnes integral `alphaSunDensityC α γ c x` with `mellinInv` at
the shifted abscissa `σ = 1 + γ * c` (`s = 1 + γ * t`). -/
theorem alphaSunDensityC_eq_mellinInv (α : ℝ) {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) (c : ℝ) :
    alphaSunDensityC α γ c x = mellinInv (1 + γ * c) (alphaSunMellin α γ) x := by
  have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  let f : ℝ → ℂ := fun u ↦
    (x : ℂ) ^ (-(((1 + γ * c : ℝ) : ℂ) + (u : ℂ) * Complex.I)) *
      alphaSunMellin α γ (((1 + γ * c : ℝ) : ℂ) + (u : ℂ) * Complex.I)
  have hcomp : ∫ y : ℝ, f (γ * y) = |γ⁻¹| • ∫ u : ℝ, f u :=
    Measure.integral_comp_mul_left f γ
  rw [abs_of_pos (inv_pos.mpr hγ), real_smul] at hcomp
  have hint : ∫ u : ℝ, f u = (γ : ℂ) * ∫ y : ℝ, f (γ * y) := by
    rw [hcomp, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hγ.ne', Complex.ofReal_one,
      one_mul]
  have hpt : ∀ y : ℝ, f (γ * y) =
      (x : ℂ)⁻¹ * ((x : ℂ) ^ (-((γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) *
        Complex.Gamma (1 - ((c : ℂ) + (y : ℂ) * Complex.I)) *
        gFun α γ (-((c : ℂ) + (y : ℂ) * Complex.I))) := by
    intro y
    dsimp only [f]
    have hs : ((1 + γ * c : ℝ) : ℂ) + ((γ * y : ℝ) : ℂ) * Complex.I =
        1 + (γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I) := by push_cast; ring
    have harg1 : (1 + (γ : ℂ) - (1 + (γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) / (γ : ℂ) =
        1 - ((c : ℂ) + (y : ℂ) * Complex.I) := by field_simp [hγC]; ring
    have harg2 : (1 - (1 + (γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) / (γ : ℂ) =
        -((c : ℂ) + (y : ℂ) * Complex.I) := by field_simp [hγC]; ring
    have hpow : (x : ℂ) ^ (-(1 + (γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) =
        (x : ℂ)⁻¹ * (x : ℂ) ^ (-((γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I))) := by
      rw [show -(1 + (γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) =
          (-1 : ℂ) + -((γ : ℂ) * ((c : ℂ) + (y : ℂ) * Complex.I)) by ring,
        Complex.cpow_add _ _ hxC, Complex.cpow_neg_one]
    rw [hs, hpow, alphaSunMellin_def, harg1, harg2]; ring
  rw [mellinInv, show (fun u : ℝ ↦ (x : ℂ) ^ (-(((1 + γ * c : ℝ) : ℂ) + (u : ℂ) * Complex.I)) •
      alphaSunMellin α γ (((1 + γ * c : ℝ) : ℂ) + (u : ℂ) * Complex.I)) = f from by
      ext u; simp only [f, smul_eq_mul],
    hint, integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, alphaSunDensityC_def,
    real_smul]
  push_cast; ring

/-- The real $\alpha$-Sun probability density $h(x; \alpha, \gamma)$ defined via the contour
`c = 0`. -/
noncomputable def alphaSunDensity (α γ x : ℝ) : ℝ :=
  (alphaSunDensityC α γ 0 x).re

/-- Definitional unfolding of `alphaSunDensity`. -/
theorem alphaSunDensity_def (α γ x : ℝ) :
    alphaSunDensity α γ x = (alphaSunDensityC α γ 0 x).re := by
  rfl

/-- Contour independence of `alphaSunDensityC α γ c x` for any `c₁, c₂ < 1`. -/
theorem alphaSunDensityC_contour_indep {α γ c₁ c₂ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hγ : 0 < γ) (hc₁ : c₁ < 1) (hc₂ : c₂ < 1) (hx : 0 < x) :
    alphaSunDensityC α γ c₁ x = alphaSunDensityC α γ c₂ x := by
  rw [alphaSunDensityC_eq_mellinInv α hγ hx c₁, alphaSunDensityC_eq_mellinInv α hγ hx c₂]
  let a : ℝ := min (1 + γ * c₁) (1 + γ * c₂) - 1
  let b : ℝ := 1 + γ
  have hσ₁ : 1 + γ * c₁ ∈ Ioo a b :=
    ⟨by dsimp only [a]; linarith [min_le_left (1 + γ * c₁) (1 + γ * c₂)],
     by dsimp only [b]; nlinarith⟩
  have hσ₂ : 1 + γ * c₂ ∈ Ioo a b :=
    ⟨by dsimp only [a]; linarith [min_le_right (1 + γ * c₁) (1 + γ * c₂)],
     by dsimp only [b]; nlinarith⟩
  refine mellinInv_eq_of_differentiableOn_strip hσ₁ hσ₂ hx
    ((differentiableOn_alphaSunMellin hα0 hα1 hγ).mono fun s hs ↦ hs.2)
    (verticalIntegrable_alphaSunMellin hα0 hα1 hγ hσ₁.2)
    (verticalIntegrable_alphaSunMellin hα0 hα1 hγ hσ₂.2)
    (uniform_horiz_decay_alphaSunMellin hα0 hα1 hγ _ _ (max_lt hσ₁.2 hσ₂.2))

private lemma integral_comp_neg_eq (f : ℝ → ℂ) : (∫ t : ℝ, f (-t)) = ∫ t : ℝ, f t := by
  have h := Measure.integral_comp_mul_left f (-1)
  simpa using h

/-- Real-valuedness of `alphaSunDensityC`: for `c < 1` and `x > 0`,
`alphaSunDensityC α γ c x = (alphaSunDensity α γ x : ℂ)`. -/
theorem alphaSunDensityC_eq_ofReal {α γ c x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hc : c < 1) (hx : 0 < x) :
    alphaSunDensityC α γ c x = (alphaSunDensity α γ x : ℂ) := by
  rw [alphaSunDensityC_contour_indep hα0 hα1 hγ hc zero_lt_one hx, alphaSunDensity_def]
  have hconj : starRingEnd ℂ (alphaSunDensityC α γ 0 x) = alphaSunDensityC α γ 0 x := by
    rw [alphaSunDensityC_eq_mellinInv α hγ hx 0, mul_zero, add_zero, mellinInv, real_smul, map_mul,
      Complex.conj_ofReal]
    congr 1
    simp only [Complex.ofReal_one]
    have hcomm : starRingEnd ℂ (∫ t : ℝ, (x : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)) •
          alphaSunMellin α γ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, starRingEnd ℂ ((x : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)) •
          alphaSunMellin α γ ((1 : ℂ) + (t : ℂ) * Complex.I)) :=
      (Complex.conjCLE.integral_comp_comm _).symm
    rw [hcomm, ← integral_comp_neg_eq]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, map_mul, ← cpow_ofReal_pos_conj hx]
    have harg : starRingEnd ℂ ((1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        (1 : ℂ) + (t : ℂ) * Complex.I := by
      simp [map_add, map_mul, Complex.conj_ofReal]
    have hre : ((1 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I).re < 1 + γ := by simp [hγ]
    rw [← alphaSunMellin_conj hα0 hα1 hγ hre, map_neg, harg]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-- Real analyticity of `alphaSunDensity α γ` on `(0, ∞)`. -/
theorem analyticOnNhd_alphaSunDensity {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    AnalyticOnNhd ℝ (alphaSunDensity α γ) (Ioi (0 : ℝ)) := by
  obtain ⟨M, _, hM⟩ :=
    exists_norm_alphaSunMellin_strip_quarter_decay (σ₀ := 1) (σ₁ := 1) hα0 hα1 hγ (by linarith)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ alphaSunMellin α γ ((1 : ℂ) + (t : ℂ) * Complex.I)) volume :=
    (verticalIntegrable_alphaSunMellin hα0 hα1 hγ (by linarith)).aestronglyMeasurable
  have hbd : ∀ t : ℝ, ‖alphaSunMellin α γ ((1 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      M * Real.exp (-(Real.pi / (4 * γ)) * |t|) := fun t ↦ by
    simpa using hM ((1 : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
  have hm := analyticOnNhd_real_mellinInv_of_exp_decay (c := 1) (by positivity) hmeas hbd
  intro x hx
  have hre : AnalyticAt ℝ (fun y : ℝ ↦ (mellinInv 1 (alphaSunMellin α γ) y).re) x :=
    (Complex.reCLM.analyticAt _).comp (hm x hx)
  refine hre.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ ?_)
  rw [alphaSunDensity_def, alphaSunDensityC_eq_mellinInv α hγ hy 0, mul_zero, add_zero]

/-- Continuity of `alphaSunDensity α γ` on `(0, ∞)`. -/
theorem continuousOn_alphaSunDensity {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    ContinuousOn (alphaSunDensity α γ) (Ioi (0 : ℝ)) :=
  (analyticOnNhd_alphaSunDensity hα0 hα1 hγ).continuousOn

/-- Forward Mellin transform of the $\alpha$-Sun density: for all `s : ℂ` with `s.re < 1 + γ`,
`HasMellin (fun x ↦ (alphaSunDensity α γ x : ℂ)) s (alphaSunMellin α γ s)`. -/
theorem hasMellin_alphaSunDensity {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1 + γ) :
    HasMellin (fun x : ℝ ↦ (alphaSunDensity α γ x : ℂ)) s (alphaSunMellin α γ s) := by
  let a : ℝ := min (s.re - 1) 0
  let b : ℝ := 1 + γ
  have hc : (1 : ℝ) ∈ Ioo a b :=
    ⟨(min_le_right _ _).trans_lt zero_lt_one, by dsimp only [b]; linarith⟩
  have hs_lo : a < s.re := (min_le_left _ _).trans_lt (by linarith)
  have hm : HasMellin (mellinInv 1 (alphaSunMellin α γ)) s (alphaSunMellin α γ s) :=
    hasMellin_mellinInv_of_strip hc hs_lo hs
      ((differentiableOn_alphaSunMellin hα0 hα1 hγ).mono fun z hz ↦ hz.2)
      (fun σ hσ ↦ verticalIntegrable_alphaSunMellin hα0 hα1 hγ hσ.2)
      (fun σ₁ σ₂ _ hσ₂ ↦ uniform_horiz_decay_alphaSunMellin hα0 hα1 hγ σ₁ σ₂ hσ₂)
  have heq : EqOn (mellinInv 1 (alphaSunMellin α γ)) (fun x : ℝ ↦ (alphaSunDensity α γ x : ℂ))
      (Ioi 0) := fun x hx ↦ by
    dsimp only
    rw [← alphaSunDensityC_eq_ofReal hα0 hα1 hγ zero_lt_one hx,
      alphaSunDensityC_eq_mellinInv α hγ hx 0, mul_zero, add_zero]
  refine ⟨?_, ?_⟩
  · refine hm.1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    dsimp only
    rw [heq hx]
  · rw [← hm.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by dsimp only; rw [heq hx]

/-- Mellin transform equality on `Re(s) < 1 + γ`:
`mellin (fun x ↦ (alphaSunDensity α γ x : ℂ)) s = alphaSunMellin α γ s`. -/
theorem mellin_alphaSunDensity {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1 + γ) :
    mellin (fun x : ℝ ↦ (alphaSunDensity α γ x : ℂ)) s = alphaSunMellin α γ s :=
  (hasMellin_alphaSunDensity hα0 hα1 hγ hs).2

/-- Probability normalization of the $\alpha$-Sun density: `∫ x in Ioi 0, alphaSunDensity α γ x = 1`
for `0 ≤ α < 1` and `0 < γ`. -/
theorem integral_Ioi_alphaSunDensity_eq_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), alphaSunDensity α γ x = 1 := by
  have hm := hasMellin_alphaSunDensity hα0 hα1 hγ (s := 1) (by simp [hγ])
  have hint_C : Integrable (fun t : ℝ ↦ (alphaSunDensity α γ t : ℂ)) (volume.restrict (Ioi 0)) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (alphaSunDensity α γ t : ℂ)) (Ioi 0) volume := by
      simpa [MellinConvergent, sub_self, Complex.cpow_zero, one_smul] using hm.1
    exact h1.integrable
  have hval : ∫ t in Ioi (0 : ℝ), (alphaSunDensity α γ t : ℂ) = 1 := by
    have h2 := hm.2
    rw [alphaSunMellin_one hα0 hα1 hγ, mellin] at h2
    simpa [sub_self, Complex.cpow_zero, one_smul] using h2
  have hre := congrArg Complex.re hval
  rw [show (∫ t in Ioi (0 : ℝ), (alphaSunDensity α γ t : ℂ)).re =
      ∫ t in Ioi (0 : ℝ), (alphaSunDensity α γ t : ℂ).re from
        (Complex.reCLM.integral_comp_comm hint_C).symm] at hre
  simpa using hre

/-- Fr\'echet specialization at `α = 0`:
`alphaSunDensity 0 γ x = γ * x ^ (-1 - γ) * Real.exp (-x ^ (-γ))` for `0 < x`. -/
theorem alphaSunDensity_alpha_zero (γ : ℝ) {x : ℝ} (hx : 0 < x) :
    alphaSunDensity 0 γ x = γ * x ^ (-1 - γ) * Real.exp (-x ^ (-γ)) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy_pos : 0 < x ^ (-γ) := Real.rpow_pos_of_pos hx (-γ)
  have hgam := Complex.integral_cpow_neg_mul_Gamma (σ := 1) zero_lt_one hy_pos
  have hneg : ∫ u : ℝ, ((x ^ (-γ) : ℝ) : ℂ) ^ (-((1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)) *
      Complex.Gamma ((1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.exp (-((x ^ (-γ) : ℝ) : ℂ)) := by
    rw [integral_comp_neg_eq (fun t : ℝ ↦
      ((x ^ (-γ) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I)) *
        Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I))]
    simpa [Complex.ofReal_exp] using hgam
  have hpow : ∀ u : ℝ, ((x ^ (-γ) : ℝ) : ℂ) ^ (-((1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)) =
      (x : ℂ) ^ (γ : ℂ) * (x : ℂ) ^ (-((γ : ℂ) * ((u : ℂ) * Complex.I))) := by
    intro u
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
      Complex.cpow_def_of_ne_zero hxC, Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add,
      ← Complex.ofReal_log hy_pos.le, ← Complex.ofReal_log hx.le, Real.log_rpow hx]
    congr 1; push_cast; ring
  have hcongr : ∫ u : ℝ, ((x ^ (-γ) : ℝ) : ℂ) ^ (-((1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I)) *
      Complex.Gamma ((1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) =
      (x : ℂ) ^ (γ : ℂ) * ∫ u : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((u : ℂ) * Complex.I))) *
        Complex.Gamma (1 - (u : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [hpow u, show (1 : ℂ) + ((-u : ℝ) : ℂ) * Complex.I = 1 - (u : ℂ) * Complex.I by
      push_cast; ring]
    ring
  rw [hcongr] at hneg
  have hmul : ∫ u : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((u : ℂ) * Complex.I))) *
      Complex.Gamma (1 - (u : ℂ) * Complex.I) =
      (x : ℂ) ^ (-(γ : ℂ)) * (2 * (Real.pi : ℂ) * Complex.exp (-((x ^ (-γ) : ℝ) : ℂ))) := by
    have hcancel : (x : ℂ) ^ (-(γ : ℂ)) * (x : ℂ) ^ (γ : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hxC, neg_add_cancel, Complex.cpow_zero]
    calc ∫ u : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((u : ℂ) * Complex.I))) *
            Complex.Gamma (1 - (u : ℂ) * Complex.I)
        = (x : ℂ) ^ (-(γ : ℂ)) * ((x : ℂ) ^ (γ : ℂ) *
            ∫ u : ℝ, (x : ℂ) ^ (-((γ : ℂ) * ((u : ℂ) * Complex.I))) *
              Complex.Gamma (1 - (u : ℂ) * Complex.I)) := by rw [← mul_assoc, hcancel, one_mul]
      _ = _ := by rw [hneg]
  have hC : alphaSunDensityC 0 γ 0 x =
      ((γ * x ^ (-1 - γ) * Real.exp (-x ^ (-γ)) : ℝ) : ℂ) := by
    rw [alphaSunDensityC_def]
    simp only [Complex.ofReal_zero, zero_add, gFun_alpha_zero, mul_one]
    rw [hmul]
    have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpowx : (x : ℂ)⁻¹ * (x : ℂ) ^ (-(γ : ℂ)) = ((x ^ (-1 - γ) : ℝ) : ℂ) := by
      rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hxC,
        show (-1 : ℂ) + -(γ : ℂ) = ((-1 - γ : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hx.le]
    push_cast
    rw [← hpowx]
    field_simp [hpiC, hxC]
  rw [alphaSunDensity_def, hC, Complex.ofReal_re]

end AlphaSunDensity

/-! ### 3. The Greenwood--Hooghiemstra Integral Equation -/

section GreenwoodHooghiemstra

/-- The Greenwood--Hooghiemstra integral operator
`(ghOp α γ f) x = (γ / x) * ∫ u in 0..x, f u / (x - α * u) ^ γ`. -/
noncomputable def ghOp (α γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (γ / x) * ∫ u in (0 : ℝ)..x, f u / (x - α * u) ^ γ

/-- Definitional unfolding of `ghOp`. -/
theorem ghOp_def (α γ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ghOp α γ f x = (γ / x) * ∫ u in (0 : ℝ)..x, f u / (x - α * u) ^ γ := by
  rfl

/-- The multiplicative convolution kernel `K(y) = 1_{y > 1} * γ * y⁻¹ * (1 - α / y) ^ (-γ)`
associated with `ghOp`. -/
noncomputable def ghKernel (α γ : ℝ) (y : ℝ) : ℂ :=
  if 1 < y then (γ : ℂ) * (y : ℂ)⁻¹ * (1 - (α : ℂ) / (y : ℂ)) ^ (-(γ : ℂ)) else 0

/-- Definitional unfolding of `ghKernel`. -/
theorem ghKernel_def (α γ : ℝ) (y : ℝ) :
    ghKernel α γ y =
      if 1 < y then (γ : ℂ) * (y : ℂ)⁻¹ * (1 - (α : ℂ) / (y : ℂ)) ^ (-(γ : ℂ)) else 0 := by
  rfl

/-- Multiplicative Mellin convolution representation of `ghOp`: for `0 ≤ α < 1`, `γ : ℝ`, `0 < x`,
`(ghOp α γ f x : ℂ) = x ^ (-γ) * mellinMulConv (ghKernel α γ) (fun t ↦ (f t : ℂ)) x`. -/
theorem ghOp_eq_mellinMulConv {α x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (γ : ℝ)
    (hx : 0 < x) (f : ℝ → ℝ) :
    (ghOp α γ f x : ℂ) =
      (x : ℂ) ^ (-(γ : ℂ)) * mellinMulConv (ghKernel α γ) (fun t ↦ (f t : ℂ)) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [ghOp_def, mellinMulConv_eq_integral, ← integral_const_mul, Complex.ofReal_mul,
    intervalIntegral.integral_of_le hx.le,
    show ((∫ u in Ioc (0 : ℝ) x, f u / (x - α * u) ^ γ : ℝ) : ℂ) =
        ∫ u in Ioc (0 : ℝ) x, ((f u / (x - α * u) ^ γ : ℝ) : ℂ) from
      (integral_ofReal (𝕜 := ℂ)).symm, ← integral_const_mul]
  let g : ℝ → ℂ := fun t ↦ ((γ / x : ℝ) : ℂ) * ((f t / (x - α * t) ^ γ : ℝ) : ℂ)
  have hind : EqOn (fun t : ℝ ↦ (x : ℂ) ^ (-(γ : ℂ)) * (t⁻¹ • (ghKernel α γ (x / t) * (f t : ℂ))))
      (Set.indicator (Ioo 0 x) g) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [ghKernel_def]
    by_cases htx : t < x
    · have h1xt : 1 < x / t := (one_lt_div ht).mpr htx
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1xt h,
        Set.indicator_of_mem (s := Ioo 0 x) ⟨ht, htx⟩ g]
      have hpos : 0 < x - α * t := by nlinarith
      have hratio_pos : 0 < (x - α * t) / x := div_pos hpos hx
      have h1sub : 1 - (α : ℂ) / ((x / t : ℝ) : ℂ) = (((x - α * t) / x : ℝ) : ℂ) := by
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
        push_cast; field_simp [hxC, htC]
      have hcpow : (((x - α * t) / x : ℝ) : ℂ) ^ (-(γ : ℂ)) =
          ((x ^ γ * ((x - α * t) ^ γ)⁻¹ : ℝ) : ℂ) := by
        rw [show -(γ : ℂ) = ((-γ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hratio_pos.le, Real.div_rpow hpos.le hx.le,
          Real.rpow_neg hpos.le, Real.rpow_neg hx.le, div_inv_eq_mul, mul_comm]
      have hcancel : (x : ℂ) ^ (-(γ : ℂ)) * ((x ^ γ : ℝ) : ℂ) = 1 := by
        rw [show -(γ : ℂ) = ((-γ : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, ← Real.rpow_add hx, neg_add_cancel,
          Real.rpow_zero, Complex.ofReal_one]
      dsimp only [g]
      rw [real_smul, h1sub, hcpow]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      calc (x : ℂ) ^ (-(γ : ℂ)) * ((t : ℂ)⁻¹ * ((γ : ℂ) * ((x : ℂ) / (t : ℂ))⁻¹ *
              ((x ^ γ : ℝ) * (((x - α * t) ^ γ : ℝ) : ℂ)⁻¹) * (f t : ℂ)))
          = ((x : ℂ) ^ (-(γ : ℂ)) * (x ^ γ : ℝ)) *
              (((t : ℂ)⁻¹ * ((x : ℂ) / (t : ℂ))⁻¹ * (γ : ℂ)) *
                ((f t : ℂ) * (((x - α * t) ^ γ : ℝ) : ℂ)⁻¹)) := by ring
        _ = (γ : ℂ) / (x : ℂ) * ((f t : ℂ) / (((x - α * t) ^ γ : ℝ) : ℂ)) := by
            rw [hcancel, one_mul]; field_simp [hxC, htC]
    · have hnot : ¬ (1 < x / t) := by rw [one_lt_div ht]; exact htx
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul, smul_zero, mul_zero,
        Set.indicator_of_notMem (s := Ioo 0 x) (fun h ↦ htx h.2) g]
  rw [setIntegral_congr_fun measurableSet_Ioi hind,
    MeasureTheory.setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma integrableOn_ghKernel_cpow {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1) :
    IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ghKernel α γ y) (Ioi 0) volume := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let B : ℝ := γ * (1 - α) ^ (-γ)
  have hdom : IntegrableOn (fun y : ℝ ↦ B * y ^ (s.re - 2)) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := s.re - 2) (by linarith) zero_lt_one).const_mul B
  have hcont : ContinuousOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ghKernel α γ y) (Ioi 1) := by
    refine ContinuousOn.congr (f := fun y : ℝ ↦
        (y : ℂ) ^ (s - 1) * ((γ : ℂ) * (y : ℂ)⁻¹ * (1 - (α : ℂ) / (y : ℂ)) ^ (-(γ : ℂ)))) ?_ ?_
    · refine (continuousOn_of_forall_continuousAt fun y hy ↦
          Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (lt_trans zero_lt_one hy).ne')).mul ?_
      refine (continuousOn_const.mul (ContinuousOn.inv₀ Complex.continuous_ofReal.continuousOn
        fun y hy ↦ Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one hy).ne')).mul ?_
      refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
      have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy
      have h1ay : 0 < 1 - α / y := by
        have hlt : α / y < 1 := (div_lt_one hy0).mpr (hα1.trans hy)
        linarith
      have hsub : ContinuousAt (fun t : ℝ ↦ (1 - (α : ℂ) / (t : ℂ))) y :=
        continuousAt_const.sub (continuousAt_const.div Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr hy0.ne'))
      have hslit : 1 - (α : ℂ) / (y : ℂ) ∈ Complex.slitPlane := by
        rw [show 1 - (α : ℂ) / (y : ℂ) = ((1 - α / y : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_mem_slitPlane.mpr h1ay
      exact (hsub.cpow continuousAt_const hslit)
    · intro y hy
      dsimp only
      have hy1 : 1 < y := hy
      rw [ghKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h, smul_eq_mul]
  have hint_Ioi1 :
      IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ghKernel α γ y) (Ioi 1) volume := by
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 < y := hy
    have hy0 : (0 : ℝ) < y := lt_trans zero_lt_one hy1
    have h1ay_ge : 1 - α ≤ 1 - α / y := by
      have : α / y ≤ α := div_le_self hα0 hy1.le
      linarith
    have h1ay_pos : 0 < 1 - α / y := lt_of_lt_of_le h1α h1ay_ge
    rw [ghKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h, smul_eq_mul, norm_mul, norm_mul,
      norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, one_re,
      Complex.norm_of_nonneg hγ.le, norm_inv, Complex.norm_of_nonneg hy0.le,
      show 1 - (α : ℂ) / (y : ℂ) = ((1 - α / y : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h1ay_pos, neg_re, ofReal_re]
    have hrpow_y : y ^ (s.re - 1) * y⁻¹ = y ^ (s.re - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hy0]; ring_nf
    have hpow_le : (1 - α / y) ^ (-γ) ≤ (1 - α) ^ (-γ) :=
      Real.rpow_le_rpow_of_nonpos h1α h1ay_ge (by linarith)
    calc y ^ (s.re - 1) * (γ * y⁻¹ * (1 - α / y) ^ (-γ))
        = γ * (1 - α / y) ^ (-γ) * (y ^ (s.re - 1) * y⁻¹) := by ring
      _ ≤ γ * (1 - α) ^ (-γ) * y ^ (s.re - 2) := by
          rw [hrpow_y]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hγ.le)
            (Real.rpow_nonneg hy0.le _)
  have hzero : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • ghKernel α γ y) (Ioc 0 1) volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1)).congr_fun (fun y hy ↦ ?_)
      measurableSet_Ioc
    rw [ghKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.2), smul_zero]
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, integrableOn_union]
  exact ⟨hzero, hint_Ioi1⟩

/-- Mellin convergence of `ghKernel α γ` on the half-plane `Re(s) < 1`. -/
theorem mellinConvergent_ghKernel {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1) :
    MellinConvergent (ghKernel α γ) s :=
  integrableOn_ghKernel_cpow hα0 hα1 hγ hs

/-- Exact Mellin transform of `ghKernel α γ` on `Re(s) < 1`:
`HasMellin (ghKernel α γ) s ((γ / (1 - s)) * sFactorC α γ (s + γ))`. -/
theorem hasMellin_ghKernel {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1) :
    HasMellin (ghKernel α γ) s (((γ : ℂ) / (1 - s)) * sFactorC α γ (s + (γ : ℂ))) := by
  have hα : |α| < 1 := abs_lt.mpr ⟨by linarith, hα1⟩
  refine ⟨mellinConvergent_ghKernel hα0 hα1 hγ hs, ?_⟩
  rw [mellin]
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have h0 : ∫ y in Ioc (0 : ℝ) 1, (y : ℂ) ^ (s - 1) • ghKernel α γ y = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    rw [ghKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hy.2), smul_zero]
  have hsplit : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) • ghKernel α γ y =
      ∫ y in Ioi (1 : ℝ), (y : ℂ) ^ (s - 1) • ghKernel α γ y := by
    have hint := integrableOn_ghKernel_cpow hα0 hα1 hγ hs
    rw [hunion] at hint ⊢
    rw [setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hint.mono_set subset_union_left) (hint.mono_set subset_union_right), h0, zero_add]
  rw [hsplit]
  let F : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (s - 1) • ghKernel α γ y
  have hsub : ∫ y in Ioi (1 : ℝ), F y =
      ∫ t in Ioo (0 : ℝ) 1, |(fun w : ℝ ↦ -(w ^ 2)⁻¹) t| • F t⁻¹ := by
    have hinv_img : (fun w : ℝ ↦ w⁻¹) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
      ext y; constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩; exact one_lt_inv₀ hw0 |>.mpr hw1
      · intro hy
        refine ⟨y⁻¹, ⟨inv_pos.mpr (lt_trans zero_lt_one hy), inv_lt_one_of_one_lt₀ hy⟩, inv_inv y⟩
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun w : ℝ ↦ w⁻¹) (-(t ^ 2)⁻¹) (Ioo 0 1) t :=
      fun t ht ↦ (hasDerivAt_inv ht.1.ne').hasDerivWithinAt
    have hinj : InjOn (fun w : ℝ ↦ w⁻¹) (Ioo (0 : ℝ) 1) := inv_injective.injOn
    rw [← hinv_img]
    exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj F
  have hpt : EqOn (fun t : ℝ ↦ |(fun w : ℝ ↦ -(w ^ 2)⁻¹) t| • F t⁻¹)
      (fun t : ℝ ↦ (γ : ℂ) * ((t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))))
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1t : 1 < t⁻¹ := (one_lt_inv₀ ht0).mpr ht.2
    dsimp only [F]
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht0)), ghKernel_def,
      ite_eq_left_iff.mpr fun h ↦ absurd h1t h, real_smul, smul_eq_mul]
    have hcpow_inv : ((t⁻¹ : ℝ) : ℂ) ^ (s - 1) = (t : ℂ) ^ (1 - s) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ht0).ne'),
        Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log (inv_pos.mpr ht0).le,
        ← Complex.ofReal_log ht0.le, Real.log_inv]
      congr 1; push_cast; ring
    have hpow_combine : (((t ^ 2)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (1 - s) * ((t⁻¹ : ℝ) : ℂ)⁻¹ =
        (t : ℂ) ^ (-s) := by
      have hsq : (((t ^ 2)⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)⁻¹ = (t : ℂ) ^ (-1 : ℂ) := by
        rw [Complex.cpow_neg_one]; push_cast; field_simp [htC]
      calc (((t ^ 2)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (1 - s) * ((t⁻¹ : ℝ) : ℂ)⁻¹
          = ((((t ^ 2)⁻¹ : ℝ) : ℂ) * ((t⁻¹ : ℝ) : ℂ)⁻¹) * (t : ℂ) ^ (1 - s) := by ring
        _ = (t : ℂ) ^ (-1 : ℂ) * (t : ℂ) ^ (1 - s) := by rw [hsq]
        _ = (t : ℂ) ^ (-s) := by rw [← Complex.cpow_add _ _ htC]; congr 1; ring
    rw [hcpow_inv]
    have hdiv_inv : (α : ℂ) / ((t⁻¹ : ℝ) : ℂ) = (α : ℂ) * (t : ℂ) := by
      rw [Complex.ofReal_inv, div_inv_eq_mul]
    rw [hdiv_inv]
    calc (((t ^ 2)⁻¹ : ℝ) : ℂ) * ((t : ℂ) ^ (1 - s) *
            ((γ : ℂ) * ((t⁻¹ : ℝ) : ℂ)⁻¹ * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))))
        = (γ : ℂ) * (((((t ^ 2)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (1 - s) * ((t⁻¹ : ℝ) : ℂ)⁻¹) *
            (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) := by ring
      _ = (γ : ℂ) * ((t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) := by
          rw [hpow_combine]
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, one_re, zero_re] at hre; linarith
  have hsF := sFactorC_eq_integral hα (γ := γ) (s := s + (γ : ℂ)) (by simpa using hs)
  rw [show 1 + (γ : ℂ) - (s + (γ : ℂ)) = 1 - s by ring,
    show (γ : ℂ) - (s + (γ : ℂ)) = -s by ring] at hsF
  have hint_eq : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ)) =
      (1 - s)⁻¹ * sFactorC α γ (s + (γ : ℂ)) := by
    rw [hsF, inv_mul_cancel_left₀ h1s_ne]
  calc ∫ y in Ioi (1 : ℝ), F y
      = ∫ t in Ioo (0 : ℝ) 1, |(fun w : ℝ ↦ -(w ^ 2)⁻¹) t| • F t⁻¹ := hsub
    _ = ∫ t in Ioo (0 : ℝ) 1,
          (γ : ℂ) * ((t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) :=
        setIntegral_congr_fun measurableSet_Ioo hpt
    _ = ∫ t in Ioc (0 : ℝ) 1,
          (γ : ℂ) * ((t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ))) :=
        setIntegral_congr_set Ioo_ae_eq_Ioc
    _ = (γ : ℂ) * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (-s) * (1 - (α : ℂ) * (t : ℂ)) ^ (-(γ : ℂ)) := by
        rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul]
    _ = ((γ : ℂ) / (1 - s)) * sFactorC α γ (s + (γ : ℂ)) := by
        rw [hint_eq]; ring

/-- Mellin transform of `ghOp α γ (alphaSunDensity α γ)` on `Re(s) < 1 + γ`:
`HasMellin (fun x ↦ (ghOp α γ (alphaSunDensity α γ) x : ℂ)) s (alphaSunMellin α γ s)`. -/
theorem hasMellin_ghOp {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    {s : ℂ} (hs : s.re < 1 + γ) :
    HasMellin (fun x : ℝ ↦ (ghOp α γ (alphaSunDensity α γ) x : ℂ)) s (alphaSunMellin α γ s) := by
  have hsγ_re : (s - (γ : ℂ)).re < 1 := by simp only [sub_re, ofReal_re]; linarith
  have hsγ_hi : (s - (γ : ℂ)).re < 1 + γ := by linarith
  have hK := hasMellin_ghKernel hα0 hα1 hγ hsγ_re
  have hh := hasMellin_alphaSunDensity hα0 hα1 hγ hsγ_hi
  have hconv := hasMellin_mellinMulConv hK.1 hh.1
  rw [hK.2, hh.2, show 1 - (s - (γ : ℂ)) = 1 + (γ : ℂ) - s by ring,
    show s - (γ : ℂ) + (γ : ℂ) = s by ring, ← alphaSunMellin_functional hα0 hα1 hγ hs] at hconv
  have hshift : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (ghOp α γ (alphaSunDensity α γ) x : ℂ))
      (fun x : ℝ ↦ (x : ℂ) ^ (s - (γ : ℂ) - 1) •
        mellinMulConv (ghKernel α γ) (fun t ↦ (alphaSunDensity α γ t : ℂ)) x) (Ioi 0) := by
    intro x hx
    dsimp only
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [ghOp_eq_mellinMulConv hα0 hα1 γ hx, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.cpow_add _ _ hxC, show s - 1 + -(γ : ℂ) = s - (γ : ℂ) - 1 by ring]
  refine ⟨?_, ?_⟩
  · exact hconv.1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ (hshift hx).symm)
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi hshift]
    exact hconv.2

private lemma exists_abs_alphaSunDensity_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → |alphaSunDensity α γ x| ≤ B := by
  let B : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖alphaSunMellin α γ ((0 : ℝ) + (t : ℂ) * Complex.I)‖
  refine ⟨B, mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _), fun x hx ↦ ?_⟩
  have hc : -γ⁻¹ < 1 := by
    have : 0 < γ⁻¹ := inv_pos.mpr hγ
    linarith
  have heq : (alphaSunDensity α γ x : ℂ) = mellinInv 0 (alphaSunMellin α γ) x := by
    rw [← alphaSunDensityC_eq_ofReal hα0 hα1 hγ hc hx,
      alphaSunDensityC_eq_mellinInv α hγ hx (-γ⁻¹),
      show 1 + γ * (-γ⁻¹) = 0 by field_simp [hγ.ne']; ring]
  have hbd := norm_mellinInv_le 0 (alphaSunMellin α γ) hx
  rw [← heq, Complex.norm_real, Real.norm_eq_abs, neg_zero, Real.rpow_zero, mul_one] at hbd
  simpa only [B, Complex.ofReal_zero] using hbd

/-- Continuity of `ghOp α γ (alphaSunDensity α γ)` on `(0, ∞)`. -/
theorem continuousOn_ghOp_alphaSunDensity {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ) :
    ContinuousOn (ghOp α γ (alphaSunDensity α γ)) (Ioi (0 : ℝ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  obtain ⟨B, hB_nn, hB⟩ := exists_abs_alphaSunDensity_le hα0 hα1 hγ
  have hrew : ∀ x : ℝ, 0 < x → ghOp α γ (alphaSunDensity α γ) x =
      γ * x ^ (-γ) * ∫ v in Ioc (0 : ℝ) 1, alphaSunDensity α γ (x * v) / (1 - α * v) ^ γ := by
    intro x hx
    rw [ghOp_def]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun u ↦ alphaSunDensity α γ u / (x - α * u) ^ γ) hx.ne'
    rw [mul_zero, mul_one] at hcomp
    have hint : ∫ u in (0 : ℝ)..x, alphaSunDensity α γ u / (x - α * u) ^ γ =
        x * ∫ v in (0 : ℝ)..1, alphaSunDensity α γ (x * v) / (x - α * (x * v)) ^ γ := by
      have h' := congrArg (x * ·) hcomp
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul] at h'
      exact h'.symm
    have hscale : ∫ v in (0 : ℝ)..1, alphaSunDensity α γ (x * v) / (x - α * (x * v)) ^ γ =
        x ^ (-γ) * ∫ v in (0 : ℝ)..1, alphaSunDensity α γ (x * v) / (1 - α * v) ^ γ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hv
      have h1av : 0 ≤ 1 - α * v := by nlinarith [hv.1, hv.2]
      rw [show x - α * (x * v) = x * (1 - α * v) by ring, Real.mul_rpow hx.le h1av,
        Real.rpow_neg hx.le]
      ring
    rw [hint, hscale, intervalIntegral.integral_of_le zero_le_one, ← mul_assoc, ← mul_assoc,
      div_mul_cancel₀ _ hx.ne']
  have hcont_int : ContinuousOn
      (fun x : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, alphaSunDensity α γ (x * v) / (1 - α * v) ^ γ)
      (Ioi (0 : ℝ)) := by
    intro x₀ hx₀
    have hopen : Ioi (0 : ℝ) ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds hx₀
    have hcont_at : ContinuousAt
        (fun x : ℝ ↦ ∫ v in Ioc (0 : ℝ) 1, alphaSunDensity α γ (x * v) / (1 - α * v) ^ γ) x₀ := by
      refine continuousAt_of_dominated (bound := fun _ : ℝ ↦ B / (1 - α) ^ γ) ?_ ?_ ?_ ?_
      · filter_upwards [hopen] with x hx
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        refine ((continuousOn_alphaSunDensity hα0 hα1 hγ).comp
          (continuous_const.mul continuous_id).continuousOn
            fun v (hv : v ∈ Ioc (0 : ℝ) 1) ↦ mul_pos hx hv.1).div ?_ ?_
        · exact (ContinuousOn.rpow_const (by fun_prop)) fun v (hv : v ∈ Ioc (0 : ℝ) 1) ↦
            Or.inl (by nlinarith [hv.1, hv.2] : 1 - α * v ≠ 0)
        · intro v hv
          exact (Real.rpow_pos_of_pos (by nlinarith [hv.1, hv.2]) _).ne'
      · filter_upwards [hopen] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have h1av_ge : 1 - α ≤ 1 - α * v := by nlinarith [hv.1, hv.2]
        have h1av_pos : 0 < 1 - α * v := lt_of_lt_of_le h1α h1av_ge
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos h1av_pos _)]
        exact div_le_div₀ hB_nn (hB (x * v) (mul_pos hx hv.1)) (Real.rpow_pos_of_pos h1α _)
          (Real.rpow_le_rpow h1α.le h1av_ge hγ.le)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        have hxv : ContinuousAt (fun x : ℝ ↦ alphaSunDensity α γ (x * v)) x₀ :=
          ContinuousAt.comp (g := alphaSunDensity α γ) (f := fun x : ℝ ↦ x * v)
            ((continuousOn_alphaSunDensity hα0 hα1 hγ).continuousAt
              (isOpen_Ioi.mem_nhds (mul_pos hx₀ hv.1)))
            (continuousAt_id.mul continuousAt_const)
        exact hxv.div_const _
    exact hcont_at.continuousWithinAt
  have hcont_pref : ContinuousOn (fun x : ℝ ↦ γ * x ^ (-γ)) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl hx.ne')
  exact (hcont_pref.mul hcont_int).congr fun x hx ↦ hrew x hx

/-- Operator fixed-point identity: `alphaSunDensity α γ x = ghOp α γ (alphaSunDensity α γ) x`
for all `0 ≤ α < 1`, `0 < γ`, and `0 < x`. -/
theorem alphaSunDensity_eq_ghOp {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hx : 0 < x) :
    alphaSunDensity α γ x = ghOp α γ (alphaSunDensity α γ) x := by
  have heqOn : EqOn (fun t : ℝ ↦ (alphaSunDensity α γ t : ℂ))
      (fun t : ℝ ↦ (ghOp α γ (alphaSunDensity α γ) t : ℂ)) (Ioi 0) :=
    eqOn_Ioi_of_mellin_vertical_eq (σ := 1)
      (hasMellin_alphaSunDensity hα0 hα1 hγ (s := 1) (by simp [hγ])).1
      (hasMellin_ghOp hα0 hα1 hγ (s := 1) (by simp [hγ])).1
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_alphaSunDensity hα0 hα1 hγ))
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_ghOp_alphaSunDensity hα0 hα1 hγ))
      fun y ↦ by
        simp only [Complex.ofReal_one]
        have hre : ((1 : ℂ) + (y : ℂ) * Complex.I).re < 1 + γ := by simp [hγ]
        rw [(hasMellin_alphaSunDensity hα0 hα1 hγ hre).2,
          (hasMellin_ghOp hα0 hα1 hγ hre).2]
  exact Complex.ofReal_injective (heqOn hx)

/-- Greenwood--Hooghiemstra integral equation: for `0 ≤ α < 1`, `0 < γ`, and `0 < x`,
`alphaSunDensity α γ x = (γ / x) * ∫ u in 0..x, alphaSunDensity α γ u / (x - α * u) ^ γ`. -/
theorem alphaSunDensity_eq_integral_eqn {α γ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γ)
    (hx : 0 < x) :
    alphaSunDensity α γ x =
      (γ / x) * ∫ u in (0 : ℝ)..x, alphaSunDensity α γ u / (x - α * u) ^ γ :=
  (alphaSunDensity_eq_ghOp hα0 hα1 hγ hx).trans (ghOp_def α γ (alphaSunDensity α γ) x)

end GreenwoodHooghiemstra

end Papers.arxiv_2306_10655
