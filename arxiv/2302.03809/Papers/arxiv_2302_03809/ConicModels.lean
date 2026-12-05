
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2302_03809.TrigConicModels

/-!
# Constant-Curvature Conic Models and Coordinate Comparison Bounds

This module formalizes Section 3.4 (Lemma 3.11, Proposition 3.12, Proposition 3.13) and the
analytic conic-box bijection of Section 6.3 (Lemma 6.8 and Definition 6.9) of Ralph Howard,
*"Shur type comparison theorems for affine curves with application to lattice point estimates"*,
`arXiv:2302.03809v1` (`affine_lattice.tex`, lines 887–961 and
1609–1637).

## Main Results

- `modelX`, `modelY`, `modelConicCurve`: the constant-curvature model coordinates
  $\overline{x}_k(s) = \si_k(s)$, $\overline{y}_k(s)$, and curve
  $\overline{c}_k(s) = (\overline{x}_k(s), \overline{y}_k(s))$
  (**Lemma 3.11**, `\label{lem:xbar,ybar}`), having affine unit speed, constant affine curvature
  $k$, and lying on the conic $x^2 + k y^2 - 2 y = 0$.
- `modelX_le_and_le_modelX`, `eq_const_and_eq_modelX_of_eq_left`,
  `eq_const_and_eq_modelX_of_eq_right`: **Proposition 3.12** (`\label{prop:x_bd}`), upper and
  lower bounds $\overline{x}_{k_1}(b - a) \le x(b) \le \overline{x}_{k_0}(b - a)$ with equality
  rigidity.
- `modelY_le_and_le_modelY`, `eq_const_and_eq_modelY_of_eq_left`,
  `eq_const_and_eq_modelY_of_eq_right`: **Proposition 3.13** (`\label{prop:y_bd}`), upper and
  lower bounds $\overline{y}_{k_1}(b - a) \le y(b) \le \overline{y}_{k_0}(b - a)$ with equality
  rigidity.
- `modelHomotheticArea`, `homeomorph_modelHomotheticArea`, `invModelHomotheticArea`:
  **Lemma 6.8** (`\label{lem:x_bar_y_bar_homo}`) and **Definition 6.9** (`\label{def:G_k}`), the
  homeomorphism $H_k(s) = \overline{x}_k(s)\overline{y}_k(s)$ between $I_k$ and $J_k$ and its
  inverse $G_k$.
-/

open Set Filter Topology

namespace Papers.arxiv_2302_03809

public section

section ModelConicCurves

/-- The first coordinate $\overline{x}_k(s) = \si_k(s)$ of the constant-curvature conic model
(**Lemma 3.11**, `\label{lem:xbar,ybar}`, line 895). -/
@[expose] noncomputable def modelX (k s : ℝ) : ℝ :=
  genSin k s

/-- The second coordinate $\overline{y}_k(s)$ of the constant-curvature conic model, equal to
$(1 - \co_k(s)) / k$ for $k \neq 0$ and $s^2 / 2$ for $k = 0$
(**Lemma 3.11**, `\label{lem:xbar,ybar}`, lines 896–899). -/
@[expose] noncomputable def modelY (k s : ℝ) : ℝ :=
  constThirdKernel k s 0

/-- The constant-curvature conic model curve
$\overline{c}_k(s) = (\overline{x}_k(s), \overline{y}_k(s))$ in $\mathbb{R}^2$
(**Lemma 3.11**, `\label{lem:xbar,ybar}`, line 901). -/
@[expose] noncomputable def modelConicCurve (k s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[modelX k s, modelY k s]

private lemma vec2_eq_smul_basis (x y : ℝ) :
    (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) =
      x • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        y • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp

@[simp] theorem modelX_zero (k : ℝ) : modelX k 0 = 0 := genSin_zero k

@[simp] theorem modelY_zero (k : ℝ) : modelY k 0 = 0 := by
  simp [modelY, constThirdKernel]

@[simp] theorem modelConicCurve_zero (k : ℝ) : modelConicCurve k 0 = 0 := by
  ext i; fin_cases i <;> simp [modelConicCurve]

@[simp] theorem modelX_zero_coeff (s : ℝ) : modelX 0 s = s := genSin_zero_coeff s

@[simp] theorem modelY_zero_coeff (s : ℝ) : modelY 0 s = s ^ 2 / 2 := by
  simp [modelY, constThirdKernel]

theorem modelX_neg (k s : ℝ) : modelX k (-s) = -modelX k s := genSin_neg k s

theorem modelY_neg (k s : ℝ) : modelY k (-s) = modelY k s := by
  unfold modelY constThirdKernel
  split_ifs <;> simp [genCos_neg]

theorem contDiff_modelX (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (modelX k) :=
  contDiff_genSin k n

theorem contDiff_modelY (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (modelY k) :=
  contDiff_constThirdKernel k n 0

theorem contDiff_modelConicCurve (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (modelConicCurve k) := by
  have hfun : modelConicCurve k = fun s ↦
      modelX k s • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) +
        modelY k s • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) :=
    funext fun s ↦ vec2_eq_smul_basis (modelX k s) (modelY k s)
  rw [hfun]
  exact ((contDiff_modelX k n).smul contDiff_const).add ((contDiff_modelY k n).smul contDiff_const)

theorem hasDerivAt_modelX (k s : ℝ) : HasDerivAt (modelX k) (genCos k s) s :=
  hasDerivAt_genSin k s

theorem deriv_modelX (k : ℝ) : deriv (modelX k) = genCos k :=
  funext fun s ↦ (hasDerivAt_modelX k s).deriv

theorem hasDerivAt_modelY (k s : ℝ) : HasDerivAt (modelY k) (modelX k s) s :=
  (hasDerivAt_constThirdKernel k s 0).congr_deriv (by simp [modelX])

theorem deriv_modelY (k : ℝ) : deriv (modelY k) = modelX k :=
  funext fun s ↦ (hasDerivAt_modelY k s).deriv

theorem iteratedDeriv_two_modelX (k s : ℝ) :
    iteratedDeriv 2 (modelX k) s = -k * modelX k s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_modelX]
  exact (hasDerivAt_genCos k s).deriv

theorem iteratedDeriv_three_modelX (k s : ℝ) :
    iteratedDeriv 3 (modelX k) s = -k * genCos k s := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (modelX k) = fun τ ↦ -k * modelX k τ from
      funext (iteratedDeriv_two_modelX k),
    deriv_const_mul_field, deriv_modelX]

theorem iteratedDeriv_two_modelY (k s : ℝ) :
    iteratedDeriv 2 (modelY k) s = genCos k s := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_modelY, deriv_modelX]

theorem iteratedDeriv_three_modelY (k s : ℝ) :
    iteratedDeriv 3 (modelY k) s = -k * modelX k s := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (modelY k) = genCos k from
      funext (iteratedDeriv_two_modelY k)]
  exact (hasDerivAt_genCos k s).deriv

/-- **Lemma 3.11 (`\label{lem:xbar,ybar}`, line 890):** $\overline{x}_k$ solves
$\overline{x}_k''' + k \overline{x}_k' = 0$ with $\overline{x}_k(0) = 0$, $\overline{x}_k'(0) = 1$,
and $\overline{x}_k''(0) = 0$. -/
theorem modelX_ivp (k : ℝ) :
    (∀ s : ℝ, iteratedDeriv 3 (modelX k) s + k * deriv (modelX k) s = 0) ∧
      modelX k 0 = 0 ∧ deriv (modelX k) 0 = 1 ∧ iteratedDeriv 2 (modelX k) 0 = 0 := by
  refine ⟨fun s ↦ ?_, modelX_zero k, ?_, ?_⟩
  · rw [iteratedDeriv_three_modelX, deriv_modelX]; ring
  · rw [deriv_modelX, genCos_zero]
  · rw [iteratedDeriv_two_modelX, modelX_zero, mul_zero]

/-- **Lemma 3.11 (`\label{lem:xbar,ybar}`, line 891):** $\overline{y}_k$ solves
$\overline{y}_k''' + k \overline{y}_k' = 0$ with $\overline{y}_k(0) = 0$, $\overline{y}_k'(0) = 0$,
and $\overline{y}_k''(0) = 1$. -/
theorem modelY_ivp (k : ℝ) :
    (∀ s : ℝ, iteratedDeriv 3 (modelY k) s + k * deriv (modelY k) s = 0) ∧
      modelY k 0 = 0 ∧ deriv (modelY k) 0 = 0 ∧ iteratedDeriv 2 (modelY k) 0 = 1 := by
  refine ⟨fun s ↦ ?_, modelY_zero k, ?_, ?_⟩
  · rw [iteratedDeriv_three_modelY, deriv_modelY]; ring
  · rw [deriv_modelY, modelX_zero]
  · rw [iteratedDeriv_two_modelY, genCos_zero]

theorem modelY_nonneg (k s : ℝ) : 0 ≤ modelY k s :=
  constThirdKernel_nonneg k s 0

private lemma sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  linarith

private lemma half_le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t / 2 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
  linarith

theorem modelY_pos_of_pos {k s : ℝ} (hs : 0 < s)
    (hk : k ≤ 0 ∨ s < 2 * Real.pi / Real.sqrt k) : 0 < modelY k s := by
  unfold modelY constThirdKernel genCos
  split_ifs with hk0 hkpos
  · positivity
  · have hk_pos : 0 < k := hkpos
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
    have hlt_2pi : Real.sqrt k * s < 2 * Real.pi := by
      rcases hk with hle | hlt
      · linarith
      · exact (lt_div_iff₀' hsqrt_pos).1 hlt
    refine div_pos (sub_pos.2 ?_) hk_pos
    by_contra hge
    push Not at hge
    have hcos_eq : Real.cos (Real.sqrt k * s) = 1 := by
      have hge' : 1 ≤ Real.cos (Real.sqrt k * s) := by simpa using hge
      exact le_antisymm (Real.cos_le_one _) hge'
    have hsin_sq : Real.sin (Real.sqrt k * s) ^ 2 = 0 := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt k * s)]
    have hsin_eq : Real.sin (Real.sqrt k * s) = 0 := sq_eq_zero_iff.1 hsin_sq
    have hhalf_pos : 0 < Real.sqrt k * s / 2 := by positivity
    have hhalf_lt : Real.sqrt k * s / 2 < Real.pi := by linarith
    have hsin_half : Real.sin (Real.sqrt k * s) =
        2 * Real.sin (Real.sqrt k * s / 2) * Real.cos (Real.sqrt k * s / 2) := by
      have h2 := Real.sin_two_mul (Real.sqrt k * s / 2)
      ring_nf at h2 ⊢; exact h2
    rw [hsin_eq] at hsin_half
    have hcos_half : Real.cos (Real.sqrt k * s / 2) = 0 := by
      have hprod := mul_eq_zero.1 hsin_half.symm
      rcases hprod with h1 | h2
      · exfalso
        have hsp := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
        linarith
      · exact h2
    have hcos_double : Real.cos (Real.sqrt k * s) =
        2 * Real.cos (Real.sqrt k * s / 2) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul (Real.sqrt k * s / 2)
      ring_nf at h2 ⊢; exact h2
    rw [hcos_half, hcos_eq] at hcos_double
    norm_num at hcos_double
  · have hk_neg : k < 0 := lt_of_le_of_ne (not_lt.1 hkpos) hk0
    have hsqrt_pos : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
    refine div_pos_of_neg_of_neg (sub_neg.2 ?_) hk_neg
    have hsq : Real.cosh (Real.sqrt (-k) * (s - 0)) ^ 2 -
        Real.sinh (Real.sqrt (-k) * (s - 0)) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    have hsinh_pos : 0 < Real.sinh (Real.sqrt (-k) * (s - 0)) :=
      sinh_pos_of_pos (mul_pos hsqrt_pos (by linarith))
    nlinarith [Real.cosh_pos (Real.sqrt (-k) * (s - 0))]

theorem deriv_modelConicCurve (k s : ℝ) :
    deriv (modelConicCurve k) s = !₂[genCos k s, modelX k s] := by
  have hfun : modelConicCurve k =
      (fun τ ↦ modelX k τ • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) +
        fun τ ↦ modelY k τ • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) :=
    funext fun τ ↦ vec2_eq_smul_basis (modelX k τ) (modelY k τ)
  have hd := ((hasDerivAt_modelX k s).smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    ((hasDerivAt_modelY k s).smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
  rw [hfun, hd.deriv, ← vec2_eq_smul_basis]

theorem iteratedDeriv_two_modelConicCurve (k s : ℝ) :
    iteratedDeriv 2 (modelConicCurve k) s = !₂[-k * modelX k s, genCos k s] := by
  have hd := ((hasDerivAt_genCos k s).smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    ((hasDerivAt_modelX k s).smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (modelConicCurve k) =
        (fun τ ↦ genCos k τ • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) +
          fun τ ↦ modelX k τ • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) from
      funext fun τ ↦ by rw [deriv_modelConicCurve, vec2_eq_smul_basis]; rfl,
    hd.deriv, ← vec2_eq_smul_basis]
  rfl

theorem iteratedDeriv_three_modelConicCurve (k s : ℝ) :
    iteratedDeriv 3 (modelConicCurve k) s = -k • deriv (modelConicCurve k) s := by
  have hd1 : HasDerivAt (fun τ ↦ -k * modelX k τ) (-k * genCos k s) s :=
    ((hasDerivAt_modelX k s).const_mul (-k)).congr_deriv (by ring)
  have hd := (hd1.smul_const (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).add
    ((hasDerivAt_genCos k s).smul_const (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)))
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 (modelConicCurve k) =
        (fun τ ↦ (-k * modelX k τ) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))) +
          fun τ ↦ genCos k τ • (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) from
      funext fun τ ↦ by rw [iteratedDeriv_two_modelConicCurve, vec2_eq_smul_basis]; rfl,
    hd.deriv, deriv_modelConicCurve]
  ext i; fin_cases i <;> simp [modelX]

/-- **Lemma 3.11 (`\label{lem:xbar,ybar}`, lines 901–902):** $\overline{c}_k$ has affine unit
speed on every set $I \subseteq \mathbb{R}$ with unique derivatives. -/
theorem isAffineUnitSpeedOn_modelConicCurve (k : ℝ) {I : Set ℝ} (hud : UniqueDiffOn ℝ I) :
    IsAffineUnitSpeedOn (modelConicCurve k) I := by
  rw [isAffineUnitSpeedOn_iff]
  refine ⟨(contDiff_modelConicCurve k 2).contDiffOn, fun s hs ↦ ?_⟩
  rw [affineWronskianOn_apply,
    ((contDiff_modelConicCurve k 1).differentiable one_ne_zero
      s).hasDerivAt.hasDerivWithinAt.derivWithin (hud s hs),
    iteratedDerivWithin_eq_iteratedDeriv hud (contDiff_modelConicCurve k 2).contDiffAt hs,
    deriv_modelConicCurve, iteratedDeriv_two_modelConicCurve, Affine.planarDetForm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpy := genCos_sq_add_mul_genSin_sq k s
  dsimp only [modelX]
  linarith

/-- **Lemma 3.11 (`\label{lem:xbar,ybar}`, lines 901–902):** $\overline{c}_k$ has constant affine
curvature $k$ on every set $I \subseteq \mathbb{R}$ with unique derivatives. -/
theorem affineCurvatureOn_modelConicCurve (k : ℝ) {I : Set ℝ} (hud : UniqueDiffOn ℝ I)
    {s : ℝ} (hs : s ∈ I) :
    affineCurvatureOn (modelConicCurve k) I s = k := by
  rw [affineCurvatureOn_def]
  dsimp only
  rw [iteratedDerivWithin_eq_iteratedDeriv hud (contDiff_modelConicCurve k 2).contDiffAt hs,
    iteratedDerivWithin_eq_iteratedDeriv hud (contDiff_modelConicCurve k 3).contDiffAt hs,
    iteratedDeriv_two_modelConicCurve, iteratedDeriv_three_modelConicCurve,
    deriv_modelConicCurve, Affine.planarDetForm_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hpy := genCos_sq_add_mul_genSin_sq k s
  dsimp only [modelX]
  have h1 : -k * genSin k s * (-k * genSin k s) - genCos k s * (-k * genCos k s) =
      k * (genCos k s ^ 2 + k * genSin k s ^ 2) := by ring
  rw [h1, hpy, mul_one]

/-- **Lemma 3.11 (`\label{lem:xbar,ybar}`, lines 902–906):** for every $k, s \in \mathbb{R}$,
$\overline{c}_k(s) = (\overline{x}_k(s), \overline{y}_k(s))$ lies on the conic
$x^2 + k y^2 - 2 y = 0$. -/
theorem modelConicCurve_mem_conic (k s : ℝ) :
    modelX k s ^ 2 + k * modelY k s ^ 2 - 2 * modelY k s = 0 := by
  unfold modelX modelY constThirdKernel
  split_ifs with hk0
  · subst hk0
    rw [genSin_zero_coeff]
    ring
  · have hpy := genCos_sq_add_mul_genSin_sq k s
    simp only [sub_zero]
    field_simp [hk0]
    nlinarith

end ModelConicCurves

section CoordinateComparisonBounds

private lemma ae_derivWithin_pos_of_Ico {a b : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ s ∈ Ico a b, 0 < derivWithin f (Icc a b) s) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin 1 f (Icc a b) s := by
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ≠ b :=
    MeasureTheory.ae_iff.2 (by simp [ne_eq])
  filter_upwards [hae] with s hne_b hs_cc
  rw [iteratedDerivWithin_one]
  exact hf_pos s ⟨hs_cc.1, lt_of_le_of_ne hs_cc.2 hne_b⟩

private lemma ae_derivWithin_pos_of_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ s ∈ Ioo a b, 0 < derivWithin f (Icc a b) s) :
    ∀ᵐ s ∂(MeasureTheory.volume.restrict (Icc a b)),
      0 < iteratedDerivWithin 1 f (Icc a b) s := by
  have hdiff : (Icc a b \ Ioo a b) ⊆ ({a, b} : Set ℝ) := by
    rintro s ⟨hs_cc, hs_oo⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hs_oo
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases hs_oo with h1 | h2
    · exact Or.inl (le_antisymm h1 hs_cc.1)
    · exact Or.inr (le_antisymm hs_cc.2 h2)
  have hnull : MeasureTheory.volume (Icc a b \ Ioo a b) = 0 :=
    MeasureTheory.measure_mono_null hdiff ((Set.toFinite ({a, b} : Set ℝ)).measure_zero _)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∉ Icc a b \ Ioo a b :=
    MeasureTheory.ae_iff.2 (by
      have heq : {s | ¬s ∉ Icc a b \ Ioo a b} = Icc a b \ Ioo a b := by ext s; exact not_not
      rw [heq]; exact hnull)
  filter_upwards [hae] with s hs_not hs_cc
  by_cases hs_oo : s ∈ Ioo a b
  · rw [iteratedDerivWithin_one]; exact hf_pos s hs_oo
  · exact absurd ⟨hs_cc, hs_oo⟩ hs_not

private lemma modelX_shift_props {a b : ℝ} (hab : a < b) (k : ℝ) :
    ContDiffOn ℝ 3 (fun s ↦ modelX k (s - a)) (Icc a b) ∧
    (∀ s ∈ Icc a b, iteratedDerivWithin 3 (fun τ ↦ modelX k (τ - a)) (Icc a b) s +
      k * iteratedDerivWithin 1 (fun τ ↦ modelX k (τ - a)) (Icc a b) s = 0) ∧
    (fun s ↦ modelX k (s - a)) a = 0 ∧
    iteratedDerivWithin 1 (fun τ ↦ modelX k (τ - a)) (Icc a b) a = 1 ∧
    iteratedDerivWithin 2 (fun τ ↦ modelX k (τ - a)) (Icc a b) a = 0 := by
  have hud := uniqueDiffOn_Icc hab
  let xBar : ℝ → ℝ := fun s ↦ modelX k (s - a)
  have hxBar_glob : ContDiff ℝ 3 xBar :=
    (contDiff_modelX k 3).comp (contDiff_id.sub contDiff_const)
  have hxBar_d1 (s : ℝ) : HasDerivAt xBar (genCos k (s - a)) s := by
    have hd := (hasDerivAt_modelX k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)
    exact hd.congr_deriv (by ring)
  have hxBar_d2 (s : ℝ) :
      HasDerivAt (fun τ ↦ genCos k (τ - a)) (-k * genSin k (s - a)) s := by
    have hd := (hasDerivAt_genCos k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)
    exact hd.congr_deriv (by ring)
  have hxBar_d3 (s : ℝ) :
      HasDerivAt (fun τ ↦ -k * genSin k (τ - a)) (-k * genCos k (s - a)) s := by
    have hd :=
      ((hasDerivAt_genSin k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)).const_mul (-k)
    exact hd.congr_deriv (by ring)
  refine ⟨hxBar_glob.contDiffOn, fun s hs ↦ ?_, by simp, ?_, ?_⟩
  · have h1 : iteratedDerivWithin 1 xBar (Icc a b) s = genCos k (s - a) := by
      rw [iteratedDerivWithin_one]
      exact (hxBar_d1 s).hasDerivWithinAt.derivWithin (hud s hs)
    have h3 : iteratedDerivWithin 3 xBar (Icc a b) s = -k * genCos k (s - a) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hxBar_glob.contDiffAt hs,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv xBar = fun τ ↦ genCos k (τ - a) from funext fun τ ↦ (hxBar_d1 τ).deriv,
        show deriv (fun τ ↦ genCos k (τ - a)) = fun τ ↦ -k * genSin k (τ - a) from
          funext fun τ ↦ (hxBar_d2 τ).deriv,
        (hxBar_d3 s).deriv]
    rw [h1, h3]; ring
  · rw [iteratedDerivWithin_one,
      (hxBar_d1 a).hasDerivWithinAt.derivWithin (hud a (left_mem_Icc.2 hab.le))]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hxBar_glob.of_le (by norm_num)).contDiffAt
        (left_mem_Icc.2 hab.le),
      iteratedDeriv_succ, iteratedDeriv_one,
      show deriv xBar = fun τ ↦ genCos k (τ - a) from funext fun τ ↦ (hxBar_d1 τ).deriv,
      (hxBar_d2 a).deriv]
    simp

private lemma modelY_shift_props {a b : ℝ} (hab : a < b) (k : ℝ) :
    ContDiffOn ℝ 3 (fun s ↦ modelY k (s - a)) (Icc a b) ∧
    (∀ s ∈ Icc a b, iteratedDerivWithin 3 (fun τ ↦ modelY k (τ - a)) (Icc a b) s +
      k * iteratedDerivWithin 1 (fun τ ↦ modelY k (τ - a)) (Icc a b) s = 0) ∧
    (fun s ↦ modelY k (s - a)) a = 0 ∧
    iteratedDerivWithin 1 (fun τ ↦ modelY k (τ - a)) (Icc a b) a = 0 ∧
    iteratedDerivWithin 2 (fun τ ↦ modelY k (τ - a)) (Icc a b) a = 1 := by
  have hud := uniqueDiffOn_Icc hab
  let yBar : ℝ → ℝ := fun s ↦ modelY k (s - a)
  have hyBar_glob : ContDiff ℝ 3 yBar :=
    (contDiff_modelY k 3).comp (contDiff_id.sub contDiff_const)
  have hyBar_d1 (s : ℝ) : HasDerivAt yBar (genSin k (s - a)) s := by
    have hd := (hasDerivAt_modelY k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)
    exact hd.congr_deriv (by simp [modelX])
  have hyBar_d2 (s : ℝ) : HasDerivAt (fun τ ↦ genSin k (τ - a)) (genCos k (s - a)) s := by
    have hd := (hasDerivAt_genSin k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)
    exact hd.congr_deriv (by ring)
  have hyBar_d3 (s : ℝ) : HasDerivAt (fun τ ↦ genCos k (τ - a)) (-k * genSin k (s - a)) s := by
    have hd := (hasDerivAt_genCos k (s - a)).comp s ((hasDerivAt_id' s).sub_const a)
    exact hd.congr_deriv (by ring)
  refine ⟨hyBar_glob.contDiffOn, fun s hs ↦ ?_, by simp, ?_, ?_⟩
  · have h1 : iteratedDerivWithin 1 yBar (Icc a b) s = genSin k (s - a) := by
      rw [iteratedDerivWithin_one]
      exact (hyBar_d1 s).hasDerivWithinAt.derivWithin (hud s hs)
    have h3 : iteratedDerivWithin 3 yBar (Icc a b) s = -k * genSin k (s - a) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hyBar_glob.contDiffAt hs,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        show deriv yBar = fun τ ↦ genSin k (τ - a) from funext fun τ ↦ (hyBar_d1 τ).deriv,
        show deriv (fun τ ↦ genSin k (τ - a)) = fun τ ↦ genCos k (τ - a) from
          funext fun τ ↦ (hyBar_d2 τ).deriv,
        (hyBar_d3 s).deriv]
    rw [h1, h3]; ring
  · rw [iteratedDerivWithin_one,
      (hyBar_d1 a).hasDerivWithinAt.derivWithin (hud a (left_mem_Icc.2 hab.le))]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hud (hyBar_glob.of_le (by norm_num)).contDiffAt
        (left_mem_Icc.2 hab.le),
      iteratedDeriv_succ, iteratedDeriv_one,
      show deriv yBar = fun τ ↦ genSin k (τ - a) from funext fun τ ↦ (hyBar_d1 τ).deriv,
      (hyBar_d2 a).deriv]
    simp

private lemma derivWithin_pos_of_x_ivp {a b k₁ : ℝ} (hab : a < b) {κ x : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hx : ContDiffOn ℝ 3 x (Icc a b))
    (hx_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 x (Icc a b) s + κ s * iteratedDerivWithin 1 x (Icc a b) s = 0)
    (hx'a : derivWithin x (Icc a b) a = 1)
    (hx''a : iteratedDerivWithin 2 x (Icc a b) a = 0)
    (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (b - a))) ^ 2) :
    ∀ s ∈ Ico a b, 0 < derivWithin x (Icc a b) s := by
  have hud := uniqueDiffOn_Icc hab
  let u : ℝ → ℝ := derivWithin x (Icc a b)
  have hu_cd : ContDiffOn ℝ 2 u (Icc a b) := hx.derivWithin hud (by decide)
  have hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0 := by
    intro s hs
    have h2 : iteratedDerivWithin 2 u (Icc a b) s = iteratedDerivWithin 3 x (Icc a b) s := by
      dsimp only [u]; rw [← iteratedDerivWithin_succ']
    have h1 : u s = iteratedDerivWithin 1 x (Icc a b) s := by simp [u, iteratedDerivWithin_one]
    rw [h2, h1]; exact hx_ode s hs
  have hu'a : derivWithin u (Icc a b) a = 0 := by
    have h1 : derivWithin u (Icc a b) a = iteratedDerivWithin 2 x (Icc a b) a := by
      dsimp only [u]; rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
    rw [h1, hx''a]
  exact sturm_pos_of_deriv_zero_of_init_pos hab hκ_cont hu_cd hu_ode hκ_le₁
    (by simp [hx'a]) hu'a hk₁

private lemma derivWithin_pos_of_y_ivp {a b k₁ : ℝ} (hab : a < b) {κ y : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hy : ContDiffOn ℝ 3 y (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 y (Icc a b) s + κ s * iteratedDerivWithin 1 y (Icc a b) s = 0)
    (hy'a : derivWithin y (Icc a b) a = 0)
    (hy''a : iteratedDerivWithin 2 y (Icc a b) a = 1)
    (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (b - a)) ^ 2) :
    ∀ s ∈ Ioo a b, 0 < derivWithin y (Icc a b) s := by
  have hud := uniqueDiffOn_Icc hab
  let u : ℝ → ℝ := derivWithin y (Icc a b)
  have hu_cd : ContDiffOn ℝ 2 u (Icc a b) := hy.derivWithin hud (by decide)
  have hu_ode : ∀ s ∈ Icc a b, iteratedDerivWithin 2 u (Icc a b) s + κ s * u s = 0 := by
    intro s hs
    have h2 : iteratedDerivWithin 2 u (Icc a b) s = iteratedDerivWithin 3 y (Icc a b) s := by
      dsimp only [u]; rw [← iteratedDerivWithin_succ']
    have h1 : u s = iteratedDerivWithin 1 y (Icc a b) s := by simp [u, iteratedDerivWithin_one]
    rw [h2, h1]; exact hy_ode s hs
  have hu'a : 0 < derivWithin u (Icc a b) a := by
    have h1 : derivWithin u (Icc a b) a = iteratedDerivWithin 2 y (Icc a b) a := by
      dsimp only [u]; rw [← iteratedDerivWithin_one, ← iteratedDerivWithin_succ']
    rw [h1, hy''a]; exact zero_lt_one
  exact sturm_pos_of_init_zero_of_deriv_pos hab hκ_cont hu_cd hu_ode hκ_le₁
    (by simp [hy'a]) hu'a hk₁

/-- **Proposition 3.12 (`\label{prop:x_bd}`, lines 914–926):** if $\varkappa$ is continuous on
$[a, b]$ ($a < b$), $x \in C^3([a, b])$ satisfies $x''' + \varkappa x' = 0$ with $x(a) = 0$,
$x'(a) = 1$, $x''(a) = 0$, $k_0 \le \varkappa \le k_1$ on $[a, b]$, and
$k_1 \le 0$ or $k_1 \le (\pi / (2(b - a)))^2$, then
$\overline{x}_{k_1}(b - a) \le x(b) \le \overline{x}_{k_0}(b - a)$. -/
theorem modelX_le_and_le_modelX {a b k₀ k₁ : ℝ} (hab : a < b) {κ x : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hx : ContDiffOn ℝ 3 x (Icc a b))
    (hx_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 x (Icc a b) s + κ s * iteratedDerivWithin 1 x (Icc a b) s = 0)
    (hxa : x a = 0) (hx'a : derivWithin x (Icc a b) a = 1)
    (hx''a : iteratedDerivWithin 2 x (Icc a b) a = 0)
    (hk₀_le : ∀ s ∈ Icc a b, k₀ ≤ κ s) (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (b - a))) ^ 2) :
    modelX k₁ (b - a) ≤ x b ∧ x b ≤ modelX k₀ (b - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ico
    (derivWithin_pos_of_x_ivp hab hκ_cont hx hx_ode hx'a hx''a hκ_le₁ hk₁)
  obtain ⟨hcd₁, hode₁, h0₁, h1₁, h2₁⟩ := modelX_shift_props hab k₁
  obtain ⟨hcd₀, hode₀, h0₀, h1₀, h2₀⟩ := modelX_shift_props hab k₀
  refine ⟨?_, ?_⟩
  · exact comparison_ge_of_le_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont continuousOn_const continuousOn_const hx hcd₁ hx_ode hode₁
      (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
        hxa, hx'a, hx''a, h1₁, h2₁])
      (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₁)
      hae_pos hκ_le₁ b (right_mem_Icc.2 hab.le)
  · exact comparison_le_of_ge_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont continuousOn_const continuousOn_const hx hcd₀ hx_ode hode₀
      (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
        hxa, hx'a, hx''a, h1₀, h2₀])
      (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₀)
      hae_pos hk₀_le b (right_mem_Icc.2 hab.le)

/-- **Proposition 3.12 equality rigidity (`\label{prop:x_bd}`, lines 927–930):** if equality holds
in the lower bound $x(b) = \overline{x}_{k_1}(b - a)$, then $\varkappa \equiv k_1$ and
$x(s) = \overline{x}_{k_1}(s - a)$ on $[a, b]$. -/
theorem eq_const_and_eq_modelX_of_eq_left {a b k₁ : ℝ} (hab : a < b) {κ x : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hx : ContDiffOn ℝ 3 x (Icc a b))
    (hx_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 x (Icc a b) s + κ s * iteratedDerivWithin 1 x (Icc a b) s = 0)
    (hxa : x a = 0) (hx'a : derivWithin x (Icc a b) a = 1)
    (hx''a : iteratedDerivWithin 2 x (Icc a b) a = 0)
    (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (b - a))) ^ 2)
    (heq : x b = modelX k₁ (b - a)) :
    ∀ s ∈ Icc a b, κ s = k₁ ∧ x s = modelX k₁ (s - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ico
    (derivWithin_pos_of_x_ivp hab hκ_cont hx hx_ode hx'a hx''a hκ_le₁ hk₁)
  obtain ⟨hcd₁, hode₁, h0₁, h1₁, h2₁⟩ := modelX_shift_props hab k₁
  exact comparison_eq_of_le_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
    hκ_cont continuousOn_const continuousOn_const hx hcd₁ hx_ode hode₁
    (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
      hxa, hx'a, hx''a, h1₁, h2₁])
    (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₁)
    hae_pos hκ_le₁ heq

/-- **Proposition 3.12 equality rigidity (`\label{prop:x_bd}`, lines 928–930):** if equality holds
in the upper bound $x(b) = \overline{x}_{k_0}(b - a)$, then $\varkappa \equiv k_0$ and
$x(s) = \overline{x}_{k_0}(s - a)$ on $[a, b]$. -/
theorem eq_const_and_eq_modelX_of_eq_right {a b k₀ k₁ : ℝ} (hab : a < b) {κ x : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hx : ContDiffOn ℝ 3 x (Icc a b))
    (hx_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 x (Icc a b) s + κ s * iteratedDerivWithin 1 x (Icc a b) s = 0)
    (hxa : x a = 0) (hx'a : derivWithin x (Icc a b) a = 1)
    (hx''a : iteratedDerivWithin 2 x (Icc a b) a = 0)
    (hk₀_le : ∀ s ∈ Icc a b, k₀ ≤ κ s) (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (b - a))) ^ 2)
    (heq : x b = modelX k₀ (b - a)) :
    ∀ s ∈ Icc a b, κ s = k₀ ∧ x s = modelX k₀ (s - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ico
    (derivWithin_pos_of_x_ivp hab hκ_cont hx hx_ode hx'a hx''a hκ_le₁ hk₁)
  obtain ⟨hcd₀, hode₀, h0₀, h1₀, h2₀⟩ := modelX_shift_props hab k₀
  exact comparison_eq_of_ge_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
    hκ_cont continuousOn_const continuousOn_const hx hcd₀ hx_ode hode₀
    (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
      hxa, hx'a, hx''a, h1₀, h2₀])
    (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₀)
    hae_pos hk₀_le heq

/-- **Proposition 3.13 (`\label{prop:y_bd}`, lines 933–945):** if $\varkappa$ is continuous on
$[a, b]$ ($a < b$), $y \in C^3([a, b])$ satisfies $y''' + \varkappa y' = 0$ with $y(a) = 0$,
$y'(a) = 0$, $y''(a) = 1$, $k_0 \le \varkappa \le k_1$ on $[a, b]$, and
$k_1 \le 0$ or $k_1 \le (\pi / (b - a))^2$, then
$\overline{y}_{k_1}(b - a) \le y(b) \le \overline{y}_{k_0}(b - a)$. -/
theorem modelY_le_and_le_modelY {a b k₀ k₁ : ℝ} (hab : a < b) {κ y : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hy : ContDiffOn ℝ 3 y (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 y (Icc a b) s + κ s * iteratedDerivWithin 1 y (Icc a b) s = 0)
    (hya : y a = 0) (hy'a : derivWithin y (Icc a b) a = 0)
    (hy''a : iteratedDerivWithin 2 y (Icc a b) a = 1)
    (hk₀_le : ∀ s ∈ Icc a b, k₀ ≤ κ s) (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (b - a)) ^ 2) :
    modelY k₁ (b - a) ≤ y b ∧ y b ≤ modelY k₀ (b - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ioo
    (derivWithin_pos_of_y_ivp hab hκ_cont hy hy_ode hy'a hy''a hκ_le₁ hk₁)
  obtain ⟨hcd₁, hode₁, h0₁, h1₁, h2₁⟩ := modelY_shift_props hab k₁
  obtain ⟨hcd₀, hode₀, h0₀, h1₀, h2₀⟩ := modelY_shift_props hab k₀
  refine ⟨?_, ?_⟩
  · exact comparison_ge_of_le_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont continuousOn_const continuousOn_const hy hcd₁ hy_ode hode₁
      (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
        hya, hy'a, hy''a, h1₁, h2₁])
      (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₁)
      hae_pos hκ_le₁ b (right_mem_Icc.2 hab.le)
  · exact comparison_le_of_ge_coeff (n := 3) (ℓ := 1) hab (by decide)
      hκ_cont continuousOn_const continuousOn_const hy hcd₀ hy_ode hode₀
      (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
        hya, hy'a, hy''a, h1₀, h2₀])
      (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₀)
      hae_pos hk₀_le b (right_mem_Icc.2 hab.le)

/-- **Proposition 3.13 equality rigidity (`\label{prop:y_bd}`, lines 946–949):** if equality holds
in the lower bound $y(b) = \overline{y}_{k_1}(b - a)$, then $\varkappa \equiv k_1$ and
$y(s) = \overline{y}_{k_1}(s - a)$ on $[a, b]$. -/
theorem eq_const_and_eq_modelY_of_eq_left {a b k₁ : ℝ} (hab : a < b) {κ y : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hy : ContDiffOn ℝ 3 y (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 y (Icc a b) s + κ s * iteratedDerivWithin 1 y (Icc a b) s = 0)
    (hya : y a = 0) (hy'a : derivWithin y (Icc a b) a = 0)
    (hy''a : iteratedDerivWithin 2 y (Icc a b) a = 1)
    (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (b - a)) ^ 2)
    (heq : y b = modelY k₁ (b - a)) :
    ∀ s ∈ Icc a b, κ s = k₁ ∧ y s = modelY k₁ (s - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ioo
    (derivWithin_pos_of_y_ivp hab hκ_cont hy hy_ode hy'a hy''a hκ_le₁ hk₁)
  obtain ⟨hcd₁, hode₁, h0₁, h1₁, h2₁⟩ := modelY_shift_props hab k₁
  exact comparison_eq_of_le_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
    hκ_cont continuousOn_const continuousOn_const hy hcd₁ hy_ode hode₁
    (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
      hya, hy'a, hy''a, h1₁, h2₁])
    (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₁)
    hae_pos hκ_le₁ heq

/-- **Proposition 3.13 equality rigidity (`\label{prop:y_bd}`, lines 947–949):** if equality holds
in the upper bound $y(b) = \overline{y}_{k_0}(b - a)$, then $\varkappa \equiv k_0$ and
$y(s) = \overline{y}_{k_0}(s - a)$ on $[a, b]$. -/
theorem eq_const_and_eq_modelY_of_eq_right {a b k₀ k₁ : ℝ} (hab : a < b) {κ y : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Icc a b)) (hy : ContDiffOn ℝ 3 y (Icc a b))
    (hy_ode : ∀ s ∈ Icc a b,
      iteratedDerivWithin 3 y (Icc a b) s + κ s * iteratedDerivWithin 1 y (Icc a b) s = 0)
    (hya : y a = 0) (hy'a : derivWithin y (Icc a b) a = 0)
    (hy''a : iteratedDerivWithin 2 y (Icc a b) a = 1)
    (hk₀_le : ∀ s ∈ Icc a b, k₀ ≤ κ s) (hκ_le₁ : ∀ s ∈ Icc a b, κ s ≤ k₁)
    (hk₁ : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (b - a)) ^ 2)
    (heq : y b = modelY k₀ (b - a)) :
    ∀ s ∈ Icc a b, κ s = k₀ ∧ y s = modelY k₀ (s - a) := by
  have hae_pos := ae_derivWithin_pos_of_Ioo
    (derivWithin_pos_of_y_ivp hab hκ_cont hy hy_ode hy'a hy''a hκ_le₁ hk₁)
  obtain ⟨hcd₀, hode₀, h0₀, h1₀, h2₀⟩ := modelY_shift_props hab k₀
  exact comparison_eq_of_ge_coeff_of_eq_right (n := 3) (ℓ := 1) hab (by decide)
    hκ_cont continuousOn_const continuousOn_const hy hcd₀ hy_ode hode₀
    (fun j hj ↦ by interval_cases j <;> simp [iteratedDerivWithin_zero, iteratedDerivWithin_one,
      hya, hy'a, hy''a, h1₀, h2₀])
    (isForwardPositiveOn_lagrangeKernel_three_one_const_kernel (Icc a b) k₀)
    hae_pos hk₀_le heq

end CoordinateComparisonBounds

section ModelHomotheticAreaHomeomorphism

/-- The domain interval $I_k$ of **Lemma 6.8** (`\label{lem:x_bar_y_bar_homo}`, lines 1612–1615):
$[0, \infty)$ for $k \le 0$ and $[0, \pi / (2\sqrt{k})]$ for $k > 0$. -/
@[expose] noncomputable def modelHomotheticIntervalI (k : ℝ) : Set ℝ :=
  if k ≤ 0 then Ici 0 else Icc 0 (Real.pi / (2 * Real.sqrt k))

/-- The codomain interval $J_k$ of **Lemma 6.8** (`\label{lem:x_bar_y_bar_homo}`, lines 1616–1619):
$[0, \infty)$ for $k \le 0$ and $[0, k^{-3/2}]$ for $k > 0$. -/
@[expose] noncomputable def modelHomotheticIntervalJ (k : ℝ) : Set ℝ :=
  if k ≤ 0 then Ici 0 else Icc 0 (k ^ (-(3 / 2 : ℝ)))

/-- The conic box area function $H_k(s) = \overline{x}_k(s)\overline{y}_k(s)$
(**Lemma 6.8**, `\label{lem:x_bar_y_bar_homo}`, line 1621). -/
@[expose] noncomputable def modelHomotheticArea (k s : ℝ) : ℝ :=
  modelX k s * modelY k s

theorem modelHomotheticIntervalI_def (k : ℝ) :
    modelHomotheticIntervalI k =
      if k ≤ 0 then Ici 0 else Icc 0 (Real.pi / (2 * Real.sqrt k)) := rfl

theorem modelHomotheticIntervalJ_def (k : ℝ) :
    modelHomotheticIntervalJ k =
      if k ≤ 0 then Ici 0 else Icc 0 (k ^ (-(3 / 2 : ℝ))) := rfl

theorem modelHomotheticArea_def (k s : ℝ) :
    modelHomotheticArea k s = modelX k s * modelY k s := rfl

theorem modelHomotheticIntervalI_nonneg {k s : ℝ} (hs : s ∈ modelHomotheticIntervalI k) :
    0 ≤ s := by
  dsimp only [modelHomotheticIntervalI] at hs
  split_ifs at hs
  · exact hs
  · exact hs.1

@[simp] theorem modelHomotheticArea_zero_arg (k : ℝ) : modelHomotheticArea k 0 = 0 := by
  simp [modelHomotheticArea]

@[simp] theorem modelHomotheticArea_zero_coeff (s : ℝ) :
    modelHomotheticArea 0 s = s ^ 3 / 2 := by
  simp only [modelHomotheticArea, modelX_zero_coeff, modelY_zero_coeff]
  ring

theorem hasDerivAt_modelHomotheticArea (k s : ℝ) :
    HasDerivAt (modelHomotheticArea k)
      (genCos k s * modelY k s + modelX k s ^ 2) s := by
  have hd := (hasDerivAt_modelX k s).mul (hasDerivAt_modelY k s)
  exact hd.congr_deriv (by ring)

theorem contDiff_modelHomotheticArea (k : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (modelHomotheticArea k) :=
  (contDiff_modelX k n).mul (contDiff_modelY k n)

theorem modelHomotheticArea_right_end {k : ℝ} (hk : 0 < k) :
    modelHomotheticArea k (Real.pi / (2 * Real.sqrt k)) = k ^ (-(3 / 2 : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have harg : Real.sqrt k * (Real.pi / (2 * Real.sqrt k)) = Real.pi / 2 := by
    field_simp [hsqrt_pos.ne']
  have hx : modelX k (Real.pi / (2 * Real.sqrt k)) = 1 / Real.sqrt k := by
    simp [modelX, genSin, hk, harg]
  have hy : modelY k (Real.pi / (2 * Real.sqrt k)) = 1 / k := by
    simp [modelY, constThirdKernel, hk.ne', hk, genCos, harg]
  rw [modelHomotheticArea, hx, hy]
  have hpow : k ^ (-(3 / 2 : ℝ)) = (k * Real.sqrt k)⁻¹ := by
    rw [Real.rpow_neg hk.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hk, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [hk.ne', hsqrt_pos.ne']

theorem strictMonoOn_modelHomotheticArea (k : ℝ) :
    StrictMonoOn (modelHomotheticArea k) (modelHomotheticIntervalI k) := by
  have hpos_int : ∀ s ∈ interior (modelHomotheticIntervalI k),
      0 < deriv (modelHomotheticArea k) s := by
    intro s hs
    rw [(hasDerivAt_modelHomotheticArea k s).deriv]
    dsimp only [modelHomotheticIntervalI] at hs
    split_ifs at hs with hk
    · rw [interior_Ici, mem_Ioi] at hs
      have hcos : 0 < genCos k s := genCos_pos_of_nonneg hs.le (Or.inl hk)
      have hy : 0 < modelY k s := modelY_pos_of_pos hs (Or.inl hk)
      have hx : 0 < modelX k s := genSin_pos_of_pos hs (Or.inl hk)
      positivity
    · rw [interior_Icc, mem_Ioo] at hs
      have hk_pos : 0 < k := not_le.1 hk
      have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
      have hcos : 0 < genCos k s := genCos_pos_of_nonneg hs.1.le (Or.inr hs.2)
      have hy : 0 < modelY k s := modelY_pos_of_pos hs.1 (Or.inr (by
        have h1 : Real.pi / (2 * Real.sqrt k) < 2 * Real.pi / Real.sqrt k := by
          rw [div_lt_div_iff₀ (by positivity) hsqrt_pos]
          nlinarith [Real.pi_pos, hsqrt_pos]
        exact hs.2.trans h1))
      have hx : 0 < modelX k s := genSin_pos_of_pos hs.1 (Or.inr (by
        have h1 : Real.pi / (2 * Real.sqrt k) < Real.pi / Real.sqrt k := by
          rw [div_lt_div_iff₀ (by positivity) hsqrt_pos]
          nlinarith [Real.pi_pos, hsqrt_pos]
        exact hs.2.trans h1))
      positivity
  have hconv : Convex ℝ (modelHomotheticIntervalI k) := by
    dsimp only [modelHomotheticIntervalI]
    split_ifs
    · exact convex_Ici 0
    · exact convex_Icc 0 _
  exact strictMonoOn_of_deriv_pos hconv (contDiff_modelHomotheticArea k 1).continuous.continuousOn
    hpos_int

theorem modelHomotheticArea_ge_cube_sixteenth {k s : ℝ} (hk : k ≤ 0) (hs : 0 ≤ s) :
    s ^ 3 / 16 ≤ modelHomotheticArea k s := by
  rcases eq_or_lt_of_le hk with rfl | hk_neg
  · rw [modelHomotheticArea_zero_coeff]; linarith [pow_nonneg hs 3]
  · have hsqrt_pos : 0 < Real.sqrt (-k) := Real.sqrt_pos.2 (neg_pos.2 hk_neg)
    have hsinh : s / 2 ≤ modelX k s := by
      simp only [modelX, genSin, not_lt.2 hk, ↓reduceIte, hk_neg.ne]
      rw [div_le_div_iff₀ zero_lt_two hsqrt_pos]
      have h1 := half_le_sinh_of_nonneg (mul_nonneg hsqrt_pos.le hs)
      linarith
    have hcosh : s ^ 2 / 8 ≤ modelY k s := by
      simp only [modelY, constThirdKernel, hk_neg.ne, ↓reduceIte, genCos, not_lt.2 hk, sub_zero]
      rw [le_div_iff_of_neg hk_neg]
      have hhalf_cosh : Real.cosh (Real.sqrt (-k) * s) =
          2 * Real.sinh (Real.sqrt (-k) * s / 2) ^ 2 + 1 := by
        have h2 := Real.cosh_two_mul (Real.sqrt (-k) * s / 2)
        have hsq := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-k) * s / 2)
        have harg : 2 * (Real.sqrt (-k) * s / 2) = Real.sqrt (-k) * s := by ring
        rw [harg] at h2
        linarith
      have hsinh_ge : Real.sqrt (-k) * s / 4 ≤ Real.sinh (Real.sqrt (-k) * s / 2) := by
        have h1 := half_le_sinh_of_nonneg (by positivity : 0 ≤ Real.sqrt (-k) * s / 2)
        linarith
      have hsq_k : Real.sqrt (-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.2 hk_neg).le
      have hsq_sinh : (Real.sqrt (-k) * s / 4) ^ 2 ≤ Real.sinh (Real.sqrt (-k) * s / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsinh_ge 2
      have hmul_k : (-k) * s ^ 2 = (Real.sqrt (-k) * s) ^ 2 := by
        rw [mul_pow, hsq_k]
      nlinarith [sq_nonneg s]
    have hprod : (s / 2) * (s ^ 2 / 8) ≤ modelX k s * modelY k s :=
      mul_le_mul hsinh hcosh (by linarith [sq_nonneg s]) (by linarith)
    dsimp only [modelHomotheticArea]
    linarith

theorem bijOn_modelHomotheticArea (k : ℝ) :
    BijOn (modelHomotheticArea k) (modelHomotheticIntervalI k) (modelHomotheticIntervalJ k) := by
  refine ⟨fun s hs ↦ ?_, (strictMonoOn_modelHomotheticArea k).injOn, fun w hw ↦ ?_⟩
  · dsimp only [modelHomotheticIntervalI, modelHomotheticIntervalJ] at hs ⊢
    split_ifs at hs ⊢ with hk
    · rw [mem_Ici] at hs ⊢
      exact mul_nonneg (genSin_nonneg_of_nonneg hs (Or.inl hk)) (modelY_nonneg k s)
    · rw [mem_Icc] at hs ⊢
      have hk_pos : 0 < k := not_le.1 hk
      have hlen : 0 ≤ Real.pi / (2 * Real.sqrt k) := by positivity
      have h0 : modelHomotheticArea k 0 ≤ modelHomotheticArea k s :=
        (strictMonoOn_modelHomotheticArea k).monotoneOn
          (by simp [modelHomotheticIntervalI, hk, hlen])
          (by simpa [modelHomotheticIntervalI, hk]) hs.1
      have h1 : modelHomotheticArea k s ≤ modelHomotheticArea k (Real.pi / (2 * Real.sqrt k)) :=
        (strictMonoOn_modelHomotheticArea k).monotoneOn
          (by simpa [modelHomotheticIntervalI, hk])
          (by simp [modelHomotheticIntervalI, hk, hlen])
          hs.2
      rw [modelHomotheticArea_zero_arg] at h0
      rw [modelHomotheticArea_right_end hk_pos] at h1
      exact ⟨h0, h1⟩
  · dsimp only [modelHomotheticIntervalI, modelHomotheticIntervalJ] at hw ⊢
    split_ifs at hw ⊢ with hk
    · rw [mem_Ici] at hw
      have htend : Tendsto (modelHomotheticArea k) atTop atTop := by
        refine tendsto_atTop_mono' atTop (f₁ := fun s ↦ s ^ 3 / 16) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          exact modelHomotheticArea_ge_cube_sixteenth hk hs
        · exact (tendsto_pow_atTop (by decide : 3 ≠ 0)).atTop_div_const
            (by norm_num : (0 : ℝ) < 16)
      have hw' : w ∈ Ici (modelHomotheticArea k 0) := by
        rwa [modelHomotheticArea_zero_arg]
      exact intermediate_value_Ici
        (contDiff_modelHomotheticArea k 1).continuous.continuousOn htend hw'
    · rw [mem_Icc] at hw
      have hk_pos : 0 < k := not_le.1 hk
      have hlen : 0 ≤ Real.pi / (2 * Real.sqrt k) := by positivity
      have hw' : w ∈ Icc (modelHomotheticArea k 0)
          (modelHomotheticArea k (Real.pi / (2 * Real.sqrt k))) := by
        rwa [modelHomotheticArea_zero_arg, modelHomotheticArea_right_end hk_pos]
      exact intermediate_value_Icc hlen
        (contDiff_modelHomotheticArea k 1).continuous.continuousOn hw'

/-- **Lemma 6.8 (`\label{lem:x_bar_y_bar_homo}`, lines 1609–1623):** the map
$H_k(s) = \overline{x}_k(s)\overline{y}_k(s)$ is a homeomorphism from $I_k$ onto $J_k$. -/
@[expose] noncomputable def homeomorph_modelHomotheticArea (k : ℝ) :
    modelHomotheticIntervalI k ≃ₜ modelHomotheticIntervalJ k := by
  let e : modelHomotheticIntervalI k ≃ modelHomotheticIntervalJ k :=
    (bijOn_modelHomotheticArea k).equiv (modelHomotheticArea k)
  have hmono : StrictMono e := fun x y hxy ↦
    strictMonoOn_modelHomotheticArea k x.2 y.2 hxy
  let oi : modelHomotheticIntervalI k ≃o modelHomotheticIntervalJ k :=
    StrictMono.orderIsoOfSurjective e hmono e.surjective
  have hcont_to : Continuous oi :=
    ((contDiff_modelHomotheticArea k 1).continuous.comp continuous_subtype_val).subtype_mk _
  have hcont_inv : Continuous oi.symm := by
    by_cases hk : k ≤ 0
    · have hI : modelHomotheticIntervalI k = Ici 0 := by simp [modelHomotheticIntervalI, hk]
      have hJ : modelHomotheticIntervalJ k = Ici 0 := by simp [modelHomotheticIntervalJ, hk]
      let hI_homeo : modelHomotheticIntervalI k ≃ₜ Ici (0 : ℝ) := Homeomorph.setCongr hI
      let hJ_homeo : modelHomotheticIntervalJ k ≃ₜ Ici (0 : ℝ) := Homeomorph.setCongr hJ
      let oi' : Ici (0 : ℝ) ≃o Ici (0 : ℝ) :=
        { toEquiv := hI_homeo.symm.toEquiv.trans (oi.toEquiv.trans hJ_homeo.toEquiv)
          map_rel_iff' := fun {a b} ↦ oi.map_rel_iff' }
      have heq_symm : (oi.symm : modelHomotheticIntervalJ k → modelHomotheticIntervalI k) =
          hI_homeo.symm ∘ oi'.symm ∘ hJ_homeo := by
        ext y; rfl
      rw [heq_symm]
      exact hI_homeo.symm.continuous.comp (oi'.toHomeomorph.continuous_invFun.comp
        hJ_homeo.continuous)
    · have hI : modelHomotheticIntervalI k = Icc 0 (Real.pi / (2 * Real.sqrt k)) := by
        simp [modelHomotheticIntervalI, hk]
      have hJ : modelHomotheticIntervalJ k = Icc 0 (k ^ (-(3 / 2 : ℝ))) := by
        simp [modelHomotheticIntervalJ, hk]
      let hI_homeo : modelHomotheticIntervalI k ≃ₜ Icc 0 (Real.pi / (2 * Real.sqrt k)) :=
        Homeomorph.setCongr hI
      let hJ_homeo : modelHomotheticIntervalJ k ≃ₜ Icc 0 (k ^ (-(3 / 2 : ℝ))) :=
        Homeomorph.setCongr hJ
      let oi' : Icc 0 (Real.pi / (2 * Real.sqrt k)) ≃o Icc 0 (k ^ (-(3 / 2 : ℝ))) :=
        { toEquiv := hI_homeo.symm.toEquiv.trans (oi.toEquiv.trans hJ_homeo.toEquiv)
          map_rel_iff' := fun {a b} ↦ oi.map_rel_iff' }
      have heq_symm : (oi.symm : modelHomotheticIntervalJ k → modelHomotheticIntervalI k) =
          hI_homeo.symm ∘ oi'.symm ∘ hJ_homeo := by
        ext y; rfl
      rw [heq_symm]
      exact hI_homeo.symm.continuous.comp (oi'.toHomeomorph.continuous_invFun.comp
        hJ_homeo.continuous)
  exact { toEquiv := oi.toEquiv, continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

/-- **Definition 6.9 (`\label{def:G_k}`, lines 1634–1637):** $G_k : J_k \to I_k$ is the inverse
homeomorphism of $H_k$. -/
@[expose] noncomputable def invModelHomotheticArea (k : ℝ) :
    modelHomotheticIntervalJ k ≃ₜ modelHomotheticIntervalI k :=
  (homeomorph_modelHomotheticArea k).symm

theorem homeomorph_modelHomotheticArea_apply (k : ℝ) (s : modelHomotheticIntervalI k) :
    (homeomorph_modelHomotheticArea k s : ℝ) = modelHomotheticArea k s := by
  dsimp only [homeomorph_modelHomotheticArea, StrictMono.orderIsoOfSurjective,
    RelIso.coe_fn_mk, Equiv.ofBijective_apply, BijOn.equiv]
  rfl

theorem invModelHomotheticArea_self_apply (k : ℝ) (s : modelHomotheticIntervalI k) :
    invModelHomotheticArea k (homeomorph_modelHomotheticArea k s) = s :=
  (homeomorph_modelHomotheticArea k).symm_apply_apply s

theorem homeomorph_modelHomotheticArea_symm_apply (k : ℝ) (w : modelHomotheticIntervalJ k) :
    modelHomotheticArea k (invModelHomotheticArea k w) = (w : ℝ) := by
  rw [← homeomorph_modelHomotheticArea_apply]
  exact congrArg Subtype.val ((homeomorph_modelHomotheticArea k).apply_symm_apply w)

/-- Explicit formula $G_0(w) = (2w)^{1/3}$ for $w \ge 0$ (Section 7.1, line 1753). -/
theorem invModelHomotheticArea_zero_coeff {w : ℝ} (hw : w ∈ modelHomotheticIntervalJ 0) :
    (invModelHomotheticArea 0 ⟨w, hw⟩ : ℝ) = (2 * w) ^ ((1 : ℝ) / 3) := by
  have hw0 : 0 ≤ w := by simpa [modelHomotheticIntervalJ] using hw
  have hrhs_mem : (2 * w) ^ ((1 : ℝ) / 3) ∈ modelHomotheticIntervalI 0 := by
    simp only [modelHomotheticIntervalI, le_rfl, ↓reduceIte, mem_Ici]
    positivity
  have hval : homeomorph_modelHomotheticArea 0 ⟨(2 * w) ^ ((1 : ℝ) / 3), hrhs_mem⟩ =
      ⟨w, hw⟩ := by
    ext
    simp only [homeomorph_modelHomotheticArea_apply, modelHomotheticArea_zero_coeff]
    rw [← Real.rpow_natCast ((2 * w) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsymm := congrArg (fun x ↦ ((invModelHomotheticArea 0 x : modelHomotheticIntervalI 0) : ℝ))
    hval
  simpa [invModelHomotheticArea] using hsymm.symm

end ModelHomotheticAreaHomeomorphism

end

end Papers.arxiv_2302_03809
