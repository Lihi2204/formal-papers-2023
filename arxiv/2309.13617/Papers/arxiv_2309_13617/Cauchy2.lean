module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import PaperLib.Analysis.Complex.GraphBoundaryUniqueness
public import Papers.arxiv_2309_13617.Cauchy2Core

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Problem 2: Appendix B Discrepancies, L'Hôpital Limit, and Remark 2.1 (`arXiv:2309.13617v1`)

Formalizes the discrepancy witnesses, left-boundary L'Hôpital limit, and Remark 2.1 uniqueness
and nonuniqueness theorems of Section 2 and Appendix B (`fracCauchy.tex:561–725`,
`appendixCauchy2.tex:1–93`), building on `Cauchy2Core`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff Real Topology

/-! ### 0. Internal Calculus and Domain-Closure Helpers -/

private theorem partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialX_def]; exact (hasDerivAt_const p.1 c).deriv

private theorem partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ : ℝ × ℝ ↦ c) p = 0 := by
  rw [partialY_def]; exact (hasDerivAt_const p.2 c).deriv

private theorem isPlanarHarmonicOn_const (c : ℝ) (D : Set (ℝ × ℝ)) :
    IsPlanarHarmonicOn (fun _ : ℝ × ℝ ↦ c) D := by
  rw [isPlanarHarmonicOn_def]
  refine ⟨contDiffOn_const, fun p _ ↦ ?_⟩
  rw [planarLaplacian_def, partialXX_def, partialYY_def,
    show (fun x ↦ partialX (fun _ : ℝ × ℝ ↦ c) (x, p.2)) = fun _ ↦ 0 from
      funext fun x ↦ partialX_const c (x, p.2),
    show (fun y ↦ partialY (fun _ : ℝ × ℝ ↦ c) (p.1, y)) = fun _ ↦ 0 from
      funext fun y ↦ partialY_const c (p.1, y)]
  simp

private def quadHarm (c : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 2 - p.2 ^ 2 + c

private theorem partialX_quadHarm (c : ℝ) (p : ℝ × ℝ) : partialX (quadHarm c) p = 2 * p.1 := by
  rw [partialX_def]
  exact ((((hasDerivAt_id p.1).fun_pow 2).fun_sub (hasDerivAt_const p.1 (p.2 ^ 2))).fun_add
    (hasDerivAt_const p.1 c)).congr_deriv (by dsimp; ring) |>.deriv

private theorem partialY_quadHarm (c : ℝ) (p : ℝ × ℝ) : partialY (quadHarm c) p = -2 * p.2 := by
  rw [partialY_def]
  exact (((hasDerivAt_const p.2 (p.1 ^ 2)).fun_sub ((hasDerivAt_id p.2).fun_pow 2)).fun_add
    (hasDerivAt_const p.2 c)).congr_deriv (by dsimp; ring) |>.deriv

private theorem partialXX_quadHarm (c : ℝ) (p : ℝ × ℝ) : partialXX (quadHarm c) p = 2 := by
  rw [partialXX_def, show (fun x ↦ partialX (quadHarm c) (x, p.2)) = fun x ↦ 2 * x from
    funext fun x ↦ partialX_quadHarm c (x, p.2)]
  exact ((hasDerivAt_id p.1).const_mul (2 : ℝ)).congr_deriv (by ring) |>.deriv

private theorem partialXY_quadHarm (c : ℝ) (p : ℝ × ℝ) : partialXY (quadHarm c) p = 0 := by
  rw [partialXY_def, show (fun x ↦ partialY (quadHarm c) (x, p.2)) = fun _ ↦ -2 * p.2 from
    funext fun x ↦ partialY_quadHarm c (x, p.2)]
  exact (hasDerivAt_const p.1 (-2 * p.2)).deriv

private theorem partialYY_quadHarm (c : ℝ) (p : ℝ × ℝ) : partialYY (quadHarm c) p = -2 := by
  rw [partialYY_def, show (fun y ↦ partialY (quadHarm c) (p.1, y)) = fun y ↦ -2 * y from
    funext fun y ↦ partialY_quadHarm c (p.1, y)]
  exact ((hasDerivAt_id p.2).const_mul (-2 : ℝ)).congr_deriv (by ring) |>.deriv

private theorem planarLaplacian_quadHarm (c : ℝ) (p : ℝ × ℝ) :
    planarLaplacian (quadHarm c) p = 0 := by
  rw [planarLaplacian_def, partialXX_quadHarm, partialYY_quadHarm]; norm_num

private theorem le_left_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnonpos : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    f b ≤ f a := by
  by_contra hlt; rw [not_le] at hlt
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f f' hab hcont hderiv
  have hdc := hnonpos c hc
  rw [hce] at hdc
  linarith [div_pos (sub_pos.mpr hlt) (sub_pos.mpr hab)]

private theorem eq_zero_at_zero_of_eqOn_Ioo {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hcont : ContinuousWithinAt f (Icc 0 L) 0) (heq : ∀ t ∈ Ioo 0 L, f t = 0) :
    f 0 = 0 := by
  have hlim0 : Tendsto f (𝓝[Ioo 0 L] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (heq t ht).symm)
  have hne : (𝓝[Ioo 0 L] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hL.ne]; exact left_mem_Icc.mpr hL.le)
  exact tendsto_nhds_unique (hcont.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)) hlim0

private theorem mem_closure_subgraphDom_of_Ioo {L x y : ℝ} {ℓ : ℝ → ℝ}
    (hx : x ∈ Ioo 0 L) (hℓ_pos : 0 < ℓ x) (hy0 : 0 ≤ y) (hyℓ : y ≤ ℓ x) :
    (x, y) ∈ closure (subgraphDom L ℓ) := by
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let yn : ℕ → ℝ := fun n ↦ (1 - t n) * y + t n * (ℓ x / 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hyn_lim : Tendsto yn atTop (𝓝 y) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) * y + t n * (ℓ x / 2)) atTop
        (𝓝 ((1 - (0 : ℝ)) * y + 0 * (ℓ x / 2))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const y).add
        (ht_lim.mul_const (ℓ x / 2))
    simpa [yn] using h1
  refine mem_closure_of_tendsto (tendsto_const_nhds.prodMk_nhds hyn_lim)
    (Eventually.of_forall fun n ↦ mem_subgraphDom_iff.mpr ⟨hx, ?_, ?_⟩)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (ht_lt1 n).le) hy0)
      (mul_pos (ht_pos n) (half_pos hℓ_pos))
  · have h1 : (1 - t n) * y ≤ (1 - t n) * ℓ x :=
      mul_le_mul_of_nonneg_left hyℓ (sub_nonneg.mpr (ht_lt1 n).le)
    have h2 : (1 - t n) * ℓ x + t n * (ℓ x / 2) < ℓ x := by nlinarith [ht_pos n]
    dsimp only [yn]; linarith

private theorem mem_closure_subgraphDom_of_Icc {L x y : ℝ} {ℓ : ℝ → ℝ} (hL : 0 < L)
    (hℓ : ContinuousOn ℓ (Icc 0 L)) (hℓ_pos : ∀ s ∈ Icc 0 L, 0 < ℓ s)
    (hx : x ∈ Icc 0 L) (hy0 : 0 ≤ y) (hyℓ : y ≤ ℓ x) :
    (x, y) ∈ closure (subgraphDom L ℓ) := by
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  let xn : ℕ → ℝ := fun n ↦ (1 - t n) * x + t n * (L / 2)
  let q : ℝ := y / ℓ x
  let yn : ℕ → ℝ := fun n ↦ (1 - t n) * (q * ℓ (xn n)) + t n * (ℓ (xn n) / 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt1 : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hxn_Ioo : ∀ n : ℕ, xn n ∈ Ioo 0 L := fun n ↦ by
    have h1 := ht_pos n; have h2 : 0 ≤ 1 - t n := sub_nonneg.mpr (ht_lt1 n).le
    refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg h2 hx.1) (mul_pos h1 (half_pos hL)), ?_⟩
    have hx2 := hx.2
    have hmul : 0 < t n * (L / 2) := mul_pos h1 (half_pos hL)
    dsimp [xn]; nlinarith
  have hxn_lim : Tendsto xn atTop (𝓝 x) := by
    have h1 : Tendsto (fun n ↦ (1 - t n) * x + t n * (L / 2)) atTop
        (𝓝 ((1 - (0 : ℝ)) * x + 0 * (L / 2))) :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const x).add
        (ht_lim.mul_const (L / 2))
    simpa [xn] using h1
  have hℓ_lim : Tendsto (fun n ↦ ℓ (xn n)) atTop (𝓝 (ℓ x)) :=
    (hℓ x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxn_lim, Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hxn_Ioo n)⟩)
  have hq0 : 0 ≤ q := div_nonneg hy0 (hℓ_pos x hx).le
  have hq1 : q ≤ 1 := (div_le_one (hℓ_pos x hx)).mpr hyℓ
  have hyn_lim : Tendsto yn atTop (𝓝 y) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul (hℓ_lim.const_mul q)).add
      (ht_lim.mul (hℓ_lim.div_const 2))
    simpa [yn, q, div_mul_cancel₀ _ (hℓ_pos x hx).ne'] using h1
  refine mem_closure_of_tendsto (hxn_lim.prodMk_nhds hyn_lim)
    (Eventually.of_forall fun n ↦ mem_subgraphDom_iff.mpr ⟨hxn_Ioo n, ?_, ?_⟩)
  · have hℓn := hℓ_pos (xn n) (Ioo_subset_Icc_self (hxn_Ioo n))
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr (ht_lt1 n).le) (mul_nonneg hq0 hℓn.le))
      (mul_pos (ht_pos n) (half_pos hℓn))
  · have hℓn := hℓ_pos (xn n) (Ioo_subset_Icc_self (hxn_Ioo n))
    have hq_le : q * ℓ (xn n) ≤ ℓ (xn n) := mul_le_of_le_one_left hℓn.le hq1
    have h1 : (1 - t n) * (q * ℓ (xn n)) ≤ (1 - t n) * ℓ (xn n) :=
      mul_le_mul_of_nonneg_left hq_le (sub_nonneg.mpr (ht_lt1 n).le)
    have h2 : (1 - t n) * ℓ (xn n) + t n * (ℓ (xn n) / 2) < ℓ (xn n) := by
      nlinarith [ht_pos n]
    dsimp only [yn]; linarith

private theorem isPlanarHarmonicOn_to_complex {L : ℝ} {ℓ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsPlanarHarmonicOn u (subgraphDom L ℓ)) :
    ContDiffOn ℝ 2 u {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1} ∧
    ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < ℓ p.1},
      deriv (fun x ↦ deriv (fun x' ↦ u (x', p.2)) x) p.1 +
        deriv (fun y ↦ deriv (fun y' ↦ u (p.1, y')) y) p.2 = 0 := by
  rw [isPlanarHarmonicOn_def] at hu
  refine ⟨by simpa [subgraphDom_def] using hu.1, fun p hp ↦ ?_⟩
  have h := hu.2 p (by simpa [subgraphDom_def] using hp)
  simpa [planarLaplacian_def, partialXX_def, partialYY_def, partialX_def, partialY_def] using h

/-! ### 1. Appendix B Discrepancies and Left-Boundary L'Hôpital Limit -/

/-- **Sign discrepancy (`fracCauchy.tex:565,593,690`, `appendixCauchy2.tex:13`)**:
smooth harmonic counterexample `u(x, y) = x^2 - y^2 + 2`, `ℓ ≡ 1`, `γ ≡ 1`, `dl ≡ 2` at `x = 1`
(which even satisfies `(I)` at `x = 1`) proving `shapeImpedanceSec2G = 8` matches the `+` formula
while both the misprinted `- dl * coeffFrakB` (`appendixCauchy2.tex:13`, `= 0`) and the
misprinted `- coeffFrakB` missing `dl` (`fracCauchy.tex:565, 593`, `= 2`) are strictly false. -/
theorem shapeImpedanceSec2G_sign_erratum :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2 + 2
    let ℓ : ℝ → ℝ := fun _ ↦ 1
    let γ : ℝ → ℝ := fun _ ↦ 1
    let dl : ℝ → ℝ := fun _ ↦ 2
    (∀ p : ℝ × ℝ, planarLaplacian u p = 0) ∧
    impedanceTraceSec2 u ℓ γ 1 = 0 ∧
    shapeImpedanceSec2G u ℓ γ dl 1 =
      deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) 1 + dl 1 * coeffFrakB u ℓ γ 1 ∧
    shapeImpedanceSec2G u ℓ γ dl 1 ≠
      deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) 1 - dl 1 * coeffFrakB u ℓ γ 1 ∧
    shapeImpedanceSec2G u ℓ γ dl 1 ≠
      deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) 1 - coeffFrakB u ℓ γ 1 := by
  intro u ℓ γ dl
  have hu_eq : u = quadHarm 2 := rfl
  have hℓ' : ∀ s : ℝ, deriv ℓ s = 0 := fun s ↦ (hasDerivAt_const s (1 : ℝ)).deriv
  have harc : ∀ s : ℝ, arclengthFactor ℓ s = 1 := fun s ↦ by
    simp [arclengthFactor_def, hℓ']
  have hA : ∀ s : ℝ, coeffFrakA u ℓ γ s = 2 * s := fun s ↦ by
    rw [coeffFrakA_def, hu_eq, partialX_quadHarm 2 (s, ℓ s), hℓ' s, harc s]; ring
  have hB : coeffFrakB u ℓ γ 1 = 2 := by
    rw [coeffFrakB_def, harc 1, hu_eq, partialY_quadHarm 2 (1, ℓ 1)]
    have hq : (fun s ↦ deriv ℓ s / arclengthFactor ℓ s * γ s * quadHarm 2 (s, ℓ s)) =
        fun _ ↦ 0 := by ext s; simp [hℓ' s]
    rw [hq, deriv_const']; dsimp [ℓ, γ]; norm_num
  have hdA : deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) 1 = 4 := by
    have heq : (fun s ↦ dl s * coeffFrakA u ℓ γ s) = fun s ↦ 4 * s := by
      ext s; rw [hA s]; dsimp [dl]; ring
    rw [heq]
    exact ((hasDerivAt_id (1 : ℝ)).const_mul (4 : ℝ)).congr_deriv (by ring) |>.deriv
  have hG : shapeImpedanceSec2G u ℓ γ dl 1 = 8 := by
    rw [shapeImpedanceSec2G_def, show deriv dl 1 = 0 from (hasDerivAt_const (1 : ℝ) (2 : ℝ)).deriv,
      hu_eq, partialYY_quadHarm, hℓ' 1, partialXY_quadHarm, harc 1, partialY_quadHarm]
    dsimp [dl, γ, ℓ]; norm_num
  refine ⟨fun p ↦ planarLaplacian_quadHarm 2 p, ?_, ?_, ?_, ?_⟩
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def, hu_eq, partialY_quadHarm, hℓ' 1, harc 1]
    dsimp [quadHarm, ℓ, γ]; norm_num
  · rw [hG, hdA, hB]; dsimp [dl]; norm_num
  · rw [hG, hdA, hB]; dsimp [dl]; norm_num
  · rw [hG, hdA, hB]; norm_num

private def trigHarm (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - p.2 / c - (1 / 2) * Real.cos p.1 * Real.exp (-p.2)

private theorem trigHarm_contDiff (c : ℝ) : ContDiff ℝ 2 (trigHarm c) := by
  change ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ 1 - p.2 / c - (1 / 2) * Real.cos p.1 * Real.exp (-p.2))
  fun_prop

private theorem partialX_trigHarm (c : ℝ) (p : ℝ × ℝ) :
    partialX (trigHarm c) p = (1 / 2) * Real.sin p.1 * Real.exp (-p.2) := by
  rw [partialX_def]
  have h1 := ((Real.hasDerivAt_cos p.1).const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-p.2))
  exact ((hasDerivAt_const p.1 (1 - p.2 / c)).fun_sub h1).congr_deriv (by ring) |>.deriv

private theorem hasDerivAt_trigHarm_y (c x y : ℝ) :
    HasDerivAt (fun t ↦ trigHarm c (x, t))
      (-1 / c + (1 / 2) * Real.cos x * Real.exp (-y)) y := by
  have hy1 : HasDerivAt (fun t ↦ t / c) (1 / c) y := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id y).div_const c
  have h2 : HasDerivAt (fun t ↦ (1 / 2) * Real.cos x * Real.exp (-t))
      ((1 / 2) * Real.cos x * (-Real.exp (-y))) y := by
    simpa [mul_assoc] using (hasDerivAt_id y).neg.exp.const_mul ((1 / 2 : ℝ) * Real.cos x)
  exact (((hasDerivAt_const y (1 : ℝ)).fun_sub hy1).fun_sub h2).congr_deriv (by ring)

private theorem partialY_trigHarm (c : ℝ) (p : ℝ × ℝ) :
    partialY (trigHarm c) p = -1 / c + (1 / 2) * Real.cos p.1 * Real.exp (-p.2) := by
  rw [partialY_def]
  exact (hasDerivAt_trigHarm_y c p.1 p.2).deriv

private theorem planarLaplacian_trigHarm (c : ℝ) (p : ℝ × ℝ) :
    planarLaplacian (trigHarm c) p = 0 := by
  rw [planarLaplacian_def, partialXX_def, partialYY_def,
    show (fun x ↦ partialX (trigHarm c) (x, p.2)) =
      fun x ↦ (1 / 2) * Real.sin x * Real.exp (-p.2) from
      funext fun x ↦ partialX_trigHarm c (x, p.2),
    show (fun y ↦ partialY (trigHarm c) (p.1, y)) =
      fun y ↦ -1 / c + (1 / 2) * Real.cos p.1 * Real.exp (-y) from
      funext fun y ↦ partialY_trigHarm c (p.1, y)]
  have hdx : HasDerivAt (fun x ↦ (1 / 2) * Real.sin x * Real.exp (-p.2))
      ((1 / 2) * Real.cos p.1 * Real.exp (-p.2)) p.1 := by
    simpa using ((Real.hasDerivAt_sin p.1).const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-p.2))
  have hdy : HasDerivAt (fun y ↦ -1 / c + (1 / 2) * Real.cos p.1 * Real.exp (-y))
      (-(1 / 2) * Real.cos p.1 * Real.exp (-p.2)) p.2 :=
    ((hasDerivAt_const p.2 (-1 / c)).fun_add
      ((hasDerivAt_id p.2).neg.exp.const_mul ((1 / 2 : ℝ) * Real.cos p.1))).congr_deriv
        (by dsimp; ring)
  rw [hdx.deriv, hdy.deriv]; ring

private theorem lateralBCZero_trigHarm (L c : ℝ) (hL : L = Real.pi) (ℓc : ℝ → ℝ) :
    lateralBCZero L ℓc .neumann (trigHarm c) := by
  rw [lateralBCZero_neumann]
  have hd_at : ∀ x y : ℝ, HasDerivAt (fun t ↦ trigHarm c (t, y))
      ((1 / 2) * Real.sin x * Real.exp (-y)) x := fun x y ↦ by
    have h1 := ((Real.hasDerivAt_cos x).const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-y))
    exact ((hasDerivAt_const x (1 - y / c)).fun_sub h1).congr_deriv (by ring)
  exact ⟨fun y _ ↦ by simpa [Real.sin_zero] using (hd_at 0 y).hasDerivWithinAt (s := Ici 0),
    fun y _ ↦ by simpa [hL, Real.sin_pi] using (hd_at L y).hasDerivWithinAt (s := Iic L)⟩

private theorem trigHarm_ode_unique (dl' : ℝ → ℝ)
    (hcont : ContinuousOn dl' (Icc 0 Real.pi))
    (hdiff : ∀ t ∈ Ioo 0 Real.pi, DifferentiableAt ℝ dl' t)
    (hode : ∀ t ∈ Ioo 0 Real.pi,
      deriv dl' t * ((1 / 2) * Real.sin t * Real.exp (-(99 / 100))) + dl' t * (100 / 199) =
        1 / 200) :
    ∀ x ∈ Ico 0 Real.pi, dl' x = 199 / 20000 := by
  let L : ℝ := Real.pi
  let dl : ℝ → ℝ := fun _ ↦ 199 / 20000
  let A : ℝ → ℝ := fun s ↦ (1 / 2) * Real.sin s * Real.exp (-(99 / 100))
  let B : ℝ → ℝ := fun s ↦ 100 / 199 - (1 / 2) * Real.cos s * Real.exp (-(99 / 100))
  let φ : ℝ → ℝ := fun t ↦ (dl' t - dl t) * A t
  let E : ℝ → ℝ := fun t ↦ φ t ^ 2
  have hA_cont : Continuous A := by dsimp [A]; fun_prop
  have hA_diff : Differentiable ℝ A := by dsimp [A]; fun_prop
  have hA_deriv : ∀ t : ℝ, HasDerivAt A ((1 / 2) * Real.cos t * Real.exp (-(99 / 100))) t :=
    fun t ↦ by
      simpa [A] using
        ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-(99 / 100)))
  have hApos : ∀ t ∈ Ioo 0 L, 0 < A t := fun t ht ↦
    mul_pos (mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)) (Real.exp_pos _)
  have hE_cont : ContinuousOn E (Icc 0 L) :=
    ((hcont.sub continuousOn_const).mul hA_cont.continuousOn).pow 2
  have hE0 : E 0 = 0 := by simp [E, φ, A, Real.sin_zero]
  have hE_deriv : ∀ t ∈ Ioo 0 L, deriv E t ≤ 0 := fun t ht ↦ by
    have hdt := hdiff t ht
    have hdl_d : HasDerivAt (fun s ↦ dl' s - dl s) (deriv dl' t) t :=
      (hdt.hasDerivAt.fun_sub (hasDerivAt_const t (199 / 20000 : ℝ))).congr_deriv (by simp)
    have hφ_d := hdl_d.fun_mul (hA_deriv t)
    have hode_t := hode t ht
    have hφ' : deriv dl' t * A t +
        (dl' t - dl t) * ((1 / 2) * Real.cos t * Real.exp (-(99 / 100))) =
        -(dl' t - dl t) * B t := by
      dsimp [A, B, dl] at hode_t ⊢; linarith
    have hEd : HasDerivAt E (2 * φ t *
        (deriv dl' t * A t +
          (dl' t - dl t) * ((1 / 2) * Real.cos t * Real.exp (-(99 / 100))))) t := by
      simpa [E, φ] using hφ_d.fun_pow 2
    rw [hEd.deriv, hφ', show 2 * φ t * (-(dl' t - dl t) * B t) =
      -2 * (dl' t - dl t) ^ 2 * A t * B t by dsimp [φ]; ring]
    have hBpos : 0 < B t := by
      have h1 : (1 / 2 : ℝ) * Real.cos t * Real.exp (-(99 / 100)) ≤ 1 / 2 := by
        nlinarith [Real.cos_le_one t,
          Real.exp_le_one_iff.mpr (by norm_num : -(99 / 100 : ℝ) ≤ 0),
          Real.exp_pos (-(99 / 100))]
      dsimp [B]; linarith
    nlinarith [sq_nonneg (dl' t - dl t), mul_pos (hApos t ht) hBpos]
  have hIoo : ∀ t ∈ Ioo 0 L, dl' t = dl t := fun t ht ↦ by
    have hle0 : E t ≤ E 0 := le_left_of_hasDerivAt_nonpos ht.1
      (hE_cont.mono (Icc_subset_Icc_right ht.2.le))
      (fun s hs ↦ (((hdiff s ⟨hs.1, hs.2.trans ht.2⟩).fun_sub
        (differentiableAt_const _)).fun_mul (hA_diff s) |>.fun_pow 2).hasDerivAt)
      (fun s hs ↦ hE_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
    have hφ0 : φ t = 0 := sq_eq_zero_iff.mp (le_antisymm (hE0 ▸ hle0) (sq_nonneg _))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hφ0).resolve_right (hApos t ht).ne')
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact sub_eq_zero.mp (eq_zero_at_zero_of_eqOn_Ioo Real.pi_pos
      ((hcont 0 ⟨le_rfl, Real.pi_pos.le⟩).sub continuousWithinAt_const)
      fun t ht ↦ by change dl' t - dl t = 0; rw [hIoo t ht, sub_self])
  · exact hIoo x ⟨hx_pos, hx.2⟩

/-- **Outer Newton sign discrepancy on `(I)` (`fracCauchy.tex:693`, `appendixCauchy2.tex:62,73`)**:
explicit 2D harmonic witness on `(0, π)` (`u†(x,y) = 1 - y/2 - (1/2) cos x exp(-y)`, `ℓ† ≡ 1`,
`γ ≡ 1`, `ℓ₀ ≡ 99/100`), proving `IsForwardImpedance`, `IsHoldAllCauchySol`, `IsNewtonStepImpedance`
for `dl ≡ 199/20000` (unique `C¹` solution with `φ(0) = 0` on `[0, π)`), failure of `φ' - a φ = b`
at `π/2`, and that `ℓ₀ + dl` moves strictly closer to `ℓ†` while `ℓ₀ - dl` moves strictly farther
away. -/
theorem newtonStepImpedance_outer_sign_erratum :
    let L : ℝ := Real.pi
    let ℓ_true : ℝ → ℝ := fun _ ↦ 1
    let ℓ₀ : ℝ → ℝ := fun _ ↦ 99 / 100
    let γ : ℝ → ℝ := fun _ ↦ 1
    let f : ℝ → ℝ := fun x ↦ 1 - (1 / 2) * Real.cos x
    let g : ℝ → ℝ := fun x ↦ -1 / 2 + (1 / 2) * Real.cos x
    let u₀ : ℝ × ℝ → ℝ := fun p ↦
      1 - p.2 / (199 / 100) - (1 / 2) * Real.cos p.1 * Real.exp (-p.2)
    let zbar : ℝ × ℝ → ℝ := fun p ↦
      1 - p.2 / 2 - (1 / 2) * Real.cos p.1 * Real.exp (-p.2)
    let dl : ℝ → ℝ := fun _ ↦ 199 / 20000
    IsForwardImpedance L ℓ₀ γ .neumann f u₀ ∧
    IsHoldAllCauchySol L 2 .neumann f g zbar ∧
    IsNewtonStepImpedance L ℓ₀ γ .neumann f g u₀ dl zbar ∧
    (∀ dl' : ℝ → ℝ, ContinuousOn dl' (Icc 0 L) →
      (∀ t ∈ Ioo 0 L, DifferentiableAt ℝ dl' t) →
      (∀ t ∈ Ioo 0 L, shapeImpedanceSec2G u₀ ℓ₀ γ dl' t = impedanceTraceSec2 zbar ℓ₀ γ t) →
      ∀ x ∈ Ico 0 L, dl' x = dl x) ∧
    (deriv (fun s ↦ dl s * coeffFrakA u₀ ℓ₀ γ s) (L / 2) -
        dl (L / 2) * coeffFrakB u₀ ℓ₀ γ (L / 2) ≠
      impedanceTraceSec2 zbar ℓ₀ γ (L / 2)) ∧
    (∀ x ∈ Ioo 0 L,
      |(ℓ₀ x + dl x) - ℓ_true x| < |ℓ₀ x - ℓ_true x| ∧
      |ℓ₀ x - ℓ_true x| < |(ℓ₀ x - dl x) - ℓ_true x|) := by
  intro L ℓ_true ℓ₀ γ f g u₀ zbar dl
  have hu₀_eq : u₀ = trigHarm (199 / 100) := rfl
  have hzbar_eq : zbar = trigHarm 2 := rfl
  have hℓ0' : ∀ s : ℝ, deriv ℓ₀ s = 0 := fun s ↦ (hasDerivAt_const s (99 / 100 : ℝ)).deriv
  have harc0 : ∀ s : ℝ, arclengthFactor ℓ₀ s = 1 := fun s ↦ by
    simp [arclengthFactor_def, hℓ0']
  have hA0 : ∀ s : ℝ, coeffFrakA u₀ ℓ₀ γ s = (1 / 2) * Real.sin s * Real.exp (-(99 / 100)) :=
    fun s ↦ by
      rw [coeffFrakA_def, hu₀_eq, partialX_trigHarm (199 / 100) (s, 99 / 100), hℓ0' s, harc0 s]
      dsimp [ℓ₀]; ring
  have hB0 : ∀ s : ℝ, coeffFrakB u₀ ℓ₀ γ s =
      100 / 199 - (1 / 2) * Real.cos s * Real.exp (-(99 / 100)) := fun s ↦ by
    rw [coeffFrakB_def, harc0 s, hu₀_eq, partialY_trigHarm (199 / 100) (s, 99 / 100)]
    have hq : (fun t ↦ deriv ℓ₀ t / arclengthFactor ℓ₀ t * γ t *
        trigHarm (199 / 100) (t, ℓ₀ t)) = fun _ ↦ 0 := by ext t; simp [hℓ0' t]
    rw [hq, deriv_const']; dsimp [ℓ₀, γ]; ring
  have hb0 : ∀ s : ℝ, impedanceTraceSec2 zbar ℓ₀ γ s = 1 / 200 := fun s ↦ by
    rw [impedanceTraceSec2_def, graphNormalDeriv_def, hzbar_eq,
      partialY_trigHarm 2 (s, 99 / 100), hℓ0' s, harc0 s]
    dsimp [trigHarm, ℓ₀, γ]; ring
  have hA_eq : coeffFrakA u₀ ℓ₀ γ = fun s ↦ (1 / 2) * Real.sin s * Real.exp (-(99 / 100)) :=
    funext hA0
  have hA_deriv : ∀ t : ℝ, HasDerivAt (coeffFrakA u₀ ℓ₀ γ)
      ((1 / 2) * Real.cos t * Real.exp (-(99 / 100))) t := fun t ↦ by
    rw [hA_eq]
    simpa using ((Real.hasDerivAt_sin t).const_mul (1 / 2 : ℝ)).mul_const (Real.exp (-(99 / 100)))
  have hG_dl' : ∀ (dl' : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ dl' t →
      shapeImpedanceSec2G u₀ ℓ₀ γ dl' t =
        deriv dl' t * ((1 / 2) * Real.sin t * Real.exp (-(99 / 100))) + dl' t * (100 / 199) := by
    intro dl' t hdt
    have hG := shapeImpedanceSec2G_eq_add ((trigHarm_contDiff (199 / 100)).contDiffAt)
      (planarLaplacian_trigHarm (199 / 100) (t, ℓ₀ t)) contDiffAt_const
      (differentiableAt_const (1 : ℝ)) hdt
    change shapeImpedanceSec2G u₀ ℓ₀ γ dl' t =
      deriv (fun s ↦ dl' s * coeffFrakA u₀ ℓ₀ γ s) t + dl' t * coeffFrakB u₀ ℓ₀ γ t at hG
    have hprod : deriv (fun s ↦ dl' s * coeffFrakA u₀ ℓ₀ γ s) t =
        deriv dl' t * coeffFrakA u₀ ℓ₀ γ t +
          dl' t * ((1 / 2) * Real.cos t * Real.exp (-(99 / 100))) :=
      (hdt.hasDerivAt.fun_mul (hA_deriv t)).deriv
    rw [hG, hprod, hA0 t, hB0 t]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isForwardImpedance_def, hu₀_eq]
    refine ⟨(trigHarm_contDiff _).continuous.continuousOn,
      by rw [isPlanarHarmonicOn_def]
         exact ⟨(trigHarm_contDiff _).contDiffOn, fun p _ ↦ planarLaplacian_trigHarm _ p⟩,
      fun x _ ↦ by dsimp [trigHarm, f]; simp, lateralBCZero_trigHarm L _ rfl ℓ₀, fun x _ ↦ ?_⟩
    rw [impedanceTraceSec2_def, graphNormalDeriv_def, partialY_trigHarm (199 / 100) (x, 99 / 100),
      hℓ0' x, harc0 x]
    dsimp [trigHarm, ℓ₀, γ]; ring
  · rw [isHoldAllCauchySol_def, hzbar_eq]
    exact ⟨(trigHarm_contDiff _).continuous.continuousOn,
      by rw [isPlanarHarmonicOn_def]
         exact ⟨(trigHarm_contDiff _).contDiffOn, fun p _ ↦ planarLaplacian_trigHarm _ p⟩,
      fun x _ ↦ by dsimp [trigHarm, f]; simp, lateralBCZero_trigHarm L _ rfl (fun _ ↦ 2),
      fun x _ ↦ by rw [partialY_trigHarm 2 (x, 0)]; dsimp [g]; simp⟩
  · rw [isNewtonStepImpedance_def, hzbar_eq]
    refine ⟨(trigHarm_contDiff _).continuous.continuousOn,
      by rw [isPlanarHarmonicOn_def]
         exact ⟨(trigHarm_contDiff _).contDiffOn, fun p _ ↦ planarLaplacian_trigHarm _ p⟩,
      fun x _ ↦ by dsimp [trigHarm, f]; simp, lateralBCZero_trigHarm L _ rfl ℓ₀,
      fun x _ ↦ by rw [partialY_trigHarm 2 (x, 0)]; dsimp [g]; simp, fun x _ ↦ ?_⟩
    rw [← hzbar_eq, hb0 x, hG_dl' dl x (differentiableAt_const _),
      show deriv dl x = 0 from (hasDerivAt_const x (199 / 20000 : ℝ)).deriv]
    dsimp [dl]; ring
  · intro dl' hcont hdiff hode x hx
    exact trigHarm_ode_unique dl' hcont hdiff
      (fun t ht ↦ by rw [← hG_dl' dl' t (hdiff t ht), hode t ht, hb0 t]) x hx
  · have hφ_eq : (fun s ↦ dl s * coeffFrakA u₀ ℓ₀ γ s) =
        fun s ↦ (199 / 20000 : ℝ) * ((1 / 2) * Real.sin s * Real.exp (-(99 / 100))) := by
      ext s; rw [hA0 s]
    have hd_mid : deriv (fun s ↦ dl s * coeffFrakA u₀ ℓ₀ γ s) (L / 2) = 0 := by
      rw [hφ_eq]
      have hd := (((Real.hasDerivAt_sin (L / 2)).const_mul (1 / 2 : ℝ)).mul_const
        (Real.exp (-(99 / 100)))).const_mul (199 / 20000 : ℝ)
      rw [hd.deriv]; simp [L, Real.cos_pi_div_two]
    have hB_mid : coeffFrakB u₀ ℓ₀ γ (L / 2) = 100 / 199 := by
      rw [hB0 (L / 2)]; simp [L, Real.cos_pi_div_two]
    rw [hd_mid, hB_mid, hb0 (L / 2)]; dsimp [dl]; norm_num
  · intro x _; dsimp [ℓ₀, dl, ℓ_true]; norm_num

/-- Cancellation identity at `x = 0` (`appendixCauchy2.tex:88–91`): when `ℓ'(0) = 0` and
`u_x(0, ℓ 0) = 0`, `deriv (coeffFrakA u ℓ γ) 0 + coeffFrakB u ℓ γ 0` equals
`u_{xx}(0, ℓ 0) + γ(0)^2 u(0, ℓ 0)` (the `±ℓ''(0) γ(0) u(0, ℓ 0)` terms cancel identically). -/
theorem deriv_coeffFrakA_add_coeffFrakB_at_zero {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ}
    (hu : ContDiffAt ℝ 2 u (0, ℓ 0)) (hℓ : ContDiffAt ℝ 2 ℓ 0) (hγ : DifferentiableAt ℝ γ 0)
    (hI0 : impedanceTraceSec2 u ℓ γ 0 = 0) (hℓ'0 : deriv ℓ 0 = 0) :
    deriv (coeffFrakA u ℓ γ) 0 + coeffFrakB u ℓ γ 0 =
      partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0) := by
  have hℓ1 : HasDerivAt ℓ (deriv ℓ 0) 0 :=
    ((hℓ.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hA := hasDerivAt_coeffFrakA hu hℓ1 (hasDerivAt_deriv_of_contDiffAt hℓ) hγ.hasDerivAt
  have hB := coeffFrakB_eq_expansion_of_impedance hI0
    ((hu.of_le one_le_two).differentiableAt one_ne_zero) hℓ hγ
  rw [hA.deriv, hB, hℓ'0]
  have harc0 : arclengthFactor ℓ 0 = 1 := by simp [arclengthFactor_def, hℓ'0]
  rw [harc0]; norm_num; ring

private theorem continuousAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (deriv f) x := by
  have hev : (fun s ↦ fderiv ℝ f s 1) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hf.eventually (by simp)] with s hs
    exact (hs.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
  exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp
    (hf.fderiv_right (m := 0) le_rfl).continuousAt).congr hev

private theorem continuousAt_deriv_deriv_of_nhds {ℓ : ℝ → ℝ}
    (hℓ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x) : ContinuousAt (deriv (deriv ℓ)) 0 := by
  have hev : (fun s ↦ fderiv ℝ (fderiv ℝ ℓ) s 1 1) =ᶠ[𝓝 0] deriv (deriv ℓ) := by
    filter_upwards [hℓ] with s hs
    have h1 : (fun t ↦ fderiv ℝ ℓ t 1) =ᶠ[𝓝 s] deriv ℓ := by
      filter_upwards [(hs.of_le one_le_two).eventually (by simp)] with t ht
      exact (ht.differentiableAt one_ne_zero).hasFDerivAt.hasDerivAt.deriv.symm
    have hfd : HasDerivAt (fun t ↦ fderiv ℝ ℓ t 1) (fderiv ℝ (fderiv ℝ ℓ) s 1 1) s :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasFDerivAt.comp s
        ((hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).hasDerivAt
    exact (hfd.congr_of_eventuallyEq h1).deriv.symm
  have hfd2 : ContinuousAt (fderiv ℝ (fderiv ℝ ℓ)) 0 :=
    ((hℓ.self_of_nhds.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  have happ : Continuous (fun L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) ↦ L 1 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) (1 : ℝ)).continuous
  exact (happ.continuousAt.comp hfd2).congr hev

private theorem continuousAt_coeffFrakB_of_nhds {u : ℝ × ℝ → ℝ} {ℓ γ : ℝ → ℝ}
    (hu : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x, ℓ x))
    (hℓ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x)
    (hγ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ x) :
    ContinuousAt (coeffFrakB u ℓ γ) 0 := by
  have hu0 := hu.self_of_nhds
  have hℓ0 := hℓ.self_of_nhds
  have hγ0 := hγ.self_of_nhds
  have hℓ'_cont : ContinuousAt (deriv ℓ) 0 := (hasDerivAt_deriv_of_contDiffAt hℓ0).continuousAt
  have hℓ''_cont : ContinuousAt (deriv (deriv ℓ)) 0 := continuousAt_deriv_deriv_of_nhds hℓ
  have hγ'_cont : ContinuousAt (deriv γ) 0 := continuousAt_deriv_of_contDiffAt hγ0
  have hgraph_cont : ContinuousAt (fun s : ℝ ↦ (s, ℓ s)) 0 :=
    continuousAt_id.prodMk hℓ0.continuousAt
  have hu_cont : ContinuousAt (fun s ↦ u (s, ℓ s)) 0 :=
    hu0.continuousAt.comp (f := fun s : ℝ ↦ (s, ℓ s)) hgraph_cont
  have hpx_cont : ContinuousAt (fun s ↦ partialX u (s, ℓ s)) 0 :=
    (partialX_continuousAt (hu0.of_le one_le_two)).comp (f := fun s : ℝ ↦ (s, ℓ s)) hgraph_cont
  have hpy_cont : ContinuousAt (fun s ↦ partialY u (s, ℓ s)) 0 :=
    (partialY_continuousAt (hu0.of_le one_le_two)).comp (f := fun s : ℝ ↦ (s, ℓ s)) hgraph_cont
  have harc_ne : arclengthFactor ℓ 0 ≠ 0 := (arclengthFactor_pos ℓ 0).ne'
  have harc_cont : ContinuousAt (arclengthFactor ℓ) 0 := by
    have hev : (fun s ↦ √(1 + deriv ℓ s ^ 2)) = arclengthFactor ℓ := by
      ext s; rw [arclengthFactor_def]
    rw [← hev]; fun_prop
  have hq_deriv_cont : ContinuousAt
      (fun s ↦ deriv (fun t ↦ deriv ℓ t / arclengthFactor ℓ t * γ t * u (t, ℓ t)) s) 0 := by
    have hev : (fun s ↦
        deriv (deriv ℓ) s / (1 + deriv ℓ s ^ 2) ^ ((3 : ℝ) / 2) * γ s * u (s, ℓ s) +
        deriv ℓ s / arclengthFactor ℓ s * deriv γ s * u (s, ℓ s) +
        deriv ℓ s / arclengthFactor ℓ s * γ s *
          (partialX u (s, ℓ s) + deriv ℓ s * partialY u (s, ℓ s))) =ᶠ[𝓝 0]
        fun s ↦ deriv (fun t ↦ deriv ℓ t / arclengthFactor ℓ t * γ t * u (t, ℓ t)) s := by
      filter_upwards [hu, hℓ, hγ] with s hus hℓs hγs
      exact (hasDerivAt_coeffFrakA_tail ((hus.of_le one_le_two).differentiableAt one_ne_zero)
        ((hℓs.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
        (hasDerivAt_deriv_of_contDiffAt hℓs)
        (hγs.differentiableAt one_ne_zero).hasDerivAt).deriv.symm
    have hpow_ne : (1 + deriv ℓ 0 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
    have hpow_cont : ContinuousAt (fun s ↦ (1 + deriv ℓ s ^ 2) ^ ((3 : ℝ) / 2)) 0 := by
      fun_prop (disch := positivity)
    exact ((((hℓ''_cont.div hpow_cont hpow_ne).mul hγ0.continuousAt).mul hu_cont).add
      (((hℓ'_cont.div harc_cont harc_ne).mul hγ'_cont).mul hu_cont)).add
      (((hℓ'_cont.div harc_cont harc_ne).mul hγ0.continuousAt).mul
        (hpx_cont.add (hℓ'_cont.mul hpy_cont))) |>.congr hev
  have hB_eq : coeffFrakB u ℓ γ = fun s ↦
      -arclengthFactor ℓ s * γ s * partialY u (s, ℓ s) +
        deriv (fun t ↦ deriv ℓ t / arclengthFactor ℓ t * γ t * u (t, ℓ t)) s := by
    ext s; rw [coeffFrakB_def]
  rw [hB_eq]
  exact ((harc_cont.neg.mul hγ0.continuousAt).mul hpy_cont).add hq_deriv_cont

private theorem tendsto_mul_coeffFrakA_div_of_ode {u : ℝ × ℝ → ℝ} {ℓ γ dl : ℝ → ℝ}
    {L₀ L_rhs : ℝ} (hu : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x, ℓ x))
    (hℓ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x)
    (hγ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ x)
    (hdl : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ dl x)
    (hA0_val : coeffFrakA u ℓ γ 0 = 0)
    (hA0_cont : ContinuousAt (coeffFrakA u ℓ γ) 0)
    (hdl_lim : Tendsto dl (𝓝[>] 0) (𝓝 L₀))
    (hφ_deriv_lim : Tendsto (fun t ↦ deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t)
      (𝓝[>] 0) (𝓝 L_rhs)) :
    Tendsto (fun x ↦ dl x * coeffFrakA u ℓ γ x / x) (𝓝[>] 0) (𝓝 L_rhs) := by
  let φ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else dl s * coeffFrakA u ℓ γ s
  have hφ_of_ne : ∀ {s : ℝ}, s ≠ 0 → φ s = dl s * coeffFrakA u ℓ γ s := fun hs ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim (hs h)
  have hφ0 : φ 0 = 0 := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
  rw [Metric.tendsto_nhdsWithin_nhds] at hφ_deriv_lim ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hφ_deriv_lim (ε / 2) (half_pos hε)
  have hev_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (t, ℓ t) ∧ ContDiffAt ℝ 2 ℓ t ∧
      ContDiffAt ℝ 1 γ t ∧ (t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ dl t) :=
    hu.and (hℓ.and (hγ.and (eventually_nhdsWithin_iff.mp hdl)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx_pos hx_dist ↦ ?_⟩
  have hx_gt : 0 < x := mem_Ioi.mp hx_pos
  have hx_lt1 : x < δ₁ := by
    have := lt_of_lt_of_le hx_dist (min_le_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hx_gt] at this
  have hx_lt2 : x < δ₂ := by
    have := lt_of_lt_of_le hx_dist (min_le_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hx_gt] at this
  have hgood : ∀ t ∈ Ioc 0 x, ContDiffAt ℝ 2 u (t, ℓ t) ∧ ContDiffAt ℝ 2 ℓ t ∧
      ContDiffAt ℝ 1 γ t ∧ DifferentiableAt ℝ dl t := fun t ht ↦ by
    have htd : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_lt hx_lt2
    obtain ⟨h1, h2, h3, h4⟩ := hδ₂ htd
    exact ⟨h1, h2, h3, h4 ht.1⟩
  have hA_diff_t : ∀ t ∈ Ioc 0 x, DifferentiableAt ℝ (coeffFrakA u ℓ γ) t := fun t ht ↦ by
    obtain ⟨hut, hℓt, hγt, _⟩ := hgood t ht
    exact (hasDerivAt_coeffFrakA hut
      ((hℓt.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
      (hasDerivAt_deriv_of_contDiffAt hℓt)
      (hγt.differentiableAt one_ne_zero).hasDerivAt).differentiableAt
  have hφ_cont : ContinuousOn φ (Icc 0 x) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [Metric.continuousWithinAt_iff]
      intro η hη
      have hlim0 : Tendsto (fun s ↦ dl s * coeffFrakA u ℓ γ s) (𝓝[>] 0) (𝓝 0) := by
        simpa [hA0_val] using hdl_lim.mul (hA0_cont.tendsto.mono_left nhdsWithin_le_nhds)
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 η hη
      refine ⟨ρ, hρ_pos, fun s hs hs_dist ↦ ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [hη]
      · rw [hφ_of_ne hs_pos.ne', hφ0]; exact hρ hs_pos hs_dist
    · obtain ⟨_, _, _, hdlt⟩ := hgood t ⟨ht_pos, ht.2⟩
      have hcont_t : ContinuousAt (fun s ↦ dl s * coeffFrakA u ℓ γ s) t :=
        hdlt.continuousAt.mul (hA_diff_t t ⟨ht_pos, ht.2⟩).continuousAt
      have hev_t : (fun s ↦ dl s * coeffFrakA u ℓ γ s) =ᶠ[𝓝 t] φ :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht_pos) fun s hs ↦
          (hφ_of_ne (mem_Ioi.mp hs).ne').symm
      exact (hcont_t.congr hev_t).continuousWithinAt
  have hφ_deriv : ∀ t ∈ Ioo 0 x,
      HasDerivAt φ (deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t) t := fun t ht ↦ by
    obtain ⟨_, _, _, hdlt⟩ := hgood t (Ioo_subset_Ioc_self ht)
    have hprod := (hdlt.fun_mul (hA_diff_t t (Ioo_subset_Ioc_self ht))).hasDerivAt
    have hev_t : (fun s ↦ dl s * coeffFrakA u ℓ γ s) =ᶠ[𝓝 t] φ :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦
        (hφ_of_ne (mem_Ioi.mp hs).ne').symm
    exact hprod.congr_of_eventuallyEq hev_t.symm
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t) hx_gt hφ_cont hφ_deriv
  rw [hφ_of_ne hx_gt.ne', hφ0, sub_zero, sub_zero] at hce
  have hc_dist : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc.2.trans hx_lt1
  have hc_close := hδ₁ hc.1 hc_dist
  rw [hce, Real.dist_eq] at hc_close
  rw [Real.dist_eq]
  exact lt_trans hc_close (half_lt_self hε)

/-- Exact L'Hôpital limit at `x = 0` (`appendixCauchy2.tex:80–91`): when `ℓ'(0) = 0`,
`u_x(0, ℓ 0) = 0`, and `dl` has right limit `L₀` as `x → 0⁺` solving `φ' + a φ = b` near `0⁺`,
`L₀ = b(0) / (u_{xx}(0, ℓ 0) + γ(0)^2 u(0, ℓ 0))`. -/
theorem lhopital_limit_left_bdry {u z : ℝ × ℝ → ℝ} {ℓ γ dl : ℝ → ℝ} {L₀ : ℝ}
    (hu : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x, ℓ x))
    (hlap : ∀ᶠ x in 𝓝 (0 : ℝ), planarLaplacian u (x, ℓ x) = 0)
    (hℓ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x)
    (hγ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ x)
    (hdl : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ dl x)
    (hI0 : impedanceTraceSec2 u ℓ γ 0 = 0) (hℓ'0 : deriv ℓ 0 = 0) (hux0 : partialX u (0, ℓ 0) = 0)
    (hdenom_ne : partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0) ≠ 0)
    (hb0 : Tendsto (impedanceTraceSec2 z ℓ γ) (𝓝[>] 0) (𝓝 (impedanceTraceSec2 z ℓ γ 0)))
    (hdl_lim : Tendsto dl (𝓝[>] 0) (𝓝 L₀))
    (hI_step : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      impedanceTraceSec2 z ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x) :
    L₀ = impedanceTraceSec2 z ℓ γ 0 / (partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0)) := by
  have hu0 := hu.self_of_nhds
  have hℓ0 := hℓ.self_of_nhds
  have hγ0 := hγ.self_of_nhds
  have hℓ1_0 : HasDerivAt ℓ (deriv ℓ 0) 0 :=
    ((hℓ0.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
  have hA0_deriv := hasDerivAt_coeffFrakA hu0 hℓ1_0 (hasDerivAt_deriv_of_contDiffAt hℓ0)
    (hγ0.differentiableAt one_ne_zero).hasDerivAt
  have hA0_val : coeffFrakA u ℓ γ 0 = 0 := by rw [coeffFrakA_def, hux0, hℓ'0]; ring
  have hcancel := deriv_coeffFrakA_add_coeffFrakB_at_zero hu0 hℓ0
    (hγ0.differentiableAt one_ne_zero) hI0 hℓ'0
  have hB_cont0 : ContinuousAt (coeffFrakB u ℓ γ) 0 := continuousAt_coeffFrakB_of_nhds hu hℓ hγ
  let L_rhs : ℝ := impedanceTraceSec2 z ℓ γ 0 - L₀ * coeffFrakB u ℓ γ 0
  have hφ_deriv_lim : Tendsto (fun t ↦ deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t)
      (𝓝[>] 0) (𝓝 L_rhs) := by
    have hev : (fun t ↦ deriv (fun s ↦ dl s * coeffFrakA u ℓ γ s) t) =ᶠ[𝓝[>] 0]
        fun t ↦ impedanceTraceSec2 z ℓ γ t - dl t * coeffFrakB u ℓ γ t := by
      filter_upwards [nhdsWithin_le_nhds hu, nhdsWithin_le_nhds hlap, nhdsWithin_le_nhds hℓ,
        nhdsWithin_le_nhds hγ, hdl, hI_step] with t hut hlapt hℓt hγt hdlt hIt
      have hG := shapeImpedanceSec2G_eq_add hut hlapt hℓt
        (hγt.differentiableAt one_ne_zero) hdlt
      linarith [hIt.trans hG]
    exact (hb0.sub (hdl_lim.mul (hB_cont0.tendsto.mono_left nhdsWithin_le_nhds))).congr' hev.symm
  have hφ_slope := tendsto_mul_coeffFrakA_div_of_ode hu hℓ hγ hdl hA0_val hA0_deriv.continuousAt
    hdl_lim hφ_deriv_lim
  have hA_slope : Tendsto (fun x ↦ coeffFrakA u ℓ γ x / x) (𝓝[>] 0)
      (𝓝 (deriv (coeffFrakA u ℓ γ) 0)) := by
    have hsl : Tendsto (slope (coeffFrakA u ℓ γ) 0) (𝓝[>] 0)
        (𝓝 (deriv (coeffFrakA u ℓ γ) 0)) := by
      have hsl' := (hasDerivAt_iff_tendsto_slope.mp hA0_deriv).mono_left
        (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt (mem_Ioi.mp hx))
      rwa [hA0_deriv.deriv]
    refine hsl.congr' (eventually_nhdsWithin_of_forall fun x _ ↦ ?_)
    rw [slope_def_field, hA0_val, sub_zero, sub_zero]
  have hprod_lim : Tendsto (fun x ↦ dl x * coeffFrakA u ℓ γ x / x) (𝓝[>] 0)
      (𝓝 (L₀ * deriv (coeffFrakA u ℓ γ) 0)) := by
    simpa [mul_div_assoc] using hdl_lim.mul hA_slope
  have hne_bot : (𝓝[>] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
  have heq_lim := tendsto_nhds_unique hprod_lim hφ_slope
  have hmul_eq : L₀ * (partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0)) =
      impedanceTraceSec2 z ℓ γ 0 := by
    rw [← hcancel]; dsimp [L_rhs] at heq_lim; linarith
  exact eq_div_of_mul_eq hdenom_ne hmul_eq

/-- **L'Hôpital denominator discrepancy (`appendixCauchy2.tex:90`)**:
smooth harmonic witness `u(x, y) = x^2 - y^2 + 3`, `ℓ(x) = 1 + x^2`, `z(x, y) = 2 * y`, `dl ≡ 1`,
and `γ(x) = (2 + 6 * x^2) / (arclengthFactor ℓ x * (2 - x^2 - x^4))` on `Ioo (-1) 1`, satisfying
`-Δu = 0`, `-Δz = 0`, `(I)` on `Ioo (-1) 1`, the Newton impedance equation everywhere, `ℓ'(0) = 0`,
`u_x(0, ℓ 0) = 0`, and `dl 0 = 1 = b(0) / (u_{xx}(0, ℓ 0) + γ(0)^2 u(0, ℓ 0))`, whereas the
misprinted denominator `u_{xx}(0, ℓ 0) + (ℓ''(0) γ(0) + γ(0)^2) u(0, ℓ 0)` gives `1 / 2 ≠ 1`. -/
theorem lhopital_denominator_erratum :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2 + 3
    let ℓ : ℝ → ℝ := fun x ↦ 1 + x ^ 2
    let γ : ℝ → ℝ := fun x ↦ (2 + 6 * x ^ 2) / (arclengthFactor ℓ x * (2 - x ^ 2 - x ^ 4))
    let z : ℝ × ℝ → ℝ := fun p ↦ 2 * p.2
    let dl : ℝ → ℝ := fun _ ↦ 1
    (∀ p : ℝ × ℝ, planarLaplacian u p = 0) ∧
    (∀ p : ℝ × ℝ, planarLaplacian z p = 0) ∧
    (∀ x ∈ Ioo (-1 : ℝ) 1, impedanceTraceSec2 u ℓ γ x = 0) ∧
    (∀ x : ℝ, impedanceTraceSec2 z ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x) ∧
    deriv ℓ 0 = 0 ∧
    partialX u (0, ℓ 0) = 0 ∧
    dl 0 = impedanceTraceSec2 z ℓ γ 0 / (partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0)) ∧
    dl 0 ≠ impedanceTraceSec2 z ℓ γ 0 /
      (partialXX u (0, ℓ 0) + (deriv (deriv ℓ) 0 * γ 0 + γ 0 ^ 2) * u (0, ℓ 0)) := by
  intro u ℓ γ z dl
  have hu_eq : u = quadHarm 3 := rfl
  have hℓd : ∀ s : ℝ, deriv ℓ s = 2 * s := fun s ↦ by
    exact ((hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id s).fun_pow 2)).congr_deriv
      (by dsimp; ring) |>.deriv
  have hℓdd : deriv (deriv ℓ) 0 = 2 := by
    rw [show deriv ℓ = fun s ↦ 2 * s from funext hℓd]
    exact ((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring) |>.deriv
  have hzx : ∀ p : ℝ × ℝ, partialX z p = 0 := fun p ↦ by
    rw [partialX_def]; exact (hasDerivAt_const p.1 (2 * p.2)).deriv
  have hzy : ∀ p : ℝ × ℝ, partialY z p = 2 := fun p ↦ by
    rw [partialY_def]
    exact ((hasDerivAt_id p.2).const_mul (2 : ℝ)).congr_deriv (by ring) |>.deriv
  have harc0 : arclengthFactor ℓ 0 = 1 := by simp [arclengthFactor_def, hℓd 0]
  have hγ0 : γ 0 = 1 := by dsimp [γ, ℓ]; rw [harc0]; norm_num
  have hℓ0 : ℓ 0 = 1 := by dsimp [ℓ]; norm_num
  refine ⟨fun p ↦ planarLaplacian_quadHarm 3 p,
    fun p ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, by simp [hℓd 0],
    by rw [hu_eq, partialX_quadHarm, hℓ0]; norm_num, ?_, ?_⟩
  · rw [planarLaplacian_def, partialXX_def, partialYY_def,
      show (fun x ↦ partialX z (x, p.2)) = fun _ ↦ 0 from funext fun x ↦ hzx (x, p.2),
      show (fun y ↦ partialY z (p.1, y)) = fun _ ↦ 2 from funext fun y ↦ hzy (p.1, y)]
    simp
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def, hu_eq,
      partialX_quadHarm, partialY_quadHarm, hℓd x]
    have harc_ne : arclengthFactor ℓ x ≠ 0 := (arclengthFactor_pos ℓ x).ne'
    have hden_pos : 0 < 2 - x ^ 2 - x ^ 4 := by
      have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    dsimp [γ, quadHarm]
    field_simp [harc_ne, hden_pos.ne']
    dsimp [ℓ]
    ring
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def, hzx, hzy, shapeImpedanceSec2G_def,
      show deriv dl x = 0 from (hasDerivAt_const x (1 : ℝ)).deriv,
      hu_eq, partialYY_quadHarm, partialXY_quadHarm, partialY_quadHarm]
    dsimp [z, dl, ℓ]; ring
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def, hzx, hzy, hℓd 0, harc0, hγ0,
      hu_eq, partialXX_quadHarm, hℓ0, show quadHarm 3 (0, 1) = 2 by dsimp [quadHarm]; norm_num]
    dsimp [z, ℓ]; norm_num
  · rw [impedanceTraceSec2_def, graphNormalDeriv_def, hzx, hzy, hℓd 0, harc0, hγ0,
      hu_eq, partialXX_quadHarm, hℓdd, hℓ0,
      show quadHarm 3 (0, 1) = 2 by dsimp [quadHarm]; norm_num]
    dsimp [z, ℓ]; norm_num

/-! ### 2. Remark 2.1: Uniqueness and Nonuniqueness (`fracCauchy.tex:707–725`) -/

private theorem eqOn_zero_of_linearised_cauchy {L : ℝ} {ℓ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hL : 0 < L) (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x)
    (hv_cont : ContinuousOn v (closure (subgraphDom L ℓ)))
    (hv_harm : IsPlanarHarmonicOn v (subgraphDom L ℓ))
    (hv_bot : ∀ x ∈ Ioo 0 L, v (x, 0) = 0)
    (hvx : ∀ x ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 vx₀))
    (hvy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0)) :
    EqOn v 0 (subgraphDom L ℓ) := by
  have hv_sub : ∀ x ∈ Ioo 0 L,
      (fun p : ℝ × ℝ ↦ partialX (v - 0) p) = fun p ↦ partialX v p := fun _ _ ↦ by
    ext p; rw [partialX_def, partialX_def]; simp
  have hvy_sub : ∀ x ∈ Ioo 0 L,
      (fun p : ℝ × ℝ ↦ partialY (v - 0) p) = fun p ↦ partialY v p := fun _ _ ↦ by
    ext p; rw [partialY_def, partialY_def]; simp
  exact harmonic_sub_eqOn_zero_of_bottom_cauchy hL hℓ hpos hv_harm
    (isPlanarHarmonicOn_const 0 (subgraphDom L ℓ)) hv_cont continuousOn_const hv_bot
    (fun x hx ↦ by simpa [hv_sub x hx] using hvx x hx)
    (fun x hx ↦ by simpa [hvy_sub x hx] using hvy x hx)

private theorem partial_eq_zero_on_graph_of_eqOn_zero {L x : ℝ} {ℓ : ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hx : x ∈ Ioo 0 L) (hℓ_cont : ContinuousAt ℓ x) (hℓ_pos : 0 < ℓ x)
    (hv_zero : EqOn v 0 (subgraphDom L ℓ)) (hv_cd : ContDiffAt ℝ 1 v (x, ℓ x)) :
    v (x, ℓ x) = 0 ∧ partialX v (x, ℓ x) = 0 ∧ partialY v (x, ℓ x) = 0 := by
  have hpx_cont : ContinuousAt (partialX v) (x, ℓ x) := partialX_continuousAt hv_cd
  have hpy_cont : ContinuousAt (partialY v) (x, ℓ x) := partialY_continuousAt hv_cd
  have hy_lim : Tendsto (fun n : ℕ ↦ ℓ x - ℓ x / ((n : ℝ) + 2)) atTop (𝓝 (ℓ x)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ℓ x / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hp_lim : Tendsto (fun n : ℕ ↦ (x, ℓ x - ℓ x / ((n : ℝ) + 2))) atTop (𝓝 (x, ℓ x)) :=
    tendsto_const_nhds.prodMk_nhds hy_lim
  have hy_in : ∀ n : ℕ, 0 < ℓ x - ℓ x / ((n : ℝ) + 2) ∧
      ℓ x - ℓ x / ((n : ℝ) + 2) < ℓ x := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < ℓ x / ((n : ℝ) + 2) := div_pos hℓ_pos (by positivity)
    have hdiv_lt : ℓ x / ((n : ℝ) + 2) < ℓ x := div_lt_self hℓ_pos (by linarith)
    exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self _ hdiv_pos⟩
  have hv_seq : ∀ n : ℕ, v (x, ℓ x - ℓ x / ((n : ℝ) + 2)) = 0 := fun n ↦
    hv_zero (mem_subgraphDom_iff.mpr ⟨hx, (hy_in n).1, (hy_in n).2⟩)
  have hpx_seq : ∀ n : ℕ, partialX v (x, ℓ x - ℓ x / ((n : ℝ) + 2)) = 0 := fun n ↦ by
    set yn := ℓ x - ℓ x / ((n : ℝ) + 2)
    have hgap : 0 < ℓ x - yn := sub_pos.mpr (hy_in n).2
    have hev_s : (fun s ↦ v (s, yn)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hx,
        hℓ_cont.eventually (Ioi_mem_nhds (sub_lt_self (ℓ x) (half_pos hgap)))] with s hs hℓs
      exact hv_zero (mem_subgraphDom_iff.mpr ⟨hs, (hy_in n).1, by linarith⟩)
    rw [partialX_def, hev_s.deriv_eq, deriv_const]
  have hpy_seq : ∀ n : ℕ, partialY v (x, ℓ x - ℓ x / ((n : ℝ) + 2)) = 0 := fun n ↦ by
    set yn := ℓ x - ℓ x / ((n : ℝ) + 2)
    have hev_y : (fun t ↦ v (x, t)) =ᶠ[𝓝 yn] fun _ ↦ 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds (hy_in n)] with t ht
      exact hv_zero (mem_subgraphDom_iff.mpr ⟨hx, ht.1, ht.2⟩)
    rw [partialY_def, hev_y.deriv_eq, deriv_const]
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (hv_cd.continuousAt.tendsto.comp hp_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hv_seq n).symm))
  · exact tendsto_nhds_unique (hpx_cont.tendsto.comp hp_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hpx_seq n).symm))
  · exact tendsto_nhds_unique (hpy_cont.tendsto.comp hp_lim)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hpy_seq n).symm))

/-- Neumann linearised nonuniqueness (`fracCauchy.tex:707–708`): if `v` solves `(FprimeCauchy2)`
`(N)` with `v_y(·, 0) = 0`, then `v ≡ 0` on `D(ℓ)` and `dl(x) u_x(x, ℓ(x))` has zero derivative
(hence is constant on `(0, L)`), which does not force `dl = 0`. -/
theorem linearisedNeumann_const_product {L : ℝ} {ℓ dl : ℝ → ℝ} {B : LateralBC}
    {u v : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ : ContinuousOn ℓ (Ioo 0 L)) (hpos : ∀ x ∈ Ioo 0 L, 0 < ℓ x)
    (hv : IsLinearisedNeumann L ℓ B u dl v)
    (hv_top_cd : ∀ x ∈ Ioo 0 L, ContDiffAt ℝ 1 v (x, ℓ x))
    (hvx : ∀ x ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 vx₀))
    (hvy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0))
    (hprod_diff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (fun s ↦ dl s * partialX u (s, ℓ s)) x) :
    (∀ x ∈ Ioo 0 L, deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x = 0) ∧
    (∀ x ∈ Ioo 0 L, ∀ y ∈ Ioo 0 L, dl x * partialX u (x, ℓ x) = dl y * partialX u (y, ℓ y)) := by
  rw [isLinearisedNeumann_def] at hv
  obtain ⟨hv_cont, hv_harm, hv_bot, _, hv_top⟩ := hv
  have hv0 := eqOn_zero_of_linearised_cauchy hL hℓ hpos hv_cont hv_harm hv_bot hvx hvy
  have hderiv0 : ∀ x ∈ Ioo 0 L, deriv (fun s ↦ dl s * partialX u (s, ℓ s)) x = 0 := fun x hx ↦ by
    obtain ⟨_, hpx, hpy⟩ := partial_eq_zero_on_graph_of_eqOn_zero hx
      (hℓ.continuousAt (isOpen_Ioo.mem_nhds hx)) (hpos x hx) hv0 (hv_top_cd x hx)
    rw [← hv_top x hx, graphNormalDeriv_def, hpx, hpy]; ring
  have hle : ∀ a ∈ Ioo 0 L, ∀ b ∈ Ioo 0 L, a ≤ b →
      dl a * partialX u (a, ℓ a) = dl b * partialX u (b, ℓ b) := fun a ha b hb hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hcont : ContinuousOn (fun s ↦ dl s * partialX u (s, ℓ s)) (Icc a b) := fun s hs ↦
        (hprod_diff s ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun s ↦ dl s * partialX u (s, ℓ s))
        (deriv (fun s ↦ dl s * partialX u (s, ℓ s))) hlt hcont
        (fun s hs ↦ (hprod_diff s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩).hasDerivAt)
      have hdc := hderiv0 c ⟨ha.1.trans hc.1, hc.2.trans hb.2⟩
      rw [hce, div_eq_zero_iff] at hdc
      exact (sub_eq_zero.mp (hdc.resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
  refine ⟨hderiv0, fun x hx y hy ↦ ?_⟩
  rcases le_total x y with h | h
  · exact hle x hx y hy h
  · exact (hle y hy x hx h).symm

/-- Explicit non-zero kernel witness `dl ≡ 1` for `F'(ℓ) dl = 0` in the `(N)` case when `u ≡ 1`. -/
theorem linearisedNeumann_const_counterexample {L : ℝ} (ℓ : ℝ → ℝ) :
    let u : ℝ × ℝ → ℝ := fun _ ↦ 1
    let dl : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ × ℝ → ℝ := fun _ ↦ 0
    IsForwardNeumann L ℓ .neumann (fun _ ↦ 1) u ∧
    IsLinearisedNeumann L ℓ .neumann u dl v ∧
    (∀ x ∈ Ioo 0 L, partialY v (x, 0) = 0) ∧
    (∀ x ∈ Ioo 0 L, dl x ≠ 0) := by
  intro u dl v
  refine ⟨?_, ?_, fun x _ ↦ partialY_const 0 (x, 0), fun _ _ ↦ one_ne_zero⟩
  · rw [isForwardNeumann_def]
    refine ⟨continuousOn_const, isPlanarHarmonicOn_const 1 _, fun _ _ ↦ rfl, ?_, fun x _ ↦ ?_⟩
    · rw [lateralBCZero_neumann]
      exact ⟨fun y _ ↦ (hasDerivAt_const 0 (1 : ℝ)).hasDerivWithinAt,
        fun y _ ↦ (hasDerivAt_const L (1 : ℝ)).hasDerivWithinAt⟩
    · rw [graphNormalDeriv_def, partialX_const, partialY_const]; ring
  · rw [isLinearisedNeumann_def]
    refine ⟨continuousOn_const, isPlanarHarmonicOn_const 0 _, fun _ _ ↦ rfl, ?_, fun x _ ↦ ?_⟩
    · rw [lateralBCZero_neumann]
      exact ⟨fun y _ ↦ (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt,
        fun y _ ↦ (hasDerivAt_const L (0 : ℝ)).hasDerivWithinAt⟩
    · rw [graphNormalDeriv_def, partialX_const, partialY_const,
        show (fun s ↦ dl s * partialX u (s, ℓ s)) = fun _ ↦ 0 from
          funext fun s ↦ by dsimp [u]; rw [partialX_const 1, mul_zero]]
      simp

/-- **Harmonicity discrepancy in the nonlinear `(N)` example (`fracCauchy.tex:709–710`)**:
the function `u(x, y) = sin(π x / L)` stated as a nonlinear `(N)` counterexample is NOT harmonic
(`-Δu = (π / L)^2 sin(π x / L) ≠ 0` at `x = L / 2`), and its true harmonic extension
`u_ext(x, y) = cosh(π y / L) sin(π x / L)` fails `∂_ν̃ u_ext = 0` on every horizontal line
`ℓ ≡ c > 0`. -/
theorem sin_not_harmonic_and_cosh_extension_erratum {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    let u : ℝ × ℝ → ℝ := fun p ↦ Real.sin (Real.pi * p.1 / L)
    let u_ext : ℝ × ℝ → ℝ := fun p ↦ Real.cosh (Real.pi * p.2 / L) * Real.sin (Real.pi * p.1 / L)
    planarLaplacian u (L / 2, c) = -(Real.pi / L) ^ 2 ∧
    planarLaplacian u (L / 2, c) ≠ 0 ∧
    (∀ p : ℝ × ℝ, planarLaplacian u_ext p = 0) ∧
    (∀ x : ℝ, u_ext (x, 0) = Real.sin (Real.pi * x / L)) ∧
    (∀ x : ℝ, partialY u_ext (x, 0) = 0) ∧
    lateralBCZero L (fun _ ↦ c) .dirichlet u_ext ∧
    graphNormalDeriv u_ext (fun _ ↦ c) (L / 2) = (Real.pi / L) * Real.sinh (Real.pi * c / L) ∧
    graphNormalDeriv u_ext (fun _ ↦ c) (L / 2) ≠ 0 := by
  intro u u_ext
  have hlin_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.pi * s / L) (Real.pi / L) t := fun t ↦ by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_mul Real.pi).div_const L
  have hsin_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sin (Real.pi * s / L))
      ((Real.pi / L) * Real.cos (Real.pi * t / L)) t := fun t ↦
    (hlin_d t).sin.congr_deriv (by ring)
  have hcos_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cos (Real.pi * s / L))
      (-(Real.pi / L) * Real.sin (Real.pi * t / L)) t := fun t ↦
    (hlin_d t).cos.congr_deriv (by ring)
  have hsinh_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.sinh (Real.pi * s / L))
      ((Real.pi / L) * Real.cosh (Real.pi * t / L)) t := fun t ↦
    (hlin_d t).sinh.congr_deriv (by ring)
  have hcosh_d : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.cosh (Real.pi * s / L))
      ((Real.pi / L) * Real.sinh (Real.pi * t / L)) t := fun t ↦
    (hlin_d t).cosh.congr_deriv (by ring)
  have hux : ∀ p : ℝ × ℝ, partialX u p = (Real.pi / L) * Real.cos (Real.pi * p.1 / L) := fun p ↦ by
    rw [partialX_def]; exact (hsin_d p.1).deriv
  have huxx : ∀ p : ℝ × ℝ, partialXX u p = -(Real.pi / L) ^ 2 * Real.sin (Real.pi * p.1 / L) :=
    fun p ↦ by
      rw [partialXX_def, show (fun x ↦ partialX u (x, p.2)) =
        fun x ↦ (Real.pi / L) * Real.cos (Real.pi * x / L) from funext fun x ↦ hux (x, p.2)]
      exact ((hcos_d p.1).const_mul (Real.pi / L)).congr_deriv (by ring) |>.deriv
  have huyy : ∀ p : ℝ × ℝ, partialYY u p = 0 := fun p ↦ by
    rw [partialYY_def, show (fun y ↦ partialY u (p.1, y)) = fun _ ↦ 0 from funext fun y ↦ by
      rw [partialY_def]; exact (hasDerivAt_const y (Real.sin (Real.pi * p.1 / L))).deriv]
    exact (hasDerivAt_const p.2 (0 : ℝ)).deriv
  have hext_x : ∀ p : ℝ × ℝ, partialX u_ext p =
      Real.cosh (Real.pi * p.2 / L) * ((Real.pi / L) * Real.cos (Real.pi * p.1 / L)) := fun p ↦ by
    rw [partialX_def]; exact ((hsin_d p.1).const_mul (Real.cosh (Real.pi * p.2 / L))).deriv
  have hext_y : ∀ p : ℝ × ℝ, partialY u_ext p =
      ((Real.pi / L) * Real.sinh (Real.pi * p.2 / L)) * Real.sin (Real.pi * p.1 / L) := fun p ↦ by
    rw [partialY_def]; exact ((hcosh_d p.2).mul_const (Real.sin (Real.pi * p.1 / L))).deriv
  have harg : Real.pi * (L / 2) / L = Real.pi / 2 := by field_simp [hL.ne']
  have hlap_mid : planarLaplacian u (L / 2, c) = -(Real.pi / L) ^ 2 := by
    rw [planarLaplacian_def, huxx, huyy, harg, Real.sin_pi_div_two]; ring
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hL
  refine ⟨hlap_mid, by rw [hlap_mid]; exact neg_ne_zero.mpr (pow_ne_zero 2 hpiL.ne'),
    fun p ↦ ?_, fun x ↦ by dsimp [u_ext]; simp, fun x ↦ by rw [hext_y]; simp, ?_, ?_, ?_⟩
  · rw [planarLaplacian_def, partialXX_def, partialYY_def,
      show (fun x ↦ partialX u_ext (x, p.2)) = fun x ↦
        Real.cosh (Real.pi * p.2 / L) * ((Real.pi / L) * Real.cos (Real.pi * x / L)) from
        funext fun x ↦ hext_x (x, p.2),
      show (fun y ↦ partialY u_ext (p.1, y)) = fun y ↦
        ((Real.pi / L) * Real.sinh (Real.pi * y / L)) * Real.sin (Real.pi * p.1 / L) from
        funext fun y ↦ hext_y (p.1, y)]
    have hdx := ((hcos_d p.1).const_mul (Real.pi / L)).const_mul (Real.cosh (Real.pi * p.2 / L))
    have hdy := ((hsinh_d p.2).const_mul (Real.pi / L)).mul_const (Real.sin (Real.pi * p.1 / L))
    rw [hdx.deriv, hdy.deriv]; ring
  · rw [lateralBCZero_dirichlet]
    refine ⟨fun y _ ↦ by dsimp [u_ext]; simp, fun y _ ↦ ?_⟩
    dsimp [u_ext]; rw [mul_div_cancel_right₀ Real.pi hL.ne', Real.sin_pi, mul_zero]
  · rw [graphNormalDeriv_def, hext_y, harg, Real.sin_pi_div_two,
      show deriv (fun _ : ℝ ↦ c) (L / 2) = 0 from (hasDerivAt_const (L / 2) c).deriv]
    ring
  · rw [graphNormalDeriv_def, hext_y, harg, Real.sin_pi_div_two,
      show deriv (fun _ : ℝ ↦ c) (L / 2) = 0 from (hasDerivAt_const (L / 2) c).deriv]
    have hsinh : 0 < Real.sinh (Real.pi * c / L) := Real.sinh_pos_iff.mpr (by positivity)
    linarith [mul_pos hpiL hsinh]

/-- **True harmonic nonlinear `(N)` nonuniqueness witness (`fracCauchy.tex:709–710`)**:
under lateral homogeneous Neumann boundary conditions `B = .neumann`, any nonzero constant
`u(x, y) ≡ c₀ ≠ 0` is harmonic on `ℝ²`, has `u_y(x, 0) = 0`, and solves `(forward)` `(N)` for
**every** positive curve `ℓ : ℝ → ℝ` (including all horizontal lines `ℓ ≡ c > 0`). -/
theorem const_harmonic_lateral_neumann_nonuniqueness {L c₀ : ℝ} (hc₀ : c₀ ≠ 0) (ℓ : ℝ → ℝ) :
    let u : ℝ × ℝ → ℝ := fun _ ↦ c₀
    IsForwardNeumann L ℓ .neumann (fun _ ↦ c₀) u ∧
    (∀ x ∈ Ioo 0 L, partialY u (x, 0) = 0) ∧
    u (L / 2, 0) ≠ 0 := by
  intro u
  rw [isForwardNeumann_def]
  refine ⟨⟨continuousOn_const, isPlanarHarmonicOn_const c₀ _, fun _ _ ↦ rfl, ?_,
    fun x _ ↦ ?_⟩, fun x _ ↦ partialY_const c₀ (x, 0), hc₀⟩
  · rw [lateralBCZero_neumann]
    exact ⟨fun y _ ↦ (hasDerivAt_const 0 c₀).hasDerivWithinAt,
      fun y _ ↦ (hasDerivAt_const L c₀).hasDerivWithinAt⟩
  · rw [graphNormalDeriv_def, partialX_const, partialY_const]; ring

/-- Dirichlet linearised uniqueness (`fracCauchy.tex:714–715`): if `u` solves `(forward)` in the
Dirichlet case with `f x₀ ≠ 0` at some `x₀ ∈ (0, L)`, then `u_y(·, ℓ)` cannot vanish on any
nonempty open subinterval `(a, b) ⊆ (0, L)` (via
`Complex.harmonic_eqOn_zero_of_cauchy_zero_on_graph`), so any continuous `dl` with `v` solving
`(FprimeCauchy2)` `(D)` and `v_y(·, 0) = 0` satisfies `dl = 0` on `(0, L)`. -/
theorem linearisedDirichlet_uniqueness {L : ℝ} {ℓ dl : ℝ → ℝ} {B : LateralBC} {f : ℝ → ℝ}
    {u v : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ_cd : ContDiffOn ℝ 1 ℓ (Ioo 0 L)) (hℓ_pos : ∀ x ∈ Ioo 0 L, 0 < ℓ x)
    (hu : IsForwardDirichlet L ℓ B f u)
    (hu_top_cd : ∀ x ∈ Ioo 0 L, ContDiffAt ℝ 1 u (x, ℓ x))
    (hx₀ : ∃ x₀ ∈ Ioo 0 L, f x₀ ≠ 0)
    (hv : IsLinearisedDirichlet L ℓ B u dl v)
    (hvx : ∀ x ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 vx₀))
    (hvy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0))
    (hdl_cont : ContinuousOn dl (Ioo 0 L)) :
    (∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo 0 L → ¬ ∀ x ∈ Ioo a b, partialY u (x, ℓ x) = 0) ∧
    (∀ x ∈ Ioo 0 L, dl x = 0) := by
  rw [isForwardDirichlet_def] at hu
  obtain ⟨hu_cont, hu_harm, hu_bot, _, hu_top⟩ := hu
  rw [isLinearisedDirichlet_def] at hv
  obtain ⟨hv_cont, hv_harm, hv_bot, _, hv_top⟩ := hv
  have hno_vanish : ∀ a b : ℝ, a < b → Ioo a b ⊆ Ioo 0 L →
      ¬ ∀ x ∈ Ioo a b, partialY u (x, ℓ x) = 0 := by
    intro a b hab hsub_Ioo huy0
    set a₁ : ℝ := (2 * a + b) / 3
    set b₁ : ℝ := (a + 2 * b) / 3
    have ha₁b₁ : a₁ < b₁ := by dsimp [a₁, b₁]; linarith
    have hIcc_sub : Icc a₁ b₁ ⊆ Ioo a b := fun x hx ↦
      ⟨by dsimp [a₁] at hx; linarith [hx.1], by dsimp [b₁] at hx; linarith [hx.2]⟩
    obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨a₁, left_mem_Icc.mpr ha₁b₁.le⟩ (hℓ_cd.continuousOn.mono (hIcc_sub.trans hsub_Ioo))
    set c : ℝ := ℓ xmin / 2
    have hxmin_pos : 0 < ℓ xmin := hℓ_pos xmin (hsub_Ioo (hIcc_sub hxmin_mem))
    have hc_pos : 0 < c := half_pos hxmin_pos
    have hc_lt : ∀ x ∈ Ioo a₁ b₁, c < ℓ x := fun x hx ↦ by
      have hle : ℓ xmin ≤ ℓ x := hxmin_min (Ioo_subset_Icc_self hx)
      dsimp [c]; linarith
    set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo a₁ b₁ ∧ c < p.2 ∧ p.2 < ℓ p.1}
    have hS_sub : S ⊆ subgraphDom L ℓ := fun p hp ↦
      mem_subgraphDom_iff.mpr ⟨hsub_Ioo (hIcc_sub (Ioo_subset_Icc_self hp.1)),
        hc_pos.trans hp.2.1, hp.2.2⟩
    have hu_harm_c := isPlanarHarmonicOn_to_complex hu_harm
    have hu_zero : EqOn u 0 (subgraphDom L ℓ) := by
      refine Complex.harmonic_eqOn_zero_of_cauchy_zero_on_graph (ux₀ := fun _ ↦ 0)
        (uy₀ := fun _ ↦ 0) ha₁b₁
        (hℓ_cd.mono (Ioo_subset_Icc_self.trans (hIcc_sub.trans hsub_Ioo))) hc_lt
        (isOpen_subgraphDom hℓ_cd.continuousOn)
        (isPreconnected_subgraphDom hℓ_cd.continuousOn hℓ_pos) hS_sub
        (by simpa [subgraphDom_def] using hu_harm_c.1)
        (fun p hp ↦ hu_harm_c.2 p (by simpa [subgraphDom_def] using hp))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ by simp)
      · have hx_L : x ∈ Ioo 0 L := hsub_Ioo (hIcc_sub (Ioo_subset_Icc_self hx))
        simpa [hu_top x hx_L] using (hu_top_cd x hx_L).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      · have hx_ab : x ∈ Ioo a b := hIcc_sub (Ioo_subset_Icc_self hx)
        have hx_L : x ∈ Ioo 0 L := hsub_Ioo hx_ab
        have hcd := hu_top_cd x hx_L
        have hℓ_at := hℓ_cd.contDiffAt (isOpen_Ioo.mem_nhds hx_L)
        have hcomp := hasDerivAt_u_comp_graph (hcd.differentiableAt one_ne_zero)
          (hℓ_at.differentiableAt one_ne_zero).hasDerivAt
        have hev_0 : (fun s ↦ u (s, ℓ s)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [isOpen_Ioo.mem_nhds hx_ab] with s hs
          exact hu_top s (hsub_Ioo hs)
        have hux_at : partialX u (x, ℓ x) = 0 := by
          have hd0 : partialX u (x, ℓ x) + deriv ℓ x * partialY u (x, ℓ x) = 0 := by
            rw [← hcomp.deriv, hev_0.deriv_eq, deriv_const]
          rw [huy0 x hx_ab, mul_zero, add_zero] at hd0; exact hd0
        have hlim : Tendsto (partialX u) (𝓝[S] (x, ℓ x)) (𝓝 0) := by
          rw [← hux_at]
          exact (partialX_continuousAt hcd).tendsto.mono_left nhdsWithin_le_nhds
        have hpx_eq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (t, p.2)) p.1) = partialX u := by
          ext p; rw [partialX_def]
        rwa [hpx_eq]
      · have hx_ab : x ∈ Ioo a b := hIcc_sub (Ioo_subset_Icc_self hx)
        have hx_L : x ∈ Ioo 0 L := hsub_Ioo hx_ab
        have hlim : Tendsto (partialY u) (𝓝[S] (x, ℓ x)) (𝓝 0) := by
          rw [← huy0 x hx_ab]
          exact (partialY_continuousAt (hu_top_cd x hx_L)).tendsto.mono_left nhdsWithin_le_nhds
        have hpy_eq : (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u (p.1, t)) p.2) = partialY u := by
          ext p; rw [partialY_def]
        rwa [hpy_eq]
    obtain ⟨x₀, hx₀_L, hf₀⟩ := hx₀
    have hcl := mem_closure_subgraphDom_of_Ioo hx₀_L (hℓ_pos x₀ hx₀_L) le_rfl
      (hℓ_pos x₀ hx₀_L).le
    have hu_cl := hu_zero.of_subset_closure hu_cont continuousOn_const subset_closure le_rfl hcl
    exact hf₀ ((hu_bot x₀ hx₀_L).symm.trans hu_cl)
  refine ⟨hno_vanish, fun x₁ hx₁ ↦ ?_⟩
  have hv0 := eqOn_zero_of_linearised_cauchy hL hℓ_cd.continuousOn hℓ_pos hv_cont hv_harm
    hv_bot hvx hvy
  by_contra hdl_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hdl_cont x₁ hx₁) |dl x₁|
    (abs_pos.mpr hdl_ne)
  set a : ℝ := max 0 (x₁ - δ / 2)
  set b : ℝ := min L (x₁ + δ / 2)
  have hab : a < b := lt_trans (max_lt hx₁.1 (by linarith)) (lt_min hx₁.2 (by linarith))
  have hsub : Ioo a b ⊆ Ioo 0 L := fun x hx ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
  refine hno_vanish a b hab hsub fun x hx ↦ ?_
  have hx_dist : dist x x₁ < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right 0 (x₁ - δ / 2)).trans_lt hx.1],
      by linarith [hx.2.trans_le (min_le_right L (x₁ + δ / 2))]⟩
  have hdlx : dl x ≠ 0 := by
    intro h0; have hc := hδ (hsub hx) hx_dist
    rw [Real.dist_eq, h0, zero_sub, abs_neg] at hc; exact lt_irrefl _ hc
  have hcl_top := mem_closure_subgraphDom_of_Ioo (hsub hx) (hℓ_pos x (hsub hx))
    (hℓ_pos x (hsub hx)).le le_rfl
  have hv_top_0 := hv0.of_subset_closure hv_cont continuousOn_const subset_closure le_rfl hcl_top
  have hrel := hv_top x (hsub hx)
  change v (x, ℓ x) = 0 at hv_top_0
  rw [hv_top_0] at hrel
  have hmul : partialY u (x, ℓ x) * dl x = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_right hdlx

private theorem forwardDirichlet_top_Icc {L : ℝ} {ℓ : ℝ → ℝ} {B : LateralBC} {f : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hL : 0 < L) (hℓ_cont : ContinuousOn ℓ (Icc 0 L))
    (hℓ_pos : ∀ x ∈ Icc 0 L, 0 < ℓ x) (hu : IsForwardDirichlet L ℓ B f u) :
    ∀ x ∈ Icc 0 L, u (x, ℓ x) = 0 := by
  rw [isForwardDirichlet_def] at hu
  obtain ⟨hu_cont, _, _, _, hu_top⟩ := hu
  intro x hx
  have hcont_top : ContinuousOn (fun t ↦ u (t, ℓ t)) (Icc 0 L) :=
    hu_cont.comp (continuousOn_id.prodMk hℓ_cont) fun t ht ↦
      mem_closure_subgraphDom_of_Icc hL hℓ_cont hℓ_pos ht (hℓ_pos t ht).le le_rfl
  have heq : EqOn (fun t ↦ u (t, ℓ t)) 0 (Ioo 0 L) := fun t ht ↦ hu_top t ht
  exact heq.of_subset_closure hcont_top continuousOn_const
    Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne]) hx

private theorem subgraphDom_min_subset {L : ℝ} {ℓ₁ ℓ₂ : ℝ → ℝ} :
    subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t)) ⊆ subgraphDom L ℓ₁ ∧
    subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t)) ⊆ subgraphDom L ℓ₂ :=
  ⟨fun _ hp ↦ by
    rw [mem_subgraphDom_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (min_le_left _ _)⟩,
   fun _ hp ↦ by
    rw [mem_subgraphDom_iff] at hp ⊢
    exact ⟨hp.1, hp.2.1, lt_of_lt_of_le hp.2.2 (min_le_right _ _)⟩⟩

private theorem forwardDirichlet_agree_min {L : ℝ} {ℓ₁ ℓ₂ f : ℝ → ℝ} {B : LateralBC}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁ : IsForwardDirichlet L ℓ₁ B f u₁) (hu₂ : IsForwardDirichlet L ℓ₂ B f u₂)
    (hux : ∀ x ∈ Ioo 0 L, ∃ ux₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 ux₀))
    (huy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 0)) :
    EqOn u₁ u₂ {p : ℝ × ℝ | p.1 ∈ Ioo 0 L ∧ 0 < p.2 ∧ p.2 < min (ℓ₁ p.1) (ℓ₂ p.1)} := by
  rw [isForwardDirichlet_def] at hu₁ hu₂
  obtain ⟨hu₁_cont, hu₁_harm, hu₁_bot, _, _⟩ := hu₁
  obtain ⟨hu₂_cont, hu₂_harm, hu₂_bot, _, _⟩ := hu₂
  rw [isPlanarHarmonicOn_def] at hu₁_harm hu₂_harm
  obtain ⟨hsub₁, hsub₂⟩ := subgraphDom_min_subset (L := L) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂)
  have hharm₁ : IsPlanarHarmonicOn u₁ (subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))) := by
    rw [isPlanarHarmonicOn_def]
    exact ⟨hu₁_harm.1.mono hsub₁, fun p hp ↦ hu₁_harm.2 p (hsub₁ hp)⟩
  have hharm₂ : IsPlanarHarmonicOn u₂ (subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))) := by
    rw [isPlanarHarmonicOn_def]
    exact ⟨hu₂_harm.1.mono hsub₂, fun p hp ↦ hu₂_harm.2 p (hsub₂ hp)⟩
  have hagree := harmonic_sub_eqOn_zero_of_bottom_cauchy hL
    (hℓ₁.inf hℓ₂ |>.mono Ioo_subset_Icc_self)
    (fun x hx ↦ lt_min (hpos₁ x (Ioo_subset_Icc_self hx)) (hpos₂ x (Ioo_subset_Icc_self hx)))
    hharm₁ hharm₂ (hu₁_cont.mono (closure_mono hsub₁)) (hu₂_cont.mono (closure_mono hsub₂))
    (fun x hx ↦ (hu₁_bot x hx).trans (hu₂_bot x hx).symm) hux huy
  simpa [subgraphDom_def] using hagree

/-- Full nonlinear `(D)` uniqueness under lateral Dirichlet conditions (`fracCauchy.tex:716`):
two `IsForwardDirichlet` solutions `(u₁, ℓ₁)` and `(u₂, ℓ₂)` with shared bottom Cauchy data
`(f, g)` (`f x₀ ≠ 0`) satisfy `ℓ₁ = ℓ₂` on `[0, L]`. -/
theorem nonlinearDirichlet_uniqueness_lateralDirichlet {L : ℝ} {ℓ₁ ℓ₂ f : ℝ → ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁ : IsForwardDirichlet L ℓ₁ .dirichlet f u₁)
    (hu₂ : IsForwardDirichlet L ℓ₂ .dirichlet f u₂)
    (hx₀ : ∃ x₀ ∈ Ioo 0 L, f x₀ ≠ 0)
    (hux : ∀ x ∈ Ioo 0 L, ∃ ux₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 ux₀))
    (huy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 0)) :
    ∀ x ∈ Icc 0 L, ℓ₁ x = ℓ₂ x := by
  have hagree := forwardDirichlet_agree_min hL hℓ₁ hℓ₂ hpos₁ hpos₂ hu₁ hu₂ hux huy
  have hu₁' := hu₁; rw [isForwardDirichlet_def] at hu₁'
  obtain ⟨hu₁_cont, hu₁_harm, hu₁_bot, hu₁_lat, _⟩ := hu₁'
  have hu₂' := hu₂; rw [isForwardDirichlet_def] at hu₂'
  obtain ⟨hu₂_cont, hu₂_harm, _, hu₂_lat, _⟩ := hu₂'
  have hwall : ∀ {ℓ : ℝ → ℝ} {u : ℝ × ℝ → ℝ},
      ContinuousOn ℓ (Icc 0 L) → (∀ x ∈ Icc 0 L, 0 < ℓ x) →
      ContinuousOn u (closure (subgraphDom L ℓ)) → lateralBCZero L ℓ .dirichlet u →
      (∀ y ∈ Icc 0 (ℓ 0), u (0, y) = 0) ∧ (∀ y ∈ Icc 0 (ℓ L), u (L, y) = 0) := by
    intro ℓ u hℓ hpos hu_c hlat_raw
    have hlat := (lateralBCZero_dirichlet L ℓ u).mp hlat_raw
    have hside : ∀ {x : ℝ}, x ∈ Icc 0 L → (∀ y ∈ Ioo 0 (ℓ x), u (x, y) = 0) →
        ∀ y ∈ Icc 0 (ℓ x), u (x, y) = 0 := fun {x} hx hIoo y hy ↦ by
      have hc : ContinuousOn (fun t ↦ u (x, t)) (Icc 0 (ℓ x)) :=
        hu_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
          mem_closure_subgraphDom_of_Icc hL hℓ hpos hx ht.1 ht.2
      have heq : EqOn (fun t ↦ u (x, t)) 0 (Ioo 0 (ℓ x)) := hIoo
      exact heq.of_subset_closure hc continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo (hpos _ hx).ne]) hy
    exact ⟨hside ⟨le_rfl, hL.le⟩ hlat.1, hside ⟨hL.le, le_rfl⟩ hlat.2⟩
  have hc₁ := isPlanarHarmonicOn_to_complex hu₁_harm
  have hc₂ := isPlanarHarmonicOn_to_complex hu₂_harm
  obtain ⟨x₀, hx₀, hf₀⟩ := hx₀
  exact Complex.eq_of_subgraph_harmonic_dirichlet hL hℓ₁ hℓ₂ hpos₁ hpos₂
    (by simpa [subgraphDom_def] using hu₁_cont) hc₁.1 hc₁.2
    (forwardDirichlet_top_Icc hL hℓ₁ hpos₁ hu₁)
    (hwall hℓ₁ hpos₁ hu₁_cont hu₁_lat).1 (hwall hℓ₁ hpos₁ hu₁_cont hu₁_lat).2
    (by simpa [subgraphDom_def] using hu₂_cont) hc₂.1 hc₂.2
    (forwardDirichlet_top_Icc hL hℓ₂ hpos₂ hu₂)
    (hwall hℓ₂ hpos₂ hu₂_cont hu₂_lat).1 (hwall hℓ₂ hpos₂ hu₂_cont hu₂_lat).2
    hagree ⟨x₀, hx₀, by rw [hu₁_bot x₀ hx₀]; exact hf₀⟩

/-- Full nonlinear `(D)` uniqueness under lateral Robin or Neumann conditions
(`fracCauchy.tex:717`): two `IsForwardDirichlet` solutions `(u₁, ℓ₁)` and `(u₂, ℓ₂)` with shared
bottom Cauchy data `(f, g)` (`f x₀ ≠ 0`) and dissipative lateral Robin (`γ₀, γ_L ≥ 0`, including
Neumann `γ₀ = γ_L = 0`) satisfy `ℓ₁ = ℓ₂` on `[0, L]`. -/
theorem nonlinearDirichlet_uniqueness_lateralRobin {L γ₀ γ_L : ℝ} {ℓ₁ ℓ₂ f : ℝ → ℝ}
    {u₁ u₂ : ℝ × ℝ → ℝ} (hL : 0 < L) (hγ₀ : 0 ≤ γ₀) (hγ_L : 0 ≤ γ_L)
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 L)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 L))
    (hpos₁ : ∀ x ∈ Icc 0 L, 0 < ℓ₁ x) (hpos₂ : ∀ x ∈ Icc 0 L, 0 < ℓ₂ x)
    (hu₁ : IsForwardDirichlet L ℓ₁ (.impedance (fun _ ↦ γ₀) (fun _ ↦ γ_L)) f u₁)
    (hu₂ : IsForwardDirichlet L ℓ₂ (.impedance (fun _ ↦ γ₀) (fun _ ↦ γ_L)) f u₂)
    (hx₀ : ∃ x₀ ∈ Ioo 0 L, f x₀ ≠ 0)
    (hux : ∀ x ∈ Ioo 0 L, ∃ ux₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 ux₀))
    (huy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY (u₁ - u₂) p)
        (𝓝[subgraphDom L (fun t ↦ min (ℓ₁ t) (ℓ₂ t))] (x, 0)) (𝓝 0)) :
    ∀ x ∈ Icc 0 L, ℓ₁ x = ℓ₂ x := by
  have hagree := forwardDirichlet_agree_min hL hℓ₁ hℓ₂ hpos₁ hpos₂ hu₁ hu₂ hux huy
  have hu₁' := hu₁; rw [isForwardDirichlet_def] at hu₁'
  obtain ⟨hu₁_cont, hu₁_harm, hu₁_bot, hu₁_lat, _⟩ := hu₁'
  have hu₂' := hu₂; rw [isForwardDirichlet_def] at hu₂'
  obtain ⟨hu₂_cont, hu₂_harm, _, hu₂_lat, _⟩ := hu₂'
  have hlat₁ := (lateralBCZero_impedance L ℓ₁ _ _ u₁).mp hu₁_lat
  have hlat₂ := (lateralBCZero_impedance L ℓ₂ _ _ u₂).mp hu₂_lat
  have hc₁ := isPlanarHarmonicOn_to_complex hu₁_harm
  have hc₂ := isPlanarHarmonicOn_to_complex hu₂_harm
  obtain ⟨x₀, hx₀, hf₀⟩ := hx₀
  exact Complex.eq_of_subgraph_harmonic_robin hL hγ₀ hγ_L hℓ₁ hℓ₂ hpos₁ hpos₂
    (by simpa [subgraphDom_def] using hu₁_cont) hc₁.1 hc₁.2
    (forwardDirichlet_top_Icc hL hℓ₁ hpos₁ hu₁) hlat₁.1 hlat₁.2
    (by simpa [subgraphDom_def] using hu₂_cont) hc₂.1 hc₂.2
    (forwardDirichlet_top_Icc hL hℓ₂ hpos₂ hu₂) hlat₂.1 hlat₂.2
    hagree ⟨x₀, hx₀, by rw [hu₁_bot x₀ hx₀]; exact hf₀⟩

/-- Impedance `(I)` left-boundary linearised uniqueness (`fracCauchy.tex:722–724`,
`appendixCauchy2.tex:71–76`): in the lateral Neumann compatibility case `ℓ'(0) = 0, u_x(0, ℓ 0) = 0`
with `u_{xx}(0, ℓ 0) + γ(0)^2 u(0, ℓ 0) ≠ 0`, any `dl` with right limit `L₀` at `0⁺` solving
`F'(ℓ) dl = 0` (`v` solving `IsLinearisedImpedance` with `v_y(·, 0) = 0`) satisfies `L₀ = 0`. -/
theorem linearisedImpedance_dl_zero_at_left {L L₀ : ℝ} {ℓ γ dl : ℝ → ℝ} {B : LateralBC}
    {u v : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hu : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x, ℓ x))
    (hlap : ∀ᶠ x in 𝓝 (0 : ℝ), planarLaplacian u (x, ℓ x) = 0)
    (hℓ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x)
    (hγ : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ x)
    (hℓ_on : ContinuousOn ℓ (Ioo 0 L)) (hℓ_pos : ∀ x ∈ Ioo 0 L, 0 < ℓ x)
    (hdl : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ dl x)
    (hI0 : impedanceTraceSec2 u ℓ γ 0 = 0) (hℓ'0 : deriv ℓ 0 = 0) (hux0 : partialX u (0, ℓ 0) = 0)
    (hdenom_ne : partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0) ≠ 0)
    (hv : IsLinearisedImpedance L ℓ γ B u dl v)
    (hv_top_cd : ∀ x ∈ Ioo 0 L, ContDiffAt ℝ 1 v (x, ℓ x))
    (hv_cont0 : ContinuousAt (impedanceTraceSec2 v ℓ γ) 0)
    (hvx : ∀ x ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 vx₀))
    (hvy : ∀ x ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (x, 0)) (𝓝 0))
    (hdl_lim : Tendsto dl (𝓝[>] 0) (𝓝 L₀)) :
    L₀ = 0 := by
  rw [isLinearisedImpedance_def] at hv
  obtain ⟨hv_cont, hv_harm, hv_bot, _, hv_top⟩ := hv
  have hv0 := eqOn_zero_of_linearised_cauchy hL hℓ_on hℓ_pos hv_cont hv_harm hv_bot hvx hvy
  have htr_zero : ∀ x ∈ Ioo 0 L, impedanceTraceSec2 v ℓ γ x = 0 := fun x hx ↦ by
    obtain ⟨hv_x, hpx, hpy⟩ := partial_eq_zero_on_graph_of_eqOn_zero hx
      (hℓ_on.continuousAt (isOpen_Ioo.mem_nhds hx)) (hℓ_pos x hx) hv0 (hv_top_cd x hx)
    rw [impedanceTraceSec2_def, graphNormalDeriv_def, hv_x, hpx, hpy]; ring
  have htr0 : impedanceTraceSec2 v ℓ γ 0 = 0 :=
    eq_zero_at_zero_of_eqOn_Ioo hL hv_cont0.continuousWithinAt htr_zero
  have hstep : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      impedanceTraceSec2 v ℓ γ x = shapeImpedanceSec2G u ℓ γ dl x := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Iio_mem_nhds hL) fun x hx hx0 ↦ hv_top x ?_)
    exact ⟨mem_Ioi.mp hx0, mem_Iio.mp hx⟩
  have hL₀ := lhopital_limit_left_bdry hu hlap hℓ hγ hdl hI0 hℓ'0 hux0 hdenom_ne
    (hv_cont0.tendsto.mono_left nhdsWithin_le_nhds) hdl_lim hstep
  rw [hL₀, htr0, zero_div]

/-- Impedance `(I)` interior linearised uniqueness (`fracCauchy.tex:722–724`): when `v` solves
`(FprimeCauchy2)` `(I)` with `v_y(·, 0) = 0`, `dl 0 = 0`, `coeffFrakA u ℓ γ ≠ 0` on `(0, x]`, and
`-coeffFrakB / coeffFrakA` bounded above on `(0, x)` (e.g. dissipative `coeffFrakA * coeffFrakB ≥ 0`
or nonvanishing `coeffFrakA` on `[0, x]`), `dl x = 0`. -/
theorem linearisedImpedance_uniqueness_of_dl_zero {L x M : ℝ} {ℓ γ dl : ℝ → ℝ}
    {B : LateralBC} {u v : ℝ × ℝ → ℝ} (hx0 : 0 < x) (hxL : x < L)
    (hu : ∀ t ∈ Ioo 0 x, ContDiffAt ℝ 2 u (t, ℓ t))
    (hlap : ∀ t ∈ Ioo 0 x, planarLaplacian u (t, ℓ t) = 0)
    (hℓ_on : ContinuousOn ℓ (Ioo 0 L)) (hℓ_pos : ∀ t ∈ Ioo 0 L, 0 < ℓ t)
    (hℓ_cd : ∀ t ∈ Ioo 0 x, ContDiffAt ℝ 2 ℓ t)
    (hγ : ∀ t ∈ Ioo 0 x, DifferentiableAt ℝ γ t)
    (hdl_cont : ContinuousOn dl (Icc 0 x)) (hdl_diff : ∀ t ∈ Ioo 0 x, DifferentiableAt ℝ dl t)
    (hdl0 : dl 0 = 0)
    (hA_cont : ContinuousOn (coeffFrakA u ℓ γ) (Icc 0 x))
    (hA_ne : ∀ t ∈ Ioc 0 x, coeffFrakA u ℓ γ t ≠ 0)
    (hbound : ∀ t ∈ Ioo 0 x, -(coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t) ≤ M)
    (hv : IsLinearisedImpedance L ℓ γ B u dl v)
    (hv_top_cd : ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 1 v (t, ℓ t))
    (hvx : ∀ t ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (t, 0)) (𝓝 vx₀))
    (hvy : ∀ t ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (t, 0)) (𝓝 0)) :
    dl x = 0 := by
  have hL : 0 < L := hx0.trans hxL
  rw [isLinearisedImpedance_def] at hv
  obtain ⟨hv_cont, hv_harm, hv_bot, _, hv_top⟩ := hv
  have hv0 := eqOn_zero_of_linearised_cauchy hL hℓ_on hℓ_pos hv_cont hv_harm hv_bot hvx hvy
  let φ : ℝ → ℝ := fun t ↦ dl t * coeffFrakA u ℓ γ t
  let E : ℝ → ℝ := fun t ↦ Real.exp (-2 * M * t) * φ t ^ 2
  have hE_cont : ContinuousOn E (Icc 0 x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hdl_cont.mul hA_cont).pow 2)
  have hE0 : E 0 = 0 := by simp [E, φ, hdl0]
  have hA_diff_t : ∀ t ∈ Ioo 0 x, DifferentiableAt ℝ (coeffFrakA u ℓ γ) t := fun t ht ↦
    (hasDerivAt_coeffFrakA (hu t ht)
      (((hℓ_cd t ht).of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
      (hasDerivAt_deriv_of_contDiffAt (hℓ_cd t ht))
      (hγ t ht).hasDerivAt).differentiableAt
  have hE_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt E
      (Real.exp (-2 * M * t) * (-2 * (M + coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t) * φ t ^ 2)) t :=
    fun t ht ↦ by
      have ht_L : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans hxL⟩
      obtain ⟨hv_t, hpx, hpy⟩ := partial_eq_zero_on_graph_of_eqOn_zero ht_L
        (hℓ_on.continuousAt (isOpen_Ioo.mem_nhds ht_L)) (hℓ_pos t ht_L) hv0 (hv_top_cd t ht_L)
      have hG0 : shapeImpedanceSec2G u ℓ γ dl t = 0 := by
        rw [← hv_top t ht_L, impedanceTraceSec2_def, graphNormalDeriv_def, hv_t, hpx, hpy]
        ring
      have hG := shapeImpedanceSec2G_eq_add (hu t ht) (hlap t ht) (hℓ_cd t ht)
        (hγ t ht) (hdl_diff t ht)
      have hφ_d := (hdl_diff t ht).hasDerivAt.fun_mul (hA_diff_t t ht).hasDerivAt
      have hAt : coeffFrakA u ℓ γ t ≠ 0 := hA_ne t (Ioo_subset_Ioc_self ht)
      have hφ' : deriv dl t * coeffFrakA u ℓ γ t + dl t * deriv (coeffFrakA u ℓ γ) t =
          -(coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t) * φ t := by
        have hsum : deriv dl t * coeffFrakA u ℓ γ t + dl t * deriv (coeffFrakA u ℓ γ) t +
            dl t * coeffFrakB u ℓ γ t = 0 := by
          rw [← hφ_d.deriv, ← hG]; exact hG0
        have hmul_eq : coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t * φ t =
            dl t * coeffFrakB u ℓ γ t := by
          dsimp [φ]; field_simp [hAt]
        linarith
      have hφ_d' : HasDerivAt φ (-(coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t) * φ t) t :=
        hφ_d.congr_deriv hφ'
      have hexp_d : HasDerivAt (fun s ↦ Real.exp (-2 * M * s))
          (Real.exp (-2 * M * t) * (-2 * M)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * M)).exp
      exact (hexp_d.fun_mul (hφ_d'.fun_pow 2)).congr_deriv (by ring)
  have hEx_le : E x ≤ E 0 := le_left_of_hasDerivAt_nonpos hx0 hE_cont hE_deriv fun c hc ↦ by
    have hmc : 0 ≤ M + coeffFrakB u ℓ γ c / coeffFrakA u ℓ γ c := by linarith [hbound c hc]
    have h1 : 0 ≤ (M + coeffFrakB u ℓ γ c / coeffFrakA u ℓ γ c) * φ c ^ 2 :=
      mul_nonneg hmc (sq_nonneg _)
    have hexp_pos : 0 < Real.exp (-2 * M * c) := Real.exp_pos _
    nlinarith
  have hEx0 : E x = 0 := le_antisymm (hE0 ▸ hEx_le)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hφx0 : φ x = 0 := by
    have hsq := (mul_eq_zero.mp hEx0).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.mp hsq
  exact (mul_eq_zero.mp hφx0).resolve_right (hA_ne x (right_mem_Ioc.mpr hx0))

/-- Full impedance `(I)` linearised uniqueness on `[0, L)` (`fracCauchy.tex:722–724`,
`appendixCauchy2.tex:71–76`): combining left-boundary L'Hôpital vanishing (`dl 0 = 0`) with
interior ODE uniqueness yields `dl = 0` on `[0, L)`. -/
theorem linearisedImpedance_uniqueness {L : ℝ} {ℓ γ dl : ℝ → ℝ} {B : LateralBC}
    {u v : ℝ × ℝ → ℝ} (hL : 0 < L)
    (hu_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (x, ℓ x))
    (hlap_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), planarLaplacian u (x, ℓ x) = 0)
    (hℓ_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ℓ x)
    (hγ_nhds : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 γ x)
    (hu_Ioo : ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 2 u (t, ℓ t))
    (hlap_Ioo : ∀ t ∈ Ioo 0 L, planarLaplacian u (t, ℓ t) = 0)
    (hℓ_on : ContinuousOn ℓ (Ioo 0 L)) (hℓ_pos : ∀ t ∈ Ioo 0 L, 0 < ℓ t)
    (hℓ_Ioo : ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 2 ℓ t)
    (hγ_Ioo : ∀ t ∈ Ioo 0 L, DifferentiableAt ℝ γ t)
    (hdl_cont : ContinuousOn dl (Icc 0 L)) (hdl_diff : ∀ t ∈ Ioo 0 L, DifferentiableAt ℝ dl t)
    (hI0 : impedanceTraceSec2 u ℓ γ 0 = 0) (hℓ'0 : deriv ℓ 0 = 0) (hux0 : partialX u (0, ℓ 0) = 0)
    (hdenom_ne : partialXX u (0, ℓ 0) + γ 0 ^ 2 * u (0, ℓ 0) ≠ 0)
    (hA_cont : ∀ x ∈ Ioo 0 L, ContinuousOn (coeffFrakA u ℓ γ) (Icc 0 x))
    (hA_ne : ∀ t ∈ Ioo 0 L, coeffFrakA u ℓ γ t ≠ 0)
    (hbound : ∀ x ∈ Ioo 0 L, ∃ M : ℝ, ∀ t ∈ Ioo 0 x, -(coeffFrakB u ℓ γ t / coeffFrakA u ℓ γ t) ≤ M)
    (hv : IsLinearisedImpedance L ℓ γ B u dl v)
    (hv_top_cd : ∀ t ∈ Ioo 0 L, ContDiffAt ℝ 1 v (t, ℓ t))
    (hv_cont0 : ContinuousAt (impedanceTraceSec2 v ℓ γ) 0)
    (hvx : ∀ t ∈ Ioo 0 L, ∃ vx₀ : ℝ,
      Tendsto (fun p : ℝ × ℝ ↦ partialX v p) (𝓝[subgraphDom L ℓ] (t, 0)) (𝓝 vx₀))
    (hvy : ∀ t ∈ Ioo 0 L,
      Tendsto (fun p : ℝ × ℝ ↦ partialY v p) (𝓝[subgraphDom L ℓ] (t, 0)) (𝓝 0)) :
    ∀ x ∈ Ico 0 L, dl x = 0 := by
  have hdl_nhds : ∀ᶠ x in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ dl x := by
    refine eventually_nhdsWithin_iff.mpr
      (Filter.eventually_of_mem (Iio_mem_nhds hL) fun x hx hx0 ↦ hdl_diff x ?_)
    exact ⟨mem_Ioi.mp hx0, mem_Iio.mp hx⟩
  have hdl0_lim : Tendsto dl (𝓝[>] 0) (𝓝 (dl 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hL]
    exact (hdl_cont 0 ⟨le_rfl, hL.le⟩).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
  have hdl0 : dl 0 = 0 := linearisedImpedance_dl_zero_at_left hL hu_nhds hlap_nhds hℓ_nhds hγ_nhds
    hℓ_on hℓ_pos hdl_nhds hI0 hℓ'0 hux0 hdenom_ne hv hv_top_cd hv_cont0 hvx hvy hdl0_lim
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact hdl0
  · obtain ⟨M, hM⟩ := hbound x ⟨hx_pos, hx.2⟩
    exact linearisedImpedance_uniqueness_of_dl_zero hx_pos hx.2
      (fun t ht ↦ hu_Ioo t ⟨ht.1, ht.2.trans hx.2⟩)
      (fun t ht ↦ hlap_Ioo t ⟨ht.1, ht.2.trans hx.2⟩)
      hℓ_on hℓ_pos
      (fun t ht ↦ hℓ_Ioo t ⟨ht.1, ht.2.trans hx.2⟩)
      (fun t ht ↦ hγ_Ioo t ⟨ht.1, ht.2.trans hx.2⟩)
      (hdl_cont.mono (Icc_subset_Icc_right hx.2.le))
      (fun t ht ↦ hdl_diff t ⟨ht.1, ht.2.trans hx.2⟩)
      hdl0 (hA_cont x ⟨hx_pos, hx.2⟩)
      (fun t ht ↦ hA_ne t ⟨ht.1, ht.2.trans_lt hx.2⟩)
      hM hv hv_top_cd hvx hvy

end Papers.arxiv_2309_13617
