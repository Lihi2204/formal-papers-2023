/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Papers.arxiv_2303_10997.SecondOrderODE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Schwarzian Derivative Characterization of Second-Order ODE Quotients

Formalization of the Schwarzian derivative characterization of ratios of solutions to the
second-order constant-coefficient linear ODE $F'' = \gamma F$ and the Möbius characterization of
vanishing Schwarzian derivative on nonempty open real intervals `Real.IsOpenInterval` for
`arXiv:2303.10997v1`, using standard Lean axioms.

## Main declarations

- `exists_sign_mul_deriv_pos`: sign constancy of a nonvanishing first derivative on an open
  interval.
- `exists_pos_sol_pair_of_schwarzian_eq`: existence of a linearly independent solution pair
  $(u, v)$ of $F'' = \gamma F$ with $v > 0$ and $f = u / v$ when $S(f) = -2\gamma$.
- `schwarzian_eq_neg_two_mul_iff`: equivalence between $f = u / v$ for solutions $u, v$ of
  $F'' = \gamma F$ with $v \ne 0$ and the third-order equation $S(f) = -2\gamma$.
- `schwarzian_eq_zero_iff_moebius`: characterization of $S(f) = 0$ on a nonempty open interval
  via nondegenerate real Möbius transformations.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 3: `schwarzian_eq_neg_two_mul_iff`,
    `exists_pos_sol_pair_of_schwarzian_eq`.
  - Section 3: `schwarzian_eq_zero_iff_moebius`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-- On a nonempty open interval `I`, a differentiable function with nonvanishing derivative has
constant derivative sign `ε ∈ {1, -1}` on `I`. -/
theorem exists_sign_mul_deriv_pos {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ I, 0 < ε * deriv f x := by
  rcases hI.deriv_pos_or_neg (hf.differentiableOn le_rfl) hf' with hpos | hneg
  · exact ⟨1, Or.inl rfl, fun x hx ↦ by simpa only [one_mul] using hpos x hx⟩
  · exact ⟨-1, Or.inr rfl, fun x hx ↦ by linarith [hneg x hx]⟩

private lemma iteratedDeriv_two_mul_on {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f v : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hv : DiffOrderOn 2 v I)
    {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv 2 (fun z ↦ f z * v z) x =
      iteratedDeriv 2 f x * v x + 2 * deriv f x * deriv v x + f x * iteratedDeriv 2 v x := by
  have hderiv_ev : deriv (fun z ↦ f z * v z) =ᶠ[𝓝 x]
      fun y ↦ deriv f y * v y + f y * deriv v y := by
    filter_upwards [isOpenInterval_mem_nhds hI hx] with y hy
    exact ((hf.hasDerivAt hI one_le_two hy).fun_mul
      (hv.hasDerivAt hI one_le_two hy)).deriv
  have hdd : HasDerivAt (fun y ↦ deriv f y * v y + f y * deriv v y)
      (iteratedDeriv 2 f x * v x + deriv f x * deriv v x +
        (deriv f x * deriv v x + f x * iteratedDeriv 2 v x)) x := by
    have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      simpa only [iteratedDeriv_one] using hf.iteratedDeriv_succ hI (k := 1) one_lt_two hx
    have hv1 : HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
      simpa only [iteratedDeriv_one] using hv.iteratedDeriv_succ hI (k := 1) one_lt_two hx
    exact (hf1.fun_mul (hv.hasDerivAt hI one_le_two hx)).add
      ((hf.hasDerivAt hI one_le_two hx).fun_mul hv1)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hdd.deriv]
  ring

private lemma hasDerivAt_deriv_of_eq_neg_half_mul {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f v : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ y ∈ I, deriv f y ≠ 0)
    (hv_diff : DifferentiableOn ℝ v I)
    (hdv : ∀ y ∈ I, deriv v y = -(1 / 2 : ℝ) * (iteratedDeriv 2 f y / deriv f y) * v y)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (deriv v) (-(1 / 2 : ℝ) * Dynamics.schwarzian f x * v x) x := by
  let w : ℝ → ℝ := fun y ↦ -(1 / 2 : ℝ) * (iteratedDeriv 2 f y / deriv f y) * v y
  have hev : deriv v =ᶠ[𝓝 x] w := Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) hdv
  have hf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x :=
    hf.iteratedDeriv_succ hI (k := 2) (by omega) hx
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    simpa only [iteratedDeriv_one] using hf.iteratedDeriv_succ hI (k := 1) (by omega) hx
  have hq : HasDerivAt (fun y ↦ iteratedDeriv 2 f y / deriv f y)
      ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x * iteratedDeriv 2 f x) /
        deriv f x ^ 2) x :=
    hf2.fun_div hf1 (hf' x hx)
  have hv_at : HasDerivAt v (-(1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) * v x) x := by
    rw [← hdv x hx]
    exact (hv_diff.differentiableAt (isOpenInterval_mem_nhds hI hx)).hasDerivAt
  have hw : HasDerivAt w (-(1 / 2 : ℝ) * Dynamics.schwarzian f x * v x) x := by
    refine ((hq.const_mul (-(1 / 2 : ℝ))).fun_mul hv_at).congr_deriv ?_
    rw [Dynamics.schwarzian_def]
    have hne : deriv f x ≠ 0 := hf' x hx
    field_simp
    ring
  exact hw.congr_of_eventuallyEq hev

private lemma hasDerivAt_rpow_neg_half_mul_deriv {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) {ε : ℝ} (hpos : ∀ y ∈ I, 0 < ε * deriv f y)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun y ↦ (ε * deriv f y) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) *
        (ε * deriv f x) ^ (-(1 / 2 : ℝ))) x := by
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    simpa only [iteratedDeriv_one] using hf.iteratedDeriv_succ hI (k := 1) (by omega) hx
  have hmul : HasDerivAt (fun y ↦ ε * deriv f y) (ε * iteratedDeriv 2 f x) x :=
    hf1.const_mul ε
  have hgx : 0 < ε * deriv f x := hpos x hx
  have hrpow := hmul.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hgx.ne')
  refine hrpow.congr_deriv ?_
  have hε : ε ≠ 0 := left_ne_zero_of_mul hgx.ne'
  have hfx : deriv f x ≠ 0 := right_ne_zero_of_mul hgx.ne'
  have hsub : (ε * deriv f x) ^ (-(1 / 2 : ℝ) - 1) =
      (ε * deriv f x) ^ (-(1 / 2 : ℝ)) * (ε * deriv f x)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hgx, Real.rpow_neg_one]
  rw [hsub]
  field_simp

/-- If `f` is three times differentiable with nonvanishing derivative on a nonempty open interval
`I` and `S(f) = -2 * γ` on `I`, then `f = u / v` on `I` for linearly independent solutions
`u, v` of `F'' = γ * F` on `I` with `v > 0` on `I`. -/
theorem exists_pos_sol_pair_of_schwarzian_eq {I : Set ℝ} (hI : Real.IsOpenInterval I) (γ : ℝ)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    (hS : ∀ x ∈ I, Dynamics.schwarzian f x = -2 * γ) :
    ∃ u v : ℝ → ℝ, IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
      (∀ x ∈ I, 0 < v x) ∧
      LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] ∧
      ∀ x ∈ I, f x = u x / v x := by
  obtain ⟨ε, -, hpos⟩ := exists_sign_mul_deriv_pos hI (hf.of_le (by omega)) hf'
  let v : ℝ → ℝ := fun x ↦ (ε * deriv f x) ^ (-(1 / 2 : ℝ))
  let u : ℝ → ℝ := fun x ↦ f x * v x
  have hv_pos : ∀ x ∈ I, 0 < v x := fun x hx ↦ Real.rpow_pos_of_pos (hpos x hx) _
  have hv_has : ∀ x ∈ I,
      HasDerivAt v (-(1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) * v x) x :=
    fun x hx ↦ hasDerivAt_rpow_neg_half_mul_deriv hI hf hpos hx
  have hv_diff : DifferentiableOn ℝ v I :=
    fun x hx ↦ (hv_has x hx).differentiableAt.differentiableWithinAt
  have hdv : ∀ x ∈ I, deriv v x = -(1 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) * v x :=
    fun x hx ↦ (hv_has x hx).deriv
  have hdv_has : ∀ x ∈ I, HasDerivAt (deriv v) (-(1 / 2 : ℝ) * Dynamics.schwarzian f x * v x) x :=
    fun x hx ↦ hasDerivAt_deriv_of_eq_neg_half_mul hI hf hf' hv_diff hdv hx
  have hv_diff2 : DiffOrderOn 2 v I := by
    rw [diffOrderOn_succ_succ_iff_deriv 0 v I, diffOrderOn_one_iff]
    exact ⟨hv_diff, fun x hx ↦ (hdv_has x hx).differentiableAt.differentiableWithinAt⟩
  have hv_ode : ∀ x ∈ I, iteratedDeriv 2 v x = γ * v x := fun x hx ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hdv_has x hx).deriv, hS x hx]
    ring
  have hv_sol : IsSecondOrderConstSolOn I γ v :=
    (isSecondOrderConstSolOn_iff I γ v).mpr ⟨hv_diff2, hv_ode⟩
  have hu_diff2 : DiffOrderOn 2 u I := (hf.of_le (by omega)).mul hI hv_diff2
  have hu_ode : ∀ x ∈ I, iteratedDeriv 2 u x = γ * u x := fun x hx ↦ by
    rw [iteratedDeriv_two_mul_on hI (hf.of_le (by omega)) hv_diff2 hx,
      hdv x hx, hv_ode x hx]
    have hne : deriv f x ≠ 0 := hf' x hx
    dsimp only [u]
    field_simp
    ring
  have hu_sol : IsSecondOrderConstSolOn I γ u :=
    (isSecondOrderConstSolOn_iff I γ u).mpr ⟨hu_diff2, hu_ode⟩
  have hli : LinearIndependent ℝ ![I.domRestrict u, I.domRestrict v] := by
    rw [linearIndependent_pair_iff_on]
    intro c₁ c₂ hcomb
    obtain ⟨x₀, hx₀⟩ := hI.nonempty
    have hfc : ∀ x ∈ I, c₁ * f x + c₂ = 0 := fun x hx ↦ by
      have hne : v x ≠ 0 := (hv_pos x hx).ne'
      have h0 := hcomb x hx
      dsimp only [u] at h0
      have h1 : (c₁ * f x + c₂) * v x = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_right hne
    have hev : (fun x ↦ c₁ * f x + c₂) =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx₀) hfc
    have hderiv0 : c₁ * deriv f x₀ = 0 := by
      have hd := ((hf.hasDerivAt hI (by omega) hx₀).const_mul c₁).add_const c₂
      rw [← hd.deriv, hev.deriv_eq, deriv_const]
    have hc₁ : c₁ = 0 := (mul_eq_zero.mp hderiv0).resolve_right (hf' x₀ hx₀)
    have hc₂ : c₂ = 0 := by
      have h0 := hfc x₀ hx₀
      rw [hc₁, zero_mul, zero_add] at h0
      exact h0
    exact ⟨hc₁, hc₂⟩
  refine ⟨u, v, hu_sol, hv_sol, hv_pos, hli, fun x hx ↦ ?_⟩
  dsimp only [u]
  rw [mul_div_cancel_right₀ _ (hv_pos x hx).ne']

/-- On a nonempty open interval `I`, a three times differentiable function `f` with nonvanishing
first derivative is a quotient `u / v` of solutions to `F'' = γ * F` with `v ≠ 0` on `I` if and
only if `S(f) = -2 * γ` on `I`. -/
theorem schwarzian_eq_neg_two_mul_iff {I : Set ℝ} (hI : Real.IsOpenInterval I) (γ : ℝ)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    (∃ u v : ℝ → ℝ, IsSecondOrderConstSolOn I γ u ∧ IsSecondOrderConstSolOn I γ v ∧
        (∀ x ∈ I, v x ≠ 0) ∧ ∀ x ∈ I, f x = u x / v x) ↔
      ∀ x ∈ I, Dynamics.schwarzian f x = -2 * γ := by
  constructor
  · rintro ⟨u, v, hu, hv, hv0, hfu⟩ x hx
    have heq : EqOn u (fun y ↦ f y * v y) I := fun y hy ↦ by
      dsimp only
      rw [hfu y hy, div_mul_cancel₀ _ (hv0 y hy)]
    have hdv : ∀ y ∈ I, deriv v y = -(1 / 2 : ℝ) * (iteratedDeriv 2 f y / deriv f y) * v y := by
      intro y hy
      have hu2 : iteratedDeriv 2 u y = iteratedDeriv 2 (fun z ↦ f z * v z) y :=
        eqOn_iteratedDeriv hI heq 2 hy
      rw [hu.iteratedDeriv_two_eq hy, heq hy,
        iteratedDeriv_two_mul_on hI (hf.of_le (by omega)) hv.diffOrderOn hy,
        hv.iteratedDeriv_two_eq hy] at hu2
      have hne : deriv f y ≠ 0 := hf' y hy
      have hlin : iteratedDeriv 2 f y * v y + 2 * deriv f y * deriv v y = 0 := by linarith
      field_simp
      linarith
    have hdv_has := hasDerivAt_deriv_of_eq_neg_half_mul hI hf hf'
      (hv.diffOrderOn.differentiableOn (by omega)) hdv hx
    have hv2 : γ * v x = -(1 / 2 : ℝ) * Dynamics.schwarzian f x * v x := by
      rw [← hv.iteratedDeriv_two_eq hx, iteratedDeriv_succ, iteratedDeriv_one, hdv_has.deriv]
    have hvx : v x ≠ 0 := hv0 x hx
    have hcancel : γ = -(1 / 2 : ℝ) * Dynamics.schwarzian f x :=
      mul_right_cancel₀ hvx (by linarith)
    linarith
  · intro hS
    obtain ⟨u, v, hu, hv, hv_pos, -, hfu⟩ :=
      exists_pos_sol_pair_of_schwarzian_eq hI γ hf hf' hS
    exact ⟨u, v, hu, hv, fun x hx ↦ (hv_pos x hx).ne', hfu⟩

/-- On a nonempty open interval `I`, a three times differentiable function `f` with nonvanishing
first derivative satisfies `S(f) = 0` on `I` if and only if `f(x) = (a * x + b) / (c * x + d)` on
`I` for constants `a, b, c, d` with `a * d ≠ b * c` and `c * x + d ≠ 0` on `I`. -/
theorem schwarzian_eq_zero_iff_moebius {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0) :
    (∀ x ∈ I, Dynamics.schwarzian f x = 0) ↔
      ∃ a b c d : ℝ, a * d ≠ b * c ∧ (∀ x ∈ I, c * x + d ≠ 0) ∧
        ∀ x ∈ I, f x = (a * x + b) / (c * x + d) := by
  constructor
  · intro hS
    obtain ⟨u, v, hu, hv, hv0, hfu⟩ := (schwarzian_eq_neg_two_mul_iff hI 0 hf hf').mpr
      fun x hx ↦ by simpa using hS x hx
    obtain ⟨a, b, huv⟩ := hu.eq_linear_comb hI
    obtain ⟨c, d, hvv⟩ := hv.eq_linear_comb hI
    have hden : ∀ x ∈ I, c * x + d ≠ 0 := fun x hx ↦ by
      have hvx : v x = c * x + d := by simpa [genSin_zero, genCos_zero] using hvv x hx
      exact hvx ▸ hv0 x hx
    have hmoeb : ∀ x ∈ I, f x = (a * x + b) / (c * x + d) := fun x hx ↦ by
      have hux : u x = a * x + b := by simpa [genSin_zero, genCos_zero] using huv x hx
      have hvx : v x = c * x + d := by simpa [genSin_zero, genCos_zero] using hvv x hx
      rw [hfu x hx, hux, hvx]
    obtain ⟨x₀, hx₀⟩ := hI.nonempty
    have hev : f =ᶠ[𝓝 x₀] fun x ↦ (a * x + b) / (c * x + d) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx₀) hmoeb
    have hdet : a * d ≠ b * c := by
      intro had
      have hd : deriv f x₀ = (a * d - b * c) / (c * x₀ + d) ^ 2 := by
        rw [hev.deriv_eq, Dynamics.deriv_moebius (hden x₀ hx₀)]
      rw [had, sub_self, zero_div] at hd
      exact hf' x₀ hx₀ hd
    exact ⟨a, b, c, d, hdet, hden, hmoeb⟩
  · rintro ⟨a, b, c, d, -, hden, hmoeb⟩ x hx
    have hev : f =ᶠ[𝓝 x] fun y ↦ (a * y + b) / (c * y + d) :=
      Filter.eventually_of_mem (isOpenInterval_mem_nhds hI hx) hmoeb
    rw [Dynamics.schwarzian_congr_nhds hev, Dynamics.schwarzian_moebius (hden x hx)]

end

end Papers.arxiv_2303_10997
