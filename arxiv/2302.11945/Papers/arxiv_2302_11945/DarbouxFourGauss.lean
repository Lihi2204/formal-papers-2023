module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v1), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Separation of Variables and Gauss Hypergeometric Solution for $D_{\mathrm{IV}}$

Separation of variables for `\eqref{eq:36}`, erratum counterexample for the line 696 ODE
parentheses, and Gauss hypergeometric ${}_2F_1$ solution on `(0, π)` (`arXiv:2302.11945v1`,
Section 3.4, lines 693–697).

## Main declarations

- `DarbouxFour.darbouxFour_separation_ode`: separation of `\eqref{eq:36}`.
- `DarbouxFour.erratum_darbouxFour_separated_ode_parens`: counterexample to the literal line 696
  parentheses `E (β - 2 α) cos u`.
- `DarbouxFour.darbouxFour_hypergeometric_ode_solution`: Gauss hypergeometric solution on `(0, π)`
  via `ordinaryHypergeometric_ode`.

## Source correspondence

* Section 3.4 (lines 693–697) of Marquette–Zhang–Zhang, `arXiv:2302.11945v1`.

## Formalization Notes

* Line 696: the separated $U$-ODE is printed with `E (β - 2 α) cos u` instead of
  `E (β - 2 α cos u)` (`erratum_darbouxFour_separated_ode_parens`).
-/

public section

namespace Papers.arxiv_2302_11945.DarbouxFour

section SeparationAndHypergeometric

open scoped ContDiff Topology

/-- Separation of variables for the 2D $D_{\mathrm{IV}}$ Schrödinger equation `\eqref{eq:36}`:
if $\Psi(u, v) = U(u) V(v)$ with $V'' = s V$ and
$\sin^2 u\, U''(u) + (s \sin^2 u + c_4 - E(\beta - 2\alpha\cos u)) U(u) = 0$,
then $\frac{\sin^2 u}{\beta - 2\alpha\cos u} (\partial_u^2 + \partial_v^2)\Psi +
\frac{c_4}{\beta - 2\alpha\cos u}\Psi = E \Psi$. -/
theorem darbouxFour_separation_ode {α β c₄ E s : ℝ} {U V : ℝ → ℝ}
    {u v : ℝ} (hden : β - 2 * α * Real.cos u ≠ 0)
    (hV2 : deriv (deriv V) v = s * V v)
    (hU : Real.sin u ^ 2 * deriv (deriv U) u +
      (s * Real.sin u ^ 2 + c₄ - E * (β - 2 * α * Real.cos u)) * U u = 0) :
    Real.sin u ^ 2 / (β - 2 * α * Real.cos u) *
        (deriv (deriv (fun x ↦ U x * V v)) u + deriv (deriv (fun y ↦ U u * V y)) v) +
      c₄ / (β - 2 * α * Real.cos u) * (U u * V v) = E * (U u * V v) := by
  have hdU : deriv (deriv (fun x ↦ U x * V v)) u = deriv (deriv U) u * V v := by
    rw [show deriv (fun x ↦ U x * V v) = fun x ↦ deriv U x * V v from
      funext fun _ ↦ deriv_mul_const_field (V v), deriv_mul_const_field]
  have hdV : deriv (deriv (fun y ↦ U u * V y)) v = U u * deriv (deriv V) v := by
    rw [show deriv (fun y ↦ U u * V y) = fun y ↦ U u * deriv V y from
      funext fun _ ↦ deriv_const_mul_field (U u), deriv_const_mul_field]
  rw [hdU, hdV, hV2]
  have hmul : (Real.sin u ^ 2 * deriv (deriv U) u +
      (s * Real.sin u ^ 2 + c₄ - E * (β - 2 * α * Real.cos u)) * U u) * V v = 0 := by
    rw [hU, zero_mul]
  field_simp [hden]
  linear_combination hmul

/-- Counterexample showing that the literal parenthesization in Section 3.4 (line 696 of
`arXiv:2302.11945v1`),
`sin^2 u * U'' - [(E * (β - 2 * α) * cos u - c₄) - s * sin^2 u] * U = 0`, disagrees with the
true separated ODE at `(α = 1, β = 1, c₄ = 0, E = 1, s = 0, u = π / 2)` for `U = 1`. -/
theorem erratum_darbouxFour_separated_ode_parens :
    let α : ℝ := 1
    let β : ℝ := 1
    let c₄ : ℝ := 0
    let E : ℝ := 1
    let s : ℝ := 0
    let u : ℝ := Real.pi / 2
    let U : ℝ → ℝ := fun _ ↦ 1
    (Real.sin u ^ 2 * deriv (deriv U) u -
        ((E * (β - 2 * α) * Real.cos u - c₄) - s * Real.sin u ^ 2) * U u = 0) ≠
      (Real.sin u ^ 2 * deriv (deriv U) u +
        (s * Real.sin u ^ 2 + c₄ - E * (β - 2 * α * Real.cos u)) * U u = 0) := by
  intro α β c₄ E s u U heq
  have hd2 : deriv (deriv U) u = 0 := by
    dsimp only [U]
    rw [deriv_const', deriv_const']
  have hpaper : Real.sin u ^ 2 * deriv (deriv U) u -
      ((E * (β - 2 * α) * Real.cos u - c₄) - s * Real.sin u ^ 2) * U u = 0 := by
    rw [hd2]
    dsimp only [α, β, c₄, E, s, u, U]
    norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two]
  have htrue : Real.sin u ^ 2 * deriv (deriv U) u +
      (s * Real.sin u ^ 2 + c₄ - E * (β - 2 * α * Real.cos u)) * U u = 0 :=
    heq ▸ hpaper
  rw [hd2] at htrue
  dsimp only [α, β, c₄, E, s, u, U] at htrue
  norm_num [Real.sin_pi_div_two, Real.cos_pi_div_two] at htrue

private lemma hasDerivAt_gauss_profile {a b c A B : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let F := ordinaryHypergeometric a b c
    let f := fun x : ℝ ↦ x ^ A * (1 - x) ^ B * F x
    HasDerivAt f
      ((A * t ^ (A - 1) * (1 - t) ^ B - B * t ^ A * (1 - t) ^ (B - 1)) * F t +
        t ^ A * (1 - t) ^ B * deriv F t) t := by
  intro F f
  have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hA : HasDerivAt (fun x : ℝ ↦ x ^ A) (A * t ^ (A - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hB : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ B) (-B * (1 - t) ^ (B - 1)) t := by
    refine ((Real.hasDerivAt_rpow_const (p := B) (Or.inl (sub_pos.mpr ht1).ne')).comp t
      ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
    ring
  have hF : HasDerivAt F (deriv F t) t := by
    have hd := hasDerivAt_ordinaryHypergeometric a b hc ht_norm
    rw [hd.deriv]; exact hd
  have hAB : HasDerivAt (fun x : ℝ ↦ x ^ A * (1 - x) ^ B)
      (A * t ^ (A - 1) * (1 - t) ^ B - B * t ^ A * (1 - t) ^ (B - 1)) t := by
    refine (hA.mul hB).congr_deriv ?_; ring
  refine (hAB.mul hF).congr_deriv ?_; ring

private lemma gauss_profile_ode {α β c₄ E s A B r_s : ℝ}
    (hc : ∀ n : ℕ, (2 * A + 1 / 2) + n ≠ 0)
    (hA : A ^ 2 - A / 2 = (E * (β - 2 * α) - c₄) / 4)
    (hB : B ^ 2 - B / 2 = (E * (β + 2 * α) - c₄) / 4)
    (hs : r_s ^ 2 = s) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let a := A + B + r_s
    let b := A + B - r_s
    let c := 2 * A + 1 / 2
    let f := fun x : ℝ ↦ x ^ A * (1 - x) ^ B * ordinaryHypergeometric a b c x
    HasDerivAt (deriv f) (deriv (deriv f) t) t ∧
      4 * t * (1 - t) * deriv (deriv f) t + 2 * (1 - 2 * t) * deriv f t +
        (4 * s + (c₄ - E * (β - 2 * α + 4 * α * t)) / (t * (1 - t))) * f t = 0 := by
  intro a b c f
  have ht_ne : t ≠ 0 := ht0.ne'
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have h1t_ne : 1 - t ≠ 0 := h1t.ne'
  have ht_norm : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  let F : ℝ → ℝ := ordinaryHypergeometric a b c
  have hode := ordinaryHypergeometric_ode a b hc ht_norm
  change t * (1 - t) * deriv (deriv F) t + (c - (a + b + 1) * t) * deriv F t - a * b * F t = 0
    at hode
  let g1 : ℝ → ℝ := fun x ↦
    (A * x ^ (A - 1) * (1 - x) ^ B - B * x ^ A * (1 - x) ^ (B - 1)) * F x +
      x ^ A * (1 - x) ^ B * deriv F x
  have hg1 : deriv f =ᶠ[𝓝 t] g1 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with x hx
    exact (hasDerivAt_gauss_profile hc hx.1 hx.2).deriv
  have hg1_deriv : HasDerivAt g1
      ((A * (A - 1) * t ^ (A - 2) * (1 - t) ^ B -
          2 * A * B * t ^ (A - 1) * (1 - t) ^ (B - 1) +
          B * (B - 1) * t ^ A * (1 - t) ^ (B - 2)) * F t +
        2 * (A * t ^ (A - 1) * (1 - t) ^ B - B * t ^ A * (1 - t) ^ (B - 1)) * deriv F t +
        t ^ A * (1 - t) ^ B * deriv (deriv F) t) t := by
    have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
      convert hc (n + 1) using 1
      dsimp only [c]
      push_cast
      ring
    have hF : HasDerivAt F (deriv F t) t := by
      have hd := hasDerivAt_ordinaryHypergeometric a b hc ht_norm
      rw [hd.deriv]; exact hd
    have hdF_ev : deriv F =ᶠ[𝓝 t]
        fun x ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with x hx
      exact deriv_ordinaryHypergeometric a b hc
        (by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
    have hdF : HasDerivAt (deriv F) (deriv (deriv F) t) t := by
      have hh := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 ht_norm).const_mul
        (a * b / c)).congr_of_eventuallyEq hdF_ev
      rw [hh.deriv]; exact hh
    have hA : HasDerivAt (fun x : ℝ ↦ x ^ A) (A * t ^ (A - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht_ne)
    have hA1 : HasDerivAt (fun x : ℝ ↦ x ^ (A - 1)) ((A - 1) * t ^ (A - 2)) t := by
      refine (Real.hasDerivAt_rpow_const (x := t) (p := A - 1) (Or.inl ht_ne)).congr_deriv ?_
      rw [show A - 1 - 1 = A - 2 by ring]
    have hB : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ B) (-B * (1 - t) ^ (B - 1)) t := by
      refine ((Real.hasDerivAt_rpow_const (p := B) (Or.inl h1t_ne)).comp t
        ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
      ring
    have hB1 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (B - 1))
        (-(B - 1) * (1 - t) ^ (B - 2)) t := by
      refine ((Real.hasDerivAt_rpow_const (p := B - 1) (Or.inl h1t_ne)).comp t
        ((hasDerivAt_id t).const_sub 1)).congr_deriv ?_
      rw [show B - 1 - 1 = B - 2 by ring]; ring
    have hAB : HasDerivAt (fun x : ℝ ↦ x ^ A * (1 - x) ^ B)
        (A * t ^ (A - 1) * (1 - t) ^ B - B * t ^ A * (1 - t) ^ (B - 1)) t := by
      refine (hA.mul hB).congr_deriv ?_; ring
    have hW1 : HasDerivAt (fun x : ℝ ↦ A * x ^ (A - 1) * (1 - x) ^ B)
        (A * ((A - 1) * t ^ (A - 2)) * (1 - t) ^ B +
          A * t ^ (A - 1) * (-B * (1 - t) ^ (B - 1))) t := by
      refine ((hA1.const_mul A).mul hB).congr_deriv ?_; ring
    have hW2 : HasDerivAt (fun x : ℝ ↦ B * x ^ A * (1 - x) ^ (B - 1))
        (B * (A * t ^ (A - 1)) * (1 - t) ^ (B - 1) +
          B * t ^ A * (-(B - 1) * (1 - t) ^ (B - 2))) t := by
      refine ((hA.const_mul B).mul hB1).congr_deriv ?_; ring
    refine (((hW1.sub hW2).mul hF).add (hAB.mul hdF)).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hderiv_df : HasDerivAt (deriv f) (deriv (deriv f) t) t := by
    have hh := hg1_deriv.congr_of_eventuallyEq hg1
    rw [hh.deriv]; exact hh
  refine ⟨hderiv_df, ?_⟩
  have hP1 : t ^ (A - 1) = t ^ A / t := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one, div_eq_mul_inv]
  have hP2 : t ^ (A - 2) = t ^ A / t ^ 2 := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg ht0.le 2, Real.rpow_two, div_eq_mul_inv]
  have hQ1 : (1 - t) ^ (B - 1) = (1 - t) ^ B / (1 - t) := by
    rw [sub_eq_add_neg B 1, Real.rpow_add h1t, Real.rpow_neg_one, div_eq_mul_inv]
  have hQ2 : (1 - t) ^ (B - 2) = (1 - t) ^ B / (1 - t) ^ 2 := by
    rw [sub_eq_add_neg B 2, Real.rpow_add h1t, Real.rpow_neg h1t.le 2, Real.rpow_two,
      div_eq_mul_inv]
  rw [hg1.eq_of_nhds, hg1.deriv_eq, hg1_deriv.deriv]
  dsimp only [g1, f]
  rw [hP1, hP2, hQ1, hQ2]
  field_simp [ht_ne, h1t_ne]
  have hlin : (4 * t * (1 - t) * (t ^ A * (1 - t) ^ B)) *
      (t * (1 - t) * deriv (deriv F) t + (c - (a + b + 1) * t) * deriv F t - a * b * F t) +
      (t ^ A * (1 - t) ^ B * (1 - t) * F t) * (4 * A ^ 2 - 2 * A - (E * (β - 2 * α) - c₄)) +
      (t ^ A * (1 - t) ^ B * t * F t) * (4 * B ^ 2 - 2 * B - (E * (β + 2 * α) - c₄)) -
      (4 * t * (1 - t) * t ^ A * (1 - t) ^ B * F t) * (r_s ^ 2 - s) = 0 := by
    have h1 : 4 * A ^ 2 - 2 * A - (E * (β - 2 * α) - c₄) = 0 := by linarith [hA]
    have h2 : 4 * B ^ 2 - 2 * B - (E * (β + 2 * α) - c₄) = 0 := by linarith [hB]
    have h3 : r_s ^ 2 - s = 0 := sub_eq_zero.mpr hs
    rw [hode, h1, h2, h3]
    ring
  dsimp only [a, b, c] at hlin
  linear_combination hlin

/-- Gauss hypergeometric solution to the separated $D_{\mathrm{IV}}$ ODE for `u ∈ Set.Ioo 0 Real.pi`
(Section 3.4, lines 696–697):
for parameters `α β c₄ E s A B r_s : ℝ` satisfying
`A^2 - A/2 = (E*(β - 2*α) - c₄)/4`, `B^2 - B/2 = (E*(β + 2*α) - c₄)/4`, `r_s^2 = s`, and
`∀ n : ℕ, 2 * A + 1 / 2 + n ≠ 0`, the function
`U u = sin(u/2)^(2A) cos(u/2)^(2B) ₂F₁(A + B + r_s, A + B - r_s; 2A + 1/2; sin(u/2)^2)`
satisfies `sin^2 u U''(u) + (s sin^2 u + c₄ - E (β - 2 α cos u)) U(u) = 0`. -/
theorem darbouxFour_hypergeometric_ode_solution {α β c₄ E s A B r_s : ℝ}
    (hc : ∀ n : ℕ, (2 * A + 1 / 2) + n ≠ 0)
    (hA : A ^ 2 - A / 2 = (E * (β - 2 * α) - c₄) / 4)
    (hB : B ^ 2 - B / 2 = (E * (β + 2 * α) - c₄) / 4)
    (hs : r_s ^ 2 = s) {u : ℝ} (hu0 : 0 < u) (hupi : u < Real.pi) :
    let U : ℝ → ℝ := fun x ↦
      (Real.sin (x / 2)) ^ (2 * A) * (Real.cos (x / 2)) ^ (2 * B) *
        ordinaryHypergeometric (A + B + r_s) (A + B - r_s) (2 * A + 1 / 2)
          ((Real.sin (x / 2)) ^ 2)
    Real.sin u ^ 2 * deriv (deriv U) u +
      (s * Real.sin u ^ 2 + c₄ - E * (β - 2 * α * Real.cos u)) * U u = 0 := by
  intro U
  let a := A + B + r_s
  let b := A + B - r_s
  let c := 2 * A + 1 / 2
  let f : ℝ → ℝ := fun x ↦ x ^ A * (1 - x) ^ B * ordinaryHypergeometric a b c x
  let τ : ℝ → ℝ := fun x ↦ (1 - Real.cos x) / 2
  have h_eq : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, U x = f (τ x) := by
    intro x hx
    have hx2_mem : x / 2 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hsin_pos : 0 < Real.sin (x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hx2_mem.1 (by linarith [hx2_mem.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx2_mem.1, Real.pi_pos], hx2_mem.2⟩
    have hsin_sq : Real.sin (x / 2) ^ 2 = τ x := by
      have h := Real.sin_sq_eq_half_sub (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      dsimp only [τ]; linarith
    have hcos_sq : Real.cos (x / 2) ^ 2 = 1 - τ x := by
      have h1 := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hpowA : Real.sin (x / 2) ^ (2 * A) = τ x ^ A := by
      rw [← hsin_sq, ← Real.rpow_natCast (Real.sin (x / 2)) 2, ← Real.rpow_mul hsin_pos.le,
        Nat.cast_ofNat, mul_comm]
    have hpowB : Real.cos (x / 2) ^ (2 * B) = (1 - τ x) ^ B := by
      rw [← hcos_sq, ← Real.rpow_natCast (Real.cos (x / 2)) 2, ← Real.rpow_mul hcos_pos.le,
        Nat.cast_ofNat, mul_comm]
    dsimp only [U, f]
    rw [hpowA, hpowB, hsin_sq]
  have hτ_mem : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < τ x ∧ τ x < 1 := by
    intro x hx
    have hcos_lt : Real.cos x < 1 :=
      Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    have hcos_gt : -1 < Real.cos x :=
      Real.cos_pi ▸ Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hx.2
    dsimp only [τ]; constructor <;> linarith
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hu0, hupi⟩
  have ht0 := (hτ_mem u hu_mem).1
  have ht1 := (hτ_mem u hu_mem).2
  have ⟨hdf_deriv, hode_f⟩ := gauss_profile_ode hc hA hB hs ht0 ht1
  have hτ_deriv : ∀ x, HasDerivAt τ (Real.sin x / 2) x := fun x ↦ by
    have h := ((Real.hasDerivAt_cos x).const_sub 1).div_const 2
    refine h.congr_deriv ?_; ring
  have hU_ev : U =ᶠ[𝓝 u] fun x ↦ f (τ x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with x hx
    exact h_eq x hx
  have hdU_ev : deriv U =ᶠ[𝓝 u] fun x ↦ deriv f (τ x) * (Real.sin x / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hu_mem] with x hx
    have hfx : HasDerivAt f (deriv f (τ x)) (τ x) := by
      have hd := hasDerivAt_gauss_profile (a := a) (b := b) (A := A) (B := B) hc
        (hτ_mem x hx).1 (hτ_mem x hx).2
      rw [hd.deriv]; exact hd
    have hc1 := (hfx.comp x (hτ_deriv x)).deriv
    have hUx : U =ᶠ[𝓝 x] fun y ↦ f (τ y) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact h_eq y hy
    rw [hUx.deriv_eq]
    exact hc1
  have hdd_f : HasDerivAt (fun x ↦ deriv f (τ x)) (deriv (deriv f) (τ u) * (Real.sin u / 2)) u :=
    hdf_deriv.comp u (hτ_deriv u)
  have hdd_sin : HasDerivAt (fun x ↦ Real.sin x / 2) (Real.cos u / 2) u :=
    (Real.hasDerivAt_sin u).div_const 2
  have hd2_U : deriv (deriv U) u =
      deriv (deriv f) (τ u) * (Real.sin u / 2) ^ 2 + deriv f (τ u) * (Real.cos u / 2) := by
    have hmuld : deriv (fun x ↦ deriv f (τ x) * (Real.sin x / 2)) u =
        deriv (deriv f) (τ u) * (Real.sin u / 2) * (Real.sin u / 2) +
          deriv f (τ u) * (Real.cos u / 2) :=
      (hdd_f.mul hdd_sin).deriv
    rw [hdU_ev.deriv_eq, hmuld]
    ring
  rw [hd2_U, h_eq u hu_mem]
  have hsin2 : Real.sin u ^ 2 = 4 * τ u * (1 - τ u) := by
    have hsc := Real.sin_sq_add_cos_sq u
    dsimp only [τ]; linarith
  have hcos : Real.cos u = 1 - 2 * τ u := by dsimp only [τ]; ring
  have htau_ne : τ u ≠ 0 := ht0.ne'
  have h1tau_ne : 1 - τ u ≠ 0 := (sub_pos.mpr ht1).ne'
  have hmul : (τ u * (1 - τ u)) *
      (4 * τ u * (1 - τ u) * deriv (deriv f) (τ u) + 2 * (1 - 2 * τ u) * deriv f (τ u) +
        (4 * s + (c₄ - E * (β - 2 * α + 4 * α * τ u)) / (τ u * (1 - τ u))) * f (τ u)) = 0 := by
    rw [hode_f, mul_zero]
  rw [div_pow, hsin2, hcos]
  field_simp [htau_ne, h1tau_ne] at hmul ⊢
  linear_combination 4 * hmul

end SeparationAndHypergeometric

end Papers.arxiv_2302_11945.DarbouxFour
