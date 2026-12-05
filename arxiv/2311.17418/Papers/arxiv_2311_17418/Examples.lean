module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Bahar Doğan Yazıcı, Mehmet
   Güner, "Hyperbolic Spinor Representations of Non-Null Framed Curves", arXiv:2311.17418 (v1),
   https://arxiv.org/abs/2311.17418. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17418.SpacelikeSpinor
public import Papers.arxiv_2311_17418.TimelikeSpinor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Singular Spacelike and Timelike Framed Curve Examples

Formalization of Section 5 (`Examples`) of Zehra İşbilir, Bahar Doğan Yazıcı, and Mehmet Güner,
*Hyperbolic Spinor Representations of Non-Null Framed Curves* (`arXiv:2311.17418v1`), under standard
Lean axioms. Both examples serve as explicit non-degenerate singular-curve witnesses jointly
satisfying the hypotheses of the framed-curve, Frenet-type, spinor representation, and single
spinor differential equation theorems.

## Main declarations

- **Example 1 (singular spacelike framed curve, Eq. (48))**:
  `example1Curve`, `example1Nu1`, `example1Nu2`, `example1L1`, `example1L2`, `example1L3`,
  `example1Spinor`, `example1_isSpacelikeFramedCurveOn`, `example1_mu_eq`, `example1_delta_eq`,
  `example1_alpha_eq`, `example1_singular_iff`, `example1_isSpacelike3_deriv`,
  `example1_hasSpacelikeFrenetOn`, `example1_representsSpacelikeFrameOn`,
  `example1_spinor_differentiable`, `example1_spinor_ode`, `example1_printed_l1_counterexample`,
  and `example1_printed_spinor_radicand_discrepancy`.
- **Example 2 (singular timelike framed curve, Eq. (49))**:
  `example2Curve`, `example2Nu1`, `example2PrintedNu2`, `example2PrintedMu`, `example2Nu2`,
  `example2Spinor`, `example2_singular_iff`, `example2_isTimelike3_deriv`,
  `example2_printed_singular_erratum`, `example2_printed_cross_eq_neg_mu`,
  `example2_printed_triad_ode`, `example2_printed_radicand_no_hyp_sqrt`,
  `example2_isTimelikeFramedCurveOn`, `example2_mu_eq`, `example2_alpha_eq`,
  `example2_hasTimelikeFrenetOn`, `example2_representsTimelikeFrameOn`, `example2_spinor_sq`,
  `example2_spinor_ode`, `example2_printed_ode_mismatch`, `example2_lorentzCurvature`, and
  `example2_lorentzTorsion`.

## Source correspondence

- `sn-article.tex` (`arXiv:2311.17418v1`), Section 5:
  - Example 1 (lines 1142–1183, Eq. (48)): `example1Curve`, `example1Nu1`, `example1Nu2`,
    `example1L1`, `example1L2`, `example1L3`, `example1Spinor`, and associated theorems.
  - Example 2 (lines 1185–1220, Eq. (49)): `example2Curve`, `example2Nu1`,
    `example2PrintedNu2`, `example2PrintedMu`, `example2Nu2`, `example2Spinor`, and associated
    theorems.

## Mathematical notes

1. Section 5, Example 1 (line 1165 and line 1179): prints `l₁(s)` with numerator
   `s(s⁴ + 2s³ + 2s² + 6s - 3)` and denominator `(P₂(s))^(3/2) √(P₁(s) P₂(s))` (vanishing at
   `s = 0`), whereas `-δ(s) ⟨ν₁'(s), ν₂(s)⟩ = -(s² + 2s - 1) / ((s⁴ + 3s² + 2s + 2) √(s⁴ + 3s² +
   2s + 1))` evaluates to `1/2` at `s = 0` (`example1_printed_l1_counterexample`).
2. Section 5, Example 1 (lines 1172–1173): inside the `j`-component of the radicands for `φ₁, φ₂`,
   writes `√(s⁴ + 3s² + 2s + 2)` in place of `√(s⁴ + 3s² + 2s + 1)`, and under the printed Pauli
   convention the resulting radicands have negative split-complex norm at `s = 1` and admit no
   square roots in `SplitComplex ℝ` (`example1_printed_spinor_radicand_discrepancy`).
3. Section 5, Example 2 (line 1190): prints `s = 0` as the singular point of `γ(s)` even though
   line 1209 prints `α(s) = √3 (s - 3)` and `γ'(0) = (-6, 0, -3) ≠ 0`, while the unique singular
   point is `s = 3` (`example2_singular_iff`, `example2_printed_singular_erratum`).
4. Section 5, Example 2 (lines 1193–1194): the printed legs satisfy
   `ν₁(s) ×ₗ ν₂_printed(s) = -μ_printed(s)` (`example2_printed_cross_eq_neg_mu`); negating
   `ν₂ := -ν₂_printed` restores `μ = ν₁ ×ₗ ν₂ = μ_printed` and `α(s) = √3 (s - 3)` with
   `p = 2 / √3` and `q = -1 / √3` (`example2_hasTimelikeFrenetOn`).
5. Section 5, Example 2 (lines 1213–1214 and 1218): line 1214 prints `(-1 - 2/√3) e^(js)` under
   the square root, which has negative real part for all `s : ℝ` and admits no square root in
   `SplitComplex ℝ` (`example2_printed_radicand_no_hyp_sqrt`); repairing the radicand to
   `(1 + 2/√3) e^(js)` yields `example2Spinor`, which satisfies the repaired timelike spinor
   equation (`example2_spinor_ode`) rather than the printed `j/2 (p η - q η̂)` equation
   (`example2_printed_ode_mismatch`).
-/

@[expose] public section

open PseudoEuclidean

namespace Papers.arxiv_2311_17418

/-! ### Private Calculus and Spinor Reconstruction Helpers -/

section Helpers

private lemma hasDerivAt_inv_sqrt {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) (hpos : 0 < f s) :
    HasDerivAt (fun r ↦ (Real.sqrt (f r))⁻¹) (-(f' / (2 * f s * Real.sqrt (f s)))) s := by
  have hsq : Real.sqrt (f s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ((hf.sqrt hpos.ne').inv hsq).congr_deriv ?_
  have h2 : Real.sqrt (f s) ^ 2 = f s := Real.sq_sqrt hpos.le
  field_simp [hsq]
  rw [h2]

private lemma spinor_from_pos_r0m {a b : Fin 3 → ℝ} (ha : a ∈ deSitter2)
    (hb : b ∈ hyperbolic2) (hab : minkowski3Inner a b = 0)
    (hr0m : 0 < (b 0 - b 1 + a 1 - a 0) / 2) :
    let c := minkowski3Cross a b
    let u₀ := Real.sqrt ((b 0 - b 1 + a 1 - a 0) / 2)
    let e := (SplitComplex.toNullCoordsAlgEquiv : HypNum ≃ₐ[ℝ] ℝ × ℝ)
    let η : HypSpinor :=
      ![e.symm (u₀, (1 - c 2) / (2 * u₀)), e.symm ((a 2 - b 2) / (2 * u₀), (c 1 - c 0) / (2 * u₀))]
    spinorNormSq η = 1 ∧ spinorVecA η = a ∧ spinorVecB η = b := by
  intro c u₀ e η
  rw [mem_deSitter2_iff, minkowski3Inner_apply] at ha
  rw [mem_hyperbolic2_iff, minkowski3Inner_apply] at hb
  rw [minkowski3Inner_apply] at hab
  have hc₀ : c 0 = -(a 1 * b 2 - a 2 * b 1) := minkowski3Cross_apply_zero a b
  have hc₁ : c 1 = -(a 0 * b 2 - a 2 * b 0) := minkowski3Cross_apply_one a b
  have hc₂ : c 2 = a 0 * b 1 - a 1 * b 0 := minkowski3Cross_apply_two a b
  let r0m := (b 0 - b 1 + a 1 - a 0) / 2
  let r0p := (b 0 + b 1 + a 1 + a 0) / 2
  let r1m := (b 0 + b 1 - a 1 - a 0) / 2
  let r1p := (b 0 - b 1 - a 1 + a 0) / 2
  have hr0p_prod : 4 * r0m * r0p = (1 - c 2) ^ 2 := by
    have key : (1 + a 0 ^ 2 - a 1 ^ 2) * (b 0 ^ 2 - b 1 ^ 2 - 1) -
        (a 0 * b 0 - a 1 * b 1) ^ 2 = 0 := by
      rw [show 1 + a 0 ^ 2 - a 1 ^ 2 = a 2 ^ 2 by linarith,
        show b 0 ^ 2 - b 1 ^ 2 - 1 = b 2 ^ 2 by linarith,
        show a 0 * b 0 - a 1 * b 1 = a 2 * b 2 by linarith]
      ring
    dsimp [r0m, r0p]; rw [hc₂]; linarith [key]
  have hr1m_prod : 4 * r0m * r1m = (a 2 - b 2) ^ 2 := by
    dsimp [r0m, r1m]; linear_combination -ha - hb + 2 * hab
  have hr1p_prod : 4 * r0m * r1p = (c 1 - c 0) ^ 2 := by
    dsimp [r0m, r1p]; rw [hc₀, hc₁]
    linear_combination (b 0 - b 1) ^ 2 * (-ha) + (a 0 - a 1) ^ 2 * (-hb) +
      2 * (b 0 - b 1) * (a 0 - a 1) * hab
  have hid1 : 2 * r0m * (1 + c 2) = (a 2 - b 2) * (c 1 - c 0) := by
    dsimp [r0m]; rw [hc₀, hc₁, hc₂]
    linear_combination (b 0 - b 1) * (-ha) + (a 0 - a 1) * (-hb) +
      (b 0 - b 1 + a 0 - a 1) * hab
  have hid2 : 2 * r0m * (a 2 + b 2) = (1 - c 2) * (c 1 - c 0) := by
    dsimp [r0m]; rw [hc₀, hc₁, hc₂]
    linear_combination (a 2 * (a 1 - a 0)) * hb + (b 2 * (b 1 - b 0)) * ha +
      (a 2 * (b 0 - b 1) + b 2 * (a 0 - a 1)) * hab
  have hu₀_ne : u₀ ≠ 0 := (Real.sqrt_pos.mpr hr0m).ne'
  have hu₀_sq : u₀ ^ 2 = r0m := Real.sq_sqrt hr0m.le
  let v₀ := (1 - c 2) / (2 * u₀)
  let u₁ := (a 2 - b 2) / (2 * u₀)
  let v₁ := (c 1 - c 0) / (2 * u₀)
  have hdiv : ∀ {x y : ℝ}, 4 * r0m * y = x ^ 2 → (x / (2 * u₀)) ^ 2 = y := fun {x y} hxy ↦ by
    field_simp [hu₀_ne]; rw [hu₀_sq]; linarith
  have hv₀_sq : v₀ ^ 2 = r0p := hdiv hr0p_prod
  have hu₁_sq : u₁ ^ 2 = r1m := hdiv hr1m_prod
  have hv₁_sq : v₁ ^ 2 = r1p := hdiv hr1p_prod
  have huv0 : u₀ * v₀ = (1 - c 2) / 2 := by dsimp [v₀]; field_simp [hu₀_ne]
  have huv1 : u₁ * v₁ = (1 + c 2) / 2 := by
    dsimp [u₁, v₁]; field_simp [hu₀_ne]; rw [hu₀_sq]; linarith [hid1]
  have hu01 : 2 * u₀ * u₁ = a 2 - b 2 := by dsimp [u₁]; field_simp [hu₀_ne]
  have hv01 : 2 * v₀ * v₁ = a 2 + b 2 := by
    dsimp [v₀, v₁]; field_simp [hu₀_ne]; rw [hu₀_sq]; linarith [hid2]
  have hη0 : e (η 0) = (u₀, v₀) := e.apply_symm_apply _
  have hη1 : e (η 1) = (u₁, v₁) := e.apply_symm_apply _
  have hpow_eq : ∀ {w : HypNum} {u v r s : ℝ}, e w = (u, v) → u ^ 2 = r → v ^ 2 = s →
      w ^ 2 = ⟨(r + s) / 2, (s - r) / 2⟩ := fun {w} {u v r s} hw hu hv ↦ by
    apply e.injective
    rw [map_pow, hw, Prod.pow_mk, hu, hv]
    ext <;> simp [e, SplitComplex.toNullCoordsAlgEquiv_apply] <;> ring
  have hη0_sq : η 0 ^ 2 = ⟨(b 0 + a 1) / 2, (a 0 + b 1) / 2⟩ := by
    rw [hpow_eq hη0 hu₀_sq hv₀_sq]; ext <;> dsimp [r0m, r0p] <;> ring
  have hη1_sq : η 1 ^ 2 = ⟨(b 0 - a 1) / 2, (a 0 - b 1) / 2⟩ := by
    rw [hpow_eq hη1 hu₁_sq hv₁_sq]; ext <;> dsimp [r1m, r1p] <;> ring
  have hη01 : 2 * η 0 * η 1 = ⟨a 2, b 2⟩ := by
    apply e.injective
    rw [map_mul, map_mul, map_ofNat, hη0, hη1]
    ext <;> dsimp [e, SplitComplex.toNullCoordsAlgEquiv_apply] <;>
      [linear_combination hu01; linear_combination hv01]
  have hbilin : spinorBilin minkowski3Pauli η η = ![⟨a 0, b 0⟩, ⟨a 1, b 1⟩, ⟨a 2, b 2⟩] := by
    rw [spinorBilin_minkowski3Pauli_self, hη0_sq, hη1_sq, hη01]
    funext i; fin_cases i <;> [dsimp; dsimp; rfl] <;> ext <;> simp [hypJ_def] <;> ring
  refine ⟨?_, by ext i; fin_cases i <;> simp [spinorVecA_def, hbilin],
    by ext i; fin_cases i <;> simp [spinorVecB_def, hbilin]⟩
  rw [spinorNormSq_apply, SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv,
    SplitComplex.norm_eq_mul_toNullCoordsAlgEquiv, hη0, hη1]
  linarith [huv0, huv1]

end Helpers

/-! ### 1. Singular Spacelike Framed Curve -/

section Example1

private def ex1P1 (s : ℝ) : ℝ := s ^ 4 + 3 * s ^ 2 + 2 * s + 1
private def ex1P2 (s : ℝ) : ℝ := (s ^ 2 + 1) ^ 2 + (s + 1) ^ 2
private def ex1P8 (s : ℝ) : ℝ :=
  s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 + 6 * s + 2

private lemma ex1P1_pos (s : ℝ) : 0 < ex1P1 s := by
  have h : ex1P1 s = s ^ 4 + s ^ 2 + 2 * (s + 1 / 2) ^ 2 + 1 / 2 := by dsimp [ex1P1]; ring
  linarith [sq_nonneg (s ^ 2), sq_nonneg s, sq_nonneg (s + 1 / 2)]

private lemma ex1P2_eq_ex1P1_add_one (s : ℝ) : ex1P2 s = ex1P1 s + 1 := by
  dsimp [ex1P1, ex1P2]; ring

private lemma ex1P2_pos (s : ℝ) : 0 < ex1P2 s := by
  rw [ex1P2_eq_ex1P1_add_one]; linarith [ex1P1_pos s]

private lemma ex1P8_eq_mul (s : ℝ) : ex1P8 s = ex1P1 s * ex1P2 s := by
  dsimp [ex1P8, ex1P1, ex1P2]; ring

private lemma hasDerivAt_ex1P1 (s : ℝ) : HasDerivAt ex1P1 (4 * s ^ 3 + 6 * s + 2) s := by
  change HasDerivAt (fun r : ℝ ↦ r ^ 4 + 3 * r ^ 2 + 2 * r + 1) _ s
  refine (((((hasDerivAt_pow 4 s).add ((hasDerivAt_pow 2 s).const_mul 3)).add
    ((hasDerivAt_id s).const_mul 2)).add (hasDerivAt_const s 1))).congr_deriv ?_
  ring

private lemma hasDerivAt_ex1P2 (s : ℝ) : HasDerivAt ex1P2 (4 * s ^ 3 + 6 * s + 2) s := by
  have hfn : ex1P2 = fun r ↦ ex1P1 r + 1 := funext ex1P2_eq_ex1P1_add_one
  rw [hfn]
  exact ((hasDerivAt_ex1P1 s).add (hasDerivAt_const s 1)).congr_deriv (by ring)

/-- Polynomial spacelike framed curve in `ℝ₁³` with a unique singular point at `s = 0`. -/
noncomputable def example1Curve (s : ℝ) : Fin 3 → ℝ :=
  ![s ^ 3 / 3, s ^ 4 / 4 + s ^ 3 / 3, s ^ 5 / 5 + s ^ 3 / 3]

/-- Definitional unfolding lemma for `example1Curve`. -/
lemma example1Curve_def (s : ℝ) :
    example1Curve s = ![s ^ 3 / 3, s ^ 4 / 4 + s ^ 3 / 3, s ^ 5 / 5 + s ^ 3 / 3] := rfl

/-- Pointwise evaluation lemma for `example1Curve`. -/
lemma example1Curve_apply (s : ℝ) :
    example1Curve s = ![s ^ 3 / 3, s ^ 4 / 4 + s ^ 3 / 3, s ^ 5 / 5 + s ^ 3 / 3] := rfl

/-- First moving-frame normal leg `ν₁(s) ∈ S₁²` along `example1Curve`. -/
noncomputable def example1Nu1 (s : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt ((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)]

/-- Definitional unfolding lemma for `example1Nu1`. -/
lemma example1Nu1_def (s : ℝ) :
    example1Nu1 s =
      (Real.sqrt ((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl

/-- Pointwise evaluation lemma for `example1Nu1`. -/
lemma example1Nu1_apply (s : ℝ) :
    example1Nu1 s =
      (Real.sqrt ((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl

/-- Second moving-frame normal leg `ν₂(s) ∈ H₀²` along `example1Curve`. -/
noncomputable def example1Nu2 (s : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
    ![(s ^ 2 + 1) ^ 2 + (s + 1) ^ 2, s + 1, s ^ 2 + 1]

/-- Definitional unfolding lemma for `example1Nu2`. -/
lemma example1Nu2_def (s : ℝ) :
    example1Nu2 s =
      (Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ![(s ^ 2 + 1) ^ 2 + (s + 1) ^ 2, s + 1, s ^ 2 + 1] := rfl

/-- Pointwise evaluation lemma for `example1Nu2`. -/
lemma example1Nu2_apply (s : ℝ) :
    example1Nu2 s =
      (Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ![(s ^ 2 + 1) ^ 2 + (s + 1) ^ 2, s + 1, s ^ 2 + 1] := rfl

/-- First framed curvature `l₁(s) = -δ(s) ⟨ν₁'(s), ν₂(s)⟩` of `example1Curve`. -/
noncomputable def example1L1 (s : ℝ) : ℝ :=
  -(s ^ 2 + 2 * s - 1) /
    (((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1))

/-- Definitional unfolding lemma for `example1L1`. -/
lemma example1L1_def (s : ℝ) :
    example1L1 s = -(s ^ 2 + 2 * s - 1) /
      (((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1)) := rfl

/-- Pointwise evaluation lemma for `example1L1`. -/
lemma example1L1_apply (s : ℝ) :
    example1L1 s = -(s ^ 2 + 2 * s - 1) /
      (((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1)) := rfl

/-- Second framed curvature `l₂(s) = ⟨ν₁'(s), μ(s)⟩` of `example1Curve`. -/
noncomputable def example1L2 (s : ℝ) : ℝ :=
  -(s ^ 2 + 2 * s - 1) /
    Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2))

/-- Definitional unfolding lemma for `example1L2`. -/
lemma example1L2_def (s : ℝ) :
    example1L2 s = -(s ^ 2 + 2 * s - 1) /
      Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)) := rfl

/-- Pointwise evaluation lemma for `example1L2`. -/
lemma example1L2_apply (s : ℝ) :
    example1L2 s = -(s ^ 2 + 2 * s - 1) /
      Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)) := rfl

/-- Third framed curvature `l₃(s) = ⟨ν₂'(s), μ(s)⟩` of `example1Curve`. -/
noncomputable def example1L3 (s : ℝ) : ℝ :=
  (2 * s ^ 3 + 3 * s + 1) /
    Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) *
      (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 + 6 * s + 2))

/-- Definitional unfolding lemma for `example1L3`. -/
lemma example1L3_def (s : ℝ) :
    example1L3 s = (2 * s ^ 3 + 3 * s + 1) /
      Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) *
        (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 + 6 * s + 2)) := rfl

/-- Pointwise evaluation lemma for `example1L3`. -/
lemma example1L3_apply (s : ℝ) :
    example1L3 s = (2 * s ^ 3 + 3 * s + 1) /
      Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) *
        (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 + 6 * s + 2)) := rfl

/-- Printed candidate formula for the first curvature of `example1Curve`. -/
noncomputable def example1PrintedL1 (s : ℝ) : ℝ :=
  s * (s ^ 4 + 2 * s ^ 3 + 2 * s ^ 2 + 6 * s - 3) /
    ((s ^ 4 + 3 * s ^ 2 + 2 * s + 2) ^ ((3 : ℝ) / 2) *
      Real.sqrt (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 +
        6 * s + 2))

/-- Definitional unfolding lemma for `example1PrintedL1`. -/
lemma example1PrintedL1_def (s : ℝ) :
    example1PrintedL1 s = s * (s ^ 4 + 2 * s ^ 3 + 2 * s ^ 2 + 6 * s - 3) /
      ((s ^ 4 + 3 * s ^ 2 + 2 * s + 2) ^ ((3 : ℝ) / 2) *
        Real.sqrt (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 +
          6 * s + 2)) := rfl

/-- Pointwise evaluation lemma for `example1PrintedL1`. -/
lemma example1PrintedL1_apply (s : ℝ) :
    example1PrintedL1 s = s * (s ^ 4 + 2 * s ^ 3 + 2 * s ^ 2 + 6 * s - 3) /
      ((s ^ 4 + 3 * s ^ 2 + 2 * s + 2) ^ ((3 : ℝ) / 2) *
        Real.sqrt (s ^ 8 + 6 * s ^ 6 + 4 * s ^ 5 + 12 * s ^ 4 + 12 * s ^ 3 + 13 * s ^ 2 +
          6 * s + 2)) := rfl

/-- Printed square of the first hyperbolic spinor component candidate for `example1Curve`. -/
noncomputable def example1PrintedPhi1Sq (s : ℝ) : HypNum :=
  (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
    ⟨s + 1, (s ^ 2 + 1) ^ 2 + (s + 1) ^ 2 +
      (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩

/-- Definitional unfolding lemma for `example1PrintedPhi1Sq`. -/
lemma example1PrintedPhi1Sq_def (s : ℝ) :
    example1PrintedPhi1Sq s =
      (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ⟨s + 1, (s ^ 2 + 1) ^ 2 + (s + 1) ^ 2 +
          (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩ := rfl

/-- Pointwise evaluation lemma for `example1PrintedPhi1Sq`. -/
lemma example1PrintedPhi1Sq_apply (s : ℝ) :
    example1PrintedPhi1Sq s =
      (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ⟨s + 1, (s ^ 2 + 1) ^ 2 + (s + 1) ^ 2 +
          (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩ := rfl

/-- Printed square of the second hyperbolic spinor component candidate for `example1Curve`. -/
noncomputable def example1PrintedPhi2Sq (s : ℝ) : HypNum :=
  (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
    ⟨s + 1, -((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) +
      (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩

/-- Definitional unfolding lemma for `example1PrintedPhi2Sq`. -/
lemma example1PrintedPhi2Sq_def (s : ℝ) :
    example1PrintedPhi2Sq s =
      (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ⟨s + 1, -((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) +
          (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩ := rfl

/-- Pointwise evaluation lemma for `example1PrintedPhi2Sq`. -/
lemma example1PrintedPhi2Sq_apply (s : ℝ) :
    example1PrintedPhi2Sq s =
      (2 * Real.sqrt ((s ^ 4 + 3 * s ^ 2 + 2 * s + 1) * (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)))⁻¹ •
        ⟨s + 1, -((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) +
          (s ^ 2 + 1) * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 2)⟩ := rfl

/-- Global smooth unit hyperbolic spinor lift representing the moving frame of `example1Curve` on
all of `ℝ`. -/
noncomputable def example1Spinor (s : ℝ) : HypSpinor :=
  let a := example1Nu1 s
  let b := example1Nu2 s
  let c := spacelikeMu example1Nu1 example1Nu2 s
  let u₀ := Real.sqrt ((b 0 - b 1 + a 1 - a 0) / 2)
  ![SplitComplex.toNullCoordsAlgEquiv.symm (u₀, (1 - c 2) / (2 * u₀)),
    SplitComplex.toNullCoordsAlgEquiv.symm ((a 2 - b 2) / (2 * u₀), (c 1 - c 0) / (2 * u₀))]

/-- Definitional unfolding lemma for `example1Spinor`. -/
lemma example1Spinor_def (s : ℝ) :
    example1Spinor s =
      let a := example1Nu1 s
      let b := example1Nu2 s
      let c := spacelikeMu example1Nu1 example1Nu2 s
      let u₀ := Real.sqrt ((b 0 - b 1 + a 1 - a 0) / 2)
      ![SplitComplex.toNullCoordsAlgEquiv.symm (u₀, (1 - c 2) / (2 * u₀)),
        SplitComplex.toNullCoordsAlgEquiv.symm ((a 2 - b 2) / (2 * u₀), (c 1 - c 0) / (2 * u₀))] :=
  rfl

/-- Pointwise evaluation lemma for `example1Spinor`. -/
lemma example1Spinor_apply (s : ℝ) :
    example1Spinor s =
      let a := example1Nu1 s
      let b := example1Nu2 s
      let c := spacelikeMu example1Nu1 example1Nu2 s
      let u₀ := Real.sqrt ((b 0 - b 1 + a 1 - a 0) / 2)
      ![SplitComplex.toNullCoordsAlgEquiv.symm (u₀, (1 - c 2) / (2 * u₀)),
        SplitComplex.toNullCoordsAlgEquiv.symm ((a 2 - b 2) / (2 * u₀), (c 1 - c 0) / (2 * u₀))] :=
  rfl

/-- Explicit derivative of `example1Curve`: `γ'(s) = s² (1, s + 1, s² + 1)`. -/
theorem example1_hasDerivAt_curve (s : ℝ) :
    HasDerivAt example1Curve (s ^ 2 • ![1, s + 1, s ^ 2 + 1]) s := by
  have h0 : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 3) (s ^ 2) s := by
    refine ((hasDerivAt_pow 3 s).div_const 3).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 4 + r ^ 3 / 3) (s ^ 3 + s ^ 2) s := by
    refine (((hasDerivAt_pow 4 s).div_const 4).add
      ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 5 / 5 + r ^ 3 / 3) (s ^ 4 + s ^ 2) s := by
    refine (((hasDerivAt_pow 5 s).div_const 5).add
      ((hasDerivAt_pow 3 s).div_const 3)).congr_deriv ?_
    ring
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

/-- Explicit derivative of `example1Nu1` at every `s : ℝ`. -/
theorem example1_hasDerivAt_nu1 (s : ℝ) :
    HasDerivAt example1Nu1
      (((s ^ 2 + 2 * s - 1) / (((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2) *
        Real.sqrt ((s ^ 2 + 1) ^ 2 + (s + 1) ^ 2))) • ![0, s + 1, s ^ 2 + 1]) s := by
  change HasDerivAt example1Nu1
    (((s ^ 2 + 2 * s - 1) / (ex1P2 s * Real.sqrt (ex1P2 s))) • ![0, s + 1, s ^ 2 + 1]) s
  have hg : HasDerivAt (fun r ↦ (Real.sqrt (ex1P2 r))⁻¹)
      (-((4 * s ^ 3 + 6 * s + 2) / (2 * ex1P2 s * Real.sqrt (ex1P2 s)))) s :=
    hasDerivAt_inv_sqrt (hasDerivAt_ex1P2 s) (ex1P2_pos s)
  have hv : HasDerivAt (fun r : ℝ ↦ ![0, r ^ 2 + 1, -(r + 1)]) ![0, 2 * s, -1] s :=
    hasDerivAt_vec3 (hasDerivAt_const s 0)
      (((hasDerivAt_pow 2 s).add (hasDerivAt_const s 1)).congr_deriv (by ring))
      ((((hasDerivAt_id s).add (hasDerivAt_const s 1)).fun_neg).congr_deriv (by ring))
  have hfn : example1Nu1 = fun r ↦ (Real.sqrt (ex1P2 r))⁻¹ • ![0, r ^ 2 + 1, -(r + 1)] := rfl
  rw [hfn]
  refine (hasDerivAt_smul_vec hg hv).congr_deriv ?_
  have hsq : Real.sqrt (ex1P2 s) ≠ 0 := (Real.sqrt_pos.mpr (ex1P2_pos s)).ne'
  have hp2 : ex1P2 s ≠ 0 := (ex1P2_pos s).ne'
  ext i; fin_cases i
  · simp
  · dsimp; field_simp [hsq, hp2]; dsimp [ex1P2]; ring
  · dsimp; field_simp [hsq, hp2]; dsimp [ex1P2]; ring

private lemma example1Nu2_eq (s : ℝ) :
    example1Nu2 s = (Real.sqrt (ex1P1 s * ex1P2 s))⁻¹ • ![ex1P2 s, s + 1, s ^ 2 + 1] := by
  have h : s ^ 4 + 3 * s ^ 2 + 2 * s + 2 = ex1P2 s := by dsimp [ex1P2]; ring
  rw [example1Nu2_apply, show s ^ 4 + 3 * s ^ 2 + 2 * s + 1 = ex1P1 s from rfl, h]
  rfl

private lemma example1_differentiableAt_nu2 (s : ℝ) : DifferentiableAt ℝ example1Nu2 s := by
  have hfn : example1Nu2 = fun r ↦ (Real.sqrt (ex1P1 r * ex1P2 r))⁻¹ •
      ![ex1P2 r, r + 1, r ^ 2 + 1] := funext example1Nu2_eq
  rw [hfn]
  have hprod := (hasDerivAt_ex1P1 s).mul (hasDerivAt_ex1P2 s)
  have hg := hasDerivAt_inv_sqrt hprod (mul_pos (ex1P1_pos s) (ex1P2_pos s))
  have hv : HasDerivAt (fun r : ℝ ↦ ![ex1P2 r, r + 1, r ^ 2 + 1])
      ![4 * s ^ 3 + 6 * s + 2, 1, 2 * s] s :=
    hasDerivAt_vec3 (hasDerivAt_ex1P2 s)
      (((hasDerivAt_id s).add (hasDerivAt_const s 1)).congr_deriv (by ring))
      (((hasDerivAt_pow 2 s).add (hasDerivAt_const s 1)).congr_deriv (by ring))
  exact (hasDerivAt_smul_vec hg hv).differentiableAt

/-- `(example1Curve, example1Nu1, example1Nu2)` is a spacelike framed curve on all of `ℝ`. -/
theorem example1_isSpacelikeFramedCurveOn :
    IsSpacelikeFramedCurveOn Set.univ example1Curve example1Nu1 example1Nu2 := by
  intro s _
  have hγ := example1_hasDerivAt_curve s
  have hν₁ := example1_hasDerivAt_nu1 s
  have hν₂ := example1_differentiableAt_nu2 s
  have hp1 : 0 < ex1P1 s := ex1P1_pos s
  have hp2 : 0 < ex1P2 s := ex1P2_pos s
  have hsq2 : Real.sqrt (ex1P2 s) ^ 2 = ex1P2 s := Real.sq_sqrt hp2.le
  have hsq12 : Real.sqrt (ex1P1 s * ex1P2 s) ^ 2 = ex1P1 s * ex1P2 s :=
    Real.sq_sqrt (mul_pos hp1 hp2).le
  have hν₁_eq : example1Nu1 s = (Real.sqrt (ex1P2 s))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl
  have hν₂_eq := example1Nu2_eq s
  refine ⟨hγ.differentiableAt, hν₁.differentiableAt, hν₂, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hν₁_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
    have hnum : -0 * 0 + (s ^ 2 + 1) * (s ^ 2 + 1) + -(s + 1) * -(s + 1) = ex1P2 s := by
      dsimp [ex1P2]; ring
    rw [hnum, show (Real.sqrt (ex1P2 s))⁻¹ * ((Real.sqrt (ex1P2 s))⁻¹ * ex1P2 s) =
        ex1P2 s / Real.sqrt (ex1P2 s) ^ 2 by ring, hsq2, div_self hp2.ne']
  · rw [hν₂_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
    have hnum : -ex1P2 s * ex1P2 s + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) =
        -(ex1P1 s * ex1P2 s) := by
      dsimp [ex1P1, ex1P2]; ring
    rw [hnum, show (Real.sqrt (ex1P1 s * ex1P2 s))⁻¹ *
          ((Real.sqrt (ex1P1 s * ex1P2 s))⁻¹ * -(ex1P1 s * ex1P2 s)) =
        -(ex1P1 s * ex1P2 s) / Real.sqrt (ex1P1 s * ex1P2 s) ^ 2 by ring, hsq12, neg_div,
      div_self (mul_pos hp1 hp2).ne']
  · rw [hν₁_eq, hν₂_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
    have h0 : -0 * ex1P2 s + (s ^ 2 + 1) * (s + 1) + -(s + 1) * (s ^ 2 + 1) = 0 := by ring
    rw [h0, mul_zero, mul_zero]
  · rw [hγ.deriv, hν₁_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
    have h0 : -1 * 0 + (s + 1) * (s ^ 2 + 1) + (s ^ 2 + 1) * -(s + 1) = 0 := by ring
    rw [h0, mul_zero, mul_zero]
  · rw [hγ.deriv, hν₂_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
    have h0 : -1 * ex1P2 s + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) = 0 := by
      dsimp [ex1P2]; ring
    rw [h0, mul_zero, mul_zero]

/-- Explicit formula for the generalized tangent `μ(s) = ν₁(s) ×ₗ ν₂(s)` of `example1Curve`. -/
theorem example1_mu_eq (s : ℝ) :
    spacelikeMu example1Nu1 example1Nu2 s =
      -(Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1))⁻¹ • ![1, s + 1, s ^ 2 + 1] := by
  have hp1 : 0 < ex1P1 s := ex1P1_pos s
  have hp2 : 0 < ex1P2 s := ex1P2_pos s
  have hν₁_eq : example1Nu1 s = (Real.sqrt (ex1P2 s))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl
  have hν₂_eq := example1Nu2_eq s
  rw [spacelikeMu_apply, hν₁_eq, hν₂_eq, lorentzCross_smul_left, lorentzCross_smul_right,
    lorentzCross_vec3]
  have hvec : ![-( (s ^ 2 + 1) * (s ^ 2 + 1) - -(s + 1) * (s + 1)),
      -(0 * (s ^ 2 + 1) - -(s + 1) * ex1P2 s),
      0 * (s + 1) - (s ^ 2 + 1) * ex1P2 s] = (-ex1P2 s) • ![1, s + 1, s ^ 2 + 1] := by
    ext i; fin_cases i <;> simp [ex1P2] <;> ring
  rw [hvec, smul_smul, smul_smul, Real.sqrt_mul hp1.le]
  have hsq1 : Real.sqrt (ex1P1 s) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hsq2 : Real.sqrt (ex1P2 s) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
  have hscal : (Real.sqrt (ex1P2 s))⁻¹ * (Real.sqrt (ex1P1 s) * Real.sqrt (ex1P2 s))⁻¹ *
      -ex1P2 s = -(Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1))⁻¹ := by
    change _ = -(Real.sqrt (ex1P1 s))⁻¹
    field_simp [hsq1, hsq2]
    rw [Real.sq_sqrt hp2.le]
  rw [hscal]

/-- Constant unit spacelike causal sign `δ(s) = 1` along `example1Curve`. -/
theorem example1_delta_eq (s : ℝ) : spacelikeDelta example1Nu1 s = 1 :=
  (example1_isSpacelikeFramedCurveOn s (Set.mem_univ s)).2.2.2.1.elim
    (fun h ↦ h.1) fun h ↦ by
      exfalso
      have hp2 : 0 < ex1P2 s := ex1P2_pos s
      have hν₁_eq : example1Nu1 s = (Real.sqrt (ex1P2 s))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl
      have h1 : signedInner (singleTimelikeSign 0) (example1Nu1 s) (example1Nu1 s) = 1 := by
        rw [hν₁_eq, signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
        have hnum : -0 * 0 + (s ^ 2 + 1) * (s ^ 2 + 1) + -(s + 1) * -(s + 1) = ex1P2 s := by
          dsimp [ex1P2]; ring
        rw [hnum, show (Real.sqrt (ex1P2 s))⁻¹ * ((Real.sqrt (ex1P2 s))⁻¹ * ex1P2 s) =
            ex1P2 s / Real.sqrt (ex1P2 s) ^ 2 by ring, Real.sq_sqrt hp2.le, div_self hp2.ne']
      linarith [h.1, h1]

/-- Exact speed-like framed curvature `α(s) = -s² √(s⁴ + 3s² + 2s + 1)` of `example1Curve`. -/
theorem example1_alpha_eq (s : ℝ) :
    spacelikeAlpha example1Curve example1Nu1 example1Nu2 s =
      -(s ^ 2 * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1)) := by
  have hp1 : 0 < ex1P1 s := ex1P1_pos s
  rw [spacelikeAlpha_apply, (example1_hasDerivAt_curve s).deriv, example1_mu_eq,
    signedInner_smul_left, signedInner_smul_right, lorentzInner_vec3]
  have hnum : -1 * 1 + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) = ex1P1 s := by
    dsimp [ex1P1]; ring
  change s ^ 2 * (-(Real.sqrt (ex1P1 s))⁻¹ * (-1 * 1 + (s + 1) * (s + 1) +
    (s ^ 2 + 1) * (s ^ 2 + 1))) = -(s ^ 2 * Real.sqrt (ex1P1 s))
  rw [hnum]
  have hsq1 : Real.sqrt (ex1P1 s) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have h2 : Real.sqrt (ex1P1 s) ^ 2 = ex1P1 s := Real.sq_sqrt hp1.le
  field_simp [hsq1]
  rw [h2]

/-- The unique singular point of `example1Curve` is `s = 0`. -/
theorem example1_singular_iff (s : ℝ) : deriv example1Curve s = 0 ↔ s = 0 := by
  rw [example1_isSpacelikeFramedCurveOn.deriv_eq_zero_iff (Set.mem_univ s), example1_alpha_eq]
  have hsq : Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (ex1P1_pos s)).ne'
  simp [hsq]

/-- At every regular parameter `s ≠ 0`, `deriv example1Curve s` is strictly spacelike in `ℝ₁³`. -/
theorem example1_isSpacelike3_deriv {s : ℝ} (hs : s ≠ 0) :
    IsSpacelike3 (deriv example1Curve s) := by
  rw [isSpacelike3_iff, minkowski3Inner_def, minkowski3Sign_def,
    example1_isSpacelikeFramedCurveOn.deriv_curve_eq (Set.mem_univ s),
    signedInner_smul_left, signedInner_smul_right,
    example1_isSpacelikeFramedCurveOn.signedInner_mu_self (Set.mem_univ s),
    example1_alpha_eq, mul_one]
  have hpos : 0 < s ^ 2 * Real.sqrt (s ^ 4 + 3 * s ^ 2 + 2 * s + 1) :=
    mul_pos (sq_pos_of_ne_zero hs) (Real.sqrt_pos.mpr (ex1P1_pos s))
  nlinarith

/-- Explicit Frenet-type derivative equations for `example1Curve` on `ℝ` with exact curvatures
`(example1L1, example1L2, example1L3)`. -/
theorem example1_hasSpacelikeFrenetOn :
    HasSpacelikeFrenetOn Set.univ example1Nu1 example1Nu2 example1L1 example1L2 example1L3 := by
  have hf := hasSpacelikeFrenetOn_of_isSpacelikeFramedCurveOn uniqueDiffOn_univ
    example1_isSpacelikeFramedCurveOn
  have hl1 : (fun s ↦ -spacelikeDelta example1Nu1 s *
      signedInner (singleTimelikeSign 0) (deriv example1Nu1 s) (example1Nu2 s)) = example1L1 := by
    funext s
    have hp1 : 0 < ex1P1 s := ex1P1_pos s
    have hp2 : 0 < ex1P2 s := ex1P2_pos s
    have hsq1 : Real.sqrt (ex1P1 s) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hsq2 : Real.sqrt (ex1P2 s) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hν₂_eq := example1Nu2_eq s
    rw [example1_delta_eq, (example1_hasDerivAt_nu1 s).deriv, hν₂_eq, signedInner_smul_left,
      signedInner_smul_right, lorentzInner_vec3]
    have hnum : -0 * ex1P2 s + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) = ex1P2 s := by
      dsimp [ex1P2]; ring
    rw [hnum, Real.sqrt_mul hp1.le]
    change -(1 : ℝ) * (((s ^ 2 + 2 * s - 1) / (ex1P2 s * Real.sqrt (ex1P2 s))) *
      ((Real.sqrt (ex1P1 s) * Real.sqrt (ex1P2 s))⁻¹ * ex1P2 s)) = example1L1 s
    rw [example1L1_apply]
    change _ = -(s ^ 2 + 2 * s - 1) / (ex1P2 s * Real.sqrt (ex1P1 s))
    have hp2_ne : ex1P2 s ≠ 0 := hp2.ne'
    field_simp [hsq1, hsq2, hp2_ne]
    rw [Real.sq_sqrt hp2.le]
  have hl2 : (fun s ↦ signedInner (singleTimelikeSign 0) (deriv example1Nu1 s)
      (spacelikeMu example1Nu1 example1Nu2 s)) = example1L2 := by
    funext s
    have hp1 : 0 < ex1P1 s := ex1P1_pos s
    have hp2 : 0 < ex1P2 s := ex1P2_pos s
    have hsq1 : Real.sqrt (ex1P1 s) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hsq2 : Real.sqrt (ex1P2 s) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    rw [(example1_hasDerivAt_nu1 s).deriv, example1_mu_eq, signedInner_smul_left,
      signedInner_smul_right, lorentzInner_vec3]
    have hnum : -0 * 1 + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) = ex1P2 s := by
      dsimp [ex1P2]; ring
    have hex2 : s ^ 4 + 3 * s ^ 2 + 2 * s + 2 = ex1P2 s := by dsimp [ex1P2]; ring
    rw [hnum, example1L2_apply, show s ^ 4 + 3 * s ^ 2 + 2 * s + 1 = ex1P1 s from rfl, hex2]
    change ((s ^ 2 + 2 * s - 1) / (ex1P2 s * Real.sqrt (ex1P2 s))) *
        (-(Real.sqrt (ex1P1 s))⁻¹ * ex1P2 s) =
      -(s ^ 2 + 2 * s - 1) / Real.sqrt (ex1P1 s * ex1P2 s)
    rw [Real.sqrt_mul hp1.le]
    have hp2_ne : ex1P2 s ≠ 0 := hp2.ne'
    field_simp [hsq1, hsq2, hp2_ne]
  have hl3 : (fun s ↦ signedInner (singleTimelikeSign 0) (deriv example1Nu2 s)
      (spacelikeMu example1Nu1 example1Nu2 s)) = example1L3 := by
    funext s
    have hp1 : 0 < ex1P1 s := ex1P1_pos s
    have hp2 : 0 < ex1P2 s := ex1P2_pos s
    have hsq1 : Real.sqrt (ex1P1 s) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
    have hsq2 : Real.sqrt (ex1P2 s) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
    have hc : HasDerivAt (fun r ↦ -(Real.sqrt (ex1P1 r))⁻¹)
        (-(-((4 * s ^ 3 + 6 * s + 2) / (2 * ex1P1 s * Real.sqrt (ex1P1 s))))) s :=
      (hasDerivAt_inv_sqrt (hasDerivAt_ex1P1 s) hp1).fun_neg
    have hv : HasDerivAt (fun r : ℝ ↦ ![1, r + 1, r ^ 2 + 1]) ![0, 1, 2 * s] s :=
      hasDerivAt_vec3 (hasDerivAt_const s (1 : ℝ))
        (((hasDerivAt_id s).add (hasDerivAt_const s 1)).congr_deriv (by ring))
        (((hasDerivAt_pow 2 s).add (hasDerivAt_const s 1)).congr_deriv (by ring))
    have hmu_eq_fn : spacelikeMu example1Nu1 example1Nu2 =
        fun r ↦ -(Real.sqrt (ex1P1 r))⁻¹ • ![1, r + 1, r ^ 2 + 1] := funext example1_mu_eq
    have hmu_d : HasDerivAt (spacelikeMu example1Nu1 example1Nu2)
        ((-(-((4 * s ^ 3 + 6 * s + 2) / (2 * ex1P1 s * Real.sqrt (ex1P1 s))))) •
            ![1, s + 1, s ^ 2 + 1] +
          -(Real.sqrt (ex1P1 s))⁻¹ • ![0, 1, 2 * s]) s := by
      rw [hmu_eq_fn]
      exact hasDerivAt_smul_vec hc hv
    have hd_sum := signedInner_deriv_eq_zero_of_const_on uniqueDiffOn_univ (Set.mem_univ s)
      (example1_differentiableAt_nu2 s) hmu_d.differentiableAt
      (fun r _ ↦ by
        rw [signedInner_comm]
        exact signedInner_spacelikeMu_nu2 example1Nu1 example1Nu2 r)
    have hν₂_eq := example1Nu2_eq s
    have hperp : signedInner (singleTimelikeSign 0) (example1Nu2 s) ![1, s + 1, s ^ 2 + 1] = 0 := by
      rw [hν₂_eq, signedInner_smul_left, lorentzInner_vec3]
      have h0 : -ex1P2 s * 1 + (s + 1) * (s + 1) + (s ^ 2 + 1) * (s ^ 2 + 1) = 0 := by
        dsimp [ex1P2]; ring
      rw [h0, mul_zero]
    have hinner_d : signedInner (singleTimelikeSign 0) (example1Nu2 s)
        (deriv (spacelikeMu example1Nu1 example1Nu2) s) =
        -((2 * s ^ 3 + 3 * s + 1) / (Real.sqrt (ex1P1 s) * Real.sqrt (ex1P1 s * ex1P2 s))) := by
      rw [hmu_d.deriv, signedInner_add_right, signedInner_smul_right, signedInner_smul_right,
        hperp, mul_zero, zero_add, hν₂_eq, signedInner_smul_left, lorentzInner_vec3]
      have hnum : -ex1P2 s * 0 + (s + 1) * 1 + (s ^ 2 + 1) * (2 * s) = 2 * s ^ 3 + 3 * s + 1 := by
        ring
      rw [hnum, Real.sqrt_mul hp1.le]
      field_simp [hsq1, hsq2]
    have hl3_eq : signedInner (singleTimelikeSign 0) (deriv example1Nu2 s)
        (spacelikeMu example1Nu1 example1Nu2 s) =
        (2 * s ^ 3 + 3 * s + 1) / (Real.sqrt (ex1P1 s) * Real.sqrt (ex1P1 s * ex1P2 s)) := by
      linarith [hd_sum, hinner_d]
    rw [hl3_eq, example1L3_apply]
    change (2 * s ^ 3 + 3 * s + 1) / (Real.sqrt (ex1P1 s) * Real.sqrt (ex1P1 s * ex1P2 s)) =
      (2 * s ^ 3 + 3 * s + 1) / Real.sqrt (ex1P1 s * ex1P8 s)
    conv_rhs => rw [ex1P8_eq_mul, Real.sqrt_mul hp1.le]
  rw [← hl1, ← hl2, ← hl3]
  exact hf

/-- Explicit counterexample refuting the printed `l₁(s)` formula on `example1Curve`: at `s = 0`
the printed expression vanishes whereas `example1L1 0 = 1 / 2`, so no Frenet tuple
`(example1PrintedL1, l₂, l₃)` can satisfy `HasSpacelikeFrenetOn` along `(example1Nu1,
example1Nu2)`. -/
theorem example1_printed_l1_counterexample :
    example1PrintedL1 0 = 0 ∧
      example1L1 0 = 1 / 2 ∧
      minkowski3Inner (deriv example1Nu1 0) (example1Nu2 0) = -(1 / 2) ∧
      ¬ ∃ l₂ l₃, HasSpacelikeFrenetOn Set.univ example1Nu1 example1Nu2 example1PrintedL1 l₂ l₃ := by
  have hp0 : example1PrintedL1 0 = 0 := by simp [example1PrintedL1_apply]
  have hl0 : example1L1 0 = 1 / 2 := by simp [example1L1_apply]; norm_num
  have hinner0 : minkowski3Inner (deriv example1Nu1 0) (example1Nu2 0) = -(1 / 2) := by
    have h1 := l₁_eq_neg_spacelikeDelta_mul_inner example1_isSpacelikeFramedCurveOn
      example1_hasSpacelikeFrenetOn (Set.mem_univ (0 : ℝ))
    rw [example1_delta_eq, hl0, ← minkowski3Sign_def, ← minkowski3Inner_def] at h1
    linarith
  refine ⟨hp0, hl0, hinner0, ?_⟩
  rintro ⟨l₂, l₃, hf⟩
  have hbad := l₁_eq_neg_spacelikeDelta_mul_inner example1_isSpacelikeFramedCurveOn hf
    (Set.mem_univ (0 : ℝ))
  rw [example1_delta_eq, ← minkowski3Sign_def, ← minkowski3Inner_def, hinner0] at hbad
  linarith

private lemma ex1_r0m_pos (s : ℝ) :
    0 < (example1Nu2 s 0 - example1Nu2 s 1 + example1Nu1 s 1 - example1Nu1 s 0) / 2 := by
  have hp1 : 0 < ex1P1 s := ex1P1_pos s
  have hp2 : 0 < ex1P2 s := ex1P2_pos s
  have hν₁_eq : example1Nu1 s = (Real.sqrt (ex1P2 s))⁻¹ • ![0, s ^ 2 + 1, -(s + 1)] := rfl
  have hν₂_eq := example1Nu2_eq s
  have hterm1 : 0 < example1Nu2 s 0 - example1Nu2 s 1 := by
    rw [hν₂_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdiff : ex1P2 s - (s + 1) = s ^ 4 + 2 * s ^ 2 + (s + 1 / 2) ^ 2 + 3 / 4 := by
      dsimp [ex1P2]; ring
    have hpos_num : 0 < ex1P2 s - (s + 1) := by
      rw [hdiff]; linarith [sq_nonneg (s ^ 2), sq_nonneg s, sq_nonneg (s + 1 / 2)]
    nlinarith [inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hp1 hp2))]
  have hterm2 : 0 < example1Nu1 s 1 - example1Nu1 s 0 := by
    rw [hν₁_eq]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hp2)) (by positivity)
  linarith

/-- The smooth spinor lift `example1Spinor` represents the moving frame `(example1Nu1, example1Nu2)`
everywhere on `ℝ`. -/
theorem example1_representsSpacelikeFrameOn :
    RepresentsSpacelikeFrameOn Set.univ example1Nu1 example1Nu2 example1Spinor := by
  intro s _
  have hha : example1Nu1 s ∈ deSitter2 :=
    (example1_isSpacelikeFramedCurveOn s (Set.mem_univ s)).2.2.2.1.elim
      (fun h ↦ h.1) fun h ↦ by
        exfalso; have := example1_delta_eq s; rw [spacelikeDelta_apply] at this; linarith [h.1]
  have hhb : example1Nu2 s ∈ hyperbolic2 := by
    have h1 := (example1_isSpacelikeFramedCurveOn s (Set.mem_univ s)).2.2.2.1
    rcases h1 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exfalso; have := example1_delta_eq s; rw [spacelikeDelta_apply] at this; linarith
  have hab : minkowski3Inner (example1Nu1 s) (example1Nu2 s) = 0 :=
    example1_isSpacelikeFramedCurveOn.signedInner_nu1_nu2 (Set.mem_univ s)
  have hspin := spinor_from_pos_r0m hha hhb hab (ex1_r0m_pos s)
  rw [representsSpacelikeFrameAt_iff_spinorVec_ab]
  exact ⟨hspin.2.1, hspin.2.2, hspin.1⟩

/-- Global differentiability of `example1Spinor` at every parameter `s : ℝ` (including across the
singularity `s = 0`). -/
theorem example1_spinor_differentiable (s : ℝ) :
    ∃ φ', HasSpinorDerivAt example1Spinor φ' s := by
  have hd1 : DifferentiableAt ℝ example1Nu1 s := (example1_hasDerivAt_nu1 s).differentiableAt
  have hd2 : DifferentiableAt ℝ example1Nu2 s := example1_differentiableAt_nu2 s
  have hdc : DifferentiableAt ℝ (spacelikeMu example1Nu1 example1Nu2) s :=
    (hasDerivAt_lorentzCross hd1.hasDerivAt hd2.hasDerivAt).differentiableAt
  have hdc1 : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ example1Nu1 r i) s :=
    differentiableAt_pi.mp hd1
  have hdc2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ example1Nu2 r i) s :=
    differentiableAt_pi.mp hd2
  have hdcc : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ spacelikeMu example1Nu1 example1Nu2 r i) s :=
    differentiableAt_pi.mp hdc
  let r0m : ℝ → ℝ := fun r ↦ (example1Nu2 r 0 - example1Nu2 r 1 + example1Nu1 r 1 -
    example1Nu1 r 0) / 2
  have hr0m_diff : DifferentiableAt ℝ r0m s :=
    ((((hdc2 0).sub (hdc2 1)).add (hdc1 1)).sub (hdc1 0)).div_const 2
  have hr0m_pos : 0 < r0m s := ex1_r0m_pos s
  let u₀ : ℝ → ℝ := fun r ↦ Real.sqrt (r0m r)
  have hu0_diff : DifferentiableAt ℝ u₀ s :=
    (hr0m_diff.hasDerivAt.sqrt hr0m_pos.ne').differentiableAt
  have h2u0_ne : 2 * u₀ s ≠ 0 := mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hr0m_pos).ne'
  let v₀ : ℝ → ℝ := fun r ↦ (1 - spacelikeMu example1Nu1 example1Nu2 r 2) / (2 * u₀ r)
  let u₁ : ℝ → ℝ := fun r ↦ (example1Nu1 r 2 - example1Nu2 r 2) / (2 * u₀ r)
  let v₁ : ℝ → ℝ := fun r ↦
    (spacelikeMu example1Nu1 example1Nu2 r 1 - spacelikeMu example1Nu1 example1Nu2 r 0) / (2 * u₀ r)
  have hv0_diff : DifferentiableAt ℝ v₀ s :=
    ((differentiableAt_const 1).sub (hdcc 2)).div (hu0_diff.const_mul 2) h2u0_ne
  have hu1_diff : DifferentiableAt ℝ u₁ s :=
    ((hdc1 2).sub (hdc2 2)).div (hu0_diff.const_mul 2) h2u0_ne
  have hv1_diff : DifferentiableAt ℝ v₁ s :=
    ((hdcc 1).sub (hdcc 0)).div (hu0_diff.const_mul 2) h2u0_ne
  have hre0 : DifferentiableAt ℝ (fun r ↦ (example1Spinor r 0).re) s := by
    have hfn : (fun r ↦ (example1Spinor r 0).re) = fun r ↦ ⅟(2 : ℝ) * (v₀ r + u₀ r) := rfl
    rw [hfn]; exact (hv0_diff.add hu0_diff).const_mul (⅟(2 : ℝ))
  have him0 : DifferentiableAt ℝ (fun r ↦ (example1Spinor r 0).im) s := by
    have hfn : (fun r ↦ (example1Spinor r 0).im) = fun r ↦ ⅟(2 : ℝ) * (v₀ r - u₀ r) := rfl
    rw [hfn]; exact (hv0_diff.sub hu0_diff).const_mul (⅟(2 : ℝ))
  have hre1 : DifferentiableAt ℝ (fun r ↦ (example1Spinor r 1).re) s := by
    have hfn : (fun r ↦ (example1Spinor r 1).re) = fun r ↦ ⅟(2 : ℝ) * (v₁ r + u₁ r) := rfl
    rw [hfn]; exact (hv1_diff.add hu1_diff).const_mul (⅟(2 : ℝ))
  have him1 : DifferentiableAt ℝ (fun r ↦ (example1Spinor r 1).im) s := by
    have hfn : (fun r ↦ (example1Spinor r 1).im) = fun r ↦ ⅟(2 : ℝ) * (v₁ r - u₁ r) := rfl
    rw [hfn]; exact (hv1_diff.sub hu1_diff).const_mul (⅟(2 : ℝ))
  refine ⟨![⟨deriv (fun r ↦ (example1Spinor r 0).re) s,
      deriv (fun r ↦ (example1Spinor r 0).im) s⟩,
    ⟨deriv (fun r ↦ (example1Spinor r 1).re) s,
      deriv (fun r ↦ (example1Spinor r 1).im) s⟩], fun k ↦ ?_⟩
  fin_cases k
  · exact ⟨hre0.hasDerivAt, him0.hasDerivAt⟩
  · exact ⟨hre1.hasDerivAt, him1.hasDerivAt⟩

/-- `example1Spinor` satisfies the single spacelike spinor differential equation globally on `ℝ`
(including across the singular point `s = 0`). -/
theorem example1_spinor_ode (s : ℝ) :
    HasSpinorDerivAt example1Spinor
      ((2⁻¹ : ℝ) • ((hypJ * algebraMap ℝ HypNum (example1L1 s)) • example1Spinor s -
        (algebraMap ℝ HypNum (example1L2 s) + hypJ * algebraMap ℝ HypNum (example1L3 s)) •
          spinorMate (example1Spinor s))) s := by
  obtain ⟨φ', hφ'⟩ := example1_spinor_differentiable s
  exact hφ'.congr_deriv (spacelike_spinor_deriv_eq uniqueDiffOn_univ
    example1_hasSpacelikeFrenetOn example1_representsSpacelikeFrameOn hφ' (Set.mem_univ s))

/-- At `s = 1`, the printed spinor radicands write `√(s⁴ + 3s² + 2s + 2)` in place of
`√(s⁴ + 3s² + 2s + 1)` inside the numerator (hence mismatching both `ν₂ 1 + j ν₁ 1` and
`ν₂ 0 + j ν₁ 0`), and both printed radicands have negative split-complex norm and admit no
square root in `HypNum`. -/
theorem example1_printed_spinor_radicand_discrepancy :
    example1PrintedPhi1Sq 1 + example1PrintedPhi2Sq 1 ≠
        algebraMap ℝ HypNum (example1Nu2 1 1) + hypJ * algebraMap ℝ HypNum (example1Nu1 1 1) ∧
      example1PrintedPhi1Sq 1 + example1PrintedPhi2Sq 1 ≠
        algebraMap ℝ HypNum (example1Nu2 1 0) + hypJ * algebraMap ℝ HypNum (example1Nu1 1 0) ∧
      (¬ ∃ z : HypNum, z ^ 2 = example1PrintedPhi1Sq 1) ∧
      (¬ ∃ z : HypNum, z ^ 2 = example1PrintedPhi2Sq 1) := by
  have h8pos : (0 : ℝ) < 8 := by norm_num
  have h56pos : (0 : ℝ) < 56 := by norm_num
  have hsqrt8_sq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt h8pos.le
  have hsqrt56_sq : Real.sqrt 56 ^ 2 = 56 := Real.sq_sqrt h56pos.le
  have hsqrt56_ne : Real.sqrt 56 ≠ 0 := (Real.sqrt_pos.mpr h56pos).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have him := congrArg QuadraticAlgebra.im heq
    simp only [example1PrintedPhi1Sq, example1PrintedPhi2Sq, example1Nu2_apply, example1Nu1_apply,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, im_hypJ, re_hypJ, QuadraticAlgebra.algebraMap_re,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, zero_mul, add_zero, mul_one] at him
    norm_num at him
    have hsq_eq : (2 * Real.sqrt 8 / Real.sqrt 56) ^ 2 = (2 / Real.sqrt 8) ^ 2 := by
      have h1 : 2 * Real.sqrt 8 / Real.sqrt 56 = 2 / Real.sqrt 8 := by
        rw [div_eq_mul_inv (2 : ℝ), mul_comm 2 (Real.sqrt 8)⁻¹, ← him]
        field_simp [hsqrt56_ne]; ring
      rw [h1]
    have hdiv_sq1 : (2 * Real.sqrt 8 / Real.sqrt 56) ^ 2 = 4 * 8 / 56 := by
      rw [div_pow, mul_pow, hsqrt8_sq, hsqrt56_sq]; norm_num
    have hdiv_sq2 : (2 / Real.sqrt 8) ^ 2 = 4 / 8 := by
      rw [div_pow, hsqrt8_sq]; norm_num
    rw [hdiv_sq1, hdiv_sq2] at hsq_eq
    norm_num at hsq_eq
  · intro heq
    have him := congrArg QuadraticAlgebra.im heq
    simp only [example1PrintedPhi1Sq, example1PrintedPhi2Sq, example1Nu2_apply, example1Nu1_apply,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, im_hypJ, re_hypJ, QuadraticAlgebra.algebraMap_re,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero, add_zero, mul_one] at him
    norm_num at him
    have hzero : 2 * Real.sqrt 8 / Real.sqrt 56 = 0 := by
      rw [← him]; field_simp [hsqrt56_ne]; ring
    have hpos : 0 < 2 * Real.sqrt 8 / Real.sqrt 56 := by positivity
    linarith
  · rintro ⟨z, hz⟩
    have hnorm := congrArg QuadraticAlgebra.norm hz
    rw [map_pow] at hnorm
    have hpos : 0 ≤ QuadraticAlgebra.norm z ^ 2 := sq_nonneg _
    rw [hnorm, SplitComplex.norm_eq_re_sq_sub_im_sq] at hpos
    have hneg : (example1PrintedPhi1Sq 1).re ^ 2 - (example1PrintedPhi1Sq 1).im ^ 2 < 0 := by
      have hre : (example1PrintedPhi1Sq 1).re = 1 / Real.sqrt 56 := by
        simp only [example1PrintedPhi1Sq, QuadraticAlgebra.re_smul, smul_eq_mul]
        norm_num; field_simp [hsqrt56_ne]
      have him : (example1PrintedPhi1Sq 1).im = (4 + Real.sqrt 8) / Real.sqrt 56 := by
        simp only [example1PrintedPhi1Sq, QuadraticAlgebra.im_smul, smul_eq_mul]
        norm_num; field_simp [hsqrt56_ne]; ring
      rw [hre, him, div_pow, div_pow, one_pow, hsqrt56_sq, div_sub_div_same]
      apply div_neg_of_neg_of_pos _ (by norm_num)
      nlinarith [Real.sqrt_nonneg 8]
    linarith
  · rintro ⟨z, hz⟩
    have hnorm := congrArg QuadraticAlgebra.norm hz
    rw [map_pow] at hnorm
    have hpos : 0 ≤ QuadraticAlgebra.norm z ^ 2 := sq_nonneg _
    rw [hnorm, SplitComplex.norm_eq_re_sq_sub_im_sq] at hpos
    have hneg : (example1PrintedPhi2Sq 1).re ^ 2 - (example1PrintedPhi2Sq 1).im ^ 2 < 0 := by
      have hre : (example1PrintedPhi2Sq 1).re = 1 / Real.sqrt 56 := by
        simp only [example1PrintedPhi2Sq, QuadraticAlgebra.re_smul, smul_eq_mul]
        norm_num; field_simp [hsqrt56_ne]
      have him : (example1PrintedPhi2Sq 1).im = (-4 + Real.sqrt 8) / Real.sqrt 56 := by
        simp only [example1PrintedPhi2Sq, QuadraticAlgebra.im_smul, smul_eq_mul]
        norm_num; field_simp [hsqrt56_ne]; ring
      rw [hre, him, div_pow, div_pow, one_pow, hsqrt56_sq, div_sub_div_same]
      apply div_neg_of_neg_of_pos _ (by norm_num)
      nlinarith [Real.sqrt_nonneg 8, hsqrt8_sq]
    linarith

end Example1

/-! ### 2. Singular Timelike Framed Curve -/

section Example2

/-- Timelike framed curve in `ℝ₁³` with unique singular point at `s = 3`. -/
noncomputable def example2Curve (s : ℝ) : Fin 3 → ℝ :=
  ![2 * (s - 3) * Real.sinh s - 2 * Real.cosh s,
    -2 * (s - 3) * Real.cosh s + 2 * Real.sinh s,
    s ^ 2 / 2 - 3 * s]

/-- Definitional unfolding lemma for `example2Curve`. -/
lemma example2Curve_def (s : ℝ) :
    example2Curve s = ![2 * (s - 3) * Real.sinh s - 2 * Real.cosh s,
      -2 * (s - 3) * Real.cosh s + 2 * Real.sinh s, s ^ 2 / 2 - 3 * s] := rfl

/-- Pointwise evaluation lemma for `example2Curve`. -/
lemma example2Curve_apply (s : ℝ) :
    example2Curve s = ![2 * (s - 3) * Real.sinh s - 2 * Real.cosh s,
      -2 * (s - 3) * Real.cosh s + 2 * Real.sinh s, s ^ 2 / 2 - 3 * s] := rfl

/-- First spacelike normal leg `ν₁(s) ∈ S₁²` along `example2Curve`. -/
noncomputable def example2Nu1 (s : ℝ) : Fin 3 → ℝ :=
  ![Real.sinh s, -Real.cosh s, 0]

/-- Definitional unfolding lemma for `example2Nu1`. -/
lemma example2Nu1_def (s : ℝ) : example2Nu1 s = ![Real.sinh s, -Real.cosh s, 0] := rfl

/-- Pointwise evaluation lemma for `example2Nu1`. -/
lemma example2Nu1_apply (s : ℝ) : example2Nu1 s = ![Real.sinh s, -Real.cosh s, 0] := rfl

/-- Printed second spacelike normal leg along `example2Curve`. -/
noncomputable def example2PrintedNu2 (s : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sqrt 3)⁻¹ * Real.cosh s, (Real.sqrt 3)⁻¹ * Real.sinh s, -2 * (Real.sqrt 3)⁻¹]

/-- Definitional unfolding lemma for `example2PrintedNu2`. -/
lemma example2PrintedNu2_def (s : ℝ) :
    example2PrintedNu2 s =
      ![-(Real.sqrt 3)⁻¹ * Real.cosh s, (Real.sqrt 3)⁻¹ * Real.sinh s, -2 * (Real.sqrt 3)⁻¹] :=
  rfl

/-- Pointwise evaluation lemma for `example2PrintedNu2`. -/
lemma example2PrintedNu2_apply (s : ℝ) :
    example2PrintedNu2 s =
      ![-(Real.sqrt 3)⁻¹ * Real.cosh s, (Real.sqrt 3)⁻¹ * Real.sinh s, -2 * (Real.sqrt 3)⁻¹] :=
  rfl

/-- Printed future-directed unit timelike tangent leg `μ(s) ∈ H₀²` along `example2Curve`. -/
noncomputable def example2PrintedMu (s : ℝ) : Fin 3 → ℝ :=
  ![2 * (Real.sqrt 3)⁻¹ * Real.cosh s, -2 * (Real.sqrt 3)⁻¹ * Real.sinh s, (Real.sqrt 3)⁻¹]

/-- Definitional unfolding lemma for `example2PrintedMu`. -/
lemma example2PrintedMu_def (s : ℝ) :
    example2PrintedMu s =
      ![2 * (Real.sqrt 3)⁻¹ * Real.cosh s, -2 * (Real.sqrt 3)⁻¹ * Real.sinh s, (Real.sqrt 3)⁻¹] :=
  rfl

/-- Pointwise evaluation lemma for `example2PrintedMu`. -/
lemma example2PrintedMu_apply (s : ℝ) :
    example2PrintedMu s =
      ![2 * (Real.sqrt 3)⁻¹ * Real.cosh s, -2 * (Real.sqrt 3)⁻¹ * Real.sinh s, (Real.sqrt 3)⁻¹] :=
  rfl

/-- Oriented second spacelike normal leg `ν₂(s) = -example2PrintedNu2 s` satisfying
`ν₁(s) ×ₗ ν₂(s) = example2PrintedMu s`. -/
noncomputable def example2Nu2 (s : ℝ) : Fin 3 → ℝ := -example2PrintedNu2 s

/-- Definitional unfolding lemma for `example2Nu2`. -/
lemma example2Nu2_def (s : ℝ) : example2Nu2 s = -example2PrintedNu2 s := rfl

/-- Pointwise evaluation lemma for `example2Nu2`. -/
lemma example2Nu2_apply (s : ℝ) : example2Nu2 s = -example2PrintedNu2 s := rfl

/-- Explicit coordinate formula for `example2Nu2`. -/
lemma example2Nu2_eq (s : ℝ) :
    example2Nu2 s =
      ![(Real.sqrt 3)⁻¹ * Real.cosh s, -(Real.sqrt 3)⁻¹ * Real.sinh s, 2 * (Real.sqrt 3)⁻¹] := by
  ext i; fin_cases i <;> simp [example2Nu2_def, example2PrintedNu2_apply]

/-- Explicit closed-form global unit hyperbolic spinor lift representing the oriented moving frame
`(example2Nu1, example2PrintedMu, example2Nu2)` on all of `ℝ`. -/
noncomputable def example2Spinor (s : ℝ) : HypSpinor :=
  let k₁ := Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)
  let k₂ := Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)
  ![-(algebraMap ℝ HypNum k₁ * hypJ * hypExp (-(s / 2))),
    -(algebraMap ℝ HypNum k₂ * hypExp (s / 2))]

/-- Definitional unfolding lemma for `example2Spinor`. -/
lemma example2Spinor_def (s : ℝ) :
    example2Spinor s =
      let k₁ := Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)
      let k₂ := Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)
      ![-(algebraMap ℝ HypNum k₁ * hypJ * hypExp (-(s / 2))),
        -(algebraMap ℝ HypNum k₂ * hypExp (s / 2))] := rfl

/-- Pointwise evaluation lemma for `example2Spinor`. -/
lemma example2Spinor_apply (s : ℝ) :
    example2Spinor s =
      let k₁ := Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)
      let k₂ := Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)
      ![-(algebraMap ℝ HypNum k₁ * hypJ * hypExp (-(s / 2))),
        -(algebraMap ℝ HypNum k₂ * hypExp (s / 2))] := rfl

private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt3_ne : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma inv_sqrt3_sq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
  rw [inv_pow, sqrt3_sq]; norm_num
private lemma two_div_sqrt3_sub_one_pos : 0 < (2 / Real.sqrt 3 - 1) / 2 := by
  have hlt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3, sqrt3_sq]
  have : 1 < 2 / Real.sqrt 3 := (one_lt_div sqrt3_pos).mpr hlt
  linarith

/-- Explicit derivative of `example2Curve`: `γ'(s) = √3 (s - 3) • example2PrintedMu s`. -/
theorem example2_hasDerivAt_curve (s : ℝ) :
    HasDerivAt example2Curve ((Real.sqrt 3 * (s - 3)) • example2PrintedMu s) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ 2 * (r - 3)) 2 s :=
    (((hasDerivAt_id s).sub (hasDerivAt_const s 3)).const_mul 2).congr_deriv (by ring)
  have h0 : HasDerivAt (fun r : ℝ ↦ 2 * (r - 3) * Real.sinh r - 2 * Real.cosh r)
      (2 * (s - 3) * Real.cosh s) s := by
    refine ((hlin.mul (Real.hasDerivAt_sinh s)).sub
      ((Real.hasDerivAt_cosh s).const_mul 2)).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun r : ℝ ↦ -2 * (r - 3) * Real.cosh r + 2 * Real.sinh r)
      (-2 * (s - 3) * Real.sinh s) s := by
    have hlin' : HasDerivAt (fun r : ℝ ↦ -2 * (r - 3)) (-2) s := by
      refine (((hasDerivAt_id s).sub (hasDerivAt_const s 3)).const_mul (-2)).congr_deriv ?_
      ring
    refine ((hlin'.mul (Real.hasDerivAt_cosh s)).add
      ((Real.hasDerivAt_sinh s).const_mul 2)).congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - 3 * r) (s - 3) s := by
    refine (((hasDerivAt_pow 2 s).div_const 2).sub
      ((hasDerivAt_id s).const_mul 3)).congr_deriv ?_
    ring
  refine (hasDerivAt_vec3 h0 h1 h2).congr_deriv ?_
  ext i; fin_cases i
  · simp [example2PrintedMu_apply]; field_simp [sqrt3_ne]
  · simp [example2PrintedMu_apply]; field_simp [sqrt3_ne]
  · simp [example2PrintedMu_apply]; field_simp [sqrt3_ne]

/-- Explicit Lorentz-cross discrepancy for the printed frame legs:
`minkowski3Cross (example2Nu1 s) (example2PrintedNu2 s) = -example2PrintedMu s`. -/
theorem example2_printed_cross_eq_neg_mu (s : ℝ) :
    minkowski3Cross (example2Nu1 s) (example2PrintedNu2 s) = -example2PrintedMu s := by
  change -signedCross3 (singleTimelikeSign 0) (example2Nu1 s) (example2PrintedNu2 s) =
    -example2PrintedMu s
  rw [example2Nu1_apply, example2PrintedNu2_apply, lorentzCross_vec3]
  ext i; fin_cases i
  · simp [example2PrintedMu_apply]; ring
  · simp [example2PrintedMu_apply]; ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.neg_apply, example2PrintedMu_apply]
    have hc : Real.sinh s ^ 2 - Real.cosh s ^ 2 = -1 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq s
    calc Real.sinh s * ((Real.sqrt 3)⁻¹ * Real.sinh s) -
          -Real.cosh s * (-(Real.sqrt 3)⁻¹ * Real.cosh s)
        = (Real.sqrt 3)⁻¹ * (Real.sinh s ^ 2 - Real.cosh s ^ 2) := by ring
      _ = -(Real.sqrt 3)⁻¹ := by rw [hc]; ring

/-- Direct derivative relations satisfied by the printed triad `(example2PrintedMu, example2Nu1,
example2PrintedNu2)` on `ℝ`. -/
theorem example2_printed_triad_ode (s : ℝ) :
    HasDerivAt example2PrintedMu ((2 * (Real.sqrt 3)⁻¹) • example2Nu1 s) s ∧
      HasDerivAt example2Nu1 ((2 * (Real.sqrt 3)⁻¹) • example2PrintedMu s +
        (Real.sqrt 3)⁻¹ • example2PrintedNu2 s) s ∧
      HasDerivAt example2PrintedNu2 (-(Real.sqrt 3)⁻¹ • example2Nu1 s) s := by
  have hμ : HasDerivAt example2PrintedMu ((2 * (Real.sqrt 3)⁻¹) • example2Nu1 s) s := by
    refine (hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul (2 * (Real.sqrt 3)⁻¹))
      ((Real.hasDerivAt_sinh s).const_mul (-2 * (Real.sqrt 3)⁻¹))
      (hasDerivAt_const s (Real.sqrt 3)⁻¹)).congr_deriv ?_
    ext i; fin_cases i <;> simp [example2Nu1_apply]
  have hν₁ : HasDerivAt example2Nu1 ((2 * (Real.sqrt 3)⁻¹) • example2PrintedMu s +
      (Real.sqrt 3)⁻¹ • example2PrintedNu2 s) s := by
    refine (hasDerivAt_vec3 (Real.hasDerivAt_sinh s) (Real.hasDerivAt_cosh s).fun_neg
      (hasDerivAt_const s 0)).congr_deriv ?_
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, example2PrintedMu_apply,
        example2PrintedNu2_apply, Matrix.cons_val_zero]
      have hcalc : (2 * (Real.sqrt 3)⁻¹) * (2 * (Real.sqrt 3)⁻¹ * Real.cosh s) +
          (Real.sqrt 3)⁻¹ * (-(Real.sqrt 3)⁻¹ * Real.cosh s) =
          3 * (Real.sqrt 3)⁻¹ ^ 2 * Real.cosh s := by ring
      rw [hcalc, inv_sqrt3_sq]; ring
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, example2PrintedMu_apply,
        example2PrintedNu2_apply, Matrix.cons_val_one]
      have hcalc : (2 * (Real.sqrt 3)⁻¹) * (-2 * (Real.sqrt 3)⁻¹ * Real.sinh s) +
          (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * Real.sinh s) =
          -(3 * (Real.sqrt 3)⁻¹ ^ 2 * Real.sinh s) := by ring
      change -Real.sinh s =
        (2 * (Real.sqrt 3)⁻¹) * (-2 * (Real.sqrt 3)⁻¹ * Real.sinh s) +
          (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹ * Real.sinh s)
      rw [hcalc, inv_sqrt3_sq]; ring
    · simp [example2PrintedMu_apply, example2PrintedNu2_apply]; ring
  have hν₂ : HasDerivAt example2PrintedNu2 (-(Real.sqrt 3)⁻¹ • example2Nu1 s) s := by
    refine (hasDerivAt_vec3 ((Real.hasDerivAt_cosh s).const_mul (-(Real.sqrt 3)⁻¹))
      ((Real.hasDerivAt_sinh s).const_mul (Real.sqrt 3)⁻¹)
      (hasDerivAt_const s (-2 * (Real.sqrt 3)⁻¹))).congr_deriv ?_
    ext i; fin_cases i <;> simp [example2Nu1_apply]
  exact ⟨hμ, hν₁, hν₂⟩

/-- Impossibility of the printed square-root radicand `(-1 - 2 / √3) e^(j s)` in `HypNum`: its
real part is strictly negative for all `s : ℝ`, whereas `(z ^ 2).re = z.re ^ 2 + z.im ^ 2 ≥ 0`. -/
theorem example2_printed_radicand_no_hyp_sqrt (s : ℝ) :
    ¬ ∃ z : HypNum, z ^ 2 = algebraMap ℝ HypNum (-1 - 2 / Real.sqrt 3) * hypExp s := by
  rintro ⟨z, hz⟩
  have hre := congrArg QuadraticAlgebra.re hz
  simp only [sq, QuadraticAlgebra.re_mul, one_mul, zero_mul, add_zero,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, re_hypExp,
    im_hypExp] at hre
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have hneg : -1 - 2 / Real.sqrt 3 < 0 := by
    have : 0 < 2 / Real.sqrt 3 := div_pos two_pos sqrt3_pos
    linarith
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-- `(example2Curve, example2Nu1, example2Nu2)` is a timelike framed curve on all of `ℝ`. -/
theorem example2_isTimelikeFramedCurveOn :
    IsTimelikeFramedCurveOn Set.univ example2Curve example2Nu1 example2Nu2 := by
  intro s _
  have hγ := example2_hasDerivAt_curve s
  have htri := example2_printed_triad_ode s
  have hν₁ := htri.2.1
  have hν₂ := htri.2.2.fun_neg
  refine ⟨hγ.differentiableAt, hν₁.differentiableAt, hν₂.differentiableAt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [example2Nu1_apply, lorentzInner_vec3]
    linear_combination Real.cosh_sq_sub_sinh_sq s
  · rw [example2Nu2_eq, lorentzInner_vec3]
    have hcalc : -((Real.sqrt 3)⁻¹ * Real.cosh s) * ((Real.sqrt 3)⁻¹ * Real.cosh s) +
        -(Real.sqrt 3)⁻¹ * Real.sinh s * (-(Real.sqrt 3)⁻¹ * Real.sinh s) +
        2 * (Real.sqrt 3)⁻¹ * (2 * (Real.sqrt 3)⁻¹) =
        (Real.sqrt 3)⁻¹ ^ 2 * (4 - (Real.cosh s ^ 2 - Real.sinh s ^ 2)) := by ring
    rw [hcalc, Real.cosh_sq_sub_sinh_sq, inv_sqrt3_sq]; norm_num
  · rw [example2Nu1_apply, example2Nu2_eq, lorentzInner_vec3]; ring
  · rw [hγ.deriv, example2PrintedMu_apply, example2Nu1_apply, signedInner_smul_left,
      lorentzInner_vec3]
    ring
  · rw [hγ.deriv, example2PrintedMu_apply, example2Nu2_eq, signedInner_smul_left,
      lorentzInner_vec3]
    have hcalc : -(2 * (Real.sqrt 3)⁻¹ * Real.cosh s) * ((Real.sqrt 3)⁻¹ * Real.cosh s) +
        -2 * (Real.sqrt 3)⁻¹ * Real.sinh s * (-(Real.sqrt 3)⁻¹ * Real.sinh s) +
        (Real.sqrt 3)⁻¹ * (2 * (Real.sqrt 3)⁻¹) =
        2 * (Real.sqrt 3)⁻¹ ^ 2 * (1 - (Real.cosh s ^ 2 - Real.sinh s ^ 2)) := by ring
    rw [hcalc, Real.cosh_sq_sub_sinh_sq]; ring

/-- With the oriented leg `example2Nu2`, the generalized tangent `timelikeMu example2Nu1
example2Nu2` equals `example2PrintedMu` everywhere on `ℝ`. -/
theorem example2_mu_eq (s : ℝ) :
    timelikeMu example2Nu1 example2Nu2 s = example2PrintedMu s := by
  rw [timelikeMu_apply]
  change minkowski3Cross (example2Nu1 s) (-example2PrintedNu2 s) = example2PrintedMu s
  rw [minkowski3Cross_neg_right, example2_printed_cross_eq_neg_mu, neg_neg]

/-- Exact speed-like framed curvature `α(s) = √3 (s - 3)` of `example2Curve`. -/
theorem example2_alpha_eq (s : ℝ) :
    timelikeAlpha example2Curve example2Nu1 example2Nu2 s = Real.sqrt 3 * (s - 3) := by
  rw [timelikeAlpha_apply, (example2_hasDerivAt_curve s).deriv, example2_mu_eq,
    signedInner_smul_left, ← example2_mu_eq,
    example2_isTimelikeFramedCurveOn.signedInner_mu_self (Set.mem_univ s)]
  ring

/-- The unique singular point of `example2Curve` is `s = 3`. -/
theorem example2_singular_iff (s : ℝ) : deriv example2Curve s = 0 ↔ s = 3 := by
  rw [example2_isTimelikeFramedCurveOn.deriv_eq_zero_iff (Set.mem_univ s), example2_alpha_eq,
    mul_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hs ↦ absurd hs sqrt3_ne) id, Or.inr⟩

/-- At every regular parameter `s ≠ 3`, `deriv example2Curve s` is strictly timelike in `ℝ₁³`. -/
theorem example2_isTimelike3_deriv {s : ℝ} (hs : s ≠ 3) :
    IsTimelike3 (deriv example2Curve s) := by
  rw [isTimelike3_iff, minkowski3Inner_def, minkowski3Sign_def,
    example2_isTimelikeFramedCurveOn.deriv_curve_eq (Set.mem_univ s),
    signedInner_smul_left, signedInner_smul_right,
    example2_isTimelikeFramedCurveOn.signedInner_mu_self (Set.mem_univ s),
    example2_alpha_eq, mul_neg_one]
  have hne : Real.sqrt 3 * (s - 3) ≠ 0 := mul_ne_zero sqrt3_ne (sub_ne_zero.mpr hs)
  nlinarith [sq_pos_of_ne_zero hne]

/-- Refutation of the printed claim that `s = 0` is a singular point of `example2Curve`:
`γ'(0) = (-6, 0, -3) ≠ 0`, while the actual singular point is `s = 3`. -/
theorem example2_printed_singular_erratum :
    deriv example2Curve 0 = ![-6, 0, -3] ∧
      deriv example2Curve 0 ≠ 0 ∧
      deriv example2Curve 3 = 0 := by
  refine ⟨?_, ?_, (example2_singular_iff 3).mpr rfl⟩
  · rw [(example2_hasDerivAt_curve 0).deriv]
    ext i; fin_cases i <;> simp [example2PrintedMu_apply] <;> field_simp [sqrt3_ne]; ring
  · rw [ne_eq, example2_singular_iff]; norm_num

/-- Explicit Frenet-type equations for the oriented timelike frame `(example2Nu1, example2Nu2)` on
`ℝ` with constant curvatures `l₁ = -(√3)⁻¹`, `l₂ = 2 (√3)⁻¹`, and `l₃ = 0`. -/
theorem example2_hasTimelikeFrenetOn :
    HasTimelikeFrenetOn Set.univ example2Nu1 example2Nu2
      (fun _ ↦ -(Real.sqrt 3)⁻¹) (fun _ ↦ 2 * (Real.sqrt 3)⁻¹) 0 := by
  intro s _
  have htri := example2_printed_triad_ode s
  have hμ_fn : timelikeMu example2Nu1 example2Nu2 = example2PrintedMu := funext example2_mu_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hμ_fn]
    simpa only [Pi.zero_apply, zero_smul, add_zero] using htri.1
  · refine htri.2.1.congr_deriv ?_
    rw [example2_mu_eq, example2Nu2_def]; module
  · have hν₂_fn : example2Nu2 = fun r ↦ -example2PrintedNu2 r := rfl
    rw [hν₂_fn]
    refine htri.2.2.fun_neg.congr_deriv ?_
    simp only [Pi.zero_apply, zero_smul, zero_sub, neg_smul, neg_neg]

/-- `example2Spinor` represents the oriented timelike moving frame `(example2Nu1,
example2PrintedMu, example2Nu2)` globally on `ℝ`. -/
theorem example2_representsTimelikeFrameOn :
    RepresentsTimelikeFrameOn Set.univ example2Nu1 example2Nu2 example2Spinor := by
  intro s _
  set k₁ := Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)
  set k₂ := Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)
  have hk1_sq : k₁ ^ 2 = (2 / Real.sqrt 3 - 1) / 2 := Real.sq_sqrt two_div_sqrt3_sub_one_pos.le
  have hk2_sq : k₂ ^ 2 = (2 / Real.sqrt 3 + 1) / 2 :=
    Real.sq_sqrt (by linarith [two_div_sqrt3_sub_one_pos])
  have hk12_sq : (k₁ * k₂) ^ 2 = ((2 * Real.sqrt 3)⁻¹) ^ 2 := by
    rw [mul_pow, hk1_sq, hk2_sq, inv_pow, mul_pow, sqrt3_sq]
    field_simp [sqrt3_ne]
    nlinarith [sqrt3_sq]
  have hk12 : k₁ * k₂ = (2 * Real.sqrt 3)⁻¹ :=
    (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (mul_nonneg zero_le_two sqrt3_pos.le))).mp hk12_sq
  have hre0 : (example2Spinor s 0).re = k₁ * Real.sinh (s / 2) := by
    simp [example2Spinor_def, k₁, hypJ_def, hypExp_def]
  have him0 : (example2Spinor s 0).im = -(k₁ * Real.cosh (s / 2)) := by
    simp [example2Spinor_def, k₁, hypJ_def, hypExp_def]
  have hre1 : (example2Spinor s 1).re = -(k₂ * Real.cosh (s / 2)) := by
    simp [example2Spinor_def, k₂, hypExp_def]
  have him1 : (example2Spinor s 1).im = -(k₂ * Real.sinh (s / 2)) := by
    simp [example2Spinor_def, k₂, hypExp_def]
  have hcosh_id : Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 = Real.cosh s := by
    have h := Real.cosh_add (s / 2) (s / 2)
    rw [add_halves, ← sq, ← sq] at h; exact h.symm
  have hsinh_id : 2 * Real.sinh (s / 2) * Real.cosh (s / 2) = Real.sinh s := by
    have h := Real.sinh_add (s / 2) (s / 2)
    rw [add_halves] at h; linarith [h]
  have hcs_diff : Real.cosh (s / 2) ^ 2 - Real.sinh (s / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (s / 2)
  rw [representsTimelikeFrameAt_iff_spinorVec, example2_mu_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp only [spinorVecA_eq, example2Nu1_apply, hre0, him0, hre1, him1]
    · calc 2 * (k₁ * Real.sinh (s / 2) * -(k₁ * Real.cosh (s / 2)) +
            -(k₂ * Real.cosh (s / 2)) * -(k₂ * Real.sinh (s / 2)))
          = (k₂ ^ 2 - k₁ ^ 2) * (2 * Real.sinh (s / 2) * Real.cosh (s / 2)) := by ring
        _ = 1 * Real.sinh s := by rw [hk2_sq, hk1_sq, hsinh_id]; ring
        _ = Real.sinh s := one_mul _
    · calc (k₁ * Real.sinh (s / 2)) ^ 2 + (-(k₁ * Real.cosh (s / 2))) ^ 2 -
            (-(k₂ * Real.cosh (s / 2))) ^ 2 - (-(k₂ * Real.sinh (s / 2))) ^ 2
          = -(k₂ ^ 2 - k₁ ^ 2) * (Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2) := by ring
        _ = -1 * Real.cosh s := by rw [hk2_sq, hk1_sq, hcosh_id]; ring
        _ = -Real.cosh s := by ring
    · simp; ring
  · ext i; fin_cases i <;>
      simp only [spinorVecB_eq, example2PrintedMu_apply, hre0, him0, hre1, him1]
    · calc (k₁ * Real.sinh (s / 2)) ^ 2 + (-(k₁ * Real.cosh (s / 2))) ^ 2 +
            (-(k₂ * Real.cosh (s / 2))) ^ 2 + (-(k₂ * Real.sinh (s / 2))) ^ 2
          = (k₁ ^ 2 + k₂ ^ 2) * (Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2) := by ring
        _ = 2 * (Real.sqrt 3)⁻¹ * Real.cosh s := by
            rw [hk1_sq, hk2_sq, hcosh_id]; field_simp [sqrt3_ne]; ring
    · calc 2 * (k₁ * Real.sinh (s / 2) * -(k₁ * Real.cosh (s / 2)) -
            -(k₂ * Real.cosh (s / 2)) * -(k₂ * Real.sinh (s / 2)))
          = -(k₁ ^ 2 + k₂ ^ 2) * (2 * Real.sinh (s / 2) * Real.cosh (s / 2)) := by ring
        _ = -2 * (Real.sqrt 3)⁻¹ * Real.sinh s := by
            rw [hk1_sq, hk2_sq, hsinh_id]; field_simp [sqrt3_ne]; ring
    · calc 2 * (k₁ * Real.sinh (s / 2) * -(k₂ * Real.sinh (s / 2)) +
            -(k₁ * Real.cosh (s / 2)) * -(k₂ * Real.cosh (s / 2)))
          = 2 * (k₁ * k₂) * (Real.cosh (s / 2) ^ 2 - Real.sinh (s / 2) ^ 2) := by ring
        _ = (Real.sqrt 3)⁻¹ := by rw [hk12, hcs_diff, mul_one]; field_simp [sqrt3_ne]
  · ext i; fin_cases i <;> simp only [spinorVecC_eq, example2Nu2_eq, hre0, him0, hre1, him1]
    · calc 2 * (-(k₁ * Real.cosh (s / 2)) * -(k₂ * Real.cosh (s / 2)) -
            k₁ * Real.sinh (s / 2) * -(k₂ * Real.sinh (s / 2)))
          = 2 * (k₁ * k₂) * (Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2) := by ring
        _ = (Real.sqrt 3)⁻¹ * Real.cosh s := by
            rw [hk12, hcosh_id]; field_simp [sqrt3_ne]
    · calc 2 * (k₁ * Real.sinh (s / 2) * -(k₂ * Real.cosh (s / 2)) -
            -(k₁ * Real.cosh (s / 2)) * -(k₂ * Real.sinh (s / 2)))
          = -(2 * (k₁ * k₂) * (2 * Real.sinh (s / 2) * Real.cosh (s / 2))) := by ring
        _ = -(Real.sqrt 3)⁻¹ * Real.sinh s := by
            rw [hk12, hsinh_id]; field_simp [sqrt3_ne]
    · calc ((-(k₂ * Real.cosh (s / 2))) ^ 2 - (-(k₂ * Real.sinh (s / 2))) ^ 2) -
            ((k₁ * Real.sinh (s / 2)) ^ 2 - (-(k₁ * Real.cosh (s / 2))) ^ 2)
          = (k₁ ^ 2 + k₂ ^ 2) * (Real.cosh (s / 2) ^ 2 - Real.sinh (s / 2) ^ 2) := by ring
        _ = 2 * (Real.sqrt 3)⁻¹ := by
            rw [hk1_sq, hk2_sq, hcs_diff, mul_one]; field_simp [sqrt3_ne]; ring
  · rw [spinorNormSq_eq_re_im, hre0, him0, hre1, him1]
    calc ((k₁ * Real.sinh (s / 2)) ^ 2 - (-(k₁ * Real.cosh (s / 2))) ^ 2) +
          ((-(k₂ * Real.cosh (s / 2))) ^ 2 - (-(k₂ * Real.sinh (s / 2))) ^ 2)
        = (k₂ ^ 2 - k₁ ^ 2) * (Real.cosh (s / 2) ^ 2 - Real.sinh (s / 2) ^ 2) := by ring
      _ = 1 := by rw [hk2_sq, hk1_sq, hcs_diff]; ring

/-- Hyperbolic Euler squares of the components of `example2Spinor`, matching `((-1 + 2/√3)/2)
e^(-j s)` in the first component and repairing the second component's radicand to `((1 + 2/√3)/2)
e^(j s)`. -/
theorem example2_spinor_sq (s : ℝ) :
    example2Spinor s 0 ^ 2 = algebraMap ℝ HypNum ((2 / Real.sqrt 3 - 1) / 2) * hypExp (-s) ∧
      example2Spinor s 1 ^ 2 = algebraMap ℝ HypNum ((2 / Real.sqrt 3 + 1) / 2) * hypExp s := by
  have hk1_sq : Real.sqrt ((2 / Real.sqrt 3 - 1) / 2) ^ 2 = (2 / Real.sqrt 3 - 1) / 2 :=
    Real.sq_sqrt two_div_sqrt3_sub_one_pos.le
  have hk2_sq : Real.sqrt ((2 / Real.sqrt 3 + 1) / 2) ^ 2 = (2 / Real.sqrt 3 + 1) / 2 :=
    Real.sq_sqrt (by linarith [two_div_sqrt3_sub_one_pos])
  constructor
  · simp only [example2Spinor_def, Matrix.cons_val_zero, neg_sq, mul_pow, ← map_pow, hk1_sq,
      hypJ_sq, mul_one]
    rw [sq, ← hypExp_add]
    congr 2; ring
  · have h1 : example2Spinor s 1 =
        -(algebraMap ℝ HypNum (Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)) * hypExp (s / 2)) := rfl
    rw [h1, neg_sq, mul_pow, ← map_pow, hk2_sq, sq, ← hypExp_add]
    congr 2; ring

/-- `example2Spinor` satisfies the repaired single timelike spinor differential equation
everywhere on `ℝ` (including across the singular point `s = 3`). -/
theorem example2_spinor_ode (s : ℝ) :
    HasSpinorDerivAt example2Spinor
      (timelikeSpinorRHS (fun _ ↦ -(Real.sqrt 3)⁻¹) (fun _ ↦ 2 * (Real.sqrt 3)⁻¹) 0
        example2Spinor s) s := by
  let k₁ := Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)
  let k₂ := Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)
  have hhalf : HasDerivAt (fun r : ℝ ↦ r / 2) (2⁻¹ : ℝ) s :=
    ((hasDerivAt_id s).div_const 2).congr_deriv (by ring)
  have hneg_half : HasDerivAt (fun r : ℝ ↦ -(r / 2)) (-2⁻¹ : ℝ) s := hhalf.fun_neg
  have hfn0 : (fun r ↦ example2Spinor r 0) =
      fun r ↦ -(algebraMap ℝ HypNum k₁ * hypJ * hypExp (-(r / 2))) := rfl
  have hfn1 : (fun r ↦ example2Spinor r 1) =
      fun r ↦ -(algebraMap ℝ HypNum k₂ * hypExp (r / 2)) := rfl
  have hd0 : HasHypDerivAt (fun r ↦ example2Spinor r 0)
      (-(algebraMap ℝ HypNum k₁ * hypJ * (algebraMap ℝ HypNum (-2⁻¹) * hypJ *
        hypExp (-(s / 2))))) s := by
    rw [hfn0]
    have h0 := ((HasHypDerivAt.const (algebraMap ℝ HypNum k₁ * hypJ) s).mul
      (hasHypDerivAt_hypExp hneg_half)).neg
    simpa only [zero_mul, zero_add] using h0
  have hd1 : HasHypDerivAt (fun r ↦ example2Spinor r 1)
      (-(algebraMap ℝ HypNum k₂ * (algebraMap ℝ HypNum 2⁻¹ * hypJ * hypExp (s / 2)))) s := by
    rw [hfn1]
    have h1 := ((HasHypDerivAt.const (algebraMap ℝ HypNum k₂) s).mul
      (hasHypDerivAt_hypExp hhalf)).neg
    simpa only [zero_mul, zero_add] using h1
  have hderiv : HasSpinorDerivAt example2Spinor
      ![-(algebraMap ℝ HypNum k₁ * hypJ * (algebraMap ℝ HypNum (-2⁻¹) * hypJ *
          hypExp (-(s / 2)))),
        -(algebraMap ℝ HypNum k₂ * (algebraMap ℝ HypNum 2⁻¹ * hypJ * hypExp (s / 2)))] s :=
    fun j ↦ by fin_cases j <;> [exact hd0; exact hd1]
  exact hderiv.congr_deriv (timelike_spinor_deriv_eq uniqueDiffOn_univ
    example2_isTimelikeFramedCurveOn example2_hasTimelikeFrenetOn
    example2_representsTimelikeFrameOn (Set.mem_univ s) hderiv)

/-- `example2Spinor` does not satisfy the printed timelike spinor equation `(j/2)(p η - q η̂)` at
`s = 0` (`printedTimelikeSpinorRHS` with `l₁ = q = 1/√3, l₂ = p = 2/√3, l₃ = 0`). -/
theorem example2_printed_ode_mismatch :
    ¬ HasSpinorDerivAt example2Spinor
      (printedTimelikeSpinorRHS (fun _ ↦ (Real.sqrt 3)⁻¹) (fun _ ↦ 2 * (Real.sqrt 3)⁻¹) 0
        example2Spinor 0) 0 := by
  intro hbad
  have heq := (example2_spinor_ode 0).unique hbad
  have heq0 := congrFun heq 0
  simp only [timelikeSpinorRHS_apply, printedTimelikeSpinorRHS_apply, Pi.zero_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, map_zero, zero_add, add_zero, map_neg, mul_zero] at heq0
  have him0 := congrArg QuadraticAlgebra.im heq0
  have h00 : example2Spinor 0 0 =
      -(algebraMap ℝ HypNum (Real.sqrt ((2 / Real.sqrt 3 - 1) / 2)) * hypJ) := by
    simp [example2Spinor_def]
  have hm0 : spinorMate (example2Spinor 0) 0 =
      algebraMap ℝ HypNum (Real.sqrt ((2 / Real.sqrt 3 + 1) / 2)) := by
    have h01 : example2Spinor 0 1 =
        -(algebraMap ℝ HypNum (Real.sqrt ((2 / Real.sqrt 3 + 1) / 2))) := by
      simp [example2Spinor_def]
    rw [spinorMate_zero, h01, star_neg, neg_neg]; ext <;> simp
  rw [h00, hm0] at him0
  simp only [QuadraticAlgebra.im_smul, QuadraticAlgebra.im_sub,
    QuadraticAlgebra.im_neg, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, re_hypJ, im_hypJ,
    smul_eq_mul, mul_zero, add_zero, zero_mul, one_mul, sub_zero, neg_zero] at him0
  have hk2_pos : 0 < Real.sqrt ((2 / Real.sqrt 3 + 1) / 2) :=
    Real.sqrt_pos.mpr (by linarith [two_div_sqrt3_sub_one_pos])
  have hinv_pos : 0 < (Real.sqrt 3)⁻¹ := inv_pos.mpr sqrt3_pos
  nlinarith

/-- Classical Lorentzian curvature of `example2Curve` at any regular parameter `s ≠ 3`:
`κ(s) = (2 / √3) / (√3 |s - 3|)`. -/
theorem example2_lorentzCurvature {s : ℝ} (hs : s ≠ 3) :
    lorentzCurvature example2Curve s = (2 / Real.sqrt 3) / (Real.sqrt 3 * |s - 3|) := by
  have hα_fn : timelikeAlpha example2Curve example2Nu1 example2Nu2 =
      fun r ↦ Real.sqrt 3 * (r - 3) := funext example2_alpha_eq
  have hα_diff : DifferentiableAt ℝ (timelikeAlpha example2Curve example2Nu1 example2Nu2) s := by
    rw [hα_fn]
    exact (((differentiableAt_id).sub (differentiableAt_const 3)).const_mul (Real.sqrt 3))
  have hp : (0 : ℝ) ≤ 2 * (Real.sqrt 3)⁻¹ := by positivity
  rw [lorentzCurvature_timelike_adapted_of_nonneg Filter.univ_mem example2_isTimelikeFramedCurveOn
    example2_hasTimelikeFrenetOn hα_diff hp, example2_alpha_eq, abs_mul,
    abs_of_pos sqrt3_pos, div_eq_inv_mul]
  field_simp [sqrt3_ne]

/-- Classical Lorentzian torsion of `example2Curve` at any regular parameter `s ≠ 3`:
`τ(s) = 1 / (3 (s - 3))`. -/
theorem example2_lorentzTorsion {s : ℝ} (hs : s ≠ 3) :
    lorentzTorsion example2Curve s = 1 / (3 * (s - 3)) := by
  have hα_fn : timelikeAlpha example2Curve example2Nu1 example2Nu2 =
      fun r ↦ Real.sqrt 3 * (r - 3) := funext example2_alpha_eq
  have hα_all : ∀ r ∈ Set.univ,
      DifferentiableAt ℝ (timelikeAlpha example2Curve example2Nu1 example2Nu2) r := by
    intro r _; rw [hα_fn]
    exact ((differentiableAt_id).sub (differentiableAt_const 3)).const_mul (Real.sqrt 3)
  have hd_fn : deriv (timelikeAlpha example2Curve example2Nu1 example2Nu2) =
      fun _ ↦ Real.sqrt 3 := by
    funext r; rw [hα_fn]
    exact ((((hasDerivAt_id r).sub (hasDerivAt_const r 3)).const_mul (Real.sqrt 3)).congr_deriv
      (by ring)).deriv
  have hα' :
      DifferentiableAt ℝ (deriv (timelikeAlpha example2Curve example2Nu1 example2Nu2)) s := by
    rw [hd_fn]; exact differentiableAt_const _
  have hα_ne : timelikeAlpha example2Curve example2Nu1 example2Nu2 s ≠ 0 := by
    rw [example2_alpha_eq]; exact mul_ne_zero sqrt3_ne (sub_ne_zero.mpr hs)
  have hp_ne : (2 * (Real.sqrt 3)⁻¹ : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (inv_ne_zero sqrt3_ne)
  rw [lorentzTorsion_timelike_adapted Filter.univ_mem example2_isTimelikeFramedCurveOn
    example2_hasTimelikeFrenetOn hα_all hα' (differentiableAt_const _) hα_ne hp_ne,
    example2_alpha_eq]
  have hs0 : s - 3 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [sqrt3_ne, hs0]
  rw [sqrt3_sq]

end Example2

end Papers.arxiv_2311_17418
