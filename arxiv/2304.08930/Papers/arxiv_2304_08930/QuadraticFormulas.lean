module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geanina Zaharia, Diana-Rodica Munteanu, "A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software", arXiv:2304.08930,
https://arxiv.org/abs/2304.08930. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.QuadraticEquation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Quadratic Formulas in Real Division Quaternion Algebras

Formalization of Sections 3 and 4 (plus the Table 1 algorithm from Section 5) of Zaharia and
Munteanu (`arXiv:2304.08930`): Newton–Raphson iteration and quadratic Taylor error, the Huang–So
classification on `ℍ[ℝ]`, repaired and generalized coordinate formulas on `ℍ[ℝ,α,β]` (`α < 0`,
`β < 0`) with algorithmic solver, and counterexamples to the printed Proposition 4.1 errata.

## Main declarations

* `Papers.arxiv_2304_08930.newtonStep`, `Papers.arxiv_2304_08930.newtonStep_def`,
  `Papers.arxiv_2304_08930.newtonIter`, `Papers.arxiv_2304_08930.newtonIter_zero`,
  `Papers.arxiv_2304_08930.newtonIter_succ`, `Papers.arxiv_2304_08930.polyNewtonStep`,
  `Papers.arxiv_2304_08930.polyNewtonStep_def`, `Papers.arxiv_2304_08930.polyNewtonIter`,
  `Papers.arxiv_2304_08930.polyNewtonIter_zero`, `Papers.arxiv_2304_08930.polyNewtonIter_succ`,
  `Papers.arxiv_2304_08930.polyNewtonStep_eq_newtonStep`,
  `Papers.arxiv_2304_08930.polyNewtonIter_eq_newtonIter`,
  `Papers.arxiv_2304_08930.polyNewtonStep_eq_self_iff`,
  `Papers.arxiv_2304_08930.newton_step_residual_eq`
* `Papers.arxiv_2304_08930.lemma_3_1`, `Papers.arxiv_2304_08930.lemma_3_2_characterization`,
  `Papers.arxiv_2304_08930.lemma_3_2_ncard_le_two`,
  `Papers.arxiv_2304_08930.theorem_3_3_case1`, `Papers.arxiv_2304_08930.theorem_3_3_case2`,
  `Papers.arxiv_2304_08930.theorem_3_3_case3`, `Papers.arxiv_2304_08930.theorem_3_3_case4`,
  `Papers.arxiv_2304_08930.theorem_3_3`, `Papers.arxiv_2304_08930.corollary_3_4`,
  `Papers.arxiv_2304_08930.corollary_3_5`, `Papers.arxiv_2304_08930.corollary_3_6`,
  `Papers.arxiv_2304_08930.corollary_3_7`, `Papers.arxiv_2304_08930.corollary_3_8`
* `Papers.arxiv_2304_08930.prop41M`, `Papers.arxiv_2304_08930.prop41M_def`,
  `Papers.arxiv_2304_08930.prop41RepairedX1`, `Papers.arxiv_2304_08930.prop41RepairedX1_def`,
  `Papers.arxiv_2304_08930.prop41RepairedX2`, `Papers.arxiv_2304_08930.prop41RepairedX2_def`,
  `Papers.arxiv_2304_08930.prop41RepairedX3`, `Papers.arxiv_2304_08930.prop41RepairedX3_def`,
  `Papers.arxiv_2304_08930.prop41RepairedX4`, `Papers.arxiv_2304_08930.prop41RepairedX4_def`,
  `Papers.arxiv_2304_08930.prop4_1_repaired_eq_case4_coords`,
  `Papers.arxiv_2304_08930.proposition_4_1_repaired`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case1`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case2`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case3`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case4_sub1`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case4_sub2`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_of_case4_sub3`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_sound`,
  `Papers.arxiv_2304_08930.solveMonicQuadRoots_complete`
* `Papers.arxiv_2304_08930.prop41PrintedX`, `Papers.arxiv_2304_08930.prop41PrintedX_def`,
  `Papers.arxiv_2304_08930.erratum_prop_4_1_printed_signs`,
  `Papers.arxiv_2304_08930.erratum_prop_4_1_x4_b4c1_sign`,
  `Papers.arxiv_2304_08930.erratum_prop_4_1_printed_m_and_real_b`,
  `Papers.arxiv_2304_08930.erratum_prop_4_1_literal_formula`,
  `Papers.arxiv_2304_08930.witness_quadratic_formulas_nonvacuous`

## Source correspondence

* `arXiv:2304.08930` (`main.tex`, lines 170–473): Section 3 Newton–Raphson (`newtonStep`,
  `newtonIter`, `polyNewtonStep`, `polyNewtonIter`, `newton_step_residual_eq`), `[HS;02]` Lemmas
  2.1–2.2 (`lemma_3_1`, `lemma_3_2_characterization`, `lemma_3_2_ncard_le_two`), `[HS;02]`
  Theorem 2.3 `\label{t23}` & Corollaries (`theorem_3_3_case1`–`theorem_3_3`,
  `corollary_3_4`–`corollary_3_8`), Section 4 Prop. 4.1 `\label{ecuatia 10}` (`prop41M`,
  `prop41RepairedX1`–`prop41RepairedX4`, `prop4_1_repaired_eq_case4_coords`,
  `proposition_4_1_repaired`), and Section 5 Table 1 `\label{t1}` (`solveMonicQuadRoots`,
  `solveMonicQuadRoots_sound`, `solveMonicQuadRoots_complete`).

## Formalization Notes

Section 4, Proposition 4.1 (`arXiv:2304.08930`, lines 351–430): (1) lines 371–373 & 419–423 omit
the outer minus sign on `x₂, x₃, x₄` (`erratum_prop_4_1_printed_signs`); (2) lines 373 & 423
print `+ b₄ * c₁` instead of `- b₄ * c₁` in `x₄` (`erratum_prop_4_1_x4_b4c1_sign`); (3) lines
375–377 repeat the Case 3 formula for `m` and omit `b ∉ ℝ`
(`erratum_prop_4_1_printed_m_and_real_b`); (4) combining the literal printed coordinate formulas
and radical denominator `m` fails under all standing hypotheses
(`erratum_prop_4_1_literal_formula`).
-/

public section

namespace Papers.arxiv_2304_08930

open QuaternionAlgebra
open scoped Quaternion

/-! ### 1. Newton–Raphson iteration and second-order residual identity -/

section NewtonRaphson

/-- Single Newton–Raphson step `x - f x / deriv f x` for `f : ℝ → ℝ`. -/
noncomputable def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x

/-- Definitional unfolding of `Papers.arxiv_2304_08930.newtonStep`. -/
theorem newtonStep_def (f : ℝ → ℝ) (x : ℝ) : newtonStep f x = x - f x / deriv f x := by rfl

/-- Iterated Newton–Raphson sequence starting at `x₀`. -/
noncomputable def newtonIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  Nat.rec x₀ (fun _ x ↦ newtonStep f x)

/-- Base case of `Papers.arxiv_2304_08930.newtonIter` at index `0`. -/
@[simp] theorem newtonIter_zero (f : ℝ → ℝ) (x₀ : ℝ) : newtonIter f x₀ 0 = x₀ := by rfl

/-- Step recurrence for `Papers.arxiv_2304_08930.newtonIter` at `n + 1`. -/
@[simp] theorem newtonIter_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    newtonIter f x₀ (n + 1) = newtonStep f (newtonIter f x₀ n) := by rfl

/-- Single Newton–Raphson step `x - p.eval x / p.derivative.eval x` for `p : Polynomial ℝ`. -/
noncomputable def polyNewtonStep (p : Polynomial ℝ) (x : ℝ) : ℝ :=
  x - p.eval x / p.derivative.eval x

/-- Definitional unfolding of `Papers.arxiv_2304_08930.polyNewtonStep`. -/
theorem polyNewtonStep_def (p : Polynomial ℝ) (x : ℝ) :
    polyNewtonStep p x = x - p.eval x / p.derivative.eval x := by rfl

/-- Iterated Newton–Raphson sequence for a real polynomial `p` starting at `x₀`. -/
noncomputable def polyNewtonIter (p : Polynomial ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  Nat.rec x₀ (fun _ x ↦ polyNewtonStep p x)

/-- Base case of `Papers.arxiv_2304_08930.polyNewtonIter` at index `0`. -/
@[simp] theorem polyNewtonIter_zero (p : Polynomial ℝ) (x₀ : ℝ) :
    polyNewtonIter p x₀ 0 = x₀ := by rfl

/-- Step recurrence for `Papers.arxiv_2304_08930.polyNewtonIter` at `n + 1`. -/
@[simp] theorem polyNewtonIter_succ (p : Polynomial ℝ) (x₀ : ℝ) (n : ℕ) :
    polyNewtonIter p x₀ (n + 1) = polyNewtonStep p (polyNewtonIter p x₀ n) := by rfl

/-- Compatibility between `polyNewtonStep p` and `newtonStep (fun t ↦ p.eval t)`. -/
@[simp] theorem polyNewtonStep_eq_newtonStep (p : Polynomial ℝ) (x : ℝ) :
    polyNewtonStep p x = newtonStep (fun t ↦ p.eval t) x := by
  rw [polyNewtonStep_def, newtonStep_def, Polynomial.deriv]
/-- Compatibility between `polyNewtonIter p` and `newtonIter (fun t ↦ p.eval t)`. -/
theorem polyNewtonIter_eq_newtonIter (p : Polynomial ℝ) (x₀ : ℝ) (n : ℕ) :
    polyNewtonIter p x₀ n = newtonIter (fun t ↦ p.eval t) x₀ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [polyNewtonIter_succ, newtonIter_succ, ih, polyNewtonStep_eq_newtonStep]
/-- A non-stationary point `x` (`p.derivative.eval x ≠ 0`) is fixed by `polyNewtonStep p` iff
`p.eval x = 0`. -/
theorem polyNewtonStep_eq_self_iff {p : Polynomial ℝ} {x : ℝ} (hd : p.derivative.eval x ≠ 0) :
    polyNewtonStep p x = x ↔ p.eval x = 0 := by
  rw [polyNewtonStep_def, sub_eq_self, div_eq_zero_iff]; exact or_iff_left hd

private lemma second_order_taylor_of_lt {f : ℝ → ℝ} {a b r : ℝ} (hab : a < b)
    (hr_out : r ∉ Set.Ioo a b) (hf1 : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hfc : ContinuousOn (deriv f) (Set.Icc a b))
    (hf2 : ∀ t ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv f) t) :
    ∃ ξ ∈ Set.Ioo a b, ((r - b) ^ 2 - (r - a) ^ 2) * deriv (deriv f) ξ =
      2 * ((f r - f b - deriv f b * (r - b)) - (f r - f a - deriv f a * (r - a))) := by
  let F : ℝ → ℝ := fun t ↦ f r - f t - deriv f t * (r - t)
  have hFcont : ContinuousOn F (Set.Icc a b) :=
    (continuousOn_const.sub fun t ht ↦ (hf1 t ht).continuousAt.continuousWithinAt).sub
      (hfc.mul (continuousOn_const.sub continuousOn_id))
  have h3 : ∀ t, HasDerivAt (fun s ↦ r - s) (-1) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_sub r
  have hFderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (-deriv (deriv f) t * (r - t)) t := fun t ht ↦ by
    convert (hasDerivAt_const t (f r)).sub (hf1 t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
      |>.sub ((hf2 t ht).hasDerivAt.mul (h3 t)) using 1; ring
  obtain ⟨ξ, hξ, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F _ hab hFcont hFderiv
    (fun s ↦ (r - s) ^ 2) _ (by fun_prop) fun t _ ↦ by convert (h3 t).pow 2 using 1
  have hne : -(r - ξ) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hr_out (h.symm ▸ hξ))
  exact ⟨ξ, hξ, mul_right_cancel₀ hne (by dsimp only [F] at hratio; linear_combination hratio)⟩

/-- Second-order Taylor error identity for one Newton–Raphson step: if `f r = 0`,
`deriv f x ≠ 0`, and `f` is twice differentiable on `Set.uIcc x r` with continuous `deriv f`,
then `newtonStep f x - r = deriv (deriv f) ξ * (x - r) ^ 2 / (2 * deriv f x)` for some `ξ` in
`Set.uIcc x r`. -/
theorem newton_step_residual_eq {f : ℝ → ℝ} {x r : ℝ}
    (hf1 : ∀ t ∈ Set.uIcc x r, DifferentiableAt ℝ f t)
    (hfc : ContinuousOn (deriv f) (Set.uIcc x r))
    (hf2 : ∀ t ∈ Set.uIoo x r, DifferentiableAt ℝ (deriv f) t)
    (hr : f r = 0) (hderiv : deriv f x ≠ 0) :
    ∃ ξ ∈ Set.uIcc x r,
      newtonStep f x - r = deriv (deriv f) ξ * (x - r) ^ 2 / (2 * deriv f x) := by
  rcases lt_trichotomy x r with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, heq⟩ := second_order_taylor_of_lt hlt (fun h ↦ h.2.ne rfl)
      (Set.uIcc_of_le hlt.le ▸ hf1) (Set.uIcc_of_le hlt.le ▸ hfc) (Set.uIoo_of_lt hlt ▸ hf2)
    refine ⟨ξ, Set.uIcc_of_le hlt.le ▸ Set.Ioo_subset_Icc_self hξ, ?_⟩
    rw [newtonStep_def]
    have hsq : 2 * (f x + deriv f x * (r - x)) = -((x - r) ^ 2 * deriv (deriv f) ξ) := by
      simp only [hr, sub_self, mul_zero, zero_pow two_ne_zero, zero_sub] at heq
      linear_combination -heq
    field_simp [hderiv]; linear_combination -hsq
  · exact ⟨x, Set.left_mem_uIcc, by rw [newtonStep_def, hr]; simp⟩
  · obtain ⟨ξ, hξ, heq⟩ := second_order_taylor_of_lt hgt (fun h ↦ h.1.ne' rfl)
      (Set.uIcc_of_ge hgt.le ▸ hf1) (Set.uIcc_of_ge hgt.le ▸ hfc) (Set.uIoo_of_gt hgt ▸ hf2)
    refine ⟨ξ, Set.uIcc_of_ge hgt.le ▸ Set.Ioo_subset_Icc_self hξ, ?_⟩
    rw [newtonStep_def]
    have hsq : 2 * (f x + deriv f x * (r - x)) = -((x - r) ^ 2 * deriv (deriv f) ξ) := by
      simp only [hr, sub_self, mul_zero, zero_pow two_ne_zero, zero_sub] at heq
      linear_combination heq
    field_simp [hderiv]; linear_combination -hsq

end NewtonRaphson

/-! ### 2. Huang–So known results on Hamilton's real quaternions `ℍ[ℝ]` -/

section HuangSoKnownResults

/-- Under `C ≠ 0` and `A < 0 → A ^ 2 < 4 * B`, the auxiliary cubic
`y ^ 3 + 2 * A * y ^ 2 + (A ^ 2 - 4 * B) * y - C ^ 2 = 0` has a unique positive real root. -/
theorem lemma_3_1 {A B C : ℝ} (hC : C ≠ 0) (hAB : A < 0 → A ^ 2 < 4 * B) :
    ∃! y : ℝ, 0 < y ∧ y ^ 3 + 2 * A * y ^ 2 + (A ^ 2 - 4 * B) * y - C ^ 2 = 0 :=
  existsUnique_pos_root_huangSoCubic hC hAB

/-- Complete three-branch characterization of solutions `(W, Y)` with `Y ≥ 0` to the coupled real
Huang–So polynomial system under `0 ≤ B` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem lemma_3_2_characterization {A B C : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) (W Y : ℝ) :
    (0 ≤ Y ∧ Y ^ 2 - (A + W ^ 2) * Y + B = 0 ∧ W ^ 3 + (A - 2 * Y) * W + C = 0) ↔
      (C = 0 ∧ 4 * B ≤ A ^ 2 ∧ W = 0 ∧
        (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
          Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2)) ∨
      (C = 0 ∧ A ^ 2 < 4 * B ∧
        (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
          Y = Real.sqrt B) ∨
      (C ≠ 0 ∧ ∃ z : ℝ,
        (0 < z ∧ z ^ 3 + 2 * A * z ^ 2 + (A ^ 2 - 4 * B) * z - C ^ 2 = 0) ∧
        (W = Real.sqrt z ∨ W = -Real.sqrt z) ∧ Y = (W ^ 3 + A * W + C) / (2 * W)) := by
  rw [← isHuangSoSystemSol_iff, isHuangSoSystemSol_and_nonneg_iff hB hAB]
  have hcube : ∀ r : ℝ, 0 < r →
      (Real.sqrt r ^ 3 + A * Real.sqrt r + C) / (2 * Real.sqrt r) =
        (r + A + C / Real.sqrt r) / 2 ∧
      ((-Real.sqrt r) ^ 3 + A * (-Real.sqrt r) + C) / (2 * (-Real.sqrt r)) =
        (r + A - C / Real.sqrt r) / 2 := fun r hr ↦ by
    have hs := (Real.sqrt_pos.mpr hr).ne'; have hsq := Real.sq_sqrt hr.le
    constructor
    · rw [show Real.sqrt r ^ 3 = Real.sqrt r * Real.sqrt r ^ 2 by ring, hsq]
      field_simp [hs]
    · rw [show (-Real.sqrt r) ^ 3 = -Real.sqrt r * (-Real.sqrt r) ^ 2 by ring, neg_sq, hsq]
      field_simp [hs]; ring
  refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨hC, hw⟩
    set r := huangSoCubicPosRoot A B C; have hrpos := huangSoCubicPosRoot_pos hC hAB
    refine ⟨hC, r, ⟨hrpos, (eval_huangSoCubic A B C r).symm.trans
      (huangSoCubicPosRoot_eval hC hAB)⟩, ?_⟩
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, (hcube r hrpos).1.symm⟩
    · exact ⟨Or.inr rfl, (hcube r hrpos).2.symm⟩
  · rintro ⟨hC, z, ⟨hzpos, hz⟩, hW, rfl⟩
    have hzr := huangSoCubicPosRoot_eq_of_pos_root hC hAB hzpos
      (by rw [eval_huangSoCubic]; exact hz)
    set r := huangSoCubicPosRoot A B C; have hrpos := huangSoCubicPosRoot_pos hC hAB
    rw [← hzr] at hW; refine ⟨hC, ?_⟩
    rcases hW with rfl | rfl
    · exact Or.inl ⟨rfl, (hcube r hrpos).1⟩
    · exact Or.inr ⟨rfl, (hcube r hrpos).2⟩

/-- The coupled real Huang–So system has at most two solutions `(W, Y)` with `Y ≥ 0` under
`0 ≤ B` and `A < 0 → A ^ 2 < 4 * B`. -/
theorem lemma_3_2_ncard_le_two {A B C : ℝ} (hB : 0 ≤ B)
    (hAB : A < 0 → A ^ 2 < 4 * B) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ^ 2 - (A + p.1 ^ 2) * p.2 + B = 0 ∧
      p.1 ^ 3 + (A - 2 * p.2) * p.1 + C = 0}.ncard ≤ 2 := by
  simpa only [← isHuangSoSystemSol_iff] using ncard_isHuangSoSystemSol_le_two hB hAB

/-- Case 1 (`b.im = 0`, `c.im = 0`, `b.re ^ 2 < 4 * c.re`) characterization in `ℍ[ℝ]` matching
the pure-sphere parameterization `(1 / 2) • (-b + e • i + f • j + g • k)`. -/
theorem theorem_3_3_case1 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : b.re ^ 2 < 4 * c.re) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ e f g : ℝ, e ^ 2 + f ^ 2 + g ^ 2 = 4 * c.re - b.re ^ 2 ∧
        x = (1 / 2 : ℝ) • (-b + e • ⟨0, 1, 0, 0⟩ + f • ⟨0, 0, 1, 0⟩ + g • ⟨0, 0, 0, 1⟩) := by
  rw [Quaternion.sq_add_mul_add_eq_zero_iff_case1 hb hc hdisc x]
  have hbI : b.imI = 0 := congrArg imI hb
  have hbJ : b.imJ = 0 := congrArg imJ hb
  have hbK : b.imK = 0 := congrArg imK hb
  constructor
  · rintro ⟨hre, hnorm⟩
    rw [Quaternion.normSq_def'] at hnorm
    simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im] at hnorm
    exact ⟨2 * x.imI, 2 * x.imJ, 2 * x.imK, by linarith,
      by (ext <;> simp [hbI, hbJ, hbK, hre]); ring⟩
  · rintro ⟨e, f, g, hsum, rfl⟩
    refine ⟨by simp; ring, ?_⟩
    rw [Quaternion.normSq_def']; simp [smul_eq_mul, hbI, hbJ, hbK]; linarith

/-- Case 2 (`b.im = 0`, `c.im = 0`, `4 * c.re ≤ b.re ^ 2`) characterization in `ℍ[ℝ]`. -/
theorem theorem_3_3_case2 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : 4 * c.re ≤ b.re ^ 2) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) ∨
      x = (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) :=
  Quaternion.sq_add_mul_add_eq_zero_iff_case2 hb hc hdisc x

/-- Case 3 (`b.im = 0`, `c.im ≠ 0`) explicit coordinate characterization in `ℍ[ℝ]`. -/
theorem theorem_3_3_case3 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im ≠ 0) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      let m := Real.sqrt ((b.re ^ 2 - 4 * c.re + Real.sqrt
        ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2))) / 2)
      x = (((-b.re / 2 + m / 2 : ℝ) : ℍ[ℝ]) - (c.imI / m) • ⟨0, 1, 0, 0⟩ -
        (c.imJ / m) • ⟨0, 0, 1, 0⟩ - (c.imK / m) • ⟨0, 0, 0, 1⟩) ∨
      x = (((-b.re / 2 - m / 2 : ℝ) : ℍ[ℝ]) + (c.imI / m) • ⟨0, 1, 0, 0⟩ +
        (c.imJ / m) • ⟨0, 0, 1, 0⟩ + (c.imK / m) • ⟨0, 0, 0, 1⟩) := by
  rw [Quaternion.sq_add_mul_add_eq_zero_iff_case3 hb hc x]; dsimp only
  set r := quadCase3Modulus (-1) (-1) b c
  set m := Real.sqrt ((b.re ^ 2 - 4 * c.re + Real.sqrt
    ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2))) / 2)
  have hm_eq : m = 2 * r := by
    have hnorm : normForm (-1 : ℝ) 0 (-1) c.im = c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2 := by
      rw [normForm_apply_coordinates]; simp
    have h16 : Real.sqrt ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2)) =
        4 * Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm (-1 : ℝ) 0 (-1) c.im) := by
      rw [show (b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2) =
        16 * ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm (-1 : ℝ) 0 (-1) c.im) by rw [hnorm]; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hrad : (b.re ^ 2 - 4 * c.re + 4 * Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 +
        normForm (-1 : ℝ) 0 (-1) c.im)) / 2 = 4 * (((b.re ^ 2 / 4 - c.re) +
          Real.sqrt ((b.re ^ 2 / 4 - c.re) ^ 2 + normForm (-1 : ℝ) 0 (-1) c.im)) / 2) := by ring
    dsimp only [m, r]
    rw [quadCase3Modulus_def, h16, hrad, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [Quaternion.im]
  rw [hm_eq]; constructor <;>
  · rintro (rfl | rfl)
    · left; ext <;> simp [div_eq_mul_inv, -Quaternion.coe_inv, -Quaternion.coe_div,
        -Quaternion.coe_mul, -Quaternion.coe_add, -Quaternion.coe_sub, -Quaternion.coe_neg] <;> ring
    · right; ext <;> simp [div_eq_mul_inv, -Quaternion.coe_inv, -Quaternion.coe_div,
        -Quaternion.coe_mul, -Quaternion.coe_add, -Quaternion.coe_sub, -Quaternion.coe_neg] <;> ring

private lemma hs_params_eq (b c : ℍ[ℝ]) :
    (b - (b.re : ℍ[ℝ]) = b.im) ∧
    (c - ((b.re / 2 : ℝ) : ℍ[ℝ]) * (b - ((b.re / 2 : ℝ) : ℍ[ℝ])) = quadShiftC b c) ∧
    (Quaternion.normSq b.im + 2 * (quadShiftC b c).re = quadParamA b c) ∧
    (Quaternion.normSq (quadShiftC b c) = quadParamB b c) ∧
    (2 * (star b.im * quadShiftC b c).re = quadParamC b c) :=
  ⟨Quaternion.sub_re_self b, by rw [quadShiftC_def, Quaternion.coe_mul_eq_smul]; rfl,
   by rw [Quaternion.quadParamA_eq_normSq]; ring, (Quaternion.quadParamB_eq_normSq b c).symm,
   by rw [quadParamC_def, quadShiftB_def, Quaternion.star_im, neg_mul, Quaternion.re_neg]
      dsimp only [Quaternion.im]; ring⟩

/-- Case 4 (`b.im ≠ 0`) explicit characterization in `ℍ[ℝ]` matching `(b' + W)⁻¹ * (c' - Y)`. -/
theorem theorem_3_3_case4 {b : ℍ[ℝ]} (hb : b.im ≠ 0) (c x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      let b' : ℍ[ℝ] := b - (b.re : ℍ[ℝ])
      let c' : ℍ[ℝ] := c - ((b.re / 2 : ℝ) : ℍ[ℝ]) * (b - ((b.re / 2 : ℝ) : ℍ[ℝ]))
      let A : ℝ := Quaternion.normSq b' + 2 * c'.re
      let B : ℝ := Quaternion.normSq c'
      let C : ℝ := 2 * (star b' * c').re
      ∃ W Y : ℝ,
        ((C = 0 ∧ 4 * B ≤ A ^ 2 ∧ W = 0 ∧
          (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
            Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2)) ∨
        (C = 0 ∧ A ^ 2 < 4 * B ∧
          (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
            Y = Real.sqrt B) ∨
        (C ≠ 0 ∧ ∃ z : ℝ,
          (0 < z ∧ z ^ 3 + 2 * A * z ^ 2 + (A ^ 2 - 4 * B) * z - C ^ 2 = 0) ∧
          (W = Real.sqrt z ∨ W = -Real.sqrt z) ∧ Y = (W ^ 3 + A * W + C) / (2 * W))) ∧
        x = ((-(b.re) / 2 : ℝ) : ℍ[ℝ]) - (b' + (W : ℍ[ℝ]))⁻¹ * (c' - (Y : ℍ[ℝ])) := by
  obtain ⟨hb', hc', hA, hB, hC⟩ := hs_params_eq b c
  have hB0 := quadParamB_nonneg neg_one_lt_zero neg_one_lt_zero b c
  have hAB := fun h ↦ quadParamA_neg_imp_sq_lt neg_one_lt_zero neg_one_lt_zero hb c h
  rw [Quaternion.sq_add_mul_add_eq_zero_iff_case4 hb c x]
  dsimp only; rw [hb', hc', hA, hB, hC]
  refine exists_congr fun W ↦ exists_congr fun Y ↦ ?_
  rw [← lemma_3_2_characterization hB0 hAB W Y, isHuangSoSystemSol_iff]
  simp only [neg_div, Quaternion.coe_neg, and_assoc]

/-- Unified four-case characterization of solutions to `x ^ 2 + b * x + c = 0` in `ℍ[ℝ]`. -/
theorem theorem_3_3 (b c x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 < 4 * c.re ∧
        ∃ e f g : ℝ, e ^ 2 + f ^ 2 + g ^ 2 = 4 * c.re - b.re ^ 2 ∧
          x = (1 / 2 : ℝ) •
            (-b + e • ⟨0, 1, 0, 0⟩ + f • ⟨0, 0, 1, 0⟩ + g • ⟨0, 0, 0, 1⟩)) ∨
      (b.im = 0 ∧ c.im = 0 ∧ 4 * c.re ≤ b.re ^ 2 ∧
        (x = (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) ∨
         x = (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]))) ∨
      (b.im = 0 ∧ c.im ≠ 0 ∧
        let m := Real.sqrt ((b.re ^ 2 - 4 * c.re + Real.sqrt
          ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2))) / 2)
        x = (((-b.re / 2 + m / 2 : ℝ) : ℍ[ℝ]) - (c.imI / m) • ⟨0, 1, 0, 0⟩ -
          (c.imJ / m) • ⟨0, 0, 1, 0⟩ - (c.imK / m) • ⟨0, 0, 0, 1⟩) ∨
        x = (((-b.re / 2 - m / 2 : ℝ) : ℍ[ℝ]) + (c.imI / m) • ⟨0, 1, 0, 0⟩ +
          (c.imJ / m) • ⟨0, 0, 1, 0⟩ + (c.imK / m) • ⟨0, 0, 0, 1⟩)) ∨
      (b.im ≠ 0 ∧
        let b' : ℍ[ℝ] := b - (b.re : ℍ[ℝ])
        let c' : ℍ[ℝ] := c - ((b.re / 2 : ℝ) : ℍ[ℝ]) * (b - ((b.re / 2 : ℝ) : ℍ[ℝ]))
        let A : ℝ := Quaternion.normSq b' + 2 * c'.re
        let B : ℝ := Quaternion.normSq c'
        let C : ℝ := 2 * (star b' * c').re
        ∃ W Y : ℝ,
          ((C = 0 ∧ 4 * B ≤ A ^ 2 ∧ W = 0 ∧
            (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
              Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2)) ∨
          (C = 0 ∧ A ^ 2 < 4 * B ∧
            (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
              Y = Real.sqrt B) ∨
          (C ≠ 0 ∧ ∃ z : ℝ,
            (0 < z ∧ z ^ 3 + 2 * A * z ^ 2 + (A ^ 2 - 4 * B) * z - C ^ 2 = 0) ∧
            (W = Real.sqrt z ∨ W = -Real.sqrt z) ∧ Y = (W ^ 3 + A * W + C) / (2 * W))) ∧
          x = ((-(b.re) / 2 : ℝ) : ℍ[ℝ]) - (b' + (W : ℍ[ℝ]))⁻¹ * (c' - (Y : ℍ[ℝ]))) := by
  by_cases hb : b.im = 0
  · by_cases hc : c.im = 0
    · by_cases hdisc : b.re ^ 2 < 4 * c.re
      · rw [theorem_3_3_case1 hb hc hdisc x]
        refine ⟨fun h ↦ Or.inl ⟨hb, hc, hdisc, h⟩, ?_⟩
        rintro (⟨_, _, _, h⟩ | ⟨_, _, hle, _⟩ | ⟨_, hne, _⟩ | ⟨hbne, _⟩) <;>
          first | exact h | exact absurd hdisc hle.not_gt | exact absurd hc hne |
            exact absurd hb hbne
      · have hle := le_of_not_gt hdisc; rw [theorem_3_3_case2 hb hc hle x]
        refine ⟨fun h ↦ Or.inr (Or.inl ⟨hb, hc, hle, h⟩), ?_⟩
        rintro (⟨_, _, hlt, _⟩ | ⟨_, _, _, h⟩ | ⟨_, hne, _⟩ | ⟨hbne, _⟩) <;>
          first | exact absurd hlt hle.not_gt | exact h | exact absurd hc hne |
            exact absurd hb hbne
    · rw [theorem_3_3_case3 hb hc x]
      refine ⟨fun h ↦ Or.inr (Or.inr (Or.inl ⟨hb, hc, h⟩)), ?_⟩
      rintro (⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, h⟩ | ⟨hbne, _⟩) <;>
        first | exact absurd hc0 hc | exact h | exact absurd hb hbne
  · rw [theorem_3_3_case4 hb c x]
    refine ⟨fun h ↦ Or.inr (Or.inr (Or.inr ⟨hb, h⟩)), ?_⟩
    rintro (⟨hb0, _⟩ | ⟨hb0, _⟩ | ⟨hb0, _⟩ | ⟨_, h⟩) <;> first | exact absurd hb0 hb | exact h

/-- Infinitude criterion in `ℍ[ℝ]`: when `b.im = 0`, `c.im = 0`, and `b.re ^ 2 < 4 * c.re`, the
equation `x ^ 2 + b * x + c = 0` has infinitely many solutions. -/
theorem corollary_3_4 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : b.re ^ 2 < 4 * c.re) : Set.Infinite {x : ℍ[ℝ] | x ^ 2 + b * x + c = 0} :=
  Quaternion.infinite_sols_of_case1 hb hc hdisc

/-- Uniqueness characterization for `x ^ 2 + b * x + c = 0` in `ℍ[ℝ]`. -/
theorem corollary_3_5 (b c : ℍ[ℝ]) :
    (∃! x : ℍ[ℝ], x ^ 2 + b * x + c = 0) ↔
      (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 - 4 * c.re = 0) ∨
      (b.im ≠ 0 ∧
        let b' : ℍ[ℝ] := b - (b.re : ℍ[ℝ])
        let c' : ℍ[ℝ] := c - ((b.re / 2 : ℝ) : ℍ[ℝ]) * (b - ((b.re / 2 : ℝ) : ℍ[ℝ]))
        let A : ℝ := Quaternion.normSq b' + 2 * c'.re
        let B : ℝ := Quaternion.normSq c'
        let C : ℝ := 2 * (star b' * c').re
        C = 0 ∧ A ^ 2 - 4 * B = 0) := by
  obtain ⟨hb', hc', hA, hB, hC⟩ := hs_params_eq b c
  rw [Quaternion.existsUnique_sq_add_mul_add_eq_zero_iff]
  dsimp only; rw [hb', hc', hA, hB, hC]; simp only [sub_eq_zero]

/-- Forward Case 1 corollary in `ℍ[ℝ]`: any solution when `b.im = 0`, `c.im = 0`, and
`b.re ^ 2 < 4 * c.re` lies on the pure sphere of squared radius `4 * c.re - b.re ^ 2`. -/
theorem corollary_3_6 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : b.re ^ 2 < 4 * c.re) {x : ℍ[ℝ]} (hx : x ^ 2 + b * x + c = 0) :
    ∃ e f g : ℝ, e ^ 2 + f ^ 2 + g ^ 2 = 4 * c.re - b.re ^ 2 ∧
      x = (1 / 2 : ℝ) • (-b + e • ⟨0, 1, 0, 0⟩ + f • ⟨0, 0, 1, 0⟩ + g • ⟨0, 0, 0, 1⟩) :=
  (theorem_3_3_case1 hb hc hdisc x).mp hx

/-- Case 2 corollary in `ℍ[ℝ]` for `b.im = 0`, `c.im = 0`, `4 * c.re ≤ b.re ^ 2`. -/
theorem corollary_3_7 {b c : ℍ[ℝ]} (hb : b.im = 0) (hc : c.im = 0)
    (hdisc : 4 * c.re ≤ b.re ^ 2) (x : ℍ[ℝ]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (((-b.re + Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) ∨
      x = (((-b.re - Real.sqrt (b.re ^ 2 - 4 * c.re)) / 2 : ℝ) : ℍ[ℝ]) :=
  theorem_3_3_case2 hb hc hdisc x

/-- Forward Case 4 corollary in `ℍ[ℝ]` when `b.im ≠ 0`. -/
theorem corollary_3_8 {b : ℍ[ℝ]} (hb : b.im ≠ 0) {c x : ℍ[ℝ]}
    (hx : x ^ 2 + b * x + c = 0) :
    let b' : ℍ[ℝ] := b - (b.re : ℍ[ℝ])
    let c' : ℍ[ℝ] := c - ((b.re / 2 : ℝ) : ℍ[ℝ]) * (b - ((b.re / 2 : ℝ) : ℍ[ℝ]))
    let A : ℝ := Quaternion.normSq b' + 2 * c'.re
    let B : ℝ := Quaternion.normSq c'
    let C : ℝ := 2 * (star b' * c').re
    ∃ W Y : ℝ,
      ((C = 0 ∧ 4 * B ≤ A ^ 2 ∧ W = 0 ∧
        (Y = (A + Real.sqrt (A ^ 2 - 4 * B)) / 2 ∨
          Y = (A - Real.sqrt (A ^ 2 - 4 * B)) / 2)) ∨
      (C = 0 ∧ A ^ 2 < 4 * B ∧
        (W = Real.sqrt (2 * Real.sqrt B - A) ∨ W = -Real.sqrt (2 * Real.sqrt B - A)) ∧
          Y = Real.sqrt B) ∨
      (C ≠ 0 ∧ ∃ z : ℝ,
        (0 < z ∧ z ^ 3 + 2 * A * z ^ 2 + (A ^ 2 - 4 * B) * z - C ^ 2 = 0) ∧
        (W = Real.sqrt z ∨ W = -Real.sqrt z) ∧ Y = (W ^ 3 + A * W + C) / (2 * W))) ∧
      x = ((-(b.re) / 2 : ℝ) : ℍ[ℝ]) - (b' + (W : ℍ[ℝ]))⁻¹ * (c' - (Y : ℍ[ℝ])) :=
  (theorem_3_3_case4 hb c x).mp hx

end HuangSoKnownResults

/-! ### 3. Repaired Proposition 4.1 coordinate formulas and Table 1 root solver -/

section RepairedProposition41

/-- Denominator `W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2` for the repaired
coordinate formulas in `ℍ[ℝ,α,β]`. -/
def prop41M {α β : ℝ} (b : ℍ[ℝ,α,β]) (W : ℝ) : ℝ :=
  W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41M`. -/
theorem prop41M_def {α β : ℝ} (b : ℍ[ℝ,α,β]) (W : ℝ) :
    prop41M b W = W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2 := by rfl

/-- Repaired real coordinate `x₁` of the Case 4 solution in `ℍ[ℝ,α,β]`. -/
noncomputable def prop41RepairedX1 {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℝ :=
  let t := b.re / 2;
  -t - (W * c.re - Y * W - b.imI * c.imI * α - b.imJ * c.imJ * β + b.imK * c.imK * α * β -
    t * (W * t - b.imI ^ 2 * α - b.imJ ^ 2 * β + b.imK ^ 2 * α * β)) / prop41M b W

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41RepairedX1`. -/
theorem prop41RepairedX1_def {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    prop41RepairedX1 b c W Y = -(b.re / 2) - (W * c.re - Y * W - b.imI * c.imI * α -
      b.imJ * c.imJ * β + b.imK * c.imK * α * β - (b.re / 2) * (W * (b.re / 2) -
        b.imI ^ 2 * α - b.imJ ^ 2 * β + b.imK ^ 2 * α * β)) / prop41M b W := by rfl

/-- Repaired `e₁`-coordinate `x₂` of the Case 4 solution in `ℍ[ℝ,α,β]`. -/
noncomputable def prop41RepairedX2 {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℝ :=
  let t := b.re / 2;
  -(W * c.imI - b.imI * c.re + b.imI * Y + b.imJ * c.imK * β - b.imK * c.imJ * β -
    t * b.imI * (W - t)) / prop41M b W

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41RepairedX2`. -/
theorem prop41RepairedX2_def {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    prop41RepairedX2 b c W Y = -(W * c.imI - b.imI * c.re + b.imI * Y +
      b.imJ * c.imK * β - b.imK * c.imJ * β - (b.re / 2) * b.imI * (W - b.re / 2)) /
      prop41M b W := by rfl

/-- Repaired `e₂`-coordinate `x₃` of the Case 4 solution in `ℍ[ℝ,α,β]`. -/
noncomputable def prop41RepairedX3 {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℝ :=
  let t := b.re / 2;
  -(W * c.imJ - b.imI * c.imK * α - b.imJ * c.re + b.imJ * Y + b.imK * c.imI * α -
    t * b.imJ * (W - t)) / prop41M b W

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41RepairedX3`. -/
theorem prop41RepairedX3_def {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    prop41RepairedX3 b c W Y = -(W * c.imJ - b.imI * c.imK * α - b.imJ * c.re +
      b.imJ * Y + b.imK * c.imI * α - (b.re / 2) * b.imJ * (W - b.re / 2)) /
      prop41M b W := by rfl

/-- Repaired `e₃`-coordinate `x₄` of the Case 4 solution in `ℍ[ℝ,α,β]` (with `- b₄ * c₁` and
outer minus sign). -/
noncomputable def prop41RepairedX4 {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℝ :=
  let t := b.re / 2;
  -(W * c.imK - b.imI * c.imJ + b.imJ * c.imI - b.imK * c.re + b.imK * Y -
    t * b.imK * (W - t)) / prop41M b W

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41RepairedX4`. -/
theorem prop41RepairedX4_def {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    prop41RepairedX4 b c W Y = -(W * c.imK - b.imI * c.imJ + b.imJ * c.imI -
      b.imK * c.re + b.imK * Y - (b.re / 2) * b.imK * (W - b.re / 2)) / prop41M b W := by rfl

/-- Bridge identifying the repaired coordinate expressions with
`sq_add_mul_add_eq_zero_iff_case4_coords` on any solution `(W, Y)` of the Huang–So system. -/
theorem prop4_1_repaired_eq_case4_coords {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (c : ℍ[ℝ,α,β]) {W Y : ℝ}
    (hsol : IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y) :
    0 < prop41M b W ∧
    prop41RepairedX1 b c W Y = (W - b.re) / 2 ∧
    prop41RepairedX2 b c W Y =
      ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI +
        β * (b.imK * c.imJ - b.imJ * c.imK)) / prop41M b W ∧
    prop41RepairedX3 b c W Y =
      ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ +
        α * (b.imI * c.imK - b.imK * c.imI)) / prop41M b W ∧
    prop41RepairedX4 b c W Y =
      ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
        b.imI * c.imJ - b.imJ * c.imI) / prop41M b W := by
  have hmpos : 0 < prop41M b W := by rw [prop41M_def]; exact case4_denom_pos hα hβ hb W
  rw [isHuangSoSystemSol_iff, quadParamA_eq, quadParamC_eq] at hsol
  refine ⟨hmpos, ?_, by rw [prop41RepairedX2_def]; ring,
    by rw [prop41RepairedX3_def]; ring, by rw [prop41RepairedX4_def]; ring⟩
  rw [prop41RepairedX1_def]; field_simp [hmpos.ne']; rw [prop41M_def]
  linear_combination -2 * hsol.2

/-- Explicit coordinate classification for Case 4 (`b.im ≠ 0`) of `x ^ 2 + b * x + c = 0` in
`ℍ[ℝ,α,β]` (`α < 0`, `β < 0`): `x ^ 2 + b * x + c = 0` iff `x` has coordinates
`prop41RepairedX1`–`prop41RepairedX4` for some `Y ≥ 0` and `(W, Y)` solving the Huang–So system. -/
theorem proposition_4_1_repaired {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) (c x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      ∃ W Y : ℝ, 0 ≤ Y ∧
        IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y ∧
        x = ⟨prop41RepairedX1 b c W Y, prop41RepairedX2 b c W Y,
          prop41RepairedX3 b c W Y, prop41RepairedX4 b c W Y⟩ := by
  rw [sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x]
  refine exists_congr fun W ↦ exists_congr fun Y ↦ and_congr_right fun _ ↦
    and_congr_right fun hsol ↦ ?_
  obtain ⟨hmpos, hx1, hx2, hx3, hx4⟩ := prop4_1_repaired_eq_case4_coords hα hβ hb c hsol
  dsimp only; rw [← prop41M_def b W, ← hx1, ← hx2, ← hx3, ← hx4]
  exact ⟨fun ⟨_, h1, h2, h3, h4⟩ ↦ QuaternionAlgebra.ext h1 h2 h3 h4,
    fun h ↦ by subst h; exact ⟨hmpos, rfl, rfl, rfl, rfl⟩⟩

/-- Algorithmic solver producing a pair of candidate roots of `x ^ 2 + b * x + c = 0` in
`ℍ[ℝ,α,β]` across all four cases and the three Huang–So subcases of Case 4. -/
noncomputable def solveMonicQuadRoots {α β : ℝ} (b c : ℍ[ℝ,α,β]) :
    ℍ[ℝ,α,β] × ℍ[ℝ,α,β] := by
  classical
  exact if b.im = 0 then
    if c.im = 0 then
      if b.re ^ 2 < 4 * c.re then
        let r := Real.sqrt ((c.re - b.re ^ 2 / 4) / (-α))
        (⟨-(b.re / 2), r, 0, 0⟩, ⟨-(b.re / 2), -r, 0, 0⟩)
      else let s := Real.sqrt (b.re ^ 2 - 4 * c.re)
        (((((-b.re + s) / 2 : ℝ) : ℍ[ℝ,α,β])), ((((-b.re - s) / 2 : ℝ) : ℍ[ℝ,α,β])))
    else let r := quadCase3Modulus α β b c
      ((((-b.re / 2 + r : ℝ) : ℍ[ℝ,α,β]) - (2 * r)⁻¹ • c.im),
       (((-b.re / 2 - r : ℝ) : ℍ[ℝ,α,β]) + (2 * r)⁻¹ • c.im))
  else
    let A := quadParamA b c; let B := quadParamB b c; let C := quadParamC b c
    let q : ℝ → ℝ → ℍ[ℝ,α,β] := fun W Y ↦
      ⟨prop41RepairedX1 b c W Y, prop41RepairedX2 b c W Y,
        prop41RepairedX3 b c W Y, prop41RepairedX4 b c W Y⟩
    if C = 0 then
      if 4 * B ≤ A ^ 2 then (q 0 ((A + Real.sqrt (A ^ 2 - 4 * B)) / 2),
        q 0 ((A - Real.sqrt (A ^ 2 - 4 * B)) / 2))
      else (q (Real.sqrt (2 * Real.sqrt B - A)) (Real.sqrt B),
        q (-Real.sqrt (2 * Real.sqrt B - A)) (Real.sqrt B))
    else let z := huangSoCubicPosRoot A B C; let W := Real.sqrt z
      (q W ((z + A + C / W) / 2), q (-W) ((z + A - C / W) / 2))

/-- Evaluation of `solveMonicQuadRoots` in Case 1 (`b.im = 0`, `c.im = 0`, `b.re^2 < 4*c.re`). -/
theorem solveMonicQuadRoots_of_case1 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im = 0)
    (hc : c.im = 0) (hdisc : b.re ^ 2 < 4 * c.re) :
    solveMonicQuadRoots b c =
      let r := Real.sqrt ((c.re - b.re ^ 2 / 4) / (-α))
      (⟨-(b.re / 2), r, 0, 0⟩, ⟨-(b.re / 2), -r, 0, 0⟩) := by
  rw [solveMonicQuadRoots]; simp only [hb, hc, hdisc, ↓reduceIte]

/-- Evaluation of `solveMonicQuadRoots` in Case 2 (`b.im = 0`, `c.im = 0`, `4*c.re ≤ b.re^2`). -/
theorem solveMonicQuadRoots_of_case2 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im = 0)
    (hc : c.im = 0) (hdisc : 4 * c.re ≤ b.re ^ 2) :
    solveMonicQuadRoots b c =
      let s := Real.sqrt (b.re ^ 2 - 4 * c.re)
      (((((-b.re + s) / 2 : ℝ) : ℍ[ℝ,α,β])), ((((-b.re - s) / 2 : ℝ) : ℍ[ℝ,α,β]))) := by
  rw [solveMonicQuadRoots]; simp only [hb, hc, not_lt.mpr hdisc, ↓reduceIte]

/-- Evaluation of `solveMonicQuadRoots` in Case 3 (`b.im = 0`, `c.im ≠ 0`). -/
theorem solveMonicQuadRoots_of_case3 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im = 0)
    (hc : c.im ≠ 0) :
    solveMonicQuadRoots b c =
      let r := quadCase3Modulus α β b c
      ((((-b.re / 2 + r : ℝ) : ℍ[ℝ,α,β]) - (2 * r)⁻¹ • c.im),
       (((-b.re / 2 - r : ℝ) : ℍ[ℝ,α,β]) + (2 * r)⁻¹ • c.im)) := by
  rw [solveMonicQuadRoots]; simp only [hb, hc, ↓reduceIte]

/-- Evaluation of `solveMonicQuadRoots` in Case 4, Subcase 1 (`C = 0`, `4 * B ≤ A ^ 2`). -/
theorem solveMonicQuadRoots_of_case4_sub1 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0)
    (hC : quadParamC b c = 0) (hdisc : 4 * quadParamB b c ≤ quadParamA b c ^ 2) :
    solveMonicQuadRoots b c =
      let A := quadParamA b c; let D := Real.sqrt (A ^ 2 - 4 * quadParamB b c)
      let y₁ := (A + D) / 2; let y₂ := (A - D) / 2
      (⟨prop41RepairedX1 b c 0 y₁, prop41RepairedX2 b c 0 y₁,
        prop41RepairedX3 b c 0 y₁, prop41RepairedX4 b c 0 y₁⟩,
       ⟨prop41RepairedX1 b c 0 y₂, prop41RepairedX2 b c 0 y₂,
        prop41RepairedX3 b c 0 y₂, prop41RepairedX4 b c 0 y₂⟩) := by
  rw [solveMonicQuadRoots]; dsimp only; simp only [hb, hC, hdisc, ↓reduceIte]

/-- Evaluation of `solveMonicQuadRoots` in Case 4, Subcase 2 (`C = 0`, `A ^ 2 < 4 * B`). -/
theorem solveMonicQuadRoots_of_case4_sub2 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0)
    (hC : quadParamC b c = 0) (hdisc : quadParamA b c ^ 2 < 4 * quadParamB b c) :
    solveMonicQuadRoots b c =
      let W := Real.sqrt (2 * Real.sqrt (quadParamB b c) - quadParamA b c)
      let Y := Real.sqrt (quadParamB b c)
      (⟨prop41RepairedX1 b c W Y, prop41RepairedX2 b c W Y,
        prop41RepairedX3 b c W Y, prop41RepairedX4 b c W Y⟩,
       ⟨prop41RepairedX1 b c (-W) Y, prop41RepairedX2 b c (-W) Y,
        prop41RepairedX3 b c (-W) Y, prop41RepairedX4 b c (-W) Y⟩) := by
  rw [solveMonicQuadRoots]; dsimp only; simp only [hb, hC, not_le.mpr hdisc, ↓reduceIte]

/-- Evaluation of `solveMonicQuadRoots` in Case 4, Subcase 3 (`C ≠ 0`). -/
theorem solveMonicQuadRoots_of_case4_sub3 {α β : ℝ} {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0)
    (hC : quadParamC b c ≠ 0) :
    solveMonicQuadRoots b c =
      let A := quadParamA b c; let C := quadParamC b c
      let z := huangSoCubicPosRoot A (quadParamB b c) C; let W := Real.sqrt z
      let Y₁ := (z + A + C / W) / 2; let Y₂ := (z + A - C / W) / 2
      (⟨prop41RepairedX1 b c W Y₁, prop41RepairedX2 b c W Y₁,
        prop41RepairedX3 b c W Y₁, prop41RepairedX4 b c W Y₁⟩,
       ⟨prop41RepairedX1 b c (-W) Y₂, prop41RepairedX2 b c (-W) Y₂,
        prop41RepairedX3 b c (-W) Y₂, prop41RepairedX4 b c (-W) Y₂⟩) := by
  rw [solveMonicQuadRoots]; dsimp only; simp only [hb, hC, ↓reduceIte]

/-- Soundness of `solveMonicQuadRoots`: whenever `α < 0` and `β < 0`, both returned quaternions
satisfy `x ^ 2 + b * x + c = 0`. -/
theorem solveMonicQuadRoots_sound {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    (b c : ℍ[ℝ,α,β]) :
    (solveMonicQuadRoots b c).1 ^ 2 + b * (solveMonicQuadRoots b c).1 + c = 0 ∧
      (solveMonicQuadRoots b c).2 ^ 2 + b * (solveMonicQuadRoots b c).2 + c = 0 := by
  by_cases hb : b.im = 0
  · by_cases hc : c.im = 0
    · by_cases hdisc : b.re ^ 2 < 4 * c.re
      · rw [solveMonicQuadRoots_of_case1 hb hc hdisc]
        have hsq := Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ c.re - b.re ^ 2 / 4)
          (neg_pos.mpr hα).le)
        constructor <;>
        · rw [sq_add_mul_add_eq_zero_iff_case1 hb hc hdisc]; refine ⟨rfl, ?_⟩
          rw [normForm_apply_coordinates]; simp only [re_im, imI_im, imJ_im, imK_im, neg_sq, hsq]
          field_simp [hα.ne]; ring
      · have hle := le_of_not_gt hdisc; rw [solveMonicQuadRoots_of_case2 hb hc hle]
        exact ⟨(sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc hle _).mpr (Or.inl rfl),
          (sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc hle _).mpr (Or.inr rfl)⟩
    · rw [solveMonicQuadRoots_of_case3 hb hc]
      exact ⟨(sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc _).mpr (Or.inl rfl),
        (sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc _).mpr (Or.inr rfl)⟩
  · set A := quadParamA b c; set B := quadParamB b c; set C := quadParamC b c
    have hB := quadParamB_nonneg hα hβ b c
    have hAB := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
    have hpair : ∀ {W₁ Y₁ W₂ Y₂ : ℝ}, (0 ≤ Y₁ ∧ IsHuangSoSystemSol A B C W₁ Y₁) →
        (0 ≤ Y₂ ∧ IsHuangSoSystemSol A B C W₂ Y₂) →
        let q : ℝ → ℝ → ℍ[ℝ,α,β] := fun W Y ↦ ⟨prop41RepairedX1 b c W Y,
          prop41RepairedX2 b c W Y, prop41RepairedX3 b c W Y, prop41RepairedX4 b c W Y⟩
        (q W₁ Y₁, q W₂ Y₂).1 ^ 2 + b * (q W₁ Y₁, q W₂ Y₂).1 + c = 0 ∧
          (q W₁ Y₁, q W₂ Y₂).2 ^ 2 + b * (q W₁ Y₁, q W₂ Y₂).2 + c = 0 := fun h₁ h₂ ↦
      ⟨(proposition_4_1_repaired hα hβ hb c _).mpr ⟨_, _, h₁.1, h₁.2, rfl⟩,
       (proposition_4_1_repaired hα hβ hb c _).mpr ⟨_, _, h₂.1, h₂.2, rfl⟩⟩
    let hs := @isHuangSoSystemSol_and_nonneg_iff A B C hB hAB
    by_cases hC : C = 0
    · by_cases hdisc : 4 * B ≤ A ^ 2
      · rw [solveMonicQuadRoots_of_case4_sub1 hb hC hdisc]
        exact hpair ((hs _ _).mpr (Or.inl ⟨hC, hdisc, rfl, Or.inl rfl⟩))
          ((hs _ _).mpr (Or.inl ⟨hC, hdisc, rfl, Or.inr rfl⟩))
      · have hlt := lt_of_not_ge hdisc; rw [solveMonicQuadRoots_of_case4_sub2 hb hC hlt]
        exact hpair ((hs _ _).mpr (Or.inr (Or.inl ⟨hC, hlt, Or.inl rfl, rfl⟩)))
          ((hs _ _).mpr (Or.inr (Or.inl ⟨hC, hlt, Or.inr rfl, rfl⟩)))
    · rw [solveMonicQuadRoots_of_case4_sub3 hb hC]
      exact hpair ((hs _ _).mpr (Or.inr (Or.inr ⟨hC, Or.inl ⟨rfl, rfl⟩⟩)))
        ((hs _ _).mpr (Or.inr (Or.inr ⟨hC, Or.inr ⟨rfl, rfl⟩⟩)))

/-- Completeness of `solveMonicQuadRoots`: whenever `α < 0`, `β < 0`, and the equation does not
fall in the infinite-solution pure-sphere branch (`¬ (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 < 4 * c.re)`),
the roots of `x ^ 2 + b * x + c = 0` in `ℍ[ℝ,α,β]` are precisely the two quaternions returned by
`solveMonicQuadRoots b c`. -/
theorem solveMonicQuadRoots_complete {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hfin : ¬ (b.im = 0 ∧ c.im = 0 ∧ b.re ^ 2 < 4 * c.re))
    (x : ℍ[ℝ,α,β]) :
    x ^ 2 + b * x + c = 0 ↔
      x = (solveMonicQuadRoots b c).1 ∨ x = (solveMonicQuadRoots b c).2 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hb : b.im = 0
    · by_cases hc : c.im = 0
      · have hle : 4 * c.re ≤ b.re ^ 2 := not_lt.mp fun hlt ↦ hfin ⟨hb, hc, hlt⟩
        rw [solveMonicQuadRoots_of_case2 hb hc hle]
        exact (sq_add_mul_add_eq_zero_iff_case2 hα hβ hb hc hle x).mp hx
      · rw [solveMonicQuadRoots_of_case3 hb hc]
        exact (sq_add_mul_add_eq_zero_iff_case3 hα hβ hb hc x).mp hx
    · obtain ⟨W, Y, hY, hsol, rfl⟩ := (proposition_4_1_repaired hα hβ hb c x).mp hx
      have hB := quadParamB_nonneg hα hβ b c
      have hAB := fun hA ↦ quadParamA_neg_imp_sq_lt hα hβ hb c hA
      rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y).mp ⟨hY, hsol⟩ with
        ⟨hC, hdisc, rfl, rfl | rfl⟩ | ⟨hC, hdisc, rfl | rfl, rfl⟩ |
        ⟨hC, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rw [solveMonicQuadRoots_of_case4_sub1 hb hC hdisc]; exact Or.inl rfl
      · rw [solveMonicQuadRoots_of_case4_sub1 hb hC hdisc]; exact Or.inr rfl
      · rw [solveMonicQuadRoots_of_case4_sub2 hb hC hdisc]; exact Or.inl rfl
      · rw [solveMonicQuadRoots_of_case4_sub2 hb hC hdisc]; exact Or.inr rfl
      · rw [solveMonicQuadRoots_of_case4_sub3 hb hC]; exact Or.inl rfl
      · rw [solveMonicQuadRoots_of_case4_sub3 hb hC]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact (solveMonicQuadRoots_sound hα hβ b c).1
    · exact (solveMonicQuadRoots_sound hα hβ b c).2

end RepairedProposition41

/-! ### 4. Errata counterexamples for the printed Proposition 4.1 formulas -/

section ErrataCounterexamples

/-- Candidate coordinate formula with positive signs on `x₂, x₃, x₄` and `+ b.imK * c.re` in
`x₄`, using denominator `prop41M b W`, constructed to witness the coordinate-sign discrepancies. -/
noncomputable def prop41PrintedX {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℍ[ℝ,α,β] :=
  let t := b.re / 2; let m := prop41M b W
  ⟨prop41RepairedX1 b c W Y,
   (W * c.imI - b.imI * c.re + b.imI * Y + b.imJ * c.imK * β - b.imK * c.imJ * β -
     t * b.imI * (W - t)) / m,
   (W * c.imJ - b.imI * c.imK * α - b.imJ * c.re + b.imJ * Y + b.imK * c.imI * α -
     t * b.imJ * (W - t)) / m,
   (W * c.imK - b.imI * c.imJ + b.imJ * c.imI + b.imK * c.re + b.imK * Y -
     t * b.imK * (W - t)) / m⟩

/-- Definitional unfolding of `Papers.arxiv_2304_08930.prop41PrintedX`. -/
theorem prop41PrintedX_def {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) :
    prop41PrintedX b c W Y =
      let t := b.re / 2; let m := prop41M b W
      ⟨prop41RepairedX1 b c W Y,
       (W * c.imI - b.imI * c.re + b.imI * Y + b.imJ * c.imK * β - b.imK * c.imJ * β -
         t * b.imI * (W - t)) / m,
       (W * c.imJ - b.imI * c.imK * α - b.imJ * c.re + b.imJ * Y + b.imK * c.imI * α -
         t * b.imJ * (W - t)) / m,
       (W * c.imK - b.imI * c.imJ + b.imJ * c.imI + b.imK * c.re + b.imK * Y -
         t * b.imK * (W - t)) / m⟩ := by rfl

/-- Counterexample for positive imaginary signs in `prop41PrintedX`: in `ℍ[ℝ,-1,-1]`
(`α = -1 < 0`, `β = -1 < 0`), for `b = i`, `c = 1 + j`, `W = 0`, `Y = 2`, all Case 4 hypotheses
hold (`b.im ≠ 0`, `0 ≤ Y`, and `(W, Y)` solves the Huang–So system), yet `prop41PrintedX b c W Y`
is not a root of `x ^ 2 + b * x + c = 0`. -/
theorem erratum_prop_4_1_printed_signs :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨1, 0, 1, 0⟩
    let x := prop41PrintedX b c 0 2
    (-1 : ℝ) < 0 ∧ b.im ≠ 0 ∧ (0 : ℝ) ≤ 2 ∧
      IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) 0 2 ∧
      x ^ 2 + b * x + c ≠ 0 := by
  intro b c x
  have hbm : prop41M b 0 = 1 := by simp [prop41M_def, b]
  have hx : x = ⟨0, 1, 0, -1⟩ := by
    dsimp only [x]; rw [prop41PrintedX_def, prop41RepairedX1_def, hbm]; ext <;> norm_num [b, c]
  refine ⟨by norm_num, fun h ↦ by simpa [b] using congrArg imI h, by norm_num, by
    rw [isHuangSoSystemSol_iff, quadParamA_eq, quadParamB_eq, quadParamC_eq]; norm_num [b, c], ?_⟩
  rw [hx]; intro h0
  have hre : (-2 : ℝ) = 0 := by have h0' := congrArg re h0; simp [b, c, sq] at h0'; linarith
  norm_num at hre

/-- Counterexample for the `+ b.imK * c.re` sign in `prop41PrintedX`: in `ℍ[ℝ,-1,-1]`
(`α = -1 < 0`, `β = -1 < 0`), for `b = k`, `c = 1`, `W = 0`, `Y = (3 + √5) / 2`, `(W, Y)` is a
valid Huang–So solution with `b.im ≠ 0` and `0 ≤ Y`, yet both `prop41PrintedX b c W Y` and its
imaginary-negated version (flipping only the outer signs while keeping `+ b.imK * c.re`) fail
`x ^ 2 + b * x + c = 0`. -/
theorem erratum_prop_4_1_x4_b4c1_sign :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, 0, 0, 1⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := 1
    let Y : ℝ := (3 + Real.sqrt 5) / 2
    let xPrinted := prop41PrintedX b c 0 Y
    let xOuterFixed : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] :=
      ⟨xPrinted.re, -xPrinted.imI, -xPrinted.imJ, -xPrinted.imK⟩
    (-1 : ℝ) < 0 ∧ b.im ≠ 0 ∧ 0 ≤ Y ∧
      IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) 0 Y ∧
      xPrinted ^ 2 + b * xPrinted + c ≠ 0 ∧
      xOuterFixed ^ 2 + b * xOuterFixed + c ≠ 0 := by
  intro b c Y xPrinted xOuterFixed
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hxP : xPrinted = ⟨0, 0, 0, 1 + Y⟩ := by
    dsimp only [xPrinted]; rw [prop41PrintedX_def, prop41RepairedX1_def,
      show prop41M b 0 = 1 by simp [prop41M_def, b]]; ext <;> simp [b, c]
  have hxF : xOuterFixed = ⟨0, 0, 0, -(1 + Y)⟩ := by
    dsimp only [xOuterFixed]; rw [hxP]; ext <;> simp
  have hfail : ∀ s : ℝ, s = 1 + Y ∨ s = -(1 + Y) →
      (⟨0, 0, 0, s⟩ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ^ 2 + b * ⟨0, 0, 0, s⟩ + c ≠ 0 := by
    intro s hs h0
    have hre : -(s ^ 2 + s) + 1 = 0 := by
      have h0' := congrArg re h0; simp [b, c, sq] at h0'; linarith
    have h1Y : 1 + Y = (5 + Real.sqrt 5) / 2 := by dsimp only [Y]; ring
    rcases hs with rfl | rfl <;> rw [h1Y] at hre <;> nlinarith [h5, h5pos]
  refine ⟨by norm_num, fun h ↦ by simpa [b] using congrArg imK h, by dsimp only [Y]; positivity,
    ?_, hxP ▸ hfail _ (Or.inl rfl), hxF ▸ hfail _ (Or.inr rfl)⟩
  rw [isHuangSoSystemSol_iff, quadParamA_eq, quadParamB_eq, quadParamC_eq]
  simp only [b, c, re_one, imI_one, imJ_one, imK_one]
  exact ⟨by dsimp only [Y]; nlinarith [h5], by norm_num⟩

/-- Counterexample for the Case 3 radical formula for `m` and the omitted `b.im ≠ 0` condition:
in `ℍ[ℝ,-1,-1]`, at `b = 2 + i`, `c = j` (`b.im ≠ 0`), the Case 3 radical formula differs from
`prop41M b W` for every non-negative-`Y` Huang–So solution `(W, Y)`; and at `b = 0, c = 0`
(`b.im = 0`), `(W, Y) = (0, 0)` yields `prop41M b 0 = 0`. -/
theorem erratum_prop_4_1_printed_m_and_real_b :
    (let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨2, 1, 0, 0⟩
     let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, 0, 1, 0⟩
     let mPrinted := Real.sqrt ((b.re ^ 2 - 4 * c.re + Real.sqrt
       ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2))) / 2)
     b.im ≠ 0 ∧ ∀ W Y : ℝ, 0 ≤ Y →
       IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y →
       mPrinted ≠ prop41M b W) ∧
    (let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := 0
     let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := 0
     0 ≤ (0 : ℝ) ∧ IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) 0 0 ∧
       prop41M b 0 = 0) := by
  refine ⟨?_, ?_⟩
  · intro b c mPrinted
    refine ⟨fun h ↦ by simpa [b] using congrArg imI h, fun W Y hY0 hsol ↦ ?_⟩
    have ⟨hA, hB, hC⟩ : quadParamA b c = -1 ∧ quadParamB b c = 3 ∧ quadParamC b c = -2 := by
      norm_num [quadParamA_eq, quadParamB_eq, quadParamC_eq, b, c]
    have hAB : quadParamA b c < 0 → quadParamA b c ^ 2 < 4 * quadParamB b c := fun _ ↦ by
      rw [hA, hB]; norm_num
    have hWsq : W ^ 2 = huangSoCubicPosRoot (quadParamA b c) (quadParamB b c) (quadParamC b c) := by
      rcases (isHuangSoSystemSol_and_nonneg_iff (by linarith) hAB W Y).mp ⟨hY0, hsol⟩ with
        ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> try exact absurd h0 (by rw [hC]; norm_num)
      · exact Real.sq_sqrt (huangSoCubicPosRoot_pos (by rw [hC]; norm_num) hAB).le
      · rw [neg_sq]; exact Real.sq_sqrt (huangSoCubicPosRoot_pos (by rw [hC]; norm_num) hAB).le
    have h4lt : (4 : ℝ) < W ^ 2 := by
      rw [hWsq]; apply lt_huangSoCubicPosRoot_of_eval_neg (by rw [hC]; norm_num) hAB
      rw [eval_huangSoCubic, hA, hB, hC]; norm_num
    have hm_gt : (5 : ℝ) < prop41M b W := by rw [prop41M_def]; simp only [b]; linarith
    have h32 : (b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2) = 32 := by
      norm_num [b, c]
    have hb4 : b.re ^ 2 - 4 * c.re = 4 := by norm_num [b, c]
    have hinner : Real.sqrt 32 < 6 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hmP_lt : mPrinted < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by
      rw [h32, hb4]; norm_num; linarith)
    linarith
  · intro b c; refine ⟨le_rfl, ?_, by simp [prop41M_def, b]⟩
    norm_num [isHuangSoSystemSol_iff, quadParamA_eq, quadParamB_eq, quadParamC_eq, b, c]

/-- Counterexample to the literal printed coordinate formulas combining the printed signs (omitted
outer minus signs on `x₂, x₃, x₄` and `+ b₄ * c₁` in `x₄`) with the printed radical formula for
`m`: in `ℍ[ℝ,-1,-1]` (`α = -1 < 0`, `β = -1 < 0`), at `b = i`, `c = j`, `W = 1`, `Y = 1`, all
standing hypotheses hold (`b.im ≠ 0`, `0 ≤ Y`, and `(W, Y)` solves the Huang–So system), yet
`x_lit ^ 2 + b * x_lit + c ≠ 0` (the real part of the residual is `-1 - 1 / √2 < 0`). -/
theorem erratum_prop_4_1_literal_formula :
    let α : ℝ := -1
    let β : ℝ := -1
    let b : ℍ[ℝ,α,β] := ⟨0, 1, 0, 0⟩
    let c : ℍ[ℝ,α,β] := ⟨0, 0, 1, 0⟩
    let W : ℝ := 1
    let Y : ℝ := 1
    let t : ℝ := b.re / 2
    let m : ℝ := Real.sqrt ((b.re ^ 2 - 4 * c.re + Real.sqrt
      ((b.re ^ 2 - 4 * c.re) ^ 2 + 16 * (c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2))) / 2)
    let x_lit : ℍ[ℝ,α,β] :=
      ⟨-t - (W * c.re - Y * W - b.imI * c.imI * α - b.imJ * c.imJ * β +
          b.imK * c.imK * α * β -
          t * (W * t - b.imI ^ 2 * α - b.imJ ^ 2 * β + b.imK ^ 2 * α * β)) / m,
       (W * c.imI - b.imI * c.re + b.imI * Y + b.imJ * c.imK * β - b.imK * c.imJ * β -
          t * b.imI * (W - t)) / m,
       (W * c.imJ - b.imI * c.imK * α - b.imJ * c.re + b.imJ * Y + b.imK * c.imI * α -
          t * b.imJ * (W - t)) / m,
       (W * c.imK - b.imI * c.imJ + b.imJ * c.imI + b.imK * c.re + b.imK * Y -
          t * b.imK * (W - t)) / m⟩
    α < 0 ∧ β < 0 ∧ b.im ≠ 0 ∧ 0 ≤ Y ∧
      IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y ∧
      x_lit ^ 2 + b * x_lit + c ≠ 0 := by
  intro α β b c W Y t m x_lit
  have hm : m = Real.sqrt 2 := by
    dsimp only [m, b, c]
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h16]
  have hx : x_lit = ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)⟩ := by
    dsimp only [x_lit, t, W, Y, α, β]; rw [hm]
    ext <;> (simp only [b, c]; ring)
  refine ⟨by norm_num, by norm_num, fun h ↦ by simpa [b] using congrArg imI h, by norm_num, by
    rw [isHuangSoSystemSol_iff, quadParamA_eq, quadParamB_eq, quadParamC_eq]
    norm_num [α, β, b, c, W, Y], ?_⟩
  rw [hx]; intro h0
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hre : (x_lit.re - x_lit.re) + (-1 - 1 / Real.sqrt 2) = 0 := by
    have h0' := congrArg re h0
    simp only [re_add, re_mul, re_zero, sq, b, c, α, β] at h0'
    have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [one_div, inv_pow, h2sq, one_div]
    nlinarith [h0', hinv]
  have : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr h2pos
  linarith

end ErrataCounterexamples

/-! ### 5. Non-vacuity witness -/

section NonVacuity

/-- Non-vacuity witness instantiating `newton_step_residual_eq`, `lemma_3_1`, `corollary_3_4`,
`corollary_3_5`, `proposition_4_1_repaired`, and `solveMonicQuadRoots_sound` on concrete
non-degenerate inputs. -/
theorem witness_quadratic_formulas_nonvacuous :
    (∃ ξ ∈ Set.uIcc (1 : ℝ) (Real.sqrt 2),
      newtonStep (fun t : ℝ ↦ t ^ 2 - 2) 1 - Real.sqrt 2 =
        deriv (deriv (fun t : ℝ ↦ t ^ 2 - 2)) ξ * (1 - Real.sqrt 2) ^ 2 /
          (2 * deriv (fun t : ℝ ↦ t ^ 2 - 2) 1)) ∧
    (∃! y : ℝ, 0 < y ∧ y ^ 3 + 2 * (-1) * y ^ 2 + ((-1) ^ 2 - 4 * 1) * y - (2 : ℝ) ^ 2 = 0) ∧
    Set.Infinite {x : ℍ[ℝ] | x ^ 2 + (⟨2, 0, 0, 0⟩ : ℍ[ℝ]) * x + ⟨2, 0, 0, 0⟩ = 0} ∧
    (∃! x : ℍ[ℝ], x ^ 2 + (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * x + ⟨-1 / 4, 0, 0, 0⟩ = 0) ∧
    (let b : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨0, 1, 0, 0⟩
     let c : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨1, 0, 1, 0⟩
     let x : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] :=
       ⟨prop41RepairedX1 b c 0 2, prop41RepairedX2 b c 0 2,
        prop41RepairedX3 b c 0 2, prop41RepairedX4 b c 0 2⟩
     x ^ 2 + b * x + c = 0) ∧
    (let b : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨2, 1, 0, 0⟩
     let c : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨0, 0, 1, 0⟩
     (solveMonicQuadRoots b c).1 ^ 2 + b * (solveMonicQuadRoots b c).1 + c = 0 ∧
       (solveMonicQuadRoots b c).2 ^ 2 + b * (solveMonicQuadRoots b c).2 + c = 0) := by
  have hd : deriv (fun t : ℝ ↦ t ^ 2 - 2) = fun t : ℝ ↦ 2 * t := by
    ext t
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact newton_step_residual_eq (fun _ _ ↦ by fun_prop)
      (by rw [hd]; fun_prop) (fun _ _ ↦ by rw [hd]; fun_prop)
      (by norm_num) (by rw [hd]; norm_num)
  · exact lemma_3_1 (A := -1) (B := 1) (C := 2) (by norm_num) (fun _ ↦ by norm_num)
  · exact corollary_3_4 (by ext <;> simp) (by ext <;> simp) (by norm_num)
  · rw [corollary_3_5]
    right
    refine ⟨fun h ↦ by simpa using congrArg imI h, ?_, ?_⟩
    · simp
    · simp [Quaternion.normSq_def']; norm_num
  · dsimp only
    refine (proposition_4_1_repaired (by norm_num) (by norm_num)
      (fun h ↦ by simpa using congrArg imI h) _ _).mpr ⟨0, 2, by norm_num, ?_, rfl⟩
    rw [isHuangSoSystemSol_iff, quadParamA_eq, quadParamB_eq, quadParamC_eq]
    norm_num
  · exact solveMonicQuadRoots_sound (α := -2) (β := -3) (by norm_num) (by norm_num) _ _

end NonVacuity

end Papers.arxiv_2304_08930
