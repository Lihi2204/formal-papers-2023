module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Marquette, Junze Zhang, Yao-Zhong
   Zhang, "Infinite dimensional representations of cubic and quintic algebras and special
   functions", arXiv:2302.11945 (v2), https://arxiv.org/abs/2302.11945, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04155-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11945.DiffOps
public import Papers.arxiv_2302_11945.Quintic
public import Papers.arxiv_2302_11945.Whittaker

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_11945.QuinticPDEAlgebra

/-!
# 2D PDE Realization and Whittaker Separation for the Quintic Algebra $\mathfrak{Q}(5)$

Formalizes Section 4 (`\label{eq:i}`, lines 737–808) of
Marquette–Zhang–Zhang (`arXiv:2302.11945v2`):

* `quinticDomain`, `ham5`, `pdeY₁`, `pdeY₂Fix`, `pdeKFix`: smooth 2D differential-operator
  realization on `SmoothSection (quinticDomain c₁ c₂)`.
* `isQuinticTuple_pde`, `pdeAlgebraHom`, `pdeAlgebraHom_casimir_eq`: exact symmetry commutators
  `[ham5, pdeY₁] = 0`, `[ham5, pdeY₂Fix] = 0`, `[ham5, pdeKFix] = 0`, full `QuinticAlgebra`
  representation (`\eqref{eq:i}`), and Casimir functional identity `C_{(5)} = H_5^3`.
* `quintic_separation_pde`, `quintic_whittaker_ode`, `quintic_whittaker_pde_solution`,
  `quintic_whittaker_psi_eigen`: separated Schrödinger PDE and exact Whittaker `W_{0, ±μ}`
  solutions via `whittaker_linear_ode`.
* Section `Errata`: counterexamples to the swapped `\hat{Y}_2 <-> \hat{K}` definitions and the
  `y` vs `y^2` typo on lines 745–746, the commutator relation `\eqref{eq:i}` on line 756, the
  misprinted separated PDE/Whittaker index and argument on lines 766–769, and the functional
  relation `\eqref{eq:55}` on line 804.
-/

public section

namespace Papers.arxiv_2302_11945.Quintic

open SmoothSection
open scoped ContDiff Topology

local instance instSMulCommClassSmoothSection (U : Set (ℝ × ℝ)) :
    SMulCommClass ℝ ℝ (SmoothSection U) :=
  Submodule.Quotient.smulCommClass (vanishingIdeal U) ℝ

section DomainAndOperators

/-- Open domain `{ (x, y) | c₂ + c₁ x ≠ 0 }` for the 2D quintic superintegrable system. -/
@[expose] def quinticDomain (c₁ c₂ : ℝ) : Set (ℝ × ℝ) := {p | c₂ + c₁ * p.1 ≠ 0}

@[simp] theorem mem_quinticDomain {c₁ c₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ quinticDomain c₁ c₂ ↔ c₂ + c₁ * p.1 ≠ 0 := Iff.rfl

theorem isOpen_quinticDomain (c₁ c₂ : ℝ) : IsOpen (quinticDomain c₁ c₂) :=
  isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_fst))

theorem nonempty_quinticDomain {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ) :
    (quinticDomain c₁ c₂).Nonempty :=
  ⟨((1 - c₂) / c₁, 0), by simp [mem_quinticDomain, mul_div_cancel₀ _ hc₁]⟩

/-- Coordinate linear factor `c₂ + c₁ x` on `quinticDomain c₁ c₂`. -/
noncomputable def quinticLin (c₁ c₂ : ℝ) : SmoothSection (quinticDomain c₁ c₂) :=
  algebraMap ℝ _ c₂ + c₁ • coordX (quinticDomain c₁ c₂)

theorem quinticLin_def (c₁ c₂ : ℝ) :
    quinticLin c₁ c₂ = algebraMap ℝ _ c₂ + c₁ • coordX (quinticDomain c₁ c₂) := by rfl

/-- Quintic Hamiltonian $\hat{\mathcal{H}}_5 = \frac{c_0^2}{c_1^2} (c_2 + c_1 x)^2
(\partial_x^2 + \partial_y^2)$ on `SmoothSection (quinticDomain c₁ c₂)`. -/
noncomputable def ham5 (c₀ c₁ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  (c₀ ^ 2 / c₁ ^ 2) •
    (mulOp (quinticLin c₁ c₂ ^ 2) * laplacian _ (isOpen_quinticDomain c₁ c₂))

theorem ham5_def (c₀ c₁ c₂ : ℝ) :
    ham5 c₀ c₁ c₂ = (c₀ ^ 2 / c₁ ^ 2) •
      (mulOp (quinticLin c₁ c₂ ^ 2) * laplacian _ (isOpen_quinticDomain c₁ c₂)) := by rfl

/-- First-order symmetry $\hat{Y}_1 = \partial_y$ on `SmoothSection (quinticDomain c₁ c₂)`. -/
noncomputable def pdeY₁ (c₁ c₂ : ℝ) : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  partialY _ (isOpen_quinticDomain c₁ c₂)

theorem pdeY₁_def (c₁ c₂ : ℝ) :
    pdeY₁ c₁ c₂ = partialY _ (isOpen_quinticDomain c₁ c₂) := by rfl

/-- Symmetry building block $L_1 = \partial_x$. -/
noncomputable def pdeL₁ (c₁ c₂ : ℝ) : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  partialX _ (isOpen_quinticDomain c₁ c₂)

/-- Symmetry building block $L_3 = y \partial_x - x \partial_y$. -/
noncomputable def pdeL₃ (c₁ c₂ : ℝ) : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let hU := isOpen_quinticDomain c₁ c₂
  mulOp (coordY U) * partialX U hU - mulOp (coordX U) * partialY U hU

/-- Symmetry building block $L_4 = x \partial_x + y \partial_y$. -/
noncomputable def pdeL₄ (c₁ c₂ : ℝ) : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let hU := isOpen_quinticDomain c₁ c₂
  mulOp (coordX U) * partialX U hU + mulOp (coordY U) * partialY U hU

/-- Symmetry building block $L_6 = 2 x y \partial_x + (y^2 - x^2) \partial_y$. -/
noncomputable def pdeL₆ (c₁ c₂ : ℝ) : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let hU := isOpen_quinticDomain c₁ c₂
  (2 : ℝ) • (mulOp (coordX U * coordY U) * partialX U hU) +
    mulOp (coordY U ^ 2 - coordX U ^ 2) * partialY U hU

/-- Auxiliary function $b(x) = \frac{c_0}{c_1} (c_2 + c_1 x)$. -/
noncomputable def quinticB (c₀ c₁ c₂ : ℝ) : SmoothSection (quinticDomain c₁ c₂) :=
  (c₀ / c₁) • quinticLin c₁ c₂

/-- Auxiliary function $b_1(x) = \frac{c_0}{2} x^2$. -/
noncomputable def quinticB₁ (c₀ c₁ c₂ : ℝ) : SmoothSection (quinticDomain c₁ c₂) :=
  (c₀ / 2) • coordX (quinticDomain c₁ c₂) ^ 2

/-- Repaired commutator integral $\hat{K}$ (printed as $\hat{Y}_2$ on line 745):
`(c₀/2){Y₁, y H₅} + (c₁/2){L₄, Y₁²} + c₂ L₁ Y₁² + (1/2){b H₅, L₁}`. -/
noncomputable def pdeKFix (c₀ c₁ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let H := ham5 c₀ c₁ c₂; let Y₁ := pdeY₁ c₁ c₂
  (c₀ / 2) • anticomm Y₁ (mulOp (coordY U) * H) +
    (c₁ / 2) • anticomm (pdeL₄ c₁ c₂) (Y₁ ^ 2) +
    c₂ • (pdeL₁ c₁ c₂ * Y₁ ^ 2) +
    (1 / 2 : ℝ) • anticomm (mulOp (quinticB c₀ c₁ c₂) * H) (pdeL₁ c₁ c₂)

/-- Repaired cubic integral $\hat{Y}_2$ (line 746 with `y^2` in `{Y₁, y^2 H₅}`):
`(c₀/4){Y₁, y^2 H₅} + (c₁/4){L₆, Y₁²} + (c₂/2){L₃, Y₁²} + (1/2){b H₅, L₃} + b₁ H₅ Y₁`. -/
noncomputable def pdeY₂Fix (c₀ c₁ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let H := ham5 c₀ c₁ c₂; let Y₁ := pdeY₁ c₁ c₂
  (c₀ / 4) • anticomm Y₁ (mulOp (coordY U ^ 2) * H) +
    (c₁ / 4) • anticomm (pdeL₆ c₁ c₂) (Y₁ ^ 2) +
    (c₂ / 2) • anticomm (pdeL₃ c₁ c₂) (Y₁ ^ 2) +
    (1 / 2 : ℝ) • anticomm (mulOp (quinticB c₀ c₁ c₂) * H) (pdeL₃ c₁ c₂) +
    mulOp (quinticB₁ c₀ c₁ c₂) * H * Y₁

/-- Literal operator on line 745 of `arXiv:2302.11945v2`, called $\hat{Y}_2$ in the paper. -/
noncomputable def pdeY₂Paper (c₀ c₁ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  pdeKFix c₀ c₁ c₂

/-- Literal operator on line 746 of `arXiv:2302.11945v2` with misprinted `y` for `y^2`. -/
noncomputable def pdeKPaperLine746 (c₀ c₁ c₂ : ℝ) :
    Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  let U := quinticDomain c₁ c₂; let H := ham5 c₀ c₁ c₂; let Y₁ := pdeY₁ c₁ c₂
  (c₀ / 4) • anticomm Y₁ (mulOp (coordY U) * H) +
    (c₁ / 4) • anticomm (pdeL₆ c₁ c₂) (Y₁ ^ 2) +
    (c₂ / 2) • anticomm (pdeL₃ c₁ c₂) (Y₁ ^ 2) +
    (1 / 2 : ℝ) • anticomm (mulOp (quinticB c₀ c₁ c₂) * H) (pdeL₃ c₁ c₂) +
    mulOp (quinticB₁ c₀ c₁ c₂) * H * Y₁

theorem pdeKFix_def (c₀ c₁ c₂ : ℝ) :
    pdeKFix c₀ c₁ c₂ = (c₀ / 2) • anticomm (pdeY₁ c₁ c₂) (mulOp (coordY _) * ham5 c₀ c₁ c₂) +
      (c₁ / 2) • anticomm (pdeL₄ c₁ c₂) (pdeY₁ c₁ c₂ ^ 2) +
      c₂ • (pdeL₁ c₁ c₂ * pdeY₁ c₁ c₂ ^ 2) +
      (1 / 2 : ℝ) • anticomm (mulOp (quinticB c₀ c₁ c₂) * ham5 c₀ c₁ c₂) (pdeL₁ c₁ c₂) := by
  rfl

theorem pdeY₂Fix_def (c₀ c₁ c₂ : ℝ) :
    pdeY₂Fix c₀ c₁ c₂ = (c₀ / 4) • anticomm (pdeY₁ c₁ c₂)
        (mulOp (coordY _ ^ 2) * ham5 c₀ c₁ c₂) +
      (c₁ / 4) • anticomm (pdeL₆ c₁ c₂) (pdeY₁ c₁ c₂ ^ 2) +
      (c₂ / 2) • anticomm (pdeL₃ c₁ c₂) (pdeY₁ c₁ c₂ ^ 2) +
      (1 / 2 : ℝ) • anticomm (mulOp (quinticB c₀ c₁ c₂) * ham5 c₀ c₁ c₂) (pdeL₃ c₁ c₂) +
      mulOp (quinticB₁ c₀ c₁ c₂) * ham5 c₀ c₁ c₂ * pdeY₁ c₁ c₂ := by rfl

theorem pdeY₂Paper_def (c₀ c₁ c₂ : ℝ) : pdeY₂Paper c₀ c₁ c₂ = pdeKFix c₀ c₁ c₂ := by rfl

theorem pdeKPaperLine746_eq_sub (c₀ c₁ c₂ : ℝ) :
    pdeKPaperLine746 c₀ c₁ c₂ - pdeY₂Fix c₀ c₁ c₂ =
      (c₀ / 4) • anticomm (pdeY₁ c₁ c₂)
        (mulOp (coordY (quinticDomain c₁ c₂) - coordY (quinticDomain c₁ c₂) ^ 2) *
          ham5 c₀ c₁ c₂) := by
  simp only [pdeKPaperLine746, pdeY₂Fix, anticomm_def, mulOp_sub, sub_mul, mul_sub,
    smul_add, smul_sub]
  abel

end DomainAndOperators

section PDERealization

private lemma pde_weyl_rels (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    partialX U hU * partialY U hU = partialY U hU * partialX U hU ∧
      mulOp (coordX U) * mulOp (coordY U) = mulOp (coordY U) * mulOp (coordX U) ∧
      partialX U hU * mulOp (coordX U) = mulOp (coordX U) * partialX U hU + 1 ∧
      partialY U hU * mulOp (coordX U) = mulOp (coordX U) * partialY U hU ∧
      partialX U hU * mulOp (coordY U) = mulOp (coordY U) * partialX U hU ∧
      partialY U hU * mulOp (coordY U) = mulOp (coordY U) * partialY U hU + 1 := by
  refine ⟨(commute_partialX_partialY _ _).eq, (commute_mulOp _ _).eq, ?_, ?_, ?_, ?_⟩
  · have h := comm_partialX_mulOp hU (coordX U)
    rw [partialX_coordX, mulOp_one, comm_def] at h; rw [← h]; abel
  · have h := comm_partialY_mulOp hU (coordX U)
    rw [partialY_coordX, mulOp_zero, comm_def] at h; exact sub_eq_zero.mp h
  · have h := comm_partialX_mulOp hU (coordY U)
    rw [partialX_coordY, mulOp_zero, comm_def] at h; exact sub_eq_zero.mp h
  · have h := comm_partialY_mulOp hU (coordY U)
    rw [partialY_coordY, mulOp_one, comm_def] at h; rw [← h]; abel

private lemma pde_sl2_bridge {c₀ c₁ c₂ : ℝ} (_hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    ham5 c₀ c₁ c₂ = c₀ ^ 2 •
        ((mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) ^ 2 *
          (partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) ^ 2 +
            partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) ^ 2)) ∧
      pdeKFix c₀ c₁ c₂ =
        c₀ • (((mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) *
            partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) +
            mulOp (coordY (quinticDomain c₁ c₂)) *
            partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) * ham5 c₀ c₁ c₂) +
          (c₁ / 2) • anticomm
            ((mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) *
              partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) +
              mulOp (coordY (quinticDomain c₁ c₂)) *
              partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂))
            (partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) ^ 2) ∧
      pdeY₂Fix c₀ c₁ c₂ =
        (c₀ / 2) • (((2 : ℝ) • ((mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) *
            mulOp (coordY (quinticDomain c₁ c₂)) *
            partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) +
            (mulOp (coordY (quinticDomain c₁ c₂)) ^ 2 -
              (mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) ^ 2) *
            partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) * ham5 c₀ c₁ c₂) +
          (c₁ / 4) • anticomm
            ((2 : ℝ) • ((mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) *
              mulOp (coordY (quinticDomain c₁ c₂)) *
              partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) +
              (mulOp (coordY (quinticDomain c₁ c₂)) ^ 2 -
                (mulOp (coordX (quinticDomain c₁ c₂)) + (c₂ / c₁) • 1) ^ 2) *
              partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂))
            (partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) ^ 2) +
          (c₂ ^ 2 / (2 * c₁ ^ 2)) • (c₀ • (ham5 c₀ c₁ c₂ *
              partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) +
            c₁ • partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) ^ 3) := by
  obtain ⟨hxy, hm, hdxx, hdyx, hdxy, hdyy⟩ :=
    pde_weyl_rels (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)
  obtain ⟨hH, hK, hY⟩ :=
    weyl2d_rewrite_K_Y2 hxy hm hdxx hdyx hdxy hdyy (c₀ := c₀) (c₂ := c₂) hc₁
  have hlin : mulOp (quinticLin c₁ c₂) =
      algebraMap ℝ (Module.End ℝ (SmoothSection (quinticDomain c₁ c₂))) c₂ +
        c₁ • mulOp (coordX (quinticDomain c₁ c₂)) := by
    rw [quinticLin_def, mulOp_add, mulOp_const, mulOp_smul, Algebra.algebraMap_eq_smul_one]
  have hlin2 : mulOp (quinticLin c₁ c₂ ^ 2) = mulOp (quinticLin c₁ c₂) ^ 2 := by
    rw [sq, sq, mulOp_mul]
  have hmy2 : mulOp (coordY (quinticDomain c₁ c₂) ^ 2) =
      mulOp (coordY (quinticDomain c₁ c₂)) ^ 2 := by rw [sq, sq, mulOp_mul]
  have hmx2 : mulOp (coordX (quinticDomain c₁ c₂) ^ 2) =
      mulOp (coordX (quinticDomain c₁ c₂)) ^ 2 := by rw [sq, sq, mulOp_mul]
  have hb : mulOp (quinticB c₀ c₁ c₂) = (c₀ / c₁) • mulOp (quinticLin c₁ c₂) := by
    rw [quinticB, mulOp_smul]
  have hb1 : mulOp (quinticB₁ c₀ c₁ c₂) =
      (c₀ / 2) • mulOp (coordX (quinticDomain c₁ c₂)) ^ 2 := by
    rw [quinticB₁, mulOp_smul, hmx2]
  have hL6 : pdeL₆ c₁ c₂ = (2 : ℝ) • (mulOp (coordX (quinticDomain c₁ c₂)) *
        mulOp (coordY (quinticDomain c₁ c₂)) *
        partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)) +
      (mulOp (coordY (quinticDomain c₁ c₂)) ^ 2 -
        mulOp (coordX (quinticDomain c₁ c₂)) ^ 2) *
        partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) := by
    rw [pdeL₆, mulOp_mul, mulOp_sub, hmy2, hmx2]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ham5_def, laplacian_def, hlin2, hlin] using hH
  · simpa only [pdeKFix_def, pdeY₁_def, pdeL₄, pdeL₁, hb, ham5_def, laplacian_def, hlin2, hlin]
      using hK
  · simpa only [pdeY₂Fix_def, pdeY₁_def, pdeL₃, hL6, hb, hb1, hmy2, ham5_def, laplacian_def,
      hlin2, hlin] using hY

private lemma pde_tuple_and_casimir {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    IsQuinticTuple c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
        (quinticParamD2 c₀ c₁ c₂) (pdeY₁ c₁ c₂) (pdeY₂Fix c₀ c₁ c₂) (pdeKFix c₀ c₁ c₂)
        (ham5 c₀ c₁ c₂) ∧
      (pdeKFix c₀ c₁ c₂ ^ 2 - c₁ • (pdeY₁ c₁ c₂ ^ 3 * pdeY₂Fix c₀ c₁ c₂ +
          pdeY₂Fix c₀ c₁ c₂ * pdeY₁ c₁ c₂ ^ 3) -
        c₀ • (ham5 c₀ c₁ c₂ * (pdeY₁ c₁ c₂ * pdeY₂Fix c₀ c₁ c₂ +
          pdeY₂Fix c₀ c₁ c₂ * pdeY₁ c₁ c₂)) +
        (quinticParamR5 c₂ / 3) • pdeY₁ c₁ c₂ ^ 6 + (4 * c₁ ^ 2) • pdeY₁ c₁ c₂ ^ 4 +
        (quinticParamD2 c₀ c₁ c₂ / 2) • (ham5 c₀ c₁ c₂ * pdeY₁ c₁ c₂ ^ 4) +
        (3 * c₀ * c₁) • (ham5 c₀ c₁ c₂ * pdeY₁ c₁ c₂ ^ 2) +
        quinticParamD1 c₀ c₁ c₂ • (ham5 c₀ c₁ c₂ ^ 2 * pdeY₁ c₁ c₂ ^ 2) =
          ham5 c₀ c₁ c₂ ^ 3) := by
  obtain ⟨hxy, hm, hdxx, hdyx, hdxy, hdyy⟩ :=
    pde_weyl_rels (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂)
  let mXs := mulOp (coordX (quinticDomain c₁ c₂)) +
    (c₂ / c₁) • (1 : Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)))
  have hmXs : mXs * mulOp (coordY (quinticDomain c₁ c₂)) =
      mulOp (coordY (quinticDomain c₁ c₂)) * mXs := by
    simp only [mXs, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; rw [hm]
  have hdxxs : partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) * mXs =
      mXs * partialX (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) + 1 := by
    simp only [mXs, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [hdxx, add_right_comm]
  have hdyxs : partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) * mXs =
      mXs * partialY (quinticDomain c₁ c₂) (isOpen_quinticDomain c₁ c₂) := by
    simp only [mXs, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; rw [hdyx]
  obtain ⟨hsl1, hsl2, hsl3, hC⟩ := weyl2d_to_sl2 hxy hmXs hdxxs hdyxs hdxy hdyy
  obtain ⟨hT, hCas⟩ := sl2_quinticTuple_and_casimir hsl1 hsl2 hsl3 hC (c₀ := c₀) (c₂ := c₂) hc₀ hc₁
  obtain ⟨hH, hK, hY2⟩ := pde_sl2_bridge hc₀ hc₁ (c₂ := c₂)
  rw [← hH] at hT hCas
  rw [← hK, ← hY2, ← pdeY₁_def c₁ c₂, ← quinticParamR5_def c₂, ← quinticParamD1_def c₀ c₁ c₂,
    ← quinticParamD2_def c₀ c₁ c₂] at hT hCas
  exact ⟨hT, hCas⟩

/-- Repaired PDE tuple `(pdeY₁, pdeY₂Fix, pdeKFix, ham5)` satisfies `IsQuinticTuple`. -/
theorem isQuinticTuple_pde {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    IsQuinticTuple c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
      (quinticParamD2 c₀ c₁ c₂) (pdeY₁ c₁ c₂) (pdeY₂Fix c₀ c₁ c₂) (pdeKFix c₀ c₁ c₂)
      (ham5 c₀ c₁ c₂) :=
  (pde_tuple_and_casimir hc₀ hc₁).1

/-- Symmetry `[ham5, pdeY₁] = 0` on `SmoothSection (quinticDomain c₁ c₂)`. -/
theorem ham5_comm_pdeY₁ {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    comm (ham5 c₀ c₁ c₂) (pdeY₁ c₁ c₂) = 0 := by
  rw [comm_def]
  exact sub_eq_zero.mpr (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₂ := c₂) hc₀ hc₁)).1

/-- Symmetry `[ham5, pdeY₂Fix] = 0` on `SmoothSection (quinticDomain c₁ c₂)`. -/
theorem ham5_comm_pdeY₂Fix {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    comm (ham5 c₀ c₁ c₂) (pdeY₂Fix c₀ c₁ c₂) = 0 := by
  rw [comm_def]
  exact sub_eq_zero.mpr (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₂ := c₂) hc₀ hc₁)).2.1

/-- Symmetry `[ham5, pdeKFix] = 0` on `SmoothSection (quinticDomain c₁ c₂)`. -/
theorem ham5_comm_pdeKFix {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    comm (ham5 c₀ c₁ c₂) (pdeKFix c₀ c₁ c₂) = 0 := by
  rw [comm_def]
  exact sub_eq_zero.mpr (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₂ := c₂) hc₀ hc₁)).2.2.1

/-- Canonical `ℝ`-algebra homomorphism from `QuinticAlgebra` into 2D PDE operators. -/
noncomputable def pdeAlgebraHom {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    QuinticAlgebra ℝ c₀ c₁ (quinticParamR5 c₂) (quinticParamD1 c₀ c₁ c₂)
        (quinticParamD2 c₀ c₁ c₂) →ₐ[ℝ]
      Module.End ℝ (SmoothSection (quinticDomain c₁ c₂)) :=
  QuinticAlgebra.lift
    ⟨(pdeY₁ c₁ c₂, pdeY₂Fix c₀ c₁ c₂, pdeKFix c₀ c₁ c₂, ham5 c₀ c₁ c₂),
      isQuinticTuple_pde hc₀ hc₁⟩

/-- In the 2D PDE realization, the quintic Casimir evaluates to `ham5 ^ 3`. -/
theorem pdeAlgebraHom_casimir_eq {c₀ c₁ c₂ : ℝ} (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) :
    pdeAlgebraHom hc₀ hc₁ QuinticAlgebra.casimir = ham5 c₀ c₁ c₂ ^ 3 := by
  rw [QuinticAlgebra.casimir_def]
  simp only [pdeAlgebraHom, map_sub, map_add, map_smul, map_mul, map_pow, QuinticAlgebra.lift_K,
    QuinticAlgebra.lift_Y₁, QuinticAlgebra.lift_Y₂, QuinticAlgebra.lift_H]
  exact (pde_tuple_and_casimir hc₀ hc₁).2

end PDERealization

section SeparationAndWhittaker

open Complex Filter

/-- Separation of variables for the quintic Schrödinger PDE (`arXiv:2302.11945v2`, lines 766–769):
if `V''(y) = λ V(y)` and `X''(x) + (λ - E / (c₀² (x + c₂ / c₁)²)) X(x) = 0`, then
`(c₀² / c₁²) (c₂ + c₁ x)² (∂_x² + ∂_y²)(X(x) V(y)) = E X(x) V(y)`. -/
theorem quintic_separation_pde {c₀ c₁ c₂ E lam : ℂ} {X V : ℂ → ℂ} {x y : ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdom : c₂ + c₁ * x ≠ 0)
    (hV : deriv (deriv V) y = lam * V y)
    (hX : deriv (deriv X) x + (lam - E / (c₀ ^ 2 * (x + c₂ / c₁) ^ 2)) * X x = 0) :
    (c₀ ^ 2 / c₁ ^ 2) * (c₂ + c₁ * x) ^ 2 *
        (deriv (deriv (fun u ↦ X u * V y)) x + deriv (deriv (fun v ↦ X x * V v)) y) =
      E * (X x * V y) := by
  have hdX : deriv (deriv (fun u ↦ X u * V y)) x = deriv (deriv X) x * V y := by
    rw [show deriv (fun u ↦ X u * V y) = fun u ↦ deriv X u * V y from
      funext fun _ ↦ deriv_mul_const_field (V y), deriv_mul_const_field]
  have hdV : deriv (deriv (fun v ↦ X x * V v)) y = X x * deriv (deriv V) y := by
    rw [show deriv (fun v ↦ X x * V v) = fun v ↦ X x * deriv V v from
      funext fun _ ↦ deriv_const_mul_field (X x), deriv_const_mul_field]
  have hlin : x + c₂ / c₁ = (c₂ + c₁ * x) / c₁ := by field_simp [hc₁]; ring
  have hX' : deriv (deriv X) x = -(lam - E / (c₀ ^ 2 * (x + c₂ / c₁) ^ 2)) * X x := by
    linear_combination hX
  rw [hdX, hdV, hV, hX', hlin]
  field_simp [hc₀, hc₁, hdom]
  ring

private lemma differentiableAt_whittakerW_zero_and_deriv {μ : ℂ}
    (hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0) (hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0)
    {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (whittakerW 0 μ) z ∧ DifferentiableAt ℂ (deriv (whittakerW 0 μ)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hM : ∀ ν : ℂ, (∀ n : ℕ, 2 * ν + 1 + n ≠ 0) →
      DifferentiableAt ℂ (whittakerM 0 ν) z ∧ DifferentiableAt ℂ (deriv (whittakerM 0 ν)) z := by
    intro ν hν
    refine ⟨(whittakerM_deriv_eq 0 hν hz).differentiableAt, ?_⟩
    have hν1 : ∀ n : ℕ, (2 * ν + 1) + 1 + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hν (n + 1)
    have hev : deriv (whittakerM 0 ν) =ᶠ[𝓝 z] fun w ↦
        (-1 / 2 + (ν + 1 / 2) / w) * (exp (-w / 2) * w ^ (ν + 1 / 2)) *
            kummerM (ν - 0 + 1 / 2) (2 * ν + 1) w +
          exp (-w / 2) * w ^ (ν + 1 / 2) * ((ν - 0 + 1 / 2) / (2 * ν + 1) *
            kummerM (ν - 0 + 1 / 2 + 1) (2 * ν + 1 + 1) w) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
      rw [(whittakerM_deriv_eq 0 hν hw).deriv, deriv_kummerM _ hν w]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hc : DifferentiableAt ℂ (fun w : ℂ ↦ -1 / 2 + (ν + 1 / 2) / w) z :=
      (differentiableAt_const _).add ((differentiableAt_const _).div differentiableAt_id hz0)
    have he : DifferentiableAt ℂ (fun w : ℂ ↦ exp (-w / 2)) z :=
      (differentiableAt_id.neg.div_const (2 : ℂ)).cexp
    have hp : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (ν + 1 / 2)) z :=
      ((hasDerivAt_id z).cpow_const hz).differentiableAt
    exact ((hc.mul (he.mul hp)).mul
      ((analyticOnNhd_kummerM _ hν z (Set.mem_univ z)).differentiableAt)).add
      ((he.mul hp).mul
        (((analyticOnNhd_kummerM _ hν1 z (Set.mem_univ z)).differentiableAt).const_mul _))
  let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - 0)
  let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - 0)
  have hev0 : ∀ᶠ w in 𝓝 z, whittakerW 0 μ w = c₁ * whittakerM 0 μ w + c₂ * whittakerM 0 (-μ) w :=
    Eventually.of_forall fun w ↦ whittakerW_def 0 μ w
  have hev1 : deriv (whittakerW 0 μ) =ᶠ[𝓝 z] fun w ↦
      c₁ * deriv (whittakerM 0 μ) w + c₂ * deriv (whittakerM 0 (-μ)) w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    have hwM1 : DifferentiableAt ℂ (whittakerM 0 μ) w :=
      (whittakerM_deriv_eq 0 hμ₁ hw).differentiableAt
    have hwM2 : DifferentiableAt ℂ (whittakerM 0 (-μ)) w :=
      (whittakerM_deriv_eq 0 hμ₂ hw).differentiableAt
    exact (((hwM1.hasDerivAt.const_mul c₁).add (hwM2.hasDerivAt.const_mul c₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (whittakerW_def 0 μ q).symm)).deriv
  have dM1 := hM μ hμ₁
  have dM2 := hM (-μ) hμ₂
  exact ⟨((dM1.1.const_mul c₁).add (dM2.1.const_mul c₂)).congr_of_eventuallyEq hev0,
    ((dM1.2.const_mul c₁).add (dM2.2.const_mul c₂)).congr_of_eventuallyEq hev1⟩

/-- Exact Whittaker `W_{0, ±μ}` solution to the separated radial ODE
`X''(x) + (λ - E / (c₀² (x + c₂ / c₁)²)) X(x) = 0` (`arXiv:2302.11945v2`, lines 766–769),
with `k² = -λ`, `μ² = 1 / 4 + E / c₀²`, and `2 μ ∉ ℤ`. -/
theorem quintic_whittaker_ode {c₀ c₁ c₂ E lam k μ b₁ b₂ x : ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hk : k ^ 2 = -lam) (hμ : μ ^ 2 = 1 / 4 + E / c₀ ^ 2)
    (hμInt : ∀ k : ℤ, 2 * μ ≠ k)
    (hdom : c₂ + c₁ * x ≠ 0) (hx : 2 * k * (x + c₂ / c₁) ∈ slitPlane) :
    let X : ℂ → ℂ := fun t ↦
      b₁ * whittakerW 0 μ (2 * k * (t + c₂ / c₁)) +
        b₂ * whittakerW 0 (-μ) (2 * k * (t + c₂ / c₁))
    deriv (deriv X) x + (lam - E / (c₀ ^ 2 * (x + c₂ / c₁) ^ 2)) * X x = 0 := by
  intro X
  have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := two_mul_add_one_add_nat_ne_zero hμInt
  have hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0 :=
    two_mul_add_one_add_nat_ne_zero (two_mul_neg_ne_int hμInt)
  have hxu : x + c₂ / c₁ ≠ 0 := by
    intro h; apply hdom
    calc c₂ + c₁ * x = c₁ * (x + c₂ / c₁) := by field_simp [hc₁]; ring
      _ = 0 := by rw [h, mul_zero]
  let w : ℂ → ℂ := fun z ↦ b₁ * whittakerW 0 μ z + b₂ * whittakerW 0 (-μ) z
  have hμ₂' : ∀ n : ℕ, 2 * (-(-μ)) + 1 + n ≠ 0 := by simpa using hμ₁
  have hw1 : ∀ z ∈ slitPlane, DifferentiableAt ℂ w z := fun z hz ↦
    ((differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hz).1.const_mul b₁).add
      ((differentiableAt_whittakerW_zero_and_deriv hμ₂ hμ₂' hz).1.const_mul b₂)
  have hdw_ev : ∀ z ∈ slitPlane, deriv w =ᶠ[𝓝 z] fun q ↦
      b₁ * deriv (whittakerW 0 μ) q + b₂ * deriv (whittakerW 0 (-μ)) q := fun z hz ↦ by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with q hq
    exact (((differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hq).1.hasDerivAt.const_mul b₁).add
      ((differentiableAt_whittakerW_zero_and_deriv hμ₂ hμ₂' hq).1.hasDerivAt.const_mul b₂)).deriv
  have hw2 : ∀ z ∈ slitPlane, DifferentiableAt ℂ (deriv w) z := fun z hz ↦
    (((differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hz).2.const_mul b₁).add
      ((differentiableAt_whittakerW_zero_and_deriv hμ₂ hμ₂' hz).2.const_mul
        b₂)).congr_of_eventuallyEq (hdw_ev z hz)
  have hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv w) z + (-z ^ 2 / 4 + (1 / 4 - μ ^ 2)) * w z = 0 := by
    intro z hz
    have hd1 := (differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hz).2.hasDerivAt.const_mul b₁
    have hd2 := (differentiableAt_whittakerW_zero_and_deriv hμ₂ hμ₂' hz).2.hasDerivAt.const_mul b₂
    have hdw2 : deriv (deriv w) z =
        b₁ * deriv (deriv (whittakerW 0 μ)) z + b₂ * deriv (deriv (whittakerW 0 (-μ))) z :=
      ((hd1.add hd2).congr_of_eventuallyEq (hdw_ev z hz)).deriv
    have h1 := whittakerW_ode 0 μ hμInt hz
    have h2 := whittakerW_ode 0 (-μ) (two_mul_neg_ne_int hμInt) hz
    simp only [zero_mul, add_zero] at h1 h2
    rw [show (-μ) ^ 2 = μ ^ 2 by ring] at h2
    dsimp only [w]; rw [hdw2]; linear_combination b₁ * h1 + b₂ * h2
  have hlin := whittaker_linear_ode (u := c₂ / c₁) hw1 hw2 hode hx hxu
  change deriv (deriv X) x + (-k ^ 2 + (1 / 4 - μ ^ 2) / (x + c₂ / c₁) ^ 2) * X x = 0 at hlin
  have heq : -k ^ 2 + (1 / 4 - μ ^ 2) / (x + c₂ / c₁) ^ 2 =
      lam - E / (c₀ ^ 2 * (x + c₂ / c₁) ^ 2) := by
    rw [hk, hμ]; field_simp [hc₀, hxu]; ring
  rwa [heq] at hlin

/-- Full separated Whittaker eigenfunction solution to the quintic Schrödinger PDE
`(c₀² / c₁²) (c₂ + c₁ x)² (∂_x² + ∂_y²) Ψ = E Ψ` (`\eqref{eq:last}`). -/
theorem quintic_whittaker_pde_solution {c₀ c₁ c₂ E lam k r μ b₁ b₂ b₃ b₄ x y : ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hk : k ^ 2 = -lam) (hr : r ^ 2 = lam)
    (hμ : μ ^ 2 = 1 / 4 + E / c₀ ^ 2) (hμInt : ∀ k : ℤ, 2 * μ ≠ k)
    (hdom : c₂ + c₁ * x ≠ 0) (hx : 2 * k * (x + c₂ / c₁) ∈ slitPlane) :
    let X : ℂ → ℂ := fun t ↦
      b₁ * whittakerW 0 μ (2 * k * (t + c₂ / c₁)) +
        b₂ * whittakerW 0 (-μ) (2 * k * (t + c₂ / c₁))
    let V : ℂ → ℂ := fun s ↦ b₃ * exp (r * s) + b₄ * exp (-r * s)
    (c₀ ^ 2 / c₁ ^ 2) * (c₂ + c₁ * x) ^ 2 *
        (deriv (deriv (fun u ↦ X u * V y)) x + deriv (deriv (fun v ↦ X x * V v)) y) =
      E * (X x * V y) := by
  intro X V
  have hV1 : deriv V = fun s ↦ b₃ * r * exp (r * s) - b₄ * r * exp (-r * s) := by
    ext s
    have ha : HasDerivAt (fun t ↦ b₃ * exp (r * t)) (b₃ * r * exp (r * s)) s :=
      ((((hasDerivAt_id' s).const_mul r).cexp).const_mul b₃).congr_deriv (by ring)
    have hb : HasDerivAt (fun t ↦ b₄ * exp (-r * t)) (-b₄ * r * exp (-r * s)) s :=
      ((((hasDerivAt_id' s).const_mul (-r)).cexp).const_mul b₄).congr_deriv (by ring)
    exact ((ha.add hb).congr_deriv (by ring)).deriv
  have hV : deriv (deriv V) y = lam * V y := by
    rw [hV1]
    have ha : HasDerivAt (fun t ↦ b₃ * r * exp (r * t)) (b₃ * r ^ 2 * exp (r * y)) y :=
      ((((hasDerivAt_id' y).const_mul r).cexp).const_mul (b₃ * r)).congr_deriv (by ring)
    have hb : HasDerivAt (fun t ↦ b₄ * r * exp (-r * t)) (-b₄ * r ^ 2 * exp (-r * y)) y :=
      ((((hasDerivAt_id' y).const_mul (-r)).cexp).const_mul (b₄ * r)).congr_deriv (by ring)
    have hs := (ha.sub hb).congr_deriv (by ring :
      b₃ * r ^ 2 * exp (r * y) - -b₄ * r ^ 2 * exp (-r * y) =
        b₃ * r ^ 2 * exp (r * y) + b₄ * r ^ 2 * exp (-r * y))
    rw [show (fun s ↦ b₃ * r * exp (r * s) - b₄ * r * exp (-r * s)) =
      (fun t ↦ b₃ * r * exp (r * t)) - (fun t ↦ b₄ * r * exp (-r * t)) from rfl, hs.deriv]
    dsimp only [V]; linear_combination (b₃ * exp (r * y) + b₄ * exp (-r * y)) * hr
  exact quintic_separation_pde hc₀ hc₁ hdom hV
    (quintic_whittaker_ode hc₀ hc₁ hk hμ hμInt hdom hx)

/-- Single-exponential eigenfunction $\Psi_\lambda(x, y) = X(x) b_3 \exp(r y)$ satisfies
$\hat{Y}_1 \Psi_\lambda = r \Psi_\lambda$ (`arXiv:2302.11945v2`, line 769). -/
theorem quintic_whittaker_psi_eigen {c₁ c₂ k μ b₁ b₂ b₃ r x y : ℂ} :
    let X : ℂ → ℂ := fun t ↦
      b₁ * whittakerW 0 μ (2 * k * (t + c₂ / c₁)) +
        b₂ * whittakerW 0 (-μ) (2 * k * (t + c₂ / c₁))
    deriv (fun s ↦ X x * (b₃ * exp (r * s))) y = r * (X x * (b₃ * exp (r * y))) := by
  intro X
  have hd : HasDerivAt (fun s ↦ X x * (b₃ * exp (r * s))) (r * (X x * (b₃ * exp (r * y)))) y :=
    (((((hasDerivAt_id' y).const_mul r).cexp).const_mul b₃).const_mul (X x)).congr_deriv (by ring)
  exact hd.deriv

end SeparationAndWhittaker

section Errata

open Complex Filter

private lemma partialX_coordY_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialX U hU (coordY U ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ (SmoothSection U)), partialX_const]
  | succ n ih => rw [pow_succ, partialX_mul, ih, partialX_coordY, mul_zero, zero_mul, add_zero]

private lemma partialY_coordY_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialY U hU (coordY U ^ (n + 1)) = ((n : ℝ) + 1) • coordY U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, partialY_mul, ih, partialY_coordY, mul_one, smul_mul_assoc, ← pow_succ]
    push_cast; module

private lemma eval_section_ne_zero {c₁ c₂ : ℝ} (p : ℝ × ℝ) (hp : p ∈ quinticDomain c₁ c₂)
    {f : (ℝ × ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (quinticDomain c₁ c₂)) (hf0 : f p ≠ 0) :
    mk (quinticDomain c₁ c₂) f hf ≠ 0 := by
  intro h; rw [zero_eq_mk] at h
  exact hf0 ((mk_eq_mk_iff hf contDiffOn_const).mp h p hp)

private lemma partialX_coordX_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialX U hU (coordX U ^ (n + 1)) = ((n : ℝ) + 1) • coordX U ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, partialX_mul, ih, partialX_coordX, mul_one, smul_mul_assoc, ← pow_succ]
    push_cast; module

private lemma partialY_coordX_pow (U : Set (ℝ × ℝ)) (hU : IsOpen U) (n : ℕ) :
    partialY U hU (coordX U ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap ℝ (SmoothSection U)), partialY_const]
  | succ n ih => rw [pow_succ, partialY_mul, ih, partialY_coordX, mul_zero, zero_mul, add_zero]

private lemma laplacian_apply_apply (U : Set (ℝ × ℝ)) (hU : IsOpen U) (ψ : SmoothSection U) :
    laplacian U hU ψ = partialX U hU (partialX U hU ψ) + partialY U hU (partialY U hU ψ) := by
  rw [laplacian_def, LinearMap.add_apply, sq, sq, mul_apply_eq_comp, mul_apply_eq_comp]

private lemma partialX_one_zero (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    partialX U hU (1 : SmoothSection U) = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection U)), partialX_const]

private lemma partialY_one_zero (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    partialY U hU (1 : SmoothSection U) = 0 := by
  rw [← map_one (algebraMap ℝ (SmoothSection U)), partialY_const]

private lemma ham5_1_1_one (c₂ : ℝ) :
    ham5 1 1 c₂ (1 : SmoothSection (quinticDomain 1 c₂)) = 0 := by
  rw [ham5_def, LinearMap.smul_apply, mul_apply_eq_comp, laplacian_apply_apply,
    partialX_one_zero, map_zero, partialY_one_zero, map_zero, add_zero, mulOp_apply,
    mul_zero, smul_zero]

private lemma ham5_1_1_coordY (c₂ : ℝ) :
    ham5 1 1 c₂ (coordY (quinticDomain 1 c₂)) = 0 := by
  rw [ham5_def, LinearMap.smul_apply, mul_apply_eq_comp, laplacian_apply_apply,
    partialX_coordY, map_zero, zero_add, partialY_coordY, partialY_one_zero, mulOp_apply,
    mul_zero, smul_zero]

private lemma ham5_1_1_coordY_sq (c₂ : ℝ) :
    ham5 1 1 c₂ (coordY (quinticDomain 1 c₂) ^ 2) = (2 : ℝ) • quinticLin 1 c₂ ^ 2 := by
  rw [ham5_def, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply,
    partialX_coordY_pow (quinticDomain 1 c₂) (isOpen_quinticDomain 1 c₂) 2, map_zero, zero_add,
    partialY_coordY_pow (quinticDomain 1 c₂) (isOpen_quinticDomain 1 c₂) 1, pow_one, map_smul,
    partialY_coordY, mulOp_apply, mul_smul_comm, mul_one]
  congr 1; norm_num

private lemma ham5_1_1_coordY_cube (c₂ : ℝ) :
    ham5 1 1 c₂ (coordY (quinticDomain 1 c₂) ^ 3) =
      (6 : ℝ) • (quinticLin 1 c₂ ^ 2 * coordY (quinticDomain 1 c₂)) := by
  rw [ham5_def, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply,
    partialX_coordY_pow (quinticDomain 1 c₂) (isOpen_quinticDomain 1 c₂) 3, map_zero, zero_add,
    partialY_coordY_pow (quinticDomain 1 c₂) (isOpen_quinticDomain 1 c₂) 2, map_smul,
    partialY_coordY_pow (quinticDomain 1 c₂) (isOpen_quinticDomain 1 c₂) 1, pow_one, smul_smul,
    mulOp_apply, mul_smul_comm]
  congr 1; norm_num

private lemma ham5_1_1_lin_sq :
    ham5 1 1 1 (quinticLin 1 1 ^ 2) = (2 : ℝ) • quinticLin 1 1 ^ 2 := by
  have hL : quinticLin (1 : ℝ) 1 = 1 + coordX (quinticDomain 1 1) := by
    rw [quinticLin_def, map_one, one_smul]
  have hdxL : partialX (quinticDomain 1 1) (isOpen_quinticDomain 1 1) (quinticLin 1 1) = 1 := by
    rw [hL, map_add, partialX_one_zero, zero_add, partialX_coordX]
  have hdyL : partialY (quinticDomain 1 1) (isOpen_quinticDomain 1 1) (quinticLin 1 1) = 0 := by
    rw [hL, map_add, partialY_one_zero, zero_add, partialY_coordX]
  have hdxL2 : partialX (quinticDomain 1 1) (isOpen_quinticDomain 1 1) (quinticLin 1 1 ^ 2) =
      (2 : ℝ) • quinticLin 1 1 := by
    rw [sq, partialX_mul, hdxL, one_mul, mul_one, two_smul]
  have hdyL2 :
      partialY (quinticDomain 1 1) (isOpen_quinticDomain 1 1) (quinticLin 1 1 ^ 2) = 0 := by
    rw [sq, partialY_mul, hdyL, zero_mul, mul_zero, add_zero]
  rw [ham5_def, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply, hdxL2,
    map_smul, hdxL, hdyL2, map_zero, add_zero, mulOp_apply, mul_smul_comm, mul_one]

private noncomputable def err746_op :
    Module.End ℝ (SmoothSection (quinticDomain 1 0)) :=
  anticomm (pdeY₁ 1 0)
    (mulOp (coordY (quinticDomain 1 0) - coordY (quinticDomain 1 0) ^ 2) * ham5 1 1 0)

private lemma err746_hHx2 :
    ham5 1 1 0 (coordX (quinticDomain 1 0) ^ 2) = (2 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  rw [ham5_def, hlin, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply,
    partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2, map_zero, add_zero,
    partialX_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1, pow_one, map_smul,
    partialX_coordX, mulOp_apply, mul_smul_comm, mul_one]
  congr 1; norm_num

private lemma err746_hHx2y :
    ham5 1 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  have hpx1 : partialX (quinticDomain 1 0) (isOpen_quinticDomain 1 0)
      (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) * coordY (quinticDomain 1 0)) := by
    rw [partialX_mul, partialX_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1,
      pow_one, partialX_coordY, mul_zero, add_zero, smul_mul_assoc]
    congr 1; norm_num
  have hpx2 : partialX (quinticDomain 1 0) (isOpen_quinticDomain 1 0)
      (coordX (quinticDomain 1 0) * coordY (quinticDomain 1 0)) =
      coordY (quinticDomain 1 0) := by
    rw [partialX_mul, partialX_coordX, one_mul, partialX_coordY, mul_zero, add_zero]
  have hy1 : partialY (quinticDomain 1 0) (isOpen_quinticDomain 1 0)
      (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      coordX (quinticDomain 1 0) ^ 2 := by
    rw [partialY_mul, partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY, mul_one]
  rw [ham5_def, hlin, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply, hpx1,
    map_smul, hpx2, hy1, partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
    add_zero, mulOp_apply, mul_smul_comm]

private lemma err746_hHx2y2 :
    ham5 1 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) +
        (2 : ℝ) • coordX (quinticDomain 1 0) ^ 4 := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  have hpx1 : partialX (quinticDomain 1 0) (isOpen_quinticDomain 1 0)
      (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) * coordY (quinticDomain 1 0) ^ 2) := by
    rw [partialX_mul, partialX_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1,
      pow_one, partialX_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      mul_zero, add_zero, smul_mul_assoc]
    congr 1; norm_num
  have hpx2 : partialX (quinticDomain 1 0) (isOpen_quinticDomain 1 0)
      (coordX (quinticDomain 1 0) * coordY (quinticDomain 1 0) ^ 2) =
      coordY (quinticDomain 1 0) ^ 2 := by
    rw [partialX_mul, partialX_coordX, one_mul,
      partialX_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2, mul_zero, add_zero]
  have hy1 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      coordX (quinticDomain 1 0) ^ 2 := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY, mul_one]
  have hy2 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1,
      pow_one, mul_smul_comm]
    congr 1; norm_num
  rw [ham5_def, hlin, one_pow, div_one, one_smul, mul_apply_eq_comp, laplacian_apply_apply, hpx1,
    map_smul, hpx2, ← pdeY₁_def, hy2, map_smul, hy1, mulOp_apply, mul_add, mul_smul_comm,
    mul_smul_comm, show coordX (quinticDomain 1 0) ^ 2 * coordX (quinticDomain 1 0) ^ 2 =
      coordX (quinticDomain 1 0) ^ 4 by ring]

private lemma err746_hHAy3 :
    ham5 1 1 0 (err746_op (coordY (quinticDomain 1 0) ^ 3)) =
      (36 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) -
        (48 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) -
        (48 : ℝ) • coordX (quinticDomain 1 0) ^ 4 := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  have hHy2 : ham5 1 1 0 (coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by rw [ham5_1_1_coordY_sq, hlin]
  have hHy3 : ham5 1 1 0 (coordY (quinticDomain 1 0) ^ 3) =
      (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
    rw [ham5_1_1_coordY_cube, hlin]
  have hy3_y1 : pdeY₁ 1 0 (coordY (quinticDomain 1 0) ^ 3) =
      (3 : ℝ) • coordY (quinticDomain 1 0) ^ 2 := by
    rw [pdeY₁_def, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2]
    congr 1; norm_num
  have hYx2_2 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1,
      pow_one, mul_smul_comm]; congr 1; norm_num
  have hYx2_3 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 3) =
      (3 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      mul_smul_comm]; congr 1; norm_num
  have hAy3 : err746_op (coordY (quinticDomain 1 0) ^ 3) =
      (18 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) -
        (24 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) := by
    rw [err746_op, anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      mulOp_apply, mul_apply_eq_comp, mul_apply_eq_comp, mulOp_apply, hHy3, hy3_y1, map_smul, hHy2,
      show (coordY (quinticDomain 1 0) - coordY (quinticDomain 1 0) ^ 2) *
          (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
          (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2 -
            coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 3) by
        rw [mul_smul_comm]; congr 1; ring,
      map_smul, map_sub, hYx2_2, hYx2_3,
      show (coordY (quinticDomain 1 0) - coordY (quinticDomain 1 0) ^ 2) *
          (3 : ℝ) • ((2 : ℝ) • coordX (quinticDomain 1 0) ^ 2) =
          (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) -
            coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) by
        rw [smul_smul, mul_smul_comm]; congr 1
        · norm_num
        · ring]
    simp only [smul_sub, smul_smul]
    rw [sub_add_sub_comm, ← add_smul, ← add_smul,
      show (6 * 2 + 6 : ℝ) = 18 by norm_num,
      show (6 * 3 + 6 : ℝ) = 24 by norm_num]
  rw [hAy3, map_sub, map_smul, map_smul, err746_hHx2y, err746_hHx2y2]
  simp only [smul_add, smul_smul, sub_add_eq_sub_sub]
  norm_num

private lemma err746_hAHy3 :
    err746_op (ham5 1 1 0 (coordY (quinticDomain 1 0) ^ 3)) =
      (36 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) -
        (48 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  have hHy3 : ham5 1 1 0 (coordY (quinticDomain 1 0) ^ 3) =
      (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
    rw [ham5_1_1_coordY_cube, hlin]
  have hYx2_1 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      coordX (quinticDomain 1 0) ^ 2 := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY, mul_one]
  have hYx2_2 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1,
      pow_one, mul_smul_comm]; congr 1; norm_num
  have hYx2_3 : pdeY₁ 1 0 (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 3) =
      (3 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) := by
    rw [pdeY₁_def, partialY_mul,
      partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      zero_mul, zero_add, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2,
      mul_smul_comm]; congr 1; norm_num
  have hAx2y : err746_op (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
      (6 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) -
        (8 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) := by
    rw [err746_op, anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      mulOp_apply, mul_apply_eq_comp, mul_apply_eq_comp, mulOp_apply, err746_hHx2y, hYx2_1,
      err746_hHx2,
      show (coordY (quinticDomain 1 0) - coordY (quinticDomain 1 0) ^ 2) *
          (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0)) =
          (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2 -
            coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 3) by
        rw [mul_smul_comm]; congr 1; ring,
      map_smul, map_sub, hYx2_2, hYx2_3,
      show (coordY (quinticDomain 1 0) - coordY (quinticDomain 1 0) ^ 2) *
          (2 : ℝ) • coordX (quinticDomain 1 0) ^ 2 =
          (2 : ℝ) • (coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) -
            coordX (quinticDomain 1 0) ^ 2 * coordY (quinticDomain 1 0) ^ 2) by
        rw [mul_smul_comm]; congr 1; ring]
    simp only [smul_sub, smul_smul]
    rw [sub_add_sub_comm, ← add_smul, ← add_smul,
      show (2 * 2 + 2 : ℝ) = 6 by norm_num,
      show (2 * 3 + 2 : ℝ) = 8 by norm_num]
  rw [hHy3, map_smul, hAx2y, smul_sub, smul_smul, smul_smul,
    show (6 * 6 : ℝ) = 36 by norm_num, show (6 * 8 : ℝ) = 48 by norm_num]

/-- Erratum (Section 4, line 746): literal `pdeKPaperLine746` with `y` instead of `y²` inside
`{Y₁, y H₅}` fails to commute with `ham5` at `(c₀ = 1, c₁ = 1, c₂ = 0)` on `(coordY U)^3`. -/
theorem erratum_line746_not_commute_ham5 :
    comm (ham5 1 1 0) (pdeKPaperLine746 1 1 0) ≠ 0 := by
  have hsub : comm (ham5 1 1 0) (pdeKPaperLine746 1 1 0) =
      (1 / 4 : ℝ) • comm (ham5 1 1 0) err746_op := by
    have h0 : pdeKPaperLine746 1 1 0 = pdeY₂Fix 1 1 0 + (1 / 4 : ℝ) • err746_op :=
      (eq_add_of_sub_eq (pdeKPaperLine746_eq_sub 1 1 0)).trans (add_comm _ _)
    rw [h0, comm_add_right, ham5_comm_pdeY₂Fix (by norm_num) (by norm_num), zero_add,
      comm_smul_right]
  intro hzero
  have heval := congrArg (· (coordY (quinticDomain 1 0) ^ 3)) hzero
  rw [hsub, LinearMap.smul_apply, comm_def, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, err746_hHAy3, err746_hAHy3, LinearMap.zero_apply, sub_sub_cancel_left,
    smul_neg, neg_eq_zero, smul_smul, show (1 / 4 : ℝ) * 48 = 12 by norm_num] at heval
  have hx4 : (12 : ℝ) • coordX (quinticDomain 1 0) ^ 4 =
      mk (quinticDomain 1 0) (fun p ↦ (12 : ℝ) * (p.1 * p.1 * (p.1 * p.1)))
        (contDiffOn_const.mul ((contDiff_fst.contDiffOn.mul contDiff_fst.contDiffOn).mul
          (contDiff_fst.contDiffOn.mul contDiff_fst.contDiffOn))) := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
    simp only [sq, coordX_eq_mk, mk_mul, mk_smul]
    exact mk_eq_of_eqOn fun _ _ ↦ rfl
  rw [hx4] at heval
  exact eval_section_ne_zero (1, 1) (by simp [mem_quinticDomain]) _ (by norm_num) heval

private lemma err745_hy2_dy :
    pdeY₁ 1 0 (coordY (quinticDomain 1 0) ^ 2) = (2 : ℝ) • coordY (quinticDomain 1 0) := by
  rw [pdeY₁_def, partialY_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 1, pow_one]
  congr 1; norm_num

private lemma err745_hy2_dy2 :
    (pdeY₁ 1 0 ^ 2) (coordY (quinticDomain 1 0) ^ 2) = (2 : ℝ) • 1 := by
  rw [sq, mul_apply_eq_comp, err745_hy2_dy, map_smul, pdeY₁_def, partialY_coordY]

private lemma err745_hHy2 :
    ham5 1 1 0 (coordY (quinticDomain 1 0) ^ 2) = (2 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by
  have hlin : quinticLin (1 : ℝ) 0 = coordX (quinticDomain 1 0) := by
    rw [quinticLin_def, map_zero, zero_add, one_smul]
  rw [ham5_1_1_coordY_sq, hlin]

private lemma err745_hK_t1 :
    anticomm (pdeY₁ 1 0) (mulOp (coordY (quinticDomain 1 0)) * ham5 1 1 0)
      (coordY (quinticDomain 1 0) ^ 2) = (2 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by
  rw [anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, mulOp_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, mulOp_apply, err745_hHy2, err745_hy2_dy, map_smul,
    ham5_1_1_coordY, smul_zero, mul_zero, add_zero, mul_smul_comm, map_smul, pdeY₁_def,
    partialY_mul, partialY_coordY, one_mul,
    partialY_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2, mul_zero, add_zero]

private lemma err745_hK_t2 :
    anticomm (pdeL₄ 1 0) (pdeY₁ 1 0 ^ 2) (coordY (quinticDomain 1 0) ^ 2) = (4 : ℝ) • 1 := by
  have hL1 : pdeL₄ 1 0 (1 : SmoothSection (quinticDomain 1 0)) = 0 := by
    rw [pdeL₄, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, partialX_one_zero,
      partialY_one_zero, mulOp_apply, mulOp_apply, mul_zero, mul_zero, add_zero]
  have hL2 : pdeL₄ 1 0 (coordY (quinticDomain 1 0) ^ 2) =
      (2 : ℝ) • coordY (quinticDomain 1 0) ^ 2 := by
    rw [pdeL₄, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      partialX_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2, mulOp_apply,
      mul_zero, zero_add, ← pdeY₁_def, err745_hy2_dy, mulOp_apply, mul_smul_comm, ← sq]
  rw [anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, err745_hy2_dy2,
    map_smul, hL1, smul_zero, zero_add, hL2, map_smul, err745_hy2_dy2, smul_smul]
  congr 1; norm_num

private lemma err745_hK_t4 :
    anticomm (mulOp (quinticB 1 1 0) * ham5 1 1 0) (pdeL₁ 1 0)
      (coordY (quinticDomain 1 0) ^ 2) = (6 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by
  have hb : quinticB 1 1 0 = coordX (quinticDomain 1 0) := by
    rw [quinticB, div_self (by norm_num), one_smul, quinticLin_def, map_zero, zero_add, one_smul]
  have hdx_y2 : pdeL₁ 1 0 (coordY (quinticDomain 1 0) ^ 2) = 0 :=
    partialX_coordY_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2
  have hdx_x3 : pdeL₁ 1 0 (coordX (quinticDomain 1 0) ^ 3) =
      (3 : ℝ) • coordX (quinticDomain 1 0) ^ 2 := by
    rw [pdeL₁, partialX_coordX_pow (quinticDomain 1 0) (isOpen_quinticDomain 1 0) 2]
    congr 1; norm_num
  rw [anticomm_def, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, hdx_y2, map_zero, mulOp_apply, mul_zero, zero_add, mul_apply_eq_comp,
    mulOp_apply, hb, err745_hHy2, mul_smul_comm,
    show coordX (quinticDomain 1 0) * coordX (quinticDomain 1 0) ^ 2 =
      coordX (quinticDomain 1 0) ^ 3 by ring,
    map_smul, hdx_x3, smul_smul]
  congr 1; norm_num

/-- Erratum (Section 4, lines 745–746): swapping $\hat{Y}_2 \leftrightarrow \hat{K}$ fails
`[Y₁, Y₂Paper] = KPaperLine746` and `[Y₁, Y₂Paper] = KFix`. -/
theorem erratum_line745_746_swap :
    comm (pdeY₁ 1 0) (pdeY₂Paper 1 1 0) ≠ pdeKPaperLine746 1 1 0 ∧
      comm (pdeY₁ 1 0) (pdeY₂Paper 1 1 0) ≠ pdeKFix 1 1 0 := by
  refine ⟨fun h ↦ erratum_line746_not_commute_ham5 ?_, ?_⟩
  · have hH : comm (ham5 1 1 0) (comm (pdeY₁ 1 0) (pdeY₂Paper 1 1 0)) = 0 := by
      have h1 : ham5 1 1 0 * pdeY₁ 1 0 = pdeY₁ 1 0 * ham5 1 1 0 :=
        (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₀ := 1) (c₁ := 1) (c₂ := 0)
          (by norm_num) (by norm_num))).1
      have h2 : ham5 1 1 0 * pdeKFix 1 1 0 = pdeKFix 1 1 0 * ham5 1 1 0 :=
        (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₀ := 1) (c₁ := 1) (c₂ := 0)
          (by norm_num) (by norm_num))).2.2.1
      rw [pdeY₂Paper_def, comm_def, comm_def]
      calc ham5 1 1 0 * (pdeY₁ 1 0 * pdeKFix 1 1 0 - pdeKFix 1 1 0 * pdeY₁ 1 0) -
          (pdeY₁ 1 0 * pdeKFix 1 1 0 - pdeKFix 1 1 0 * pdeY₁ 1 0) * ham5 1 1 0
          = (ham5 1 1 0 * pdeY₁ 1 0) * pdeKFix 1 1 0 - (ham5 1 1 0 * pdeKFix 1 1 0) * pdeY₁ 1 0 -
              (pdeY₁ 1 0 * (pdeKFix 1 1 0 * ham5 1 1 0) -
                pdeKFix 1 1 0 * (pdeY₁ 1 0 * ham5 1 1 0)) := by noncomm_ring
        _ = (pdeY₁ 1 0 * ham5 1 1 0) * pdeKFix 1 1 0 - (pdeKFix 1 1 0 * ham5 1 1 0) * pdeY₁ 1 0 -
              (pdeY₁ 1 0 * (ham5 1 1 0 * pdeKFix 1 1 0) -
                pdeKFix 1 1 0 * (ham5 1 1 0 * pdeY₁ 1 0)) := by rw [h1, h2]
        _ = pdeY₁ 1 0 * (ham5 1 1 0 * pdeKFix 1 1 0) -
              pdeKFix 1 1 0 * (ham5 1 1 0 * pdeY₁ 1 0) -
              (pdeY₁ 1 0 * (ham5 1 1 0 * pdeKFix 1 1 0) -
                pdeKFix 1 1 0 * (ham5 1 1 0 * pdeY₁ 1 0)) := by simp only [mul_assoc]
        _ = 0 := by abel
    rwa [h] at hH
  · intro h
    have hY : comm (pdeY₁ 1 0) (pdeKFix 1 1 0) =
        (1 : ℝ) • pdeY₁ 1 0 ^ 3 + (1 : ℝ) • (ham5 1 1 0 * pdeY₁ 1 0) := by
      rw [comm_def]
      exact (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₀ := 1) (c₁ := 1) (c₂ := 0)
        (by norm_num) (by norm_num))).2.2.2.2.1
    rw [pdeY₂Paper_def, hY] at h
    have hY1_one : pdeY₁ 1 0 (1 : SmoothSection (quinticDomain 1 0)) = 0 :=
      partialY_one_zero _ _
    have hLHS : ((1 : ℝ) • pdeY₁ 1 0 ^ 3 + (1 : ℝ) • (ham5 1 1 0 * pdeY₁ 1 0))
        (coordY (quinticDomain 1 0) ^ 2) = 0 := by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_smul, one_smul,
        pow_succ', mul_apply_eq_comp, err745_hy2_dy2, map_smul, hY1_one, smul_zero, zero_add,
        mul_apply_eq_comp, err745_hy2_dy, map_smul, ham5_1_1_coordY, smul_zero]
    have hRHS : pdeKFix 1 1 0 (coordY (quinticDomain 1 0) ^ 2) =
        (4 : ℝ) • coordX (quinticDomain 1 0) ^ 2 + (2 : ℝ) • 1 := by
      rw [pdeKFix_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        err745_hK_t1, err745_hK_t2, err745_hK_t4, zero_smul, add_zero, smul_smul, smul_smul,
        smul_smul, add_right_comm, ← add_smul,
        show (1 / 2 * 2 + 1 / 2 * 6 : ℝ) = 4 by norm_num,
        show (1 / 2 * 4 : ℝ) = 2 by norm_num]
    have heval := congrArg (· (coordY (quinticDomain 1 0) ^ 2)) h
    rw [hLHS, hRHS] at heval
    have hmk : (4 : ℝ) • coordX (quinticDomain 1 0) ^ 2 +
        (2 : ℝ) • (1 : SmoothSection (quinticDomain 1 0)) =
        mk (quinticDomain 1 0) (fun p ↦ 4 * (p.1 * p.1) + 2) ((contDiffOn_const.mul
          (contDiff_fst.contDiffOn.mul contDiff_fst.contDiffOn)).add contDiffOn_const) := by
      simp only [sq, coordX_eq_mk, one_eq_mk, mk_mul, mk_smul, mk_add]
      refine mk_eq_of_eqOn fun p _ ↦ ?_; dsimp; ring
    rw [hmk] at heval
    exact eval_section_ne_zero (1, 1) (by simp [mem_quinticDomain]) _ (by norm_num) heval.symm

/-- Erratum (Section 4, line 756 `\eqref{eq:i}`): the literal commutator RHS
`- d₂ H₅ Y₁⁵ - c₀ H₅ Y₂ - (3/2) c₁ {Y₁², Y₂} - d₁ H₅ Y₁ + (3/2) c₀ c₁ H₅ Y₁ + (7/2) c₁² Y₁³`
disagrees with `[pdeY₂Fix, pdeKFix]` at `(c₀ = 1, c₁ = 1, c₂ = 1)` on `(coordY U)^3`. -/
theorem erratum_line756_comm_Y₂_K :
    let H := ham5 1 1 1; let Y₁ := pdeY₁ 1 1; let Y₂ := pdeY₂Fix 1 1 1; let K := pdeKFix 1 1 1
    let d₁ := quinticParamD1 (1 : ℝ) 1 1; let d₂ := quinticParamD2 (1 : ℝ) 1 1
    comm Y₂ K ≠
      -d₂ • (H * Y₁ ^ 5) - (1 : ℝ) • (H * Y₂) -
        (3 / 2 : ℝ) • ((1 : ℝ) • (Y₁ ^ 2 * Y₂ + Y₂ * Y₁ ^ 2)) - d₁ • (H * Y₁) +
        (3 / 2 * 1 * 1 : ℝ) • (H * Y₁) + (7 / 2 * 1 ^ 2 : ℝ) • Y₁ ^ 3 := by
  intro H Y₁ Y₂ K d₁ d₂ h
  dsimp only [H, Y₁, Y₂, K, d₁, d₂] at h
  clear H Y₁ Y₂ K d₁ d₂
  have hT :=
    (isQuinticTuple_iff.mp (isQuinticTuple_pde (c₀ := 1) (c₁ := 1) (c₂ := 1)
      (by norm_num) (by norm_num))).2.2.2.2.2
  rw [← comm_def] at hT
  have hd1 : quinticParamD1 (1 : ℝ) 1 1 = -1 := by rw [quinticParamD1_def]; norm_num
  have hd2 : quinticParamD2 (1 : ℝ) 1 1 = 2 := by rw [quinticParamD2_def]; norm_num
  have hr5 : quinticParamR5 (1 : ℝ) = 3 := by rw [quinticParamR5_def]; norm_num
  rw [hT, hr5, hd1, hd2] at h
  have hy3_1 : pdeY₁ 1 1 (coordY (quinticDomain 1 1) ^ 3) =
      (3 : ℝ) • coordY (quinticDomain 1 1) ^ 2 := by
    rw [pdeY₁_def, partialY_coordY_pow (quinticDomain 1 1) (isOpen_quinticDomain 1 1) 2]
    congr 1; norm_num
  have hy3_2 : (pdeY₁ 1 1 ^ 2) (coordY (quinticDomain 1 1) ^ 3) =
      (6 : ℝ) • coordY (quinticDomain 1 1) := by
    rw [sq, mul_apply_eq_comp, hy3_1, map_smul, pdeY₁_def,
      partialY_coordY_pow (quinticDomain 1 1) (isOpen_quinticDomain 1 1) 1, pow_one, smul_smul]
    congr 1; norm_num
  have hy3_3 : (pdeY₁ 1 1 ^ 3) (coordY (quinticDomain 1 1) ^ 3) = (6 : ℝ) • 1 := by
    rw [pow_succ', mul_apply_eq_comp, hy3_2, map_smul, pdeY₁_def, partialY_coordY]
  have hy3_5 : (pdeY₁ 1 1 ^ 5) (coordY (quinticDomain 1 1) ^ 3) = 0 := by
    rw [show (5 : ℕ) = 2 + 3 by rfl, pow_add, mul_apply_eq_comp, hy3_3, map_smul, sq,
      mul_apply_eq_comp, pdeY₁_def, partialY_one_zero, map_zero, smul_zero]
  have hHY1_y3 : (ham5 1 1 1 * pdeY₁ 1 1) (coordY (quinticDomain 1 1) ^ 3) =
      (6 : ℝ) • quinticLin 1 1 ^ 2 := by
    rw [mul_apply_eq_comp, hy3_1, map_smul, ham5_1_1_coordY_sq, smul_smul]; congr 1; norm_num
  have hH2Y1_y3 : (ham5 1 1 1 ^ 2 * pdeY₁ 1 1) (coordY (quinticDomain 1 1) ^ 3) =
      (12 : ℝ) • quinticLin 1 1 ^ 2 := by
    rw [sq, mul_assoc, mul_apply_eq_comp, hHY1_y3, map_smul, ham5_1_1_lin_sq, smul_smul]
    congr 1; norm_num
  have hHY13_y3 : (ham5 1 1 1 * pdeY₁ 1 1 ^ 3) (coordY (quinticDomain 1 1) ^ 3) = 0 := by
    rw [mul_apply_eq_comp, hy3_3, map_smul, ham5_1_1_one, smul_zero]
  have hHY15_y3 : (ham5 1 1 1 * pdeY₁ 1 1 ^ 5) (coordY (quinticDomain 1 1) ^ 3) = 0 := by
    rw [mul_apply_eq_comp, hy3_5, map_zero]
  have hdiff : (3 : ℝ) • pdeY₁ 1 1 ^ 5 + (-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1) +
      (2 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 3) + (2 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 5) +
      (-1 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1) = 0 := by
    have hs := sub_eq_zero.mpr h
    rw [← hs]
    simp only [sub_eq_add_neg, neg_add, neg_neg, neg_smul]
    abel
  have heval := congrArg (· (coordY (quinticDomain 1 1) ^ 3)) hdiff
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, hy3_5, smul_zero,
    zero_add, hH2Y1_y3, hHY13_y3, add_zero, hHY15_y3, hHY1_y3, smul_smul] at heval
  have h18 : (-18 : ℝ) • quinticLin 1 1 ^ 2 = 0 := by
    rw [← add_smul] at heval
    rw [← heval]
    congr 1; norm_num
  have hL_mk : (-18 : ℝ) • quinticLin 1 1 ^ 2 =
      mk (quinticDomain 1 1) (fun p ↦ -18 * ((1 + p.1) * (1 + p.1)))
        (contDiffOn_const.mul ((contDiffOn_const.add contDiff_fst.contDiffOn).mul
          (contDiffOn_const.add contDiff_fst.contDiffOn))) := by
    have hL : quinticLin (1 : ℝ) 1 = 1 + coordX (quinticDomain 1 1) := by
      rw [quinticLin_def, map_one, one_smul]
    rw [hL, sq, one_eq_mk, coordX_eq_mk, mk_add, mk_mul, mk_smul]
    exact mk_eq_of_eqOn fun _ _ ↦ rfl
  rw [hL_mk] at h18
  exact eval_section_ne_zero (0, 0) (by simp [mem_quinticDomain]) _ (by norm_num) h18

/-- Erratum (Section 4, lines 766 & 768–769):
1. Line 766 `(c₂/c₀)² (c₂ + c₁ x)² Δ Ψ = E Ψ` disagrees with the true PDE at `(c₀=1, c₁=1,
   c₂=0, E=2)` on `Ψ(x, y) = x²`.
2. At `(c₀ = 3/2, c₁ = 1, c₂ = 0, E = 9/4, λ = -1)`, line 768 prints order
   `μ_paper = √(4 + c₀²) / (2 c₀) = 5/6` instead of `√(c₀² + 4 E)/(2 c₀) = √5 / 2`.
3. At `(c₁ = 1, c₂ = 1, a₂ = 1, E = 9/4, λ = -1, x = 1)`, line 769 prints
   `z_paper(x) = 4 a₂ E √λ / c₁ + 2 x √λ` instead of `2 (x + c₂ / c₁)`. -/
theorem erratum_line766_769_whittaker :
    (let Ψ : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2
     (1 : ℝ) ^ 2 / 1 ^ 2 * (0 + 1 * 1) ^ 2 *
         (deriv (deriv (fun u ↦ Ψ u 0)) 1 + deriv (deriv (fun v ↦ Ψ 1 v)) 0) = 2 * Ψ 1 0 ∧
       (0 / 1 : ℝ) ^ 2 * (0 + 1 * 1) ^ 2 *
         (deriv (deriv (fun u ↦ Ψ u 0)) 1 + deriv (deriv (fun v ↦ Ψ 1 v)) 0) ≠ 2 * Ψ 1 0) ∧
    (∃ x : ℝ, 0 < x ∧
      let c₀ : ℂ := 3 / 2; let E : ℂ := 9 / 4; let lam : ℂ := -1; let k : ℂ := 1
      let μPaper : ℂ := (5 / 6 : ℝ)
      let XPaper : ℂ → ℂ := fun t ↦ whittakerW 0 μPaper (2 * k * t)
      deriv (deriv XPaper) (x : ℂ) +
        (lam - E / (c₀ ^ 2 * (x : ℂ) ^ 2)) * XPaper (x : ℂ) ≠ 0) ∧
    ((4 * (1 : ℂ) * (9 / 4 : ℂ) * Complex.I / 1 + 2 * (1 : ℂ) * Complex.I) ≠
      2 * (1 : ℂ) * ((1 : ℂ) + 1 / 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have h1 : deriv (deriv (fun u : ℝ ↦ u ^ 2)) 1 = 2 := by
      have hd1 : deriv (fun u : ℝ ↦ u ^ 2) = fun u ↦ 2 * u := funext fun u ↦ by
        simp [hasDerivAt_pow 2 u |>.deriv]
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) 1 := (hasDerivAt_id (1 : ℝ)).const_mul 2
      rw [hd1, h2.deriv]; norm_num
    have h2 : deriv (deriv (fun _ : ℝ ↦ (1 : ℝ) ^ 2)) 0 = 0 := by simp [deriv_const']
    rw [h1, h2]; constructor <;> norm_num
  · let μ : ℂ := ((5 / 6 : ℝ) : ℂ)
    have hμInt : ∀ k : ℤ, 2 * μ ≠ k := fun k h ↦ by
      have h' : ((5 / 3 : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        calc ((5 / 3 : ℝ) : ℂ) = 2 * μ := by dsimp only [μ]; push_cast; ring
          _ = (k : ℂ) := h
          _ = ((k : ℝ) : ℂ) := by norm_cast
      have hk : (5 : ℝ) / 3 = (k : ℝ) := Complex.ofReal_inj.mp h'
      have h2 : (5 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (5 : ℝ) = 3 * (k : ℝ))
      omega
    have hμ₁ : ∀ n : ℕ, 2 * μ + 1 + n ≠ 0 := two_mul_add_one_add_nat_ne_zero hμInt
    have hμ₂ : ∀ n : ℕ, 2 * (-μ) + 1 + n ≠ 0 :=
      two_mul_add_one_add_nat_ne_zero (two_mul_neg_ne_int hμInt)
    have hnz : ∃ z : ℝ, 0 < z ∧ whittakerW 0 μ (z : ℂ) ≠ 0 := by
      let c₁ : ℂ := Gamma (-2 * μ) / Gamma (1 / 2 - μ - 0)
      let c₂ : ℂ := Gamma (2 * μ) / Gamma (1 / 2 + μ - 0)
      have hc₂ : c₂ ≠ 0 := by
        refine div_ne_zero (Gamma_ne_zero_of_re_pos ?_) (Gamma_ne_zero_of_re_pos ?_)
        · simp [μ]
        · simp [μ]; norm_num
      let g : ℝ → ℂ := fun t ↦ c₁ * (t : ℂ) ^ (2 * μ) * kummerM (μ + 1 / 2) (2 * μ + 1) (t : ℂ) +
        c₂ * kummerM (-μ + 1 / 2) (-2 * μ + 1) (t : ℂ)
      have htend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 c₂) := by
        have hofR : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.continuousWithinAt
        have hM1 : Tendsto (fun t : ℝ ↦ kummerM (μ + 1 / 2) (2 * μ + 1) (t : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hc : Tendsto (fun t : ℝ ↦ kummerM (μ + 1 / 2) (2 * μ + 1) (t : ℂ))
              (𝓝[>] (0 : ℝ)) (𝓝 (kummerM (μ + 1 / 2) (2 * μ + 1) (0 : ℂ))) :=
            (analyticOnNhd_kummerM (μ + 1 / 2) hμ₁ (0 : ℂ)
              (Set.mem_univ _)).continuousAt.tendsto.comp hofR
          rwa [kummerM_zero_right] at hc
        have hM2 : Tendsto (fun t : ℝ ↦ kummerM (-μ + 1 / 2) (-2 * μ + 1) (t : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          have hμ₂' : ∀ n : ℕ, -2 * μ + 1 + n ≠ 0 := fun n ↦ by
            simpa [neg_mul] using hμ₂ n
          have hc : Tendsto (fun t : ℝ ↦ kummerM (-μ + 1 / 2) (-2 * μ + 1) (t : ℂ))
              (𝓝[>] (0 : ℝ)) (𝓝 (kummerM (-μ + 1 / 2) (-2 * μ + 1) (0 : ℂ))) :=
            (analyticOnNhd_kummerM (-μ + 1 / 2) hμ₂' (0 : ℂ)
              (Set.mem_univ _)).continuousAt.tendsto.comp hofR
          rwa [kummerM_zero_right] at hc
        have hrpow : Tendsto (fun t : ℝ ↦ ((t ^ (5 / 3 : ℝ) : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h0 : Tendsto (fun t : ℝ ↦ t ^ (5 / 3 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Tendsto (fun t : ℝ ↦ t ^ (5 / 3 : ℝ))
                (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (5 / 3 : ℝ))) :=
              (Real.continuousAt_rpow_const (0 : ℝ) (5 / 3 : ℝ)
                (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
            rwa [Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0)] at hc
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0
        have hcpow : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (2 * μ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine hrpow.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have h2μ : 2 * μ = ((5 / 3 : ℝ) : ℂ) := by simp [μ]; ring
          rw [h2μ, ← Complex.ofReal_cpow ht.le]
        have hcomb : Tendsto (fun t : ℝ ↦
            c₁ * (t : ℂ) ^ (2 * μ) * kummerM (μ + 1 / 2) (2 * μ + 1) (t : ℂ) +
            c₂ * kummerM (-μ + 1 / 2) (-2 * μ + 1) (t : ℂ)) (𝓝[>] (0 : ℝ))
            (𝓝 (c₁ * 0 * 1 + c₂ * 1)) :=
          ((tendsto_const_nhds.mul hcpow).mul hM1).add (tendsto_const_nhds.mul hM2)
        simpa [g] using hcomb
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ g t ≠ 0 :=
        eventually_mem_nhdsWithin.and (htend.eventually (eventually_ne_nhds hc₂))
      obtain ⟨t, ht, hgt⟩ := hev.exists
      refine ⟨t, ht, ?_⟩
      have hW : whittakerW 0 μ (t : ℂ) =
          exp (-(t : ℂ) / 2) * (t : ℂ) ^ (1 / 2 - μ) * g t := by
        have hsplit : (t : ℂ) ^ (μ + 1 / 2) = (t : ℂ) ^ (1 / 2 - μ) * (t : ℂ) ^ (2 * μ) := by
          rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht.ne')]
          congr 1; ring
        have h1 : (-μ + 1 / 2 : ℂ) = 1 / 2 - μ := by ring
        have h2 : (2 * -μ + 1 : ℂ) = -2 * μ + 1 := by ring
        simp only [whittakerW_def, whittakerM_def, g, c₁, c₂, hsplit, h1, h2, sub_zero]
        ring
      rw [hW]
      refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) hgt
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, _⟩; exact ht.ne' (ofReal_eq_zero.mp h0)
    obtain ⟨z, hzpos, hWz⟩ := hnz
    let x : ℝ := z / 2
    have hxpos : 0 < x := half_pos hzpos
    have hzx : (2 : ℂ) * 1 * ((x : ℂ) + 0) = (z : ℂ) := by
      simp only [x]; push_cast; ring
    have hsp : (2 : ℂ) * 1 * ((x : ℂ) + 0) ∈ slitPlane := by
      rw [hzx]; exact Complex.ofReal_mem_slitPlane.mpr hzpos
    have hxu : (x : ℂ) + 0 ≠ 0 := by
      rw [add_zero]; exact ofReal_ne_zero.mpr hxpos.ne'
    have hw1 : ∀ q ∈ slitPlane, DifferentiableAt ℂ (whittakerW 0 μ) q := fun q hq ↦
      (differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hq).1
    have hw2 : ∀ q ∈ slitPlane, DifferentiableAt ℂ (deriv (whittakerW 0 μ)) q := fun q hq ↦
      (differentiableAt_whittakerW_zero_and_deriv hμ₁ hμ₂ hq).2
    have hode_w : ∀ q ∈ slitPlane,
        q ^ 2 * deriv (deriv (whittakerW 0 μ)) q + (-q ^ 2 / 4 + (1 / 4 - μ ^ 2)) *
          whittakerW 0 μ q = 0 := fun q hq ↦ by
      have h := whittakerW_ode 0 μ hμInt hq
      simpa only [zero_mul, add_zero] using h
    have hode := whittaker_linear_ode (u := (0 : ℂ)) (k := 1) hw1 hw2 hode_w hsp hxu
    simp only [add_zero, one_pow, mul_one] at hode
    have hWval : whittakerW 0 μ (2 * (x : ℂ)) = whittakerW 0 μ (z : ℂ) := by
      have he : (2 : ℂ) * (x : ℂ) = (z : ℂ) := by simpa [add_zero, mul_one] using hzx
      rw [he]
    refine ⟨x, hxpos, fun heq ↦ ?_⟩
    dsimp only at heq
    have hX_eq : (fun t : ℂ ↦ whittakerW 0 ((5 / 6 : ℝ) : ℂ) (2 * (1 : ℂ) * t)) =
        fun t ↦ whittakerW 0 μ (2 * t) := by ext t; simp [μ]
    have hX_pt : whittakerW 0 ((5 / 6 : ℝ) : ℂ) (2 * (1 : ℂ) * (x : ℂ)) =
        whittakerW 0 μ (2 * (x : ℂ)) := congrFun hX_eq x
    rw [hX_eq, hX_pt] at heq
    have hsub : ((-1 : ℂ) - (9 / 4 : ℂ) / ((3 / 2 : ℂ) ^ 2 * (x : ℂ) ^ 2) -
        (-1 + (1 / 4 - μ ^ 2) / (x : ℂ) ^ 2)) * whittakerW 0 μ (2 * (x : ℂ)) = 0 := by
      linear_combination heq - hode
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hxpos.ne'
    have hcoef : (-1 : ℂ) - (9 / 4 : ℂ) / ((3 / 2 : ℂ) ^ 2 * (x : ℂ) ^ 2) -
        (-1 + (1 / 4 - μ ^ 2) / (x : ℂ) ^ 2) = -(5 / 9 : ℂ) / (x : ℂ) ^ 2 := by
      simp only [μ]; push_cast; field_simp [hx0]; ring
    rw [hcoef, hWval] at hsub
    have hnz_coef : -(5 / 9 : ℂ) / (x : ℂ) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
    exact hWz ((mul_eq_zero.mp hsub).resolve_left hnz_coef)
  · intro h; have hi := congrArg Complex.im h; simp at hi; norm_num at hi

private lemma err804_hdiff
    (h : pdeKFix 1 1 1 ^ 2 - (1 : ℝ) • (ham5 1 1 1 * (pdeY₁ 1 1 * pdeY₂Fix 1 1 1 +
          pdeY₂Fix 1 1 1 * pdeY₁ 1 1)) -
        (1 : ℝ) • (pdeY₁ 1 1 ^ 3 * pdeY₂Fix 1 1 1 + pdeY₂Fix 1 1 1 * pdeY₁ 1 1 ^ 3) =
      ham5 1 1 1 - (1 : ℝ) ^ 2 • pdeY₁ 1 1 ^ 6 +
        quinticParamD1 (1 : ℝ) 1 1 • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) +
        (quinticParamD2 (1 : ℝ) 1 1 / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4) -
        (3 * 1 * 1 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 2) - (4 * 1 ^ 2 : ℝ) • pdeY₁ 1 1 ^ 4) :
    ham5 1 1 1 ^ 3 - ham5 1 1 1 -
      (2 : ℝ) • ((-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) +
        ((2 : ℝ) / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4)) = 0 := by
  have hcas := pdeAlgebraHom_casimir_eq (c₀ := 1) (c₁ := 1) (c₂ := 1) (by norm_num) (by norm_num)
  rw [QuinticAlgebra.casimir_def] at hcas
  simp only [pdeAlgebraHom, map_sub, map_add, map_smul, map_mul, map_pow, QuinticAlgebra.lift_K,
    QuinticAlgebra.lift_Y₁, QuinticAlgebra.lift_Y₂, QuinticAlgebra.lift_H] at hcas
  have hr5 : quinticParamR5 (1 : ℝ) = 3 := by rw [quinticParamR5_def]; norm_num
  have hd1 : quinticParamD1 (1 : ℝ) 1 1 = -1 := by rw [quinticParamD1_def]; norm_num
  have hd2 : quinticParamD2 (1 : ℝ) 1 1 = 2 := by rw [quinticParamD2_def]; norm_num
  rw [hr5, hd1, hd2] at hcas
  rw [hd1, hd2] at h
  have h1 := congrArg (fun T ↦ T - (ham5 1 1 1 - (1 : ℝ) ^ 2 • pdeY₁ 1 1 ^ 6 +
    (-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) +
    ((2 : ℝ) / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4) -
    (3 * 1 * 1 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 2) -
    (4 * 1 ^ 2 : ℝ) • pdeY₁ 1 1 ^ 4)) h
  rw [sub_self] at h1
  have hcas' : pdeKFix 1 1 1 ^ 2 - (1 : ℝ) • (pdeY₁ 1 1 ^ 3 * pdeY₂Fix 1 1 1 +
        pdeY₂Fix 1 1 1 * pdeY₁ 1 1 ^ 3) -
      (1 : ℝ) • (ham5 1 1 1 * (pdeY₁ 1 1 * pdeY₂Fix 1 1 1 + pdeY₂Fix 1 1 1 * pdeY₁ 1 1)) +
      (3 / 3 : ℝ) • pdeY₁ 1 1 ^ 6 + (4 * 1 ^ 2 : ℝ) • pdeY₁ 1 1 ^ 4 +
      ((2 : ℝ) / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4) +
      (3 * 1 * 1 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 2) +
      (-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) = ham5 1 1 1 ^ 3 := hcas
  have h2 : ham5 1 1 1 ^ 3 - ham5 1 1 1 -
      (2 : ℝ) • ((-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) +
        ((2 : ℝ) / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4)) =
      (pdeKFix 1 1 1 ^ 2 - (1 : ℝ) • (ham5 1 1 1 * (pdeY₁ 1 1 * pdeY₂Fix 1 1 1 +
          pdeY₂Fix 1 1 1 * pdeY₁ 1 1)) -
        (1 : ℝ) • (pdeY₁ 1 1 ^ 3 * pdeY₂Fix 1 1 1 + pdeY₂Fix 1 1 1 * pdeY₁ 1 1 ^ 3)) -
        (ham5 1 1 1 - (1 : ℝ) ^ 2 • pdeY₁ 1 1 ^ 6 +
          (-1 : ℝ) • (ham5 1 1 1 ^ 2 * pdeY₁ 1 1 ^ 2) +
          ((2 : ℝ) / 2) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 4) -
          (3 * 1 * 1 : ℝ) • (ham5 1 1 1 * pdeY₁ 1 1 ^ 2) -
          (4 * 1 ^ 2 : ℝ) • pdeY₁ 1 1 ^ 4) := by
    rw [← hcas', show (3 / 3 : ℝ) = 1 by norm_num, one_pow, two_smul]
    abel
  rw [h2, h1]

private lemma err804_hy2_2 :
    (pdeY₁ 1 1 ^ 2) (coordY (quinticDomain 1 1) ^ 2) = (2 : ℝ) • 1 := by
  rw [sq, mul_apply_eq_comp, pdeY₁_def,
    partialY_coordY_pow (quinticDomain 1 1) (isOpen_quinticDomain 1 1) 1, pow_one, map_smul,
    partialY_coordY]
  congr 1; norm_num

private lemma err804_hy2_4 :
    (pdeY₁ 1 1 ^ 4) (coordY (quinticDomain 1 1) ^ 2) = 0 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, mul_apply_eq_comp, err804_hy2_2, map_smul, sq,
    mul_apply_eq_comp, pdeY₁_def, partialY_one_zero, map_zero, smul_zero]

private lemma err804_hH2y2 :
    (ham5 1 1 1 ^ 2) (coordY (quinticDomain 1 1) ^ 2) = (4 : ℝ) • quinticLin 1 1 ^ 2 := by
  rw [sq, mul_apply_eq_comp, ham5_1_1_coordY_sq, map_smul, ham5_1_1_lin_sq, smul_smul]
  congr 1; norm_num

private lemma err804_hH3y2 :
    (ham5 1 1 1 ^ 3) (coordY (quinticDomain 1 1) ^ 2) = (8 : ℝ) • quinticLin 1 1 ^ 2 := by
  rw [pow_succ', mul_apply_eq_comp, err804_hH2y2, map_smul, ham5_1_1_lin_sq, smul_smul]
  congr 1; norm_num

/-- Erratum (Section 4, line 804 `\eqref{eq:55}`): the functional identity prints `H₅` instead of
`H₅³` and `+ d₁ H₅² Y₁² + (d₂/2) H₅ Y₁⁴` instead of `- d₁ H₅² Y₁² - (d₂/2) H₅ Y₁⁴`, failing
at `(c₀ = 1, c₁ = 1, c₂ = 1)` on `(coordY U)^2`. -/
theorem erratum_line804_eq55 :
    let H := ham5 1 1 1; let Y₁ := pdeY₁ 1 1; let Y₂ := pdeY₂Fix 1 1 1; let K := pdeKFix 1 1 1
    let d₁ := quinticParamD1 (1 : ℝ) 1 1; let d₂ := quinticParamD2 (1 : ℝ) 1 1
    K ^ 2 - (1 : ℝ) • (H * (Y₁ * Y₂ + Y₂ * Y₁)) - (1 : ℝ) • (Y₁ ^ 3 * Y₂ + Y₂ * Y₁ ^ 3) ≠
      H - (1 : ℝ) ^ 2 • Y₁ ^ 6 + d₁ • (H ^ 2 * Y₁ ^ 2) + (d₂ / 2) • (H * Y₁ ^ 4) -
        (3 * 1 * 1 : ℝ) • (H * Y₁ ^ 2) - (4 * 1 ^ 2 : ℝ) • Y₁ ^ 4 := by
  intro H Y₁ Y₂ K d₁ d₂ h
  dsimp only [H, Y₁, Y₂, K, d₁, d₂] at h
  clear H Y₁ Y₂ K d₁ d₂
  have hdiff := err804_hdiff h
  have hH2_1 : (ham5 1 1 1 ^ 2) (1 : SmoothSection (quinticDomain 1 1)) = 0 := by
    rw [sq, mul_apply_eq_comp, ham5_1_1_one, map_zero]
  have heval := congrArg (· (coordY (quinticDomain 1 1) ^ 2)) hdiff
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.zero_apply,
    mul_apply_eq_comp, err804_hy2_2, err804_hy2_4, map_smul, hH2_1, smul_zero, map_zero, add_zero,
    err804_hH3y2, ham5_1_1_coordY_sq 1] at heval
  rw [sub_zero, ← sub_smul] at heval
  have h6 : (6 : ℝ) • quinticLin 1 1 ^ 2 = 0 := by
    rw [← heval]; congr 1; norm_num
  have hL_mk : (6 : ℝ) • quinticLin 1 1 ^ 2 =
      mk (quinticDomain 1 1) (fun p ↦ 6 * ((1 + p.1) * (1 + p.1)))
        (contDiffOn_const.mul ((contDiffOn_const.add contDiff_fst.contDiffOn).mul
          (contDiffOn_const.add contDiff_fst.contDiffOn))) := by
    have hL : quinticLin (1 : ℝ) 1 = 1 + coordX (quinticDomain 1 1) := by
      rw [quinticLin_def, map_one, one_smul]
    rw [hL, sq, one_eq_mk, coordX_eq_mk, mk_add, mk_mul, mk_smul]
    exact mk_eq_of_eqOn fun _ _ ↦ rfl
  rw [hL_mk] at h6
  exact eval_section_ne_zero (0, 0) (by simp [mem_quinticDomain]) _ (by norm_num) h6

end Errata

end Papers.arxiv_2302_11945.Quintic

