module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Nesterov, "Primal subgradient methods
   with predefined stepsizes", arXiv:2311.13838 (v1), https://arxiv.org/abs/2311.13838v1. Original
   paper copyright (c) 2023 Yurii Nesterov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2311_13838.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Univariate Dual Step Functions and Constrained Bregman Proximal Updates

Univariate dual step objective `φ_{\bar x}(λ)` (`dualStepVal`) and constrained Bregman proximal
mapping `T_{\bar x}(λ)` (`dualStepPoint`), together with envelope differentiability, Lemma 2
one-step Bregman recurrence, indirect step-size equations, solvability equivalence, and the
unconstrained `B`-Euclidean closed form (Example 1) for `arXiv:2311.13838v1` under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2311_13838.dualStepPoint`, `Papers.arxiv_2311_13838.dualStepVal`: the
  constrained Bregman proximal step `T_{\bar x}(λ)` and univariate dual objective `φ_{\bar x}(λ)`
  in both general minimizer-existence and compact-domain regimes.
- `Papers.arxiv_2311_13838.hasDerivAt_dualStepVal_of_exists`,
  `Papers.arxiv_2311_13838.hasDerivAt_dualStepVal`: envelope derivative formula
  `φ_{\bar x}'(λ) = ⟨g, \bar x - T_{\bar x}(λ)⟩`.
- `Papers.arxiv_2311_13838.nesterovBregman_dualStepPoint_le_of_exists`,
  `Papers.arxiv_2311_13838.nesterovBregman_dualStepPoint_le`: one-step Bregman recurrence.
- `Papers.arxiv_2311_13838.isGreatest_dualStepVal_le`,
  `Papers.arxiv_2311_13838.existsUnique_dualStepVal_eq_iff`,
  `Papers.arxiv_2311_13838.le_mul_norm_of_dualStepVal_eq_half_sq`: indirect step-size equation
  characterization and step bounds.
- `Papers.arxiv_2311_13838.dualStepPoint_univ_quadProx`,
  `Papers.arxiv_2311_13838.dualStepVal_univ_quadProx`,
  `Papers.arxiv_2311_13838.dualStepVal_univ_quadProx_eq_half_sq_iff`: unconstrained
  `B`-Euclidean closed forms (Example 1).

## Source correspondence

- `main.tex`, Section 2 (lines 306–413) and Sections 6–9 step rules:
  - `\label{def-Phi}` `(2.7)` and `\label{def-NPhi}` `(6.5)`: `dualStepPoint`, `dualStepVal`,
    `dualStepVal_eq_sSup_of_exists`, `dualStepVal_eq_sSup`.
  - `\label{eq-DerPhi}` `(2.8)`: `hasDerivWithinAt_dualStepVal_of_exists`,
    `hasDerivAt_dualStepVal_of_exists`, `hasDerivAt_dualStepVal`,
    `continuousOn_deriv_dualStepVal`.
  - `\label{lm-Step}` `(2.10)` and `\label{eq-COpt}` `(2.11)`:
    `variational_dualStepPoint_of_exists`, `nesterovBregman_dualStepPoint_le_of_exists`,
    `nesterovBregman_dualStepPoint_le`.
  - `\label{eq-Cond}` `(2.13)`, `\label{eq-Inter}` `(2.14)`, `\label{eq-HBound}` `(2.15)`,
    `\label{eq-HLambda}` `(6.6)`, `\label{eq-LHLow}` `(7.2)`, `\label{eq-NStep}` `(9.2)`:
    `pos_of_dualStepVal_eq_pos`, `apply_sub_dualStepPoint_pos`,
    `half_norm_sub_dualStepPoint_sq_le`, `norm_sub_dualStepPoint_le_of_eq_half_sq`,
    `sqrt_two_mul_le_mul_norm`, `le_mul_norm_of_dualStepVal_eq_half_sq`,
    `dualStepVal_le_iff_le`, `isGreatest_dualStepVal_le`, `existsUnique_dualStepVal_eq_iff`.
  - `\label{ex-Un}` (Example 1, lines 385–388): `isMinOn_bregmanProxObj_quadProx_univ`,
    `dualStepPoint_univ_quadProx`, `dualStepVal_univ_quadProx`,
    `dualStepVal_univ_quadProx_eq_half_sq_iff`, `dualStepPoint_univ_quadProx_div_dualNorm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_13838

open Filter Optimization Set
open scoped InnerProductSpace Topology

section DualStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constrained Bregman proximal step `T_{\bar x}(λ) = bregmanProx Q d (λ • g) 1 xBar`, minimizing
`x ↦ λ * g x + β_d(xBar, x)` over `x ∈ Q`. -/
noncomputable def dualStepPoint (Q : Set E) (d : E → ℝ) (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) : E := bregmanProx Q d (lam • g) 1 xBar

/-- Pointwise evaluation of `dualStepPoint`. -/
theorem dualStepPoint_def (Q : Set E) (d : E → ℝ) (g : StrongDual ℝ E) (xBar : E) (lam : ℝ) :
    dualStepPoint Q d g xBar lam = bregmanProx Q d (lam • g) 1 xBar := by rfl

/-- Univariate dual step objective value
`φ_{\bar x}(λ) = λ * g (xBar - dualStepPoint Q d g xBar lam) -
  nesterovBregman d xBar (dualStepPoint Q d g xBar lam)`. -/
noncomputable def dualStepVal (Q : Set E) (d : E → ℝ) (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) : ℝ :=
  lam * g (xBar - dualStepPoint Q d g xBar lam) -
    nesterovBregman d xBar (dualStepPoint Q d g xBar lam)

/-- Pointwise evaluation of `dualStepVal`. -/
theorem dualStepVal_def (Q : Set E) (d : E → ℝ) (g : StrongDual ℝ E) (xBar : E) (lam : ℝ) :
    dualStepVal Q d g xBar lam =
      lam * g (xBar - dualStepPoint Q d g xBar lam) -
        nesterovBregman d xBar (dualStepPoint Q d g xBar lam) := by rfl

private lemma dualObj_eq_sub_bregmanProxObj (d : E → ℝ) (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) (x : E) :
    lam * g (xBar - x) - nesterovBregman d xBar x =
      lam * g xBar - bregmanProxObj d (lam • g) 1 xBar x := by
  rw [bregmanProxObj_def, nesterovBregman_eq_bregmanDivergence, map_sub, smul_apply, smul_eq_mul]
  ring

private lemma exists_isMinOn_dualStepObj {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E)
    (xBar : E) (lam : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty)
    (hd_cont : ContinuousOn d Q) :
    ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z :=
  hQ_comp.exists_isMinOn hQ_ne (continuousOn_bregmanProxObj (lam • g) 1 xBar hd_cont)

/-- Membership `dualStepPoint Q d g xBar lam ∈ Q` whenever a proximal minimizer exists. -/
theorem dualStepPoint_mem_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam : ℝ} (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    dualStepPoint Q d g xBar lam ∈ Q := bregmanProx_mem_of_exists hex

/-- Optimality of `dualStepPoint Q d g xBar lam` whenever a proximal minimizer exists. -/
theorem isMinOn_dualStepPoint_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam : ℝ} (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q (dualStepPoint Q d g xBar lam) :=
  isMinOn_bregmanProx_of_exists hex

/-- Uniqueness characterization `dualStepPoint Q d g xBar lam = z` under `1`-strong convexity. -/
theorem dualStepPoint_eq_of_isMinOn {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar z : E}
    {lam : ℝ} (hd : StrongConvexOn Q 1 d) (hz : z ∈ Q)
    (hmin : IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    dualStepPoint Q d g xBar lam = z :=
  bregmanProx_eq_of_isMinOn hd zero_lt_one zero_lt_one hz hmin

/-- Maximality bound `lam * g (xBar - x) - β_d(xBar, x) ≤ dualStepVal Q d g xBar lam` on `Q`. -/
theorem dualStepVal_ge_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam : ℝ} (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) {x : E}
    (hx : x ∈ Q) :
    lam * g (xBar - x) - nesterovBregman d xBar x ≤ dualStepVal Q d g xBar lam := by
  have hmin : bregmanProxObj d (lam • g) 1 xBar (dualStepPoint Q d g xBar lam) ≤
      bregmanProxObj d (lam • g) 1 xBar x := isMinOn_dualStepPoint_of_exists hex hx
  rw [dualStepVal_def, dualObj_eq_sub_bregmanProxObj, dualObj_eq_sub_bregmanProxObj]; linarith

/-- Supremum formula `dualStepVal Q d g xBar lam = sSup ((fun x ↦ ...) '' Q)` from existence. -/
theorem dualStepVal_eq_sSup_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam : ℝ} (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    dualStepVal Q d g xBar lam =
      sSup ((fun x ↦ lam * g (xBar - x) - nesterovBregman d xBar x) '' Q) := by
  let S : Set ℝ := (fun x ↦ lam * g (xBar - x) - nesterovBregman d xBar x) '' Q
  have hmem : dualStepVal Q d g xBar lam ∈ S :=
    ⟨dualStepPoint Q d g xBar lam, dualStepPoint_mem_of_exists hex, (dualStepVal_def ..).symm⟩
  have hle : ∀ r ∈ S, r ≤ dualStepVal Q d g xBar lam := by
    rintro _ ⟨x, hx, rfl⟩; exact dualStepVal_ge_of_exists hex hx
  exact le_antisymm (le_csSup ⟨_, hle⟩ hmem) (csSup_le ⟨_, hmem⟩ hle)

/-- Compact-domain membership `dualStepPoint Q d g xBar lam ∈ Q`. -/
theorem dualStepPoint_mem {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E) (lam : ℝ)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) :
    dualStepPoint Q d g xBar lam ∈ Q :=
  dualStepPoint_mem_of_exists (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)

/-- Compact-domain optimality of `dualStepPoint Q d g xBar lam`. -/
theorem isMinOn_dualStepPoint {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E) (lam : ℝ)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) :
    IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q (dualStepPoint Q d g xBar lam) :=
  isMinOn_dualStepPoint_of_exists (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)

/-- Compact-domain maximality inequality for `dualStepVal`. -/
theorem dualStepVal_ge {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E) (lam : ℝ)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) {x : E}
    (hx : x ∈ Q) :
    lam * g (xBar - x) - nesterovBregman d xBar x ≤ dualStepVal Q d g xBar lam :=
  dualStepVal_ge_of_exists (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont) hx

/-- Compact-domain supremum characterization of `dualStepVal`. -/
theorem dualStepVal_eq_sSup {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E) (lam : ℝ)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) :
    dualStepVal Q d g xBar lam =
      sSup ((fun x ↦ lam * g (xBar - x) - nesterovBregman d xBar x) '' Q) :=
  dualStepVal_eq_sSup_of_exists (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)

/-! ### Base values at zero, nonnegativity, and quadratic upper bound -/

/-- At `lam = 0`, `dualStepPoint Q d g xBar 0 = xBar` for `1`-strongly convex `d` differentiable at
`xBar ∈ Q`. -/
theorem dualStepPoint_zero {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) {xBar : E}
    (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar) :
    dualStepPoint Q d g xBar 0 = xBar := by
  rw [dualStepPoint_def, zero_smul]
  exact bregmanProx_zero hd zero_lt_one zero_lt_one hxBar hdiff

/-- At `lam = 0`, `dualStepVal Q d g xBar 0 = 0` for convex `d` differentiable at `xBar ∈ Q`. -/
theorem dualStepVal_zero_of_convexOn {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) {xBar : E}
    (hd : ConvexOn ℝ Q d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar) :
    dualStepVal Q d g xBar 0 = 0 := by
  have hex0 : ∃ z ∈ Q, IsMinOn (bregmanProxObj d ((0 : ℝ) • g) 1 xBar) Q z := by
    refine ⟨xBar, hxBar, fun x hx ↦ ?_⟩
    change bregmanProxObj d ((0 : ℝ) • g) 1 xBar xBar ≤ bregmanProxObj d ((0 : ℝ) • g) 1 xBar x
    simp only [zero_smul, bregmanProxObj_zero_left, bregmanDivergence_self, mul_zero, one_mul,
      ← nesterovBregman_eq_bregmanDivergence]
    exact nesterovBregman_nonneg hd hxBar hx hdiff
  have hge : 0 ≤ dualStepVal Q d g xBar 0 := by simpa using dualStepVal_ge_of_exists hex0 hxBar
  have hnn := nesterovBregman_nonneg hd hxBar (dualStepPoint_mem_of_exists hex0) hdiff
  rw [dualStepVal_def] at hge ⊢; linarith

/-- At `lam = 0`, `dualStepVal Q d g xBar 0 = 0` for `1`-strongly convex `d` differentiable at
`xBar ∈ Q`. -/
theorem dualStepVal_zero {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) {xBar : E}
    (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar) :
    dualStepVal Q d g xBar 0 = 0 :=
  dualStepVal_zero_of_convexOn g (strongConvexOn_zero.mp (hd.mono zero_le_one)) hxBar hdiff

/-- Nonnegativity `0 ≤ dualStepVal Q d g xBar lam` whenever `xBar ∈ Q` and a minimizer exists. -/
theorem dualStepVal_nonneg {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E} {lam : ℝ}
    (hxBar : xBar ∈ Q) (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    0 ≤ dualStepVal Q d g xBar lam := by
  simpa using dualStepVal_ge_of_exists hex hxBar

/-- Compact-domain nonnegativity `0 ≤ dualStepVal Q d g xBar lam` when `xBar ∈ Q`. -/
theorem dualStepVal_nonneg_of_isCompact {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) {xBar : E}
    (lam : ℝ) (hQ_comp : IsCompact Q) (hd_cont : ContinuousOn d Q) (hxBar : xBar ∈ Q) :
    0 ≤ dualStepVal Q d g xBar lam :=
  dualStepVal_nonneg hxBar (exists_isMinOn_dualStepObj g xBar lam hQ_comp ⟨xBar, hxBar⟩ hd_cont)

/-- Global quadratic upper bound `dualStepVal Q d g xBar lam ≤ (1 / 2) * lam ^ 2 * ‖g‖ ^ 2`. -/
theorem dualStepVal_le_half_sq_mul_norm_sq {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    dualStepVal Q d g xBar lam ≤ (1 / 2 : ℝ) * lam ^ 2 * ‖g‖ ^ 2 := by
  let T := dualStepPoint Q d g xBar lam
  have hbreg := nesterovBregman_ge_half_norm_sq hd hxBar (dualStepPoint_mem_of_exists hex) hdiff
  have hlin : lam * g (xBar - T) ≤ |lam| * (‖g‖ * ‖xBar - T‖) :=
    (le_abs_self _).trans <| (abs_mul lam _).trans_le <|
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ g.le_opNorm (xBar - T)) (abs_nonneg lam)
  rw [dualStepVal_def]
  change lam * g (xBar - T) - nesterovBregman d xBar T ≤ (1 / 2 : ℝ) * lam ^ 2 * ‖g‖ ^ 2
  nlinarith [sq_abs lam, sq_nonneg (‖xBar - T‖ - |lam| * ‖g‖)]

/-! ### First-order optimality condition and one-step Bregman recurrence -/

/-- **First-order optimality inequality** for `dualStepPoint` over `Q`. -/
theorem variational_dualStepPoint_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam : ℝ} (hd : ConvexOn ℝ Q d)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hdiff : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam)) {x : E} (hx : x ∈ Q) :
    0 ≤ (lam • g + fderiv ℝ d (dualStepPoint Q d g xBar lam) - fderiv ℝ d xBar)
      (x - dualStepPoint Q d g xBar lam) := by
  have hvi := (isMinOn_bregmanProxObj_iff_variational hd zero_le_one
    (dualStepPoint_mem_of_exists hex) hdiff.hasFDerivAt.hasFDerivWithinAt).mp
    (isMinOn_dualStepPoint_of_exists hex) x hx
  simp only [add_apply, sub_apply] at hvi ⊢; linarith

/-- Compact-domain first-order optimality inequality for `dualStepPoint`. -/
theorem variational_dualStepPoint {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : ConvexOn ℝ Q d) (hdiff : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam))
    {x : E} (hx : x ∈ Q) :
    0 ≤ (lam • g + fderiv ℝ d (dualStepPoint Q d g xBar lam) - fderiv ℝ d xBar)
      (x - dualStepPoint Q d g xBar lam) :=
  variational_dualStepPoint_of_exists hd
    (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont) hdiff hx

/-- **One-step Bregman recurrence** for `dualStepPoint`: for every `x ∈ Q`,
`β_d(dualStepPoint Q d g xBar lam, x) ≤
  β_d(xBar, x) - lam * g (xBar - x) + dualStepVal Q d g xBar lam`. -/
theorem nesterovBregman_dualStepPoint_le_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam : ℝ} (hd : ConvexOn ℝ Q d)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hdiff : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam)) {x : E} (hx : x ∈ Q) :
    nesterovBregman d (dualStepPoint Q d g xBar lam) x ≤
      nesterovBregman d xBar x - lam * g (xBar - x) + dualStepVal Q d g xBar lam := by
  have h3 := bregman_three_point_prox_le hd zero_le_one (dualStepPoint_mem_of_exists hex) hx
    (isMinOn_dualStepPoint_of_exists hex) hdiff
  simp only [smul_apply, smul_eq_mul, one_mul,
    ← nesterovBregman_eq_bregmanDivergence] at h3
  have hlin : g (dualStepPoint Q d g xBar lam - x) =
      g (xBar - x) - g (xBar - dualStepPoint Q d g xBar lam) := by
    rw [← map_sub]; congr 1; abel
  rw [dualStepVal_def]; rw [hlin] at h3; linarith

/-- Compact-domain one-step Bregman recurrence for `dualStepPoint`. -/
theorem nesterovBregman_dualStepPoint_le {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : ConvexOn ℝ Q d) (hdiff : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam))
    {x : E} (hx : x ∈ Q) :
    nesterovBregman d (dualStepPoint Q d g xBar lam) x ≤
      nesterovBregman d xBar x - lam * g (xBar - x) + dualStepVal Q d g xBar lam :=
  nesterovBregman_dualStepPoint_le_of_exists hd
    (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont) hdiff hx

/-! ### Supporting-hyperplane inequality, Lipschitz stability, convexity, and envelope derivative -/

/-- Supporting-hyperplane inequality for `dualStepVal` between any `lam` and `mu` admitting
minimizers. -/
theorem mul_apply_sub_dualStepPoint_le_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam mu : ℝ}
    (hex_lam : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hex_mu : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z) :
    (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) ≤
      dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam := by
  have hge := dualStepVal_ge_of_exists hex_mu (dualStepPoint_mem_of_exists hex_lam)
  rw [dualStepVal_def Q d g xBar lam]; linarith

/-- Compact-domain supporting-hyperplane inequality for `dualStepVal`. -/
theorem mul_apply_sub_dualStepPoint_le {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (lam mu : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) :
    (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) ≤
      dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam :=
  mul_apply_sub_dualStepPoint_le_of_exists
    (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)
    (exists_isMinOn_dualStepObj g xBar mu hQ_comp hQ_ne hd_cont)

/-- Lipschitz stability `‖dualStepPoint ... lam - dualStepPoint ... mu‖ ≤ |lam - mu| * ‖g‖`. -/
theorem norm_dualStepPoint_sub_le_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam mu : ℝ} (hd : StrongConvexOn Q 1 d)
    (hex_lam : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hex_mu : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z)
    (hdiff_lam : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam))
    (hdiff_mu : DifferentiableAt ℝ d (dualStepPoint Q d g xBar mu)) :
    ‖dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu‖ ≤ |lam - mu| * ‖g‖ := by
  have h := norm_sub_le_of_isMinOn_bregmanProxObj_two hd zero_lt_one zero_lt_one
    (dualStepPoint_mem_of_exists hex_lam) (dualStepPoint_mem_of_exists hex_mu)
    (isMinOn_dualStepPoint_of_exists hex_lam) (isMinOn_dualStepPoint_of_exists hex_mu)
    hdiff_lam hdiff_mu
  rw [← sub_smul, norm_smul, Real.norm_eq_abs] at h
  simpa only [sub_self, norm_zero, mul_zero, add_zero, mul_one, div_one] using h

/-- Compact-domain Lipschitz stability of `dualStepPoint` in `lam`. -/
theorem norm_dualStepPoint_sub_le {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (lam mu : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) :
    ‖dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu‖ ≤ |lam - mu| * ‖g‖ :=
  norm_dualStepPoint_sub_le_of_exists hd
    (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)
    (exists_isMinOn_dualStepObj g xBar mu hQ_comp hQ_ne hd_cont)
    (hdiff _ (dualStepPoint_mem g xBar lam hQ_comp hQ_ne hd_cont))
    (hdiff _ (dualStepPoint_mem g xBar mu hQ_comp hQ_ne hd_cont))

/-- Convexity of `dualStepVal Q d g xBar` on any convex `s : Set ℝ` where minimizers exist. -/
theorem convexOn_dualStepVal_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hex : ∀ lam ∈ s, ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    ConvexOn ℝ s (dualStepVal Q d g xBar) := by
  refine ⟨hs, fun lam₁ h₁ lam₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let lam := a * lam₁ + b * lam₂
  have hT_mem := dualStepPoint_mem_of_exists (hex lam (hs h₁ h₂ ha hb hab))
  have hmul₁ := mul_le_mul_of_nonneg_left (dualStepVal_ge_of_exists (hex lam₁ h₁) hT_mem) ha
  have hmul₂ := mul_le_mul_of_nonneg_left (dualStepVal_ge_of_exists (hex lam₂ h₂) hT_mem) hb
  have hval := dualStepVal_def Q d g xBar lam
  have hcomb : (a + b) * nesterovBregman d xBar (dualStepPoint Q d g xBar lam) =
      nesterovBregman d xBar (dualStepPoint Q d g xBar lam) := by rw [hab, one_mul]
  change dualStepVal Q d g xBar lam ≤
    a * dualStepVal Q d g xBar lam₁ + b * dualStepVal Q d g xBar lam₂
  nlinarith

/-- Global convexity of `dualStepVal Q d g xBar` on `Set.univ` for nonempty compact `Q`. -/
theorem convexOn_dualStepVal {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q) :
    ConvexOn ℝ Set.univ (dualStepVal Q d g xBar) :=
  convexOn_dualStepVal_of_exists convex_univ fun lam _ ↦
    exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont

private lemma abs_dualStepVal_taylor_le_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam mu : ℝ} (hd : StrongConvexOn Q 1 d)
    (hex_lam : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hex_mu : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z)
    (hdiff_lam : DifferentiableAt ℝ d (dualStepPoint Q d g xBar lam))
    (hdiff_mu : DifferentiableAt ℝ d (dualStepPoint Q d g xBar mu)) :
    |dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam -
        (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam)| ≤
      ‖g‖ ^ 2 * |mu - lam| ^ 2 := by
  have hlow := mul_apply_sub_dualStepPoint_le_of_exists hex_lam hex_mu
  have hupp := mul_apply_sub_dualStepPoint_le_of_exists hex_mu hex_lam
  have hg_diff : (mu - lam) * g (xBar - dualStepPoint Q d g xBar mu) -
      (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) =
      (mu - lam) * g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu) := by
    rw [← mul_sub, ← map_sub]; congr 2; abel
  have hrem_nn : 0 ≤ dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam -
      (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) := by linarith
  have hrem_le : dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam -
      (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) ≤
      (mu - lam) * g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu) := by linarith
  have hlip := norm_dualStepPoint_sub_le_of_exists hd hex_lam hex_mu hdiff_lam hdiff_mu
  have hg_le : |g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu)| ≤
      ‖g‖ ^ 2 * |mu - lam| := by
    calc
      |g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu)|
          ≤ ‖g‖ * ‖dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu‖ :=
        Real.norm_eq_abs _ ▸ g.le_opNorm _
      _ ≤ ‖g‖ * (|lam - mu| * ‖g‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg g)
      _ = ‖g‖ ^ 2 * |mu - lam| := by rw [abs_sub_comm]; ring
  rw [abs_of_nonneg hrem_nn]
  calc
    dualStepVal Q d g xBar mu - dualStepVal Q d g xBar lam -
        (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam)
        ≤ |(mu - lam) * g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu)| :=
      hrem_le.trans (le_abs_self _)
    _ = |mu - lam| * |g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu)| :=
      abs_mul _ _
    _ ≤ |mu - lam| * (‖g‖ ^ 2 * |mu - lam|) := mul_le_mul_of_nonneg_left hg_le (abs_nonneg _)
    _ = ‖g‖ ^ 2 * |mu - lam| ^ 2 := by ring

/-- **Envelope derivative within `s`** of `dualStepVal`: `HasDerivWithinAt` holds whenever
minimizers exist at `lam` and in `𝓝[s] lam`. -/
theorem hasDerivWithinAt_dualStepVal_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {s : Set ℝ} {lam : ℝ} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hex_lam : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hex : ∀ᶠ mu in 𝓝[s] lam, ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z) :
    HasDerivWithinAt (dualStepVal Q d g xBar)
      (g (xBar - dualStepPoint Q d g xBar lam)) s lam := by
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  let M : ℝ := ‖g‖ ^ 2 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hball : ∀ᶠ mu in 𝓝[s] lam, ‖mu - lam‖ < c / M :=
    nhdsWithin_le_nhds (Metric.eventually_nhds_iff.mpr
      ⟨c / M, div_pos hc hM, fun mu hmu ↦ by simpa [Real.dist_eq] using hmu⟩)
  filter_upwards [hex, hball] with mu hmu_ex hmu_dist
  simp only [smul_eq_mul, Real.norm_eq_abs] at hmu_dist ⊢
  have htay := abs_dualStepVal_taylor_le_of_exists hd hex_lam hmu_ex
    (hdiff _ (dualStepPoint_mem_of_exists hex_lam))
    (hdiff _ (dualStepPoint_mem_of_exists hmu_ex))
  have hle1 : ‖g‖ ^ 2 * |mu - lam| ^ 2 ≤ (M * |mu - lam|) * |mu - lam| := by
    dsimp only [M]; nlinarith [sq_nonneg |mu - lam|]
  have hle2 : M * |mu - lam| ≤ c :=
    (mul_div_cancel₀ c hM.ne' ▸ mul_lt_mul_of_pos_left hmu_dist hM).le
  exact htay.trans (hle1.trans (mul_le_mul_of_nonneg_right hle2 (abs_nonneg _)))

/-- **Envelope derivative** `HasDerivAt` of `dualStepVal` whenever minimizers exist in `𝓝 lam`. -/
theorem hasDerivAt_dualStepVal_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam : ℝ} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hex : ∀ᶠ mu in 𝓝 lam, ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z) :
    HasDerivAt (dualStepVal Q d g xBar) (g (xBar - dualStepPoint Q d g xBar lam)) lam := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_dualStepVal_of_exists hd hdiff hex.self_of_nhds
    (by simpa [nhdsWithin_univ] using hex)

/-- Compact-domain `HasDerivWithinAt` of `dualStepVal`. -/
theorem hasDerivWithinAt_dualStepVal {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (s : Set ℝ) (lam : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) :
    HasDerivWithinAt (dualStepVal Q d g xBar)
      (g (xBar - dualStepPoint Q d g xBar lam)) s lam :=
  hasDerivWithinAt_dualStepVal_of_exists hd hdiff
    (exists_isMinOn_dualStepObj g xBar lam hQ_comp hQ_ne hd_cont)
    (Filter.Eventually.of_forall fun mu ↦
      exists_isMinOn_dualStepObj g xBar mu hQ_comp hQ_ne hd_cont)

/-- Compact-domain `HasDerivAt` of `dualStepVal`. -/
theorem hasDerivAt_dualStepVal {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) :
    HasDerivAt (dualStepVal Q d g xBar) (g (xBar - dualStepPoint Q d g xBar lam)) lam :=
  hasDerivAt_dualStepVal_of_exists hd hdiff
    (Filter.Eventually.of_forall fun mu ↦
      exists_isMinOn_dualStepObj g xBar mu hQ_comp hQ_ne hd_cont)

/-- Continuity of `deriv (dualStepVal Q d g xBar)` on any `s : Set ℝ` where minimizers exist
locally. -/
theorem continuousOn_deriv_dualStepVal_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {s : Set ℝ} (hd : StrongConvexOn Q 1 d)
    (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z)
    (hex : ∀ lam ∈ s, ∀ᶠ mu in 𝓝 lam, ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z) :
    ContinuousOn (deriv (dualStepVal Q d g xBar)) s := by
  refine ContinuousOn.congr ?_ fun lam hlam ↦
    (hasDerivAt_dualStepVal_of_exists hd hdiff (hex lam hlam)).deriv
  intro lam hlam
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hbnd : ∀ᶠ mu in 𝓝[s] lam,
      ‖g (xBar - dualStepPoint Q d g xBar mu) - g (xBar - dualStepPoint Q d g xBar lam)‖ ≤
        ‖g‖ ^ 2 * |mu - lam| := by
    refine mem_nhdsWithin_of_mem_nhds ((hex lam hlam).mono fun mu hmu_ex ↦ ?_)
    have hex_lam := (hex lam hlam).self_of_nhds
    have hlip := norm_dualStepPoint_sub_le_of_exists hd hex_lam hmu_ex
      (hdiff _ (dualStepPoint_mem_of_exists hex_lam))
      (hdiff _ (dualStepPoint_mem_of_exists hmu_ex))
    have hsub : g (xBar - dualStepPoint Q d g xBar mu) -
        g (xBar - dualStepPoint Q d g xBar lam) =
        g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu) := by
      rw [← map_sub]; congr 1; abel
    rw [hsub]
    calc
      ‖g (dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu)‖
          ≤ ‖g‖ * ‖dualStepPoint Q d g xBar lam - dualStepPoint Q d g xBar mu‖ := g.le_opNorm _
      _ ≤ ‖g‖ * (|lam - mu| * ‖g‖) := mul_le_mul_of_nonneg_left hlip (norm_nonneg g)
      _ = ‖g‖ ^ 2 * |mu - lam| := by rw [abs_sub_comm]; ring
  have hlim : Tendsto (fun mu : ℝ ↦ ‖g‖ ^ 2 * |mu - lam|) (𝓝[s] lam) (𝓝 0) := by
    have hcont : Continuous (fun mu : ℝ ↦ ‖g‖ ^ 2 * |mu - lam|) := by fun_prop
    have h0 : ‖g‖ ^ 2 * |lam - lam| = 0 := by simp
    exact h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto lam)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbnd hlim

/-- Compact-domain continuity of `deriv (dualStepVal Q d g xBar)` on `s`. -/
theorem continuousOn_deriv_dualStepVal {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (s : Set ℝ) (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) :
    ContinuousOn (deriv (dualStepVal Q d g xBar)) s :=
  continuousOn_deriv_dualStepVal_of_exists hd hdiff fun _ _ ↦
    Filter.Eventually.of_forall fun mu ↦
      exists_isMinOn_dualStepObj g xBar mu hQ_comp hQ_ne hd_cont

/-- Continuity of `dualStepVal Q d g xBar` on `Set.Ici 0` whenever `d` is `1`-strongly convex on
`Q`, differentiable at `xBar ∈ Q`, and minimizers exist on `Set.Ici 0`. -/
theorem continuousOn_dualStepVal_Ici_of_exists {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ lam : ℝ, 0 ≤ lam → ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    ContinuousOn (dualStepVal Q d g xBar) (Set.Ici 0) := by
  refine (convexOn_dualStepVal_of_exists (convex_Ici 0) fun lam hlam ↦
    hex lam hlam).continuousOn_Ici ?_
  rw [ContinuousWithinAt, dualStepVal_zero g hd hxBar hdiff]
  have hlim : Tendsto (fun mu : ℝ ↦ (1 / 2 : ℝ) * mu ^ 2 * ‖g‖ ^ 2) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
    have hcont : Continuous (fun mu : ℝ ↦ (1 / 2 : ℝ) * mu ^ 2 * ‖g‖ ^ 2) := by fun_prop
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ici 0) (hcont.tendsto 0)
    rwa [show (1 / 2 : ℝ) * (0 : ℝ) ^ 2 * ‖g‖ ^ 2 = 0 by ring] at h
  exact squeeze_zero'
    (eventually_nhdsWithin_of_forall fun mu hmu ↦ dualStepVal_nonneg hxBar (hex mu hmu))
    (eventually_nhdsWithin_of_forall fun mu hmu ↦
      dualStepVal_le_half_sq_mul_norm_sq hd hxBar hdiff (hex mu hmu)) hlim

/-- Global continuity of `dualStepVal Q d g xBar` on nonempty compact `Q`. -/
theorem continuous_dualStepVal {Q : Set E} {d : E → ℝ} (g : StrongDual ℝ E) (xBar : E)
    (hQ_comp : IsCompact Q) (hQ_ne : Q.Nonempty) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ d z) :
    Continuous (dualStepVal Q d g xBar) :=
  continuous_iff_continuousAt.mpr fun lam ↦
    (hasDerivAt_dualStepVal g xBar lam hQ_comp hQ_ne hd_cont hd hdiff).continuousAt

/-! ### Indirect step-size equation consequences and solvability equivalence -/

/-- Strict positivity `0 < lam` of any nonnegative solution to `dualStepVal Q d g xBar lam = c`
with `0 < c`. -/
theorem pos_of_dualStepVal_eq_pos {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar)
    (hlam : 0 ≤ lam) (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) :
    0 < lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · rw [dualStepVal_zero g hd hxBar hdiff] at hval; linarith
  · exact hpos

/-- Non-stationarity `dualStepPoint Q d g xBar lam ≠ xBar` when `dualStepVal Q d g xBar lam = c`
with `0 < c`. -/
theorem dualStepPoint_ne_of_dualStepVal_eq_pos {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam c : ℝ} (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) :
    dualStepPoint Q d g xBar lam ≠ xBar := by
  intro heq
  rw [dualStepVal_def, heq, sub_self, map_zero, mul_zero, nesterovBregman_self, sub_zero] at hval
  linarith

/-- Strict directional descent `0 < g (xBar - dualStepPoint Q d g xBar lam)` at any nonnegative
solution of `dualStepVal Q d g xBar lam = c` with `0 < c`. -/
theorem apply_sub_dualStepPoint_pos {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hlam : 0 ≤ lam) (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) :
    0 < g (xBar - dualStepPoint Q d g xBar lam) := by
  have hlam_pos := pos_of_dualStepVal_eq_pos hd hxBar hdiff hlam hc hval
  have hbreg_nn : 0 ≤ nesterovBregman d xBar (dualStepPoint Q d g xBar lam) :=
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖xBar - dualStepPoint Q d g xBar lam‖ ^ 2).trans
      (nesterovBregman_ge_half_norm_sq hd hxBar (dualStepPoint_mem_of_exists hex) hdiff)
  rw [dualStepVal_def] at hval
  exact pos_of_mul_pos_right (by linarith : 0 < lam * g (xBar - dualStepPoint Q d g xBar lam))
    hlam_pos.le

/-- Universal primal displacement bound
`(1 / 2) * ‖xBar - dualStepPoint Q d g xBar lam‖ ^ 2 ≤ dualStepVal Q d g xBar lam` for any
`1`-strongly convex `d` on `Q` with `xBar ∈ Q` whenever a minimizer exists. -/
theorem half_norm_sub_dualStepPoint_sq_le_dualStepVal {Q : Set E} {d : E → ℝ}
    {g : StrongDual ℝ E} {xBar : E} {lam : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z) :
    (1 / 2 : ℝ) * ‖xBar - dualStepPoint Q d g xBar lam‖ ^ 2 ≤
      dualStepVal Q d g xBar lam := by
  let F := bregmanProxObj d (lam • g) 1 xBar
  let T := dualStepPoint Q d g xBar lam
  have hT_mem : T ∈ Q := dualStepPoint_mem_of_exists hex
  have hmin : IsMinOn F Q T := isMinOn_dualStepPoint_of_exists hex
  have hsc : StrongConvexOn Q 1 F := by
    simpa only [one_mul] using strongConvexOn_bregmanProxObj (lam • g) xBar hd zero_le_one
  have hdiff_eq : dualStepVal Q d g xBar lam = F xBar - F T := by
    rw [dualStepVal_def, dualObj_eq_sub_bregmanProxObj]; simp [F, T]
  rw [hdiff_eq]
  let A : ℝ := (1 / 2 : ℝ) * ‖xBar - T‖ ^ 2
  let B : ℝ := F xBar - F T
  change A ≤ B
  have hB_nn : 0 ≤ B := sub_nonneg.mpr (hmin hxBar)
  by_contra! hlt
  have hA_pos : 0 < A := hB_nn.trans_lt hlt
  let t : ℝ := min (1 / 2) ((A - B) / (2 * A))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  have hsum : (1 - t) + t = 1 := by ring
  have hF_le : F T ≤ F ((1 - t) • T + t • xBar) := hmin (hsc.1 hT_mem hxBar h1t_nn ht_pos.le hsum)
  have hsc_ineq := hsc.2 hT_mem hxBar h1t_nn ht_pos.le hsum
  simp only [smul_eq_mul, norm_sub_rev T xBar] at hsc_ineq
  have h1tA_le : (1 - t) * A ≤ B :=
    le_of_mul_le_mul_left (by dsimp only [A, B]; nlinarith : t * ((1 - t) * A) ≤ t * B) ht_pos
  have htA_le : t * A ≤ (A - B) / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((A - B) / (2 * A))) hA_pos.le
    have hA0 : A ≠ 0 := hA_pos.ne'
    have hrhs : (A - B) / (2 * A) * A = (A - B) / 2 := by field_simp
    rwa [hrhs] at this
  linarith

/-- Primal displacement bound `(1 / 2) * ‖xBar - dualStepPoint Q d g xBar lam‖ ^ 2 ≤ c` when
`dualStepVal Q d g xBar lam = c`. -/
theorem half_norm_sub_dualStepPoint_sq_le {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hval : dualStepVal Q d g xBar lam = c) :
    (1 / 2 : ℝ) * ‖xBar - dualStepPoint Q d g xBar lam‖ ^ 2 ≤ c :=
  hval ▸ half_norm_sub_dualStepPoint_sq_le_dualStepVal hd hxBar hex

/-- Primal step-length bound `‖xBar - dualStepPoint Q d g xBar lam‖ ≤ h` when
`dualStepVal Q d g xBar lam = (1 / 2) * h ^ 2` (`0 ≤ h`). -/
theorem norm_sub_dualStepPoint_le_of_eq_half_sq {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam h : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hh : 0 ≤ h) (hval : dualStepVal Q d g xBar lam = (1 / 2 : ℝ) * h ^ 2) :
    ‖xBar - dualStepPoint Q d g xBar lam‖ ≤ h := by
  have hsq_half := half_norm_sub_dualStepPoint_sq_le hd hxBar hex hval
  exact (abs_le_of_sq_le_sq' (by linarith) hh).2

/-- Directional inner-product lower bound
`√(2 * c) * ‖xBar - dualStepPoint Q d g xBar lam‖ ≤
  lam * g (xBar - dualStepPoint Q d g xBar lam)` when `dualStepVal Q d g xBar lam = c`
(`0 ≤ c`). -/
theorem sqrt_two_mul_mul_norm_le_mul_apply {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hc : 0 ≤ c) (hval : dualStepVal Q d g xBar lam = c) :
    Real.sqrt (2 * c) * ‖xBar - dualStepPoint Q d g xBar lam‖ ≤
      lam * g (xBar - dualStepPoint Q d g xBar lam) := by
  have hbreg := nesterovBregman_ge_half_norm_sq hd hxBar (dualStepPoint_mem_of_exists hex) hdiff
  rw [dualStepVal_def] at hval
  have hsq_rt : Real.sqrt (2 * c) ^ 2 = 2 * c := Real.sq_sqrt (mul_nonneg zero_le_two hc)
  nlinarith [sq_nonneg (‖xBar - dualStepPoint Q d g xBar lam‖ - Real.sqrt (2 * c))]

/-- Dual-norm lower bound `√(2 * c) ≤ lam * ‖g‖` when `0 ≤ lam` and
`dualStepVal Q d g xBar lam = c`. -/
theorem sqrt_two_mul_le_mul_norm {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hlam : 0 ≤ lam) (hval : dualStepVal Q d g xBar lam = c) :
    Real.sqrt (2 * c) ≤ lam * ‖g‖ := by
  have hupp := dualStepVal_le_half_sq_mul_norm_sq hd hxBar hdiff hex
  rw [hval] at hupp
  calc
    Real.sqrt (2 * c) ≤ Real.sqrt ((lam * ‖g‖) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = lam * ‖g‖ := Real.sqrt_sq (mul_nonneg hlam (norm_nonneg g))

/-- Dual-norm step lower bound `h ≤ lam * ‖g‖` when `0 ≤ lam`, `0 ≤ h`, and
`dualStepVal Q d g xBar lam = (1 / 2) * h ^ 2`. -/
theorem le_mul_norm_of_dualStepVal_eq_half_sq {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam h : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hlam : 0 ≤ lam) (hh : 0 ≤ h)
    (hval : dualStepVal Q d g xBar lam = (1 / 2 : ℝ) * h ^ 2) :
    h ≤ lam * ‖g‖ := by
  have hrt := sqrt_two_mul_le_mul_norm hd hxBar hdiff hex hlam hval
  have heq : Real.sqrt (2 * ((1 / 2 : ℝ) * h ^ 2)) = h := by
    rw [show 2 * ((1 / 2 : ℝ) * h ^ 2) = h ^ 2 by ring, Real.sqrt_sq hh]
  rwa [heq] at hrt

/-- Sublevel equivalence `dualStepVal Q d g xBar mu ≤ c ↔ mu ≤ lam` for `0 ≤ mu` when
`dualStepVal Q d g xBar lam = c` (`0 < c`, `0 ≤ lam`). -/
theorem dualStepVal_le_iff_le {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam mu c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex_lam : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hex_mu : ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z)
    (hlam : 0 ≤ lam) (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) (hmu : 0 ≤ mu) :
    dualStepVal Q d g xBar mu ≤ c ↔ mu ≤ lam := by
  constructor
  · intro hle
    have hsup := mul_apply_sub_dualStepPoint_le_of_exists hex_lam hex_mu
    have hg_pos := apply_sub_dualStepPoint_pos hd hxBar hdiff hex_lam hlam hc hval
    rw [hval] at hsup
    have hmul_np : (mu - lam) * g (xBar - dualStepPoint Q d g xBar lam) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_left hmul_np hg_pos]
  · intro hle
    have hlam_pos := pos_of_dualStepVal_eq_pos hd hxBar hdiff hlam hc hval
    let T_mu := dualStepPoint Q d g xBar mu
    have hT_mu : T_mu ∈ Q := dualStepPoint_mem_of_exists hex_mu
    have hbreg_nn : 0 ≤ nesterovBregman d xBar T_mu :=
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖xBar - T_mu‖ ^ 2).trans
        (nesterovBregman_ge_half_norm_sq hd hxBar hT_mu hdiff)
    have hge_lam := hval ▸ dualStepVal_ge_of_exists hex_lam hT_mu
    let t : ℝ := mu / lam
    have ht0 : 0 ≤ t := div_nonneg hmu hlam_pos.le
    have ht1 : t ≤ 1 := (div_le_one hlam_pos).mpr hle
    have hmu_eq : t * lam = mu := div_mul_cancel₀ mu hlam_pos.ne'
    have h1 : (1 - t) * (-nesterovBregman d xBar T_mu) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (neg_nonpos.mpr hbreg_nn)
    have h2 : t * (lam * g (xBar - T_mu) - nesterovBregman d xBar T_mu) ≤ t * c :=
      mul_le_mul_of_nonneg_left hge_lam ht0
    have hident : (1 - t) * (-nesterovBregman d xBar T_mu) +
        t * (lam * g (xBar - T_mu) - nesterovBregman d xBar T_mu) =
        dualStepVal Q d g xBar mu := by
      rw [dualStepVal_def]; change _ = mu * g (xBar - T_mu) - nesterovBregman d xBar T_mu
      rw [← hmu_eq]; ring
    nlinarith

/-- Variational maximal-interval characterization: `lam` is the greatest element of
`{mu : ℝ | 0 ≤ mu ∧ dualStepVal Q d g xBar mu ≤ c}`. -/
theorem isGreatest_dualStepVal_le {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {lam c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q)
    (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ mu : ℝ, 0 ≤ mu → ∃ z ∈ Q, IsMinOn (bregmanProxObj d (mu • g) 1 xBar) Q z)
    (hlam : 0 ≤ lam) (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) :
    IsGreatest {mu : ℝ | 0 ≤ mu ∧ dualStepVal Q d g xBar mu ≤ c} lam :=
  ⟨⟨hlam, hval.le⟩, fun mu ⟨hmu, hle⟩ ↦
    (dualStepVal_le_iff_le hd hxBar hdiff (hex lam hlam) (hex mu hmu) hlam hc hval hmu).mp hle⟩

/-- Compact-domain variational maximal-interval characterization for `dualStepVal`. -/
theorem isGreatest_dualStepVal_le_of_isCompact {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {lam c : ℝ} (hQ_comp : IsCompact Q) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar)
    (hlam : 0 ≤ lam) (hc : 0 < c) (hval : dualStepVal Q d g xBar lam = c) :
    IsGreatest {mu : ℝ | 0 ≤ mu ∧ dualStepVal Q d g xBar mu ≤ c} lam :=
  isGreatest_dualStepVal_le hd hxBar hdiff
    (fun mu _ ↦ exists_isMinOn_dualStepObj g xBar mu hQ_comp ⟨xBar, hxBar⟩ hd_cont)
    hlam hc hval

/-- **Exact solvability equivalence** for `dualStepVal Q d g xBar lam = c` (`0 < c`): a unique
nonnegative solution exists if and only if `∃ z ∈ Q, 0 < g (xBar - z)`. -/
theorem existsUnique_dualStepVal_eq_iff {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E} {xBar : E}
    {c : ℝ} (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar)
    (hex : ∀ lam : ℝ, 0 ≤ lam → ∃ z ∈ Q, IsMinOn (bregmanProxObj d (lam • g) 1 xBar) Q z)
    (hc : 0 < c) :
    (∃! lam : ℝ, 0 ≤ lam ∧ dualStepVal Q d g xBar lam = c) ↔ ∃ z ∈ Q, 0 < g (xBar - z) := by
  constructor
  · rintro ⟨lam, ⟨hlam, hval⟩, -⟩
    exact ⟨dualStepPoint Q d g xBar lam, dualStepPoint_mem_of_exists (hex lam hlam),
      apply_sub_dualStepPoint_pos hd hxBar hdiff (hex lam hlam) hlam hc hval⟩
  · rintro ⟨z, hz, hgz⟩
    let M : ℝ := max 0 ((c + nesterovBregman d xBar z) / g (xBar - z))
    have hM0 : 0 ≤ M := le_max_left _ _
    have hM_ge : (c + nesterovBregman d xBar z) / g (xBar - z) ≤ M := le_max_right _ _
    have hφM : c ≤ dualStepVal Q d g xBar M := by
      have hge := dualStepVal_ge_of_exists (hex M hM0) hz
      have hmul := mul_le_mul_of_nonneg_right hM_ge hgz.le
      rw [div_mul_cancel₀ _ hgz.ne'] at hmul; linarith
    have hcont : ContinuousOn (dualStepVal Q d g xBar) (Set.Icc 0 M) :=
      (continuousOn_dualStepVal_Ici_of_exists hd hxBar hdiff hex).mono Icc_subset_Ici_self
    have hc_mem : c ∈ Set.Icc (dualStepVal Q d g xBar 0) (dualStepVal Q d g xBar M) := by
      rw [dualStepVal_zero g hd hxBar hdiff]; exact ⟨hc.le, hφM⟩
    obtain ⟨lam, hlam_Icc, hval⟩ := intermediate_value_Icc hM0 hcont hc_mem
    refine ⟨lam, ⟨hlam_Icc.1, hval⟩, fun mu ⟨hmu, hval_mu⟩ ↦ le_antisymm ?_ ?_⟩
    · exact (dualStepVal_le_iff_le hd hxBar hdiff (hex lam hlam_Icc.1) (hex mu hmu)
        hlam_Icc.1 hc hval hmu).mp hval_mu.le
    · exact (dualStepVal_le_iff_le hd hxBar hdiff (hex mu hmu) (hex lam hlam_Icc.1)
        hmu hc hval_mu hlam_Icc.1).mp hval.le

/-- Compact-domain exact solvability equivalence for `dualStepVal Q d g xBar lam = c`
(`0 < c`). -/
theorem existsUnique_dualStepVal_eq_iff_of_isCompact {Q : Set E} {d : E → ℝ} {g : StrongDual ℝ E}
    {xBar : E} {c : ℝ} (hQ_comp : IsCompact Q) (hd_cont : ContinuousOn d Q)
    (hd : StrongConvexOn Q 1 d) (hxBar : xBar ∈ Q) (hdiff : DifferentiableAt ℝ d xBar)
    (hc : 0 < c) :
    (∃! lam : ℝ, 0 ≤ lam ∧ dualStepVal Q d g xBar lam = c) ↔ ∃ z ∈ Q, 0 < g (xBar - z) :=
  existsUnique_dualStepVal_eq_iff hd hxBar hdiff
    (fun lam _ ↦ exists_isMinOn_dualStepObj g xBar lam hQ_comp ⟨xBar, hxBar⟩ hd_cont) hc

/-! ### Unconstrained `B`-Euclidean proximal step and indirect step-size formula -/

private lemma bregmanProxObj_quadProx_eq_shift (B : SelfAdjointPosDefOp E) (g : StrongDual ℝ E)
    (xBar : E) (lam : ℝ) (x : E) :
    bregmanProxObj B.quadProx (lam • g) 1 xBar x =
      bregmanProxObj B.quadProx (lam • g) 1 xBar (xBar - lam • B.equiv.symm g) +
        (1 / 2 : ℝ) * B.norm (x - (xBar - lam • B.equiv.symm g)) ^ 2 := by
  let u := B.equiv.symm g
  have hbu : B.equiv u = g := B.equiv.apply_symm_apply g
  have hobj : ∀ z : E, bregmanProxObj B.quadProx (lam • g) 1 xBar z =
      lam * g z + (1 / 2 : ℝ) * B.norm (xBar - z) ^ 2 := fun z ↦ by
    rw [bregmanProxObj_def, smul_apply, smul_eq_mul, one_mul,
      ← nesterovBregman_eq_bregmanDivergence, B.nesterovBregman_quadProx]
  rw [hobj x, hobj (xBar - lam • u), show xBar - (xBar - lam • u) = lam • u by abel,
    show x - (xBar - lam • u) = (x - xBar) + lam • u by abel, B.norm_add_sq,
    B.norm_sub_rev x xBar, B.norm_smul, mul_pow, sq_abs]
  have hcross : B.equiv (x - xBar) (lam • u) = lam * (g x - g xBar) := by
    rw [B.symm_apply, map_smul, smul_apply, smul_eq_mul, hbu, map_sub]
  rw [hcross, map_sub, map_smul, smul_eq_mul, B.norm_sq u, hbu]
  ring

/-- Global optimality on `Set.univ` of `xBar - lam • B.equiv.symm g` for
`bregmanProxObj B.quadProx (lam • g) 1 xBar`. -/
theorem isMinOn_bregmanProxObj_quadProx_univ (B : SelfAdjointPosDefOp E) (g : StrongDual ℝ E)
    (xBar : E) (lam : ℝ) :
    IsMinOn (bregmanProxObj B.quadProx (lam • g) 1 xBar) Set.univ
      (xBar - lam • B.equiv.symm g) := fun x _ ↦ by
  change bregmanProxObj B.quadProx (lam • g) 1 xBar (xBar - lam • B.equiv.symm g) ≤
    bregmanProxObj B.quadProx (lam • g) 1 xBar x
  rw [bregmanProxObj_quadProx_eq_shift B g xBar lam x]
  linarith [sq_nonneg (B.norm (x - (xBar - lam • B.equiv.symm g)))]

/-- Closed-form unconstrained `B`-Euclidean proximal step
`dualStepPoint Set.univ B.quadProx g xBar lam = xBar - lam • B.equiv.symm g`. -/
@[simp, grind =]
theorem dualStepPoint_univ_quadProx (B : SelfAdjointPosDefOp E) (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) :
    dualStepPoint Set.univ B.quadProx g xBar lam = xBar - lam • B.equiv.symm g := by
  let xStar := xBar - lam • B.equiv.symm g
  have hex : ∃ z ∈ (Set.univ : Set E),
      IsMinOn (bregmanProxObj B.quadProx (lam • g) 1 xBar) Set.univ z :=
    ⟨xStar, mem_univ xStar, isMinOn_bregmanProxObj_quadProx_univ B g xBar lam⟩
  have hle : bregmanProxObj B.quadProx (lam • g) 1 xBar
      (dualStepPoint Set.univ B.quadProx g xBar lam) ≤
      bregmanProxObj B.quadProx (lam • g) 1 xBar xStar :=
    isMinOn_dualStepPoint_of_exists hex (mem_univ xStar)
  rw [bregmanProxObj_quadProx_eq_shift B g xBar lam
    (dualStepPoint Set.univ B.quadProx g xBar lam)] at hle
  have hsq : B.norm (dualStepPoint Set.univ B.quadProx g xBar lam - xStar) ^ 2 = 0 :=
    le_antisymm (by dsimp only [xStar] at hle ⊢; linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (B.norm_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq))

/-- Closed-form unconstrained `B`-Euclidean dual step objective value
`dualStepVal Set.univ B.quadProx g xBar lam = (lam ^ 2 / 2) * B.dualNorm g ^ 2`. -/
@[simp, grind =]
theorem dualStepVal_univ_quadProx (B : SelfAdjointPosDefOp E) (g : StrongDual ℝ E) (xBar : E)
    (lam : ℝ) :
    dualStepVal Set.univ B.quadProx g xBar lam = (lam ^ 2 / 2) * B.dualNorm g ^ 2 := by
  rw [dualStepVal_def, dualStepPoint_univ_quadProx, B.nesterovBregman_quadProx,
    show xBar - (xBar - lam • B.equiv.symm g) = lam • B.equiv.symm g by abel,
    map_smul, smul_eq_mul, B.norm_smul, B.norm_equiv_symm, mul_pow, sq_abs, ← B.dualNorm_sq]
  ring

/-- Unconstrained `B`-Euclidean indirect step-size equation solution: for `g ≠ 0`, `0 ≤ h`, and
`0 ≤ lam`, `dualStepVal Set.univ B.quadProx g xBar lam = (1 / 2) * h ^ 2` iff
`lam = h / B.dualNorm g`. -/
theorem dualStepVal_univ_quadProx_eq_half_sq_iff (B : SelfAdjointPosDefOp E) {g : StrongDual ℝ E}
    (xBar : E) {lam h : ℝ} (hg : g ≠ 0) (hh : 0 ≤ h) (hlam : 0 ≤ lam) :
    dualStepVal Set.univ B.quadProx g xBar lam = (1 / 2 : ℝ) * h ^ 2 ↔
      lam = h / B.dualNorm g := by
  have hg_pos : 0 < B.dualNorm g := B.dualNorm_pos_iff.mpr hg
  rw [dualStepVal_univ_quadProx]
  constructor
  · intro heq
    have hsq : (lam * B.dualNorm g) ^ 2 = h ^ 2 := by linear_combination 2 * heq
    exact (eq_div_iff hg_pos.ne').mpr ((sq_eq_sq₀ (mul_nonneg hlam hg_pos.le) hh).mp hsq)
  · rintro rfl
    have hg0 : B.dualNorm g ≠ 0 := hg_pos.ne'
    field_simp

/-- Closed-form normalized `B`-Euclidean subgradient update at step size
`lam = h / B.dualNorm g`. -/
theorem dualStepPoint_univ_quadProx_div_dualNorm (B : SelfAdjointPosDefOp E) (g : StrongDual ℝ E)
    (xBar : E) (h : ℝ) :
    dualStepPoint Set.univ B.quadProx g xBar (h / B.dualNorm g) =
      xBar - (h / B.dualNorm g) • B.equiv.symm g :=
  dualStepPoint_univ_quadProx B g xBar (h / B.dualNorm g)

end DualStep

end Papers.arxiv_2311_13838
