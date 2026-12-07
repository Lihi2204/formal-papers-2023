module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h,
"Instabilities of explicit finite difference schemes with ghost points on the diffusion equation",
arXiv:2308.04629 (v2), https://arxiv.org/abs/2308.04629v2. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2308_04629.BlackScholesModel

/-!
# Explicit Euler Ghost-Point Elimination and Matrix $\ell^\infty$-Stability

This module formalizes the ghost-point elimination and operator $\ell^\infty$-norm stability
characterizations of Section 2 (`explicit_ghost.tex`, lines 105–145) of Fabien Le Floc'h,
*"Instabilities of explicit finite difference schemes with ghost points on the diffusion equation"*,
`arXiv:2308.04629v2`.

Starting from the uniform spatial grid `uniformGridNode` and explicit Euler tridiagonal stencil
coefficients `explicitSubDiag`, `explicitDiag`, and `explicitSuperDiag` developed in
`Papers.arxiv_2308_04629.BlackScholesModel`, this module constructs the ghost-point boundary
interpolation, the bypassed sub-barrier update, the modified $(M + 1) \times (M + 1)$ increment
matrix $\tilde{A}$, its operator $\ell^\infty$-norm stability characterizations, interior row
$\ell^1$ bounds (Equations (6)–(7)), and the zero-rate ghost-point time-step threshold
`ghostZeroRateThreshold` (Equation (8)). Asymptotic $\epsilon$ vs. $\epsilon^2$ scaling,
midpoint coincidence, spectral blow-up, and Section 3 numerical threshold verifications are
developed in `Papers.arxiv_2308_04629.GhostPointAsymptotics`.

## Main declarations

* **Ghost-point linear interpolation and bypass elimination (`explicit_ghost.tex`, lines 105–115)**:
  `ghostSourceWeight`, `ghostPenaltyRatio`, `ghostPointValue`, `ghostLinearInterp_at_barrier`,
  `bypassedDiagCoeff`, `bypassedSourceTerm`, `bypassedSubBarrierStep`,
  `explicitTridiagStep_ghost_eq_bypassedSubBarrierStep`, `bypassedSubBarrierStep_on_grid`.
* **Modified $(M + 1) \times (M + 1)$ increment matrix $\tilde{A}$ and operator
  $\ell^\infty$-norm**:
  `explicitBaseMatrix`, `ghostModifiedMatrixPrintedRowU`,
  `two_le_linfty_opNorm_one_add_printedRowU`, `ghostModifiedMatrix`, `ghostAffineSourceVec`,
  `one_add_ghostModifiedMatrix_mulVec_add_source`, `linfty_opNorm_le_iff_row_sum_le`,
  `pow_one_add_ghostModifiedMatrix_mulVec_norm_le`.
* **Interior row $\ell^1$ bounds and Equation (6) / Equation (7) reduction (`lines 120–131`)**:
  `interiorRowL1`, `interiorRowL1_eq_branches`, `interiorRowL1_le_one_iff`,
  `interiorRowL1_le_one_of_eq7`, `interiorRowL1_zero_rate_le_one_iff`,
  `exists_interiorRowL1_le_one_not_eq7`.
* **Sub-barrier ghost-point row stability and Equation (8) threshold (`lines 131–145`)**:
  `ghostRowL1`, `ghostRowL1_on_grid_le_interiorRowL1`, `ghostRowL1_on_grid_le_one_of_eq7`,
  `one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff`, `ghostRowL1_le_one_iff_branches`,
  `ghostRowL1_le_one_iff_expanded`, `ghostZeroRateThreshold`, `ghostZeroRateThreshold_pos`.

## Source correspondence

* Section 2, Equation `\label{eqn:ghost}` and bypassed update (`explicit_ghost.tex`, lines 105–115):
  `ghostPointValue`, `ghostLinearInterp_at_barrier`,
  `explicitTridiagStep_ghost_eq_bypassedSubBarrierStep`.
* Section 2, $\tilde{A}$ definition and $\lVert I + \tilde{A}\rVert_\infty \le 1$
  (`explicit_ghost.tex`, lines 116–118): `ghostModifiedMatrix`, `ghostModifiedMatrixPrintedRowU`,
  `two_le_linfty_opNorm_one_add_printedRowU`,
  `one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff`,
  `pow_one_add_ghostModifiedMatrix_mulVec_norm_le`.
* Section 2, Equations `\label{eqn:explicit_step_stab_condition2}` and
  `\label{eqn:explicit_step_stab_condition}` (`explicit_ghost.tex`, lines 120–131):
  `interiorRowL1_eq_branches`, `interiorRowL1_le_one_iff`, `interiorRowL1_le_one_of_eq7`,
  `exists_interiorRowL1_le_one_not_eq7`, `ghostRowL1_on_grid_le_interiorRowL1`.
* Section 2, ghost-point stability branches and Equation `\label{eqn:explicit_step_rates0}`
  (`explicit_ghost.tex`, lines 132–145): `ghostRowL1_le_one_iff_branches`,
  `ghostRowL1_le_one_iff_expanded`, `ghostZeroRateThreshold`, `ghostZeroRateThreshold_pos`.

## Formalization Notes

See `README.md#formalization-notes` for two statement discrepancies in Section 2 of
`arXiv:2308.04629v2` verified in this module:
1. Row $u$ of $\tilde{A}$ (`explicit_ghost.tex`, line 116) is printed with $\tilde{A}_{u, u} = 1$,
   giving $(I + \tilde{A})_{u, u} = 2$ and $\lVert I + \tilde{A}\rVert_\infty \ge 2 > 1$
   (`two_le_linfty_opNorm_one_add_printedRowU`); setting $\tilde{A}_{i, j} = 0$ on frozen rows
   $i \ge u$ (`ghostModifiedMatrix`, so $(I + \tilde{A})_{i, j} = \delta_{i, j}$ for $i \ge u$)
   yields the exact row-sum characterization of $\lVert I + \tilde{A}\rVert_\infty \le 1$.
2. Under $r_k \ge 0$ (`explicit_ghost.tex`, lines 121–125), Equation
   `\label{eqn:explicit_step_stab_condition2}` reduces to the sharper condition
   $\delta t (r_k + 2 \sigma_k^2 S_i^2 / \delta S^2) \le 2$ (`interiorRowL1_le_one_iff`), whereas
   Equation `\label{eqn:explicit_step_stab_condition}` drops the $1 + A_{i, i} < 0$ branch and
   retains only the sufficient non-negativity condition
   $\delta t (r_k + \sigma_k^2 S_i^2 / \delta S^2) \le 1$ (`interiorRowL1_le_one_of_eq7`,
   `exists_interiorRowL1_le_one_not_eq7`); at $r_k = 0$ the two inequalities coincide at
   $\delta t \, \sigma_k^2 S_i^2 / \delta S^2 \le 1$.
-/

public section

open Filter Matrix Real Set
open scoped Topology Matrix.Norms.Operator

namespace Papers.arxiv_2308_04629

/-! ### 1. Ghost-Point Linear Interpolation and Bypassed Sub-Barrier Update -/

/-- Source weight $\frac{\delta S}{L^+ - S_{u - 1}}$ multiplying the unit Dirichlet boundary value
$1$ in the linear ghost-point formula. -/
noncomputable def ghostSourceWeight (dS SuPrev LPlus : ℝ) : ℝ :=
  dS / (LPlus - SuPrev)

/-- Unfolding identity for `ghostSourceWeight`. -/
theorem ghostSourceWeight_def (dS SuPrev LPlus : ℝ) :
    ghostSourceWeight dS SuPrev LPlus = dS / (LPlus - SuPrev) :=
  (rfl)

/-- Penalty ratio $\frac{S_u - L^+}{L^+ - S_{u - 1}}$ multiplying $V_{u - 1}$ in the linear
ghost-point formula. -/
noncomputable def ghostPenaltyRatio (SuPrev Su LPlus : ℝ) : ℝ :=
  (Su - LPlus) / (LPlus - SuPrev)

/-- Unfolding identity for `ghostPenaltyRatio`. -/
theorem ghostPenaltyRatio_def (SuPrev Su LPlus : ℝ) :
    ghostPenaltyRatio SuPrev Su LPlus = (Su - LPlus) / (LPlus - SuPrev) :=
  (rfl)

@[simp, grind =]
theorem ghostPenaltyRatio_on_grid (SuPrev LPlus : ℝ) :
    ghostPenaltyRatio SuPrev LPlus LPlus = 0 := by
  simp [ghostPenaltyRatio_def]

/-- Non-negativity of `ghostPenaltyRatio` whenever $S_{u - 1} < L^+ \le S_u$. -/
theorem ghostPenaltyRatio_nonneg {SuPrev Su LPlus : ℝ}
    (hgt : SuPrev < LPlus) (hle : LPlus ≤ Su) :
    0 ≤ ghostPenaltyRatio SuPrev Su LPlus :=
  div_nonneg (sub_nonneg.mpr hle) (sub_pos.mpr hgt).le

/-- Strict positivity of `ghostSourceWeight` whenever $\delta S > 0$ and $S_{u - 1} < L^+$. -/
theorem ghostSourceWeight_pos {dS SuPrev LPlus : ℝ} (hdS : 0 < dS) (hgt : SuPrev < LPlus) :
    0 < ghostSourceWeight dS SuPrev LPlus :=
  div_pos hdS (sub_pos.mpr hgt)

/-- On consecutive grid nodes $S_u = S_{u - 1} + \delta S$ with $S_{u - 1} \ne L^+$,
`ghostSourceWeight dS SuPrev LPlus - ghostPenaltyRatio SuPrev (SuPrev + dS) LPlus = 1`. -/
theorem ghostSourceWeight_sub_ghostPenaltyRatio {dS SuPrev LPlus : ℝ}
    (hne : LPlus - SuPrev ≠ 0) :
    ghostSourceWeight dS SuPrev LPlus - ghostPenaltyRatio SuPrev (SuPrev + dS) LPlus = 1 := by
  rw [ghostSourceWeight_def, ghostPenaltyRatio_def]
  field_simp
  ring

/-- Fictitious ghost-point value:
$$V_u = \frac{\delta S}{L^+ - S_{u - 1}} \cdot 1 - \frac{S_u - L^+}{L^+ - S_{u - 1}} V_{u - 1}.$$ -/
noncomputable def ghostPointValue (dS SuPrev Su LPlus VuPrev : ℝ) : ℝ :=
  ghostSourceWeight dS SuPrev LPlus * 1 - ghostPenaltyRatio SuPrev Su LPlus * VuPrev

/-- Unfolding identity for `ghostPointValue`. -/
theorem ghostPointValue_def (dS SuPrev Su LPlus VuPrev : ℝ) :
    ghostPointValue dS SuPrev Su LPlus VuPrev =
      ghostSourceWeight dS SuPrev LPlus * 1 - ghostPenaltyRatio SuPrev Su LPlus * VuPrev :=
  (rfl)

/-- On-grid specialization: when $S_u = L^+$ and $S_{u - 1} + \delta S = L^+$ with $\delta S \ne 0$,
`ghostPointValue` evaluates identically to the Dirichlet value $1$. -/
theorem ghostPointValue_on_grid {dS SuPrev LPlus : ℝ}
    (hstep : SuPrev + dS = LPlus) (hdS : dS ≠ 0) (VuPrev : ℝ) :
    ghostPointValue dS SuPrev LPlus LPlus VuPrev = 1 := by
  have hsub : LPlus - SuPrev = dS := by linarith
  rw [ghostPointValue_def, ghostSourceWeight_def, ghostPenaltyRatio_on_grid, hsub, div_self hdS]
  ring

/-- **Exact linear-interpolation characterization of Equation `\label{eqn:ghost}`.** On consecutive
nodes $S_u = S_{u - 1} + \delta S$ ($\delta S \ne 0$, $L^+ \ne S_{u - 1}$), the unique affine
interpolant through $(S_{u - 1}, V_{u - 1})$ and $(S_u, V_u)$ evaluates to $1$ at $L^+$ if and only
if $V_u = \mathrm{ghostPointValue}(\delta S, S_{u - 1}, S_u, L^+, V_{u - 1})$. -/
theorem ghostLinearInterp_at_barrier {dS SuPrev LPlus : ℝ}
    (hdS : dS ≠ 0) (hne : LPlus ≠ SuPrev) (VuPrev Vu : ℝ) :
    ((SuPrev + dS - LPlus) / dS) * VuPrev + ((LPlus - SuPrev) / dS) * Vu = 1 ↔
      Vu = ghostPointValue dS SuPrev (SuPrev + dS) LPlus VuPrev := by
  have hsub_ne : LPlus - SuPrev ≠ 0 := sub_ne_zero.mpr hne
  rw [ghostPointValue_def, ghostSourceWeight_def, ghostPenaltyRatio_def]
  constructor
  · intro h
    have hmul : (SuPrev + dS - LPlus) * VuPrev + (LPlus - SuPrev) * Vu = dS := by
      field_simp at h
      linarith
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- Effective diagonal transition weight
$1 + A_{u - 1, u - 1}^k - A_{u - 1, u}^k \frac{S_u - L^+}{L^+ - S_{u - 1}}$ at node $u - 1$ after
bypassing the ghost point $V_u^k$. -/
noncomputable def bypassedDiagCoeff (dt dS r q σ SuPrev Su LPlus : ℝ) : ℝ :=
  1 + explicitDiag dt dS r σ SuPrev -
    explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus

/-- Unfolding identity for `bypassedDiagCoeff`. -/
theorem bypassedDiagCoeff_def (dt dS r q σ SuPrev Su LPlus : ℝ) :
    bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus =
      1 + explicitDiag dt dS r σ SuPrev -
        explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus :=
  (rfl)

@[simp, grind =]
theorem bypassedDiagCoeff_on_grid (dt dS r q σ SuPrev LPlus : ℝ) :
    bypassedDiagCoeff dt dS r q σ SuPrev LPlus LPlus = 1 + explicitDiag dt dS r σ SuPrev := by
  simp [bypassedDiagCoeff_def]

/-- Inhomogeneous boundary source term
$A_{u - 1, u}^k \frac{\delta S}{L^+ - S_{u - 1}} \cdot 1$ entering the bypassed update at node
$u - 1$. -/
noncomputable def bypassedSourceTerm (dt dS r q σ SuPrev LPlus : ℝ) : ℝ :=
  explicitSuperDiag dt dS r q σ SuPrev * ghostSourceWeight dS SuPrev LPlus * 1

/-- Unfolding identity for `bypassedSourceTerm`. -/
theorem bypassedSourceTerm_def (dt dS r q σ SuPrev LPlus : ℝ) :
    bypassedSourceTerm dt dS r q σ SuPrev LPlus =
      explicitSuperDiag dt dS r q σ SuPrev * ghostSourceWeight dS SuPrev LPlus * 1 :=
  (rfl)

/-- **Bypassed explicit Euler step at $i = u - 1$ (`explicit_ghost.tex`, lines 110–113)**:
$$V_{u - 1}^{k + 1} = A_{u - 1, u - 2}^k V_{u - 2}^k
  + \left[1 + A_{u - 1, u - 1}^k
    - A_{u - 1, u}^k \frac{S_u - L^+}{L^+ - S_{u - 1}}\right] V_{u - 1}^k
  + A_{u - 1, u}^k \frac{\delta S}{L^+ - S_{u - 1}} \cdot 1.$$ -/
noncomputable def bypassedSubBarrierStep
    (dt dS r q σ SuPrev Su LPlus VuPrev2 VuPrev : ℝ) : ℝ :=
  explicitSubDiag dt dS r q σ SuPrev * VuPrev2 +
    bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus * VuPrev +
    bypassedSourceTerm dt dS r q σ SuPrev LPlus

/-- Unfolding identity for `bypassedSubBarrierStep`. -/
theorem bypassedSubBarrierStep_def (dt dS r q σ SuPrev Su LPlus VuPrev2 VuPrev : ℝ) :
    bypassedSubBarrierStep dt dS r q σ SuPrev Su LPlus VuPrev2 VuPrev =
      explicitSubDiag dt dS r q σ SuPrev * VuPrev2 +
        bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus * VuPrev +
        bypassedSourceTerm dt dS r q σ SuPrev LPlus :=
  (rfl)

/-- **Ghost-point elimination identity (`explicit_ghost.tex`, lines 110–113).** Substituting the
fictitious value `ghostPointValue` at step $k$ into `explicitTridiagStep` at node $u - 1$ yields
`bypassedSubBarrierStep`, expressing $V_{u - 1}^{k + 1}$ purely in terms of $V_{u - 2}^k$ and
$V_{u - 1}^k$. -/
theorem explicitTridiagStep_ghost_eq_bypassedSubBarrierStep
    (dt dS r q σ SuPrev Su LPlus VuPrev2 VuPrev : ℝ) :
    explicitTridiagStep dt dS r q σ SuPrev VuPrev2 VuPrev
        (ghostPointValue dS SuPrev Su LPlus VuPrev) =
      bypassedSubBarrierStep dt dS r q σ SuPrev Su LPlus VuPrev2 VuPrev := by
  rw [explicitTridiagStep_def, ghostPointValue_def, bypassedSubBarrierStep_def,
    bypassedDiagCoeff_def, bypassedSourceTerm_def]
  ring

/-- On-grid specialization: when $S_u = L^+$ and $S_{u - 1} + \delta S = L^+$ ($\delta S \ne 0$),
`bypassedSubBarrierStep` coincides with the standard Dirichlet tridiagonal update with
$V_u^k = 1$. -/
theorem bypassedSubBarrierStep_on_grid {dS SuPrev LPlus : ℝ}
    (hstep : SuPrev + dS = LPlus) (hdS : dS ≠ 0) (dt r q σ VuPrev2 VuPrev : ℝ) :
    bypassedSubBarrierStep dt dS r q σ SuPrev LPlus LPlus VuPrev2 VuPrev =
      explicitTridiagStep dt dS r q σ SuPrev VuPrev2 VuPrev 1 := by
  rw [← explicitTridiagStep_ghost_eq_bypassedSubBarrierStep,
    ghostPointValue_on_grid hstep hdS VuPrev]

/-! ### 2. Modified $(M + 1) \times (M + 1)$ Matrix $\tilde{A}$ and Operator $\ell^\infty$-Norm -/

/-- Unmodified $(M + 1) \times (M + 1)$ explicit Euler spatial increment matrix $A^k$ on
`Fin (M + 1)` with uniform grid nodes $S_i = i \delta S$ ($i = 0, \dots, M$): row $0$ has diagonal
entry $-\delta t \, r$ (matching the zero-spot boundary equation), interior rows $1 \le i < M$ carry
$(A_{i, i-1}^k, A_{i, i}^k, A_{i, i+1}^k)$, and row $M$ has $(A_{M, M-1}^k, A_{M, M}^k)$. -/
noncomputable def explicitBaseMatrix (M : ℕ) (dt dS r q σ : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    let S := uniformGridNode dS i.1
    if i.1 = 0 then
      if j.1 = 0 then -dt * r else 0
    else if j.1 + 1 = i.1 then
      explicitSubDiag dt dS r q σ S
    else if j.1 = i.1 then
      explicitDiag dt dS r σ S
    else if j.1 = i.1 + 1 then
      explicitSuperDiag dt dS r q σ S
    else 0

/-- Unfolding identity for `explicitBaseMatrix`. -/
theorem explicitBaseMatrix_def (M : ℕ) (dt dS r q σ : ℝ) (i j : Fin (M + 1)) :
    explicitBaseMatrix M dt dS r q σ i j =
      let S := uniformGridNode dS i.1
      if i.1 = 0 then
        if j.1 = 0 then -dt * r else 0
      else if j.1 + 1 = i.1 then
        explicitSubDiag dt dS r q σ S
      else if j.1 = i.1 then
        explicitDiag dt dS r σ S
      else if j.1 = i.1 + 1 then
        explicitSuperDiag dt dS r q σ S
      else 0 :=
  (rfl)

/-- **Literal printed matrix $\tilde{A}_{\mathrm{printed}}$ (`explicit_ghost.tex`, line 116)** that
sets $\tilde{A}_{u, u} = 1$ (rather than $(I + \tilde{A})_{u, u} = 1$) while keeping $A^k$ on
$i \notin \{u - 1, u\}$. Used to verify the Section 2 row-$u$ typo discrepancy. -/
noncomputable def ghostModifiedMatrixPrintedRowU
    (M u : ℕ) (dt dS r q σ LPlus : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 + 1 = u then
      let SuPrev := uniformGridNode dS i.1
      let Su := uniformGridNode dS u
      if i.1 = 0 then
        if j.1 = 0 then
          explicitDiag dt dS r σ SuPrev -
            explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
        else 0
      else if j.1 + 1 = i.1 then
        explicitSubDiag dt dS r q σ SuPrev
      else if j.1 = i.1 then
        explicitDiag dt dS r σ SuPrev -
          explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
      else 0
    else if i.1 = u then
      if j.1 = u then 1 else 0
    else
      explicitBaseMatrix M dt dS r q σ i j

/-- **Discrepancy witness for literal $\tilde{A}_{u, u} = 1$ (`explicit_ghost.tex`, line 116).**
Whenever $u \le M$, setting $\tilde{A}_{u, u} = 1$ makes $(I + \tilde{A}_{\mathrm{printed}})_{u, u}
= 2$, so the $\ell^\infty$ operator norm satisfies
$2 \le \lVert I + \tilde{A}_{\mathrm{printed}}\rVert_\infty$ and can never satisfy the stability
requirement $\lVert I + \tilde{A}\rVert_\infty \le 1$ of line 117. -/
theorem two_le_linfty_opNorm_one_add_printedRowU
    {M u : ℕ} (hu : u ≤ M) (dt dS r q σ LPlus : ℝ) :
    2 ≤ ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
          ghostModifiedMatrixPrintedRowU M u dt dS r q σ LPlus‖ ∧
      ¬ ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
          ghostModifiedMatrixPrintedRowU M u dt dS r q σ LPlus‖ ≤ 1 := by
  let idx : Fin (M + 1) := ⟨u, Nat.lt_succ_of_le hu⟩
  have h_entry :
      ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrixPrintedRowU M u dt dS r q σ LPlus) idx idx = 2 := by
    have hnot : ¬ (idx.1 + 1 = u) := by simp [idx]
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, ghostModifiedMatrixPrintedRowU,
      Matrix.of_apply, hnot]
    simp [idx]
    norm_num
  have hle := Matrix.norm_apply_le_linfty_opNorm
    ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
      ghostModifiedMatrixPrintedRowU M u dt dS r q σ LPlus) idx idx
  rw [h_entry, Real.norm_eq_abs, abs_of_pos (by norm_num)] at hle
  exact ⟨hle, by linarith⟩

/-- **Modified explicit Euler increment matrix $\tilde{A}$ (`ghostModifiedMatrix`)** on
`Fin (M + 1)` for barrier grid index $u$:
* row $0$ (when $0 < u - 1$) has $\tilde{A}_{0, 0} = -\delta t \, r$,
* interior sub-barrier rows $1 \le i \le u - 2$ carry $(A_{i, i-1}^k, A_{i, i}^k, A_{i, i+1}^k)$,
* sub-barrier ghost row $i = u - 1$ (when $u \ge 2$) carries
  $\tilde{A}_{u-1, u-2} = A_{u-1, u-2}^k$,
  $\tilde{A}_{u-1, u-1} = A_{u-1, u-1}^k - A_{u-1, u}^k \frac{S_u - L^+}{L^+ - S_{u - 1}}$, and
  $\tilde{A}_{u-1, u} = 0$,
* at and above the barrier ($i \ge u$), $V_i^{k + 1} = 1$ is frozen (`explicit_ghost.tex`,
  line 105), so $\tilde{A}_{i, j} = 0$ and $(I + \tilde{A})_{i, j} = \delta_{i, j}$. -/
noncomputable def ghostModifiedMatrix (M u : ℕ) (dt dS r q σ LPlus : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    if u ≤ i.1 then
      0
    else if i.1 + 1 = u then
      let SuPrev := uniformGridNode dS i.1
      let Su := uniformGridNode dS u
      if i.1 = 0 then
        if j.1 = 0 then
          explicitDiag dt dS r σ SuPrev -
            explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
        else 0
      else if j.1 + 1 = i.1 then
        explicitSubDiag dt dS r q σ SuPrev
      else if j.1 = i.1 then
        explicitDiag dt dS r σ SuPrev -
          explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
      else 0
    else
      explicitBaseMatrix M dt dS r q σ i j

/-- Unfolding identity for `ghostModifiedMatrix`. -/
theorem ghostModifiedMatrix_def (M u : ℕ) (dt dS r q σ LPlus : ℝ) (i j : Fin (M + 1)) :
    ghostModifiedMatrix M u dt dS r q σ LPlus i j =
      if u ≤ i.1 then
        0
      else if i.1 + 1 = u then
        let SuPrev := uniformGridNode dS i.1
        let Su := uniformGridNode dS u
        if i.1 = 0 then
          if j.1 = 0 then
            explicitDiag dt dS r σ SuPrev -
              explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
          else 0
        else if j.1 + 1 = i.1 then
          explicitSubDiag dt dS r q σ SuPrev
        else if j.1 = i.1 then
          explicitDiag dt dS r σ SuPrev -
            explicitSuperDiag dt dS r q σ SuPrev * ghostPenaltyRatio SuPrev Su LPlus
        else 0
      else
        explicitBaseMatrix M dt dS r q σ i j :=
  (rfl)

/-- Affine inhomogeneous source vector $b^k \in \mathbb{R}^{M + 1}$ accompanying $I + \tilde{A}$:
supported solely at node $i = u - 1$ with value `bypassedSourceTerm` (when $1 \le u \le M + 1$). -/
noncomputable def ghostAffineSourceVec (M u : ℕ) (dt dS r q σ LPlus : ℝ) : Fin (M + 1) → ℝ :=
  fun i ↦
    if i.1 + 1 = u then
      bypassedSourceTerm dt dS r q σ (uniformGridNode dS i.1) LPlus
    else 0

/-- Unfolding identity for `ghostAffineSourceVec`. -/
theorem ghostAffineSourceVec_def (M u : ℕ) (dt dS r q σ LPlus : ℝ) (i : Fin (M + 1)) :
    ghostAffineSourceVec M u dt dS r q σ LPlus i =
      if i.1 + 1 = u then
        bypassedSourceTerm dt dS r q σ (uniformGridNode dS i.1) LPlus
      else 0 :=
  (rfl)

/-- **Exact affine step representation of the bypassed explicit Euler scheme.** For $2 \le u \le M$
and any grid vector $V : \mathrm{Fin}(M + 1) \to \mathbb{R}$ with $V_i = 1$ for $i \ge u$,
$((I + \tilde{A}) V + b^k)_i$ reproduces:
* $(1 - \delta t \, r) V_0$ at $i = 0$,
* `explicitTridiagStep` at interior nodes $1 \le i \le u - 2$,
* `bypassedSubBarrierStep` at node $i = u - 1$, and
* the constant Dirichlet value $1$ for $i \ge u$. -/
theorem one_add_ghostModifiedMatrix_mulVec_add_source
    {M u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M) (dt dS r q σ LPlus : ℝ)
    (V : Fin (M + 1) → ℝ) :
    let W := ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
      ghostModifiedMatrix M u dt dS r q σ LPlus) *ᵥ V +
      ghostAffineSourceVec M u dt dS r q σ LPlus
    W 0 = (1 - dt * r) * V 0 ∧
    (∀ (i : Fin (M + 1)) (hi1 : 1 ≤ i.1) (hiu : i.1 + 2 ≤ u),
      W i = explicitTridiagStep dt dS r q σ (uniformGridNode dS i.1)
        (V ⟨i.1 - 1, by omega⟩) (V i) (V ⟨i.1 + 1, by omega⟩)) ∧
    W ⟨u - 1, by omega⟩ =
      bypassedSubBarrierStep dt dS r q σ (uniformGridNode dS (u - 1)) (uniformGridNode dS u) LPlus
        (V ⟨u - 2, by omega⟩) (V ⟨u - 1, by omega⟩) ∧
    (∀ (i : Fin (M + 1)), u ≤ i.1 → W i = V i) := by
  intro W
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Row i = 0
    have h0_ne : ¬ (1 : ℕ) = u := by omega
    have hu_ne0 : u ≠ 0 := by omega
    have hsum : W 0 = ∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) 0 j +
          ghostModifiedMatrix M u dt dS r q σ LPlus 0 j) * V j + 0 := by
      simp [W, Matrix.mulVec, dotProduct, Matrix.add_apply, ghostAffineSourceVec, h0_ne]
    rw [hsum, add_zero, Finset.sum_eq_single 0]
    · simp only [Matrix.one_apply_eq, mul_eq_mul_right_iff, ghostModifiedMatrix_def,
        Fin.val_zero, nonpos_iff_eq_zero, hu_ne0, ↓reduceIte, h0_ne,
        explicitBaseMatrix_def]
      left
      ring
    · intro j _ hj0
      have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h0j : (0 : Fin (M + 1)) ≠ j := Ne.symm hj0
      simp [ghostModifiedMatrix_def, hu_ne0, h0_ne, explicitBaseMatrix_def, hjv, h0j]
    · simp
  · -- Interior rows 1 ≤ i ≤ u - 2
    intro i hi1 hiu
    have hi_not_ge : ¬ u ≤ i.1 := by omega
    have hi_not_u1 : ¬ i.1 + 1 = u := by omega
    have hi_ne0 : i.1 ≠ 0 := by omega
    let im1 : Fin (M + 1) := ⟨i.1 - 1, by omega⟩
    let ip1 : Fin (M + 1) := ⟨i.1 + 1, by omega⟩
    have h12 : im1 ≠ i := by
      intro h
      have hv := congr_arg Fin.val h
      simp [im1] at hv
      omega
    have h23 : i ≠ ip1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [ip1] at hv
    have h13 : im1 ≠ ip1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [im1, ip1] at hv
    have hsum : W i = ∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) i j +
          explicitBaseMatrix M dt dS r q σ i j) * V j := by
      simp [W, Matrix.mulVec, dotProduct, Matrix.add_apply, ghostModifiedMatrix_def,
        hi_not_ge, hi_not_u1, ghostAffineSourceVec]
    have hsub_set : ∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) i j +
          explicitBaseMatrix M dt dS r q σ i j) * V j =
        ∑ j ∈ ({im1, i, ip1} : Finset (Fin (M + 1))),
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) i j +
            explicitBaseMatrix M dt dS r q σ i j) * V j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      rcases hj_not with ⟨h_ne_m1, h_ne_i, h_ne_p1⟩
      have hv1 : ¬ j.1 + 1 = i.1 := fun h ↦ h_ne_m1 (Fin.ext (by simp [im1]; omega))
      have hv2 : ¬ j.1 = i.1 := fun h ↦ h_ne_i (Fin.ext h)
      have hv3 : ¬ j.1 = i.1 + 1 := fun h ↦ h_ne_p1 (Fin.ext (by simp [ip1]; omega))
      have hij : i ≠ j := Ne.symm h_ne_i
      simp [explicitBaseMatrix_def, hi_ne0, hv1, hv2, hv3, hij]
    rw [hsum, hsub_set]
    have him1_not : im1 ∉ ({i, ip1} : Finset (Fin (M + 1))) := by simp [h12, h13]
    rw [Finset.sum_insert him1_not, Finset.sum_pair h23]
    have hm1_val : im1.1 + 1 = i.1 := by simp [im1]; omega
    have hp1_val : ip1.1 = i.1 + 1 := by simp [ip1]
    have hi_not1 : ¬ i.1 + 1 = i.1 := by omega
    simp only [Matrix.one_apply, h12.symm, h23, ↓reduceIte, zero_add, explicitBaseMatrix_def,
      hi_ne0, hm1_val, hi_not1, hp1_val]
    split_ifs <;> [omega; skip]
    dsimp only [im1, ip1]
    rw [explicitTridiagStep_def]
    ring
  · -- Ghost sub-barrier row i = u - 1
    let iu1 : Fin (M + 1) := ⟨u - 1, by omega⟩
    let iu2 : Fin (M + 1) := ⟨u - 2, by omega⟩
    have hnot_ge : ¬ u ≤ iu1.1 := by simp [iu1]; omega
    have h_u1 : iu1.1 + 1 = u := by simp [iu1]; omega
    have h_ne0 : iu1.1 ≠ 0 := by simp [iu1]; omega
    have hneq : iu2 ≠ iu1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [iu2, iu1] at hv
      omega
    have hsum : W iu1 = (∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) iu1 j +
          ghostModifiedMatrix M u dt dS r q σ LPlus iu1 j) * V j) +
        bypassedSourceTerm dt dS r q σ (uniformGridNode dS (u - 1)) LPlus := by
      simp [W, iu1, Matrix.mulVec, dotProduct, Matrix.add_apply, ghostAffineSourceVec, h_u1]
    have hpair : ∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) iu1 j +
          ghostModifiedMatrix M u dt dS r q σ LPlus iu1 j) * V j =
        ∑ j ∈ ({iu2, iu1} : Finset (Fin (M + 1))),
          ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) iu1 j +
            ghostModifiedMatrix M u dt dS r q σ LPlus iu1 j) * V j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      rcases hj_not with ⟨h1, h2⟩
      have hv1 : ¬ j.1 + 1 = iu1.1 := fun h ↦ h1 (Fin.ext (by simp [iu2, iu1] at h ⊢; omega))
      have hv2 : ¬ j.1 = iu1.1 := fun h ↦ h2 (Fin.ext h)
      have hij : iu1 ≠ j := Ne.symm h2
      simp [ghostModifiedMatrix_def, hnot_ge, h_u1, h_ne0, hv1, hv2, hij]
    rw [hsum, hpair, Finset.sum_pair hneq]
    have hu2_val : iu2.1 + 1 = iu1.1 := by simp [iu2, iu1]; omega
    simp only [Matrix.one_apply, hneq.symm, ↓reduceIte, zero_add, ghostModifiedMatrix_def,
      hnot_ge, h_u1, h_ne0, hu2_val]
    split_ifs <;> [omega; skip]
    simp only [iu1, iu2, bypassedSubBarrierStep_def, bypassedDiagCoeff_def]
    ring
  · -- Frozen Dirichlet rows i ≥ u
    intro i hiu
    have hi_not_u1 : ¬ i.1 + 1 = u := by omega
    have hsum : W i = ∑ j : Fin (M + 1),
        ((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) i j +
          ghostModifiedMatrix M u dt dS r q σ LPlus i j) * V j := by
      simp [W, Matrix.mulVec, dotProduct, Matrix.add_apply, ghostAffineSourceVec, hi_not_u1]
    rw [hsum, Finset.sum_eq_single i]
    · simp [ghostModifiedMatrix_def, hiu]
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [ghostModifiedMatrix_def, hiu, hij]
    · simp

/-- Exact row-sum characterization of Mathlib's $L^\infty$ operator norm on real matrices: for
non-negative $C \ge 0$, $\lVert B\rVert \le C$ (`Matrix.Norms.Operator`) holds if and only if every
row has $\ell^1$ sum $\sum_j |B_{i, j}| \le C$. -/
theorem linfty_opNorm_le_iff_row_sum_le {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ‖B‖ ≤ C ↔ ∀ i : m, ∑ j : n, |B i j| ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  lift C to NNReal using hC
  norm_cast
  rw [Finset.sup_le_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    have hcast : ((∑ j : n, ‖B i j‖₊ : NNReal) : ℝ) = ∑ j : n, |B i j| := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs (B i j)
    have hle : ((∑ j : n, ‖B i j‖₊ : NNReal) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hi
    rwa [hcast] at hle
  · have hi := h i
    have hcast : ((∑ j : n, ‖B i j‖₊ : NNReal) : ℝ) = ∑ j : n, |B i j| := by
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ Real.norm_eq_abs (B i j)
    exact_mod_cast hcast.trans_le hi

/-- Multi-step $\ell^\infty$ stability consequence of $\lVert I + \tilde{A}\rVert_\infty \le 1$:
for any perturbation $e_0 : \mathrm{Fin}(M + 1) \to \mathbb{R}$ between two explicit-scheme initial
vectors, the $k$-step homogeneous error $e_k = (I + \tilde{A})^k e_0$ is non-increasing in sup-norm
($\lVert (I + \tilde{A})^k e_0\rVert_\infty \le \lVert e_0\rVert_\infty$). -/
theorem pow_one_add_ghostModifiedMatrix_mulVec_norm_le
    {M u : ℕ} {dt dS r q σ LPlus : ℝ}
    (hstab : ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
      ghostModifiedMatrix M u dt dS r q σ LPlus‖ ≤ 1)
    (k : ℕ) (e₀ : Fin (M + 1) → ℝ) :
    ‖(((1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
      ghostModifiedMatrix M u dt dS r q σ LPlus) ^ k) *ᵥ e₀‖ ≤ ‖e₀‖ := by
  set P := (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
    ghostModifiedMatrix M u dt dS r q σ LPlus
  have hpow : ‖P ^ k‖ ≤ 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · calc
        ‖P ^ k‖ ≤ ‖P‖ ^ k := norm_pow_le' P (Nat.pos_of_ne_zero hk)
        _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg P) hstab k
        _ = 1 := one_pow k
  calc
    ‖(P ^ k) *ᵥ e₀‖ ≤ ‖P ^ k‖ * ‖e₀‖ := Matrix.linfty_opNorm_mulVec (P ^ k) e₀
    _ ≤ 1 * ‖e₀‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg e₀)
    _ = ‖e₀‖ := one_mul ‖e₀‖

/-! ### 3. Interior Row $\ell^1$ Norm and Equations (6)–(7) (`explicit_ghost.tex`, lines 120–131) -/

/-- Three-entry $\ell^1$ row sum
$|A_{i, i-1}^k| + |1 + A_{i, i}^k| + |A_{i, i+1}^k|$ of an interior explicit Euler transition row
at spot $S$. -/
noncomputable def interiorRowL1 (dt dS r q σ S : ℝ) : ℝ :=
  |explicitSubDiag dt dS r q σ S| + |1 + explicitDiag dt dS r σ S| +
    |explicitSuperDiag dt dS r q σ S|

/-- Unfolding identity for `interiorRowL1`. -/
theorem interiorRowL1_def (dt dS r q σ S : ℝ) :
    interiorRowL1 dt dS r q σ S =
      |explicitSubDiag dt dS r q σ S| + |1 + explicitDiag dt dS r σ S| +
        |explicitSuperDiag dt dS r q σ S| :=
  (rfl)

/-- **Two-branch formula for `interiorRowL1` (`\label{eqn:explicit_step_stab_condition2}`,
`explicit_ghost.tex`, lines 121–122).** Under non-negative off-diagonal entries
$0 \le A_{i, i-1}^k$ and $0 \le A_{i, i+1}^k$, `interiorRowL1` equals:
* $1 - \delta t \, r$ when $1 + A_{i, i}^k \ge 0$, and
* $-1 + \delta t \left(r + \frac{2 \sigma^2 S^2}{\delta S^2}\right)$ when $1 + A_{i, i}^k < 0$. -/
theorem interiorRowL1_eq_branches {dt dS r q σ S : ℝ}
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ S)
    (hsup : 0 ≤ explicitSuperDiag dt dS r q σ S) :
    interiorRowL1 dt dS r q σ S =
      if 0 ≤ 1 + explicitDiag dt dS r σ S then
        1 - dt * r
      else
        -1 + dt * (r + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) := by
  have hsum := explicitSubDiag_add_explicitDiag_add_explicitSuperDiag dt dS r q σ S
  have hoff_sum : explicitSubDiag dt dS r q σ S + explicitSuperDiag dt dS r q σ S =
      dt * (σ ^ 2 * S ^ 2 / dS ^ 2) := by
    rw [explicitSubDiag_def, explicitSuperDiag_def]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [interiorRowL1_def, abs_of_nonneg hsub, abs_of_nonneg hsup]
  split_ifs with hdiag
  · rw [abs_of_nonneg hdiag]
    linarith
  · push Not at hdiag
    rw [abs_of_neg hdiag]
    have hdiag_eq : explicitDiag dt dS r σ S = dt * (-r - σ ^ 2 * S ^ 2 / dS ^ 2) :=
      explicitDiag_def dt dS r σ S
    have hdist : dt * (r + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) =
        dt * r + 2 * (dt * (σ ^ 2 * S ^ 2 / dS ^ 2)) := by ring
    rw [hdiag_eq] at hsum ⊢
    linarith

/-- **Exact characterization of Equation `\label{eqn:explicit_step_stab_condition2}` under
non-negative off-diagonals and $r \ge 0$, $\delta t \ge 0$.** The interior row $\ell^1$ sum
satisfies `interiorRowL1 dt dS r q σ S ≤ 1` if and only if
$\delta t \left(r + \frac{2 \sigma^2 S^2}{\delta S^2}\right) \le 2$. -/
theorem interiorRowL1_le_one_iff {dt dS r q σ S : ℝ}
    (hdt : 0 ≤ dt) (hr : 0 ≤ r)
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ S)
    (hsup : 0 ≤ explicitSuperDiag dt dS r q σ S) :
    interiorRowL1 dt dS r q σ S ≤ 1 ↔
      dt * (r + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) ≤ 2 := by
  rw [interiorRowL1_eq_branches hsub hsup]
  split_ifs with hdiag
  · rw [explicitDiag_def] at hdiag
    have hnonneg : 0 ≤ dt * r := mul_nonneg hdt hr
    have hdist1 : dt * (-r - σ ^ 2 * S ^ 2 / dS ^ 2) =
        -(dt * r) - dt * (σ ^ 2 * S ^ 2 / dS ^ 2) := by ring
    have hdist2 : dt * (r + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) =
        dt * r + 2 * (dt * (σ ^ 2 * S ^ 2 / dS ^ 2)) := by ring
    constructor <;> intro _ <;> linarith
  · constructor <;> intro h <;> linarith

/-- **Sufficiency of Equation `\label{eqn:explicit_step_stab_condition}` (`explicit_ghost.tex`,
line 124).** Under $\delta t \ge 0$, $r \ge 0$, and non-negative off-diagonals, the paper's
simplified condition $\delta t \left(r + \frac{\sigma^2 S^2}{\delta S^2}\right) \le 1$ implies
$1 + A_{i, i}^k \ge 0$ and therefore `interiorRowL1 dt dS r q σ S ≤ 1`. -/
theorem interiorRowL1_le_one_of_eq7 {dt dS r q σ S : ℝ}
    (hdt : 0 ≤ dt) (hr : 0 ≤ r)
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ S)
    (hsup : 0 ≤ explicitSuperDiag dt dS r q σ S)
    (heq7 : dt * (r + σ ^ 2 * S ^ 2 / dS ^ 2) ≤ 1) :
    0 ≤ 1 + explicitDiag dt dS r σ S ∧ interiorRowL1 dt dS r q σ S ≤ 1 := by
  have hdiag : 0 ≤ 1 + explicitDiag dt dS r σ S := by
    rw [explicitDiag_def]
    linarith
  refine ⟨hdiag, (interiorRowL1_le_one_iff hdt hr hsub hsup).mpr ?_⟩
  have hdt_r : 0 ≤ dt * r := mul_nonneg hdt hr
  have hdist1 : dt * (r + σ ^ 2 * S ^ 2 / dS ^ 2) =
      dt * r + dt * (σ ^ 2 * S ^ 2 / dS ^ 2) := by ring
  have hdist2 : dt * (r + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) =
      dt * r + 2 * (dt * (σ ^ 2 * S ^ 2 / dS ^ 2)) := by ring
  linarith

/-- **Zero-rate coincidence of Equations `\label{eqn:explicit_step_stab_condition2}` and
`\label{eqn:explicit_step_stab_condition}`.** When $r = 0$, $\delta t \ge 0$, and off-diagonals are
non-negative, `interiorRowL1 dt dS 0 q σ S ≤ 1` is equivalent to Equation
`\label{eqn:explicit_step_stab_condition}` ($\delta t \, \sigma^2 S^2 / \delta S^2 \le 1$). -/
theorem interiorRowL1_zero_rate_le_one_iff {dt dS q σ S : ℝ}
    (hdt : 0 ≤ dt)
    (hsub : 0 ≤ explicitSubDiag dt dS 0 q σ S)
    (hsup : 0 ≤ explicitSuperDiag dt dS 0 q σ S) :
    interiorRowL1 dt dS 0 q σ S ≤ 1 ↔
      dt * (0 + σ ^ 2 * S ^ 2 / dS ^ 2) ≤ 1 := by
  rw [interiorRowL1_le_one_iff hdt le_rfl hsub hsup]
  have hdist : dt * (0 + 2 * σ ^ 2 * S ^ 2 / dS ^ 2) =
      2 * (dt * (0 + σ ^ 2 * S ^ 2 / dS ^ 2)) := by ring
  constructor <;> intro h <;> linarith

/-- **Strictness discrepancy witness between Equation `\label{eqn:explicit_step_stab_condition2}`
and Equation `\label{eqn:explicit_step_stab_condition}` at positive rate $r > 0$
(`explicit_ghost.tex`, lines 121–125).** On a 5-node uniform grid ($M = 4$, $u = 3$, $\delta S = 1$,
off-grid barrier $L^+ = 29 / 10 \in (S_2, S_3]$, $\sigma = 1$, $r = q = 9 > 0$, $\delta t = 1 / 8
> 0$) satisfying every standing assumption of Section 2 ($|r - q| = 0 \le \sigma^2 S_i / \delta S$
for all $i \ge 1$, $r \ge 0$, and full-matrix stability $\lVert I + \tilde{A}\rVert_\infty \le 1$),
interior node $i = 1$ ($S_1 = 1$, $1 \le i \le u - 2$) satisfies Equation
`\label{eqn:explicit_step_stab_condition2}` (`interiorRowL1 = 3 / 8 ≤ 1`) via the $1 + A_{1, 1} =
-1 / 4 < 0$ branch while violating Equation `\label{eqn:explicit_step_stab_condition}`
($\delta t (r + \sigma^2 S_1^2 / \delta S^2) = 5 / 4 > 1$). -/
theorem exists_interiorRowL1_le_one_not_eq7 :
    let dt : ℝ := 1 / 8
    let dS : ℝ := 1
    let r : ℝ := 9
    let q : ℝ := 9
    let σ : ℝ := 1
    let LPlus : ℝ := 29 / 10
    let S₁ : ℝ := uniformGridNode dS 1
    0 < dt ∧ 0 < dS ∧ 0 < r ∧
      barrierGridIndex dS LPlus = 3 ∧
      (∀ i : ℕ, 1 ≤ i → |r - q| ≤ σ ^ 2 * uniformGridNode dS i / dS) ∧
      0 ≤ explicitSubDiag dt dS r q σ S₁ ∧
      0 ≤ explicitSuperDiag dt dS r q σ S₁ ∧
      1 + explicitDiag dt dS r σ S₁ < 0 ∧
      interiorRowL1 dt dS r q σ S₁ ≤ 1 ∧
      ¬ (dt * (r + σ ^ 2 * S₁ ^ 2 / dS ^ 2) ≤ 1) ∧
      ‖(1 : Matrix (Fin 5) (Fin 5) ℝ) + ghostModifiedMatrix 4 3 dt dS r q σ LPlus‖ ≤ 1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · symm
    refine eq_barrierGridIndex_of_mem_Ioc (by norm_num) ?_ ?_
    · rw [uniformGridNode_def]; norm_num
    · rw [uniformGridNode_def]; norm_num
  · intro i hi
    rw [uniformGridNode_def]
    simp only [sub_self, abs_zero]
    positivity
  · rw [uniformGridNode_one, explicitSubDiag_def]; norm_num
  · rw [uniformGridNode_one, explicitSuperDiag_def]; norm_num
  · rw [uniformGridNode_one, explicitDiag_def]; norm_num
  · rw [uniformGridNode_one, interiorRowL1_def, explicitSubDiag_def, explicitDiag_def,
      explicitSuperDiag_def]
    norm_num
  · rw [uniformGridNode_one]; norm_num
  · rw [linfty_opNorm_le_iff_row_sum_le _ zero_le_one]
    intro i
    fin_cases i <;>
      simp [Fin.sum_univ_five, ghostModifiedMatrix_def, explicitBaseMatrix_def,
        uniformGridNode_def, explicitSubDiag_def, explicitDiag_def, explicitSuperDiag_def,
        ghostPenaltyRatio_def] <;>
      norm_num

/-! ### 4. Sub-Barrier Ghost-Point Row Stability (`explicit_ghost.tex`, lines 131–150) -/

/-- Two-entry $\ell^1$ row sum
$|A_{u-1, u-2}^k| + |1 + A_{u-1, u-1}^k - A_{u-1, u}^k \frac{S_u - L^+}{L^+ - S_{u - 1}}|$
of the bypassed ghost row $i = u - 1$ in $I + \tilde{A}$ (for $u \ge 2$). -/
noncomputable def ghostRowL1 (dt dS r q σ SuPrev Su LPlus : ℝ) : ℝ :=
  |explicitSubDiag dt dS r q σ SuPrev| + |bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus|

/-- Unfolding identity for `ghostRowL1`. -/
theorem ghostRowL1_def (dt dS r q σ SuPrev Su LPlus : ℝ) :
    ghostRowL1 dt dS r q σ SuPrev Su LPlus =
      |explicitSubDiag dt dS r q σ SuPrev| + |bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus| :=
  (rfl)

/-- **On-grid reduction (`explicit_ghost.tex`, line 131).** When $S_u = L^+$ and
$0 \le A_{u-1, u}^k$, `ghostRowL1` is bounded above by `interiorRowL1` at $S_{u - 1}$. -/
theorem ghostRowL1_on_grid_le_interiorRowL1 {dt dS r q σ SuPrev LPlus : ℝ}
    (hsup : 0 ≤ explicitSuperDiag dt dS r q σ SuPrev) :
    ghostRowL1 dt dS r q σ SuPrev LPlus LPlus ≤ interiorRowL1 dt dS r q σ SuPrev := by
  rw [ghostRowL1_def, interiorRowL1_def, bypassedDiagCoeff_on_grid, abs_of_nonneg hsup]
  linarith

/-- Under $S_u = L^+$, $\delta t \ge 0$, $r \ge 0$, and non-negative off-diagonals, Equation
`\label{eqn:explicit_step_stab_condition}` at $S_{u - 1}$ implies `ghostRowL1 ≤ 1`
(`explicit_ghost.tex`, line 131). -/
theorem ghostRowL1_on_grid_le_one_of_eq7 {dt dS r q σ SuPrev LPlus : ℝ}
    (hdt : 0 ≤ dt) (hr : 0 ≤ r)
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ SuPrev)
    (hsup : 0 ≤ explicitSuperDiag dt dS r q σ SuPrev)
    (heq7 : dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2) ≤ 1) :
    ghostRowL1 dt dS r q σ SuPrev LPlus LPlus ≤ 1 :=
  (ghostRowL1_on_grid_le_interiorRowL1 hsup).trans
    (interiorRowL1_le_one_of_eq7 hdt hr hsub hsup heq7).2

/-- **Exact row-by-row characterization of $\lVert I + \tilde{A}\rVert_\infty \le 1$
(`explicit_ghost.tex`, line 117).** For $2 \le u \le M$, $\delta t \ge 0$, $r \ge 0$, and
$\delta t \, r \le 2$, the operator $\ell^\infty$-norm of $I + \tilde{A}$ is at most $1$ if and only
if `interiorRowL1 ≤ 1` holds for every interior sub-barrier node $1 \le i \le u - 2$ and
`ghostRowL1 ≤ 1` holds at the sub-barrier ghost node $u - 1$. -/
theorem one_add_ghostModifiedMatrix_linfty_opNorm_le_one_iff
    {M u : ℕ} (hu2 : 2 ≤ u) (huM : u ≤ M)
    {dt r : ℝ} (hdt : 0 ≤ dt) (hr : 0 ≤ r) (hdtr : dt * r ≤ 2)
    (dS q σ LPlus : ℝ) :
    ‖(1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
        ghostModifiedMatrix M u dt dS r q σ LPlus‖ ≤ 1 ↔
      (∀ i : ℕ, 1 ≤ i → i + 2 ≤ u →
        interiorRowL1 dt dS r q σ (uniformGridNode dS i) ≤ 1) ∧
      ghostRowL1 dt dS r q σ (uniformGridNode dS (u - 1)) (uniformGridNode dS u) LPlus ≤ 1 := by
  rw [linfty_opNorm_le_iff_row_sum_le _ zero_le_one]
  set P := (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) +
    ghostModifiedMatrix M u dt dS r q σ LPlus
  have hrow0 : ∑ j : Fin (M + 1), |P 0 j| = |1 - dt * r| := by
    have h0_ne : ¬ (1 : ℕ) = u := by omega
    have hu_ne0 : u ≠ 0 := by omega
    rw [Finset.sum_eq_single 0]
    · simp only [P, Matrix.add_apply, Matrix.one_apply_eq, ghostModifiedMatrix_def,
        Fin.val_zero, nonpos_iff_eq_zero, hu_ne0, ↓reduceIte, h0_ne,
        explicitBaseMatrix_def]
      congr 1
      ring
    · intro j _ hj0
      have hjv : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have h0j : (0 : Fin (M + 1)) ≠ j := Ne.symm hj0
      simp [P, Matrix.add_apply, h0j, ghostModifiedMatrix_def, hu_ne0, h0_ne,
        explicitBaseMatrix_def, hjv]
    · simp
  have hrow0_le : ∑ j : Fin (M + 1), |P 0 j| ≤ 1 := by
    rw [hrow0, abs_le]
    have h0 : 0 ≤ dt * r := mul_nonneg hdt hr
    exact ⟨by linarith, by linarith⟩
  have hrow_int : ∀ (i : Fin (M + 1)), 1 ≤ i.1 → i.1 + 2 ≤ u →
      ∑ j : Fin (M + 1), |P i j| = interiorRowL1 dt dS r q σ (uniformGridNode dS i.1) := by
    intro i hi1 hiu
    have hi_not_ge : ¬ u ≤ i.1 := by omega
    have hi_not_u1 : ¬ i.1 + 1 = u := by omega
    have hi_ne0 : i.1 ≠ 0 := by omega
    let im1 : Fin (M + 1) := ⟨i.1 - 1, by omega⟩
    let ip1 : Fin (M + 1) := ⟨i.1 + 1, by omega⟩
    have h12 : im1 ≠ i := by
      intro h
      have hv := congr_arg Fin.val h
      simp [im1] at hv
      omega
    have h23 : i ≠ ip1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [ip1] at hv
    have h13 : im1 ≠ ip1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [im1, ip1] at hv
    have hsub : ∑ j : Fin (M + 1), |P i j| =
        ∑ j ∈ ({im1, i, ip1} : Finset (Fin (M + 1))), |P i j| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      rcases hj_not with ⟨h_ne_m1, h_ne_i, h_ne_p1⟩
      have hv1 : ¬ j.1 + 1 = i.1 := fun h ↦ h_ne_m1 (Fin.ext (by simp [im1]; omega))
      have hv2 : ¬ j.1 = i.1 := fun h ↦ h_ne_i (Fin.ext h)
      have hv3 : ¬ j.1 = i.1 + 1 := fun h ↦ h_ne_p1 (Fin.ext (by simp [ip1]; omega))
      have hij : i ≠ j := Ne.symm h_ne_i
      simp [P, Matrix.add_apply, hij, ghostModifiedMatrix_def, hi_not_ge,
        hi_not_u1, explicitBaseMatrix_def, hi_ne0, hv1, hv2, hv3]
    rw [hsub, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    have hm1_val : im1.1 + 1 = i.1 := by simp [im1]; omega
    have hp1_val : ip1.1 = i.1 + 1 := by simp [ip1]
    have hi_not1 : ¬ i.1 + 1 = i.1 := by omega
    simp only [P, Matrix.add_apply, Matrix.one_apply, h12.symm, h23, ↓reduceIte, zero_add,
      ghostModifiedMatrix_def, hi_not_ge, hi_not_u1, explicitBaseMatrix_def, hi_ne0, hm1_val,
      hi_not1, hp1_val, interiorRowL1_def]
    split_ifs <;> [omega; skip]
    ring
  have hrow_ghost : ∑ j : Fin (M + 1), |P ⟨u - 1, by omega⟩ j| =
      ghostRowL1 dt dS r q σ (uniformGridNode dS (u - 1)) (uniformGridNode dS u) LPlus := by
    let iu1 : Fin (M + 1) := ⟨u - 1, by omega⟩
    let iu2 : Fin (M + 1) := ⟨u - 2, by omega⟩
    have hnot_ge : ¬ u ≤ iu1.1 := by simp [iu1]; omega
    have h_u1 : iu1.1 + 1 = u := by simp [iu1]; omega
    have h_ne0 : iu1.1 ≠ 0 := by simp [iu1]; omega
    have hneq : iu2 ≠ iu1 := by
      intro h
      have hv := congr_arg Fin.val h
      simp [iu2, iu1] at hv
      omega
    have hsub : ∑ j : Fin (M + 1), |P iu1 j| =
        ∑ j ∈ ({iu2, iu1} : Finset (Fin (M + 1))), |P iu1 j| := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
      rcases hj_not with ⟨h1, h2⟩
      have hv1 : ¬ j.1 + 1 = iu1.1 := fun h ↦ h1 (Fin.ext (by simp [iu2, iu1] at h ⊢; omega))
      have hv2 : ¬ j.1 = iu1.1 := fun h ↦ h2 (Fin.ext h)
      have hij : iu1 ≠ j := Ne.symm h2
      simp [P, Matrix.add_apply, hij, ghostModifiedMatrix_def, hnot_ge, h_u1,
        h_ne0, hv1, hv2]
    rw [hsub, Finset.sum_pair hneq]
    have hu2_val : iu2.1 + 1 = iu1.1 := by simp [iu2, iu1]; omega
    have hu_ne_sub : u ≠ u - 1 := by omega
    simp only [P, Matrix.add_apply, Matrix.one_apply, hneq.symm, ↓reduceIte, zero_add,
      ghostModifiedMatrix_def, hnot_ge, h_u1, h_ne0, hu2_val, ite_eq_right hu_ne_sub, iu1,
      ghostRowL1_def, bypassedDiagCoeff_def]
    congr 2
    ring
  have hrow_ge : ∀ (i : Fin (M + 1)), u ≤ i.1 → ∑ j : Fin (M + 1), |P i j| = 1 := by
    intro i hiu
    rw [Finset.sum_eq_single i]
    · simp [P, Matrix.add_apply, ghostModifiedMatrix_def, hiu]
    · intro j _ hji
      have hij : i ≠ j := Ne.symm hji
      simp [P, Matrix.add_apply, hij, ghostModifiedMatrix_def, hiu]
    · simp
  constructor
  · intro hall
    refine ⟨fun i hi1 hiu ↦ ?_, ?_⟩
    · let idx : Fin (M + 1) := ⟨i, by omega⟩
      have h := hall idx
      rwa [hrow_int idx hi1 hiu] at h
    · have h := hall ⟨u - 1, by omega⟩
      rwa [hrow_ghost] at h
  · rintro ⟨hint, hgh⟩ i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq]
      exact hrow0_le
    · by_cases hiu_ge : u ≤ i.1
      · rw [hrow_ge i hiu_ge]
      · by_cases hiu1 : i.1 + 1 = u
        · have hi_eq : i = ⟨u - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hi_eq, hrow_ghost]
          exact hgh
        · rw [hrow_int i (by omega) (by omega)]
          exact hint i.1 (by omega) (by omega)

/-- **Exact two-branch ghost-point stability condition (`explicit_ghost.tex`, lines 134–136).**
Under $0 \le A_{u-1, u-2}^k$, `ghostRowL1 ≤ 1` holds if and only if either:
1. $0 \le 1 + A_{u-1, u-1}^k - A_{u-1, u}^k \gamma$ and
   $1 + A_{u-1, u-1}^k - A_{u-1, u}^k \gamma + A_{u-1, u-2}^k \le 1$, or
2. $1 + A_{u-1, u-1}^k - A_{u-1, u}^k \gamma < 0$ and
   $-1 \le -1 - A_{u-1, u-1}^k + A_{u-1, u}^k \gamma + A_{u-1, u-2}^k \le 1$. -/
theorem ghostRowL1_le_one_iff_branches {dt dS r q σ SuPrev Su LPlus : ℝ}
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ SuPrev) :
    ghostRowL1 dt dS r q σ SuPrev Su LPlus ≤ 1 ↔
      (0 ≤ bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus ∧
        bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus +
          explicitSubDiag dt dS r q σ SuPrev ≤ 1) ∨
      (bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus < 0 ∧
        -1 ≤ -bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus +
          explicitSubDiag dt dS r q σ SuPrev ∧
        -bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus +
          explicitSubDiag dt dS r q σ SuPrev ≤ 1) := by
  rw [ghostRowL1_def, abs_of_nonneg hsub]
  set d := bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus
  set a := explicitSubDiag dt dS r q σ SuPrev
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd]
    constructor
    · intro h
      exact Or.inl ⟨hd, by linarith⟩
    · rintro (⟨_, h⟩ | ⟨hlt, _, _⟩)
      · linarith
      · linarith
  · push Not at hd
    rw [abs_of_neg hd]
    constructor
    · intro h
      exact Or.inr ⟨hd, by linarith, by linarith⟩
    · rintro (⟨hge, _⟩ | ⟨_, _, h⟩)
      · linarith
      · linarith

/-- **Equivalence with the expanded stencil-coefficient inequalities (`explicit_ghost.tex`,
lines 138–140).** Under $0 \le A_{u-1, u-2}^k$, the two-branch ghost stability condition of lines
134–136 is algebraically equivalent to the expanded two-branch disjunction of lines 138–140. -/
theorem ghostRowL1_le_one_iff_expanded {dt dS r q σ SuPrev Su LPlus : ℝ}
    (hsub : 0 ≤ explicitSubDiag dt dS r q σ SuPrev) :
    ghostRowL1 dt dS r q σ SuPrev Su LPlus ≤ 1 ↔
      (dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) - (r - q) * SuPrev / (2 * dS)) ≤
        dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
          (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (r - q) * SuPrev / (2 * dS)) *
            ((Su - LPlus) / (LPlus - SuPrev))) ∧
       dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
          (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (r - q) * SuPrev / (2 * dS)) *
            ((Su - LPlus) / (LPlus - SuPrev))) ≤ 1) ∨
      (1 < dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
          (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (r - q) * SuPrev / (2 * dS)) *
            ((Su - LPlus) / (LPlus - SuPrev))) ∧
       dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
          (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (r - q) * SuPrev / (2 * dS)) *
            ((Su - LPlus) / (LPlus - SuPrev))) ≤
        2 - dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) - (r - q) * SuPrev / (2 * dS))) := by
  rw [ghostRowL1_le_one_iff_branches hsub]
  set a := dt * (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) - (r - q) * SuPrev / (2 * dS))
  set X := dt * (r + σ ^ 2 * SuPrev ^ 2 / dS ^ 2 +
    (σ ^ 2 * SuPrev ^ 2 / (2 * dS ^ 2) + (r - q) * SuPrev / (2 * dS)) *
      ((Su - LPlus) / (LPlus - SuPrev)))
  have ha : explicitSubDiag dt dS r q σ SuPrev = a := explicitSubDiag_def dt dS r q σ SuPrev
  have hd : bypassedDiagCoeff dt dS r q σ SuPrev Su LPlus = 1 - X := by
    rw [bypassedDiagCoeff_def, explicitDiag_def, explicitSuperDiag_def, ghostPenaltyRatio_def]
    dsimp only [X]
    ring
  rw [ha] at hsub ⊢
  rw [hd]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, _, h3⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- **Zero-rate ghost-point time-step threshold (`\label{eqn:explicit_step_rates0}`,
`explicit_ghost.tex`, line 145)**:
$$\delta t_{\max} = \frac{4 \delta S^2}{\sigma^2 S_{u - 1}^2
  \left(3 + \frac{S_u - L^+}{L^+ - S_{u - 1}}\right)}.$$ -/
noncomputable def ghostZeroRateThreshold (dS σ SuPrev Su LPlus : ℝ) : ℝ :=
  4 * dS ^ 2 / (σ ^ 2 * SuPrev ^ 2 * (3 + (Su - LPlus) / (LPlus - SuPrev)))

/-- Unfolding identity for `ghostZeroRateThreshold`. -/
theorem ghostZeroRateThreshold_def (dS σ SuPrev Su LPlus : ℝ) :
    ghostZeroRateThreshold dS σ SuPrev Su LPlus =
      4 * dS ^ 2 / (σ ^ 2 * SuPrev ^ 2 * (3 + (Su - LPlus) / (LPlus - SuPrev))) :=
  (rfl)

/-- Strict positivity of `ghostZeroRateThreshold` when $\delta S > 0$, $\sigma > 0$,
$S_{u - 1} > 0$, and $S_{u - 1} < L^+ \le S_u$. -/
theorem ghostZeroRateThreshold_pos {dS σ SuPrev Su LPlus : ℝ}
    (hdS : 0 < dS) (hσ : 0 < σ) (hSuPrev : 0 < SuPrev)
    (hgt : SuPrev < LPlus) (hle : LPlus ≤ Su) :
    0 < ghostZeroRateThreshold dS σ SuPrev Su LPlus := by
  have hγ : 0 ≤ (Su - LPlus) / (LPlus - SuPrev) := ghostPenaltyRatio_nonneg hgt hle
  rw [ghostZeroRateThreshold_def]
  exact div_pos (by positivity) (mul_pos (by positivity) (by linarith))

end Papers.arxiv_2308_04629
