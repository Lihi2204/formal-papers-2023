module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, Jan Nordström, "The
   crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
   scheme for IVPs", arXiv:2312.09772, https://arxiv.org/abs/2312.09772v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf and Jan Nordström,
"The crucial role of Lagrange multipliers in a space-time symmetry preserving discretization
scheme for IVPs", arXiv:2312.09772 (v1), https://arxiv.org/abs/2312.09772v1.
Original paper copyright (c) 2023 Alexander Rothkopf and Jan Nordström, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2312_09772/README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.FiniteDifferenceSBP
public import Papers.arxiv_2312_09772.ContinuumWorldline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete SBP Doubled-DOF Action, Time-Shift Identities, and Variational Stationarity

This module formalizes the discrete variational action and first-variation equations of Section 3
of Alexander Rothkopf and Jan Nordström, *"The crucial role of Lagrange multipliers in a
space-time symmetry preserving discretization scheme for IVPs"* (`arXiv:2312.09772v1`,
, lines 273–286):

1. **Endpoint grid indices and SAT-regularized discrete BVP action**: `lastGridIdx`
   (corresponding to $N_\gamma$ in 1-indexed notation), closed-grid endpoint evaluation, the
   single-branch SAT-regularized discrete world-line functional `discreteBvpTerm`, and its
   $p$-weighted nodewise quadrature identity `discreteBvpTerm_eq_sum`.
2. **8-multiplier discrete IVP action and time-shift laws**: `discreteIvpAction`
   ($\mathds{E}_{\mathrm{IVP}}$), clock-origin shift invariance when $t_i$ is co-shifted
   (`discreteIvpAction_time_shift_with_init`), and dynamical time-shift differences when $t_i$ is
   held fixed (`discreteIvpAction_time_shift_sub`).
3. **Variational critical-point predicate and exact algebraic stationarity equivalence**:
   `IsDiscreteIvpCriticalPoint`, explicit discrete gradients `discreteBvpGradT` and
   `discreteBvpGradX`, full directional derivative formulas `hasDerivAt_discreteBvpTerm` and
   `hasDerivAt_discreteIvpAction`, the 12-equation stationarity equivalence
   `isDiscreteIvpCriticalPoint_iff`, and the symmetric physical-limit reduction
   `isDiscreteIvpCriticalPoint_physical_iff`.

## Main declarations

* `Papers.arxiv_2312_09772.lastGridIdx`,
  `Papers.arxiv_2312_09772.val_lastGridIdx`,
  `Papers.arxiv_2312_09772.zero_ne_lastGridIdx`,
  `Papers.arxiv_2312_09772.closedGrid_apply_zero`,
  `Papers.arxiv_2312_09772.closedGrid_apply_lastGridIdx`.
* `Papers.arxiv_2312_09772.discreteBvpTerm`,
  `Papers.arxiv_2312_09772.discreteBvpTerm_eq_sum`,
  `Papers.arxiv_2312_09772.discreteIvpAction`,
  `Papers.arxiv_2312_09772.discreteIvpAction_time_shift_with_init`,
  `Papers.arxiv_2312_09772.discreteIvpAction_time_shift_sub`,
  `Papers.arxiv_2312_09772.discreteIvpAction_time_shift_sub_of_init_match`,
  `Papers.arxiv_2312_09772.discreteIvpAction_time_shift_sub_same_branch`.
* `Papers.arxiv_2312_09772.IsDiscreteIvpCriticalPoint`,
  `Papers.arxiv_2312_09772.discreteBvpGradT`,
  `Papers.arxiv_2312_09772.discreteBvpGradX`,
  `Papers.arxiv_2312_09772.hasDerivAt_discreteBvpTerm`,
  `Papers.arxiv_2312_09772.hasDerivAt_discreteIvpAction`,
  `Papers.arxiv_2312_09772.isDiscreteIvpCriticalPoint_iff`,
  `Papers.arxiv_2312_09772.isDiscreteIvpCriticalPoint_physical_iff`.

## Source correspondence

* `main.tex` (`arXiv:2312.09772v1`):
  - Section 3,  (lines 273–284): `lastGridIdx`, `discreteBvpTerm`,
    `discreteBvpTerm_eq_sum`, `discreteIvpAction`, `discreteIvpAction_time_shift_with_init`,
    `discreteIvpAction_time_shift_sub`, `IsDiscreteIvpCriticalPoint`, `discreteBvpGradT`,
    `discreteBvpGradX`, `hasDerivAt_discreteBvpTerm`, `hasDerivAt_discreteIvpAction`,
    `isDiscreteIvpCriticalPoint_iff`, `isDiscreteIvpCriticalPoint_physical_iff`.

## Formalization Notes

* Formalization note on Section 3 (, lines 277–282): Nordström's
  SAT-regularized temporal derivative $\bar{\mathds{D}}^{\mathrm{R}}_t \mathbf{t}_{1,2}$
  (`satInitialDiff p D ti t`) explicitly references $t_i$ at node $0$. Consequently, shifting
  $\mathbf{t}_{1,2} \mapsto \mathbf{t}_{1,2} + c_t$ with $t_i$ held fixed produces node-$0$ SAT
  penalty differences unless $x_1[1] = x_2[1]$ and $(\bar{\mathds{D}}^{\mathrm{R}}_t
  \mathbf{t}_1)[1] = (\bar{\mathds{D}}^{\mathrm{R}}_t \mathbf{t}_2)[1]$
  (`discreteIvpAction_time_shift_sub`, `discreteIvpAction_time_shift_sub_of_init_match`), whereas
  co-shifting $t_i \mapsto t_i + c_t$ leaves $\mathds{E}_{\mathrm{IVP}}$ strictly invariant for all
  branch configurations (`discreteIvpAction_time_shift_with_init`).
-/

@[expose] public section

namespace Papers.arxiv_2312_09772

open NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### Endpoint indices and general-potential discrete IVP action -/

section DiscreteAction

/-- Final grid index `N - 1 : Fin N` on an `N`-node world-line mesh, corresponding to the right
endpoint $N_\gamma$ in 1-indexed grid notation. -/
def lastGridIdx (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

/-- Definitional formula for `lastGridIdx`. -/
theorem lastGridIdx_def (N : ℕ) [NeZero N] :
    lastGridIdx N = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := rfl

@[simp, grind =]
theorem val_lastGridIdx (N : ℕ) [NeZero N] : (lastGridIdx N).1 = N - 1 := rfl

/-- On any grid with at least two nodes ($N \ge 2$), the initial index `0` and final index
`lastGridIdx N` are distinct. -/
theorem zero_ne_lastGridIdx {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (0 : Fin N) ≠ lastGridIdx N := by
  intro h
  have hval := congr_arg Fin.val h
  simp only [Fin.val_zero, val_lastGridIdx] at hval
  omega

/-- Symmetry form of `zero_ne_lastGridIdx`: `lastGridIdx N ≠ 0` when $N \ge 2$. -/
theorem lastGridIdx_ne_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    lastGridIdx N ≠ (0 : Fin N) :=
  (zero_ne_lastGridIdx hN).symm

/-- On a closed grid spanning $[\gamma_i, \gamma_f]$, evaluating at `0 : Fin N` gives $\gamma_i$. -/
theorem closedGrid_apply_zero {N : ℕ} [NeZero N] {γi γf : ℝ} {grid : Fin N → ℝ}
    (hG : IsClosedGrid γi γf grid) : grid 0 = γi := by
  rw [show (0 : Fin N) = ⟨0, hG.pos⟩ from Fin.ext (by simp)]
  exact hG.left_eq

/-- On a closed grid spanning $[\gamma_i, \gamma_f]$, evaluating at `lastGridIdx N` gives
$\gamma_f$. -/
theorem closedGrid_apply_lastGridIdx {N : ℕ} [NeZero N] {γi γf : ℝ} {grid : Fin N → ℝ}
    (hG : IsClosedGrid γi γf grid) : grid (lastGridIdx N) = γf := by
  rw [show lastGridIdx N = ⟨N - 1, by have := hG.two_le; omega⟩ from Fin.ext rfl]
  exact hG.right_eq

/-- Single-branch SAT-regularized discrete boundary-value action term
$\frac{1}{2}\big((\bar{\mathcal{D}}_t \mathbf{t})^T \mathrm{diag}(g_{00}(\mathbf{x})) P
(\bar{\mathcal{D}}_t \mathbf{t}) - (\bar{\mathcal{D}}_x \mathbf{x})^T P
(\bar{\mathcal{D}}_x \mathbf{x})\big)$, where $\bar{\mathcal{D}}_t = \mathrm{satInitialDiff}\;p\;D\;
t_i$ and $\bar{\mathcal{D}}_x = \mathrm{satInitialDiff}\;p\;D\;x_i$. -/
noncomputable def discreteBvpTerm {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) : ℝ :=
  let dt := satInitialDiff p D ti t
  let dx := satInitialDiff p D xi x
  2⁻¹ * (dt ⬝ᵥ (Matrix.diagonal (fun k ↦ effectiveMetricG00 c m V (x k)) *ᵥ
      (Matrix.diagonal p *ᵥ dt)) -
    dx ⬝ᵥ (Matrix.diagonal p *ᵥ dx))

/-- Definitional formula for `discreteBvpTerm`. -/
theorem discreteBvpTerm_def {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) :
    discreteBvpTerm c m V p D ti xi t x =
      let dt := satInitialDiff p D ti t
      let dx := satInitialDiff p D xi x
      2⁻¹ * (dt ⬝ᵥ (Matrix.diagonal (fun k ↦ effectiveMetricG00 c m V (x k)) *ᵥ
          (Matrix.diagonal p *ᵥ dt)) -
        dx ⬝ᵥ (Matrix.diagonal p *ᵥ dx)) := rfl

@[simp, grind =]
theorem discreteBvpTerm_zero_potential {N : ℕ} (c m : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) :
    discreteBvpTerm c m 0 p D ti xi t x =
      2⁻¹ * (c ^ 2 * (satInitialDiff p D ti t ⬝ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D ti t)) -
        satInitialDiff p D xi x ⬝ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D xi x)) := by
  rw [discreteBvpTerm_def]
  simp only [effectiveMetricG00_zero, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nodewise quadrature expansion of `discreteBvpTerm` as the $p$-weighted sum of `bvpLagrangian`
evaluated on the SAT-regularized discrete derivatives. -/
theorem discreteBvpTerm_eq_sum {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) :
    discreteBvpTerm c m V p D ti xi t x =
      ∑ k : Fin N, p k * bvpLagrangian c m V
        (satInitialDiff p D ti t k) (x k) (satInitialDiff p D xi x k) := by
  rw [discreteBvpTerm_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, bvpLagrangian_def,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mulVec_add_const_of_mulVec_one_eq_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0) (u : Fin N → ℝ) (a : ℝ) :
    D *ᵥ (fun k ↦ u k + a) = D *ᵥ u := by
  rw [show (fun k : Fin N ↦ u k + a) = u + a • (fun _ : Fin N ↦ (1 : ℝ)) by ext; simp,
    Matrix.mulVec_add, Matrix.mulVec_smul, hD1, smul_zero, add_zero]

private lemma satInitialDiff_time_shift_with_init {N : ℕ} (p : Fin N → ℝ)
    {D : Matrix (Fin N) (Fin N) ℝ} (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti : ℝ) (t : Fin N → ℝ) (ct : ℝ) :
    satInitialDiff p D (ti + ct) (fun k ↦ t k + ct) = satInitialDiff p D ti t := by
  ext i
  rw [satInitialDiff_apply, satInitialDiff_apply, mulVec_add_const_of_mulVec_one_eq_zero hD1]
  congr 1; split_ifs <;> ring

/-- Co-shifting $\mathbf{t} \mapsto \mathbf{t} + c_t$ and $t_i \mapsto t_i + c_t$ leaves
`discreteBvpTerm` invariant whenever $D\mathbf{1} = 0$. -/
theorem discreteBvpTerm_time_shift_with_init {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) {D : Matrix (Fin N) (Fin N) ℝ} (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti xi : ℝ) (t x : Fin N → ℝ) (ct : ℝ) :
    discreteBvpTerm c m V p D (ti + ct) xi (fun k ↦ t k + ct) x =
      discreteBvpTerm c m V p D ti xi t x := by
  rw [discreteBvpTerm_def, discreteBvpTerm_def, satInitialDiff_time_shift_with_init p hD1]

/-- The 8-multiplier discrete doubled-degree-of-freedom IVP action $\mathds{E}_{\mathrm{IVP}}$,
combining the forward-minus-backward `discreteBvpTerm` difference with four
initial-condition multipliers `lam 0`..`lam 3` ($\lambda_1, \dots, \lambda_4$) at index `0` and
four connecting multipliers `lam 4`..`lam 7` ($\lambda_5, \dots, \lambda_8$) at `lastGridIdx N`. -/
noncomputable def discreteIvpAction {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) : ℝ :=
  discreteBvpTerm c m V p D ti xi t1 x1 - discreteBvpTerm c m V p D ti xi t2 x2 +
    lam 0 * (t1 0 - ti) + lam 1 * ((D *ᵥ t1) 0 - tDoti) +
    lam 2 * (x1 0 - xi) + lam 3 * ((D *ᵥ x1) 0 - xDoti) +
    lam 4 * (t1 (lastGridIdx N) - t2 (lastGridIdx N)) +
    lam 5 * ((D *ᵥ t1) (lastGridIdx N) - (D *ᵥ t2) (lastGridIdx N)) +
    lam 6 * (x1 (lastGridIdx N) - x2 (lastGridIdx N)) +
    lam 7 * ((D *ᵥ x1) (lastGridIdx N) - (D *ᵥ x2) (lastGridIdx N))

/-- Definitional formula for `discreteIvpAction`. -/
theorem discreteIvpAction_def {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam =
      discreteBvpTerm c m V p D ti xi t1 x1 - discreteBvpTerm c m V p D ti xi t2 x2 +
        lam 0 * (t1 0 - ti) + lam 1 * ((D *ᵥ t1) 0 - tDoti) +
        lam 2 * (x1 0 - xi) + lam 3 * ((D *ᵥ x1) 0 - xDoti) +
        lam 4 * (t1 (lastGridIdx N) - t2 (lastGridIdx N)) +
        lam 5 * ((D *ᵥ t1) (lastGridIdx N) - (D *ᵥ t2) (lastGridIdx N)) +
        lam 6 * (x1 (lastGridIdx N) - x2 (lastGridIdx N)) +
        lam 7 * ((D *ᵥ x1) (lastGridIdx N) - (D *ᵥ x2) (lastGridIdx N)) := rfl

@[simp, grind =]
theorem discreteIvpAction_zero_lam {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) :
    discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 0 =
      discreteBvpTerm c m V p D ti xi t1 x1 - discreteBvpTerm c m V p D ti xi t2 x2 := by
  simp [discreteIvpAction_def]

/-- At identical forward and backward branches with zero multipliers, `discreteIvpAction` vanishes.
-/
@[grind =]
theorem discreteIvpAction_same_branch_zero_lam {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t x : Fin N → ℝ) :
    discreteIvpAction c m V p D ti tDoti xi xDoti t x t x 0 = 0 := by
  simp

/-- When all eight discrete initial and connecting conditions hold, `discreteIvpAction` reduces to
the difference of the forward and backward `discreteBvpTerm` values. -/
theorem discreteIvpAction_eq_sub_of_constraints {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    {ti tDoti xi xDoti : ℝ} {t1 x1 t2 x2 : Fin N → ℝ} (lam : Fin 8 → ℝ)
    (ht_i : t1 0 = ti) (htd_i : (D *ᵥ t1) 0 = tDoti)
    (hx_i : x1 0 = xi) (hxd_i : (D *ᵥ x1) 0 = xDoti)
    (ht_f : t1 (lastGridIdx N) = t2 (lastGridIdx N))
    (htd_f : (D *ᵥ t1) (lastGridIdx N) = (D *ᵥ t2) (lastGridIdx N))
    (hx_f : x1 (lastGridIdx N) = x2 (lastGridIdx N))
    (hxd_f : (D *ᵥ x1) (lastGridIdx N) = (D *ᵥ x2) (lastGridIdx N)) :
    discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam =
      discreteBvpTerm c m V p D ti xi t1 x1 - discreteBvpTerm c m V p D ti xi t2 x2 := by
  simp [discreteIvpAction_def, ht_i, htd_i, hx_i, hxd_i, ht_f, htd_f, hx_f, hxd_f]

/-- **Exact clock-origin shift invariance of `discreteIvpAction`.** When $D\mathbf{1} = 0$,
simultaneously shifting $\mathbf{t}_{1,2} \mapsto \mathbf{t}_{1,2} + c_t$ and the initial time datum
$t_i \mapsto t_i + c_t$ leaves $\mathds{E}_{\mathrm{IVP}}$ strictly invariant for all $\lambda$. -/
theorem discreteIvpAction_time_shift_with_init {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) {D : Matrix (Fin N) (Fin N) ℝ} (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    discreteIvpAction c m V p D (ti + ct) tDoti xi xDoti
        (fun k ↦ t1 k + ct) x1 (fun k ↦ t2 k + ct) x2 lam =
      discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam := by
  simp only [discreteIvpAction_def, discreteBvpTerm_time_shift_with_init c m V p hD1,
    mulVec_add_const_of_mulVec_one_eq_zero hD1]
  ring

private lemma discreteBvpTerm_time_shift_sub {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    {p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hp0 : p 0 ≠ 0) (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti xi : ℝ) (t x : Fin N → ℝ) (ct : ℝ) :
    discreteBvpTerm c m V p D ti xi (fun k ↦ t k + ct) x -
      discreteBvpTerm c m V p D ti xi t x =
      effectiveMetricG00 c m V (x 0) * satInitialDiff p D ti t 0 * ct +
        2⁻¹ * (p 0)⁻¹ * effectiveMetricG00 c m V (x 0) * ct ^ 2 := by
  rw [discreteBvpTerm_eq_sum, discreteBvpTerm_eq_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (0 : Fin N)]
  · simp only [bvpLagrangian_def, satInitialDiff_apply, mulVec_add_const_of_mulVec_one_eq_zero hD1,
      Fin.val_zero, ↓reduceIte]
    have hp_inv : p 0 * (p 0)⁻¹ = 1 := mul_inv_cancel₀ hp0
    calc
      p 0 * (2⁻¹ * (effectiveMetricG00 c m V (x 0) *
          ((D *ᵥ t) 0 + (p 0)⁻¹ * (t 0 + ct - ti)) ^ 2 - satInitialDiff p D xi x 0 ^ 2)) -
        p 0 * (2⁻¹ * (effectiveMetricG00 c m V (x 0) *
          ((D *ᵥ t) 0 + (p 0)⁻¹ * (t 0 - ti)) ^ 2 - satInitialDiff p D xi x 0 ^ 2))
        = (p 0 * (p 0)⁻¹) * effectiveMetricG00 c m V (x 0) *
            ((D *ᵥ t) 0 + (p 0)⁻¹ * (t 0 - ti)) * ct +
          (p 0 * (p 0)⁻¹) * (2⁻¹ * (p 0)⁻¹ * effectiveMetricG00 c m V (x 0) * ct ^ 2) := by ring
      _ = effectiveMetricG00 c m V (x 0) * satInitialDiff p D ti t 0 * ct +
            2⁻¹ * (p 0)⁻¹ * effectiveMetricG00 c m V (x 0) * ct ^ 2 := by
          rw [hp_inv, satInitialDiff_apply]; simp only [Fin.val_zero, ↓reduceIte]; ring
  · intro k _ hk0
    simp [bvpLagrangian_def, satInitialDiff_apply, mulVec_add_const_of_mulVec_one_eq_zero hD1,
      show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h)]
  · exact fun h ↦ absurd (Finset.mem_univ (0 : Fin N)) h

/-- **Dynamical time-shift difference formula for `discreteIvpAction`.** When $p_0 \neq 0$ and
$D\mathbf{1} = 0$, shifting $\mathbf{t}_1 \mapsto \mathbf{t}_1 + c_t$ and $\mathbf{t}_2 \mapsto
\mathbf{t}_2 + c_t$ with $t_i$ held fixed changes $\mathds{E}_{\mathrm{IVP}}$ by $\lambda_1 c_t$
plus the node-$0$ SAT initial-penalty difference between the two branches. -/
theorem discreteIvpAction_time_shift_sub {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    {p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hp0 : p 0 ≠ 0) (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    discreteIvpAction c m V p D ti tDoti xi xDoti
        (fun k ↦ t1 k + ct) x1 (fun k ↦ t2 k + ct) x2 lam -
      discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam =
      lam 0 * ct +
        (effectiveMetricG00 c m V (x1 0) * satInitialDiff p D ti t1 0 -
          effectiveMetricG00 c m V (x2 0) * satInitialDiff p D ti t2 0) * ct +
        2⁻¹ * (p 0)⁻¹ *
          (effectiveMetricG00 c m V (x1 0) - effectiveMetricG00 c m V (x2 0)) * ct ^ 2 := by
  have hb1 := discreteBvpTerm_time_shift_sub c m V hp0 hD1 ti xi t1 x1 ct
  have hb2 := discreteBvpTerm_time_shift_sub c m V hp0 hD1 ti xi t2 x2 ct
  simp only [discreteIvpAction_def, mulVec_add_const_of_mulVec_one_eq_zero hD1]
  linarith

/-- When $x_1[0] = x_2[0]$ and the SAT temporal derivatives match at node $0$, the SAT penalty
terms cancel between branches and shifting $\mathbf{t}_{1,2} \mapsto \mathbf{t}_{1,2} + c_t$ changes
`discreteIvpAction` by $\lambda_1 c_t = \mathrm{lam}\;0 \cdot c_t$. -/
theorem discreteIvpAction_time_shift_sub_of_init_match {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    {p : Fin N → ℝ} {D : Matrix (Fin N) (Fin N) ℝ}
    (hp0 : p 0 ≠ 0) (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti tDoti xi xDoti : ℝ) {t1 x1 t2 x2 : Fin N → ℝ} (lam : Fin 8 → ℝ) (ct : ℝ)
    (hx0 : x1 0 = x2 0) (hdt0 : satInitialDiff p D ti t1 0 = satInitialDiff p D ti t2 0) :
    discreteIvpAction c m V p D ti tDoti xi xDoti
        (fun k ↦ t1 k + ct) x1 (fun k ↦ t2 k + ct) x2 lam -
      discreteIvpAction c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam =
      lam 0 * ct := by
  rw [discreteIvpAction_time_shift_sub c m V hp0 hD1, hx0, hdt0]; ring

/-- Along any coincident trajectory $(\mathbf{t}, \mathbf{x}, \mathbf{t}, \mathbf{x})$ with
$D\mathbf{1} = 0$, shifting $\mathbf{t} \mapsto \mathbf{t} + c_t$ with $t_i$ held fixed changes
`discreteIvpAction` by $\lambda_1 c_t = \mathrm{lam}\;0 \cdot c_t$. -/
theorem discreteIvpAction_time_shift_sub_same_branch {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) {D : Matrix (Fin N) (Fin N) ℝ} (hD1 : D *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (ti tDoti xi xDoti : ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) (ct : ℝ) :
    discreteIvpAction c m V p D ti tDoti xi xDoti
        (fun k ↦ t k + ct) x (fun k ↦ t k + ct) x lam -
      discreteIvpAction c m V p D ti tDoti xi xDoti t x t x lam =
      lam 0 * ct := by
  simp only [discreteIvpAction_def, sub_self, zero_add, mulVec_add_const_of_mulVec_one_eq_zero hD1]
  ring

end DiscreteAction

/-! ### Variational critical points and algebraic stationarity equivalence -/

section CriticalPoint

/-- Variational critical-point predicate for `discreteIvpAction`: all directional derivatives along
arbitrary path perturbations $(\delta\mathbf{t}_1, \delta\mathbf{x}_1, \delta\mathbf{t}_2,
\delta\mathbf{x}_2)$ and multiplier perturbations $\delta\lambda$ vanish at $\varepsilon = 0$. -/
def IsDiscreteIvpCriticalPoint {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) : Prop :=
  ∀ (δt1 δx1 δt2 δx2 : Fin N → ℝ) (δlam : Fin 8 → ℝ),
    HasDerivAt
      (fun ε : ℝ ↦ discreteIvpAction c m V p D ti tDoti xi xDoti
        (t1 + ε • δt1) (x1 + ε • δx1) (t2 + ε • δt2) (x2 + ε • δx2) (lam + ε • δlam))
      0 0

/-- Definitional formula for `IsDiscreteIvpCriticalPoint`. -/
theorem isDiscreteIvpCriticalPoint_def {N : ℕ} [NeZero N] (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam =
      ∀ (δt1 δx1 δt2 δx2 : Fin N → ℝ) (δlam : Fin 8 → ℝ),
        HasDerivAt
          (fun ε : ℝ ↦ discreteIvpAction c m V p D ti tDoti xi xDoti
            (t1 + ε • δt1) (x1 + ε • δx1) (t2 + ε • δt2) (x2 + ε • δx2) (lam + ε • δlam))
          0 0 := rfl

/-- Gradient vector of `discreteBvpTerm` with respect to the discrete temporal coordinate
$\mathbf{t}$: $\nabla_{\mathbf{t}} E_{\mathrm{BVP}}^{\mathrm{disc}} =
\bar{D}^T P \big(g_{00}(\mathbf{x}) \circ \bar{\mathcal{D}}_t(\mathbf{t})\big)$. -/
noncomputable def discreteBvpGradT {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti : ℝ) (t x : Fin N → ℝ) : Fin N → ℝ :=
  (satInitialMatrix p D)ᵀ *ᵥ
    (Matrix.diagonal p *ᵥ (fun k ↦ effectiveMetricG00 c m V (x k) * satInitialDiff p D ti t k))

/-- Definitional formula for `discreteBvpGradT`. -/
theorem discreteBvpGradT_def {N : ℕ} (c m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti : ℝ) (t x : Fin N → ℝ) :
    discreteBvpGradT c m V p D ti t x =
      (satInitialMatrix p D)ᵀ *ᵥ
        (Matrix.diagonal p *ᵥ
          (fun k ↦ effectiveMetricG00 c m V (x k) * satInitialDiff p D ti t k)) := rfl

@[simp, grind =]
theorem discreteBvpGradT_zero_potential {N : ℕ} (c m : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti : ℝ) (t x : Fin N → ℝ) :
    discreteBvpGradT c m 0 p D ti t x =
      c ^ 2 • ((satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D ti t)) := by
  rw [discreteBvpGradT_def,
    show (fun k ↦ effectiveMetricG00 c m 0 (x k) * satInitialDiff p D ti t k) =
      c ^ 2 • satInitialDiff p D ti t by ext; simp [effectiveMetricG00_zero],
    Matrix.mulVec_smul, Matrix.mulVec_smul]

/-- Gradient vector of `discreteBvpTerm` with respect to the discrete spatial coordinate
$\mathbf{x}$: $\nabla_{\mathbf{x}} E_{\mathrm{BVP}}^{\mathrm{disc}} =
p \circ \frac{V'(\mathbf{x})}{m} \circ (\bar{\mathcal{D}}_t \mathbf{t})^2 -
\bar{D}^T P (\bar{\mathcal{D}}_x \mathbf{x})$. -/
noncomputable def discreteBvpGradX {N : ℕ} (m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) : Fin N → ℝ :=
  (fun k ↦ p k * (deriv V (x k) / m) * (satInitialDiff p D ti t k) ^ 2) -
    (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D xi x)

/-- Definitional formula for `discreteBvpGradX`. -/
theorem discreteBvpGradX_def {N : ℕ} (m : ℝ) (V : ℝ → ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) :
    discreteBvpGradX m V p D ti xi t x =
      (fun k ↦ p k * (deriv V (x k) / m) * (satInitialDiff p D ti t k) ^ 2) -
        (satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D xi x) := rfl

@[simp, grind =]
theorem discreteBvpGradX_zero_potential {N : ℕ} (m : ℝ)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x : Fin N → ℝ) :
    discreteBvpGradX m 0 p D ti xi t x =
      -((satInitialMatrix p D)ᵀ *ᵥ (Matrix.diagonal p *ᵥ satInitialDiff p D xi x)) := by
  rw [discreteBvpGradX_def]
  have hzero : (fun k : Fin N ↦ p k * (deriv (0 : ℝ → ℝ) (x k) / m) *
      (satInitialDiff p D ti t k) ^ 2) = 0 := by
    ext k
    change p k * (deriv (fun _ : ℝ ↦ (0 : ℝ)) (x k) / m) * (satInitialDiff p D ti t k) ^ 2 = 0
    simp
  rw [hzero, zero_sub]

private lemma satInitialDiff_add_smul_apply {N : ℕ} (p : Fin N → ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) (uInit : ℝ) (u δu : Fin N → ℝ) (ε : ℝ) (k : Fin N) :
    satInitialDiff p D uInit (u + ε • δu) k =
      satInitialDiff p D uInit u k + ε * (satInitialMatrix p D *ᵥ δu) k := by
  have hsub := congr_fun (satInitialDiff_sub_eq_satInitialMatrix_mulVec p D uInit (u + ε • δu) u) k
  rw [add_sub_cancel_left, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub
  linarith

/-- Directional derivative formula for `discreteBvpTerm` along any perturbation $(\delta\mathbf{t},
\delta\mathbf{x})$ when $V$ is differentiable on $\mathbb{R}$. -/
theorem hasDerivAt_discreteBvpTerm {N : ℕ} (c m : ℝ) {V : ℝ → ℝ} (hV : Differentiable ℝ V)
    (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (ti xi : ℝ) (t x δt δx : Fin N → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ discreteBvpTerm c m V p D ti xi (t + ε • δt) (x + ε • δx))
      (discreteBvpGradT c m V p D ti t x ⬝ᵥ δt +
        discreteBvpGradX m V p D ti xi t x ⬝ᵥ δx) 0 := by
  let dt := satInitialDiff p D ti t
  let dx := satInitialDiff p D xi x
  let dδt := satInitialMatrix p D *ᵥ δt
  let dδx := satInitialMatrix p D *ᵥ δx
  have hsum_eq :
      (fun ε : ℝ ↦ discreteBvpTerm c m V p D ti xi (t + ε • δt) (x + ε • δx)) =
        ∑ k : Fin N, fun ε : ℝ ↦ p k * (2⁻¹ *
          (effectiveMetricG00 c m V (x k + ε * δx k) * (dt k + ε * dδt k) ^ 2 -
            (dx k + ε * dδx k) ^ 2)) := by
    ext ε
    rw [discreteBvpTerm_eq_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bvpLagrangian_def, satInitialDiff_add_smul_apply, satInitialDiff_add_smul_apply]
    rfl
  rw [hsum_eq]
  have hterm : ∀ k : Fin N, HasDerivAt
      (fun ε : ℝ ↦ p k * (2⁻¹ *
        (effectiveMetricG00 c m V (x k + ε * δx k) * (dt k + ε * dδt k) ^ 2 -
          (dx k + ε * dδx k) ^ 2)))
      (p k * (effectiveMetricG00 c m V (x k) * dt k * dδt k +
        (deriv V (x k) / m) * (dt k) ^ 2 * δx k - dx k * dδx k)) 0 := by
    intro k
    have hlin_x : HasDerivAt (fun ε : ℝ ↦ x k + ε * δx k) (δx k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (δx k)).const_add (x k)).congr_deriv (by ring)
    have hcomp : HasDerivAt (fun ε : ℝ ↦ V (x k + ε * δx k)) (deriv V (x k) * δx k) 0 :=
      ((hV (x k + (0 : ℝ) * δx k)).hasDerivAt.comp (0 : ℝ) hlin_x).congr_deriv (by simp)
    have hg : HasDerivAt (fun ε : ℝ ↦ effectiveMetricG00 c m V (x k + ε * δx k))
        ((2 * (deriv V (x k) * δx k)) / m) 0 := by
      rw [show (fun ε : ℝ ↦ effectiveMetricG00 c m V (x k + ε * δx k)) =
          fun ε : ℝ ↦ c ^ 2 + (2 * V (x k + ε * δx k)) / m by ext; rw [effectiveMetricG00_def]]
      exact ((hcomp.const_mul 2).div_const m).const_add (c ^ 2)
    have htd : HasDerivAt (fun ε : ℝ ↦ (dt k + ε * dδt k) ^ 2) (2 * dt k * dδt k) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (dδt k)).const_add (dt k)).congr_deriv (by ring)
        |>.pow 2).congr_deriv (by push_cast; ring)
    have hxd : HasDerivAt (fun ε : ℝ ↦ (dx k + ε * dδx k) ^ 2) (2 * dx k * dδx k) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (dδx k)).const_add (dx k)).congr_deriv (by ring)
        |>.pow 2).congr_deriv (by push_cast; ring)
    refine ((((hg.mul htd).sub hxd).const_mul (2⁻¹)).const_mul (p k)).congr_deriv ?_
    simp only [zero_mul, add_zero, div_eq_mul_inv]; ring
  refine (HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k).congr_deriv ?_
  have hgt : discreteBvpGradT c m V p D ti t x ⬝ᵥ δt =
      ∑ k : Fin N, p k * (effectiveMetricG00 c m V (x k) * dt k * dδt k) := by
    rw [discreteBvpGradT_def, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, dt, dδt]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgx : discreteBvpGradX m V p D ti xi t x ⬝ᵥ δx =
      ∑ k : Fin N, (p k * (deriv V (x k) / m) * (dt k) ^ 2 * δx k - p k * dx k * dδx k) := by
    rw [discreteBvpGradX_def, sub_dotProduct, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, ← Finset.sum_sub_distrib, dt, dx, dδx]
  rw [hgt, hgx, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_bilinear_perturbation (a da b db : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ (a + ε * da) * (b + ε * db)) (da * b + a * db) 0 := by
  have ha : HasDerivAt (fun ε : ℝ ↦ a + ε * da) da 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const da).const_add a).congr_deriv (by ring)
  have hb : HasDerivAt (fun ε : ℝ ↦ b + ε * db) db 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const db).const_add b).congr_deriv (by ring)
  exact (ha.mul hb).congr_deriv (by simp [mul_comm])

private lemma transpose_mulVec_single_dotProduct {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ)
    (k : Fin N) (v : Fin N → ℝ) :
    (Dᵀ *ᵥ Pi.single k 1) ⬝ᵥ v = (D *ᵥ v) k := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, single_dotProduct, one_mul]

/-- Full directional derivative formula for `discreteIvpAction` along arbitrary perturbations
$(\delta\mathbf{t}_1, \delta\mathbf{x}_1, \delta\mathbf{t}_2, \delta\mathbf{x}_2, \delta\lambda)$
when $V$ is differentiable on $\mathbb{R}$. -/
theorem hasDerivAt_discreteIvpAction {N : ℕ} [NeZero N] (c m : ℝ) {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ)
    (δt1 δx1 δt2 δx2 : Fin N → ℝ) (δlam : Fin 8 → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ discreteIvpAction c m V p D ti tDoti xi xDoti
        (t1 + ε • δt1) (x1 + ε • δx1) (t2 + ε • δt2) (x2 + ε • δx2) (lam + ε • δlam))
      ((discreteBvpGradT c m V p D ti t1 x1 +
          lam 0 • Pi.single 0 1 + lam 1 • (Dᵀ *ᵥ Pi.single 0 1) +
          lam 4 • Pi.single (lastGridIdx N) 1 +
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) ⬝ᵥ δt1 +
        (-discreteBvpGradT c m V p D ti t2 x2 -
          lam 4 • Pi.single (lastGridIdx N) 1 -
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) ⬝ᵥ δt2 +
        (discreteBvpGradX m V p D ti xi t1 x1 +
          lam 2 • Pi.single 0 1 + lam 3 • (Dᵀ *ᵥ Pi.single 0 1) +
          lam 6 • Pi.single (lastGridIdx N) 1 +
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) ⬝ᵥ δx1 +
        (-discreteBvpGradX m V p D ti xi t2 x2 -
          lam 6 • Pi.single (lastGridIdx N) 1 -
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1)) ⬝ᵥ δx2 +
        (δlam 0 * (t1 0 - ti) + δlam 1 * ((D *ᵥ t1) 0 - tDoti) +
          δlam 2 * (x1 0 - xi) + δlam 3 * ((D *ᵥ x1) 0 - xDoti) +
          δlam 4 * (t1 (lastGridIdx N) - t2 (lastGridIdx N)) +
          δlam 5 * ((D *ᵥ t1) (lastGridIdx N) - (D *ᵥ t2) (lastGridIdx N)) +
          δlam 6 * (x1 (lastGridIdx N) - x2 (lastGridIdx N)) +
          δlam 7 * ((D *ᵥ x1) (lastGridIdx N) - (D *ᵥ x2) (lastGridIdx N)))) 0 := by
  let kN := lastGridIdx N
  have hact : (fun ε : ℝ ↦ discreteIvpAction c m V p D ti tDoti xi xDoti
      (t1 + ε • δt1) (x1 + ε • δx1) (t2 + ε • δt2) (x2 + ε • δx2) (lam + ε • δlam)) =
      fun ε : ℝ ↦
        (discreteBvpTerm c m V p D ti xi (t1 + ε • δt1) (x1 + ε • δx1) -
          discreteBvpTerm c m V p D ti xi (t2 + ε • δt2) (x2 + ε • δx2)) +
        (lam 0 + ε * δlam 0) * ((t1 0 - ti) + ε * δt1 0) +
        (lam 1 + ε * δlam 1) * (((D *ᵥ t1) 0 - tDoti) + ε * (D *ᵥ δt1) 0) +
        (lam 2 + ε * δlam 2) * ((x1 0 - xi) + ε * δx1 0) +
        (lam 3 + ε * δlam 3) * (((D *ᵥ x1) 0 - xDoti) + ε * (D *ᵥ δx1) 0) +
        (lam 4 + ε * δlam 4) * ((t1 kN - t2 kN) + ε * (δt1 kN - δt2 kN)) +
        (lam 5 + ε * δlam 5) *
          (((D *ᵥ t1) kN - (D *ᵥ t2) kN) + ε * ((D *ᵥ δt1) kN - (D *ᵥ δt2) kN)) +
        (lam 6 + ε * δlam 6) * ((x1 kN - x2 kN) + ε * (δx1 kN - δx2 kN)) +
        (lam 7 + ε * δlam 7) *
          (((D *ᵥ x1) kN - (D *ᵥ x2) kN) + ε * ((D *ᵥ δx1) kN - (D *ᵥ δx2) kN)) := by
    ext ε
    simp only [discreteIvpAction_def, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, kN]
    ring
  rw [hact]
  have hbvp := (hasDerivAt_discreteBvpTerm c m hV p D ti xi t1 x1 δt1 δx1).sub
    (hasDerivAt_discreteBvpTerm c m hV p D ti xi t2 x2 δt2 δx2)
  have hm0 := hasDerivAt_bilinear_perturbation (lam 0) (δlam 0) (t1 0 - ti) (δt1 0)
  have hm1 := hasDerivAt_bilinear_perturbation (lam 1) (δlam 1) ((D *ᵥ t1) 0 - tDoti) ((D *ᵥ δt1) 0)
  have hm2 := hasDerivAt_bilinear_perturbation (lam 2) (δlam 2) (x1 0 - xi) (δx1 0)
  have hm3 := hasDerivAt_bilinear_perturbation (lam 3) (δlam 3) ((D *ᵥ x1) 0 - xDoti) ((D *ᵥ δx1) 0)
  have hm4 := hasDerivAt_bilinear_perturbation (lam 4) (δlam 4) (t1 kN - t2 kN) (δt1 kN - δt2 kN)
  have hm5 := hasDerivAt_bilinear_perturbation (lam 5) (δlam 5)
    ((D *ᵥ t1) kN - (D *ᵥ t2) kN) ((D *ᵥ δt1) kN - (D *ᵥ δt2) kN)
  have hm6 := hasDerivAt_bilinear_perturbation (lam 6) (δlam 6) (x1 kN - x2 kN) (δx1 kN - δx2 kN)
  have hm7 := hasDerivAt_bilinear_perturbation (lam 7) (δlam 7)
    ((D *ᵥ x1) kN - (D *ᵥ x2) kN) ((D *ᵥ δx1) kN - (D *ᵥ δx2) kN)
  refine ((((((((hbvp.add hm0).add hm1).add hm2).add hm3).add hm4).add hm5).add hm6).add hm7
    |>.congr_deriv ?_)
  simp only [add_dotProduct, sub_dotProduct, neg_dotProduct, smul_dotProduct, single_dotProduct,
    transpose_mulVec_single_dotProduct, smul_eq_mul, one_mul, kN]
  ring

private lemma eq_zero_of_dotProduct_single_eq_zero {N : ℕ} {v : Fin N → ℝ}
    (hv : ∀ k : Fin N, v ⬝ᵥ Pi.single k 1 = 0) : v = 0 := by
  ext k; simpa using hv k

/-- **Exact algebraic characterization of `IsDiscreteIvpCriticalPoint`.** For any differentiable
potential $V$, $(\mathbf{t}_1, \mathbf{x}_1, \mathbf{t}_2, \mathbf{x}_2, \lambda)$ is a variational
critical point of `discreteIvpAction` if and only if all 8 initial and connecting constraints hold
together with the 4 discrete Euler–Lagrange gradient stationarity equations. -/
theorem isDiscreteIvpCriticalPoint_iff {N : ℕ} [NeZero N] (c m : ℝ) {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t1 x1 t2 x2 : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t1 x1 t2 x2 lam ↔
      t1 0 = ti ∧
      (D *ᵥ t1) 0 = tDoti ∧
      x1 0 = xi ∧
      (D *ᵥ x1) 0 = xDoti ∧
      t1 (lastGridIdx N) = t2 (lastGridIdx N) ∧
      (D *ᵥ t1) (lastGridIdx N) = (D *ᵥ t2) (lastGridIdx N) ∧
      x1 (lastGridIdx N) = x2 (lastGridIdx N) ∧
      (D *ᵥ x1) (lastGridIdx N) = (D *ᵥ x2) (lastGridIdx N) ∧
      discreteBvpGradT c m V p D ti t1 x1 +
          lam 0 • Pi.single 0 1 + lam 1 • (Dᵀ *ᵥ Pi.single 0 1) +
          lam 4 • Pi.single (lastGridIdx N) 1 +
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 ∧
      -discreteBvpGradT c m V p D ti t2 x2 -
          lam 4 • Pi.single (lastGridIdx N) 1 -
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 ∧
      discreteBvpGradX m V p D ti xi t1 x1 +
          lam 2 • Pi.single 0 1 + lam 3 • (Dᵀ *ᵥ Pi.single 0 1) +
          lam 6 • Pi.single (lastGridIdx N) 1 +
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 ∧
      -discreteBvpGradX m V p D ti xi t2 x2 -
          lam 6 • Pi.single (lastGridIdx N) 1 -
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 := by
  rw [isDiscreteIvpCriticalPoint_def]
  constructor
  · intro hcrit
    have hpair := fun δt1 δx1 δt2 δx2 δlam ↦
      (hasDerivAt_discreteIvpAction c m hV p D ti tDoti xi xDoti t1 x1 t2 x2 lam
        δt1 δx1 δt2 δx2 δlam).unique (hcrit δt1 δx1 δt2 δx2 δlam)
    have hlam_i := fun i : Fin 8 ↦ hpair 0 0 0 0 (Pi.single i 1)
    refine ⟨sub_eq_zero.mp (by simpa using hlam_i 0),
      sub_eq_zero.mp (by simpa using hlam_i 1),
      sub_eq_zero.mp (by simpa using hlam_i 2),
      sub_eq_zero.mp (by simpa using hlam_i 3),
      sub_eq_zero.mp (by simpa using hlam_i 4),
      sub_eq_zero.mp (by simpa using hlam_i 5),
      sub_eq_zero.mp (by simpa using hlam_i 6),
      sub_eq_zero.mp (by simpa using hlam_i 7),
      eq_zero_of_dotProduct_single_eq_zero fun k ↦ by simpa using hpair (Pi.single k 1) 0 0 0 0,
      eq_zero_of_dotProduct_single_eq_zero fun k ↦ by simpa using hpair 0 0 (Pi.single k 1) 0 0,
      eq_zero_of_dotProduct_single_eq_zero fun k ↦ by simpa using hpair 0 (Pi.single k 1) 0 0 0,
      eq_zero_of_dotProduct_single_eq_zero fun k ↦ by simpa using hpair 0 0 0 (Pi.single k 1) 0⟩
  · rintro ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hg1, hg2, hg3, hg4⟩ δt1 δx1 δt2 δx2 δlam
    refine (hasDerivAt_discreteIvpAction c m hV p D ti tDoti xi xDoti t1 x1 t2 x2 lam
      δt1 δx1 δt2 δx2 δlam).congr_deriv ?_
    rw [hg1, hg2, hg3, hg4, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
    simp

/-- **Symmetric physical critical-point reduction.** For differentiable $V$, a coincident
configuration $(\mathbf{t}, \mathbf{x}, \mathbf{t}, \mathbf{x}, \lambda)$ is a critical point with
vanishing initial multipliers `lam 0 = lam 1 = lam 2 = lam 3 = 0` if and only if $(\mathbf{t},
\mathbf{x})$ satisfies the 4 discrete initial conditions, `lam 0..3` vanish, and the two physical
branch stationarity equations hold. -/
theorem isDiscreteIvpCriticalPoint_physical_iff {N : ℕ} [NeZero N] (c m : ℝ) {V : ℝ → ℝ}
    (hV : Differentiable ℝ V) (p : Fin N → ℝ) (D : Matrix (Fin N) (Fin N) ℝ)
    (ti tDoti xi xDoti : ℝ) (t x : Fin N → ℝ) (lam : Fin 8 → ℝ) :
    (IsDiscreteIvpCriticalPoint c m V p D ti tDoti xi xDoti t x t x lam ∧
        lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0) ↔
      t 0 = ti ∧
      (D *ᵥ t) 0 = tDoti ∧
      x 0 = xi ∧
      (D *ᵥ x) 0 = xDoti ∧
      lam 0 = 0 ∧ lam 1 = 0 ∧ lam 2 = 0 ∧ lam 3 = 0 ∧
      discreteBvpGradT c m V p D ti t x +
          lam 4 • Pi.single (lastGridIdx N) 1 +
          lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 ∧
      discreteBvpGradX m V p D ti xi t x +
          lam 6 • Pi.single (lastGridIdx N) 1 +
          lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 := by
  rw [isDiscreteIvpCriticalPoint_iff c m hV]
  constructor
  · rintro ⟨⟨ht0, hdt0, hx0, hdx0, -, -, -, -, hgt1, -, hgx1, -⟩, hl0, hl1, hl2, hl3⟩
    rw [hl0, hl1, zero_smul, zero_smul, add_zero, add_zero] at hgt1
    rw [hl2, hl3, zero_smul, zero_smul, add_zero, add_zero] at hgx1
    exact ⟨ht0, hdt0, hx0, hdx0, hl0, hl1, hl2, hl3, hgt1, hgx1⟩
  · rintro ⟨ht0, hdt0, hx0, hdx0, hl0, hl1, hl2, hl3, hgt, hgx⟩
    have hgt2 : -discreteBvpGradT c m V p D ti t x -
        lam 4 • Pi.single (lastGridIdx N) 1 -
        lam 5 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using congr_arg Neg.neg hgt
    have hgx2 : -discreteBvpGradX m V p D ti xi t x -
        lam 6 • Pi.single (lastGridIdx N) 1 -
        lam 7 • (Dᵀ *ᵥ Pi.single (lastGridIdx N) 1) = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using congr_arg Neg.neg hgx
    exact ⟨⟨ht0, hdt0, hx0, hdx0, rfl, rfl, rfl, rfl, by simpa [hl0, hl1] using hgt, hgt2,
      by simpa [hl2, hl3] using hgx, hgx2⟩, hl0, hl1, hl2, hl3⟩

end CriticalPoint

end Papers.arxiv_2312_09772
