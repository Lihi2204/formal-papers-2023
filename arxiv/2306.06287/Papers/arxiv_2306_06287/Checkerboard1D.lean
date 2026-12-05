module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.FEMSpaces

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Checkerboarded Shifted Legendre Modes in One Dimension

Constructs the 1D checkerboarded shifted Legendre function `checkerboardLegendre1D` on `[a, b]`
with `N` uniform cells and polynomial degree `k`, together with its cellwise classical derivative
`checkerboardLegendre1DDeriv`, global continuity across cell interfaces, cellwise `ContDiff ℝ ⊤`
smoothness, nodal vanishing at all composite `k`-point Gauss–Legendre points `compositeGLNode1D`,
strict `L²` positivity, weak derivative (`HasWeakLineDerivOn` / `HasWeakFDerivOn`), and canonical
`TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2` membership (`checkerboardLegendre1DW1p`), verified
under standard Lean axioms.

## Main declarations

* **Definition and endpoint evaluations**: `checkerboardLegendre1D`, `checkerboardLegendre1D_def`,
  `checkerboardLegendre1DDeriv`, `checkerboardLegendre1DDeriv_def`, `checkerboardLegendre1D_left`,
  `checkerboardLegendre1D_right`, `checkerboardLegendre1D_eval_left`,
  `checkerboardLegendre1D_eval_right`, `checkerboardLegendre1D_eqOn_cell`,
  `checkerboardLegendre1DDeriv_eqOn_Ioo`.
* **Continuity and cellwise differentiability**: `continuous_checkerboardLegendre1D`,
  `continuousOn_checkerboardLegendre1D_Icc`, `contDiffOn_checkerboardLegendre1D_cell`,
  `hasDerivAt_checkerboardLegendre1D_cell`.
* **Gauss–Legendre nodal vanishing and `L²` positivity**:
  `checkerboardLegendre1D_eval_compositeGLNode1D`, `checkerboardLegendre1D_l2_pos`,
  `checkerboardLegendre1D_l2_Ioo_pos`.
* **Weak derivative and `W^{1,2}` Sobolev element**: `checkerboardLegendre1D_hasWeakLineDerivOn`,
  `checkerboardLegendre1D_hasWeakFDerivOn`, `checkerboardLegendre1DW1p`,
  `value_checkerboardLegendre1DW1p_ae`, `gradient_checkerboardLegendre1DW1p_ae`,
  `checkerboardLegendre1DW1p_ne_zero`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1 (nodal Gauss–Legendre kernel mode in `V_h^k` for Step A1/A2):
  `checkerboardLegendre1D`, `checkerboardLegendre1D_eval_compositeGLNode1D`,
  `checkerboardLegendre1DW1p`, `checkerboardLegendre1DW1p_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-- Checkerboarded shifted Legendre function on `[a, b]` with `N` uniform cells and polynomial
degree `k`, defined on `[x_j, x_{j+1}]` by `(-1)^(j * k) * P_k((x - x_j) / h)` and clamped
continuously outside `[a, b]` to `1` (`x ≤ a`) and `(-1)^(N * k)` (`b ≤ x`). -/
noncomputable def checkerboardLegendre1D (a b : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ a then 1
  else if b ≤ x then (-1 : ℝ) ^ (N * k)
  else if _hN : N = 0 then 1
  else
    let h := (b - a) / (N : ℝ)
    let j := min (N - 1) (Nat.floor ((x - a) / h))
    (-1 : ℝ) ^ (j * k) *
      (Quadrature.shiftedLegendreReal k).eval ((x - uniformMeshNode a b N j) / h)

/-- Definitional expansion of `checkerboardLegendre1D`. -/
theorem checkerboardLegendre1D_def (a b : ℝ) (N k : ℕ) (x : ℝ) :
    checkerboardLegendre1D a b N k x =
      if x ≤ a then 1
      else if b ≤ x then (-1 : ℝ) ^ (N * k)
      else if _hN : N = 0 then 1
      else
        let h := (b - a) / (N : ℝ)
        let j := min (N - 1) (Nat.floor ((x - a) / h))
        (-1 : ℝ) ^ (j * k) *
          (Quadrature.shiftedLegendreReal k).eval ((x - uniformMeshNode a b N j) / h) := rfl

/-- Cellwise classical derivative of `checkerboardLegendre1D a b N k`, matching the derivative on
every open subinterval `(x_j, x_{j+1})` and `0` elsewhere. -/
noncomputable def checkerboardLegendre1DDeriv (a b : ℝ) (N k : ℕ) (x : ℝ) : ℝ :=
  if x ≤ a ∨ b ≤ x then 0
  else if _hN : N = 0 then 0
  else
    let h := (b - a) / (N : ℝ)
    let j := min (N - 1) (Nat.floor ((x - a) / h))
    h⁻¹ * (-1 : ℝ) ^ (j * k) *
      (Quadrature.shiftedLegendreReal k).derivative.eval ((x - uniformMeshNode a b N j) / h)

/-- Definitional expansion of `checkerboardLegendre1DDeriv`. -/
theorem checkerboardLegendre1DDeriv_def (a b : ℝ) (N k : ℕ) (x : ℝ) :
    checkerboardLegendre1DDeriv a b N k x =
      if x ≤ a ∨ b ≤ x then 0
      else if _hN : N = 0 then 0
      else
        let h := (b - a) / (N : ℝ)
        let j := min (N - 1) (Nat.floor ((x - a) / h))
        h⁻¹ * (-1 : ℝ) ^ (j * k) *
          (Quadrature.shiftedLegendreReal k).derivative.eval
            ((x - uniformMeshNode a b N j) / h) := rfl

/-- Clamping value of `checkerboardLegendre1D` on `(-∞, a]`. -/
@[simp, grind =]
theorem checkerboardLegendre1D_left (a b : ℝ) (N k : ℕ) {x : ℝ} (hx : x ≤ a) :
    checkerboardLegendre1D a b N k x = 1 := by
  simp [checkerboardLegendre1D_def, hx]

/-- Clamping value of `checkerboardLegendre1D` on `[b, ∞)` when `a < b`. -/
@[simp, grind =]
theorem checkerboardLegendre1D_right {a b : ℝ} (hab : a < b) (N k : ℕ) {x : ℝ} (hx : b ≤ x) :
    checkerboardLegendre1D a b N k x = (-1 : ℝ) ^ (N * k) := by
  simp [checkerboardLegendre1D_def, hx, not_le_of_gt (hab.trans_le hx)]

/-- Value of `checkerboardLegendre1D` at the left endpoint `a`. -/
@[grind =]
theorem checkerboardLegendre1D_eval_left (a b : ℝ) (N k : ℕ) :
    checkerboardLegendre1D a b N k a = 1 :=
  checkerboardLegendre1D_left a b N k le_rfl

/-- Value of `checkerboardLegendre1D` at the right endpoint `b` when `a < b`. -/
@[grind =]
theorem checkerboardLegendre1D_eval_right {a b : ℝ} (hab : a < b) (N k : ℕ) :
    checkerboardLegendre1D a b N k b = (-1 : ℝ) ^ (N * k) :=
  checkerboardLegendre1D_right hab N k le_rfl

private noncomputable def checkerboardCellPoly (a b : ℝ) (N k j : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (j * k) *
    (Quadrature.shiftedLegendreReal k).eval ((x - uniformMeshNode a b N j) / ((b - a) / (N : ℝ)))

private lemma contDiff_checkerboardCellPoly (a b : ℝ) (N k j : ℕ) :
    ContDiff ℝ ⊤ (checkerboardCellPoly a b N k j) := by
  have haff : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : ℝ ↦
      (x - uniformMeshNode a b N j) / ((b - a) / (N : ℝ))) :=
    (contDiff_id.sub contDiff_const).div_const _
  have hpoly : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun t : ℝ ↦ (Quadrature.shiftedLegendreReal k).eval t) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      (Quadrature.shiftedLegendreReal k).contDiff_aeval (𝕜 := ℝ) (⊤ : WithTop ℕ∞)
  exact contDiff_const.mul (hpoly.comp haff)

private lemma deriv_checkerboardCellPoly (a b : ℝ) (N k j : ℕ) (x : ℝ) :
    deriv (checkerboardCellPoly a b N k j) x =
      ((b - a) / (N : ℝ))⁻¹ * (-1 : ℝ) ^ (j * k) *
        (Quadrature.shiftedLegendreReal k).derivative.eval
          ((x - uniformMeshNode a b N j) / ((b - a) / (N : ℝ))) := by
  let h := (b - a) / (N : ℝ)
  have haff : HasDerivAt (fun t : ℝ ↦ (t - uniformMeshNode a b N j) / h) h⁻¹ x := by
    simpa [div_eq_mul_inv, one_mul] using
      ((hasDerivAt_id x).sub_const (uniformMeshNode a b N j)).mul_const h⁻¹
  have hcomp := ((Quadrature.shiftedLegendreReal k).hasDerivAt
    ((x - uniformMeshNode a b N j) / h)).comp x haff
  have htot := hcomp.const_mul ((-1 : ℝ) ^ (j * k))
  have hfn : checkerboardCellPoly a b N k j = fun y ↦ (-1 : ℝ) ^ (j * k) *
      ((fun t ↦ (Quadrature.shiftedLegendreReal k).eval t) ∘
        fun t ↦ (t - uniformMeshNode a b N j) / h) y := rfl
  rw [hfn, htot.deriv]
  ring

/-- Polynomial agreement of `checkerboardLegendre1D` on each closed subinterval `[x_j, x_{j+1}]`. -/
theorem checkerboardLegendre1D_eqOn_cell {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (k : ℕ)
    (j : Fin N) :
    Set.EqOn (checkerboardLegendre1D a b N k)
      (fun x ↦ (-1 : ℝ) ^ (j.val * k) * (Quadrature.shiftedLegendreReal k).eval
        ((x - uniformMeshNode a b N j.val) / ((b - a) / (N : ℝ))))
      (Set.Icc (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) := by
  intro x hx
  change checkerboardLegendre1D a b N k x = checkerboardCellPoly a b N k j.val x
  have hN0 : N ≠ 0 := by omega
  have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have ha_le : a ≤ uniformMeshNode a b N j.val := by
    rw [uniformMeshNode_def]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)
  have hb_le : uniformMeshNode a b N (j.val + 1) ≤ b := by
    have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
    calc uniformMeshNode a b N (j.val + 1)
        = a + ((j.val + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) := uniformMeshNode_def _ _ _ _
      _ ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
      _ = b := by rw [← uniformMeshNode_def, uniformMeshNode_last a b hN]
  by_cases hxa : x ≤ a
  · have hx0 : x = a := le_antisymm hxa (ha_le.trans hx.1)
    have hj0 : j.val = 0 := by
      by_contra hjp
      have hpos : a < uniformMeshNode a b N j.val := by
        rw [uniformMeshNode_def]
        exact lt_add_of_pos_right _ (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hjp)) hh_pos)
      linarith [hx0, hx.1]
    rw [checkerboardLegendre1D_left a b N k hxa]
    simp [checkerboardCellPoly, hj0, hx0, shiftedLegendreReal_eval_zero]
  · by_cases hbx : b ≤ x
    · have hxb : x = b := le_antisymm (hx.2.trans hb_le) hbx
      have hjN : j.val + 1 = N := by
        by_contra hne
        have hlt : ((j.val + 1 : ℕ) : ℝ) < (N : ℝ) := by
          exact_mod_cast lt_of_le_of_ne j.isLt hne
        have hub : uniformMeshNode a b N (j.val + 1) < b := by
          calc uniformMeshNode a b N (j.val + 1)
              = a + ((j.val + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) := uniformMeshNode_def _ _ _ _
            _ < a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
            _ = b := by rw [← uniformMeshNode_def, uniformMeshNode_last a b hN]
        linarith [hxb, hx.2]
      have harg : (b - uniformMeshNode a b N j.val) / ((b - a) / (N : ℝ)) = 1 := by
        have hnode_b : uniformMeshNode a b N (j.val + 1) = b := by
          rw [congrArg (uniformMeshNode a b N) hjN, uniformMeshNode_last a b hN]
        calc (b - uniformMeshNode a b N j.val) / ((b - a) / (N : ℝ))
            = (uniformMeshNode a b N (j.val + 1) - uniformMeshNode a b N j.val) /
                ((b - a) / (N : ℝ)) := by rw [hnode_b]
          _ = 1 := by rw [uniformMeshNode_succ, add_sub_cancel_left, div_self hh_pos.ne']
      rw [checkerboardLegendre1D_right hab N k hbx]
      simp only [checkerboardCellPoly, hxb, harg, shiftedLegendreReal_eval_one]
      rw [← pow_add]
      congr 1
      calc N * k = (j.val + 1) * k := (congrArg (· * k) hjN).symm
        _ = j.val * k + k := by ring
    · push Not at hxa hbx
      rw [checkerboardLegendre1D_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hxa)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hbx)),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hN0)]
      rcases eq_or_lt_of_le hx.2 with hx_right | hx_lt
      · have harg1 : (x - uniformMeshNode a b N j.val) / ((b - a) / (N : ℝ)) = 1 := by
          rw [hx_right, uniformMeshNode_succ, add_sub_cancel_left, div_self hh_pos.ne']
        have hj1_lt : j.val + 1 < N := by
          by_contra hge
          have hjN : j.val + 1 = N := by omega
          have hxb : x = b := by rw [hx_right, hjN, uniformMeshNode_last a b hN]
          linarith
        have hratio : (x - a) / ((b - a) / (N : ℝ)) = ((j.val + 1 : ℕ) : ℝ) := by
          rw [hx_right, uniformMeshNode_def, add_sub_cancel_left,
            mul_div_cancel_right₀ _ hh_pos.ne']
        have hfl : min (N - 1) (Nat.floor ((x - a) / ((b - a) / (N : ℝ)))) = j.val + 1 := by
          rw [hratio, Nat.floor_natCast, min_eq_right (by omega)]
        have harg0 : (x - uniformMeshNode a b N (j.val + 1)) / ((b - a) / (N : ℝ)) = 0 := by
          rw [hx_right, sub_self, zero_div]
        simp only [hfl, harg0, shiftedLegendreReal_eval_zero, mul_one,
          checkerboardCellPoly, harg1, shiftedLegendreReal_eval_one]
        rw [← pow_add, show (j.val + 1) * k = j.val * k + k by ring]
      · have hratio_ge : (j.val : ℝ) ≤ (x - a) / ((b - a) / (N : ℝ)) := by
          rw [le_div_iff₀ hh_pos]
          have hx1 : uniformMeshNode a b N j.val ≤ x := hx.1
          rw [uniformMeshNode_def] at hx1
          linarith
        have hratio_lt : (x - a) / ((b - a) / (N : ℝ)) < ((j.val + 1 : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hh_pos]
          have hx2 : x < uniformMeshNode a b N (j.val + 1) := hx_lt
          rw [uniformMeshNode_def] at hx2
          linarith
        have hfl_eq : Nat.floor ((x - a) / ((b - a) / (N : ℝ))) = j.val := by
          rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hratio_ge)]
          exact ⟨hratio_ge, by simpa using hratio_lt⟩
        have hmin : min (N - 1) (Nat.floor ((x - a) / ((b - a) / (N : ℝ)))) = j.val := by
          rw [hfl_eq, min_eq_right (by omega)]
        simp [hmin, checkerboardCellPoly]

/-- Agreement of `checkerboardLegendre1DDeriv` with the cell polynomial derivative on each open
subinterval `(x_j, x_{j+1})`. -/
theorem checkerboardLegendre1DDeriv_eqOn_Ioo {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) (j : Fin N) :
    Set.EqOn (checkerboardLegendre1DDeriv a b N k)
      (fun x ↦ ((b - a) / (N : ℝ))⁻¹ * (-1 : ℝ) ^ (j.val * k) *
        (Quadrature.shiftedLegendreReal k).derivative.eval
          ((x - uniformMeshNode a b N j.val) / ((b - a) / (N : ℝ))))
      (Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) := by
  intro x hx
  have hN0 : N ≠ 0 := by omega
  have hh_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have ha_le : a ≤ uniformMeshNode a b N j.val := by
    rw [uniformMeshNode_def]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_pos.le)
  have hb_le : uniformMeshNode a b N (j.val + 1) ≤ b := by
    have hle : ((j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast j.isLt
    calc uniformMeshNode a b N (j.val + 1)
        = a + ((j.val + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) := uniformMeshNode_def _ _ _ _
      _ ≤ a + (N : ℝ) * ((b - a) / (N : ℝ)) := by gcongr
      _ = b := by rw [← uniformMeshNode_def, uniformMeshNode_last a b hN]
  have hxa : ¬ x ≤ a := not_le_of_gt (ha_le.trans_lt hx.1)
  have hbx : ¬ b ≤ x := not_le_of_gt (hx.2.trans_le hb_le)
  have hratio_ge : (j.val : ℝ) ≤ (x - a) / ((b - a) / (N : ℝ)) := by
    rw [le_div_iff₀ hh_pos]
    have hx1 : uniformMeshNode a b N j.val ≤ x := hx.1.le
    rw [uniformMeshNode_def] at hx1
    linarith
  have hratio_lt : (x - a) / ((b - a) / (N : ℝ)) < ((j.val + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hh_pos]
    have hx2 : x < uniformMeshNode a b N (j.val + 1) := hx.2
    rw [uniformMeshNode_def] at hx2
    linarith
  have hfl_eq : Nat.floor ((x - a) / ((b - a) / (N : ℝ))) = j.val := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hratio_ge)]
    exact ⟨hratio_ge, by simpa using hratio_lt⟩
  have hmin : min (N - 1) (Nat.floor ((x - a) / ((b - a) / (N : ℝ)))) = j.val := by
    rw [hfl_eq, min_eq_right (by omega)]
  rw [checkerboardLegendre1DDeriv_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim hxa hbx)),
    dite_eq_right_iff.mpr (fun h ↦ absurd h hN0)]
  simp [hmin]

private lemma checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) (j : Fin N) :
    Set.EqOn (checkerboardLegendre1DDeriv a b N k) (deriv (checkerboardCellPoly a b N k j.val))
      (Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) := fun x hx ↦ by
  rw [checkerboardLegendre1DDeriv_eqOn_Ioo hab hN k j hx,
    deriv_checkerboardCellPoly a b N k j.val x]

/-- Global continuity of `checkerboardLegendre1D a b N k` across all cell interfaces and endpoints
on `ℝ`. -/
theorem continuous_checkerboardLegendre1D {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) : Continuous (checkerboardLegendre1D a b N k) := by
  have hIic : ContinuousOn (checkerboardLegendre1D a b N k) (Set.Iic a) :=
    continuousOn_const.congr fun x hx ↦ checkerboardLegendre1D_left a b N k hx
  have hIci : ContinuousOn (checkerboardLegendre1D a b N k) (Set.Ici b) :=
    continuousOn_const.congr fun x hx ↦ checkerboardLegendre1D_right hab N k hx
  have hIcc_cells : ∀ (m : ℕ) (hm : m ≤ N),
      ContinuousOn (checkerboardLegendre1D a b N k)
        (Set.Icc a (uniformMeshNode a b N m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [uniformMeshNode_zero]
      exact hIic.mono Set.Icc_subset_Iic_self
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      let j : Fin N := ⟨m, hm⟩
      have hcell : ContinuousOn (checkerboardLegendre1D a b N k)
          (Set.Icc (uniformMeshNode a b N m) (uniformMeshNode a b N (m + 1))) :=
        (contDiff_checkerboardCellPoly a b N k j.val).continuous.continuousOn.congr
          (checkerboardLegendre1D_eqOn_cell hab hN k j)
      have hh_nn : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hab.le) (Nat.cast_nonneg N)
      have hax : a ≤ uniformMeshNode a b N m := by
        rw [uniformMeshNode_def]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh_nn)
      have hxx : uniformMeshNode a b N m ≤ uniformMeshNode a b N (m + 1) := by
        rw [uniformMeshNode_succ]; linarith
      have hunion : Set.Icc a (uniformMeshNode a b N (m + 1)) =
          Set.Icc a (uniformMeshNode a b N m) ∪
            Set.Icc (uniformMeshNode a b N m) (uniformMeshNode a b N (m + 1)) := by
        ext x
        simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro ⟨h1, h2⟩
          rcases le_or_gt x (uniformMeshNode a b N m) with hx | hx
          · exact Or.inl ⟨h1, hx⟩
          · exact Or.inr ⟨hx.le, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hxx⟩
          · exact ⟨hax.trans h1, h2⟩
      rw [hunion]
      exact hprev.union_of_isClosed hcell isClosed_Icc isClosed_Icc
  have hIcc : ContinuousOn (checkerboardLegendre1D a b N k) (Set.Icc a b) := by
    simpa [uniformMeshNode_last a b hN] using hIcc_cells N le_rfl
  have huniv : (Set.univ : Set ℝ) = (Set.Iic a ∪ Set.Icc a b) ∪ Set.Ici b := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, true_iff]
    rcases le_or_gt x a with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x b with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
      · exact Or.inr h2.le
  rw [← continuousOn_univ, huniv]
  exact ((hIic.union_of_isClosed hIcc isClosed_Iic isClosed_Icc).union_of_isClosed
    hIci (isClosed_Iic.union isClosed_Icc) isClosed_Ici)

/-- Continuity of `checkerboardLegendre1D a b N k` on `[a, b]`. -/
theorem continuousOn_checkerboardLegendre1D_Icc {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) : ContinuousOn (checkerboardLegendre1D a b N k) (Set.Icc a b) :=
  (continuous_checkerboardLegendre1D hab hN k).continuousOn

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `checkerboardLegendre1D` on each open subinterval
`(x_j, x_{j+1})`. -/
theorem contDiffOn_checkerboardLegendre1D_cell {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) (j : Fin N) :
    ContDiffOn ℝ ⊤ (checkerboardLegendre1D a b N k)
      (Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) :=
  (contDiff_checkerboardCellPoly a b N k j.val).contDiffOn.congr
    (fun _ hx ↦ checkerboardLegendre1D_eqOn_cell hab hN k j (Set.Ioo_subset_Icc_self hx))

/-- Classical derivative of `checkerboardLegendre1D` at any point of `(x_j, x_{j+1})`. -/
theorem hasDerivAt_checkerboardLegendre1D_cell {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) (j : Fin N) {x : ℝ}
    (hx : x ∈ Set.Ioo (uniformMeshNode a b N j.val) (uniformMeshNode a b N (j.val + 1))) :
    HasDerivAt (checkerboardLegendre1D a b N k) (checkerboardLegendre1DDeriv a b N k x) x := by
  have hhas : HasDerivAt (checkerboardCellPoly a b N k j.val)
      (deriv (checkerboardCellPoly a b N k j.val) x) x :=
    ((contDiff_checkerboardCellPoly a b N k j.val).differentiable (by simp) x).hasDerivAt
  rw [← checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly hab hN k j hx] at hhas
  refine hhas.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact checkerboardLegendre1D_eqOn_cell hab hN k j (Set.Ioo_subset_Icc_self hy)

/-- **Nodal vanishing**: `checkerboardLegendre1D a b N k` vanishes at every composite `k`-point
Gauss–Legendre node `compositeGLNode1D a b N k j`. -/
@[grind =]
theorem checkerboardLegendre1D_eval_compositeGLNode1D {a b : ℝ} (hab : a < b) {N k : ℕ}
    (hN : 1 ≤ N) (hk : 1 ≤ k) (j : Fin N × Fin k) :
    checkerboardLegendre1D a b N k (Quadrature.compositeGLNode1D a b N k j) = 0 := by
  have hmem := Set.Ioo_subset_Icc_self (Quadrature.compositeGLNode1D_mem_Ioo_cell hab hN k j)
  rw [checkerboardLegendre1D_eqOn_cell hab hN k j.1 hmem]
  dsimp only
  have hh_ne : (b - a) / (N : ℝ) ≠ 0 :=
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)).ne'
  rw [Quadrature.compositeGLNode1D_apply, add_sub_cancel_left, mul_div_cancel_left₀ _ hh_ne,
    Quadrature.eval_shiftedLegendreReal_glUnitNode hk j.2, mul_zero]

/-- Strict `L²` positivity of `checkerboardLegendre1D` on `[a, b]`. -/
theorem checkerboardLegendre1D_l2_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < ∫ x in a..b, (checkerboardLegendre1D a b N k x) ^ 2 := by
  have hcont : Continuous fun x ↦ (checkerboardLegendre1D a b N k x) ^ 2 :=
    (continuous_checkerboardLegendre1D hab hN k).pow 2
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab continuousOn_const hcont.continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨a, Set.left_mem_Icc.mpr hab.le, by simp⟩

/-- Strict `L²` positivity of `checkerboardLegendre1D` on the open interval `(a, b)`. -/
theorem checkerboardLegendre1D_l2_Ioo_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < ∫ x in Set.Ioo a b, (checkerboardLegendre1D a b N k x) ^ 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  exact checkerboardLegendre1D_l2_pos hab hN k

/-- Weak directional derivative of `checkerboardLegendre1D a b N k` on `(a, b)`. -/
theorem checkerboardLegendre1D_hasWeakLineDerivOn {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (checkerboardLegendre1D a b N k) (checkerboardLegendre1DDeriv a b N k) 1 := by
  have hf_loc : LocallyIntegrableOn (checkerboardLegendre1D a b N k) (Set.Ioo a b) volume :=
    (continuous_checkerboardLegendre1D hab hN k).continuousOn.locallyIntegrableOn
      measurableSet_Ioo
  have hderiv_int : IntervalIntegrable (checkerboardLegendre1DDeriv a b N k) volume a b :=
    intervalIntegrable_piecewise_uniformPartition hab hN
      (fun j ↦ deriv (checkerboardCellPoly a b N k j.val))
      (fun j ↦ (contDiff_checkerboardCellPoly a b N k j.val).continuous_deriv (by simp))
      (fun j ↦ checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly hab hN k j)
  have hf'_loc : LocallyIntegrableOn (checkerboardLegendre1DDeriv a b N k) (Set.Ioo a b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hderiv_int).locallyIntegrableOn
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hf_loc, hf'_loc, ?_⟩
  intro φ
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hφ_not : ∀ x ∉ Set.Ioo a b, (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)
  have hφ'_not : ∀ x ∉ Set.Ioo a b, deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx (φ.tsupport_subset (support_deriv_subset h))
  have hL : ∫ x : ℝ, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • checkerboardLegendre1D a b N k x =
      ∫ x in a..b, deriv (φ : ℝ → ℝ) x * checkerboardLegendre1D a b N k x := by
    rw [intervalIntegral.integral_of_le hab.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
    · simp [hφ'_not x (fun h ↦ hx (Set.Ioo_subset_Ioc_self h))]
    · simp [TauCeti.lineDeriv_one]
  have hR : -∫ x : ℝ, (φ : ℝ → ℝ) x • checkerboardLegendre1DDeriv a b N k x =
      -∫ x in a..b, (φ : ℝ → ℝ) x * checkerboardLegendre1DDeriv a b N k x := by
    rw [intervalIntegral.integral_of_le hab.le]
    congr 1
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
    simp [hφ_not x (fun h ↦ hx (Set.Ioo_subset_Ioc_self h))]
  have hi1 : IntervalIntegrable
      (fun t ↦ deriv (φ : ℝ → ℝ) t * checkerboardLegendre1D a b N k t) volume a b :=
    ((hφ_cd.continuous_deriv le_rfl).mul
      (continuous_checkerboardLegendre1D hab hN k)).intervalIntegrable a b
  have hi2 : IntervalIntegrable
      (fun t ↦ (φ : ℝ → ℝ) t * checkerboardLegendre1DDeriv a b N k t) volume a b := by
    refine intervalIntegrable_piecewise_uniformPartition hab hN
      (fun j t ↦ (φ : ℝ → ℝ) t * deriv (checkerboardCellPoly a b N k j.val) t)
      (fun j ↦ hφ_cd.continuous.mul
        ((contDiff_checkerboardCellPoly a b N k j.val).continuous_deriv (by simp)))
      (fun j t ht ↦ ?_)
    dsimp only
    rw [checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly hab hN k j ht]
  have htele := integral_deriv_mul_add_mul_deriv_eq_zero_of_uniformPartition hab hN hφ_cd
    (hφ_not a (by simp)) (hφ_not b (by simp))
    (fun j ↦ checkerboardCellPoly a b N k j.val)
    (fun j ↦ (contDiff_checkerboardCellPoly a b N k j.val).of_le (by simp))
    (fun j ↦ checkerboardLegendre1D_eqOn_cell hab hN k j)
    (fun j ↦ checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly hab hN k j)
  rw [intervalIntegral.integral_add hi1 hi2] at htele
  rw [hL, hR]
  linarith

/-- Weak Fréchet derivative of `checkerboardLegendre1D a b N k` on `(a, b)`. -/
theorem checkerboardLegendre1D_hasWeakFDerivOn {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩
      (checkerboardLegendre1D a b N k)
      (fun x ↦ innerSL ℝ (checkerboardLegendre1DDeriv a b N k x)) := by
  refine TauCeti.hasWeakFDerivOn_iff.mpr fun v ↦ ?_
  have h1 := (checkerboardLegendre1D_hasWeakLineDerivOn hab hN k).smul_direction v
  rw [smul_eq_mul, mul_one] at h1
  exact h1.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial])

private lemma memLp_checkerboardLegendre1DDeriv {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    MemLp (checkerboardLegendre1DDeriv a b N k) 2 (volume.restrict (Set.Ioo a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  have hcell_bound : ∀ j : Fin N, ∃ C ≥ 0, ∀ x ∈ Set.Icc a b,
      ‖deriv (checkerboardCellPoly a b N k j.val) x‖ ≤ C := fun j ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_checkerboardCellPoly a b N k j.val).continuous_deriv (by simp)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  choose C hC0 hC using hcell_bound
  let Cmax : ℝ := ∑ j : Fin N, C j
  have hmeas : AEStronglyMeasurable (checkerboardLegendre1DDeriv a b N k)
      (volume.restrict (Set.Ioo a b)) := by
    have hderiv_int : IntervalIntegrable (checkerboardLegendre1DDeriv a b N k) volume a b :=
      intervalIntegrable_piecewise_uniformPartition hab hN
        (fun j ↦ deriv (checkerboardCellPoly a b N k j.val))
        (fun j ↦ (contDiff_checkerboardCellPoly a b N k j.val).continuous_deriv (by simp))
        (fun j ↦ checkerboardLegendre1DDeriv_eqOn_Ioo_cellPoly hab hN k j)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      hderiv_int).aestronglyMeasurable
  refine MemLp.of_bound hmeas Cmax ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
  have hN0 : N ≠ 0 := by omega
  have hnot : ¬ (x ≤ a ∨ b ≤ x) := fun h ↦ by rcases h with h1 | h2 <;> linarith [hx.1, hx.2]
  let j : Fin N := ⟨min (N - 1) (Nat.floor ((x - a) / ((b - a) / (N : ℝ)))), by omega⟩
  have heq : checkerboardLegendre1DDeriv a b N k x =
      deriv (checkerboardCellPoly a b N k j.val) x := by
    rw [checkerboardLegendre1DDeriv_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      dite_eq_right_iff.mpr (fun h ↦ absurd h hN0),
      deriv_checkerboardCellPoly a b N k j.val x]
  rw [heq]
  exact (hC j x (Set.Ioo_subset_Icc_self hx)).trans
    (Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_univ j))

/-- Canonical `TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2` element represented by
`checkerboardLegendre1D a b N k`, with weak derivative matching `checkerboardLegendre1DDeriv`. -/
@[no_expose] noncomputable def checkerboardLegendre1DW1p {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 :=
  let hmem_u : MemLp (checkerboardLegendre1D a b N k) 2 (volume.restrict (Set.Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_checkerboardLegendre1D hab hN k).continuousOn
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  let hmem_du := memLp_checkerboardLegendre1DDeriv hab hN k
  TauCeti.W1p.mk (hmem_u.toLp _) (hmem_du.toLp _)
    (((checkerboardLegendre1D_hasWeakFDerivOn hab hN k).congr_ae hmem_u.coeFn_toLp.symm
      ).congr_ae_deriv (hmem_du.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- A.e. equality of the `W^{1,2}` value of `checkerboardLegendre1DW1p` and
`checkerboardLegendre1D`. -/
theorem value_checkerboardLegendre1DW1p_ae {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    (TauCeti.W1p.value (checkerboardLegendre1DW1p hab hN k) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a b)] checkerboardLegendre1D a b N k := by
  let hmem_u : MemLp (checkerboardLegendre1D a b N k) 2 (volume.restrict (Set.Ioo a b)) :=
    ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_checkerboardLegendre1D hab hN k).continuousOn
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  simpa only [checkerboardLegendre1DW1p, TauCeti.W1p.value_mk] using hmem_u.coeFn_toLp

/-- A.e. equality of the `W^{1,2}` weak gradient of `checkerboardLegendre1DW1p` and
`checkerboardLegendre1DDeriv`. -/
theorem gradient_checkerboardLegendre1DW1p_ae {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) :
    (TauCeti.W1p.gradient (checkerboardLegendre1DW1p hab hN k) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo a b)] checkerboardLegendre1DDeriv a b N k := by
  simpa only [checkerboardLegendre1DW1p, TauCeti.W1p.gradient_mk] using
    (memLp_checkerboardLegendre1DDeriv hab hN k).coeFn_toLp

/-- Non-triviality of `checkerboardLegendre1DW1p` in `W^{1,2}(a, b)`. -/
theorem checkerboardLegendre1DW1p_ne_zero {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : ℕ) : checkerboardLegendre1DW1p hab hN k ≠ 0 := by
  intro hzero
  have hval : TauCeti.W1p.value (checkerboardLegendre1DW1p hab hN k) = 0 := by
    rw [hzero, ← TauCeti.W1p.valueL_apply, map_zero]
  have hae : (checkerboardLegendre1D a b N k : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] 0 := by
    refine (value_checkerboardLegendre1DW1p_ae hab hN k).symm.trans ?_
    rw [hval]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo a b))
  have hint0 : ∫ x in Set.Ioo a b, (checkerboardLegendre1D a b N k x) ^ 2 = 0 := by
    have hae_sq : (fun x ↦ (checkerboardLegendre1D a b N k x) ^ 2) =ᵐ[volume.restrict (Set.Ioo a b)]
        0 := hae.mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hae_sq]
    simp
  exact (checkerboardLegendre1D_l2_Ioo_pos hab hN k).ne' hint0

end Papers.arxiv_2306_06287
