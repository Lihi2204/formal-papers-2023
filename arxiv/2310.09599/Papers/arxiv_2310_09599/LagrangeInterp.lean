module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2310_09599.GridNorms

import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Piecewise Bi-Cubic Lagrange Interpolation (`arXiv:2310.09599`)

Formalization of Section 2.2 and Section 5.2 of Zhang and Fu (`arXiv:2310.09599`, DOI
`10.1051/m2an/2024008`) under standard Lean axioms:

* Reference and piecewise cubic Lagrange basis functions (`\eqref{Def:Basis_2}`) and
  continuous/discrete interpolation operators `interp1D`, `interp1DGrid`, `interpX`, `interpY`,
  and `interp2D` (`\eqref{Def:cubic_L}`), with partition of unity, nodal interpolation,
  commutativity, linearity, and preservation of Dirichlet (`V^0`) and periodic (`V^p`) spaces.
* All twelve sharp basis bounds of Lemma `lem:basis_bounds` and exact piecewise Lebesgue bounds.
* Stability constants `C_3`, `C_4` and the discrete `L^2` and `L^\infty` boundedness estimates
  `lem:Lagrange_bounds_L2`, `lem:Lagrange_bounds_Inf`, `lemp:Lagrange_bounds_L2`, and
  `lemp:Lagrange_bounds_Inf`, together with `lemp_lagrange_inf_proof_step_counterexample`
  witnessing why the termwise step in the periodic `L^\infty` proof fails while the lemma holds
  via the exact Lebesgue function bound.
* Fourth-order bi-cubic interpolation error bounds (`lem:cubic_error`) via Cauchy–Rolle remainder.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators

/-! ### 1. Reference and Piecewise Cubic Lagrange Basis & Interpolation Operators -/

section BasisAndInterp

/-- Reference cubic Lagrange basis functions on nodes `{0, 1, 2, 3}` (`\eqref{Def:Basis_2}`). -/
noncomputable def refBasis (s : Fin 4) (t : ℝ) : ℝ :=
  match s with
  | ⟨0, _⟩ => -((t - 1) * (t - 2) * (t - 3)) / 6
  | ⟨1, _⟩ => t * (t - 2) * (t - 3) / 2
  | ⟨2, _⟩ => -(t * (t - 1) * (t - 3)) / 2
  | ⟨3, _⟩ => t * (t - 1) * (t - 2) / 6

theorem refBasis_def (s : Fin 4) : refBasis s = fun t ↦
    match s with
    | ⟨0, _⟩ => -((t - 1) * (t - 2) * (t - 3)) / 6
    | ⟨1, _⟩ => t * (t - 2) * (t - 3) / 2
    | ⟨2, _⟩ => -(t * (t - 1) * (t - 3)) / 2
    | ⟨3, _⟩ => t * (t - 1) * (t - 2) / 6 := by unfold refBasis; rfl

@[simp, grind =] theorem refBasis_zero (t : ℝ) :
    refBasis 0 t = -((t - 1) * (t - 2) * (t - 3)) / 6 := by rw [refBasis_def]
@[simp, grind =] theorem refBasis_one (t : ℝ) :
    refBasis 1 t = t * (t - 2) * (t - 3) / 2 := by rw [refBasis_def]
@[simp, grind =] theorem refBasis_two (t : ℝ) :
    refBasis 2 t = -(t * (t - 1) * (t - 3)) / 2 := by rw [refBasis_def]
@[simp, grind =] theorem refBasis_three (t : ℝ) :
    refBasis 3 t = t * (t - 1) * (t - 2) / 6 := by rw [refBasis_def]

/-- Partition of unity for the reference cubic Lagrange basis. -/
theorem sum_refBasis (t : ℝ) : ∑ s : Fin 4, refBasis s t = 1 := by
  rw [Fin.sum_univ_four]
  simp only [refBasis_zero, refBasis_one, refBasis_two, refBasis_three]; ring

/-- Kronecker delta property of `refBasis` at `{0, 1, 2, 3}`. -/
theorem refBasis_natCast (s k : Fin 4) : refBasis s (k.1 : ℝ) = if s = k then 1 else 0 := by
  fin_cases s <;> fin_cases k <;> norm_num

/-- Reflection symmetry `refBasis (3 - s) (3 - t) = refBasis s t`. -/
theorem refBasis_symm (s : Fin 4) (t : ℝ) :
    refBasis ⟨3 - s.1, by omega⟩ (3 - t) = refBasis s t := by
  fin_cases s
  · change refBasis 3 (3 - t) = refBasis 0 t; simp only [refBasis_three, refBasis_zero]; ring
  · change refBasis 2 (3 - t) = refBasis 1 t; simp only [refBasis_two, refBasis_one]; ring
  · change refBasis 1 (3 - t) = refBasis 2 t; simp only [refBasis_one, refBasis_two]; ring
  · change refBasis 0 (3 - t) = refBasis 3 t; simp only [refBasis_zero, refBasis_three]; ring

private lemma refBasis_eq_lagrange_basis (s : Fin 4) (t : ℝ) :
    refBasis s t = (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) s).eval t := by
  have hcheck : ∀ (k : Fin 4) (S : Finset (Fin 4)), (Finset.univ : Finset (Fin 4)).erase k = S →
      (Lagrange.basis Finset.univ (fun j : Fin 4 ↦ (j.1 : ℝ)) k).eval t =
        ∏ j ∈ S, ((k.1 : ℝ) - (j.1 : ℝ))⁻¹ * (t - (j.1 : ℝ)) := fun k S hS ↦ by
    rw [Lagrange.basis, Polynomial.eval_prod, hS]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Lagrange.basisDivisor]
  fin_cases s
  · change refBasis 0 t = (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 0).eval t
    rw [hcheck 0 {1, 2, 3} (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [refBasis_zero, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · change refBasis 1 t = (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 1).eval t
    rw [hcheck 1 {0, 2, 3} (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [refBasis_one, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · change refBasis 2 t = (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 2).eval t
    rw [hcheck 2 {0, 1, 3} (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [refBasis_two, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring
  · change refBasis 3 t = (Lagrange.basis Finset.univ (fun k : Fin 4 ↦ (k.1 : ℝ)) 3).eval t
    rw [hcheck 3 {0, 1, 2} (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [refBasis_three, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

/-- Leftmost coarse-node index of the 4-point cubic stencil on cell `i`. -/
def cubicBaseIdx (N i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ N - 2 then i - 1 else N - 3

theorem cubicBaseIdx_def (N i : ℕ) :
    cubicBaseIdx N i = if i = 0 then 0 else if i ≤ N - 2 then i - 1 else N - 3 := by
  unfold cubicBaseIdx; rfl
@[simp, grind =] theorem cubicBaseIdx_zero (N : ℕ) : cubicBaseIdx N 0 = 0 := by
  rw [cubicBaseIdx_def]; simp
theorem cubicBaseIdx_one {N : ℕ} (hN : 3 ≤ N) : cubicBaseIdx N 1 = 0 := by
  rw [cubicBaseIdx_def]; split_ifs <;> omega
theorem cubicBaseIdx_interior {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2) :
    cubicBaseIdx N i = i - 1 := by rw [cubicBaseIdx_def]; split_ifs <;> omega
theorem cubicBaseIdx_last {N : ℕ} (hN : 3 ≤ N) : cubicBaseIdx N (N - 1) = N - 3 := by
  rw [cubicBaseIdx_def]; split_ifs <;> omega
theorem cubicBaseIdx_add_three_le {N : ℕ} (hN : 3 ≤ N) (i : ℕ) : cubicBaseIdx N i + 3 ≤ N := by
  rw [cubicBaseIdx_def]; split_ifs <;> omega
theorem cubicBaseIdx_add_lt {N : ℕ} (hN : 3 ≤ N) (i : ℕ) (s : Fin 4) :
    cubicBaseIdx N i + s.1 < N + 1 := by
  have := cubicBaseIdx_add_three_le hN i; have := s.isLt; omega

/-- One-dimensional piecewise cubic Lagrange basis `\phi_{i,s}(x)` (`\eqref{Def:Basis_2}`). -/
noncomputable def cubicBasis1D (H : ℝ) (N i : ℕ) (s : Fin 4) (x : ℝ) : ℝ :=
  refBasis s ((x - (cubicBaseIdx N i : ℝ) * H) / H)

theorem cubicBasis1D_def (H : ℝ) (N i : ℕ) (s : Fin 4) :
    cubicBasis1D H N i s = fun x ↦ refBasis s ((x - (cubicBaseIdx N i : ℝ) * H) / H) := by
  unfold cubicBasis1D; rfl
@[simp, grind =] theorem cubicBasis1D_apply (H : ℝ) (N i : ℕ) (s : Fin 4) (x : ℝ) :
    cubicBasis1D H N i s x = refBasis s ((x - (cubicBaseIdx N i : ℝ) * H) / H) := by
  rw [cubicBasis1D_def]

theorem cubicBasis1D_zero_eq_one (H : ℝ) {N : ℕ} (hN : 3 ≤ N) (s : Fin 4) (x : ℝ) :
    cubicBasis1D H N 0 s x = cubicBasis1D H N 1 s x := by
  simp only [cubicBasis1D_apply, cubicBaseIdx_zero, cubicBaseIdx_one hN]

theorem cubicBasis1D_last_eq_pred (H : ℝ) {N : ℕ} (hN : 3 ≤ N) (s : Fin 4) (x : ℝ) :
    cubicBasis1D H N (N - 1) s x = cubicBasis1D H N (N - 2) s x := by
  have hsub : N - 2 - 1 = N - 3 := by omega
  simp only [cubicBasis1D_apply, cubicBaseIdx_last hN,
    cubicBaseIdx_interior (by omega : 1 ≤ N - 2) le_rfl, hsub]

theorem cubicBasis1D_interior_zero {H : ℝ} (hH : H ≠ 0) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) : cubicBasis1D H N i 0 x =
      -((x - (i : ℝ) * H) * (x - ((i + 1 : ℕ) : ℝ) * H) * (x - ((i + 2 : ℕ) : ℝ) * H)) /
        (6 * H ^ 3) := by
  rw [cubicBasis1D_apply, cubicBaseIdx_interior hi1 hi2, refBasis_zero, Nat.cast_sub hi1]
  push_cast; field_simp [hH]; ring

theorem cubicBasis1D_interior_one {H : ℝ} (hH : H ≠ 0) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) : cubicBasis1D H N i 1 x =
      (x - ((i - 1 : ℕ) : ℝ) * H) * (x - ((i + 1 : ℕ) : ℝ) * H) * (x - ((i + 2 : ℕ) : ℝ) * H) /
        (2 * H ^ 3) := by
  rw [cubicBasis1D_apply, cubicBaseIdx_interior hi1 hi2, refBasis_one, Nat.cast_sub hi1]
  push_cast; field_simp [hH]; ring

theorem cubicBasis1D_interior_two {H : ℝ} (hH : H ≠ 0) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) : cubicBasis1D H N i 2 x =
      -((x - ((i - 1 : ℕ) : ℝ) * H) * (x - (i : ℝ) * H) * (x - ((i + 2 : ℕ) : ℝ) * H)) /
        (2 * H ^ 3) := by
  rw [cubicBasis1D_apply, cubicBaseIdx_interior hi1 hi2, refBasis_two, Nat.cast_sub hi1]
  push_cast; field_simp [hH]; ring

theorem cubicBasis1D_interior_three {H : ℝ} (hH : H ≠ 0) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) : cubicBasis1D H N i 3 x =
      (x - ((i - 1 : ℕ) : ℝ) * H) * (x - (i : ℝ) * H) * (x - ((i + 1 : ℕ) : ℝ) * H) /
        (6 * H ^ 3) := by
  rw [cubicBasis1D_apply, cubicBaseIdx_interior hi1 hi2, refBasis_three, Nat.cast_sub hi1]
  push_cast; field_simp [hH]; ring

theorem sum_cubicBasis1D (H : ℝ) (N i : ℕ) (x : ℝ) : ∑ s : Fin 4, cubicBasis1D H N i s x = 1 := by
  simp only [cubicBasis1D_apply, sum_refBasis]

theorem cubicBasis1D_node {H : ℝ} (hH : H ≠ 0) (N i : ℕ) (s k : Fin 4) :
    cubicBasis1D H N i s (((cubicBaseIdx N i + k.1 : ℕ) : ℝ) * H) = if s = k then 1 else 0 := by
  rw [cubicBasis1D_apply]
  have ht : ((((cubicBaseIdx N i + k.1 : ℕ) : ℝ) * H) - (cubicBaseIdx N i : ℝ) * H) / H =
      (k.1 : ℝ) := by push_cast; field_simp [hH]; ring
  rw [ht, refBasis_natCast]

/-- Continuous 1D piecewise cubic Lagrange interpolation `\Pi_{H,x}` on `[0, N H]`
(`\eqref{Def:cubic_L}`). -/
noncomputable def interp1D (H : ℝ) (N : ℕ) (w : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  if hN : 3 ≤ N then
    let i := min (N - 1) (Nat.floor (x / H))
    ∑ s : Fin 4, w ⟨cubicBaseIdx N i + s.1, cubicBaseIdx_add_lt hN i s⟩ * cubicBasis1D H N i s x
  else 0

theorem interp1D_def (H : ℝ) (N : ℕ) (w : Fin (N + 1) → ℝ) :
    interp1D H N w = fun x ↦
      if hN : 3 ≤ N then
        let i := min (N - 1) (Nat.floor (x / H))
        ∑ s : Fin 4, w ⟨cubicBaseIdx N i + s.1, cubicBaseIdx_add_lt hN i s⟩ *
          cubicBasis1D H N i s x
      else 0 := by unfold interp1D; rfl

theorem interp1D_apply (H : ℝ) (N : ℕ) (w : Fin (N + 1) → ℝ) (x : ℝ) :
    interp1D H N w x =
      if hN : 3 ≤ N then
        let i := min (N - 1) (Nat.floor (x / H))
        ∑ s : Fin 4, w ⟨cubicBaseIdx N i + s.1, cubicBaseIdx_add_lt hN i s⟩ *
          cubicBasis1D H N i s x
      else 0 := by rw [interp1D_def]

/-- Scale invariance of `interp1D`: evaluating at `H * t` equals unit-step evaluation at `t`. -/
theorem interp1D_scale {H : ℝ} (hH : H ≠ 0) (N : ℕ) (w : Fin (N + 1) → ℝ) (t : ℝ) :
    interp1D H N w (H * t) = interp1D 1 N w t := by
  simp only [interp1D_apply, mul_div_cancel_left₀ t hH, div_one]
  split_ifs with hN
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [cubicBasis1D_apply, mul_one, div_one]
    congr 2; field_simp [hH]
  · rfl

section Interp1DLinear
variable (H r : ℝ) (N : ℕ) (w q : Fin (N + 1) → ℝ)
@[simp] theorem interp1D_zero : interp1D H N (0 : Fin (N + 1) → ℝ) = 0 := by
  ext x; rw [interp1D_apply]; split_ifs <;> simp
@[simp] theorem interp1D_add : interp1D H N (w + q) = interp1D H N w + interp1D H N q := by
  ext x; simp only [interp1D_apply, Pi.add_apply]; split_ifs
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring
@[simp] theorem interp1D_sub : interp1D H N (w - q) = interp1D H N w - interp1D H N q := by
  ext x; simp only [interp1D_apply, Pi.sub_apply]; split_ifs
  · rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring
@[simp] theorem interp1D_smul : interp1D H N (r • w) = r • interp1D H N w := by
  ext x; simp only [interp1D_apply, Pi.smul_apply, smul_eq_mul]; split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring
end Interp1DLinear

/-- Cell representation of `interp1D` on every closed coarse subinterval `[i H, (i + 1) H]`. -/
theorem interp1D_eq_cell {H : ℝ} (hH : 0 < H) {N i : ℕ} (hN : 3 ≤ N) (hi : i < N)
    (w : Fin (N + 1) → ℝ) {x : ℝ} (hx : x ∈ Set.Icc ((i : ℝ) * H) (((i + 1 : ℕ) : ℝ) * H)) :
    interp1D H N w x =
      ∑ s : Fin 4, w ⟨cubicBaseIdx N i + s.1, cubicBaseIdx_add_lt hN i s⟩ *
        cubicBasis1D H N i s x := by
  rw [interp1D_apply]; simp only [hN, ↓reduceDIte]
  have hge : (i : ℝ) ≤ x / H := (le_div_iff₀ hH).mpr hx.1
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hfl : Nat.floor (x / H) = i :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg i) hge)).mpr
        ⟨hge, by simpa using (div_lt_iff₀ hH).mpr hlt⟩
    simp only [show min (N - 1) (Nat.floor (x / H)) = i by rw [hfl]; omega]
  · have hfl : Nat.floor (((i + 1 : ℕ) : ℝ) * H / H) = i + 1 := by
      rw [mul_div_cancel_right₀ _ hH.ne']; exact Nat.floor_natCast (i + 1)
    set j := min (N - 1) (i + 1)
    have hjb : cubicBaseIdx N j ≤ i + 1 ∧ i + 1 - cubicBaseIdx N j < 4 := by
      rw [cubicBaseIdx_def]; split_ifs <;> omega
    have hib : cubicBaseIdx N i ≤ i + 1 ∧ i + 1 - cubicBaseIdx N i < 4 := by
      rw [cubicBaseIdx_def]; split_ifs <;> omega
    let kj : Fin 4 := ⟨i + 1 - cubicBaseIdx N j, hjb.2⟩
    let ki : Fin 4 := ⟨i + 1 - cubicBaseIdx N i, hib.2⟩
    have hxj : (((i + 1 : ℕ) : ℝ) * H) = (((cubicBaseIdx N j + kj.1 : ℕ) : ℝ) * H) := by
      congr 1; exact_mod_cast (by dsimp [kj]; omega : i + 1 = cubicBaseIdx N j + kj.1)
    have hxi : (((i + 1 : ℕ) : ℝ) * H) = (((cubicBaseIdx N i + ki.1 : ℕ) : ℝ) * H) := by
      congr 1; exact_mod_cast (by dsimp [ki]; omega : i + 1 = cubicBaseIdx N i + ki.1)
    rw [hfl]
    change (∑ s : Fin 4, w ⟨cubicBaseIdx N j + s.1, _⟩ * cubicBasis1D H N j s _) = _
    conv_lhs => rw [hxj]
    conv_rhs => rw [hxi]
    simp only [cubicBasis1D_node hH.ne', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1; ext; simp only [kj, ki]; omega

/-- `interp1D` reproduces the coarse value `w k` at every coarse node `k * H`. -/
theorem interp1D_node {H : ℝ} (hH : 0 < H) {N : ℕ} (hN : 3 ≤ N) (w : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : interp1D H N w ((k.1 : ℝ) * H) = w k := by
  by_cases hk : k.1 < N
  · rw [interp1D_eq_cell hH hN hk w ⟨le_rfl, by push_cast; nlinarith⟩]
    have hb : cubicBaseIdx N k.1 ≤ k.1 ∧ k.1 - cubicBaseIdx N k.1 < 4 := by
      rw [cubicBaseIdx_def]; split_ifs <;> omega
    let idx : Fin 4 := ⟨k.1 - cubicBaseIdx N k.1, hb.2⟩
    have heq : (k.1 : ℝ) * H = ((cubicBaseIdx N k.1 + idx.1 : ℕ) : ℝ) * H := by
      congr 1; exact_mod_cast (by dsimp [idx]; omega : k.1 = cubicBaseIdx N k.1 + idx.1)
    rw [heq]; simp only [cubicBasis1D_node hH.ne', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; congr 1; ext; simp only [idx]; omega
  · have hkN : k.1 = N := by omega
    rw [interp1D_eq_cell hH hN (by omega : N - 1 < N) w
      ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - 1 ≤ k.1)) hH.le,
       by rw [show (k.1 : ℝ) = ((N - 1 + 1 : ℕ) : ℝ) by
         exact_mod_cast (by omega : k.1 = N - 1 + 1)]⟩]
    have heq : (k.1 : ℝ) * H = ((cubicBaseIdx N (N - 1) + (3 : Fin 4).1 : ℕ) : ℝ) * H := by
      congr 1; rw [cubicBaseIdx_last hN]; exact_mod_cast (by omega : k.1 = N - 3 + 3)
    rw [heq]; simp only [cubicBasis1D_node hH.ne', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1; ext; dsimp only; rw [cubicBaseIdx_last hN]; omega

/-- Discrete 1D piecewise cubic Lagrange interpolation from `Fin (N + 1)` to `Fin (M * N + 1)`. -/
noncomputable def interp1DGrid (N M : ℕ) (w : Fin (N + 1) → ℝ) : Fin (M * N + 1) → ℝ :=
  fun j ↦ interp1D 1 N w ((j.1 : ℝ) / (M : ℝ))

theorem interp1DGrid_def (N M : ℕ) (w : Fin (N + 1) → ℝ) :
    interp1DGrid N M w = fun j ↦ interp1D 1 N w ((j.1 : ℝ) / (M : ℝ)) := by unfold interp1DGrid; rfl

theorem interp1DGrid_apply (N M : ℕ) (w : Fin (N + 1) → ℝ) (j : Fin (M * N + 1)) :
    interp1DGrid N M w j = interp1D 1 N w ((j.1 : ℝ) / (M : ℝ)) := by rw [interp1DGrid_def]

/-- Cell representation of `interp1DGrid` on every closed fine-index cell `[i M, (i + 1) M]`. -/
theorem interp1DGrid_eq_cell {N M i : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (hi : i < N)
    (w : Fin (N + 1) → ℝ) {j : Fin (M * N + 1)} (hj1 : i * M ≤ j.1) (hj2 : j.1 ≤ (i + 1) * M) :
    interp1DGrid N M w j =
      ∑ s : Fin 4, w ⟨cubicBaseIdx N i + s.1, cubicBaseIdx_add_lt hN i s⟩ *
        refBasis s (((j.1 : ℝ) - (cubicBaseIdx N i : ℝ) * (M : ℝ)) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hx : (j.1 : ℝ) / (M : ℝ) ∈ Set.Icc ((i : ℝ) * 1) (((i + 1 : ℕ) : ℝ) * 1) := by
    simp only [mul_one]
    exact ⟨(le_div_iff₀ hMpos).mpr (by exact_mod_cast hj1),
      (div_le_iff₀ hMpos).mpr (by exact_mod_cast hj2)⟩
  rw [interp1DGrid_apply, interp1D_eq_cell one_pos hN hi w hx]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [cubicBasis1D_apply, mul_one, div_one]; congr 2; field_simp [hMpos.ne']

/-- Exact agreement between `interp1DGrid` and continuous `interp1D` at every fine node. -/
theorem interp1DGrid_eq_interp1D {L : ℝ} (hL : 0 < L) {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M)
    (w : Fin (N + 1) → ℝ) (j : Fin (M * N + 1)) :
    interp1DGrid N M w j = interp1D (gridStep L N) N w (gridCoord L (M * N) j.1) := by
  have hH : 0 < gridStep L N := gridStep_pos hL (by omega)
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoord : gridCoord L (M * N) j.1 = gridStep L N * ((j.1 : ℝ) / (M : ℝ)) := by
    simp only [gridCoord_apply, gridStep_apply, Nat.cast_mul]; field_simp [hMne, hNne]
  rw [interp1DGrid_apply, hcoord, interp1D_scale hH.ne']

/-- Discrete interpolation reproduces `w k` at every coarse node `M * k`. -/
theorem interp1DGrid_coarse {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (w : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) :
    interp1DGrid N M w
        ⟨M * k.1, Nat.lt_succ_of_le (Nat.mul_le_mul_left M (Nat.le_of_lt_succ k.2))⟩ =
      w k := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [interp1DGrid_apply]
  have hdiv : (((M * k.1 : ℕ) : ℝ) / (M : ℝ)) = (k.1 : ℝ) * 1 := by
    push_cast; field_simp [hMne]
  rw [hdiv, interp1D_node one_pos hN w k]

theorem interp1DGrid_zero_node {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (w : Fin (N + 1) → ℝ) :
    interp1DGrid N M w 0 = w 0 := by simpa using interp1DGrid_coarse hN hM w 0

theorem interp1DGrid_last_node {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (w : Fin (N + 1) → ℝ) :
    interp1DGrid N M w (Fin.last (M * N)) = w (Fin.last N) := by
  simpa [Fin.last] using interp1DGrid_coarse hN hM w (Fin.last N)

section Interp1DGridLinear
variable (N M : ℕ) (r : ℝ) (w q : Fin (N + 1) → ℝ)
@[simp] theorem interp1DGrid_zero : interp1DGrid N M (0 : Fin (N + 1) → ℝ) = 0 := by
  ext j; rw [interp1DGrid_apply, interp1D_zero]; rfl
@[simp] theorem interp1DGrid_add :
    interp1DGrid N M (w + q) = interp1DGrid N M w + interp1DGrid N M q := by
  ext j; simp only [interp1DGrid_apply, interp1D_add, Pi.add_apply]
@[simp] theorem interp1DGrid_sub :
    interp1DGrid N M (w - q) = interp1DGrid N M w - interp1DGrid N M q := by
  ext j; simp only [interp1DGrid_apply, interp1D_sub, Pi.sub_apply]
@[simp] theorem interp1DGrid_smul : interp1DGrid N M (r • w) = r • interp1DGrid N M w := by
  ext j; simp only [interp1DGrid_apply, interp1D_smul, Pi.smul_apply]
end Interp1DGridLinear

/-- Piecewise cubic Lagrange interpolation `\Pi_{H,x}` along `x`. -/
noncomputable def interpX (Nx Ny Mx : ℕ) (w : GridFun Nx Ny) : GridFun (Mx * Nx) Ny :=
  fun p ↦ interp1DGrid Nx Mx (fun i ↦ w (i, p.2)) p.1
theorem interpX_def (Nx Ny Mx : ℕ) (w : GridFun Nx Ny) :
    interpX Nx Ny Mx w = fun p ↦ interp1DGrid Nx Mx (fun i ↦ w (i, p.2)) p.1 := by
  unfold interpX; rfl
theorem interpX_apply (Nx Ny Mx : ℕ) (w : GridFun Nx Ny) (p : Fin (Mx * Nx + 1) × Fin (Ny + 1)) :
    interpX Nx Ny Mx w p = interp1DGrid Nx Mx (fun i ↦ w (i, p.2)) p.1 := by rw [interpX_def]

/-- Piecewise cubic Lagrange interpolation `\Pi_{H,y}` along `y`. -/
noncomputable def interpY (Nx Ny My : ℕ) (w : GridFun Nx Ny) : GridFun Nx (My * Ny) :=
  fun p ↦ interp1DGrid Ny My (fun j ↦ w (p.1, j)) p.2
theorem interpY_def (Nx Ny My : ℕ) (w : GridFun Nx Ny) :
    interpY Nx Ny My w = fun p ↦ interp1DGrid Ny My (fun j ↦ w (p.1, j)) p.2 := by
  unfold interpY; rfl
theorem interpY_apply (Nx Ny My : ℕ) (w : GridFun Nx Ny) (p : Fin (Nx + 1) × Fin (My * Ny + 1)) :
    interpY Nx Ny My w p = interp1DGrid Ny My (fun j ↦ w (p.1, j)) p.2 := by rw [interpY_def]

/-- Piecewise bi-cubic Lagrange interpolation `\Pi_H := \Pi_{H,y} \Pi_{H,x}`. -/
noncomputable def interp2D (Nx Ny Mx My : ℕ) (w : GridFun Nx Ny) : GridFun (Mx * Nx) (My * Ny) :=
  interpY (Mx * Nx) Ny My (interpX Nx Ny Mx w)
theorem interp2D_def (Nx Ny Mx My : ℕ) (w : GridFun Nx Ny) :
    interp2D Nx Ny Mx My w = interpY (Mx * Nx) Ny My (interpX Nx Ny Mx w) := by
  unfold interp2D; rfl
theorem interp2D_apply (Nx Ny Mx My : ℕ) (w : GridFun Nx Ny)
    (p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1)) :
    interp2D Nx Ny Mx My w p = interpY (Mx * Nx) Ny My (interpX Nx Ny Mx w) p := by
  rw [interp2D_def]

/-- Commutativity of directional interpolation `\Pi_{H,y} \Pi_{H,x} = \Pi_{H,x} \Pi_{H,y}`. -/
theorem interpX_interpY_comm (Nx Ny Mx My : ℕ) (w : GridFun Nx Ny) :
    interpY (Mx * Nx) Ny My (interpX Nx Ny Mx w) =
      interpX Nx (My * Ny) Mx (interpY Nx Ny My w) := by
  ext ⟨i, j⟩
  simp only [interpY_apply, interpX_apply, interp1DGrid_apply, interp1D_apply]
  by_cases hNx : 3 ≤ Nx <;> by_cases hNy : 3 ≤ Ny <;>
    simp only [hNx, hNy, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem interp2D_eq_interpX_interpY (Nx Ny Mx My : ℕ) (w : GridFun Nx Ny) :
    interp2D Nx Ny Mx My w = interpX Nx (My * Ny) Mx (interpY Nx Ny My w) := by
  rw [interp2D_def, interpX_interpY_comm]

section Interp2DLinear
variable (Nx Ny Mx My : ℕ) (r : ℝ) (w q : GridFun Nx Ny)
@[simp] theorem interpX_zero : interpX Nx Ny Mx (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [interpX_apply]; exact congrFun (interp1DGrid_zero Nx Mx) p.1
@[simp] theorem interpX_add :
    interpX Nx Ny Mx (w + q) = interpX Nx Ny Mx w + interpX Nx Ny Mx q := by
  ext p; rw [interpX_apply]; exact congrFun (interp1DGrid_add Nx Mx _ _) p.1
@[simp] theorem interpX_sub :
    interpX Nx Ny Mx (w - q) = interpX Nx Ny Mx w - interpX Nx Ny Mx q := by
  ext p; rw [interpX_apply]; exact congrFun (interp1DGrid_sub Nx Mx _ _) p.1
@[simp] theorem interpX_smul : interpX Nx Ny Mx (r • w) = r • interpX Nx Ny Mx w := by
  ext p; rw [interpX_apply]; exact congrFun (interp1DGrid_smul Nx Mx r _) p.1
@[simp] theorem interpY_zero : interpY Nx Ny My (0 : GridFun Nx Ny) = 0 := by
  ext p; rw [interpY_apply]; exact congrFun (interp1DGrid_zero Ny My) p.2
@[simp] theorem interpY_add :
    interpY Nx Ny My (w + q) = interpY Nx Ny My w + interpY Nx Ny My q := by
  ext p; rw [interpY_apply]; exact congrFun (interp1DGrid_add Ny My _ _) p.2
@[simp] theorem interpY_sub :
    interpY Nx Ny My (w - q) = interpY Nx Ny My w - interpY Nx Ny My q := by
  ext p; rw [interpY_apply]; exact congrFun (interp1DGrid_sub Ny My _ _) p.2
@[simp] theorem interpY_smul : interpY Nx Ny My (r • w) = r • interpY Nx Ny My w := by
  ext p; rw [interpY_apply]; exact congrFun (interp1DGrid_smul Ny My r _) p.2
@[simp] theorem interp2D_zero : interp2D Nx Ny Mx My (0 : GridFun Nx Ny) = 0 := by
  simp [interp2D_def]
@[simp] theorem interp2D_add :
    interp2D Nx Ny Mx My (w + q) = interp2D Nx Ny Mx My w + interp2D Nx Ny Mx My q := by
  simp [interp2D_def]
@[simp] theorem interp2D_sub :
    interp2D Nx Ny Mx My (w - q) = interp2D Nx Ny Mx My w - interp2D Nx Ny Mx My q := by
  simp [interp2D_def]
@[simp] theorem interp2D_smul : interp2D Nx Ny Mx My (r • w) = r • interp2D Nx Ny Mx My w := by
  simp [interp2D_def]
end Interp2DLinear

/-- Bi-cubic interpolation preserves homogeneous Dirichlet boundary values (`V^0_H \to V^0_h`). -/
theorem isZeroBoundary_interp2D {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    IsZeroBoundary (interp2D Nx Ny Mx My w) := by
  rw [isZeroBoundary_iff]; intro ⟨i, j⟩ hp; rcases hp with h | h | h | h
  · rw [interp2D_eq_interpX_interpY, interpX_apply, show i = 0 from Fin.ext h,
      interp1DGrid_zero_node hNx hMx, interpY_apply,
      show (fun k ↦ w (0, k)) = 0 from funext fun k ↦ isZeroBoundary_apply_zero_left hw k,
      interp1DGrid_zero]; rfl
  · rw [interp2D_eq_interpX_interpY, interpX_apply, show i = Fin.last (Mx * Nx) from Fin.ext h,
      interp1DGrid_last_node hNx hMx, interpY_apply,
      show (fun k ↦ w (Fin.last Nx, k)) = 0 from
        funext fun k ↦ isZeroBoundary_apply_last_left hw k,
      interp1DGrid_zero]; rfl
  · rw [interp2D_apply, interpY_apply, show j = 0 from Fin.ext h,
      interp1DGrid_zero_node hNy hMy, interpX_apply,
      show (fun k ↦ w (k, 0)) = 0 from funext fun k ↦ isZeroBoundary_apply_zero_right hw k,
      interp1DGrid_zero]; rfl
  · rw [interp2D_apply, interpY_apply, show j = Fin.last (My * Ny) from Fin.ext h,
      interp1DGrid_last_node hNy hMy, interpX_apply,
      show (fun k ↦ w (k, Fin.last Ny)) = 0 from
        funext fun k ↦ isZeroBoundary_apply_last_right hw k,
      interp1DGrid_zero]; rfl

/-- Bi-cubic interpolation preserves periodic boundary conditions (`V^p_H \to V^p_h`). -/
theorem isPeriodicGrid_interp2D {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (interp2D Nx Ny Mx My w) := by
  rw [isPeriodicGrid_iff]; refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [interp2D_eq_interpX_interpY, interpX_apply, interpX_apply,
      interp1DGrid_zero_node hNx hMx, interp1DGrid_last_node hNx hMx, interpY_apply, interpY_apply]
    exact congrArg (fun f ↦ interp1DGrid Ny My f j) (funext fun k ↦ isPeriodicGrid_x hw k)
  · rw [interp2D_apply, interp2D_apply, interpY_apply, interpY_apply,
      interp1DGrid_zero_node hNy hMy, interp1DGrid_last_node hNy hMy, interpX_apply, interpX_apply]
    exact congrArg (fun f ↦ interp1DGrid Nx Mx f i) (funext fun k ↦ isPeriodicGrid_y hw k)

/-- Bi-cubic interpolation reproduces coarse values at `(Mx * i, My * j)`. -/
theorem interp2D_coarse {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (w : GridFun Nx Ny) (i : Fin (Nx + 1)) (j : Fin (Ny + 1)) :
    interp2D Nx Ny Mx My w
        (⟨Mx * i.1, Nat.lt_succ_of_le (Nat.mul_le_mul_left Mx (Nat.le_of_lt_succ i.2))⟩,
         ⟨My * j.1, Nat.lt_succ_of_le (Nat.mul_le_mul_left My (Nat.le_of_lt_succ j.2))⟩) =
      w (i, j) := by
  rw [interp2D_apply, interpY_apply, interp1DGrid_coarse hNy hMy, interpX_apply,
    interp1DGrid_coarse hNx hMx]

/-- Exact agreement between `interp2D` and iterated continuous `interp1D` at fine grid points. -/
theorem interp2D_eq_interp1D {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {Nx Ny Mx My : ℕ}
    (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (w : GridFun Nx Ny)
    (p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1)) :
    interp2D Nx Ny Mx My w p =
      interp1D (gridStep Ly Ny) Ny
        (fun j ↦ interp1D (gridStep Lx Nx) Nx (fun i ↦ w (i, j)) (gridCoord Lx (Mx * Nx) p.1.1))
        (gridCoord Ly (My * Ny) p.2.1) := by
  rw [interp2D_apply, interpY_apply, interp1DGrid_eq_interp1D hLy hNy hMy]
  congr 1; ext j; rw [interpX_apply, interp1DGrid_eq_interp1D hLx hNx hMx]

end BasisAndInterp

/-! ### 2. Sharp Basis Bounds (`lem:basis_bounds`) and Exact Lebesgue Function Bounds -/

section BasisBounds

private lemma sqrt3_lt_two : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
private lemma five_halves_lt_sqrt7 : (5 / 2 : ℝ) < Real.sqrt 7 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num
private lemma sqrt7_lt_eight_thirds : Real.sqrt 7 < 8 / 3 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem abs_refBasis_zero_Icc_01 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : |refBasis 0 t| ≤ 1 := by
  rw [refBasis_zero]
  have h1 : 0 ≤ (1 - t) * (2 - t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])
  have h2 : (1 - t) * (2 - t) ≤ 2 := by nlinarith [ht.1, ht.2]
  rw [abs_of_nonneg (by nlinarith [ht.2])]; nlinarith [ht.1, ht.2]

theorem abs_refBasis_zero_Icc_13 {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 3) :
    |refBasis 0 t| ≤ Real.sqrt 3 / 27 := by
  rw [refBasis_zero]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : (t - 2) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hid : (Real.sqrt 3 / 27) ^ 2 - (-((t - 1) * (t - 2) * (t - 3)) / 6) ^ 2 =
      ((t - 2) ^ 2 - 1 / 3) ^ 2 * (4 / 3 - (t - 2) ^ 2) / 36 := by
    rw [show (Real.sqrt 3 / 27) ^ 2 = 3 / 729 by rw [div_pow, hsq3]; norm_num]; ring
  have hdiff : 0 ≤ (Real.sqrt 3 / 27) ^ 2 - (-((t - 1) * (t - 2) * (t - 3)) / 6) ^ 2 := by
    rw [hid]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
  exact abs_le_of_sq_le_sq (by linarith) (by positivity)

theorem abs_refBasis_one_Icc_01 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |refBasis 1 t| ≤ (7 * Real.sqrt 7 + 10) / 27 := by
  rw [refBasis_one]; set r := Real.sqrt 7
  have hr2 : r ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hrpos : 0 ≤ r := Real.sqrt_nonneg 7
  have hnn : 0 ≤ t * (t - 2) * (t - 3) / 2 := by
    have h1 : 0 ≤ (2 - t) * (3 - t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])
    nlinarith [ht.1]
  have hid : t * (t - 2) * (t - 3) - 2 * (7 * r + 10) / 27 =
      (t - (5 - r) / 3) ^ 2 * (t - (5 + 2 * r) / 3) := by
    have hpoly : t * (t - 2) * (t - 3) - 2 * (7 * r + 10) / 27 =
        (t - (5 - r) / 3) ^ 2 * (t - (5 + 2 * r) / 3) +
          (t / 3 + (2 * r - 15) / 27) * (r ^ 2 - 7) := by ring
    rw [hpoly, hr2]; ring
  have hneg : t * (t - 2) * (t - 3) - 2 * (7 * r + 10) / 27 ≤ 0 :=
    hid ▸ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [ht.2])
  rw [abs_of_nonneg hnn]; linarith

theorem abs_refBasis_one_Icc_12 {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) : |refBasis 1 t| ≤ 1 := by
  rw [refBasis_one]
  have hnn : 0 ≤ t * (t - 2) * (t - 3) / 2 := by
    have h1 : 0 ≤ (2 - t) * (3 - t) := mul_nonneg (by linarith [ht.2]) (by linarith [ht.2])
    nlinarith [ht.1]
  have h1 : t * (t - 2) * (t - 3) - 2 = (t - 1) * ((t - 2) ^ 2 - 2) := by ring
  have h2 : (t - 2) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  rw [abs_of_nonneg hnn]; nlinarith [ht.1]

theorem abs_refBasis_one_Icc_23 {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) :
    |refBasis 1 t| ≤ (7 * Real.sqrt 7 - 10) / 27 := by
  rw [refBasis_one]; set r := Real.sqrt 7
  have hr2 : r ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hrpos : 0 ≤ r := Real.sqrt_nonneg 7
  have hnp : t * (t - 2) * (t - 3) / 2 ≤ 0 := by
    have h1 : (t - 2) * (t - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith [ht.1]
  have hid : t * (t - 2) * (t - 3) + 2 * (7 * r - 10) / 27 =
      (t - (5 + r) / 3) ^ 2 * (t - (5 - 2 * r) / 3) := by
    have hpoly : t * (t - 2) * (t - 3) + 2 * (7 * r - 10) / 27 =
        (t - (5 + r) / 3) ^ 2 * (t - (5 - 2 * r) / 3) +
          (t / 3 + (-2 * r - 15) / 27) * (r ^ 2 - 7) := by ring
    rw [hpoly, hr2]; ring
  have hge : 0 ≤ t * (t - 2) * (t - 3) + 2 * (7 * r - 10) / 27 :=
    hid ▸ mul_nonneg (sq_nonneg _) (by linarith [ht.1])
  rw [abs_of_nonpos hnp]; linarith

theorem abs_refBasis_two_Icc_01 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |refBasis 2 t| ≤ (7 * Real.sqrt 7 - 10) / 27 := by
  rw [← refBasis_symm 2 t]; exact abs_refBasis_one_Icc_23 ⟨by linarith [ht.2], by linarith [ht.1]⟩
theorem abs_refBasis_two_Icc_12 {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) : |refBasis 2 t| ≤ 1 := by
  rw [← refBasis_symm 2 t]; exact abs_refBasis_one_Icc_12 ⟨by linarith [ht.2], by linarith [ht.1]⟩
theorem abs_refBasis_two_Icc_23 {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) :
    |refBasis 2 t| ≤ (7 * Real.sqrt 7 + 10) / 27 := by
  rw [← refBasis_symm 2 t]; exact abs_refBasis_one_Icc_01 ⟨by linarith [ht.2], by linarith [ht.1]⟩
theorem abs_refBasis_three_Icc_02 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    |refBasis 3 t| ≤ Real.sqrt 3 / 27 := by
  rw [← refBasis_symm 3 t]; exact abs_refBasis_zero_Icc_13 ⟨by linarith [ht.2], by linarith [ht.1]⟩
theorem abs_refBasis_three_Icc_23 {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) : |refBasis 3 t| ≤ 1 := by
  rw [← refBasis_symm 3 t]; exact abs_refBasis_zero_Icc_01 ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Exact Lebesgue function identity and bound on `[0, 1]`. -/
theorem lebesgue_refBasis_Icc_01 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∑ s : Fin 4, |refBasis s t| = 1 + t * (1 - t) * (3 - t)) ∧
      ∑ s : Fin 4, |refBasis s t| ≤ 7 / 4 := by
  have h0 : 0 ≤ refBasis 0 t := by
    rw [refBasis_zero]; nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
      (show 0 ≤ 2 - t by linarith [ht.2]), ht.2]
  have h1 : 0 ≤ refBasis 1 t := by
    rw [refBasis_one]; nlinarith [mul_nonneg (show 0 ≤ 2 - t by linarith [ht.2])
      (show 0 ≤ 3 - t by linarith [ht.2]), ht.1]
  have h2 : refBasis 2 t ≤ 0 := by
    rw [refBasis_two]; nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
      (show 0 ≤ 3 - t by linarith [ht.2]), ht.1]
  have h3 : 0 ≤ refBasis 3 t := by
    rw [refBasis_three]; nlinarith [mul_nonneg (show 0 ≤ 1 - t by linarith [ht.2])
      (show 0 ≤ 2 - t by linarith [ht.2]), ht.1]
  have heq : ∑ s : Fin 4, |refBasis s t| = 1 + t * (1 - t) * (3 - t) := by
    rw [Fin.sum_univ_four, abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg h3]
    simp only [refBasis_zero, refBasis_one, refBasis_two, refBasis_three]; ring
  have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  exact ⟨heq, by rw [heq]; nlinarith [ht.1, ht.2]⟩

/-- Exact Lebesgue function identity and bound on `[1, 2]`. -/
theorem lebesgue_refBasis_Icc_12 {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    (∑ s : Fin 4, |refBasis s t| = 1 + (t - 1) * (2 - t)) ∧
      ∑ s : Fin 4, |refBasis s t| ≤ 5 / 4 := by
  have h0 : refBasis 0 t ≤ 0 := by
    rw [refBasis_zero]; nlinarith [mul_nonneg (show 0 ≤ 2 - t by linarith [ht.2])
      (show 0 ≤ 3 - t by linarith [ht.2]), ht.1]
  have h1 : 0 ≤ refBasis 1 t := by
    rw [refBasis_one]; nlinarith [mul_nonneg (show 0 ≤ 2 - t by linarith [ht.2])
      (show 0 ≤ 3 - t by linarith [ht.2]), ht.1]
  have h2 : 0 ≤ refBasis 2 t := by
    rw [refBasis_two]; nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith [ht.1])
      (show 0 ≤ 3 - t by linarith [ht.2]), ht.1]
  have h3 : refBasis 3 t ≤ 0 := by
    rw [refBasis_three]; nlinarith [mul_nonneg (show 0 ≤ t - 1 by linarith [ht.1])
      (show 0 ≤ 2 - t by linarith [ht.2]), ht.1]
  have heq : ∑ s : Fin 4, |refBasis s t| = 1 + (t - 1) * (2 - t) := by
    rw [Fin.sum_univ_four, abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonpos h3]
    simp only [refBasis_zero, refBasis_one, refBasis_two, refBasis_three]; ring
  exact ⟨heq, by rw [heq]; nlinarith [sq_nonneg (t - 3 / 2)]⟩

/-- Exact Lebesgue function identity and bound on `[2, 3]`. -/
theorem lebesgue_refBasis_Icc_23 {t : ℝ} (ht : t ∈ Set.Icc (2 : ℝ) 3) :
    (∑ s : Fin 4, |refBasis s t| = 1 + (3 - t) * (t - 2) * t) ∧
      ∑ s : Fin 4, |refBasis s t| ≤ 7 / 4 := by
  have h0 : refBasis 0 t = refBasis 3 (3 - t) := (refBasis_symm 0 t).symm
  have h1 : refBasis 1 t = refBasis 2 (3 - t) := (refBasis_symm 1 t).symm
  have h2 : refBasis 2 t = refBasis 1 (3 - t) := (refBasis_symm 2 t).symm
  have h3 : refBasis 3 t = refBasis 0 (3 - t) := (refBasis_symm 3 t).symm
  have hsym : ∑ s : Fin 4, |refBasis s t| = ∑ s : Fin 4, |refBasis s (3 - t)| := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3]; ring
  have h := lebesgue_refBasis_Icc_01 (t := 3 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hsym]; exact ⟨by rw [h.1]; ring, h.2⟩

/-- Uniform Lebesgue function bound `\sum_{s=0}^3 |\phi_s(t)| \le 7/4` on `[0, 3]`. -/
theorem lebesgue_refBasis_le_seven_fourths {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 3) :
    ∑ s : Fin 4, |refBasis s t| ≤ 7 / 4 := by
  by_cases h1 : t ≤ 1
  · exact (lebesgue_refBasis_Icc_01 ⟨ht.1, h1⟩).2
  · by_cases h2 : t ≤ 2
    · exact (lebesgue_refBasis_Icc_12 ⟨le_of_not_ge h1, h2⟩).2.trans (by norm_num)
    · exact (lebesgue_refBasis_Icc_23 ⟨le_of_not_ge h2, ht.2⟩).2

/-- **Lemma `lem:basis_bounds`**: all twelve sharp bounds for `\phi^x_{i,s}(x)` on
`[x^H_{i-1}, x^H_i]`, `[x^H_i, x^H_{i+1}]`, and `[x^H_{i+1}, x^H_{i+2}]` (`1 \le i \le N - 2`). -/
theorem cubicBasis1D_bounds {H : ℝ} (hH : 0 < H) {N i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2) :
    (∀ x ∈ Set.Icc (((i - 1 : ℕ) : ℝ) * H) ((i : ℝ) * H),
      |cubicBasis1D H N i 0 x| ≤ 1 ∧
      |cubicBasis1D H N i 1 x| ≤ (7 * Real.sqrt 7 + 10) / 27 ∧
      |cubicBasis1D H N i 2 x| ≤ (7 * Real.sqrt 7 - 10) / 27 ∧
      |cubicBasis1D H N i 3 x| ≤ Real.sqrt 3 / 27) ∧
    (∀ x ∈ Set.Icc ((i : ℝ) * H) (((i + 1 : ℕ) : ℝ) * H),
      |cubicBasis1D H N i 0 x| ≤ Real.sqrt 3 / 27 ∧
      |cubicBasis1D H N i 1 x| ≤ 1 ∧
      |cubicBasis1D H N i 2 x| ≤ 1 ∧
      |cubicBasis1D H N i 3 x| ≤ Real.sqrt 3 / 27) ∧
    (∀ x ∈ Set.Icc (((i + 1 : ℕ) : ℝ) * H) (((i + 2 : ℕ) : ℝ) * H),
      |cubicBasis1D H N i 0 x| ≤ Real.sqrt 3 / 27 ∧
      |cubicBasis1D H N i 1 x| ≤ (7 * Real.sqrt 7 - 10) / 27 ∧
      |cubicBasis1D H N i 2 x| ≤ (7 * Real.sqrt 7 + 10) / 27 ∧
      |cubicBasis1D H N i 3 x| ≤ 1) := by
  have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1]; simp
  have hbase : cubicBaseIdx N i = i - 1 := cubicBaseIdx_interior hi1 hi2
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have ht : (x - (cubicBaseIdx N i : ℝ) * H) / H ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hbase, hcast]; rw [hcast] at hx
      exact ⟨(le_div_iff₀ hH).mpr (by linarith [hx.1]), (div_le_iff₀ hH).mpr (by linarith [hx.2])⟩
    exact ⟨abs_refBasis_zero_Icc_01 ht, abs_refBasis_one_Icc_01 ht,
      abs_refBasis_two_Icc_01 ht, abs_refBasis_three_Icc_02 ⟨ht.1, ht.2.trans (by norm_num)⟩⟩
  · have ht : (x - (cubicBaseIdx N i : ℝ) * H) / H ∈ Set.Icc (1 : ℝ) 2 := by
      rw [hbase, hcast]; push_cast at hx
      exact ⟨(le_div_iff₀ hH).mpr (by linarith [hx.1]), (div_le_iff₀ hH).mpr (by linarith [hx.2])⟩
    exact ⟨abs_refBasis_zero_Icc_13 ⟨ht.1, ht.2.trans (by norm_num)⟩, abs_refBasis_one_Icc_12 ht,
      abs_refBasis_two_Icc_12 ht,
      abs_refBasis_three_Icc_02 ⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht.1, ht.2⟩⟩
  · have ht : (x - (cubicBaseIdx N i : ℝ) * H) / H ∈ Set.Icc (2 : ℝ) 3 := by
      rw [hbase, hcast]; push_cast at hx
      exact ⟨(le_div_iff₀ hH).mpr (by linarith [hx.1]), (div_le_iff₀ hH).mpr (by linarith [hx.2])⟩
    exact ⟨abs_refBasis_zero_Icc_13 ⟨(by norm_num : (1 : ℝ) ≤ 2).trans ht.1, ht.2⟩,
      abs_refBasis_one_Icc_23 ht, abs_refBasis_two_Icc_23 ht, abs_refBasis_three_Icc_23 ht⟩

end BasisBounds

/-! ### 3. Constants `C_3`, `C_4`, and Boundedness Lemmas (`L^2` and `L^\infty`) -/

section Boundedness

/-- Discrete `L^2` interpolation stability constant `C_3` (`lem:Lagrange_bounds_L2`). -/
noncomputable def lagrangeConstC3 : ℝ :=
  4 * ((3 + 27 ^ 2 + (10 + 7 * Real.sqrt 7) ^ 2) / 27 ^ 2)
theorem lagrangeConstC3_def :
    lagrangeConstC3 = 4 * ((3 + 27 ^ 2 + (10 + 7 * Real.sqrt 7) ^ 2) / 27 ^ 2) := by
  unfold lagrangeConstC3; rfl
theorem eight_lt_lagrangeConstC3 : (8 : ℝ) < lagrangeConstC3 := by
  rw [lagrangeConstC3_def]; nlinarith [five_halves_lt_sqrt7]
theorem lagrangeConstC3_pos : 0 < lagrangeConstC3 := lt_trans (by norm_num) eight_lt_lagrangeConstC3

/-- Discrete `L^\infty` interpolation stability constant `C_4` (`lem:Lagrange_bounds_Inf`). -/
noncomputable def lagrangeConstC4 : ℝ := ((54 + 2 * Real.sqrt 3) / 27) ^ 2
theorem lagrangeConstC4_def : lagrangeConstC4 = ((54 + 2 * Real.sqrt 3) / 27) ^ 2 := by
  unfold lagrangeConstC4; rfl
theorem lagrangeConstC4_pos : 0 < lagrangeConstC4 := by rw [lagrangeConstC4_def]; positivity

private lemma abs_interp1DGrid_le {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M) (w : Fin (N + 1) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ k : Fin (N + 1), |w k| ≤ B) (j : Fin (M * N + 1)) :
    |interp1DGrid N M w j| ≤ (7 / 4 : ℝ) * B := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set i := min (N - 1) (j.1 / M)
  have hi_lt : i < N := by omega
  have hj1 : i * M ≤ j.1 := (Nat.le_div_iff_mul_le hM).mp (Nat.min_le_right _ _)
  have hj2 : j.1 ≤ (i + 1) * M := by
    by_cases hlt : j.1 / M < N - 1
    · rw [show i = j.1 / M from min_eq_right hlt.le]
      exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self _))
    · have hj := j.isLt; rw [show i = N - 1 from min_eq_left (by omega)]
      have h1 : N - 1 + 1 = N := by omega
      rw [h1]; nlinarith
  rw [interp1DGrid_eq_cell hN hM hi_lt w hj1 hj2]
  set b := cubicBaseIdx N i
  set t := ((j.1 : ℝ) - (b : ℝ) * (M : ℝ)) / (M : ℝ)
  have hbi : b ≤ i ∧ i + 1 ≤ b + 3 :=
    (fun m (hm : m < N) ↦ show cubicBaseIdx N m ≤ m ∧ m + 1 ≤ cubicBaseIdx N m + 3 by
      rw [cubicBaseIdx_def]; split_ifs <;> omega) i hi_lt
  have ht : t ∈ Set.Icc (0 : ℝ) 3 := by
    have hlow : (b : ℝ) * (M : ℝ) ≤ (j.1 : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right M hbi.1).trans hj1
    have hhi : (j.1 : ℝ) ≤ ((b + 3 : ℕ) : ℝ) * (M : ℝ) := by
      exact_mod_cast hj2.trans (Nat.mul_le_mul_right M hbi.2)
    push_cast at hhi
    exact ⟨(le_div_iff₀ hMpos).mpr (by linarith), (div_le_iff₀ hMpos).mpr (by linarith)⟩
  calc |∑ s : Fin 4, w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩ * refBasis s t|
      ≤ ∑ s : Fin 4, |w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩ * refBasis s t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : Fin 4, |w ⟨b + s.1, cubicBaseIdx_add_lt hN i s⟩| * |refBasis s t| :=
        Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ s : Fin 4, B * |refBasis s t| :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)
    _ = (∑ s : Fin 4, |refBasis s t|) * B := by rw [← Finset.mul_sum, mul_comm]
    _ ≤ (7 / 4 : ℝ) * B := mul_le_mul_of_nonneg_right (lebesgue_refBasis_le_seven_fourths ht) hB

/-- Unconditional discrete `L^\infty` boundedness of `interp2D` with constant `C_4`. -/
theorem lagrange_bounds_Inf {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) (w : GridFun Nx Ny) :
    normInf (interp2D Nx Ny Mx My w) ≤ lagrangeConstC4 * normInf w := by
  have hsq : (7 / 4 : ℝ) ^ 2 ≤ lagrangeConstC4 := by
    rw [lagrangeConstC4_def]; nlinarith [Real.sqrt_nonneg 3]
  refine (normInf_le_iff.mpr fun ⟨i, j⟩ ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hsq (normInf_nonneg w))
  rw [interp2D_apply, interpY_apply]
  have hx : ∀ l : Fin (Ny + 1), |interpX Nx Ny Mx w (i, l)| ≤ (7 / 4 : ℝ) * normInf w := fun l ↦ by
    rw [interpX_apply]
    exact abs_interp1DGrid_le hNx hMx _ (normInf_nonneg w) (fun k ↦ abs_apply_le_normInf w (k, l)) i
  calc |interp1DGrid Ny My (fun l ↦ interpX Nx Ny Mx w (i, l)) j|
      ≤ (7 / 4 : ℝ) * ((7 / 4 : ℝ) * normInf w) :=
        abs_interp1DGrid_le hNy hMy _ (mul_nonneg (by norm_num) (normInf_nonneg w)) hx j
    _ = (7 / 4 : ℝ) ^ 2 * normInf w := by ring

/-- **Lemma `lem:Lagrange_bounds_Inf`**: for `w \in \mathcal{V}_H^0`, `\Pi_H w \in \mathcal{V}_h^0`
and `\|\Pi_H w\|_{h,\infty} \le C_4 \|w\|_{H,\infty}`. -/
theorem lagrange_bounds_Inf_zeroBoundary {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    IsZeroBoundary (interp2D Nx Ny Mx My w) ∧
      normInf (interp2D Nx Ny Mx My w) ≤ lagrangeConstC4 * normInf w :=
  ⟨isZeroBoundary_interp2D hNx hNy hMx hMy hw, lagrange_bounds_Inf hNx hNy hMx hMy w⟩

/-- **Lemma `lemp:Lagrange_bounds_Inf`**: for `w \in \mathcal{V}_H^p`, `\Pi_H w \in \mathcal{V}_h^p`
and `\|\Pi_H w\|_{h,\infty} \le C_4 \|w\|_{H,\infty}`. -/
theorem lagrange_bounds_Inf_periodic {Nx Ny Mx My : ℕ} (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny)
    (hMx : 1 ≤ Mx) (hMy : 1 ≤ My) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    IsPeriodicGrid (interp2D Nx Ny Mx My w) ∧
      normInf (interp2D Nx Ny Mx My w) ≤ lagrangeConstC4 * normInf w :=
  ⟨isPeriodicGrid_interp2D hNx hNy hMx hMy hw, lagrange_bounds_Inf hNx hNy hMx hMy w⟩

/-- Witness for the intermediate proof-step discrepancy in Lemma `lemp:Lagrange_bounds_Inf`: on
`(0, H_y)`, `|\phi^y_{0,0}(H_y/2)| = 5/16 > \sqrt{3}/27`, and the sum of the four termwise basis
maxima strictly exceeds `(54 + 2\sqrt{3})/27` (while the lemma holds via the exact Lebesgue sum). -/
theorem lemp_lagrange_inf_proof_step_counterexample {H : ℝ} (hH : 0 < H) (N : ℕ) :
    (|refBasis 0 (1 / 2)| = 5 / 16 ∧ Real.sqrt 3 / 27 < |refBasis 0 (1 / 2)|) ∧
    (|cubicBasis1D H N 0 0 (H / 2)| = 5 / 16 ∧
      Real.sqrt 3 / 27 < |cubicBasis1D H N 0 0 (H / 2)|) ∧
    (54 + 2 * Real.sqrt 3) / 27 <
      1 + (7 * Real.sqrt 7 + 10) / 27 + (7 * Real.sqrt 7 - 10) / 27 + Real.sqrt 3 / 27 := by
  have href : |refBasis 0 (1 / 2)| = 5 / 16 := by rw [refBasis_zero]; norm_num
  have hgt : Real.sqrt 3 / 27 < 5 / 16 := by linarith [sqrt3_lt_two]
  have hcb : cubicBasis1D H N 0 0 (H / 2) = refBasis 0 (1 / 2) := by
    rw [cubicBasis1D_apply, cubicBaseIdx_zero]; congr 1; field_simp [hH.ne']; ring
  refine ⟨⟨href, href ▸ hgt⟩, ⟨by rw [hcb, href], by rw [hcb, href]; exact hgt⟩, ?_⟩
  linarith [five_halves_lt_sqrt7, sqrt3_lt_two]

private lemma sq_sum_mul_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ k ∈ s, a k * b k) ^ 2 ≤ (∑ k ∈ s, |a k|) * ∑ k ∈ s, |a k| * b k ^ 2 := by
  have h1 : |∑ k ∈ s, a k * b k| ≤ ∑ k ∈ s, Real.sqrt |a k| * (Real.sqrt |a k| * |b k|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]))
  have h2 : (∑ k ∈ s, a k * b k) ^ 2 ≤
      (∑ k ∈ s, Real.sqrt |a k| * (Real.sqrt |a k| * |b k|)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ Real.sqrt |a k|)
    (fun k ↦ Real.sqrt |a k| * |b k|)
  have h4 : ∑ k ∈ s, Real.sqrt |a k| ^ 2 = ∑ k ∈ s, |a k| :=
    Finset.sum_congr rfl fun _ _ ↦ Real.sq_sqrt (abs_nonneg _)
  have h5 : ∑ k ∈ s, (Real.sqrt |a k| * |b k|) ^ 2 = ∑ k ∈ s, |a k| * b k ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
  rw [h4, h5] at h3; exact h2.trans h3

private def wrapPeriodicIdx (N : ℕ) (hN : 1 ≤ N) (idx : Fin (N + 1)) : Fin N :=
  if idx.1 = 0 then ⟨N - 1, by omega⟩ else ⟨idx.1 - 1, by omega⟩

private lemma periodic_sq_eq_wrap {N : ℕ} (hN : 1 ≤ N) {w : Fin (N + 1) → ℝ}
    (hw : w 0 = w (Fin.last N)) (idx : Fin (N + 1)) :
    w idx ^ 2 = w (pIdx (wrapPeriodicIdx N hN idx)) ^ 2 := by
  unfold wrapPeriodicIdx; split_ifs with h0
  · rw [show idx = 0 from Fin.ext h0, hw]; congr 2; ext; simp; omega
  · congr 2; ext; simp; omega

private lemma sum_pIdx_mul_split {N M : ℕ} (f : Fin (M * N + 1) → ℝ) :
    ∑ j : Fin (M * N), f (pIdx j) =
      ∑ k : Fin N, ∑ r : Fin M, f ⟨k.1 * M + r.1 + 1, by nlinarith [k.isLt, r.isLt]⟩ := by
  symm; rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun (p : Fin N × Fin M) _ ↦
      ⟨p.1.1 * M + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨k₁, r₁⟩ _ ⟨k₂, r₂⟩ _ h
    have hv : k₁.1 * M + r₁.1 = k₂.1 * M + r₂.1 := congrArg Fin.val h
    have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r₁)
    have h1 : (k₁.1 * M + r₁.1) / M = k₁.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt r₁.isLt, add_zero]
    have h2 : (k₂.1 * M + r₂.1) / M = k₂.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt r₂.isLt, add_zero]
    have hk : k₁.1 = k₂.1 := by rw [← h1, hv, h2]
    have hr : r₁.1 = r₂.1 := by rw [hk] at hv; exact Nat.add_left_cancel hv
    exact Prod.ext (Fin.ext hk) (Fin.ext hr)
  · intro j _
    have hM : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact absurd j.isLt (by omega))
    have hj := j.isLt
    refine ⟨(⟨j.1 / M, (Nat.div_lt_iff_lt_mul hM).mpr (by nlinarith)⟩,
      ⟨j.1 % M, Nat.mod_lt _ hM⟩), Finset.mem_univ _, ?_⟩
    ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod]

private lemma sum_four_distinct_le {N : ℕ} {u : Fin N → ℝ} (hu : ∀ m, 0 ≤ u m)
    {a b c d : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w₁ w₂ w₃ w₄ K : ℝ}
    (h1 : w₁ ≤ K) (h2 : w₂ ≤ K) (h3 : w₃ ≤ K) (h4 : w₄ ≤ K) (hK : 0 ≤ K) :
    w₁ * u a + w₂ * u b + w₃ * u c + w₄ * u d ≤ K * ∑ m : Fin N, u m := by
  let S : Finset (Fin N) := {a, b, c, d}
  have hS : ∑ m ∈ S, u m = u a + u b + u c + u d := by
    have ha : a ∉ ({b, c, d} : Finset (Fin N)) := by simp [hab, hac, had]
    have hb : b ∉ ({c, d} : Finset (Fin N)) := by simp [hbc, hbd]
    have hc : c ∉ ({d} : Finset (Fin N)) := by simp [hcd]
    simp only [S, Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_insert hc,
      Finset.sum_singleton]; ring
  calc w₁ * u a + w₂ * u b + w₃ * u c + w₄ * u d
      ≤ K * (u a + u b + u c + u d) := by nlinarith [hu a, hu b, hu c, hu d]
    _ = K * ∑ m ∈ S, u m := by rw [hS]
    _ ≤ K * ∑ m : Fin N, u m := mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hu) hK

private lemma interp1DGrid_periodic_L2_sq {N M : ℕ} (hN : 3 ≤ N) (hM : 1 ≤ M)
    {w : Fin (N + 1) → ℝ} (hw : w 0 = w (Fin.last N)) :
    (1 / (M : ℝ)) * ∑ j : Fin (M * N), (interp1DGrid N M w (pIdx j)) ^ 2 ≤
      lagrangeConstC3 * ∑ m : Fin N, w (pIdx m) ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN1 : 1 ≤ N := by omega
  let u : Fin N → ℝ := fun m ↦ w (pIdx m) ^ 2
  have hu_nn : ∀ m : Fin N, 0 ≤ u m := fun m ↦ sq_nonneg _
  let A := (7 * Real.sqrt 7 + 10) / 27
  let B := (7 * Real.sqrt 7 - 10) / 27
  let C := Real.sqrt 3 / 27
  have hA_lt : A < 11 / 10 := by dsimp [A]; linarith [sqrt7_lt_eight_thirds]
  have hB_lt : B < 11 / 10 := by dsimp [B]; linarith [sqrt7_lt_eight_thirds]
  have hC_lt : C < 2 / 27 := by dsimp [C]; linarith [sqrt3_lt_two]
  let c0 : Fin 4 → ℝ := fun s ↦ match s with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => A | ⟨2, _⟩ => B | ⟨3, _⟩ => C
  let c2 : Fin 4 → ℝ := fun s ↦ match s with | ⟨0, _⟩ => C | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => C
  let c3 : Fin 4 → ℝ := fun s ↦ match s with | ⟨0, _⟩ => C | ⟨1, _⟩ => B | ⟨2, _⟩ => A | ⟨3, _⟩ => 1
  let cellVal : Fin N → ℝ := fun k ↦
    if k.1 = 0 then (7 / 4 : ℝ) * ∑ s : Fin 4, c0 s * u (wrapPeriodicIdx N hN1 ⟨s.1, by omega⟩)
    else if k.1 = N - 1 then
      (7 / 4 : ℝ) * ∑ s : Fin 4, c3 s * u (wrapPeriodicIdx N hN1 ⟨N - 3 + s.1, by omega⟩)
    else (5 / 4 : ℝ) * ∑ s : Fin 4,
      c2 s * u (wrapPeriodicIdx N hN1 ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩)
  have hcell : ∀ k : Fin N,
      (1 / (M : ℝ)) * ∑ r : Fin M,
          (interp1DGrid N M w ⟨k.1 * M + r.1 + 1, by nlinarith [k.isLt, r.isLt]⟩) ^ 2 ≤
        cellVal k := by
    intro k
    have havg : ∀ r : Fin M,
        (interp1DGrid N M w ⟨k.1 * M + r.1 + 1, by nlinarith [k.isLt, r.isLt]⟩) ^ 2 ≤
          cellVal k := by
      intro r
      rw [interp1DGrid_eq_cell hN hM k.isLt w (by dsimp; omega) (by dsimp; nlinarith [r.isLt])]
      set t := (((k.1 * M + r.1 + 1 : ℕ) : ℝ) - (cubicBaseIdx N k.1 : ℝ) * (M : ℝ)) / (M : ℝ)
      have hcomm : (∑ s : Fin 4, w ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩ *
            refBasis s t) ^ 2 =
          (∑ s : Fin 4, refBasis s t *
            w ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩) ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]; refine (sq_sum_mul_le Finset.univ _ _).trans ?_
      dsimp only [cellVal]; split_ifs with hk0 hkl
      · have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
          have hr : (r.1 + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r.1 + 1 ≤ M)
          refine ⟨(le_div_iff₀ hMpos).mpr ?_, (div_le_iff₀ hMpos).mpr ?_⟩ <;>
            (simp only [hk0, cubicBaseIdx_zero]; push_cast; linarith)
        refine mul_le_mul (lebesgue_refBasis_Icc_01 ht).2 (Finset.sum_le_sum fun s _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
        rw [show (⟨cubicBaseIdx N k.1 + s.1, _⟩ : Fin (N + 1)) = ⟨s.1, by omega⟩ by ext; simp [hk0],
          periodic_sq_eq_wrap hN1 hw]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        fin_cases s
        · exact abs_refBasis_zero_Icc_01 ht
        · exact abs_refBasis_one_Icc_01 ht
        · exact abs_refBasis_two_Icc_01 ht
        · exact abs_refBasis_three_Icc_02 ⟨ht.1, ht.2.trans (by norm_num)⟩
      · have ht : t ∈ Set.Icc (2 : ℝ) 3 := by
          have h1 : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := by rw [Nat.cast_sub hN]; norm_num
          have h2 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN1]; simp
          have hr : (r.1 + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r.1 + 1 ≤ M)
          refine ⟨(le_div_iff₀ hMpos).mpr ?_, (div_le_iff₀ hMpos).mpr ?_⟩ <;>
            (simp only [hkl, cubicBaseIdx_last hN]; push_cast; rw [h1, h2]; nlinarith)
        refine mul_le_mul (lebesgue_refBasis_Icc_23 ht).2 (Finset.sum_le_sum fun s _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
        rw [show (⟨cubicBaseIdx N k.1 + s.1, _⟩ : Fin (N + 1)) = ⟨N - 3 + s.1, by omega⟩ by
              ext; simp [hkl, cubicBaseIdx_last hN], periodic_sq_eq_wrap hN1 hw]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        fin_cases s
        · exact abs_refBasis_zero_Icc_13 ⟨(by norm_num : (1 : ℝ) ≤ 2).trans ht.1, ht.2⟩
        · exact abs_refBasis_one_Icc_23 ht
        · exact abs_refBasis_two_Icc_23 ht
        · exact abs_refBasis_three_Icc_23 ht
      · have hk1 : 1 ≤ k.1 := by omega
        have hk2 : k.1 ≤ N - 2 := by omega
        have ht : t ∈ Set.Icc (1 : ℝ) 2 := by
          have hsub : ((k.1 - 1 : ℕ) : ℝ) = (k.1 : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
          have hr : (r.1 + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : r.1 + 1 ≤ M)
          refine ⟨(le_div_iff₀ hMpos).mpr ?_, (div_le_iff₀ hMpos).mpr ?_⟩ <;>
            (simp only [cubicBaseIdx_interior hk1 hk2]; push_cast; rw [hsub]; nlinarith)
        refine mul_le_mul (lebesgue_refBasis_Icc_12 ht).2 (Finset.sum_le_sum fun s _ ↦ ?_)
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by norm_num)
        rw [periodic_sq_eq_wrap hN1 hw]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        fin_cases s
        · exact abs_refBasis_zero_Icc_13 ⟨ht.1, ht.2.trans (by norm_num)⟩
        · exact abs_refBasis_one_Icc_12 ht
        · exact abs_refBasis_two_Icc_12 ht
        · exact abs_refBasis_three_Icc_02 ⟨(by norm_num : (0 : ℝ) ≤ 1).trans ht.1, ht.2⟩
    calc (1 / (M : ℝ)) * ∑ r : Fin M, _
        ≤ (1 / (M : ℝ)) * ∑ _r : Fin M, cellVal k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ havg r) (by positivity)
      _ = cellVal k := by simp [Finset.sum_const, Fintype.card_fin]; field_simp [hMpos.ne']
  have hpart1 : ∑ s : Fin 4, c0 s * u (wrapPeriodicIdx N hN1 ⟨s.1, by omega⟩) ≤
      (11 / 10 : ℝ) * ∑ m : Fin N, u m := by
    rw [Fin.sum_univ_four]; dsimp only [c0, wrapPeriodicIdx]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide]
    by_cases hN3 : N = 3
    · subst hN3; rw [Fin.sum_univ_three]
      change 1 * u 2 + A * u 0 + B * u 1 + C * u 2 ≤ (11 / 10 : ℝ) * (u 0 + u 1 + u 2)
      nlinarith [hu_nn 0, hu_nn 1, hu_nn 2]
    · have hN4 : 4 ≤ N := by omega
      exact sum_four_distinct_le hu_nn
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by norm_num) hA_lt.le hB_lt.le (by linarith) (by norm_num)
  have hpart3 : ∑ s : Fin 4, c3 s * u (wrapPeriodicIdx N hN1 ⟨N - 3 + s.1, by omega⟩) ≤
      (11 / 10 : ℝ) * ∑ m : Fin N, u m := by
    rw [Fin.sum_univ_four]; dsimp only [c3, wrapPeriodicIdx]
    by_cases hN3 : N = 3
    · subst hN3; rw [Fin.sum_univ_three]
      change C * u 2 + B * u 0 + A * u 1 + 1 * u 2 ≤ (11 / 10 : ℝ) * (u 0 + u 1 + u 2)
      nlinarith [hu_nn 0, hu_nn 1, hu_nn 2]
    · have hN4 : 4 ≤ N := by omega
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show N - 3 + 0 ≠ 0 by omega,
        show N - 3 + 1 ≠ 0 by omega, show N - 3 + 2 ≠ 0 by omega, ↓reduceIte]
      exact sum_four_distinct_le hu_nn
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (by linarith) hB_lt.le hA_lt.le (by norm_num) (by norm_num)
  let S := (Finset.univ : Finset (Fin N)).filter (fun k ↦ k.1 ≠ 0 ∧ k.1 ≠ N - 1)
  have hpart2 : ∑ k ∈ S, ∑ s : Fin 4,
      c2 s * u (wrapPeriodicIdx N hN1 ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩) ≤
      (2 + 2 * C) * ∑ m : Fin N, u m := by
    rw [Finset.sum_comm]
    have hc2_sum : ∑ s : Fin 4, c2 s = 2 + 2 * C := by rw [Fin.sum_univ_four]; dsimp [c2]; ring
    rw [← hc2_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_; rw [← Finset.mul_sum]
    have hc2_nn : 0 ≤ c2 s := by fin_cases s <;> dsimp [c2, C] <;> positivity
    refine mul_le_mul_of_nonneg_left ?_ hc2_nn
    let f : Fin N → Fin N := fun k ↦
      wrapPeriodicIdx N hN1 ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩
    have hinj : Set.InjOn f S := by
      have hfval : ∀ k : Fin N, k.1 ≠ 0 → k.1 ≠ N - 1 →
          (f k).1 = if k.1 - 1 + s.1 = 0 then N - 1 else k.1 - 1 + s.1 - 1 := fun k hk1 hk2 ↦ by
        dsimp only [f, wrapPeriodicIdx]
        have hb : cubicBaseIdx N k.1 = k.1 - 1 := cubicBaseIdx_interior (by omega) (by omega)
        split_ifs with hz <;> dsimp only at hz ⊢ <;> omega
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
      have hv := congrArg Fin.val heq
      rw [hfval k₁ h1.1 h1.2, hfval k₂ h2.1 h2.2] at hv
      split_ifs at hv <;> exact Fin.ext (by omega)
    change ∑ k ∈ S, u (f k) ≤ _
    rw [← Finset.sum_image hinj]; exact Finset.sum_le_univ_sum_of_nonneg hu_nn
  have hsplit : ∑ k : Fin N, cellVal k =
      (7 / 4 : ℝ) * (∑ s : Fin 4, c0 s * u (wrapPeriodicIdx N hN1 ⟨s.1, by omega⟩)) +
      (7 / 4 : ℝ) * (∑ s : Fin 4, c3 s * u (wrapPeriodicIdx N hN1 ⟨N - 3 + s.1, by omega⟩)) +
      (5 / 4 : ℝ) * ∑ k ∈ S, ∑ s : Fin 4, c2 s *
        u (wrapPeriodicIdx N hN1 ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩) := by
    let k0 : Fin N := ⟨0, by omega⟩; let kl : Fin N := ⟨N - 1, by omega⟩
    have hne : kl ≠ k0 := by intro h; have := congrArg Fin.val h; dsimp [k0, kl] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ kl⟩)]
    have hfilt : ((Finset.univ : Finset (Fin N)).erase k0).erase kl = S := by
      ext k; simp only [S, k0, kl, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff]; tauto
    rw [hfilt]
    have hmid : ∑ k ∈ S, cellVal k = (5 / 4 : ℝ) * ∑ k ∈ S, ∑ s : Fin 4, c2 s *
        u (wrapPeriodicIdx N hN1 ⟨cubicBaseIdx N k.1 + s.1, cubicBaseIdx_add_lt hN k.1 s⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have h := (Finset.mem_filter.mp hk).2; simp only [cellVal, h.1, h.2, ↓reduceIte]
    have h0 : cellVal k0 =
        (7 / 4 : ℝ) * ∑ s : Fin 4, c0 s * u (wrapPeriodicIdx N hN1 ⟨s.1, by omega⟩) := by
      simp only [cellVal, k0, ↓reduceIte]
    have hl : cellVal kl =
        (7 / 4 : ℝ) * ∑ s : Fin 4, c3 s * u (wrapPeriodicIdx N hN1 ⟨N - 3 + s.1, by omega⟩) := by
      simp only [cellVal, kl, show N - 1 ≠ 0 by omega, ↓reduceIte]
    rw [h0, hl, hmid]; ring
  calc (1 / (M : ℝ)) * ∑ j : Fin (M * N), (interp1DGrid N M w (pIdx j)) ^ 2
      = ∑ k : Fin N, (1 / (M : ℝ)) * ∑ r : Fin M,
          (interp1DGrid N M w ⟨k.1 * M + r.1 + 1, by nlinarith [k.isLt, r.isLt]⟩) ^ 2 := by
        rw [sum_pIdx_mul_split (fun x ↦ interp1DGrid N M w x ^ 2), Finset.mul_sum]
    _ ≤ ∑ k : Fin N, cellVal k := Finset.sum_le_sum fun k _ ↦ hcell k
    _ = _ := hsplit
    _ ≤ (7 / 4 : ℝ) * ((11 / 10 : ℝ) * ∑ m : Fin N, u m) +
          (7 / 4 : ℝ) * ((11 / 10 : ℝ) * ∑ m : Fin N, u m) +
          (5 / 4 : ℝ) * ((2 + 2 * C) * ∑ m : Fin N, u m) := by gcongr
    _ = ((7 / 2 : ℝ) * (11 / 10 : ℝ) + (5 / 4 : ℝ) * (2 + 2 * C)) * ∑ m : Fin N, u m := by ring
    _ ≤ lagrangeConstC3 * ∑ m : Fin N, u m :=
        mul_le_mul_of_nonneg_right (by linarith [eight_lt_lagrangeConstC3])
          (Finset.sum_nonneg fun m _ ↦ hu_nn m)

/-- **Lemma `lemp:Lagrange_bounds_L2`**: for `w \in \mathcal{V}_H^p`,
`\|\Pi_H w\|_h \le C_3 \|w\|_H` in the periodic discrete `L^2` norm. -/
theorem lagrange_bounds_L2_periodic {Hx Hy : ℝ} {Nx Ny Mx My : ℕ}
    (hHx : 0 < Hx) (hHy : 0 < Hy) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    normPer (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (interp2D Nx Ny Mx My w) ≤
      lagrangeConstC3 * normPer Hx Hy w := by
  have hhx : 0 ≤ Hx / (Mx : ℝ) := by positivity
  rw [normPer_def, Real.sqrt_le_left (mul_nonneg lagrangeConstC3_pos.le (normPer_nonneg Hx Hy w)),
    mul_pow, normPer_sq hHx.le hHy.le, innerPer_def, innerPer_def, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  change (Hx / (Mx : ℝ)) * (Hy / (My : ℝ)) * ∑ i : Fin (Mx * Nx), ∑ j : Fin (My * Ny),
      interp2D Nx Ny Mx My w (pIdx i, pIdx j) * interp2D Nx Ny Mx My w (pIdx i, pIdx j) ≤
    lagrangeConstC3 ^ 2 * (Hx * Hy * ∑ k : Fin Nx, ∑ l : Fin Ny,
      w (pIdx k, pIdx l) * w (pIdx k, pIdx l))
  have h1 : (Hx / (Mx : ℝ)) * (Hy / (My : ℝ)) *
      ∑ i : Fin (Mx * Nx), ∑ j : Fin (My * Ny),
        interp2D Nx Ny Mx My w (pIdx i, pIdx j) * interp2D Nx Ny Mx My w (pIdx i, pIdx j) =
      (Hx / (Mx : ℝ)) * ∑ i : Fin (Mx * Nx),
        Hy * ((1 / (My : ℝ)) * ∑ j : Fin (My * Ny),
          interp1DGrid Ny My (fun l ↦ interpX Nx Ny Mx w (pIdx i, l)) (pIdx j) ^ 2) := by
    simp_rw [← sq, interp2D_apply, interpY_apply, ← Finset.mul_sum]; ring
  rw [h1]
  have hy_step : ∀ i : Fin (Mx * Nx),
      (1 / (My : ℝ)) * ∑ j : Fin (My * Ny),
        interp1DGrid Ny My (fun l ↦ interpX Nx Ny Mx w (pIdx i, l)) (pIdx j) ^ 2 ≤
      lagrangeConstC3 * ∑ l : Fin Ny, interpX Nx Ny Mx w (pIdx i, pIdx l) ^ 2 := fun i ↦
    interp1DGrid_periodic_L2_sq hNy hMy (by
      simp only [interpX_apply]
      exact congrArg (fun f ↦ interp1DGrid Nx Mx f (pIdx i)) (funext fun k ↦ isPeriodicGrid_y hw k))
  calc (Hx / (Mx : ℝ)) * ∑ i : Fin (Mx * Nx), Hy * _
      ≤ (Hx / (Mx : ℝ)) * ∑ i : Fin (Mx * Nx),
          Hy * (lagrangeConstC3 * ∑ l : Fin Ny, interpX Nx Ny Mx w (pIdx i, pIdx l) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hy_step i) hHy.le) hhx
    _ = lagrangeConstC3 * Hy * ∑ l : Fin Ny,
          Hx * ((1 / (Mx : ℝ)) * ∑ i : Fin (Mx * Nx),
            interp1DGrid Nx Mx (fun k ↦ w (k, pIdx l)) (pIdx i) ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.mul_sum, interpX_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ lagrangeConstC3 * Hy * ∑ l : Fin Ny,
          Hx * (lagrangeConstC3 * ∑ k : Fin Nx, w (pIdx k, pIdx l) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          (interp1DGrid_periodic_L2_sq hNx hMx (w := fun k ↦ w (k, pIdx l))
            (isPeriodicGrid_x hw (pIdx l))) hHx.le)
          (mul_nonneg lagrangeConstC3_pos.le hHy.le)
    _ = lagrangeConstC3 ^ 2 * (Hx * Hy * ∑ k : Fin Nx, ∑ l : Fin Ny,
          w (pIdx k, pIdx l) * w (pIdx k, pIdx l)) := by
        simp_rw [← Finset.mul_sum, Finset.mul_sum, sq]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma normH_eq_normPer_of_isZeroBoundary {hx hy : ℝ} {Nx Ny : ℕ}
    {w : GridFun Nx Ny} (hw : IsZeroBoundary w) : normH hx hy w = normPer hx hy w := by
  rw [normH_def, normPer_def]; congr 1
  rw [innerH_def, innerPer_def, Fintype.sum_prod_type, Fintype.sum_prod_type]; congr 1
  change ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1), w (iIdx i, iIdx j) * w (iIdx i, iIdx j) =
    ∑ i : Fin Nx, ∑ j : Fin Ny, w (pIdx i, pIdx j) * w (pIdx i, pIdx j)
  cases Nx with
  | zero => simp
  | succ nx =>
    cases Ny with
    | zero => simp
    | succ ny =>
      rw [Fin.sum_univ_castSucc]
      have hxlast : ∑ j : Fin (ny + 1), w (pIdx (Fin.last nx), pIdx j) *
          w (pIdx (Fin.last nx), pIdx j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
        rw [show pIdx (Fin.last nx) = Fin.last (nx + 1) by ext; simp,
          isZeroBoundary_apply_last_left hw, zero_mul]
      rw [hxlast, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      have hylast : w (pIdx i.castSucc, pIdx (Fin.last ny)) *
          w (pIdx i.castSucc, pIdx (Fin.last ny)) = 0 := by
        rw [show pIdx (Fin.last ny) = Fin.last (ny + 1) by ext; simp,
          isZeroBoundary_apply_last_right hw, zero_mul]
      rw [hylast, add_zero]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- **Lemma `lem:Lagrange_bounds_L2`**: for `w \in \mathcal{V}_H^0`,
`\|\Pi_H w\|_h \le C_3 \|w\|_H` in the Dirichlet discrete `L^2` norm. -/
theorem lagrange_bounds_L2 {Hx Hy : ℝ} {Nx Ny Mx My : ℕ}
    (hHx : 0 < Hx) (hHy : 0 < Hy) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    normH (Hx / (Mx : ℝ)) (Hy / (My : ℝ)) (interp2D Nx Ny Mx My w) ≤
      lagrangeConstC3 * normH Hx Hy w := by
  have hper : IsPeriodicGrid w := (isPeriodicGrid_iff w).mpr
    ⟨fun j ↦ by rw [isZeroBoundary_apply_zero_left hw, isZeroBoundary_apply_last_left hw],
     fun i ↦ by rw [isZeroBoundary_apply_zero_right hw, isZeroBoundary_apply_last_right hw]⟩
  rw [normH_eq_normPer_of_isZeroBoundary (isZeroBoundary_interp2D hNx hNy hMx hMy hw),
    normH_eq_normPer_of_isZeroBoundary hw]
  exact lagrange_bounds_L2_periodic hHx hHy hNx hNy hMx hMy hper

end Boundedness

/-! ### 4. Fourth-Order Bi-Cubic Interpolation Error (`lem:cubic_error`) -/

section CubicError

theorem gridStep_mul (L : ℝ) (M N : ℕ) : gridStep L (M * N) = gridStep L N / (M : ℝ) := by
  simp only [gridStep_apply, Nat.cast_mul]; ring

private lemma abs_cubic_nodal_poly_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 3) :
    |t * (t - 1) * (t - 2) * (t - 3)| ≤ 1 := by
  have hid : t * (t - 1) * (t - 2) * (t - 3) = ((t - 3 / 2) ^ 2 - 5 / 4) ^ 2 - 1 := by ring
  have hu : (t - 3 / 2) ^ 2 ≤ 9 / 4 := by nlinarith [ht.1, ht.2]
  rw [hid, abs_le]
  exact ⟨by nlinarith [sq_nonneg ((t - 3 / 2) ^ 2 - 5 / 4)], by nlinarith [sq_nonneg (t - 3 / 2)]⟩

/-- One-dimensional fourth-order uniform piecewise cubic Lagrange interpolation error bound on
`[0, N H]`: `|f(x) - \Pi_H f(x)| \le \frac{1}{24} M_4 H^4`. -/
theorem interp1D_error_le {H M4 : ℝ} {N : ℕ} (hH : 0 < H) (hN : 3 ≤ N)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc 0 ((N : ℝ) * H), ContDiffAt ℝ 4 f x)
    (hM4 : ∀ x ∈ Set.Icc 0 ((N : ℝ) * H), |iteratedDeriv 4 f x| ≤ M4)
    {x : ℝ} (hx : x ∈ Set.Icc 0 ((N : ℝ) * H)) :
    |f x - interp1D H N (fun k ↦ f ((k.1 : ℝ) * H)) x| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := by
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 x hx)
  set i := min (N - 1) (Nat.floor (x / H))
  have hi : i < N := by omega
  set b := cubicBaseIdx N i
  have hb3 : b + 3 ≤ N := cubicBaseIdx_add_three_le hN i
  have hx_cell : x ∈ Set.Icc ((i : ℝ) * H) (((i + 1 : ℕ) : ℝ) * H) := by
    constructor
    · exact (le_div_iff₀ hH).mp ((Nat.cast_le.mpr (Nat.min_le_right _ _)).trans
        (Nat.floor_le (div_nonneg hx.1 hH.le)))
    · by_cases hlt : Nat.floor (x / H) < N - 1
      · rw [show i = Nat.floor (x / H) from min_eq_right hlt.le]
        exact le_of_lt ((div_lt_iff₀ hH).mp
          (by simpa [Nat.cast_add] using Nat.lt_floor_add_one (x / H)))
      · rw [show i = N - 1 from min_eq_left (by omega), show N - 1 + 1 = N by omega]; exact hx.2
  set a : ℝ := (b : ℝ) * H; set c : ℝ := ((b + 3 : ℕ) : ℝ) * H
  have hab : a < c := mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : b < b + 3)) hH
  have hsub : Set.Icc a c ⊆ Set.Icc 0 ((N : ℝ) * H) := fun _ hs ↦
    ⟨le_trans (by positivity) hs.1,
     hs.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb3) hH.le)⟩
  have hbi : b ≤ i ∧ i + 1 ≤ b + 3 := by
    rw [show b = cubicBaseIdx N i from rfl, cubicBaseIdx_def]; split_ifs <;> omega
  have hx_ac : x ∈ Set.Icc a c :=
    ⟨le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbi.1) hH.le) hx_cell.1,
     hx_cell.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hbi.2) hH.le)⟩
  let ξ : Fin 4 → ℝ := fun s ↦ a + H * (s.1 : ℝ)
  have hξ_eq : ∀ s : Fin 4, ξ s = ((b + s.1 : ℕ) : ℝ) * H := fun s ↦ by
    dsimp [ξ, a]; push_cast; ring
  have hξ_inj : Function.Injective ξ := fun s₁ s₂ heq ↦
    Fin.ext (Nat.cast_injective (mul_left_cancel₀ hH.ne' (add_left_cancel heq)))
  have hξ_mem : ∀ s : Fin 4, ξ s ∈ Set.Icc a c := fun s ↦ by
    rw [hξ_eq]
    exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right b s.1) hH.le,
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : b + s.1 ≤ b + 3)) hH.le⟩
  have hcd : ContDiffOn ℝ (3 + 1) f (Set.Icc a c) := fun s hs ↦ (hf s (hsub hs)).contDiffWithinAt
  have hbd : ∀ s ∈ Set.Icc a c, ‖iteratedDerivWithin (3 + 1) f (Set.Icc a c) s‖ ≤ M4 := by
    intro s hs
    have heq : iteratedDerivWithin 4 f (Set.Icc a c) s = iteratedDeriv 4 f s := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) (hf s (hsub hs)) hs]
    rw [show (3 + 1 : ℕ) = 4 from rfl, heq, Real.norm_eq_abs]; exact hM4 s (hsub hs)
  have hrem := Lagrange.norm_sub_nodalReconstruct_le hab hξ_inj hξ_mem hcd hbd hx_ac
  rw [Real.norm_eq_abs] at hrem
  set t : ℝ := (x - a) / H
  have hxt : x = a + H * t := by dsimp [t]; field_simp [hH.ne']; ring
  have hrecon : Lagrange.nodalReconstruct ξ (fun s ↦ f (ξ s)) x =
      interp1D H N (fun k ↦ f ((k.1 : ℝ) * H)) x := by
    rw [interp1D_eq_cell hH hN hi _ hx_cell]
    have haff : Lagrange.nodalReconstruct ξ (fun s ↦ f (ξ s)) x =
        Lagrange.nodalReconstruct (fun s : Fin 4 ↦ (s.1 : ℝ)) (fun s ↦ f (ξ s)) t := by
      conv_lhs => rw [hxt]
      exact Lagrange.nodalReconstruct_affine (ξ := fun s : Fin 4 ↦ (s.1 : ℝ)) hH.ne' _ t
    rw [haff, Lagrange.nodalReconstruct_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [smul_eq_mul, ← refBasis_eq_lagrange_basis, cubicBasis1D_apply, mul_comm, hξ_eq]
  rw [hrecon] at hrem
  have ht : t ∈ Set.Icc (0 : ℝ) 3 := by
    have hc' : c - a = 3 * H := by dsimp [a, c]; push_cast; ring
    exact ⟨(le_div_iff₀ hH).mpr (by linarith [hx_ac.1]),
      (div_le_iff₀ hH).mpr (by linarith [hx_ac.2])⟩
  have hprod : ∏ s : Fin 4, |x - ξ s| ≤ H ^ 4 := by
    have hfac : ∏ s : Fin 4, |x - ξ s| = H ^ 4 * |t * (t - 1) * (t - 2) * (t - 3)| := by
      rw [Fin.prod_univ_four,
        show x - ξ 0 = H * t by rw [hxt]; dsimp [ξ]; ring,
        show x - ξ 1 = H * (t - 1) by rw [hxt]; dsimp [ξ]; ring,
        show x - ξ 2 = H * (t - 2) by rw [hxt]; dsimp [ξ]; ring,
        show x - ξ 3 = H * (t - 3) by rw [hxt]; dsimp [ξ]; ring]
      simp only [abs_mul, abs_of_pos hH]; ring
    rw [hfac]; nlinarith [abs_cubic_nodal_poly_le_one ht, pow_nonneg hH.le 4]
  have hfac24 : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  calc |f x - interp1D H N (fun k ↦ f ((k.1 : ℝ) * H)) x|
      ≤ M4 / ((3 + 1).factorial : ℝ) * ∏ s : Fin 4, |x - ξ s| := hrem
    _ ≤ M4 / 24 * H ^ 4 := by rw [hfac24]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (1 / 24 : ℝ) * M4 * H ^ 4 := by ring

/-- Explicit `L^\infty` bi-cubic interpolation error constant `C_1 = \frac{11}{96} M_4`
(`lem:cubic_error`). -/
noncomputable def cubicErrConstC1 (M4 : ℝ) : ℝ := (11 / 96 : ℝ) * M4
theorem cubicErrConstC1_def : cubicErrConstC1 = fun M4 ↦ (11 / 96 : ℝ) * M4 := by
  unfold cubicErrConstC1; rfl
@[simp, grind =] theorem cubicErrConstC1_apply (M4 : ℝ) :
    cubicErrConstC1 M4 = (11 / 96 : ℝ) * M4 := by rw [cubicErrConstC1_def]

/-- Explicit discrete `L^2` bi-cubic interpolation error constant `C_2 = \sqrt{L_x L_y} C_1`
(`lem:cubic_error`). -/
noncomputable def cubicErrConstC2 (Lx Ly M4 : ℝ) : ℝ := Real.sqrt (Lx * Ly) * cubicErrConstC1 M4
theorem cubicErrConstC2_def (Lx Ly : ℝ) :
    cubicErrConstC2 Lx Ly = fun M4 ↦ Real.sqrt (Lx * Ly) * cubicErrConstC1 M4 := by
  unfold cubicErrConstC2; rfl
@[simp, grind =] theorem cubicErrConstC2_apply (Lx Ly M4 : ℝ) :
    cubicErrConstC2 Lx Ly M4 = Real.sqrt (Lx * Ly) * cubicErrConstC1 M4 := by
  rw [cubicErrConstC2_def]

private lemma gridCoord_mem_Icc {L : ℝ} {N : ℕ} (hL : 0 < L) (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gridCoord L N i.1 ∈ Set.Icc 0 L := by
  rw [gridCoord_apply, gridStep_apply]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨by positivity, ?_⟩
  calc (i.1 : ℝ) * (L / (N : ℝ)) ≤ (N : ℝ) * (L / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.2) (by positivity)
    _ = L := mul_div_cancel₀ L hNpos.ne'

/-- **Lemma `lem:cubic_error` (`L^\infty` norm)**: `\|w - \Pi_H w\|_{h,\infty} \le C_1 H^4`. -/
theorem cubic_interp_error_inf {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4) :
    normInf ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
      interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) ≤
      cubicErrConstC1 M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  set Hx := gridStep Lx Nx; set Hy := gridStep Ly Ny; set H := max Hx Hy
  have hHx : 0 < Hx := gridStep_pos hLx (by omega)
  have hHy : 0 < Hy := gridStep_pos hLy (by omega)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hw 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩).2.2.1
  have hNLx : (Nx : ℝ) * Hx = Lx := by
    simp only [Hx, gridStep_apply]; exact mul_div_cancel₀ Lx (Nat.cast_ne_zero.mpr (by omega))
  have hNLy : (Ny : ℝ) * Hy = Ly := by
    simp only [Hy, gridStep_apply]; exact mul_div_cancel₀ Ly (Nat.cast_ne_zero.mpr (by omega))
  rw [normInf_le_iff]; intro ⟨i, j⟩
  set xi := gridCoord Lx (Mx * Nx) i.1; set yj := gridCoord Ly (My * Ny) j.1
  have hxi : xi ∈ Set.Icc 0 Lx := gridCoord_mem_Icc hLx (by nlinarith) i
  have hyj : yj ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy (by nlinarith) j
  let wy : Fin (Ny + 1) → ℝ := fun l ↦ w xi (gridCoord Ly Ny l.1)
  let wx : Fin (Ny + 1) → ℝ := fun l ↦
    interp1DGrid Nx Mx (fun k ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) i
  have hsplit : ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
        w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
      interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
        w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) (i, j) =
      (w xi yj - interp1DGrid Ny My wy j) + interp1DGrid Ny My (wy - wx) j := by
    simp only [Pi.sub_apply, interp2D_apply, interpY_apply, interpX_apply, interp1DGrid_sub, wx, wy,
      xi, yj]; ring
  rw [hsplit]
  have hterm1 : |w xi yj - interp1DGrid Ny My wy j| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := by
    rw [interp1DGrid_eq_interp1D hLy hNy hMy]
    have h1 := interp1D_error_le hHy hNy (f := fun s ↦ w xi s)
      (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.1) (fun s hs ↦ (hw xi hxi s (hNLy ▸ hs)).2.2.2)
      (hNLy.symm ▸ hyj)
    rw [show (fun k : Fin (Ny + 1) ↦ w xi ((k.1 : ℝ) * Hy)) = wy by
      ext l; simp [wy, gridCoord_apply, Hy]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHy.le (le_max_right Hx Hy) 4) (by positivity))
  have hslice_x : ∀ l : Fin (Ny + 1), |(wy - wx) l| ≤ (1 / 24 : ℝ) * M4 * H ^ 4 := fun l ↦ by
    have hyl : gridCoord Ly Ny l.1 ∈ Set.Icc 0 Ly := gridCoord_mem_Icc hLy (by omega) l
    simp only [Pi.sub_apply, wy, wx]; rw [interp1DGrid_eq_interp1D hLx hNx hMx]
    have h1 := interp1D_error_le hHx hNx (f := fun s ↦ w s (gridCoord Ly Ny l.1))
      (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).1) (fun s hs ↦ (hw s (hNLx ▸ hs) _ hyl).2.2.1)
      (hNLx.symm ▸ hxi)
    rw [show (fun k : Fin (Nx + 1) ↦ w ((k.1 : ℝ) * Hx) (gridCoord Ly Ny l.1)) =
      (fun k : Fin (Nx + 1) ↦ w (gridCoord Lx Nx k.1) (gridCoord Ly Ny l.1)) by
      ext k; simp [gridCoord_apply, Hx]] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hHx.le (le_max_left Hx Hy) 4) (by positivity))
  have hterm2 := abs_interp1DGrid_le hNy hMy (wy - wx) (by positivity) hslice_x j
  calc _ ≤ |w xi yj - interp1DGrid Ny My wy j| + |interp1DGrid Ny My (wy - wx) j| := abs_add_le _ _
    _ ≤ (1 / 24 : ℝ) * M4 * H ^ 4 + (7 / 4 : ℝ) * ((1 / 24 : ℝ) * M4 * H ^ 4) :=
        add_le_add hterm1 hterm2
    _ = cubicErrConstC1 M4 * H ^ 4 := by rw [cubicErrConstC1_apply]; ring

private lemma normPer_le_sqrt_area_mul_normInf {Lx Ly : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    (v : GridFun (Mx * Nx) (My * Ny)) :
    normPer (gridStep Lx Nx / (Mx : ℝ)) (gridStep Ly Ny / (My : ℝ)) v ≤
      Real.sqrt (Lx * Ly) * normInf v := by
  rw [normPer_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (normInf_nonneg v)),
    mul_pow, Real.sq_sqrt (by positivity), innerPer_def]
  have hsum : ∑ p : Fin (Mx * Nx) × Fin (My * Ny), v (pIdx p.1, pIdx p.2) * v (pIdx p.1, pIdx p.2) ≤
      ((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2 := by
    calc ∑ p : Fin (Mx * Nx) × Fin (My * Ny), v (pIdx p.1, pIdx p.2) * v (pIdx p.1, pIdx p.2)
        ≤ ∑ _p : Fin (Mx * Nx) × Fin (My * Ny), normInf v ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_normInf v _) 2
      _ = ((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hmul : (gridStep Lx Nx / (Mx : ℝ)) * (gridStep Ly Ny / (My : ℝ)) *
      (((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ)) = Lx * Ly := by
    have h1 : (Nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (Ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3 : (Mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4 : (My : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [gridStep_apply, Nat.cast_mul]; field_simp [h1, h2, h3, h4]
  have hnn : 0 ≤ (gridStep Lx Nx / (Mx : ℝ)) * (gridStep Ly Ny / (My : ℝ)) := by
    simp only [gridStep_apply]; positivity
  calc _ ≤ (gridStep Lx Nx / (Mx : ℝ)) * (gridStep Ly Ny / (My : ℝ)) *
          (((Mx * Nx : ℕ) : ℝ) * ((My * Ny : ℕ) : ℝ) * normInf v ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hnn
    _ = Lx * Ly * normInf v ^ 2 := by rw [← mul_assoc, hmul]

private lemma normH_le_normPer {hx hy : ℝ} {Nx Ny : ℕ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (v : GridFun Nx Ny) : normH hx hy v ≤ normPer hx hy v := by
  rw [normH_def, normPer_def]; apply Real.sqrt_le_sqrt
  rw [innerH_def, innerPer_def]; refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hhx hhy)
  have hsub : ∑ p : Fin (Nx - 1) × Fin (Ny - 1), v (iIdx p.1, iIdx p.2) * v (iIdx p.1, iIdx p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin Nx × Fin Ny)).filter
          (fun p ↦ p.1.1 < Nx - 1 ∧ p.2.1 < Ny - 1),
        v (pIdx p.1, pIdx p.2) * v (pIdx p.1, pIdx p.2) :=
    Finset.sum_bij (fun p _ ↦ (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.isLt, p.2.isLt⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (by simpa using congrArg (fun q ↦ q.1.1) h))
        (Fin.ext (by simpa using congrArg (fun q ↦ q.2.1) h)))
      (fun q hq ↦ ⟨(⟨q.1.1, (Finset.mem_filter.mp hq).2.1⟩,
        ⟨q.2.1, (Finset.mem_filter.mp hq).2.2⟩), Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  change ∑ p : Fin (Nx - 1) × Fin (Ny - 1), v (iIdx p.1, iIdx p.2) * v (iIdx p.1, iIdx p.2) ≤ _
  rw [hsub]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ mul_self_nonneg _

/-- **Lemma `lem:cubic_error` (periodic discrete `L^2` norm)**: `\|w - \Pi_H w\|_h \le C_2 H^4`. -/
theorem cubic_interp_error_L2_periodic {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4) :
    normPer (gridStep Lx Nx / (Mx : ℝ)) (gridStep Ly Ny / (My : ℝ))
      ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
          w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
        interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
          w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) ≤
      cubicErrConstC2 Lx Ly M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  calc _ ≤ Real.sqrt (Lx * Ly) * normInf _ :=
        normPer_le_sqrt_area_mul_normInf hLx hLy (by omega) (by omega) hMx hMy _
    _ ≤ Real.sqrt (Lx * Ly) * (cubicErrConstC1 M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4) :=
        mul_le_mul_of_nonneg_left (cubic_interp_error_inf hLx hLy hNx hNy hMx hMy hw)
          (Real.sqrt_nonneg _)
    _ = cubicErrConstC2 Lx Ly M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
        rw [cubicErrConstC2_apply]; ring

/-- **Lemma `lem:cubic_error` (Dirichlet discrete `L^2` norm)**: `\|w - \Pi_H w\|_h \le C_2 H^4`. -/
theorem cubic_interp_error_L2 {Lx Ly M4 : ℝ} {Nx Ny Mx My : ℕ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 3 ≤ Nx) (hNy : 3 ≤ Ny) (hMx : 1 ≤ Mx) (hMy : 1 ≤ My)
    {w : ℝ → ℝ → ℝ}
    (hw : ∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly,
      ContDiffAt ℝ 4 (fun s ↦ w s y) x ∧ ContDiffAt ℝ 4 (fun s ↦ w x s) y ∧
        |iteratedDeriv 4 (fun s ↦ w s y) x| ≤ M4 ∧ |iteratedDeriv 4 (fun s ↦ w x s) y| ≤ M4) :
    normH (gridStep Lx Nx / (Mx : ℝ)) (gridStep Ly Ny / (My : ℝ))
      ((fun p : Fin (Mx * Nx + 1) × Fin (My * Ny + 1) ↦
          w (gridCoord Lx (Mx * Nx) p.1.1) (gridCoord Ly (My * Ny) p.2.1)) -
        interp2D Nx Ny Mx My (fun p : Fin (Nx + 1) × Fin (Ny + 1) ↦
          w (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1))) ≤
      cubicErrConstC2 Lx Ly M4 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  have hhx : 0 ≤ gridStep Lx Nx / (Mx : ℝ) := by simp only [gridStep_apply]; positivity
  have hhy : 0 ≤ gridStep Ly Ny / (My : ℝ) := by simp only [gridStep_apply]; positivity
  exact (normH_le_normPer hhx hhy _).trans
    (cubic_interp_error_L2_periodic hLx hLy hNx hNy hMx hMy hw)

end CubicError

end Papers.arxiv_2310_09599
