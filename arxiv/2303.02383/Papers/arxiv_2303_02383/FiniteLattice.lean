module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Finite-Lattice Spaces, `l^p` Norms, DGL Vector Fields, and Energy Identities

Foundational finite-lattice spaces, norms, vector fields, local well-posedness, and energy
derivative identities for `arXiv:2303.02383v1` under both periodic (`ZMod N → ℂ`, `N ≥ 1`) and
Dirichlet (`DirichletLattice N`, `N ≥ 2`) boundary conditions:
1. Weighted finite-lattice `l^p` norms (`periodicLpNorm`, `dirichletLpNorm`) and sharp `1 ≤ p ≤ q`
   norm equivalence inequalities for arbitrary `h > 0` and unit `h = 1`.
2. Periodic (`periodicDglField`) and Dirichlet (`dirichletDglField`) DGL vector fields, local
   Lipschitz continuity, and maximal forward existence with the finite-time norm blow-up
   alternative (`exists_periodicDgl_maximal`, `exists_dirichletDgl_maximal`).
3. Spatial averages (`periodicChiAvg`, `periodicChiH`, `dirichletChiAvg`, `dirichletChiH`), exact
   energy derivative identities, discrete gradient bounds, and Cauchy–Schwarz fourth-power bounds.

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Section III.A:
  - Finite-lattice spaces `l^p_{per}`, `l^p_0` and Eq. `\eqref{equi}` (L427–439):
    `DirichletLattice`, `periodicLpNorm_le_of_le`, `periodicLpNorm_mono_right`,
    `dirichletLpNorm_le_of_le`, `dirichletLpNorm_mono_right_sharp`.
  - Spatial averages `\chi(t)` and energy identity `\eqref{feq1}` / `\eqref{feq2}` (L482–532):
    `periodicChiAvg_hasDerivWithinAt`, `periodicChiH_hasDerivWithinAt`,
    `dirichletChiAvg_hasDerivWithinAt`, `periodic_sum_diff_sq_le`, `dirichlet_sum_diff_sq_le`,
    `periodicChiAvg_sq_le_fourth`, `dirichletChiAvg_sq_le_fourth`.

## Formalization Notes

- Repairs documented in `README.md#formalization-notes` for `\eqref{equi}` (`h`-scaling).
-/

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Finite-Lattice Spaces and Sharp `l^p` Norm Equivalence -/

section FiniteLatticeNorms

/-- Complex linear subspace of `Fin (N + 1) → ℂ` with `U 0 = 0` and `U N = 0`. -/
def dirichletSubspace (N : ℕ) : Submodule ℂ (Fin (N + 1) → ℂ) where
  carrier := {U : Fin (N + 1) → ℂ | U 0 = 0 ∧ U ⟨N, Nat.lt_succ_self N⟩ = 0}
  add_mem' {U V} hU hV := ⟨by simp [hU.1, hV.1], by simp [hU.2, hV.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {U} hU := ⟨by simp [hU.1], by simp [hU.2]⟩

/-- Finite-lattice Dirichlet carrier `{U : Fin (N + 1) → ℂ // U 0 = 0 ∧ U N = 0}`. -/
abbrev DirichletLattice (N : ℕ) : Type := dirichletSubspace N

/-- Weighted `l^p` norm `(h * ∑ n : ZMod N, ‖U n‖ ^ p) ^ (1 / p)` on the periodic lattice. -/
def periodicLpNorm (N : ℕ) [NeZero N] (h p : ℝ) (U : ZMod N → ℂ) : ℝ :=
  (h * ∑ n : ZMod N, ‖U n‖ ^ p) ^ (1 / p)

theorem periodicLpNorm_def (N : ℕ) [NeZero N] (h p : ℝ) (U : ZMod N → ℂ) :
    periodicLpNorm N h p U = (h * ∑ n : ZMod N, ‖U n‖ ^ p) ^ (1 / p) := by rfl

/-- Weighted `l^p` norm `(h * ∑ n : Fin (N + 1), ‖U.1 n‖ ^ p) ^ (1 / p)` on `DirichletLattice N`. -/
def dirichletLpNorm (N : ℕ) (h p : ℝ) (U : DirichletLattice N) : ℝ :=
  (h * ∑ n : Fin (N + 1), ‖U.1 n‖ ^ p) ^ (1 / p)

theorem dirichletLpNorm_def (N : ℕ) (h p : ℝ) (U : DirichletLattice N) :
    dirichletLpNorm N h p U = (h * ∑ n : Fin (N + 1), ‖U.1 n‖ ^ p) ^ (1 / p) := by rfl

theorem periodicLpNorm_nonneg (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 ≤ h) (p : ℝ) (U : ZMod N → ℂ) :
    0 ≤ periodicLpNorm N h p U :=
  Real.rpow_nonneg
    (mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

theorem dirichletLpNorm_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (p : ℝ) (U : DirichletLattice N) :
    0 ≤ dirichletLpNorm N h p U :=
  Real.rpow_nonneg
    (mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) _

private lemma dirichlet_sum_Ioo {α : Type*} [AddCommMonoid α] {N : ℕ} (f : Fin (N + 1) → α)
    (hf0 : f 0 = 0) (hfN : f ⟨N, Nat.lt_succ_self N⟩ = 0) :
    ∑ n : Fin (N + 1), f n = ∑ n ∈ Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩, f n := by
  symm; refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_
  rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hn; rcases hn with hn0 | hnN
  · rw [(Fin.ext (Nat.eq_zero_of_le_zero hn0) : n = 0), hf0]
  · rw [(Fin.ext (le_antisymm (Nat.lt_succ_iff.mp n.2) hnN) : n = ⟨N, Nat.lt_succ_self N⟩), hfN]

/-- On the Dirichlet lattice with `0 < p`, the full sum reduces to the interior `1 ≤ n ≤ N - 1`. -/
theorem dirichletLpNorm_eq_sum_Ioo (N : ℕ) (h : ℝ) {p : ℝ} (hp : 0 < p) (U : DirichletLattice N) :
    dirichletLpNorm N h p U =
      (h * ∑ n ∈ Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩, ‖U.1 n‖ ^ p) ^ (1 / p) := by
  rw [dirichletLpNorm_def, dirichlet_sum_Ioo _ (by simp [U.2.1, hp.ne']) (by simp [U.2.2, hp.ne'])]

private lemma finset_weighted_rpow_le_of_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {h p q : ℝ} (hh : 0 < h) (hp : 0 < p) (hpq : p ≤ q) :
    (h * ∑ i ∈ s, a i ^ q) ^ (1 / q) ≤
      h ^ ((p - q) / (p * q)) * (h * ∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  set Sp : ℝ := ∑ i ∈ s, a i ^ p; set Sq : ℝ := ∑ i ∈ s, a i ^ q
  have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p
  rcases hSp_nn.eq_or_lt with hSp0 | hSp_pos
  · have hSq0 : Sq = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hai : a i ^ p = 0 := le_antisymm
        ((Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) p) hi).trans hSp0.symm.le)
        (Real.rpow_nonneg (ha i hi) p)
      rw [(Real.rpow_eq_zero (ha i hi) hp.ne').mp hai, Real.zero_rpow hq.ne']
    rw [← hSp0, hSq0, mul_zero, Real.zero_rpow (one_div_ne_zero hq.ne'),
      Real.zero_rpow (one_div_ne_zero hp.ne'), mul_zero]
  · have hdiv_le : Sq / Sp ^ (q / p) ≤ 1 := by
      rw [Finset.sum_div]; refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [← Finset.sum_div, div_self hSp_pos.ne'])
      have hr := Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg (Real.rpow_nonneg (ha i hi) p) hSp_pos.le)
        (div_le_one_of_le₀
          (Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (ha j hj) p) hi) hSp_pos.le)
        zero_le_one ((one_le_div hp).mpr hpq)
      rwa [Real.rpow_one, Real.div_rpow (Real.rpow_nonneg (ha i hi) p) hSp_pos.le,
        ← Real.rpow_mul (ha i hi), mul_div_cancel₀ q hp.ne'] at hr
    have hmul : h * Sq ≤ h ^ ((p - q) / p) * (h * Sp) ^ (q / p) := by
      rw [Real.mul_rpow hh.le hSp_pos.le, ← mul_assoc, ← Real.rpow_add hh,
        show (p - q) / p + q / p = 1 by field_simp [hp.ne']; ring, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left
        ((div_le_one (Real.rpow_pos_of_pos hSp_pos _)).mp hdiv_le) hh.le
    refine (Real.rpow_le_rpow (mul_nonneg hh.le (Finset.sum_nonneg fun i hi ↦
      Real.rpow_nonneg (ha i hi) q)) hmul (one_div_nonneg.mpr hq.le)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg (mul_nonneg hh.le hSp_pos.le) _),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul (mul_nonneg hh.le hSp_pos.le)]
    congr 2 <;> field_simp [hp.ne', hq.ne']

private lemma finset_weighted_rpow_mono_right {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {h p q : ℝ} (hh : 0 < h) (hp : 0 < p) (hpq : p ≤ q) :
    (h * ∑ i ∈ s, a i ^ p) ^ (1 / p) ≤
      (h * (s.card : ℝ)) ^ ((q - p) / (p * q)) * (h * ∑ i ∈ s, a i ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  set Sp : ℝ := ∑ i ∈ s, a i ^ p; set Sq : ℝ := ∑ i ∈ s, a i ^ q
  have hSp_nn : 0 ≤ Sp := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) p
  have hSq_nn : 0 ≤ Sq := Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (ha i hi) q
  rcases hSp_nn.eq_or_lt with hSp0 | hSp_pos
  · rw [← hSp0, mul_zero, Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _)) _)
      (Real.rpow_nonneg (mul_nonneg hh.le hSq_nn) _)
  · have hs_ne : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      dsimp [Sp] at hSp_pos; simp [hempty] at hSp_pos
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
    have hpow := Real.rpow_sum_le_const_mul_sum_rpow (s := s) (f := fun i ↦ a i ^ p)
      ((one_le_div hp).mpr hpq)
    have h1 : ∑ i ∈ s, |a i ^ p| = Sp :=
      Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Real.rpow_nonneg (ha i hi) p)
    have h2 : ∑ i ∈ s, |a i ^ p| ^ (q / p) = Sq := Finset.sum_congr rfl fun i hi ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (ha i hi) p), ← Real.rpow_mul (ha i hi),
        mul_div_cancel₀ q hp.ne']
    rw [h1, h2] at hpow
    have hmul : (h * Sp) ^ (q / p) ≤ (h * (s.card : ℝ)) ^ ((q - p) / p) * (h * Sq) := by
      rw [Real.mul_rpow hh.le hSp_pos.le, Real.mul_rpow hh.le hcard_pos.le,
        show h ^ ((q - p) / p) * (s.card : ℝ) ^ ((q - p) / p) * (h * Sq) =
          (h ^ ((q - p) / p) * h) * ((s.card : ℝ) ^ ((q - p) / p) * Sq) by ring,
        ← Real.rpow_add_one hh.ne', show (q - p) / p + 1 = q / p by rw [div_add_one hp.ne']; ring,
        show (q - p) / p = q / p - 1 by rw [sub_div, div_self hp.ne']]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hh.le _)
    rw [show (h * Sp) ^ (1 / p) = ((h * Sp) ^ (q / p)) ^ (1 / q) by
      rw [← Real.rpow_mul (mul_nonneg hh.le hSp_pos.le)]; congr 1; field_simp [hp.ne', hq.ne']]
    refine (Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg hh.le hSp_pos.le) _) hmul
      (one_div_nonneg.mpr hq.le)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hh.le hcard_pos.le) _)
      (mul_nonneg hh.le hSq_nn), ← Real.rpow_mul (mul_nonneg hh.le hcard_pos.le)]
    congr 2; field_simp [hp.ne', hq.ne']

/-- Sharp `l^q ≤ h^{(p-q)/(pq)} l^p` inequality on the periodic finite lattice (`1 ≤ p ≤ q`). -/
theorem periodicLpNorm_le_of_le (N : ℕ) [NeZero N] {h p q : ℝ} (hh : 0 < h) (hp : 1 ≤ p)
    (hpq : p ≤ q) (U : ZMod N → ℂ) :
    periodicLpNorm N h q U ≤ h ^ ((p - q) / (p * q)) * periodicLpNorm N h p U :=
  finset_weighted_rpow_le_of_le Finset.univ (fun n ↦ ‖U n‖) (fun _ _ ↦ norm_nonneg _)
    hh (zero_lt_one.trans_le hp) hpq

/-- Sharp `l^p ≤ (h N)^{(q-p)/(pq)} l^q` inequality on the periodic finite lattice (`1 ≤ p ≤ q`). -/
theorem periodicLpNorm_mono_right (N : ℕ) [NeZero N] {h p q : ℝ} (hh : 0 < h) (hp : 1 ≤ p)
    (hpq : p ≤ q) (U : ZMod N → ℂ) :
    periodicLpNorm N h p U ≤ (h * N) ^ ((q - p) / (p * q)) * periodicLpNorm N h q U := by
  have hcard : ((Finset.univ : Finset (ZMod N)).card : ℝ) = N := by rw [Finset.card_univ, ZMod.card]
  simpa only [periodicLpNorm_def, hcard] using finset_weighted_rpow_mono_right Finset.univ
    (fun n ↦ ‖U n‖) (fun _ _ ↦ norm_nonneg _) hh (zero_lt_one.trans_le hp) hpq

theorem periodicLpNorm_le_of_le_unit (N : ℕ) [NeZero N] {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (U : ZMod N → ℂ) : periodicLpNorm N 1 q U ≤ periodicLpNorm N 1 p U := by
  simpa using periodicLpNorm_le_of_le N zero_lt_one hp hpq U

theorem periodicLpNorm_mono_right_unit (N : ℕ) [NeZero N] {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (U : ZMod N → ℂ) :
    periodicLpNorm N 1 p U ≤ (N : ℝ) ^ ((q - p) / (p * q)) * periodicLpNorm N 1 q U := by
  simpa using periodicLpNorm_mono_right N zero_lt_one hp hpq U

/-- Sharp `l^q ≤ h^{(p-q)/(pq)} l^p` inequality on the Dirichlet finite lattice (`1 ≤ p ≤ q`). -/
theorem dirichletLpNorm_le_of_le (N : ℕ) {h p q : ℝ} (hh : 0 < h) (hp : 1 ≤ p) (hpq : p ≤ q)
    (U : DirichletLattice N) :
    dirichletLpNorm N h q U ≤ h ^ ((p - q) / (p * q)) * dirichletLpNorm N h p U :=
  finset_weighted_rpow_le_of_le Finset.univ (fun n ↦ ‖U.1 n‖) (fun _ _ ↦ norm_nonneg _)
    hh (zero_lt_one.trans_le hp) hpq

/-- Sharp `l^p ≤ (h (N - 1))^{(q-p)/(pq)} l^q` inequality on the Dirichlet lattice (`N ≥ 2`). -/
theorem dirichletLpNorm_mono_right_sharp {N : ℕ} (hN : 2 ≤ N) {h p q : ℝ} (hh : 0 < h)
    (hp : 1 ≤ p) (hpq : p ≤ q) (U : DirichletLattice N) :
    dirichletLpNorm N h p U ≤ (h * (N - 1)) ^ ((q - p) / (p * q)) * dirichletLpNorm N h q U := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hq0 : 0 < q := hp0.trans_le hpq
  rw [dirichletLpNorm_eq_sum_Ioo N h hp0, dirichletLpNorm_eq_sum_Ioo N h hq0]
  have hcard : ((Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩).card : ℝ) = (N : ℝ) - 1 := by
    rw [Fin.card_Ioo]; simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one]
  simpa only [hcard] using finset_weighted_rpow_mono_right
    (Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩)
    (fun n ↦ ‖U.1 n‖) (fun _ _ ↦ norm_nonneg _) hh hp0 hpq

theorem dirichletLpNorm_mono_right {N : ℕ} (hN : 2 ≤ N) {h p q : ℝ} (hh : 0 < h) (hp : 1 ≤ p)
    (hpq : p ≤ q) (U : DirichletLattice N) :
    dirichletLpNorm N h p U ≤ (h * N) ^ ((q - p) / (p * q)) * dirichletLpNorm N h q U := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp; have hq0 : 0 < q := hp0.trans_le hpq
  have hnonneg : 0 ≤ h * ((N : ℝ) - 1) := by have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; nlinarith
  have hrpow : (h * ((N : ℝ) - 1)) ^ ((q - p) / (p * q)) ≤ (h * N) ^ ((q - p) / (p * q)) :=
    Real.rpow_le_rpow hnonneg (by nlinarith) (div_nonneg (sub_nonneg.mpr hpq) (mul_pos hp0 hq0).le)
  exact (dirichletLpNorm_mono_right_sharp hN hh hp hpq U).trans
    (mul_le_mul_of_nonneg_right hrpow (dirichletLpNorm_nonneg N hh.le q U))

end FiniteLatticeNorms

/-! ## 2. Periodic and Dirichlet DGL Vector Fields and Maximal Existence -/

section FiniteLatticeDGL

/-- Periodic finite-lattice DGL vector field on `ZMod N → ℂ`. -/
def periodicDglField (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : ZMod N → ℂ) : ZMod N → ℂ :=
  fun n ↦ (ε₁ : ℂ) * u n + ((ε₂ : ℂ) + I) * (u (n + 1) - 2 * u n + u (n - 1)) -
    ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n)

theorem periodicDglField_def (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : ZMod N → ℂ) :
    periodicDglField N ε₁ ε₂ ε₃ κ u = fun n ↦
      (ε₁ : ℂ) * u n + ((ε₂ : ℂ) + I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n) := by rfl

@[simp]
theorem periodicDglField_apply (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : ZMod N → ℂ) (n : ZMod N) :
    periodicDglField N ε₁ ε₂ ε₃ κ u n =
      (ε₁ : ℂ) * u n + ((ε₂ : ℂ) + I) * (u (n + 1) - 2 * u n + u (n - 1)) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n) := by rfl

@[simp]
theorem periodicDglField_zero (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) :
    periodicDglField N ε₁ ε₂ ε₃ κ 0 = 0 := by ext n; simp

private def dirichletDglRaw (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : Fin (N + 1) → ℂ)
    (n : Fin (N + 1)) : ℂ :=
  if h : 0 < n.val ∧ n.val < N then
    (ε₁ : ℂ) * u n +
      ((ε₂ : ℂ) + I) * (u ⟨n.val + 1, by omega⟩ - 2 * u n + u ⟨n.val - 1, by omega⟩) -
      ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u n‖ ^ 2 : ℝ) : ℂ) * u n)
  else 0

/-- Dirichlet finite-lattice DGL vector field on `DirichletLattice N`. -/
def dirichletDglField (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : DirichletLattice N) : DirichletLattice N :=
  ⟨dirichletDglRaw N ε₁ ε₂ ε₃ κ u.1, ⟨by simp [dirichletDglRaw], by simp [dirichletDglRaw]⟩⟩

theorem dirichletDglField_def (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : DirichletLattice N) :
    (dirichletDglField N ε₁ ε₂ ε₃ κ u).1 = fun n ↦
      if h : 0 < n.val ∧ n.val < N then
        (ε₁ : ℂ) * u.1 n +
          ((ε₂ : ℂ) + I) * (u.1 ⟨n.val + 1, by omega⟩ - 2 * u.1 n + u.1 ⟨n.val - 1, by omega⟩) -
          ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u.1 n‖ ^ 2 : ℝ) : ℂ) * u.1 n)
      else 0 := by rfl

@[simp]
theorem dirichletDglField_apply_zero (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : DirichletLattice N) :
    (dirichletDglField N ε₁ ε₂ ε₃ κ u).1 0 = 0 := (dirichletDglField N ε₁ ε₂ ε₃ κ u).2.1

@[simp]
theorem dirichletDglField_apply_last (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u : DirichletLattice N) :
    (dirichletDglField N ε₁ ε₂ ε₃ κ u).1 ⟨N, Nat.lt_succ_self N⟩ = 0 :=
  (dirichletDglField N ε₁ ε₂ ε₃ κ u).2.2

theorem dirichletDglField_apply_interior {N : ℕ} (ε₁ ε₂ ε₃ κ : ℝ) (u : DirichletLattice N)
    {n : Fin (N + 1)} (hn0 : 0 < n.val) (hnN : n.val < N) :
    (dirichletDglField N ε₁ ε₂ ε₃ κ u).1 n =
      (ε₁ : ℂ) * u.1 n +
        ((ε₂ : ℂ) + I) * (u.1 ⟨n.val + 1, by omega⟩ - 2 * u.1 n + u.1 ⟨n.val - 1, by omega⟩) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖u.1 n‖ ^ 2 : ℝ) : ℂ) * u.1 n) := by
  rw [dirichletDglField_def]; exact dite_eq_left ⟨hn0, hnN⟩

@[simp]
theorem dirichletDglField_zero (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) :
    dirichletDglField N ε₁ ε₂ ε₃ κ 0 = 0 := by
  ext n; by_cases h : 0 < n.val ∧ n.val < N
  · simp [dirichletDglField_apply_interior _ _ _ _ _ h.1 h.2]
  · rw [dirichletDglField_def]; simp

private lemma norm_cubic_sub_le_pointwise (a b : ℂ) :
    ‖((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b‖ ≤
      (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
  have hid : ((‖a‖ ^ 2 : ℝ) : ℂ) * a - ((‖b‖ ^ 2 : ℝ) : ℂ) * b =
      ((‖b‖ ^ 2 : ℝ) : ℂ) * (a - b) + ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * a := by push_cast; ring
  have hdiff : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) by ring, abs_mul,
      abs_of_nonneg (by positivity)]; gcongr; exact abs_norm_sub_norm_le a b
  rw [hid]; refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  nlinarith [norm_nonneg a, norm_nonneg (a - b)]

private lemma norm_dgl_site_sub_le (ε₁ ε₂ ε₃ κ R : ℝ) {a0 ap am b0 bp bm : ℂ}
    (ha0 : ‖a0‖ ≤ R) (hb0 : ‖b0‖ ≤ R) {d : ℝ} (hd0 : ‖a0 - b0‖ ≤ d)
    (hdp : ‖ap - bp‖ ≤ d) (hdm : ‖am - bm‖ ≤ d) :
    ‖((ε₁ : ℂ) * a0 + ((ε₂ : ℂ) + I) * (ap - 2 * a0 + am) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖a0‖ ^ 2 : ℝ) : ℂ) * a0)) -
      ((ε₁ : ℂ) * b0 + ((ε₂ : ℂ) + I) * (bp - 2 * b0 + bm) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖b0‖ ^ 2 : ℝ) : ℂ) * b0))‖ ≤
      (|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * R ^ 2) * d := by
  have hR0 : 0 ≤ R := (norm_nonneg a0).trans ha0
  have hlap : ‖(ap - bp) - 2 * (a0 - b0) + (am - bm)‖ ≤ 4 * d := by
    have h1 : ‖(ap - bp) - 2 * (a0 - b0)‖ ≤ ‖ap - bp‖ + 2 * ‖a0 - b0‖ := by
      refine (norm_sub_le _ _).trans_eq ?_; rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h2 := norm_add_le ((ap - bp) - 2 * (a0 - b0)) (am - bm); linarith
  have hcub : ‖((‖a0‖ ^ 2 : ℝ) : ℂ) * a0 - ((‖b0‖ ^ 2 : ℝ) : ℂ) * b0‖ ≤ 3 * R ^ 2 * d :=
    (norm_cubic_sub_le_pointwise a0 b0).trans (mul_le_mul
      (by nlinarith [norm_nonneg a0, norm_nonneg b0]) hd0 (norm_nonneg _) (by positivity))
  rw [show ((ε₁ : ℂ) * a0 + ((ε₂ : ℂ) + I) * (ap - 2 * a0 + am) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖a0‖ ^ 2 : ℝ) : ℂ) * a0)) -
      ((ε₁ : ℂ) * b0 + ((ε₂ : ℂ) + I) * (bp - 2 * b0 + bm) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖b0‖ ^ 2 : ℝ) : ℂ) * b0)) =
      (ε₁ : ℂ) * (a0 - b0) + ((ε₂ : ℂ) + I) * ((ap - bp) - 2 * (a0 - b0) + (am - bm)) -
        ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖a0‖ ^ 2 : ℝ) : ℂ) * a0 - ((‖b0‖ ^ 2 : ℝ) : ℂ) * b0) by
      ring]
  have htri1 := norm_sub_le
    ((ε₁ : ℂ) * (a0 - b0) + ((ε₂ : ℂ) + I) * ((ap - bp) - 2 * (a0 - b0) + (am - bm)))
    (((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖a0‖ ^ 2 : ℝ) : ℂ) * a0 - ((‖b0‖ ^ 2 : ℝ) : ℂ) * b0))
  have htri2 := norm_add_le ((ε₁ : ℂ) * (a0 - b0))
    (((ε₂ : ℂ) + I) * ((ap - bp) - 2 * (a0 - b0) + (am - bm)))
  refine (htri1.trans (add_le_add_left htri2 _)).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [abs_nonneg ε₁, norm_nonneg ((ε₂ : ℂ) + I), norm_nonneg ((ε₃ : ℂ) + I * (κ : ℂ))]

private lemma ball_norm_le_add_one {E : Type*} [NormedAddCommGroup E] {u u₀ : E}
    (hu : u ∈ ball u₀ 1) : ‖u‖ ≤ ‖u₀‖ + 1 := by
  have h := norm_add_le (u - u₀) u₀; rw [sub_add_cancel, ← dist_eq_norm] at h
  linarith [mem_ball.mp hu]

/-- Local Lipschitz continuity of `periodicDglField` on `ZMod N → ℂ` (`N ≥ 1`). -/
theorem locallyLipschitz_periodicDglField (N : ℕ) [NeZero N] (ε₁ ε₂ ε₃ κ : ℝ) :
    LocallyLipschitz (periodicDglField N ε₁ ε₂ ε₃ κ) := by
  intro u₀; let R : ℝ := ‖u₀‖ + 1
  let K : ℝ≥0 :=
    ⟨|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * R ^ 2, by positivity⟩
  refine ⟨K, ball u₀ 1, ball_mem_nhds u₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]; intro n
  rw [Pi.sub_apply, periodicDglField_apply, periodicDglField_apply]
  exact norm_dgl_site_sub_le ε₁ ε₂ ε₃ κ R ((norm_le_pi_norm u n).trans (ball_norm_le_add_one hu))
    ((norm_le_pi_norm v n).trans (ball_norm_le_add_one hv))
    (norm_le_pi_norm (u - v) n) (norm_le_pi_norm (u - v) (n + 1)) (norm_le_pi_norm (u - v) (n - 1))

/-- Local Lipschitz continuity of `dirichletDglField` on `DirichletLattice N`. -/
theorem locallyLipschitz_dirichletDglField (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) :
    LocallyLipschitz (dirichletDglField N ε₁ ε₂ ε₃ κ) := by
  intro u₀; let R : ℝ := ‖u₀‖ + 1
  let K : ℝ≥0 :=
    ⟨|ε₁| + 4 * ‖(ε₂ : ℂ) + I‖ + 3 * ‖(ε₃ : ℂ) + I * (κ : ℂ)‖ * R ^ 2, by positivity⟩
  refine ⟨K, ball u₀ 1, ball_mem_nhds u₀ zero_lt_one, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]; intro u hu v hv; rw [dist_eq_norm, dist_eq_norm]
  change ‖(dirichletDglField N ε₁ ε₂ ε₃ κ u).1 - (dirichletDglField N ε₁ ε₂ ε₃ κ v).1‖ ≤
    (K : ℝ) * ‖u.1 - v.1‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro n; rw [Pi.sub_apply]
  by_cases hn : 0 < n.val ∧ n.val < N
  · rw [dirichletDglField_apply_interior _ _ _ _ _ hn.1 hn.2,
      dirichletDglField_apply_interior _ _ _ _ _ hn.1 hn.2]
    exact norm_dgl_site_sub_le ε₁ ε₂ ε₃ κ R
      ((norm_le_pi_norm u.1 n).trans (ball_norm_le_add_one hu))
      ((norm_le_pi_norm v.1 n).trans (ball_norm_le_add_one hv))
      (norm_le_pi_norm (u.1 - v.1) n) (norm_le_pi_norm (u.1 - v.1) ⟨n.val + 1, by omega⟩)
      (norm_le_pi_norm (u.1 - v.1) ⟨n.val - 1, by omega⟩)
  · rw [dirichletDglField_def, dirichletDglField_def]; simp only [hn, ↓reduceDIte, sub_self,
      norm_zero]; exact mul_nonneg (by positivity) (norm_nonneg _)

/-- Global forward existence and uniqueness, or finite-time norm blow-up alternative. -/
abbrev MaximalForwardAlt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u₀ : E) : Prop :=
  (∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u ∧
    ∀ w : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ w → EqOn w u (Ici 0)) ∨
  (∃ T_max > (0 : ℝ), ∃ u : ℝ → E, ODE.forwardExistenceSet f univ u₀ = Ico 0 T_max ∧
    ODE.IsForwardODESolIco f univ u₀ T_max u ∧
    (∀ w : ℝ → E, ODE.IsForwardODESolIco f univ u₀ T_max w → EqOn w u (Ico 0 T_max)) ∧
    Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_max) atTop)

private lemma exists_maximal_of_locallyLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] {f : E → E}
    (hf : LocallyLipschitz f) (u₀ : E) : MaximalForwardAlt f u₀ := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      hf.locallyLipschitzOn (mem_univ u₀) with hglob | ⟨T_max, hT, u, hS, hsol, huniq, hexit⟩
  · exact Or.inl hglob
  · exact Or.inr ⟨T_max, hT, u, hS, hsol, huniq,
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)⟩

/-- Maximal forward existence and finite-time norm blow-up alternative on `ZMod N → ℂ`. -/
theorem exists_periodicDgl_maximal (N : ℕ) [NeZero N] (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : ZMod N → ℂ) :
    MaximalForwardAlt (periodicDglField N ε₁ ε₂ ε₃ κ) u₀ :=
  exists_maximal_of_locallyLipschitz (locallyLipschitz_periodicDglField N ε₁ ε₂ ε₃ κ) u₀

/-- Maximal forward existence and finite-time norm blow-up alternative on `DirichletLattice N`. -/
theorem exists_dirichletDgl_maximal (N : ℕ) (ε₁ ε₂ ε₃ κ : ℝ) (u₀ : DirichletLattice N) :
    MaximalForwardAlt (dirichletDglField N ε₁ ε₂ ε₃ κ) u₀ :=
  exists_maximal_of_locallyLipschitz (locallyLipschitz_dirichletDglField N ε₁ ε₂ ε₃ κ) u₀

end FiniteLatticeDGL

/-! ## 3. Spatial Averages, Exact Energy Identities, and Discrete Gradient Bounds -/

section EnergyIdentities

/-- Spacing-normalized spatial `l^2` average `(1 / N) ∑ n : ZMod N, ‖u n‖ ^ 2`. -/
def periodicChiAvg (N : ℕ) [NeZero N] (u : ZMod N → ℂ) : ℝ := (∑ n : ZMod N, ‖u n‖ ^ 2) / N

theorem periodicChiAvg_def (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    periodicChiAvg N u = (∑ n : ZMod N, ‖u n‖ ^ 2) / N := by rfl

/-- Lattice-spacing weighted `l^2` average `h * periodicChiAvg N u`. -/
def periodicChiH (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℂ) : ℝ := h * periodicChiAvg N u

theorem periodicChiH_def (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℂ) :
    periodicChiH N h u = h * periodicChiAvg N u := by rfl

/-- Spacing-normalized spatial `l^2` average `(1 / N) ∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2`. -/
def dirichletChiAvg (N : ℕ) (u : DirichletLattice N) : ℝ := (∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2) / N

theorem dirichletChiAvg_def (N : ℕ) (u : DirichletLattice N) :
    dirichletChiAvg N u = (∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2) / N := by rfl

/-- Lattice-spacing weighted `l^2` average `h * dirichletChiAvg N u` on the Dirichlet lattice. -/
def dirichletChiH (N : ℕ) (h : ℝ) (u : DirichletLattice N) : ℝ := h * dirichletChiAvg N u

theorem dirichletChiH_def (N : ℕ) (h : ℝ) (u : DirichletLattice N) :
    dirichletChiH N h u = h * dirichletChiAvg N u := by rfl

theorem periodicChiAvg_nonneg (N : ℕ) [NeZero N] (u : ZMod N → ℂ) : 0 ≤ periodicChiAvg N u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

theorem dirichletChiAvg_nonneg (N : ℕ) (u : DirichletLattice N) : 0 ≤ dirichletChiAvg N u :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

theorem periodicChiAvg_eq_zero_iff (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    periodicChiAvg N u = 0 ↔ u = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [periodicChiAvg_def, div_eq_zero_iff]
  simp only [hNpos.ne', or_false, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨funext, fun h n ↦ by rw [h]; rfl⟩

theorem dirichletChiAvg_eq_zero_iff {N : ℕ} (hN : 1 ≤ N) (u : DirichletLattice N) :
    dirichletChiAvg N u = 0 ↔ u = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [dirichletChiAvg_def, div_eq_zero_iff]
  simp only [hNpos.ne', or_false, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ Subtype.ext (funext h), fun h n ↦ by rw [h]; rfl⟩

private lemma pi_norm_sq_le_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    ‖f‖ ^ 2 ≤ ∑ i : ι, ‖f i‖ ^ 2 := by
  have hle : ‖f‖ ≤ Real.sqrt (∑ i : ι, ‖f i‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i ↦ Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j : ι ↦ ‖f j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem norm_sq_le_mul_periodicChiAvg (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    ‖u‖ ^ 2 ≤ N * periodicChiAvg N u := by
  rw [periodicChiAvg_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact pi_norm_sq_le_sum_sq u

theorem norm_sq_le_mul_dirichletChiAvg {N : ℕ} (hN : 1 ≤ N) (u : DirichletLattice N) :
    ‖u‖ ^ 2 ≤ N * dirichletChiAvg N u := by
  rw [dirichletChiAvg_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact pi_norm_sq_le_sum_sq u.1

private lemma hasDerivWithinAt_norm_sq {z : ℝ → ℂ} {z' : ℂ} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' s t) :
    HasDerivWithinAt (fun τ ↦ ‖z τ‖ ^ 2) (2 * (conj (z t) * z').re) s t := by
  have hfn : (fun τ ↦ ‖z τ‖ ^ 2) = fun τ ↦ (z τ).re ^ 2 + (z τ).im ^ 2 := by
    ext τ; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hfn]; convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz).pow 2).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz).pow 2) using 1
  · rfl
  · dsimp [Function.comp_def]; norm_num; ring

private lemma conj_mul_self_eq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma conj_mul_real_mul (c : ℝ) (z : ℂ) :
    conj z * ((c : ℂ) * z) = ((c * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← mul_assoc, mul_comm (conj z), mul_assoc, conj_mul_self_eq]; push_cast; ring

private lemma conj_mul_cubic_mul (c k : ℝ) (z : ℂ) :
    conj z * (((c : ℂ) + I * (k : ℂ)) * (((‖z‖ ^ 2 : ℝ) : ℂ) * z)) =
      ((c * ‖z‖ ^ 4 : ℝ) : ℂ) + I * ((k * ‖z‖ ^ 4 : ℝ) : ℂ) := by
  calc conj z * (((c : ℂ) + I * (k : ℂ)) * (((‖z‖ ^ 2 : ℝ) : ℂ) * z))
    _ = ((c : ℂ) + I * (k : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) * (conj z * z) := by ring
    _ = ((c * ‖z‖ ^ 4 : ℝ) : ℂ) + I * ((k * ‖z‖ ^ 4 : ℝ) : ℂ) := by
      rw [conj_mul_self_eq]; push_cast; ring

private lemma norm_sub_sq_eq_conj (a b : ℂ) :
    ((‖a - b‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) + ((‖b‖ ^ 2 : ℝ) : ℂ) - conj b * a - conj a * b := by
  rw [← conj_mul_self_eq, ← conj_mul_self_eq, ← conj_mul_self_eq]; simp only [map_sub]; ring

private lemma periodic_sum_conj_laplacian (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    ∑ n : ZMod N, conj (u n) * (u (n + 1) - 2 * u n + u (n - 1)) =
      -((∑ n : ZMod N, ‖u (n + 1) - u n‖ ^ 2 : ℝ) : ℂ) := by
  have hshift_norm : ∑ n : ZMod N, ((‖u (n + 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n : ZMod N, ((‖u n‖ ^ 2 : ℝ) : ℂ) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun m ↦ ((‖u m‖ ^ 2 : ℝ) : ℂ))
  have hshift_cross : ∑ n : ZMod N, conj (u n) * u (n - 1) =
      ∑ n : ZMod N, conj (u (n + 1)) * u n := by
    simpa [add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun m ↦ conj (u m) * u (m - 1))).symm
  rw [Complex.ofReal_sum]; simp_rw [norm_sub_sq_eq_conj]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 : ∑ n : ZMod N, conj (u n) * (u (n + 1) - 2 * u n + u (n - 1)) =
      (∑ n : ZMod N, conj (u n) * u (n + 1)) - 2 * (∑ n : ZMod N, ((‖u n‖ ^ 2 : ℝ) : ℂ)) +
        (∑ n : ZMod N, conj (u n) * u (n - 1)) := by
    simp_rw [mul_add, mul_sub]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    congr 2; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [← conj_mul_self_eq]; ring
  rw [hshift_norm, h2, hshift_cross]; ring

private lemma dirichlet_sum_conj_laplacian (N : ℕ) (u : DirichletLattice N) :
    ∑ n : Fin (N + 1), conj (u.1 n) * ((-I) * (dirichletDglField N 0 0 0 0 u).1 n) =
      -((∑ n : Fin N, ‖u.1 n.succ - u.1 n.castSucc‖ ^ 2 : ℝ) : ℂ) := by
  have hu0 : u.1 0 = 0 := u.2.1; have huN : u.1 (Fin.last N) = 0 := u.2.2
  have hsum_norm_shift : ∑ n : Fin N, ((‖u.1 n.succ‖ ^ 2 : ℝ) : ℂ) =
      ∑ n : Fin (N + 1), ((‖u.1 n‖ ^ 2 : ℝ) : ℂ) := by rw [Fin.sum_univ_succ]; simp [hu0]
  have hsum_norm_curr : ∑ n : Fin N, ((‖u.1 n.castSucc‖ ^ 2 : ℝ) : ℂ) =
      ∑ n : Fin (N + 1), ((‖u.1 n‖ ^ 2 : ℝ) : ℂ) := by rw [Fin.sum_univ_castSucc]; simp [huN]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp [hu0]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    have hsplit_lhs :
        ∑ n : Fin (M + 2), conj (u.1 n) * ((-I) * (dirichletDglField (M + 1) 0 0 0 0 u).1 n) =
          ∑ m : Fin M, conj (u.1 m.succ.castSucc) *
            ((-I) * (dirichletDglField (M + 1) 0 0 0 0 u).1 m.succ.castSucc) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp [hu0, huN]
    have hterm : ∀ m : Fin M, conj (u.1 m.succ.castSucc) *
          ((-I) * (dirichletDglField (M + 1) 0 0 0 0 u).1 m.succ.castSucc) =
        conj (u.1 m.succ.castSucc) * u.1 m.succ.succ -
          2 * ((‖u.1 m.succ.castSucc‖ ^ 2 : ℝ) : ℂ) +
          conj (u.1 m.succ.castSucc) * u.1 m.castSucc.castSucc := fun m ↦ by
      rw [dirichletDglField_apply_interior _ _ _ _ _ (Nat.succ_pos m.val) (Nat.succ_lt_succ m.2)]
      have h1 : (⟨m.succ.castSucc.val + 1, by simp⟩ : Fin (M + 2)) = m.succ.succ := by ext; simp
      have h2 : (⟨m.succ.castSucc.val - 1, by simp; omega⟩ : Fin (M + 2)) =
          m.castSucc.castSucc := by ext; simp
      rw [h1, h2]; simp only [Complex.ofReal_zero, zero_mul, zero_add]
      have hI2 : (-I) * I = (1 : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [show conj (u.1 m.succ.castSucc) *
            ((-I) * (I * (u.1 m.succ.succ - 2 * u.1 m.succ.castSucc + u.1 m.castSucc.castSucc) -
              (I * 0) * (((‖u.1 m.succ.castSucc‖ ^ 2 : ℝ) : ℂ) * u.1 m.succ.castSucc))) =
          ((-I) * I) * (conj (u.1 m.succ.castSucc) * u.1 m.succ.succ -
            2 * (conj (u.1 m.succ.castSucc) * u.1 m.succ.castSucc) +
            conj (u.1 m.succ.castSucc) * u.1 m.castSucc.castSucc) by ring,
        hI2, one_mul, conj_mul_self_eq]
    have hsum_norm_mid : ∑ m : Fin M, ((‖u.1 m.succ.castSucc‖ ^ 2 : ℝ) : ℂ) =
        ∑ n : Fin (M + 2), ((‖u.1 n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp [hu0, huN]
    have hsum_c1 : ∑ n : Fin (M + 1), conj (u.1 n.castSucc) * u.1 n.succ =
        ∑ m : Fin M, conj (u.1 m.succ.castSucc) * u.1 m.succ.succ := by
      rw [Fin.sum_univ_succ]; simp [hu0]
    have hsum_c2 : ∑ n : Fin (M + 1), conj (u.1 n.succ) * u.1 n.castSucc =
        ∑ m : Fin M, conj (u.1 m.succ.castSucc) * u.1 m.castSucc.castSucc := by
      rw [Fin.sum_univ_castSucc]; simp [huN]
    rw [hsplit_lhs, Complex.ofReal_sum]; simp_rw [hterm, norm_sub_sq_eq_conj]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_norm_shift, hsum_norm_curr, hsum_norm_mid, hsum_c1, hsum_c2]; ring

private lemma re_dgl_site (ε₁ ε₂ ε₃ κ : ℝ) (z lap : ℂ) :
    (conj z * ((ε₁ : ℂ) * z + ((ε₂ : ℂ) + I) * lap -
      ((ε₃ : ℂ) + I * (κ : ℂ)) * (((‖z‖ ^ 2 : ℝ) : ℂ) * z))).re =
      ε₁ * ‖z‖ ^ 2 + (((ε₂ : ℂ) + I) * (conj z * lap)).re - ε₃ * ‖z‖ ^ 4 := by
  rw [mul_sub, mul_add, conj_mul_real_mul,
    show conj z * (((ε₂ : ℂ) + I) * lap) = ((ε₂ : ℂ) + I) * (conj z * lap) by ring,
    conj_mul_cubic_mul]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]; ring

private lemma re_diff_mul_neg_real {ι : Type*} (s : Finset ι) (ε₂ : ℝ) (f : ι → ℂ) (R : ℝ)
    (hf : ∑ i ∈ s, f i = -(R : ℂ)) :
    ∑ i ∈ s, (((ε₂ : ℂ) + I) * f i).re = -ε₂ * R := by
  rw [← Complex.re_sum, ← Finset.mul_sum, hf, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, Complex.neg_re, Complex.neg_im, neg_zero,
    mul_zero, sub_zero]; ring

/-- Exact energy derivative identity for `periodicChiAvg`. -/
theorem periodicChiAvg_hasDerivWithinAt (N : ℕ) [NeZero N] (ε₁ ε₂ ε₃ κ : ℝ)
    {u : ℝ → ZMod N → ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (periodicDglField N ε₁ ε₂ ε₃ κ (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ periodicChiAvg N (u τ))
      (2 * ε₁ * periodicChiAvg N (u t) -
        (2 * ε₂ / N) * ∑ n : ZMod N, ‖u t (n + 1) - u t n‖ ^ 2 -
        (2 * ε₃ / N) * ∑ n : ZMod N, ‖u t n‖ ^ 4) s t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ n : ZMod N, ‖u τ n‖ ^ 2)
      (∑ n : ZMod N, 2 * (conj (u t n) * periodicDglField N ε₁ ε₂ ε₃ κ (u t) n).re) s t :=
    HasDerivWithinAt.fun_sum fun n _ ↦ hasDerivWithinAt_norm_sq (by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) n).hasFDerivAt.comp_hasDerivWithinAt t hu)
  simp only [periodicChiAvg_def]; convert hsum.div_const (N : ℝ) using 1; rw [← Finset.mul_sum]
  simp_rw [periodicDglField_apply, re_dgl_site]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [re_diff_mul_neg_real Finset.univ ε₂ _ _ (periodic_sum_conj_laplacian N (u t))]
  set S2 := ∑ n : ZMod N, ‖u t n‖ ^ 2; set Sdiff := ∑ n : ZMod N, ‖u t (n + 1) - u t n‖ ^ 2
  set S4 := ∑ n : ZMod N, ‖u t n‖ ^ 4; field_simp [hNpos.ne']; ring

/-- Exact energy derivative identity for `periodicChiH`. -/
theorem periodicChiH_hasDerivWithinAt (N : ℕ) [NeZero N] (h ε₁ ε₂ ε₃ κ : ℝ)
    {u : ℝ → ZMod N → ℂ} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (periodicDglField N ε₁ ε₂ ε₃ κ (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ periodicChiH N h (u τ))
      (2 * ε₁ * periodicChiH N h (u t) -
        (2 * ε₂ * h / N) * ∑ n : ZMod N, ‖u t (n + 1) - u t n‖ ^ 2 -
        (2 * ε₃ * h / N) * ∑ n : ZMod N, ‖u t n‖ ^ 4) s t := by
  simp only [periodicChiH_def]
  convert (periodicChiAvg_hasDerivWithinAt N ε₁ ε₂ ε₃ κ hu).const_mul h using 1; ring

/-- Exact energy derivative identity for `dirichletChiAvg`. -/
theorem dirichletChiAvg_hasDerivWithinAt {N : ℕ} (hN : 1 ≤ N) (ε₁ ε₂ ε₃ κ : ℝ)
    {u : ℝ → DirichletLattice N} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (dirichletDglField N ε₁ ε₂ ε₃ κ (u t)) s t) :
    HasDerivWithinAt (fun τ ↦ dirichletChiAvg N (u τ))
      (2 * ε₁ * dirichletChiAvg N (u t) -
        (2 * ε₂ / N) * ∑ n : Fin N, ‖(u t).1 n.succ - (u t).1 n.castSucc‖ ^ 2 -
        (2 * ε₃ / N) * ∑ n : Fin (N + 1), ‖(u t).1 n‖ ^ 4) s t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hu_coe : HasDerivWithinAt (fun τ ↦ (u τ).1)
      (dirichletDglField N ε₁ ε₂ ε₃ κ (u t)).1 s t := by
    simpa [Function.comp_def] using
      ((dirichletSubspace N).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ n : Fin (N + 1), ‖(u τ).1 n‖ ^ 2)
      (∑ n : Fin (N + 1),
        2 * (conj ((u t).1 n) * (dirichletDglField N ε₁ ε₂ ε₃ κ (u t)).1 n).re) s t :=
    HasDerivWithinAt.fun_sum fun n _ ↦ hasDerivWithinAt_norm_sq (by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) n).hasFDerivAt.comp_hasDerivWithinAt t hu_coe)
  simp only [dirichletChiAvg_def]; convert hsum.div_const (N : ℝ) using 1; rw [← Finset.mul_sum]
  have hsite : ∀ n : Fin (N + 1),
      (conj ((u t).1 n) * (dirichletDglField N ε₁ ε₂ ε₃ κ (u t)).1 n).re =
        ε₁ * ‖(u t).1 n‖ ^ 2 + (((ε₂ : ℂ) + I) *
          (conj ((u t).1 n) * ((-I) * (dirichletDglField N 0 0 0 0 (u t)).1 n))).re -
        ε₃ * ‖(u t).1 n‖ ^ 4 := fun n ↦ by
    by_cases hn : 0 < n.val ∧ n.val < N
    · rw [dirichletDglField_apply_interior _ _ _ _ _ hn.1 hn.2,
        dirichletDglField_apply_interior _ _ _ _ _ hn.1 hn.2, re_dgl_site]
      have hI2 : (-I) * I = (1 : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      simp only [Complex.ofReal_zero, zero_mul, zero_add]; congr 2
      rw [show (-I) * (I * ((u t).1 ⟨n.val + 1, by omega⟩ - 2 * (u t).1 n +
          (u t).1 ⟨n.val - 1, by omega⟩) -
          (I * 0) * (((‖(u t).1 n‖ ^ 2 : ℝ) : ℂ) * (u t).1 n)) =
        ((-I) * I) * ((u t).1 ⟨n.val + 1, by omega⟩ - 2 * (u t).1 n +
          (u t).1 ⟨n.val - 1, by omega⟩) by ring, hI2, one_mul]
    · rw [dirichletDglField_def, dirichletDglField_def]; simp only [hn, ↓reduceDIte]
      have hn0 : (u t).1 n = 0 := by
        rcases Nat.eq_zero_or_pos n.val with h0 | hpos
        · exact (Fin.ext h0 : n = 0) ▸ (u t).2.1
        · exact (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp n.2)
            (not_lt.mp fun hlt ↦ hn ⟨hpos, hlt⟩)) : n = Fin.last N) ▸ (u t).2.2
      simp [hn0]
  simp_rw [hsite]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [re_diff_mul_neg_real Finset.univ ε₂ _ _ (dirichlet_sum_conj_laplacian N (u t))]
  set S2 := ∑ n : Fin (N + 1), ‖(u t).1 n‖ ^ 2
  set Sdiff := ∑ n : Fin N, ‖(u t).1 n.succ - (u t).1 n.castSucc‖ ^ 2
  set S4 := ∑ n : Fin (N + 1), ‖(u t).1 n‖ ^ 4; field_simp [hNpos.ne']; ring

private lemma norm_sub_sq_le_two_sum_sq (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_sub_le a b
  nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

/-- Discrete gradient upper bound on the periodic lattice. -/
theorem periodic_sum_diff_sq_le (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    ∑ n : ZMod N, ‖u (n + 1) - u n‖ ^ 2 ≤ 4 * ∑ n : ZMod N, ‖u n‖ ^ 2 := by
  have hshift : ∑ n : ZMod N, ‖u (n + 1)‖ ^ 2 = ∑ n : ZMod N, ‖u n‖ ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun m ↦ ‖u m‖ ^ 2)
  refine (Finset.sum_le_sum fun n _ ↦ norm_sub_sq_le_two_sum_sq _ _).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]; ring

/-- Discrete gradient upper bound on the Dirichlet lattice. -/
theorem dirichlet_sum_diff_sq_le (N : ℕ) (u : DirichletLattice N) :
    ∑ n : Fin N, ‖u.1 n.succ - u.1 n.castSucc‖ ^ 2 ≤ 4 * ∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2 := by
  have h1 : ∑ n : Fin N, ‖u.1 n.succ‖ ^ 2 ≤ ∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2 := by
    rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (sq_nonneg _)
  have h2 : ∑ n : Fin N, ‖u.1 n.castSucc‖ ^ 2 ≤ ∑ n : Fin (N + 1), ‖u.1 n‖ ^ 2 := by
    rw [Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine (Finset.sum_le_sum fun n _ ↦ norm_sub_sq_le_two_sum_sq _ _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith

private lemma finset_sq_sum_sq_le_card_mul_sum_fourth {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, ‖f i‖ ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 4 := by
  have hcs := Real.rpow_sum_le_const_mul_sum_rpow (s := s) (f := fun i ↦ ‖f i‖ ^ 2)
    (by norm_num : (1 : ℝ) ≤ 2)
  have h1 : ∑ i ∈ s, |‖f i‖ ^ 2| = ∑ i ∈ s, ‖f i‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ abs_of_nonneg (sq_nonneg _)
  have h2 : ∑ i ∈ s, |‖f i‖ ^ 2| ^ (2 : ℝ) = ∑ i ∈ s, ‖f i‖ ^ 4 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [abs_of_nonneg (sq_nonneg _), Real.rpow_two]; ring
  rwa [h1, h2, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hcs

/-- Cauchy–Schwarz fourth-power lower bound on the periodic finite lattice. -/
theorem periodicChiAvg_sq_le_fourth (N : ℕ) [NeZero N] (u : ZMod N → ℂ) :
    (periodicChiAvg N u) ^ 2 ≤ (∑ n : ZMod N, ‖u n‖ ^ 4) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcs := finset_sq_sum_sq_le_card_mul_sum_fourth (Finset.univ : Finset (ZMod N)) u
  rw [Finset.card_univ, ZMod.card] at hcs
  have h4nn : 0 ≤ ∑ n : ZMod N, ‖u n‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [periodicChiAvg_def, div_pow, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]; nlinarith

/-- Cauchy–Schwarz fourth-power lower bound on the Dirichlet finite lattice (`N ≥ 1`). -/
theorem dirichletChiAvg_sq_le_fourth {N : ℕ} (hN : 1 ≤ N) (u : DirichletLattice N) :
    (dirichletChiAvg N u) ^ 2 ≤ (∑ n : Fin (N + 1), ‖u.1 n‖ ^ 4) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs := finset_sq_sum_sq_le_card_mul_sum_fourth
    (Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩) u.1
  have hcard : ((Finset.Ioo (0 : Fin (N + 1)) ⟨N, Nat.lt_succ_self N⟩).card : ℝ) = (N : ℝ) - 1 := by
    rw [Fin.card_Ioo]; simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_sub hN, Nat.cast_one]
  rw [hcard, ← dirichlet_sum_Ioo (fun n ↦ ‖u.1 n‖ ^ 2) (by simp [u.2.1]) (by simp [u.2.2]),
    ← dirichlet_sum_Ioo (fun n ↦ ‖u.1 n‖ ^ 4) (by simp [u.2.1]) (by simp [u.2.2])] at hcs
  have h4nn : 0 ≤ ∑ n : Fin (N + 1), ‖u.1 n‖ ^ 4 :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
  rw [dirichletChiAvg_def, div_pow, div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]; nlinarith

end EnergyIdentities

end

end Papers.arxiv_2303_02383

