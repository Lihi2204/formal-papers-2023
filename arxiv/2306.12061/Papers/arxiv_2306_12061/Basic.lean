module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Víctor Mañosa, Daniel
   Nieves Roldán, "On the accumulation points of non-periodic orbits of a difference equation of
   fourth order", arXiv:2306.12061, https://arxiv.org/abs/2306.12061v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127895. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.MaxDifference.Golomb
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Foundations and Boundedness of Fourth-Order Max-Type Difference Equations

This module develops the discrete dynamical foundations, periodicity and shift-equivalence API,
accumulation-point sets, Barbeau–Tanny first integral, and Csörnyei–Laczkovich global boundedness
for the fourth-order max-type difference equation
$$x_{n+4} = \max\{x_{n+3}, x_{n+2}, x_{n+1}, 0\} - x_n$$
from Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Sections 1–2 and 5).

## Main declarations

- **General order-`k + 1` max-type equations**: `maxDiffOrderStep`, `maxDiffOrderOrbit`,
  `maxDiffOrderStep_eq_maxDiffStepEquiv`, `maxDiffOrderOrbit_eq_maxDiffSol`,
  `isMaxDiffSol_maxDiffOrderOrbit`, `maxDiffOrderOrbit_iterate`, `maxDiffOrderOrbit_coe_fin`,
  `maxDiffOrderOrbit_add_succ`, `periodic_maxDiffOrderOrbit_five`,
  `periodic_maxDiffOrderOrbit_eight`,
  `periodic_maxDiffOrderOrbit_three_mul_sub_one_of_antitone_nonneg`,
  `periodic_maxDiffOrderOrbit_three_mul_sub_one_of_monotone_nonneg`.
- **Fourth-order homeomorphism and orbits**: `euclidean_fin4_ext`, `maxDiff4Homeomorph`,
  `maxDiff4Orbit`, `maxDiff4Orbit_iterate`, `maxDiff4Homeomorph_iterate_eq_vec`,
  `maxDiff4Orbit_add_four`, `eq_maxDiff4Orbit_of_rec`, `existsUnique_forward_solution`,
  `maxDiff4BiOrbit`, `maxDiff4BiOrbit_zpow`, `maxDiff4Homeomorph_zpow_eq_vec`,
  `maxDiff4BiOrbit_add_four`, `maxDiff4BiOrbit_eq_sub_add_four`,
  `existsUnique_bilateral_solution`, `maxDiff4Orbit_eq_maxDiffSol`, `isMaxDiffSol_maxDiff4Orbit`,
  `maxDiff4BiOrbit_eq_maxDiffBilateralSol`.
- **Golomb's `11`-periodicity**: `IsMonotonicMaxDiff4`,
  `periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4`,
  `maxDiff4Homeomorph_iterate_eleven_of_isMonotonicMaxDiff4`,
  `periodic_maxDiff4Orbit_eleven_of_nondecreasing`.
- **Periodicity, shift equivalence, and accumulation points**: `IsPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4`, `periodic_maxDiff4Orbit_iff_iterate_eq`,
  `isPeriodicMaxDiff4_iff_exists_iterate_eq`, `isPeriodicMaxDiff4_iff_exists_hasLeastPeriod`,
  `isPeriodicMaxDiff4_of_iterate_eq_iterate`, `isPeriodicMaxDiff4_map`, `isPeriodicMaxDiff4_symm`,
  `isPeriodicMaxDiff4_iterate`, `isNonPeriodicMaxDiff4_map`, `isNonPeriodicMaxDiff4_symm`,
  `isNonPeriodicMaxDiff4_iterate`, `seqMinimalPeriod_maxDiff4Orbit_map`,
  `seqMinimalPeriod_maxDiff4Orbit_symm`, `seqMinimalPeriod_maxDiff4Orbit_iterate`,
  `MaxDiff4Equiv`, `maxDiff4Equiv_iff_exists_zpow_eq`, `maxDiff4Setoid`, `maxDiff4Equiv_iterate`,
  `MaxDiff4Equiv.isPeriodicMaxDiff4_iff`, `MaxDiff4Equiv.isNonPeriodicMaxDiff4_iff`,
  `maxDiff4AccPts`, `mem_maxDiff4AccPts_iff_exists_strictMono`, `maxDiff4AccPts_map`,
  `maxDiff4AccPts_symm`, `maxDiff4AccPts_iterate`, `MaxDiff4Equiv.maxDiff4AccPts_eq`.
- **Barbeau–Tanny invariant, global boundedness, and canonical maximum reduction**: `maxDiff4V1`,
  `maxDiff4V1_eq_maxDiffLyapunov`, `continuous_maxDiff4V1`, `maxDiff4V1_nonneg`, `maxDiff4V1_map`,
  `maxDiff4V1_symm`, `maxDiff4V1_iterate`, `maxDiff4V1_zpow`, `MaxDiff4Equiv.maxDiff4V1_eq`,
  `maxDiff4V1_eq_max_of_nonneg`, `maxDiff4V1_eq_first_of_nonneg`, `abs_le_maxDiff4V1`,
  `abs_maxDiff4Orbit_le_V1`, `abs_maxDiff4BiOrbit_le_V1`, `exists_fin_twelve_maxDiff4Orbit_eq_V1`,
  `abs_maxDiff4Orbit_le_sup_twelve`, `isGreatest_range_maxDiff4Orbit_V1`,
  `isGreatest_range_abs_maxDiff4Orbit_V1`, `sSup_range_maxDiff4Orbit_eq_V1`,
  `nonneg_coords_of_first_eq_V1`, `nonneg_coords_of_isGreatest_first`,
  `exists_fin_twelve_iterate_first_isGreatest`, `exists_equiv_first_isGreatest`,
  `maxDiff4AccPts_eq_image_omegaLimit`, `isCompact_maxDiff4AccPts`, `maxDiff4AccPts_nonempty`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 1, `\label{e:intro}` (`lines 93–98`, general max-type recurrence and global `5`- / `8`-
  periodicity for orders `2` and `3`): `maxDiffOrderStep`, `maxDiffOrderOrbit`,
  `maxDiffOrderOrbit_add_succ`, `periodic_maxDiffOrderOrbit_five`,
  `periodic_maxDiffOrderOrbit_eight`.
- Section 1, `\label{Eq_main}` and bilateral solutions (`lines 101–103, 136`, Section 5 `line 555`
  map `F`): `maxDiff4Homeomorph`, `maxDiff4Orbit`, `maxDiff4Orbit_add_four`,
  `existsUnique_forward_solution`, `maxDiff4BiOrbit`, `maxDiff4BiOrbit_add_four`,
  `maxDiff4BiOrbit_eq_sub_add_four`, `existsUnique_bilateral_solution`.
- Section 1, `\label{Def_equi}` (`lines 138–140`) and Section 5 `ω`-limit projection (`lines 556–
  557`): `IsPeriodicMaxDiff4`, `IsNonPeriodicMaxDiff4`, `MaxDiff4Equiv`, `maxDiff4Setoid`,
  `maxDiff4AccPts`, `maxDiff4AccPts_eq_image_omegaLimit`, `MaxDiff4Equiv.maxDiff4AccPts_eq`.
- Section 2, Csörnyei–Laczkovich `12`-step bound (`lines 156–167`), `\label{Claim0}` (`lines 170–
  178`), Golomb `11`-periodicity (`line 199`), and Section 5 Barbeau–Tanny invariant `V_1` (`lines
  586–589`): `IsMonotonicMaxDiff4`, `periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4`,
  `periodic_maxDiffOrderOrbit_three_mul_sub_one_of_antitone_nonneg`,
  `periodic_maxDiffOrderOrbit_three_mul_sub_one_of_monotone_nonneg`, `maxDiff4V1`,
  `maxDiff4V1_eq_maxDiffLyapunov`, `maxDiff4V1_map`, `exists_fin_twelve_maxDiff4Orbit_eq_V1`,
  `abs_maxDiff4Orbit_le_sup_twelve`, `nonneg_coords_of_first_eq_V1`,
  `exists_fin_twelve_iterate_first_isGreatest`, `exists_equiv_first_isGreatest`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

open PaperLib Dynamics

/-! ### General order-`k + 1` max-type difference equation -/
section GeneralOrder
/-- One-step state map `(u_0, ..., u_k) ↦ (u_1, ..., u_k, max{u_k, ..., u_1, 0} - u_0)`. -/
noncomputable def maxDiffOrderStep {k : ℕ} (u : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  Fin.snoc (Fin.tail u) ((insert (0 : ℝ) (Finset.univ.image fun i : Fin k ↦ u i.succ)).max'
    (Finset.insert_nonempty _ _) - u 0)
lemma maxDiffOrderStep_def {k : ℕ} (u : Fin (k + 1) → ℝ) :
    maxDiffOrderStep u = Fin.snoc (Fin.tail u)
      ((insert (0 : ℝ) (Finset.univ.image fun i : Fin k ↦ u i.succ)).max'
        (Finset.insert_nonempty _ _) - u 0) := rfl
@[simp] lemma maxDiffOrderStep_castSucc {k : ℕ} (u : Fin (k + 1) → ℝ) (i : Fin k) :
    maxDiffOrderStep u i.castSucc = u i.succ := by simp [maxDiffOrderStep_def, Fin.tail]
@[simp] lemma maxDiffOrderStep_last {k : ℕ} (u : Fin (k + 1) → ℝ) :
    maxDiffOrderStep u (Fin.last k) =
      (insert (0 : ℝ) (Finset.univ.image fun i : Fin k ↦ u i.succ)).max'
        (Finset.insert_nonempty _ _) - u 0 := by simp [maxDiffOrderStep_def]
/-- Forward scalar solution sequence from `u : Fin (k + 1) → ℝ` under `maxDiffOrderStep`. -/
noncomputable def maxDiffOrderOrbit {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ) : ℝ :=
  (maxDiffOrderStep^[n] u) 0
lemma maxDiffOrderOrbit_def {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ) :
    maxDiffOrderOrbit u n = (maxDiffOrderStep^[n] u) 0 := rfl
@[simp] lemma maxDiffOrderOrbit_zero {k : ℕ} (u : Fin (k + 1) → ℝ) :
    maxDiffOrderOrbit u 0 = u 0 := rfl
/-- `maxDiffOrderStep` coincides with the canonical equivalence `Dynamics.maxDiffStepEquiv`. -/
theorem maxDiffOrderStep_eq_maxDiffStepEquiv {k : ℕ} (u : Fin (k + 1) → ℝ) :
    maxDiffOrderStep u = Dynamics.maxDiffStepEquiv (k + 1) u := by
  ext i
  rw [Dynamics.maxDiffStepEquiv_apply]
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, maxDiffOrderStep_last,
      Dynamics.stateWindowMax_def]
    congr 3; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.succ, Fin.succ_pos j, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), by simp⟩
  · intro j
    simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, j.isLt, ↓reduceDIte,
      maxDiffOrderStep_castSucc]
    rfl
/-- `maxDiffOrderOrbit u` coincides with the canonical solution `Dynamics.maxDiffSol u`. -/
theorem maxDiffOrderOrbit_eq_maxDiffSol {k : ℕ} (u : Fin (k + 1) → ℝ) :
    maxDiffOrderOrbit u = Dynamics.maxDiffSol u := by
  funext n
  have hstep : (maxDiffOrderStep : (Fin (k + 1) → ℝ) → Fin (k + 1) → ℝ) =
      Dynamics.maxDiffStepEquiv (k + 1) := funext maxDiffOrderStep_eq_maxDiffStepEquiv
  rw [maxDiffOrderOrbit_def, Dynamics.maxDiffSol_def, hstep]; rfl
/-- `maxDiffOrderOrbit u` satisfies the canonical max-difference recurrence predicate. -/
theorem isMaxDiffSol_maxDiffOrderOrbit {k : ℕ} (u : Fin (k + 1) → ℝ) :
    Dynamics.IsMaxDiffSol (k + 1) (maxDiffOrderOrbit u) := by
  rw [maxDiffOrderOrbit_eq_maxDiffSol]; exact Dynamics.isMaxDiffSol_maxDiffSol u
/-- Time-shift identity for `maxDiffOrderOrbit` along iterates of `maxDiffOrderStep`. -/
theorem maxDiffOrderOrbit_iterate {k : ℕ} (u : Fin (k + 1) → ℝ) (m n : ℕ) :
    maxDiffOrderOrbit (maxDiffOrderStep^[m] u) n = maxDiffOrderOrbit u (n + m) := by
  rw [maxDiffOrderOrbit_def, maxDiffOrderOrbit_def, Function.iterate_add_apply]
private lemma maxDiffOrderStep_iterate_apply {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ)
    (j : Fin (k + 1)) : (maxDiffOrderStep^[n] u) j = maxDiffOrderOrbit u (n + j) := by
  induction j using Fin.induction generalizing n with
  | zero => simp [maxDiffOrderOrbit_def]
  | succ i ih =>
    rw [show (maxDiffOrderStep^[n] u) i.succ = (maxDiffOrderStep^[n + 1] u) i.castSucc by
      rw [Function.iterate_succ_apply', maxDiffOrderStep_castSucc],
      ih (n + 1), Fin.val_succ, Fin.val_castSucc]; ac_rfl

/-- On initial indices `j : Fin (k + 1)`, `maxDiffOrderOrbit u j` agrees with `u j`. -/
theorem maxDiffOrderOrbit_coe_fin {k : ℕ} (u : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    maxDiffOrderOrbit u j = u j := by simpa using (maxDiffOrderStep_iterate_apply u 0 j).symm
/-- Order-`k + 1` recurrence `y_{n + k + 1} = max{y_{n + k}, ..., y_{n + 1}, 0} - y_n`. -/
theorem maxDiffOrderOrbit_add_succ {k : ℕ} (u : Fin (k + 1) → ℝ) (n : ℕ) :
    maxDiffOrderOrbit u (n + (k + 1)) =
      (insert (0 : ℝ) (Finset.univ.image fun i : Fin k ↦ maxDiffOrderOrbit u (n + i.succ))).max'
        (Finset.insert_nonempty _ _) - maxDiffOrderOrbit u n := by
  have hlast : (maxDiffOrderStep^[n + 1] u) (Fin.last k) = maxDiffOrderOrbit u (n + (k + 1)) := by
    simpa [Nat.add_assoc, add_comm 1 k] using maxDiffOrderStep_iterate_apply u (n + 1) (Fin.last k)
  rw [← hlast, Function.iterate_succ_apply', maxDiffOrderStep_last, ← maxDiffOrderOrbit_def]
  congr 2; ext x
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    maxDiffOrderStep_iterate_apply]
/-- Every solution of `y_{n+2} = max{y_{n+1}, 0} - y_n` is periodic with period `5`. -/
theorem periodic_maxDiffOrderOrbit_five (u : Fin 2 → ℝ) :
    Function.Periodic (maxDiffOrderOrbit u) 5 :=
  Dynamics.isMaxDiffSol_two_periodic_five (isMaxDiffSol_maxDiffOrderOrbit u)
/-- Every solution of `y_{n+3} = max{y_{n+2}, y_{n+1}, 0} - y_n` is periodic with period `8`. -/
theorem periodic_maxDiffOrderOrbit_eight (u : Fin 3 → ℝ) :
    Function.Periodic (maxDiffOrderOrbit u) 8 :=
  Dynamics.isMaxDiffSol_three_periodic_eight (isMaxDiffSol_maxDiffOrderOrbit u)
/-- Golomb's `(3(k+1)-1)`-periodicity for non-increasing non-negative initial tuples. -/
theorem periodic_maxDiffOrderOrbit_three_mul_sub_one_of_antitone_nonneg {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (k + 1) → ℝ} (hant : ∀ i j : Fin (k + 1), i ≤ j → u j ≤ u i)
    (hnonneg : 0 ≤ u (Fin.last k)) :
    Function.Periodic (maxDiffOrderOrbit u) (3 * (k + 1) - 1) := by
  refine (isMaxDiffSol_maxDiffOrderOrbit u).periodic_three_mul_sub_one_of_antitone_nonneg
    (by omega) ?_ ?_
  · intro i j hij hj
    have hi : i < k + 1 := lt_of_le_of_lt hij hj
    rw [show i = (⟨i, hi⟩ : Fin (k + 1)) from rfl, show j = (⟨j, hj⟩ : Fin (k + 1)) from rfl,
      maxDiffOrderOrbit_coe_fin, maxDiffOrderOrbit_coe_fin]
    exact hant ⟨i, hi⟩ ⟨j, hj⟩ hij
  · simpa [Fin.last] using
      (maxDiffOrderOrbit_coe_fin u (Fin.last k)).symm ▸ hnonneg
/-- Golomb's `(3(k+1)-1)`-periodicity for non-decreasing non-negative initial tuples. -/
theorem periodic_maxDiffOrderOrbit_three_mul_sub_one_of_monotone_nonneg {k : ℕ} (hk : 1 ≤ k)
    {u : Fin (k + 1) → ℝ} (hnonneg : 0 ≤ u 0)
    (hmono : ∀ i j : Fin (k + 1), i ≤ j → u i ≤ u j) :
    Function.Periodic (maxDiffOrderOrbit u) (3 * (k + 1) - 1) := by
  refine (isMaxDiffSol_maxDiffOrderOrbit u).periodic_three_mul_sub_one_of_monotone_nonneg
    (by omega) (by simpa using hnonneg) ?_
  intro i j hij hj
  have hi : i < k + 1 := lt_of_le_of_lt hij hj
  rw [show i = (⟨i, hi⟩ : Fin (k + 1)) from rfl, show j = (⟨j, hj⟩ : Fin (k + 1)) from rfl,
    maxDiffOrderOrbit_coe_fin, maxDiffOrderOrbit_coe_fin]
  exact hmono ⟨i, hi⟩ ⟨j, hj⟩ hij
end GeneralOrder

/-! ### Fourth-order max-type dynamical system on `EuclideanSpace ℝ (Fin 4)` -/
section FourthOrderSystem
@[simp] lemma euclidean_fin4_vec_zero (x y z w : ℝ) :
    (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) 0 = x := rfl
@[simp] lemma euclidean_fin4_vec_one (x y z w : ℝ) :
    (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) 1 = y := rfl
@[simp] lemma euclidean_fin4_vec_two (x y z w : ℝ) :
    (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) 2 = z := rfl
@[simp] lemma euclidean_fin4_vec_three (x y z w : ℝ) :
    (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) 3 = w := rfl
/-- Coordinatewise extensionality for vectors in `EuclideanSpace ℝ (Fin 4)`. -/
theorem euclidean_fin4_ext {p q : EuclideanSpace ℝ (Fin 4)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) (h3 : p 3 = q 3) : p = q := by
  ext i; fin_cases i <;> assumption

/-- Evolution homeomorphism `F(x, y, z, w) = (y, z, w, max{w, z, y, 0} - x)` on `ℝ^4`. -/
def maxDiff4Homeomorph : EuclideanSpace ℝ (Fin 4) ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun p := !₂[p 1, p 2, p 3, max (max (max (p 3) (p 2)) (p 1)) 0 - p 0]
  invFun p := !₂[max (max (max (p 2) (p 1)) (p 0)) 0 - p 3, p 0, p 1, p 2]
  left_inv p := euclidean_fin4_ext (sub_sub_cancel _ _) rfl rfl rfl
  right_inv p := euclidean_fin4_ext rfl rfl rfl (sub_sub_cancel _ _)
  continuous_toFun := by
    have c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i <;>
      [exact c 1; exact c 2; exact c 3;
       exact ((((c 3).max (c 2)).max (c 1)).max continuous_const).sub (c 0)]
  continuous_invFun := by
    have c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_); fin_cases i <;>
      [exact ((((c 2).max (c 1)).max (c 0)).max continuous_const).sub (c 3);
       exact c 0; exact c 1; exact c 2]

@[simp] lemma maxDiff4Homeomorph_apply_zero (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph p 0 = p 1 := rfl
@[simp] lemma maxDiff4Homeomorph_apply_one (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph p 1 = p 2 := rfl
@[simp] lemma maxDiff4Homeomorph_apply_two (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph p 2 = p 3 := rfl
@[simp] lemma maxDiff4Homeomorph_apply_three (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph p 3 = max (max (max (p 3) (p 2)) (p 1)) 0 - p 0 := rfl
@[simp] lemma maxDiff4Homeomorph_symm_apply_zero (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph.symm p 0 = max (max (max (p 2) (p 1)) (p 0)) 0 - p 3 := rfl
@[simp] lemma maxDiff4Homeomorph_symm_apply_one (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph.symm p 1 = p 0 := rfl
@[simp] lemma maxDiff4Homeomorph_symm_apply_two (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph.symm p 2 = p 1 := rfl
@[simp] lemma maxDiff4Homeomorph_symm_apply_three (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Homeomorph.symm p 3 = p 2 := rfl
@[simp] lemma maxDiff4Homeomorph_vec (x y z w : ℝ) :
    maxDiff4Homeomorph !₂[x, y, z, w] = !₂[y, z, w, max (max (max w z) y) 0 - x] := rfl
@[simp] lemma maxDiff4Homeomorph_symm_vec (x y z w : ℝ) :
    maxDiff4Homeomorph.symm !₂[x, y, z, w] = !₂[max (max (max z y) x) 0 - w, x, y, z] := rfl

/-- Forward scalar solution sequence generated by `p : EuclideanSpace ℝ (Fin 4)`. -/
def maxDiff4Orbit (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) : ℝ := (maxDiff4Homeomorph^[n] p) 0
lemma maxDiff4Orbit_def (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4Orbit p n = (maxDiff4Homeomorph^[n] p) 0 := rfl
@[simp] lemma maxDiff4Orbit_zero (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4Orbit p 0 = p 0 := rfl
@[simp] lemma maxDiff4Orbit_one (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4Orbit p 1 = p 1 := rfl
@[simp] lemma maxDiff4Orbit_two (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4Orbit p 2 = p 2 := rfl
@[simp] lemma maxDiff4Orbit_three (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4Orbit p 3 = p 3 := rfl
/-- Time-shift identity `maxDiff4Orbit (maxDiff4Homeomorph^[k] p) n = maxDiff4Orbit p (n + k)`. -/
theorem maxDiff4Orbit_iterate (p : EuclideanSpace ℝ (Fin 4)) (k n : ℕ) :
    maxDiff4Orbit (maxDiff4Homeomorph^[k] p) n = maxDiff4Orbit p (n + k) := by
  rw [maxDiff4Orbit_def, maxDiff4Orbit_def, Function.iterate_add_apply]

private lemma maxDiff4Homeomorph_iterate_coords (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    (maxDiff4Homeomorph^[n] p) 0 = maxDiff4Orbit p n ∧
      (maxDiff4Homeomorph^[n] p) 1 = maxDiff4Orbit p (n + 1) ∧
      (maxDiff4Homeomorph^[n] p) 2 = maxDiff4Orbit p (n + 2) ∧
      (maxDiff4Homeomorph^[n] p) 3 = maxDiff4Orbit p (n + 3) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> · rw [maxDiff4Orbit_def, add_comm, Function.iterate_add_apply]; rfl

/-- Representation of `maxDiff4Homeomorph^[n] p` as `!₂[x_n, x_{n+1}, x_{n+2}, x_{n+3}]`. -/
theorem maxDiff4Homeomorph_iterate_eq_vec (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4Homeomorph^[n] p = !₂[maxDiff4Orbit p n, maxDiff4Orbit p (n + 1),
      maxDiff4Orbit p (n + 2), maxDiff4Orbit p (n + 3)] := by
  rcases maxDiff4Homeomorph_iterate_coords p n with ⟨h0, h1, h2, h3⟩
  exact euclidean_fin4_ext h0 h1 h2 h3
/-- Forward fourth-order recurrence satisfied by `maxDiff4Orbit p`. -/
theorem maxDiff4Orbit_add_four (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4Orbit p (n + 4) =
      max (max (max (maxDiff4Orbit p (n + 3)) (maxDiff4Orbit p (n + 2)))
        (maxDiff4Orbit p (n + 1))) 0 - maxDiff4Orbit p n := by
  rcases maxDiff4Homeomorph_iterate_coords p n with ⟨h0, h1, h2, h3⟩
  rcases maxDiff4Homeomorph_iterate_coords p (n + 1) with ⟨_, _, _, h3'⟩
  rw [show maxDiff4Orbit p (n + 4) = (maxDiff4Homeomorph (maxDiff4Homeomorph^[n] p)) 3 by
    rw [← h3', Function.iterate_succ_apply'], maxDiff4Homeomorph_apply_three, h0, h1, h2, h3]
/-- Any sequence matching `p 0..3` and satisfying the recurrence equals `maxDiff4Orbit p`. -/
theorem eq_maxDiff4Orbit_of_rec {x : ℕ → ℝ} {p : EuclideanSpace ℝ (Fin 4)}
    (h0 : x 0 = p 0) (h1 : x 1 = p 1) (h2 : x 2 = p 2) (h3 : x 3 = p 3)
    (hrec : ∀ n : ℕ, x (n + 4) = max (max (max (x (n + 3)) (x (n + 2))) (x (n + 1))) 0 - x n)
    (n : ℕ) : x n = maxDiff4Orbit p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n 4 with hlt | hge
    · interval_cases n <;> assumption
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rw [hrec m, maxDiff4Orbit_add_four p m, ih m (by omega), ih (m + 1) (by omega),
        ih (m + 2) (by omega), ih (m + 3) (by omega)]
/-- Existence and uniqueness of the forward solution generated by `p : EuclideanSpace ℝ (Fin 4)`. -/
theorem existsUnique_forward_solution (p : EuclideanSpace ℝ (Fin 4)) :
    ∃! x : ℕ → ℝ, x 0 = p 0 ∧ x 1 = p 1 ∧ x 2 = p 2 ∧ x 3 = p 3 ∧
      ∀ n : ℕ, x (n + 4) = max (max (max (x (n + 3)) (x (n + 2))) (x (n + 1))) 0 - x n :=
  ⟨maxDiff4Orbit p, ⟨rfl, rfl, rfl, rfl, maxDiff4Orbit_add_four p⟩,
    fun _ ⟨h0, h1, h2, h3, hrec⟩ ↦ funext (eq_maxDiff4Orbit_of_rec h0 h1 h2 h3 hrec)⟩

/-- Bilateral (`ℤ`-indexed) scalar solution sequence generated by `p : EuclideanSpace ℝ (Fin 4)`. -/
def maxDiff4BiOrbit (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) : ℝ :=
  ((maxDiff4Homeomorph.toEquiv ^ n) p) 0
lemma maxDiff4BiOrbit_def (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    maxDiff4BiOrbit p n = ((maxDiff4Homeomorph.toEquiv ^ n) p) 0 := rfl
private lemma toEquiv_zpow_natCast_apply (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    (maxDiff4Homeomorph.toEquiv ^ (n : ℤ)) p = maxDiff4Homeomorph^[n] p := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]; rfl
@[simp] lemma maxDiff4BiOrbit_natCast (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4BiOrbit p n = maxDiff4Orbit p n := by
  rw [maxDiff4BiOrbit_def, toEquiv_zpow_natCast_apply, maxDiff4Orbit_def]
@[simp] lemma maxDiff4BiOrbit_zero (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4BiOrbit p 0 = p 0 := rfl
@[simp] lemma maxDiff4BiOrbit_one (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4BiOrbit p 1 = p 1 := rfl
@[simp] lemma maxDiff4BiOrbit_two (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4BiOrbit p 2 = p 2 := by
  simpa using maxDiff4BiOrbit_natCast p 2
@[simp] lemma maxDiff4BiOrbit_three (p : EuclideanSpace ℝ (Fin 4)) : maxDiff4BiOrbit p 3 = p 3 := by
  simpa using maxDiff4BiOrbit_natCast p 3
/-- Bilateral shift identity along integer iterates `(maxDiff4Homeomorph.toEquiv ^ k) p`. -/
theorem maxDiff4BiOrbit_zpow (p : EuclideanSpace ℝ (Fin 4)) (k n : ℤ) :
    maxDiff4BiOrbit ((maxDiff4Homeomorph.toEquiv ^ k) p) n = maxDiff4BiOrbit p (n + k) := by
  rw [maxDiff4BiOrbit_def, maxDiff4BiOrbit_def, ← Equiv.Perm.mul_apply, ← zpow_add]
/-- Vector form `!₂[z_n, z_{n+1}, z_{n+2}, z_{n+3}]` of `(maxDiff4Homeomorph.toEquiv ^ n) p`. -/
theorem maxDiff4Homeomorph_zpow_eq_vec (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    (maxDiff4Homeomorph.toEquiv ^ n) p = !₂[maxDiff4BiOrbit p n, maxDiff4BiOrbit p (n + 1),
      maxDiff4BiOrbit p (n + 2), maxDiff4BiOrbit p (n + 3)] := by
  set q := (maxDiff4Homeomorph.toEquiv ^ n) p
  exact euclidean_fin4_ext rfl (by simpa [q, add_comm] using maxDiff4BiOrbit_zpow p n 1)
    (by simpa [q, add_comm] using maxDiff4BiOrbit_zpow p n 2)
    (by simpa [q, add_comm] using maxDiff4BiOrbit_zpow p n 3)
/-- Forward fourth-order recurrence satisfied by `maxDiff4BiOrbit p` for all `n : ℤ`. -/
theorem maxDiff4BiOrbit_add_four (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    maxDiff4BiOrbit p (n + 4) =
      max (max (max (maxDiff4BiOrbit p (n + 3)) (maxDiff4BiOrbit p (n + 2)))
        (maxDiff4BiOrbit p (n + 1))) 0 - maxDiff4BiOrbit p n := by
  have h := maxDiff4Orbit_add_four ((maxDiff4Homeomorph.toEquiv ^ n) p) 0
  simp only [zero_add, ← maxDiff4BiOrbit_natCast] at h
  simpa only [maxDiff4BiOrbit_zpow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
    add_comm _ n, add_zero] using h
/-- Backward fourth-order recurrence `z_n = max{z_{n+1}, z_{n+2}, z_{n+3}, 0} - z_{n+4}` on `ℤ`. -/
theorem maxDiff4BiOrbit_eq_sub_add_four (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    maxDiff4BiOrbit p n =
      max (max (max (maxDiff4BiOrbit p (n + 1)) (maxDiff4BiOrbit p (n + 2)))
        (maxDiff4BiOrbit p (n + 3))) 0 - maxDiff4BiOrbit p (n + 4) := by
  have h := maxDiff4BiOrbit_add_four p n
  have hcomm : max (max (max (maxDiff4BiOrbit p (n + 3)) (maxDiff4BiOrbit p (n + 2)))
      (maxDiff4BiOrbit p (n + 1))) 0 = max (max (max (maxDiff4BiOrbit p (n + 1))
      (maxDiff4BiOrbit p (n + 2))) (maxDiff4BiOrbit p (n + 3))) 0 := by ac_rfl
  linarith
/-- Existence and uniqueness of the bilateral solution from initial vector `p`. -/
theorem existsUnique_bilateral_solution (p : EuclideanSpace ℝ (Fin 4)) :
    ∃! z : ℤ → ℝ, z 0 = p 0 ∧ z 1 = p 1 ∧ z 2 = p 2 ∧ z 3 = p 3 ∧
      ∀ n : ℤ, z (n + 4) = max (max (max (z (n + 3)) (z (n + 2))) (z (n + 1))) 0 - z n := by
  refine ⟨maxDiff4BiOrbit p, ⟨maxDiff4BiOrbit_zero p, maxDiff4BiOrbit_one p,
    maxDiff4BiOrbit_two p, maxDiff4BiOrbit_three p, maxDiff4BiOrbit_add_four p⟩, ?_⟩
  rintro z ⟨h0, h1, h2, h3, hrec⟩
  have hnat : ∀ m : ℕ, z m = maxDiff4BiOrbit p m := fun m ↦
    (eq_maxDiff4Orbit_of_rec (x := fun k : ℕ ↦ z k) h0 h1 h2 h3
      (fun k ↦ by simpa [Nat.cast_add] using hrec k) m).trans (maxDiff4BiOrbit_natCast p m).symm
  have hbound : ∀ (k : ℕ) (m : ℤ), -(k : ℤ) ≤ m → z m = maxDiff4BiOrbit p m := by
    intro k; induction k with
    | zero =>
      intro m hm; obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m); exact hnat r
    | succ k ih =>
      intro m hm; rcases le_or_gt (-(k : ℤ)) m with hge | hlt
      · exact ih m hge
      · have hz := hrec m; have hb := maxDiff4BiOrbit_add_four p m
        rw [ih (m + 1) (by omega), ih (m + 2) (by omega), ih (m + 3) (by omega),
          ih (m + 4) (by omega)] at hz; linarith
  funext n; exact hbound (-n).toNat n (by omega)
private lemma maxDiff4Homeomorph_ofLp (p : EuclideanSpace ℝ (Fin 4)) :
    (maxDiff4Homeomorph p).ofLp = Dynamics.maxDiffStepEquiv 4 p.ofLp := by
  ext i
  rw [Dynamics.maxDiffStepEquiv_apply]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp only [Nat.reduceAdd, lt_self_iff_false, ↓reduceDIte, Dynamics.stateWindowMax_def]
    change max (max (max (p 3) (p 2)) (p 1)) 0 - p 0 = _
    congr 1
    have hfilt : ((Finset.univ : Finset (Fin 4)).filter fun j : Fin 4 ↦ 0 < (j : ℕ)) =
        {1, 2, 3} := by decide
    rw [hfilt]
    simp only [Finset.image_insert, Finset.image_singleton, Finset.max'_insert,
      Finset.max'_singleton, Finset.insert_nonempty, Finset.singleton_nonempty]
    change max (max (max (p 3) (p 2)) (p 1)) 0 = max 0 (max (p 1) (max (p 2) (p 3)))
    ac_rfl
private lemma maxDiff4Homeomorph_symm_ofLp (p : EuclideanSpace ℝ (Fin 4)) :
    (maxDiff4Homeomorph.symm p).ofLp = (Dynamics.maxDiffStepEquiv 4).symm p.ofLp := by
  symm
  rw [Equiv.symm_apply_eq, ← maxDiff4Homeomorph_ofLp, Homeomorph.apply_symm_apply]
private lemma maxDiff4Homeomorph_iterate_ofLp (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    (maxDiff4Homeomorph^[n] p).ofLp = (Dynamics.maxDiffStepEquiv 4)^[n] p.ofLp := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', maxDiff4Homeomorph_ofLp, ih]
private lemma maxDiff4Homeomorph_zpow_ofLp (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    ((maxDiff4Homeomorph.toEquiv ^ n) p).ofLp =
      ((Dynamics.maxDiffStepEquiv 4 : Equiv.Perm (Fin 4 → ℝ)) ^ n) p.ofLp := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ ((k : ℤ) + 1)) p =
        maxDiff4Homeomorph ((maxDiff4Homeomorph.toEquiv ^ (k : ℤ)) p) by
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl,
      show ((Dynamics.maxDiffStepEquiv 4 : Equiv.Perm (Fin 4 → ℝ)) ^ ((k : ℤ) + 1)) p.ofLp =
        Dynamics.maxDiffStepEquiv 4
          (((Dynamics.maxDiffStepEquiv 4 : Equiv.Perm (Fin 4 → ℝ)) ^ (k : ℤ)) p.ofLp) by
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply],
      maxDiff4Homeomorph_ofLp, ih]
  | pred k ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ (-(k : ℤ) - 1)) p =
        maxDiff4Homeomorph.symm ((maxDiff4Homeomorph.toEquiv ^ (-(k : ℤ))) p) by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl,
      show ((Dynamics.maxDiffStepEquiv 4 : Equiv.Perm (Fin 4 → ℝ)) ^ (-(k : ℤ) - 1)) p.ofLp =
        (Dynamics.maxDiffStepEquiv 4).symm
          (((Dynamics.maxDiffStepEquiv 4 : Equiv.Perm (Fin 4 → ℝ)) ^ (-(k : ℤ))) p.ofLp) by
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl,
      maxDiff4Homeomorph_symm_ofLp, ih]
/-- Bridge identifying `maxDiff4Orbit p` with the canonical solution `Dynamics.maxDiffSol`. -/
theorem maxDiff4Orbit_eq_maxDiffSol (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Orbit p = Dynamics.maxDiffSol p.ofLp := by
  funext n
  rw [maxDiff4Orbit_def, Dynamics.maxDiffSol_def]
  exact congrFun (maxDiff4Homeomorph_iterate_ofLp p n) 0
/-- `maxDiff4Orbit p` satisfies the canonical order-`4` max-difference solution predicate. -/
theorem isMaxDiffSol_maxDiff4Orbit (p : EuclideanSpace ℝ (Fin 4)) :
    Dynamics.IsMaxDiffSol 4 (maxDiff4Orbit p) := by
  rw [maxDiff4Orbit_eq_maxDiffSol]
  exact Dynamics.isMaxDiffSol_maxDiffSol p.ofLp
/-- Bridge identifying `maxDiff4BiOrbit p` with `Dynamics.maxDiffBilateralSol p.ofLp`. -/
theorem maxDiff4BiOrbit_eq_maxDiffBilateralSol (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4BiOrbit p = Dynamics.maxDiffBilateralSol p.ofLp := by
  funext n
  rw [maxDiff4BiOrbit_def, Dynamics.maxDiffBilateralSol_def]
  exact congrFun (maxDiff4Homeomorph_zpow_ofLp p n) 0
end FourthOrderSystem

/-! ### Golomb's `11`-periodicity for monotonic tuples -/
section MonotonicPeriodicity
/-- Predicate for non-increasing non-negative tuples `p 0 ≥ p 1 ≥ p 2 ≥ p 3 ≥ 0`. -/
def IsMonotonicMaxDiff4 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  p 0 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ p 3 ∧ p 3 ≥ 0
lemma isMonotonicMaxDiff4_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsMonotonicMaxDiff4 p = (p 0 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ p 3 ∧ p 3 ≥ 0) := rfl
@[simp, grind =] lemma isMonotonicMaxDiff4_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsMonotonicMaxDiff4 p ↔ p 0 ≥ p 1 ∧ p 1 ≥ p 2 ∧ p 2 ≥ p 3 ∧ p 3 ≥ 0 := Iff.rfl
/-- Every monotonic non-negative tuple generates an `11`-periodic scalar solution. -/
theorem periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsMonotonicMaxDiff4 p) :
    Function.Periodic (maxDiff4Orbit p) 11 := by
  rcases hp with ⟨h01, h12, h23, h3⟩
  have hant : ∀ i j, i ≤ j → j < 4 → maxDiff4Orbit p j ≤ maxDiff4Orbit p i := by
    intro i j hij hj
    interval_cases j <;> interval_cases i <;> simp <;> linarith
  exact (isMaxDiffSol_maxDiff4Orbit p).periodic_three_mul_sub_one_of_antitone_nonneg
    (by decide) hant (by simpa using h3)
/-- Golomb's `11`-periodicity: if `IsMonotonicMaxDiff4 p`, then `maxDiff4Homeomorph^[11] p = p`. -/
theorem maxDiff4Homeomorph_iterate_eleven_of_isMonotonicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsMonotonicMaxDiff4 p) :
    maxDiff4Homeomorph^[11] p = p := by
  have hper := periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4 hp
  rw [maxDiff4Homeomorph_iterate_eq_vec]
  exact euclidean_fin4_ext (by simpa using hper 0) (by simpa [add_comm] using hper 1)
    (by simpa [add_comm] using hper 2) (by simpa [add_comm] using hper 3)
/-- Every non-decreasing non-negative tuple generates an `11`-periodic scalar solution. -/
theorem periodic_maxDiff4Orbit_eleven_of_nondecreasing {p : EuclideanSpace ℝ (Fin 4)}
    (h0 : 0 ≤ p 0) (h01 : p 0 ≤ p 1) (h12 : p 1 ≤ p 2) (h23 : p 2 ≤ p 3) :
    Function.Periodic (maxDiff4Orbit p) 11 := by
  have hmono : ∀ i j, i ≤ j → j < 4 → maxDiff4Orbit p i ≤ maxDiff4Orbit p j := by
    intro i j hij hj
    interval_cases j <;> interval_cases i <;> simp <;> linarith
  exact (isMaxDiffSol_maxDiff4Orbit p).periodic_three_mul_sub_one_of_monotone_nonneg
    (by decide) (by simpa using h0) hmono
end MonotonicPeriodicity

/-! ### Periodicity, non-periodicity, shift equivalence, and accumulation points -/
section PeriodicityAndEquiv
private lemma invariant_iterate {α : Type*} (f : EuclideanSpace ℝ (Fin 4) → α)
    (hmap : ∀ q, f (maxDiff4Homeomorph q) = f q) (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    f (maxDiff4Homeomorph^[k] p) = f p := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hmap, ih]
private lemma invariant_zpow {α : Type*} (f : EuclideanSpace ℝ (Fin 4) → α)
    (hmap : ∀ q, f (maxDiff4Homeomorph q) = f q) (p : EuclideanSpace ℝ (Fin 4)) (k : ℤ) :
    f ((maxDiff4Homeomorph.toEquiv ^ k) p) = f p := by
  have hsymm : ∀ q, f (maxDiff4Homeomorph.symm q) = f q := fun q ↦ by
    rw [← hmap (maxDiff4Homeomorph.symm q), Homeomorph.apply_symm_apply]
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ ((n : ℤ) + 1)) p =
      maxDiff4Homeomorph ((maxDiff4Homeomorph.toEquiv ^ (n : ℤ)) p) by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl, hmap, ih]
  | pred n ih =>
    rw [show (maxDiff4Homeomorph.toEquiv ^ (-(n : ℤ) - 1)) p =
      maxDiff4Homeomorph.symm ((maxDiff4Homeomorph.toEquiv ^ (-(n : ℤ))) p) by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]; rfl, hsymm, ih]
/-- Predicate asserting that `maxDiff4Orbit p` admits a strictly positive period. -/
def IsPeriodicMaxDiff4 (p : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ Function.Periodic (maxDiff4Orbit p) m
lemma isPeriodicMaxDiff4_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsPeriodicMaxDiff4 p = ∃ m : ℕ, 0 < m ∧ Function.Periodic (maxDiff4Orbit p) m := rfl
@[simp, grind =] lemma isPeriodicMaxDiff4_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsPeriodicMaxDiff4 p ↔ ∃ m : ℕ, 0 < m ∧ Function.Periodic (maxDiff4Orbit p) m := Iff.rfl
/-- Predicate asserting that `p` generates a non-periodic fourth-order max-type orbit. -/
def IsNonPeriodicMaxDiff4 (p : EuclideanSpace ℝ (Fin 4)) : Prop := ¬ IsPeriodicMaxDiff4 p
lemma isNonPeriodicMaxDiff4_def (p : EuclideanSpace ℝ (Fin 4)) :
    IsNonPeriodicMaxDiff4 p = ¬ IsPeriodicMaxDiff4 p := rfl
@[simp, grind =] lemma isNonPeriodicMaxDiff4_iff {p : EuclideanSpace ℝ (Fin 4)} :
    IsNonPeriodicMaxDiff4 p ↔ ¬ IsPeriodicMaxDiff4 p := Iff.rfl

/-- `maxDiff4Orbit p` has period `m` if and only if `maxDiff4Homeomorph^[m] p = p`. -/
theorem periodic_maxDiff4Orbit_iff_iterate_eq {p : EuclideanSpace ℝ (Fin 4)} {m : ℕ} :
    Function.Periodic (maxDiff4Orbit p) m ↔ maxDiff4Homeomorph^[m] p = p := by
  refine ⟨fun hper ↦ ?_, fun hm n ↦ ?_⟩
  · rw [maxDiff4Homeomorph_iterate_eq_vec]
    exact euclidean_fin4_ext (by simpa using hper 0) (by simpa [add_comm] using hper 1)
      (by simpa [add_comm] using hper 2) (by simpa [add_comm] using hper 3)
  · rw [maxDiff4Orbit_def, maxDiff4Orbit_def, Function.iterate_add_apply, hm]
/-- `IsPeriodicMaxDiff4 p` iff `maxDiff4Homeomorph^[m] p = p` for some `0 < m`. -/
theorem isPeriodicMaxDiff4_iff_exists_iterate_eq {p : EuclideanSpace ℝ (Fin 4)} :
    IsPeriodicMaxDiff4 p ↔ ∃ m : ℕ, 0 < m ∧ maxDiff4Homeomorph^[m] p = p :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ periodic_maxDiff4Orbit_iff_iterate_eq
/-- `IsPeriodicMaxDiff4 p` iff `maxDiff4Orbit p` admits a least positive period. -/
theorem isPeriodicMaxDiff4_iff_exists_hasLeastPeriod {p : EuclideanSpace ℝ (Fin 4)} :
    IsPeriodicMaxDiff4 p ↔ ∃ m : ℕ, HasLeastPeriod (maxDiff4Orbit p) m :=
  ⟨fun hp ↦ ⟨seqMinimalPeriod (maxDiff4Orbit p),
    hasLeastPeriod_seqMinimalPeriod_of_pos (seqMinimalPeriod_pos_iff.mpr hp)⟩,
    fun ⟨m, hm⟩ ↦ ⟨m, hm.pos, hm.periodic⟩⟩
/-- Eventual periodicity implies pure periodicity for `maxDiff4Homeomorph`. -/
theorem isPeriodicMaxDiff4_of_iterate_eq_iterate {p : EuclideanSpace ℝ (Fin 4)} {j₁ j₂ : ℕ}
    (hlt : j₁ < j₂) (heq : maxDiff4Homeomorph^[j₁] p = maxDiff4Homeomorph^[j₂] p) :
    IsPeriodicMaxDiff4 p := by
  refine isPeriodicMaxDiff4_iff_exists_iterate_eq.mpr ⟨j₂ - j₁, Nat.sub_pos_of_lt hlt, ?_⟩
  apply maxDiff4Homeomorph.injective.iterate j₁
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]

private lemma periodic_maxDiff4Orbit_map_iff (p : EuclideanSpace ℝ (Fin 4)) (m : ℕ) :
    Function.Periodic (maxDiff4Orbit (maxDiff4Homeomorph p)) m ↔
      Function.Periodic (maxDiff4Orbit p) m := by
  rw [periodic_maxDiff4Orbit_iff_iterate_eq, periodic_maxDiff4Orbit_iff_iterate_eq,
    ← Function.iterate_succ_apply, Function.iterate_succ_apply',
    maxDiff4Homeomorph.injective.eq_iff]

/-- Invariance of `IsPeriodicMaxDiff4` under `maxDiff4Homeomorph`. -/
theorem isPeriodicMaxDiff4_map (p : EuclideanSpace ℝ (Fin 4)) :
    IsPeriodicMaxDiff4 (maxDiff4Homeomorph p) ↔ IsPeriodicMaxDiff4 p :=
  exists_congr fun m ↦ and_congr_right fun _ ↦ periodic_maxDiff4Orbit_map_iff p m
/-- Invariance of `IsPeriodicMaxDiff4` under `maxDiff4Homeomorph.symm`. -/
theorem isPeriodicMaxDiff4_symm (p : EuclideanSpace ℝ (Fin 4)) :
    IsPeriodicMaxDiff4 (maxDiff4Homeomorph.symm p) ↔ IsPeriodicMaxDiff4 p := by
  rw [← isPeriodicMaxDiff4_map (maxDiff4Homeomorph.symm p), Homeomorph.apply_symm_apply]
/-- Invariance of `IsPeriodicMaxDiff4` under forward iterates `maxDiff4Homeomorph^[k]`. -/
theorem isPeriodicMaxDiff4_iterate (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    IsPeriodicMaxDiff4 (maxDiff4Homeomorph^[k] p) ↔ IsPeriodicMaxDiff4 p :=
  Eq.to_iff (invariant_iterate IsPeriodicMaxDiff4 (fun q ↦ propext (isPeriodicMaxDiff4_map q)) p k)
/-- Invariance of `IsNonPeriodicMaxDiff4` under `maxDiff4Homeomorph`. -/
theorem isNonPeriodicMaxDiff4_map (p : EuclideanSpace ℝ (Fin 4)) :
    IsNonPeriodicMaxDiff4 (maxDiff4Homeomorph p) ↔ IsNonPeriodicMaxDiff4 p :=
  not_congr (isPeriodicMaxDiff4_map p)
/-- Invariance of `IsNonPeriodicMaxDiff4` under `maxDiff4Homeomorph.symm`. -/
theorem isNonPeriodicMaxDiff4_symm (p : EuclideanSpace ℝ (Fin 4)) :
    IsNonPeriodicMaxDiff4 (maxDiff4Homeomorph.symm p) ↔ IsNonPeriodicMaxDiff4 p :=
  not_congr (isPeriodicMaxDiff4_symm p)
/-- Invariance of `IsNonPeriodicMaxDiff4` under forward iterates `maxDiff4Homeomorph^[k]`. -/
theorem isNonPeriodicMaxDiff4_iterate (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    IsNonPeriodicMaxDiff4 (maxDiff4Homeomorph^[k] p) ↔ IsNonPeriodicMaxDiff4 p :=
  not_congr (isPeriodicMaxDiff4_iterate p k)
/-- Minimal-period invariance under `maxDiff4Homeomorph`. -/
@[simp] theorem seqMinimalPeriod_maxDiff4Orbit_map (p : EuclideanSpace ℝ (Fin 4)) :
    seqMinimalPeriod (maxDiff4Orbit (maxDiff4Homeomorph p)) =
      seqMinimalPeriod (maxDiff4Orbit p) := by
  apply Nat.dvd_antisymm <;> rw [← periodic_iff_seqMinimalPeriod_dvd]
  · exact (periodic_maxDiff4Orbit_map_iff p _).mpr (periodic_seqMinimalPeriod _)
  · exact (periodic_maxDiff4Orbit_map_iff p _).mp (periodic_seqMinimalPeriod _)
/-- Minimal-period invariance under `maxDiff4Homeomorph.symm`. -/
@[simp] theorem seqMinimalPeriod_maxDiff4Orbit_symm (p : EuclideanSpace ℝ (Fin 4)) :
    seqMinimalPeriod (maxDiff4Orbit (maxDiff4Homeomorph.symm p)) =
      seqMinimalPeriod (maxDiff4Orbit p) := by
  rw [← seqMinimalPeriod_maxDiff4Orbit_map (maxDiff4Homeomorph.symm p),
    Homeomorph.apply_symm_apply]
/-- Minimal-period invariance under forward iterates `maxDiff4Homeomorph^[k]`. -/
@[simp] theorem seqMinimalPeriod_maxDiff4Orbit_iterate (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    seqMinimalPeriod (maxDiff4Orbit (maxDiff4Homeomorph^[k] p)) =
      seqMinimalPeriod (maxDiff4Orbit p) :=
  invariant_iterate (fun q ↦ seqMinimalPeriod (maxDiff4Orbit q))
    seqMinimalPeriod_maxDiff4Orbit_map p k

/-- Shift equivalence `p ~ q` via integer shift of bilateral fourth-order max-type solutions. -/
def MaxDiff4Equiv (p q : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ k : ℤ, ∀ n : ℤ, maxDiff4BiOrbit q n = maxDiff4BiOrbit p (n + k)
lemma maxDiff4Equiv_def (p q : EuclideanSpace ℝ (Fin 4)) :
    MaxDiff4Equiv p q = ∃ k : ℤ, ∀ n : ℤ, maxDiff4BiOrbit q n = maxDiff4BiOrbit p (n + k) := rfl
@[simp, grind =] lemma maxDiff4Equiv_iff {p q : EuclideanSpace ℝ (Fin 4)} :
    MaxDiff4Equiv p q ↔ ∃ k : ℤ, ∀ n : ℤ, maxDiff4BiOrbit q n = maxDiff4BiOrbit p (n + k) := Iff.rfl
/-- `MaxDiff4Equiv p q` iff `q` lies in the bilateral `maxDiff4Homeomorph`-orbit of `p`. -/
theorem maxDiff4Equiv_iff_exists_zpow_eq {p q : EuclideanSpace ℝ (Fin 4)} :
    MaxDiff4Equiv p q ↔ ∃ k : ℤ, (maxDiff4Homeomorph.toEquiv ^ k) p = q := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, h⟩ ↦ h ▸ ⟨k, fun n ↦ maxDiff4BiOrbit_zpow p k n⟩⟩
  rw [maxDiff4Homeomorph_zpow_eq_vec]
  exact euclidean_fin4_ext (by simpa using (hk 0).symm) (by simpa [add_comm] using (hk 1).symm)
    (by simpa [add_comm] using (hk 2).symm) (by simpa [add_comm] using (hk 3).symm)
/-- Reflexivity of `Papers.arxiv_2306_12061.MaxDiff4Equiv`. -/
@[refl] theorem maxDiff4Equiv_refl (p : EuclideanSpace ℝ (Fin 4)) : MaxDiff4Equiv p p :=
  ⟨0, fun n ↦ by rw [add_zero]⟩
/-- Symmetry of `Papers.arxiv_2306_12061.MaxDiff4Equiv`. -/
@[symm] theorem MaxDiff4Equiv.symm {p q : EuclideanSpace ℝ (Fin 4)} (h : MaxDiff4Equiv p q) :
    MaxDiff4Equiv q p := by
  rcases h with ⟨k, hk⟩; exact ⟨-k, fun n ↦ by simpa [sub_eq_add_neg] using (hk (n - k)).symm⟩
/-- Transitivity of `Papers.arxiv_2306_12061.MaxDiff4Equiv`. -/
@[trans] theorem MaxDiff4Equiv.trans {p q r : EuclideanSpace ℝ (Fin 4)}
    (hpq : MaxDiff4Equiv p q) (hqr : MaxDiff4Equiv q r) : MaxDiff4Equiv p r := by
  rcases hpq with ⟨k₁, hk₁⟩; rcases hqr with ⟨k₂, hk₂⟩
  exact ⟨k₂ + k₁, fun n ↦ by rw [hk₂ n, hk₁ (n + k₂), add_assoc]⟩
/-- Setoid packaging shift equivalence `Papers.arxiv_2306_12061.MaxDiff4Equiv`. -/
def maxDiff4Setoid : Setoid (EuclideanSpace ℝ (Fin 4)) :=
  ⟨MaxDiff4Equiv, ⟨maxDiff4Equiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
/-- Every forward iterate `maxDiff4Homeomorph^[k] p` is shift-equivalent to `p`. -/
theorem maxDiff4Equiv_iterate (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    MaxDiff4Equiv p (maxDiff4Homeomorph^[k] p) :=
  maxDiff4Equiv_iff_exists_zpow_eq.mpr ⟨k, toEquiv_zpow_natCast_apply p k⟩
/-- Shift-equivalent initial vectors have equivalent periodicity predicates. -/
theorem MaxDiff4Equiv.isPeriodicMaxDiff4_iff {p q : EuclideanSpace ℝ (Fin 4)}
    (h : MaxDiff4Equiv p q) : IsPeriodicMaxDiff4 p ↔ IsPeriodicMaxDiff4 q := by
  rcases maxDiff4Equiv_iff_exists_zpow_eq.mp h with ⟨k, rfl⟩
  exact Eq.to_iff (invariant_zpow IsPeriodicMaxDiff4
    (fun r ↦ propext (isPeriodicMaxDiff4_map r)) p k).symm
/-- Shift-equivalent initial vectors have equivalent non-periodicity predicates. -/
theorem MaxDiff4Equiv.isNonPeriodicMaxDiff4_iff {p q : EuclideanSpace ℝ (Fin 4)}
    (h : MaxDiff4Equiv p q) : IsNonPeriodicMaxDiff4 p ↔ IsNonPeriodicMaxDiff4 q :=
  not_congr h.isPeriodicMaxDiff4_iff
/-- Accumulation point set of the forward scalar solution `maxDiff4Orbit p` in `ℝ`. -/
def maxDiff4AccPts (p : EuclideanSpace ℝ (Fin 4)) : Set ℝ :=
  {a : ℝ | MapClusterPt a Filter.atTop (maxDiff4Orbit p)}
lemma maxDiff4AccPts_def (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4AccPts p = {a : ℝ | MapClusterPt a Filter.atTop (maxDiff4Orbit p)} := rfl
@[simp, grind =] lemma mem_maxDiff4AccPts_iff {p : EuclideanSpace ℝ (Fin 4)} {a : ℝ} :
    a ∈ maxDiff4AccPts p ↔ MapClusterPt a Filter.atTop (maxDiff4Orbit p) := Iff.rfl
/-- Sequential characterization of `a ∈ maxDiff4AccPts p` via strictly monotone subsequences. -/
theorem mem_maxDiff4AccPts_iff_exists_strictMono {p : EuclideanSpace ℝ (Fin 4)} {a : ℝ} :
    a ∈ maxDiff4AccPts p ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (maxDiff4Orbit p ∘ φ) Filter.atTop (nhds a) :=
  ⟨fun h ↦ h.tendsto_subseq, fun ⟨_, hφ, htend⟩ ↦ htend.mapClusterPt.of_comp hφ.tendsto_atTop⟩
/-- Invariance of `maxDiff4AccPts` under `maxDiff4Homeomorph`. -/
@[simp] theorem maxDiff4AccPts_map (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4AccPts (maxDiff4Homeomorph p) = maxDiff4AccPts p := by
  ext a; simp only [mem_maxDiff4AccPts_iff]
  rw [show maxDiff4Orbit (maxDiff4Homeomorph p) = maxDiff4Orbit p ∘ (· + 1) from
    funext fun n ↦ maxDiff4Orbit_iterate p 1 n, mapClusterPt_comp, Filter.map_add_atTop_eq_nat 1]
/-- Invariance of `maxDiff4AccPts` under `maxDiff4Homeomorph.symm`. -/
@[simp] theorem maxDiff4AccPts_symm (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4AccPts (maxDiff4Homeomorph.symm p) = maxDiff4AccPts p := by
  rw [← maxDiff4AccPts_map (maxDiff4Homeomorph.symm p), Homeomorph.apply_symm_apply]
/-- Invariance of `maxDiff4AccPts` under forward iterates `maxDiff4Homeomorph^[k]`. -/
@[simp] theorem maxDiff4AccPts_iterate (p : EuclideanSpace ℝ (Fin 4)) (k : ℕ) :
    maxDiff4AccPts (maxDiff4Homeomorph^[k] p) = maxDiff4AccPts p :=
  invariant_iterate maxDiff4AccPts maxDiff4AccPts_map p k
/-- Shift-equivalent initial vectors have identical scalar accumulation point sets. -/
theorem MaxDiff4Equiv.maxDiff4AccPts_eq {p q : EuclideanSpace ℝ (Fin 4)}
    (h : MaxDiff4Equiv p q) : maxDiff4AccPts p = maxDiff4AccPts q := by
  rcases maxDiff4Equiv_iff_exists_zpow_eq.mp h with ⟨k, rfl⟩
  exact (invariant_zpow maxDiff4AccPts maxDiff4AccPts_map p k).symm
end PeriodicityAndEquiv

/-! ### Barbeau–Tanny first integral, global boundedness, and canonical maximum reduction -/
section FirstIntegralAndBoundedness
/-- Barbeau–Tanny first integral `V_1(x,y,z,w) = max(0,x,y,z,w) + ∑ max(0, -coord)` on `ℝ^4`. -/
def maxDiff4V1 (p : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) +
    max 0 (-p 0) + max 0 (-p 1) + max 0 (-p 2) + max 0 (-p 3)
lemma maxDiff4V1_def (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V1 p = max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) +
      max 0 (-p 0) + max 0 (-p 1) + max 0 (-p 2) + max 0 (-p 3) := rfl
/-- Bridge identifying `maxDiff4V1 p` with the canonical Lyapunov invariant
`Dynamics.maxDiffLyapunov 4 p.ofLp`. -/
theorem maxDiff4V1_eq_maxDiffLyapunov (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V1 p = Dynamics.maxDiffLyapunov 4 p.ofLp := by
  rw [maxDiff4V1_def, Dynamics.maxDiffLyapunov_def, Fin.sum_univ_four]
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [Finset.image_insert, Finset.image_singleton, Finset.max'_insert,
    Finset.max'_singleton, Finset.insert_nonempty, Finset.singleton_nonempty]
  have hmax : max (max (max (max 0 (p 0)) (p 1)) (p 2)) (p 3) =
      max 0 (max (p.ofLp 0) (max (p.ofLp 1) (max (p.ofLp 2) (p.ofLp 3)))) := by ac_rfl
  rw [hmax]
  change _ + max 0 (-p 0) + max 0 (-p 1) + max 0 (-p 2) + max 0 (-p 3) =
    _ + (max (-p 0) 0 + max (-p 1) 0 + max (-p 2) 0 + max (-p 3) 0)
  rw [max_comm 0 (-p 0), max_comm 0 (-p 1), max_comm 0 (-p 2), max_comm 0 (-p 3)]
  ring
/-- Continuity of the Barbeau–Tanny first integral `maxDiff4V1`. -/
theorem continuous_maxDiff4V1 : Continuous maxDiff4V1 := by
  have c := PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ)
  exact ((((((continuous_const.max (c 0)).max (c 1)).max (c 2)).max (c 3)).add
    (continuous_const.max (c 0).neg)).add (continuous_const.max (c 1).neg)).add
    (continuous_const.max (c 2).neg) |>.add (continuous_const.max (c 3).neg)
/-- Non-negativity of `maxDiff4V1 p` for all `p : EuclideanSpace ℝ (Fin 4)`. -/
theorem maxDiff4V1_nonneg (p : EuclideanSpace ℝ (Fin 4)) : 0 ≤ maxDiff4V1 p := by
  rw [maxDiff4V1_eq_maxDiffLyapunov]; exact Dynamics.maxDiffLyapunov_nonneg 4 p.ofLp
/-- First-integral invariance: `maxDiff4V1 (maxDiff4Homeomorph p) = maxDiff4V1 p`. -/
@[simp] theorem maxDiff4V1_map (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V1 (maxDiff4Homeomorph p) = maxDiff4V1 p := by
  rw [maxDiff4V1_eq_maxDiffLyapunov, maxDiff4Homeomorph_ofLp,
    Dynamics.maxDiffLyapunov_step_eq, ← maxDiff4V1_eq_maxDiffLyapunov]
/-- Invariance of `maxDiff4V1` under `maxDiff4Homeomorph.symm`. -/
@[simp] theorem maxDiff4V1_symm (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4V1 (maxDiff4Homeomorph.symm p) = maxDiff4V1 p := by
  rw [← maxDiff4V1_map (maxDiff4Homeomorph.symm p), Homeomorph.apply_symm_apply]
/-- Invariance of `maxDiff4V1` under forward iterates `maxDiff4Homeomorph^[n]`. -/
@[simp] theorem maxDiff4V1_iterate (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    maxDiff4V1 (maxDiff4Homeomorph^[n] p) = maxDiff4V1 p :=
  invariant_iterate maxDiff4V1 maxDiff4V1_map p n
/-- Invariance of `maxDiff4V1` under integer powers `maxDiff4Homeomorph.toEquiv ^ n`. -/
@[simp] theorem maxDiff4V1_zpow (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    maxDiff4V1 ((maxDiff4Homeomorph.toEquiv ^ n) p) = maxDiff4V1 p :=
  invariant_zpow maxDiff4V1 maxDiff4V1_map p n
/-- Shift-equivalent initial vectors have the same Barbeau–Tanny first integral `maxDiff4V1`. -/
theorem MaxDiff4Equiv.maxDiff4V1_eq {p q : EuclideanSpace ℝ (Fin 4)} (h : MaxDiff4Equiv p q) :
    maxDiff4V1 p = maxDiff4V1 q := by
  rcases maxDiff4Equiv_iff_exists_zpow_eq.mp h with ⟨k, rfl⟩; exact (maxDiff4V1_zpow p k).symm
/-- On non-negative tuples, `maxDiff4V1 p = max (max (max (p 0) (p 1)) (p 2)) (p 3)`. -/
theorem maxDiff4V1_eq_max_of_nonneg {p : EuclideanSpace ℝ (Fin 4)}
    (h0 : 0 ≤ p 0) (h1 : 0 ≤ p 1) (h2 : 0 ≤ p 2) (h3 : 0 ≤ p 3) :
    maxDiff4V1 p = max (max (max (p 0) (p 1)) (p 2)) (p 3) := by
  rw [maxDiff4V1_def, max_eq_right h0, max_eq_left (neg_nonpos.mpr h0),
    max_eq_left (neg_nonpos.mpr h1), max_eq_left (neg_nonpos.mpr h2),
    max_eq_left (neg_nonpos.mpr h3)]; ring
/-- On non-negative tuples dominated by `p 0`, `maxDiff4V1 p = p 0`. -/
theorem maxDiff4V1_eq_first_of_nonneg {p : EuclideanSpace ℝ (Fin 4)}
    (h01 : p 0 ≥ p 1) (h02 : p 0 ≥ p 2) (h03 : p 0 ≥ p 3)
    (h1 : p 1 ≥ 0) (h2 : p 2 ≥ 0) (h3 : p 3 ≥ 0) : maxDiff4V1 p = p 0 := by
  rw [maxDiff4V1_eq_max_of_nonneg (h1.trans h01) h1 h2 h3]
  exact le_antisymm (max_le (max_le (max_le le_rfl h01) h02) h03)
    (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
/-- Coordinatewise bound `|p 0| ≤ maxDiff4V1 p` for all `p : EuclideanSpace ℝ (Fin 4)`. -/
theorem abs_le_maxDiff4V1 (p : EuclideanSpace ℝ (Fin 4)) : |p 0| ≤ maxDiff4V1 p := by
  rw [maxDiff4V1_eq_maxDiffLyapunov]; exact Dynamics.abs_le_maxDiffLyapunov p.ofLp 0
/-- Global forward orbit bound: `|maxDiff4Orbit p n| ≤ maxDiff4V1 p` for all `n : ℕ`. -/
theorem abs_maxDiff4Orbit_le_V1 (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    |maxDiff4Orbit p n| ≤ maxDiff4V1 p := by
  simpa only [maxDiff4Orbit_def, maxDiff4V1_iterate] using
    abs_le_maxDiff4V1 (maxDiff4Homeomorph^[n] p)
/-- Global bilateral orbit bound: `|maxDiff4BiOrbit p n| ≤ maxDiff4V1 p` for all `n : ℤ`. -/
theorem abs_maxDiff4BiOrbit_le_V1 (p : EuclideanSpace ℝ (Fin 4)) (n : ℤ) :
    |maxDiff4BiOrbit p n| ≤ maxDiff4V1 p := by
  simpa only [maxDiff4BiOrbit_def, maxDiff4V1_zpow] using
    abs_le_maxDiff4V1 ((maxDiff4Homeomorph.toEquiv ^ n) p)
private lemma exists_fin_four_eq_V1_of_nonneg {q : EuclideanSpace ℝ (Fin 4)}
    (h0 : 0 ≤ q 0) (h1 : 0 ≤ q 1) (h2 : 0 ≤ q 2) (h3 : 0 ≤ q 3) :
    ∃ r : Fin 4, maxDiff4Orbit q r = maxDiff4V1 q := by
  rw [maxDiff4V1_eq_max_of_nonneg h0 h1 h2 h3]
  rcases max_choice (max (max (q 0) (q 1)) (q 2)) (q 3) with h012 | h3'
  · rw [h012]; rcases max_choice (max (q 0) (q 1)) (q 2) with h01 | h2'
    · rw [h01]; rcases max_choice (q 0) (q 1) with h0' | h1' <;>
        [exact ⟨0, h0'.symm⟩; exact ⟨1, h1'.symm⟩]
    · exact ⟨2, h2'.symm⟩
  · exact ⟨3, h3'.symm⟩
private lemma nonneg_iterate_four_of_first_neg {q : EuclideanSpace ℝ (Fin 4)} (hq : q 0 < 0) :
    let r := maxDiff4Homeomorph^[4] q
    0 ≤ r 0 ∧ 0 ≤ r 1 ∧ 0 ≤ r 2 ∧ 0 ≤ r 3 := by
  intro r; rcases maxDiff4Homeomorph_iterate_coords q 4 with ⟨c0, c1, c2, c3⟩
  have hr0_eq : r 0 = max (max (max (q 3) (q 2)) (q 1)) 0 - q 0 :=
    c0.trans (maxDiff4Orbit_add_four q 0)
  have hr0_0 : 0 ≤ r 0 := by linarith [le_max_right (max (max (q 3) (q 2)) (q 1)) 0]
  have hr0_1 : q 1 ≤ r 0 := by
    linarith [le_max_of_le_left (c := 0) (le_max_right (max (q 3) (q 2)) (q 1))]
  have hr0_2 : q 2 ≤ r 0 := by
    linarith [le_max_of_le_left (c := 0) (le_max_of_le_left (c := q 1) (le_max_right (q 3) (q 2)))]
  have hr0_3 : q 3 ≤ r 0 := by
    linarith [le_max_of_le_left (c := 0) (le_max_of_le_left (c := q 1) (le_max_left (q 3) (q 2)))]
  have hr1_eq : r 1 = max (max (max (r 0) (q 3)) (q 2)) 0 - q 1 := by
    have h5 := maxDiff4Orbit_add_four q 1; rw [← c1, ← c0] at h5; exact h5
  have hr1_0 : 0 ≤ r 1 := by
    linarith [le_max_of_le_left (c := 0) (le_max_of_le_left (c := q 2) (le_max_left (r 0) (q 3)))]
  have hr2_eq : r 2 = max (max (max (r 1) (r 0)) (q 3)) 0 - q 2 := by
    have h6 := maxDiff4Orbit_add_four q 2; rw [← c2, ← c1, ← c0] at h6; exact h6
  have hr2_0 : 0 ≤ r 2 := by
    linarith [le_max_of_le_left (c := 0) (le_max_of_le_left (c := q 3) (le_max_right (r 1) (r 0)))]
  have hr3_eq : r 3 = max (max (max (r 2) (r 1)) (r 0)) 0 - q 3 := by
    have h7 := maxDiff4Orbit_add_four q 3; rw [← c3, ← c2, ← c1, ← c0] at h7; exact h7
  exact ⟨hr0_0, hr1_0, hr2_0,
    by linarith [le_max_of_le_left (c := 0) (le_max_right (max (r 2) (r 1)) (r 0))]⟩
/-- `maxDiff4V1 p` is attained as a forward orbit value within the first `12` terms. -/
theorem exists_fin_twelve_maxDiff4Orbit_eq_V1 (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ j : Fin 12, maxDiff4Orbit p j = maxDiff4V1 p := by
  by_cases h : ∃ i : Fin 4, p i < 0
  · rcases h with ⟨i, hi⟩
    have hi' : (maxDiff4Homeomorph^[i.val] p) 0 < 0 := by fin_cases i <;> exact hi
    rcases nonneg_iterate_four_of_first_neg hi' with ⟨h0, h1, h2, h3⟩
    rcases exists_fin_four_eq_V1_of_nonneg h0 h1 h2 h3 with ⟨r, hr⟩
    refine ⟨⟨r.val + (4 + i.val), by omega⟩, ?_⟩
    rw [← maxDiff4Orbit_iterate p (4 + i.val) r.val, Function.iterate_add_apply, hr,
      maxDiff4V1_iterate, maxDiff4V1_iterate]
  · push Not at h
    rcases exists_fin_four_eq_V1_of_nonneg (h 0) (h 1) (h 2) (h 3) with ⟨r, hr⟩
    exact ⟨⟨r.val, by omega⟩, hr⟩
/-- Csörnyei–Laczkovich `12`-step bound: `|x_n| ≤ max_{0 ≤ j < 12} |x_j|` for all `n : ℕ`. -/
theorem abs_maxDiff4Orbit_le_sup_twelve (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    |maxDiff4Orbit p n| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 12 ↦ |maxDiff4Orbit p j|) := by
  rcases exists_fin_twelve_maxDiff4Orbit_eq_V1 p with ⟨j, hj⟩
  calc |maxDiff4Orbit p n| ≤ maxDiff4V1 p := abs_maxDiff4Orbit_le_V1 p n
    _ = |maxDiff4Orbit p j| := by rw [hj, abs_of_nonneg (maxDiff4V1_nonneg p)]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 12 ↦ |maxDiff4Orbit p i|) :=
        Finset.le_sup' (fun i : Fin 12 ↦ |maxDiff4Orbit p i|) (Finset.mem_univ j)
/-- `maxDiff4V1 p` is the greatest element of `Set.range (maxDiff4Orbit p)`. -/
theorem isGreatest_range_maxDiff4Orbit_V1 (p : EuclideanSpace ℝ (Fin 4)) :
    IsGreatest (Set.range (maxDiff4Orbit p)) (maxDiff4V1 p) := by
  rcases exists_fin_twelve_maxDiff4Orbit_eq_V1 p with ⟨j, hj⟩
  exact ⟨⟨j.val, hj⟩, fun _ ⟨n, hn⟩ ↦ hn ▸ (le_abs_self _).trans (abs_maxDiff4Orbit_le_V1 p n)⟩
/-- `maxDiff4V1 p` is the greatest element of `Set.range fun n ↦ |maxDiff4Orbit p n|`. -/
theorem isGreatest_range_abs_maxDiff4Orbit_V1 (p : EuclideanSpace ℝ (Fin 4)) :
    IsGreatest (Set.range fun n ↦ |maxDiff4Orbit p n|) (maxDiff4V1 p) := by
  rcases exists_fin_twelve_maxDiff4Orbit_eq_V1 p with ⟨j, hj⟩
  exact ⟨⟨j.val, by dsimp only; rw [hj, abs_of_nonneg (maxDiff4V1_nonneg p)]⟩,
    fun _ ⟨n, hn⟩ ↦ hn ▸ abs_maxDiff4Orbit_le_V1 p n⟩
/-- The supremum `sSup (Set.range (maxDiff4Orbit p))` equals `maxDiff4V1 p`. -/
theorem sSup_range_maxDiff4Orbit_eq_V1 (p : EuclideanSpace ℝ (Fin 4)) :
    sSup (Set.range (maxDiff4Orbit p)) = maxDiff4V1 p :=
  (isGreatest_range_maxDiff4Orbit_V1 p).csSup_eq
/-- When `q 0 = maxDiff4V1 q`, all coordinates of `q` are non-negative and dominated by `q 0`. -/
theorem nonneg_coords_of_first_eq_V1 {q : EuclideanSpace ℝ (Fin 4)} (hq : q 0 = maxDiff4V1 q) :
    0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ 0 ≤ q 3 ∧ q 1 ≤ q 0 ∧ q 2 ≤ q 0 ∧ q 3 ≤ q 0 := by
  have hq0 : 0 ≤ q 0 := hq.symm ▸ maxDiff4V1_nonneg q
  set A := max (max (max (max 0 (q 0)) (q 1)) (q 2)) (q 3)
  have hA0 : q 0 ≤ A :=
    (le_max_right 0 (q 0)).trans (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))
  have hA1 : q 1 ≤ A := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hA2 : q 2 ≤ A := le_max_of_le_left (le_max_right _ _)
  have hA3 : q 3 ≤ A := le_max_right _ _
  have hsum : A + max 0 (-q 0) + max 0 (-q 1) + max 0 (-q 2) + max 0 (-q 3) = q 0 :=
    (maxDiff4V1_def q).symm.trans hq.symm
  have b0 := le_max_left 0 (-q 0); have b1 := le_max_left 0 (-q 1)
  have b2 := le_max_left 0 (-q 2); have b3 := le_max_left 0 (-q 3)
  have n1 := le_max_right 0 (-q 1); have n2 := le_max_right 0 (-q 2)
  have n3 := le_max_right 0 (-q 3)
  exact ⟨hq0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
/-- When `q 0` is greatest in `Set.range (maxDiff4Orbit q)`, `0 ≤ q 1, q 2, q 3 ≤ q 0`. -/
theorem nonneg_coords_of_isGreatest_first {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsGreatest (Set.range (maxDiff4Orbit q)) (q 0)) :
    0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ 0 ≤ q 3 ∧ q 1 ≤ q 0 ∧ q 2 ≤ q 0 ∧ q 3 ≤ q 0 :=
  nonneg_coords_of_first_eq_V1 (hq.unique (isGreatest_range_maxDiff4Orbit_V1 q))
/-- Explicit `Fin 12` canonical-maximum shift reduction for `p : EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_fin_twelve_iterate_first_isGreatest (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ j : Fin 12,
      let q := maxDiff4Homeomorph^[j.val] p
      MaxDiff4Equiv p q ∧ IsGreatest (Set.range (maxDiff4Orbit p)) (q 0) ∧
        IsGreatest (Set.range (maxDiff4Orbit q)) (q 0) ∧ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ 0 ≤ q 3 ∧
        q 1 ≤ q 0 ∧ q 2 ≤ q 0 ∧ q 3 ≤ q 0 := by
  rcases exists_fin_twelve_maxDiff4Orbit_eq_V1 p with ⟨j, hj⟩
  refine ⟨j, ?_⟩; set q := maxDiff4Homeomorph^[j.val] p
  have hq0_p : q 0 = maxDiff4V1 p := hj
  have hq0_q : q 0 = maxDiff4V1 q := by rw [maxDiff4V1_iterate]; exact hj
  rcases nonneg_coords_of_first_eq_V1 hq0_q with ⟨h0, h1, h2, h3, h10, h20, h30⟩
  exact ⟨maxDiff4Equiv_iterate p j.val, hq0_p ▸ isGreatest_range_maxDiff4Orbit_V1 p,
    hq0_q ▸ isGreatest_range_maxDiff4Orbit_V1 q, h0, h1, h2, h3, h10, h20, h30⟩
/-- Every `p` is shift-equivalent to `q` with `q 0` greatest in the orbit and `0 ≤ q i ≤ q 0`. -/
theorem exists_equiv_first_isGreatest (p : EuclideanSpace ℝ (Fin 4)) :
    ∃ q : EuclideanSpace ℝ (Fin 4),
      MaxDiff4Equiv p q ∧ IsGreatest (Set.range (maxDiff4Orbit p)) (q 0) ∧
        IsGreatest (Set.range (maxDiff4Orbit q)) (q 0) ∧ 0 ≤ q 0 ∧ 0 ≤ q 1 ∧ 0 ≤ q 2 ∧ 0 ≤ q 3 ∧
        q 1 ≤ q 0 ∧ q 2 ≤ q 0 ∧ q 3 ≤ q 0 := by
  rcases exists_fin_twelve_iterate_first_isGreatest p with ⟨j, hj⟩
  exact ⟨maxDiff4Homeomorph^[j.val] p, hj⟩
private lemma bounded_range_maxDiff4Homeomorph_iterate (p : EuclideanSpace ℝ (Fin 4)) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ maxDiff4Homeomorph^[n] p) := by
  refine (Metric.isBounded_closedBall (x := 0) (r := 2 * maxDiff4V1 p)).subset ?_
  rintro _ ⟨n, rfl⟩; dsimp only; rw [Metric.mem_closedBall, dist_zero_right]
  rcases maxDiff4Homeomorph_iterate_coords p n with ⟨c0, c1, c2, c3⟩
  have hsq_coord : ∀ k : ℕ, maxDiff4Orbit p k ^ 2 ≤ maxDiff4V1 p ^ 2 := fun k ↦ by
    rw [← sq_abs]; refine sq_le_sq.mpr ?_
    rw [abs_abs, abs_of_nonneg (maxDiff4V1_nonneg p)]; exact abs_maxDiff4Orbit_le_V1 p k
  have hsq : ‖maxDiff4Homeomorph^[n] p‖ ^ 2 ≤ (2 * maxDiff4V1 p) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, c0, c1, c2, c3]
    linarith [hsq_coord n, hsq_coord (n + 1), hsq_coord (n + 2), hsq_coord (n + 3)]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg zero_le_two (maxDiff4V1_nonneg p))).2
/-- `maxDiff4AccPts p` equals the coordinate-`0` projection of the `ω`-limit set of `F^[n] p`. -/
theorem maxDiff4AccPts_eq_image_omegaLimit (p : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4AccPts p =
      (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) ''
        {q | MapClusterPt q Filter.atTop (fun n ↦ maxDiff4Homeomorph^[n] p)} := by
  ext a; constructor
  · intro ha
    rcases mem_maxDiff4AccPts_iff_exists_strictMono.mp ha with ⟨φ, hφ, hφ_lim⟩
    obtain ⟨q, _, ψ, hψ, hψ_lim⟩ :=
      tendsto_subseq_of_bounded (bounded_range_maxDiff4Homeomorph_iterate p)
        (x := fun k ↦ maxDiff4Homeomorph^[φ k] p) (fun k ↦ ⟨φ k, rfl⟩)
    have hq_cl : MapClusterPt q Filter.atTop (fun n ↦ maxDiff4Homeomorph^[n] p) :=
      hψ_lim.mapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop
    have hq0_lim :
        Filter.Tendsto (fun k ↦ maxDiff4Orbit p (φ (ψ k))) Filter.atTop (nhds (q 0)) :=
      (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hψ_lim
    exact ⟨q, hq_cl, tendsto_nhds_unique hq0_lim (hφ_lim.comp hψ.tendsto_atTop)⟩
  · rintro ⟨q, hq, rfl⟩
    exact (PiLp.continuous_apply 2 _ 0).continuousAt.mapClusterPt hq.clusterPt
/-- Compactness of `maxDiff4AccPts p` in `ℝ`. -/
theorem isCompact_maxDiff4AccPts (p : EuclideanSpace ℝ (Fin 4)) : IsCompact (maxDiff4AccPts p) :=
  (isCompact_Icc (a := -maxDiff4V1 p) (b := maxDiff4V1 p)).of_isClosed_subset
    isClosed_setOfPred_clusterPt fun _ ha ↦ isClosed_Icc.mem_of_mapClusterPt ha
      (Filter.Eventually.of_forall fun n ↦ abs_le.mp (abs_maxDiff4Orbit_le_V1 p n))
/-- Nonemptiness of `maxDiff4AccPts p` for every initial vector `p : EuclideanSpace ℝ (Fin 4)`. -/
theorem maxDiff4AccPts_nonempty (p : EuclideanSpace ℝ (Fin 4)) : (maxDiff4AccPts p).Nonempty := by
  obtain ⟨a, _, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-maxDiff4V1 p) (maxDiff4V1 p))
      (x := maxDiff4Orbit p) (fun n ↦ abs_le.mp (abs_maxDiff4Orbit_le_V1 p n))
  exact ⟨a, mem_maxDiff4AccPts_iff_exists_strictMono.mpr ⟨φ, hφ, hlim⟩⟩
end FirstIntegralAndBoundedness
end Papers.arxiv_2306_12061
