module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengminjie Chen, Donglei Du, Wenguo Yang,
   Dachuan Xu, Suixiang Gao, "Continuous Non-monotone DR-submodular Maximization with
   Down-closed Convex Constraint", arXiv:2307.09616 (v3), https://arxiv.org/abs/2307.09616.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09616.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary Points in the Reduced Feasible Domain and the 0.309 Approximation Guarantee

Continuous-domain analysis of first-order stationary points and approximate Frank-Wolfe stationary
points in the reduced feasible domain `P ∩ [0, m]^n` for non-monotone continuous DR-submodular
maximization (`arXiv:2307.09616v3`, Section 3.2), proved under standard Lean axioms.

Eliminating multilinear and Lovász extension arguments, the analysis uses only continuous
DR-submodularity, directional concavity, and lattice submodularity on `[0, 1]^n` to establish the
`((√5 - 1) / 4) > 0.309` approximation ratio on `P ∩ [0, (3 - √5) / 2]^n`.

## Main declarations

- **Reduced domain, boundary coordinates, and projection vector**:
  `reducedDomain`, `isDownClosed_reducedDomain`, `isDownClosedConvexDomain_reducedDomain`,
  `boundaryCoordSet`, `reducedProjVec`, `reducedProjVec_mem_unitCube`, `inf_reducedProjVec_mem`,
  `le_reducedProjVec_of_mem_reducedBox`.
- **Projected stationary lattice inequality and interior stationarity**:
  `reduced_stationary_two_mul_ge_sup_add_inf`,
  `IsStationaryPoint.of_mem_interior_reducedDomain`.
- **Shifted auxiliary function and join lower bound**:
  `shiftedAuxFn`, `isDRSubmodularOn_shiftedAuxFn`, `monotoneOn_shiftedAuxFn`,
  `shiftedAuxFn_nonneg`, `reduced_stationary_sup_proj_ge`.
- **Meet lower bound**: `reduced_stationary_inf_proj_ge`.
- **Golden threshold and `0.309` approximation guarantees**:
  `goldenBound`, `goldenBound_mem_Icc`, `one_sub_goldenBound_sq`,
  `two_sub_mul_goldenBound_div_two`, `gt_0309_golden_ratio`,
  `reduced_stationary_general_m_bound`, `reduced_stationary_golden_eps`,
  `reduced_stationary_approx_0309_eps`, `reduced_stationary_golden`,
  `reduced_stationary_approx_0309`.
- **Approximate Frank-Wolfe stationarity and joint non-vacuity witness**:
  `IsApproxStationaryPoint`, `reduced_approx_stationary_two_mul_ge_sup_add_inf`,
  `reduced_approx_stationary_general_m_bound`, `reduced_approx_stationary_golden`,
  `reduced_approx_stationary_approx_0309`, `reduced_approx_stationary_approx_0309_of_sq`,
  `exists_reduced_stationary_0309_witness`.

## Source correspondence

- `sample.tex`, Section `\label{subsection 3.2}`:
  - Reduced domain and projection setup (lines 360, 369--371): `reducedDomain`,
    `boundaryCoordSet`, `reducedProjVec`, `reducedProjVec_mem_unitCube`, `inf_reducedProjVec_mem`,
    `le_reducedProjVec_of_mem_reducedBox`.
  - Lemma `\label{lemma 10}` (lines 369--374): `reduced_stationary_two_mul_ge_sup_add_inf`.
  - Lemma `\label{lemma 11}` and shifted function `G` (lines 379--420): `shiftedAuxFn`,
    `isDRSubmodularOn_shiftedAuxFn`, `monotoneOn_shiftedAuxFn`, `shiftedAuxFn_nonneg`,
    `reduced_stationary_sup_proj_ge`.
  - Lemma `\label{lemma 12}` (lines 423--439): `reduced_stationary_inf_proj_ge`.
  - Theorem `\label{thm:0.309}` (lines 443--458): `goldenBound`,
    `reduced_stationary_general_m_bound`, `reduced_stationary_golden_eps`,
    `reduced_stationary_approx_0309_eps`, `reduced_stationary_golden`,
    `reduced_stationary_approx_0309`.
  - Approximate Frank-Wolfe stationary points and interior stationarity discussion
    (lines 460--462): `IsApproxStationaryPoint`,
    `reduced_approx_stationary_two_mul_ge_sup_add_inf`, `reduced_approx_stationary_approx_0309`,
    `reduced_approx_stationary_approx_0309_of_sq`,
    `IsStationaryPoint.of_mem_interior_reducedDomain`.
-/

public section

namespace Papers.arxiv_2307_09616

open scoped BigOperators

/-! ### Reduced feasible domain, boundary coordinate set, and projection vector -/

/-- The reduced feasible domain `P ∩ [0, m]^n` obtained by intersecting `P` with
`reducedBox n m`. -/
def reducedDomain {n : ℕ} (P : Set (Fin n → ℝ)) (m : ℝ) : Set (Fin n → ℝ) :=
  P ∩ reducedBox n m

/-- Unfolding equation for `reducedDomain`. -/
theorem reducedDomain_def {n : ℕ} (P : Set (Fin n → ℝ)) (m : ℝ) :
    reducedDomain P m = P ∩ reducedBox n m := by rfl

/-- Membership in `reducedDomain P m` means `x ∈ P`, `0 ≤ x`, and `∀ i, x i ≤ m`. -/
@[simp]
theorem mem_reducedDomain_iff {n : ℕ} {P : Set (Fin n → ℝ)} {m : ℝ} {x : Fin n → ℝ} :
    x ∈ reducedDomain P m ↔ x ∈ P ∧ 0 ≤ x ∧ ∀ i, x i ≤ m := by
  simp [reducedDomain_def]

/-- Characterization of `reducedDomain P m` as the intersection of `P` and `reducedBox n m`. -/
theorem mem_reducedDomain_iff_mem_reducedBox {n : ℕ} {P : Set (Fin n → ℝ)} {m : ℝ}
    {x : Fin n → ℝ} :
    x ∈ reducedDomain P m ↔ x ∈ P ∧ x ∈ reducedBox n m := by rfl

/-- If `P` is down-closed, then `reducedDomain P m` is down-closed for every `m : ℝ`. -/
theorem isDownClosed_reducedDomain {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (m : ℝ) : IsDownClosed (reducedDomain P m) :=
  hP.inter_reducedBox m

/-- If `P` is a down-closed convex domain and `0 ≤ m`, then `reducedDomain P m` is a down-closed
convex domain. -/
theorem isDownClosedConvexDomain_reducedDomain {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosedConvexDomain P) {m : ℝ} (hm : 0 ≤ m) :
    IsDownClosedConvexDomain (reducedDomain P m) :=
  hP.inter_reducedBox hm

/-- The boundary-near coordinate set `A = {i ∈ Fin n | m - ε ≤ x i}` of coordinates within `ε` of
the upper threshold `m`. -/
noncomputable def boundaryCoordSet {n : ℕ} (x : Fin n → ℝ) (m ε : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ m - ε ≤ x i)

/-- Unfolding equation for `boundaryCoordSet`. -/
theorem boundaryCoordSet_def {n : ℕ} (x : Fin n → ℝ) (m ε : ℝ) :
    boundaryCoordSet x m ε = Finset.univ.filter (fun i ↦ m - ε ≤ x i) := by rfl

/-- Coordinate membership in `boundaryCoordSet x m ε`. -/
@[simp]
theorem mem_boundaryCoordSet_iff {n : ℕ} {x : Fin n → ℝ} {m ε : ℝ} {i : Fin n} :
    i ∈ boundaryCoordSet x m ε ↔ m - ε ≤ x i := by
  simp [boundaryCoordSet_def]

/-- Coordinatewise projection threshold vector `w` equal to `m` on coordinates with
`m - ε ≤ x i` and `1` elsewhere. -/
noncomputable def reducedProjVec {n : ℕ} (x : Fin n → ℝ) (m ε : ℝ) : Fin n → ℝ :=
  fun i ↦ if m - ε ≤ x i then m else 1

/-- Unfolding equation for `reducedProjVec`. -/
theorem reducedProjVec_def {n : ℕ} (x : Fin n → ℝ) (m ε : ℝ) :
    reducedProjVec x m ε = fun i ↦ if m - ε ≤ x i then m else 1 := by rfl

/-- Coordinate evaluation of `reducedProjVec`. -/
@[simp]
theorem reducedProjVec_apply {n : ℕ} (x : Fin n → ℝ) (m ε : ℝ) (i : Fin n) :
    reducedProjVec x m ε i = if m - ε ≤ x i then m else 1 := by rfl

/-- When `m ∈ [0, 1]`, `reducedProjVec x m ε` belongs to `unitCube n`. -/
theorem reducedProjVec_mem_unitCube {n : ℕ} {x : Fin n → ℝ} {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) :
    reducedProjVec x m ε ∈ unitCube n := by
  rw [mem_unitCube_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    (simp only [Pi.zero_apply, Pi.one_apply, reducedProjVec_apply];
     split_ifs <;> linarith [hm.1, hm.2])

/-- On a down-closed set `P`, meeting `z ∈ P` with `reducedProjVec x m ε` (`m ∈ [0, 1]`) stays in
`P`. -/
theorem inf_reducedProjVec_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {z : Fin n → ℝ} (hz : z ∈ P) (x : Fin n → ℝ) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (ε : ℝ) :
    z ⊓ reducedProjVec x m ε ∈ P :=
  hP.inf_mem_left hz (mem_unitCube_iff.mp (reducedProjVec_mem_unitCube hm ε)).1

/-- Every `x ∈ reducedBox n m` with `m ≤ 1` satisfies `x ≤ reducedProjVec x m ε`. -/
theorem le_reducedProjVec_of_mem_reducedBox {n : ℕ} {x : Fin n → ℝ} {m : ℝ}
    (hx : x ∈ reducedBox n m) (hm : m ≤ 1) (ε : ℝ) :
    x ≤ reducedProjVec x m ε := fun i ↦ by
  have hxi : x i ≤ m := (mem_reducedBox_iff.mp hx).2 i
  simp only [reducedProjVec_apply]
  split_ifs <;> linarith

/-! ### Projected stationary lattice inequality and interior stationarity -/

private lemma convex_comb_mem_reducedDomain {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {m ε : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    {x z : Fin n → ℝ} (hx : x ∈ reducedDomain P m) (hz : z ∈ P)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (ht_bound : ∀ i, x i < m - ε → t ≤ m - x i) :
    (1 - t) • x + t • (z ⊓ reducedProjVec x m ε) ∈ reducedDomain P m := by
  set z' : Fin n → ℝ := z ⊓ reducedProjVec x m ε
  have hxP : x ∈ P := (mem_reducedDomain_iff.mp hx).1
  have hx0 : 0 ≤ x := (mem_reducedDomain_iff.mp hx).2.1
  have hxm : ∀ i, x i ≤ m := (mem_reducedDomain_iff.mp hx).2.2
  have hz'P : z' ∈ P := inf_reducedProjVec_mem hP hz x hm ε
  have hz'_cube : z' ∈ unitCube n := hP.subset_unitCube hz'P
  have hz'0 : 0 ≤ z' := (mem_unitCube_iff.mp hz'_cube).1
  have hz'1 : z' ≤ 1 := (mem_unitCube_iff.mp hz'_cube).2
  have ht0 : 0 ≤ t := ht.1.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [mem_reducedDomain_iff]
  refine ⟨hconv hxP hz'P h1t ht0 (sub_add_cancel 1 t), fun i ↦ ?_, fun i ↦ ?_⟩
  · have hxi0 : 0 ≤ x i := hx0 i
    have hzi0 : 0 ≤ z' i := hz'0 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    nlinarith
  · have hxi0 : 0 ≤ x i := hx0 i
    have hzi1 : z' i ≤ 1 := hz'1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : m - ε ≤ x i
    · have hz'm : z' i ≤ m := by
        have hw : reducedProjVec x m ε i = m := by simp [hi]
        exact (inf_le_right (a := z i) (b := reducedProjVec x m ε i)).trans_eq hw
      nlinarith [hxm i]
    · push Not at hi
      have htb : t ≤ m - x i := ht_bound i hi
      nlinarith

private lemma exists_step_mem_reducedDomain {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {m ε : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    {x z : Fin n → ℝ} (hx : x ∈ reducedDomain P m) (hz : z ∈ P) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) • x + t • (z ⊓ reducedProjVec x m ε) ∈ reducedDomain P m := by
  classical
  let B : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i < m - ε)
  by_cases hB : B.Nonempty
  · let t : ℝ := min 1 (B.inf' hB (fun i ↦ m - x i))
    have hinf_pos : 0 < B.inf' hB (fun i ↦ m - x i) := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hlt : x i < m - ε := (Finset.mem_filter.mp hi).2
      linarith
    have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one hinf_pos, min_le_left _ _⟩
    refine ⟨t, ht, convex_comb_mem_reducedDomain hP hconv hm hx hz ht fun i hi ↦ ?_⟩
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (min_le_right _ _).trans (Finset.inf'_le (fun j ↦ m - x j) hiB)
  · rw [Finset.not_nonempty_iff_eq_empty] at hB
    refine ⟨1, ⟨zero_lt_one, le_rfl⟩,
      convex_comb_mem_reducedDomain hP hconv hm hx hz ⟨zero_lt_one, le_rfl⟩ fun i hi ↦ ?_⟩
    have hiB : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hB] at hiB
    exact False.elim (Finset.notMem_empty i hiB)

private lemma sup_inf_le_two_mul_add_dotProduct {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x y : Fin n → ℝ}
    (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) (hdiff : DifferentiableAt ℝ F x) :
    F (x ⊓ y) + F (x ⊔ y) ≤ 2 * F x + dotProduct (gradVec F x) (y - x) := by
  rw [unitCube_def] at hf hcont hx hy
  have hsup : x ⊔ y ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩
  have hinf : x ⊓ y ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨le_inf hx.1 hy.1, inf_le_of_left_le hx.2⟩
  have hup := drSubmodular_sub_le_dotProduct_gradVec_of_le hf hcont hx hsup le_sup_left hdiff
  have hdn := drSubmodular_sub_le_dotProduct_gradVec_of_ge hf hcont hx hinf inf_le_left hdiff
  have hsum : (x ⊔ y - x) + (x ⊓ y - x) = y - x := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Pi.inf_apply]
    linarith [max_add_min (x i) (y i)]
  have hdot : dotProduct (gradVec F x) (x ⊔ y - x) + dotProduct (gradVec F x) (x ⊓ y - x) =
      dotProduct (gradVec F x) (y - x) := by
    rw [← dotProduct_add, hsum]
  linarith

/-- Projected stationary lattice inequality on `reducedDomain P m`: for a stationary point `x` of
a continuous DR-submodular function `F` over `reducedDomain P m` (`m ∈ [0, 1]`, `0 ≤ ε`) and any
`z ∈ P` with projection `z' = z ⊓ reducedProjVec x m ε`,
`F (x ⊓ z') + F (x ⊔ z') ≤ 2 * F x`. -/
theorem reduced_stationary_two_mul_ge_sup_add_inf {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) (hconv : Convex ℝ P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x z : Fin n → ℝ}
    (hstat : IsStationaryPoint (reducedDomain P m) F x)
    (hdiff : DifferentiableAt ℝ F x) (hz : z ∈ P) :
    F (x ⊓ (z ⊓ reducedProjVec x m ε)) + F (x ⊔ (z ⊓ reducedProjVec x m ε)) ≤ 2 * F x := by
  let z' : Fin n → ℝ := z ⊓ reducedProjVec x m ε
  have hx_red : x ∈ reducedDomain P m := hstat.mem
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube (mem_reducedDomain_iff.mp hx_red).1
  have hz'_cube : z' ∈ unitCube n := hP.subset_unitCube (inf_reducedProjVec_mem hP hz x hm ε)
  have hbase := sup_inf_le_two_mul_add_dotProduct hf hcont hx_cube hz'_cube hdiff
  obtain ⟨t, ht, hcomb_mem⟩ := exists_step_mem_reducedDomain hP hconv hm hε hx_red hz
  have hsub : (1 - t) • x + t • z' - x = t • (z' - x) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvar := hstat.dotProduct_le_zero hcomb_mem
  rw [hsub, dotProduct_smul, smul_eq_mul] at hvar
  have hdot_le : dotProduct (gradVec F x) (z' - x) ≤ 0 :=
    nonpos_of_mul_nonpos_right hvar ht.1
  linarith

/-- Any stationary point lying in the topological interior of `reducedDomain P m` is also a
stationary point on all of `P`. -/
theorem IsStationaryPoint.of_mem_interior_reducedDomain {n : ℕ} {P : Set (Fin n → ℝ)}
    {m : ℝ} {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hint : x ∈ interior (reducedDomain P m))
    (hstat : IsStationaryPoint (reducedDomain P m) F x) :
    IsStationaryPoint P F x := by
  have hx_red : x ∈ reducedDomain P m := interior_subset hint
  rw [isStationaryPoint_iff]
  refine ⟨(mem_reducedDomain_iff.mp hx_red).1, fun y _ ↦ ?_⟩
  have hcont_line : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) := by fun_prop
  have h0 : (fun t : ℝ ↦ (1 - t) • x + t • y) 0 ∈ interior (reducedDomain P m) := by
    simpa using hint
  have hev : ∀ᶠ t : ℝ in nhds 0, (1 - t) • x + t • y ∈ interior (reducedDomain P m) :=
    hcont_line.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  let t : ℝ := min (1 / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hr)
  have ht_lt_r : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr)
  have hmem : (1 - t) • x + t • y ∈ reducedDomain P m := interior_subset (hball ht_lt_r)
  have hsub : (1 - t) • x + t • y - x = t • (y - x) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hvar := hstat.dotProduct_le_zero hmem
  rw [hsub, dotProduct_smul, smul_eq_mul] at hvar
  exact nonpos_of_mul_nonpos_right hvar ht_pos

/-! ### Shifted auxiliary function and join lower bound -/

/-- The shifted auxiliary function `G(y) = F(x*_{Aᶜ} + y) - F(x*_{Aᶜ})` on `[0, x*_A]`. -/
def shiftedAuxFn {n : ℕ} (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    (xStar y : Fin n → ℝ) : ℝ :=
  F (coordRestrict Aᶜ xStar + y) - F (coordRestrict Aᶜ xStar)

/-- Unfolding equation for `shiftedAuxFn`. -/
theorem shiftedAuxFn_def {n : ℕ} (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    (xStar : Fin n → ℝ) :
    shiftedAuxFn F A xStar =
      fun y ↦ F (coordRestrict Aᶜ xStar + y) - F (coordRestrict Aᶜ xStar) := by rfl

/-- Pointwise evaluation of `shiftedAuxFn`. -/
@[simp]
theorem shiftedAuxFn_apply {n : ℕ} (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    (xStar y : Fin n → ℝ) :
    shiftedAuxFn F A xStar y = F (coordRestrict Aᶜ xStar + y) - F (coordRestrict Aᶜ xStar) := by
  rfl

/-- `shiftedAuxFn` vanishes at `0`. -/
theorem shiftedAuxFn_zero {n : ℕ} (F : (Fin n → ℝ) → ℝ) (A : Finset (Fin n))
    (xStar : Fin n → ℝ) :
    shiftedAuxFn F A xStar 0 = 0 := by simp

/-- If `F` is DR-submodular on `unitCube n` and `xStar ∈ unitCube n`, then
`shiftedAuxFn F A xStar` is DR-submodular on `[0, coordRestrict A xStar]`. -/
theorem isDRSubmodularOn_shiftedAuxFn {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F) (A : Finset (Fin n))
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ unitCube n) :
    Optimization.IsDRSubmodularOn (Set.Icc 0 (coordRestrict A xStar))
      (shiftedAuxFn F A xStar) := by
  rw [unitCube_def] at hf
  rw [shiftedAuxFn_def]
  have hx0 : 0 ≤ xStar := (mem_unitCube_iff.mp hxStar).1
  have hx1 : xStar ≤ 1 := (mem_unitCube_iff.mp hxStar).2
  have hca : (0 : Fin n → ℝ) ≤ coordRestrict Aᶜ xStar + 0 := by
    simpa only [add_zero] using coordRestrict_nonneg Aᶜ hx0
  have hcb : coordRestrict Aᶜ xStar + coordRestrict A xStar ≤ 1 := by
    rw [add_comm, coordRestrict_add_compl]
    exact hx1
  exact hf.shift_sub_Icc hca hcb

/-- If `xStar ∈ P` maximizes a DR-submodular function `F` over a down-closed set `P`, then
`shiftedAuxFn F A xStar` is monotone nondecreasing on `[0, coordRestrict A xStar]`. -/
theorem monotoneOn_shiftedAuxFn {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (A : Finset (Fin n)) {xStar : Fin n → ℝ} (hxStar : xStar ∈ P)
    (hopt : IsMaxOn F P xStar) :
    MonotoneOn (shiftedAuxFn F A xStar) (Set.Icc 0 (coordRestrict A xStar)) := by
  intro a ha b hb hab
  have hx_cube : xStar ∈ unitCube n := hP.subset_unitCube hxStar
  have hx0 : 0 ≤ xStar := (mem_unitCube_iff.mp hx_cube).1
  have hx1 : xStar ≤ 1 := (mem_unitCube_iff.mp hx_cube).2
  have hsum : coordRestrict Aᶜ xStar + coordRestrict A xStar = xStar := by
    rw [add_comm, coordRestrict_add_compl]
  let d : Fin n → ℝ := b - a
  let x₁ : Fin n → ℝ := coordRestrict Aᶜ xStar + a
  let y₁ : Fin n → ℝ := xStar - d
  have hd : 0 ≤ d := fun i ↦ sub_nonneg.mpr (hab i)
  have hx₁_le_y₁ : x₁ ≤ y₁ := fun i ↦ by
    have hbi : b i ≤ coordRestrict A xStar i := hb.2 i
    have hsi : coordRestrict Aᶜ xStar i + coordRestrict A xStar i = xStar i :=
      congr_fun hsum i
    simp only [x₁, y₁, d, Pi.add_apply, Pi.sub_apply]
    linarith
  have hx₁0 : 0 ≤ x₁ := fun i ↦
    add_nonneg (coordRestrict_nonneg Aᶜ hx0 i) (ha.1 i)
  have hy₁_le : y₁ ≤ xStar := fun i ↦ by
    have hdi : 0 ≤ d i := hd i
    simp only [y₁, Pi.sub_apply]
    linarith
  have hy₁_mem : y₁ ∈ P := hP.mem_of_le (hx₁0.trans hx₁_le_y₁) hy₁_le hxStar
  have hx₁_box : x₁ ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    ⟨hx₁0, (hx₁_le_y₁.trans hy₁_le).trans hx1⟩
  have hy₁_box : y₁ ∈ Set.Icc (0 : Fin n → ℝ) 1 :=
    mem_unitCube_iff.mp (hP.subset_unitCube hy₁_mem)
  have hy₁d : y₁ + d = xStar := sub_add_cancel xStar d
  have hx₁d : x₁ + d = coordRestrict Aᶜ xStar + b := by
    ext i
    simp only [x₁, d, Pi.add_apply, Pi.sub_apply]
    ring
  rw [unitCube_def] at hf
  have hstep := hf.sub_le_sub_of_nonneg_step hx₁_box hy₁_box hx₁_le_y₁ hd
    (hy₁d.symm ▸ ⟨hx0, hx1⟩)
  rw [hy₁d, hx₁d] at hstep
  have hmax : F y₁ ≤ F xStar := hopt hy₁_mem
  simp only [shiftedAuxFn_apply]
  linarith

/-- Under the optimality of `xStar ∈ P` on a down-closed set `P`, `shiftedAuxFn F A xStar` is
nonnegative throughout `[0, coordRestrict A xStar]`. -/
theorem shiftedAuxFn_nonneg {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (A : Finset (Fin n)) {xStar : Fin n → ℝ} (hxStar : xStar ∈ P)
    (hopt : IsMaxOn F P xStar) {y : Fin n → ℝ}
    (hy : y ∈ Set.Icc 0 (coordRestrict A xStar)) :
    0 ≤ shiftedAuxFn F A xStar y := by
  have h0_mem : (0 : Fin n → ℝ) ∈ Set.Icc 0 (coordRestrict A xStar) :=
    ⟨le_rfl, coordRestrict_nonneg A (hP.nonneg_of_mem hxStar)⟩
  have hle := monotoneOn_shiftedAuxFn hP hf A hxStar hopt h0_mem hy hy.1
  simpa only [shiftedAuxFn_zero] using hle

/-- Join lower bound for a feasible point `x ∈ reducedDomain P m` and projected optimal solution
`z' = xStar ⊓ reducedProjVec x m ε`:
`(1 - m) * m * F xStar + (1 - m) ^ 2 * F (coordRestrict Aᶜ xStar) ≤ F (x ⊔ z')`, where
`A = boundaryCoordSet x m ε`. -/
theorem reduced_stationary_sup_proj_ge {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hx : x ∈ reducedDomain P m) (hxStar : xStar ∈ P)
    (hopt : IsMaxOn F P xStar) (ε : ℝ) :
    (1 - m) * m * F xStar +
        (1 - m) ^ 2 * F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar) ≤
      F (x ⊔ (xStar ⊓ reducedProjVec x m ε)) := by
  let A : Finset (Fin n) := boundaryCoordSet x m ε
  let z' : Fin n → ℝ := xStar ⊓ reducedProjVec x m ε
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube (mem_reducedDomain_iff.mp hx).1
  have hxStar_cube : xStar ∈ unitCube n := hP.subset_unitCube hxStar
  have hz'_cube : z' ∈ unitCube n := hP.subset_unitCube (inf_reducedProjVec_mem hP hxStar x hm ε)
  rcases eq_or_lt_of_le hm.2 with rfl | hm_lt1
  · have hsup_cube : x ⊔ z' ∈ unitCube n :=
      mem_unitCube_iff.mpr ⟨(mem_unitCube_iff.mp hx_cube).1.trans le_sup_left,
        sup_le (mem_unitCube_iff.mp hx_cube).2 (mem_unitCube_iff.mp hz'_cube).2⟩
    have h0 := hnonneg (x ⊔ z') hsup_cube
    linarith
  · have h1m_pos : 0 < 1 - m := sub_pos.mpr hm_lt1
    have hxm : ∀ i, x i ≤ m := (mem_reducedDomain_iff.mp hx).2.2
    have hjoin := drSubmodular_sup_ge_one_sub_mul_unitCube hf hcont hnonneg hx_cube hz'_cube
      hm.1 hxm
    let u : Fin n → ℝ := coordRestrict A z'
    have hz'_decomp : coordRestrict Aᶜ xStar + u = z' := by
      ext i
      by_cases hi : i ∈ A
      · simp [u, z', hi]
      · have hnot : ¬ (m - ε ≤ x i) := by simpa [A] using hi
        have hxStar1 : xStar i ≤ 1 := (mem_unitCube_iff.mp hxStar_cube).2 i
        simp [u, z', hi, hnot, min_eq_left hxStar1]
    have hFz' : F z' = F (coordRestrict Aᶜ xStar) + shiftedAuxFn F A xStar u := by
      simp [shiftedAuxFn_apply, hz'_decomp]
    let q : Fin n → ℝ := fun i ↦ (1 - m)⁻¹ * (u i - m * coordRestrict A xStar i)
    have hq_mem : q ∈ Set.Icc 0 (coordRestrict A xStar) := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi : i ∈ A
        · have hmem : m - ε ≤ x i := (mem_boundaryCoordSet_iff.mp hi)
          have hui : u i = min (xStar i) m := by simp [u, z', hi, hmem]
          have hxi0 : 0 ≤ xStar i := (mem_unitCube_iff.mp hxStar_cube).1 i
          have hxi1 : xStar i ≤ 1 := (mem_unitCube_iff.mp hxStar_cube).2 i
          simp only [q, hui, coordRestrict_apply, hi, ↓reduceIte, Pi.zero_apply]
          refine mul_nonneg (inv_nonneg.mpr h1m_pos.le) ?_
          rcases le_total (xStar i) m with hle | hle
          · rw [min_eq_left hle]; nlinarith [hm.1]
          · rw [min_eq_right hle]; nlinarith [hm.1]
        · simp [q, u, hi]
      · by_cases hi : i ∈ A
        · have hmem : m - ε ≤ x i := (mem_boundaryCoordSet_iff.mp hi)
          have hui : u i = min (xStar i) m := by simp [u, z', hi, hmem]
          simp only [q, hui, coordRestrict_apply, hi, ↓reduceIte]
          rw [inv_mul_le_iff₀ h1m_pos]
          rcases le_total (xStar i) m with hle | hle
          · rw [min_eq_left hle]; linarith
          · rw [min_eq_right hle]; linarith
        · simp [q, u, hi]
    let d : Fin n → ℝ := coordRestrict A xStar - q
    have hd0 : 0 ≤ d := fun i ↦ sub_nonneg.mpr (hq_mem.2 i)
    have hqd : q + d = coordRestrict A xStar := add_sub_cancel q (coordRestrict A xStar)
    have hq_end : coordRestrict A xStar ∈ Set.Icc 0 (coordRestrict A xStar) :=
      ⟨coordRestrict_nonneg A (mem_unitCube_iff.mp hxStar_cube).1, le_rfl⟩
    have hq_comb : q + m • d = u := by
      ext i
      simp only [q, d, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1m_pos.ne']
      ring
    have hG_cont : ContinuousOn (shiftedAuxFn F A xStar) (Set.Icc 0 (coordRestrict A xStar)) := by
      rw [shiftedAuxFn_def]
      have hmaps : Set.MapsTo (fun y ↦ coordRestrict Aᶜ xStar + y)
          (Set.Icc 0 (coordRestrict A xStar)) (unitCube n) := fun y hy ↦ by
        rw [mem_unitCube_iff]
        have hx0 := (mem_unitCube_iff.mp hxStar_cube).1
        have hx1 := (mem_unitCube_iff.mp hxStar_cube).2
        have hsum : coordRestrict Aᶜ xStar + coordRestrict A xStar = xStar := by
          rw [add_comm, coordRestrict_add_compl]
        refine ⟨fun i ↦ add_nonneg (coordRestrict_nonneg Aᶜ hx0 i) (hy.1 i), fun i ↦ ?_⟩
        have hsi := congr_fun hsum i
        simp only [Pi.add_apply] at hsi ⊢
        linarith [hy.2 i, hx1 i]
      exact (hcont.comp (continuous_const.add continuous_id).continuousOn hmaps).sub
        continuousOn_const
    have hG_dr := isDRSubmodularOn_shiftedAuxFn hf A hxStar_cube
    have hconc := hG_dr.le_add_mul_of_mem_Icc hG_cont hq_mem hd0 (hqd.symm ▸ hq_end)
      ⟨hm.1, hm_lt1.le⟩
    rw [hqd, hq_comb] at hconc
    have hq_nonneg := shiftedAuxFn_nonneg hP hf A hxStar hopt hq_mem
    have hG_top : shiftedAuxFn F A xStar (coordRestrict A xStar) =
        F xStar - F (coordRestrict Aᶜ xStar) := by
      have hsum : coordRestrict Aᶜ xStar + coordRestrict A xStar = xStar := by
        rw [add_comm, coordRestrict_add_compl]
      simp [shiftedAuxFn_apply, hsum]
    have hGu_ge : m * (F xStar - F (coordRestrict Aᶜ xStar)) ≤ shiftedAuxFn F A xStar u := by
      rw [hG_top] at hconc
      nlinarith [h1m_pos]
    have hFz'_ge : m * F xStar + (1 - m) * F (coordRestrict Aᶜ xStar) ≤ F z' := by
      linarith [hFz', hGu_ge]
    have hmul := mul_le_mul_of_nonneg_left hFz'_ge h1m_pos.le
    linarith [hjoin, (by ring : (1 - m) * (m * F xStar + (1 - m) * F (coordRestrict Aᶜ xStar)) =
      (1 - m) * m * F xStar + (1 - m) ^ 2 * F (coordRestrict Aᶜ xStar))]

/-! ### Meet lower bound -/

/-- Meet lower bound for a feasible point `x ∈ reducedDomain P m` (`m ∈ [0, 1]`, `0 ≤ ε`) and
projected optimal solution `z' = xStar ⊓ reducedProjVec x m ε`:
`(m - ε) * (F xStar - F (coordRestrict Aᶜ xStar)) ≤ F (x ⊓ z')`, where
`A = boundaryCoordSet x m ε`. -/
theorem reduced_stationary_inf_proj_ge {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hx : x ∈ reducedDomain P m) (hxStar : xStar ∈ P)
    (hopt : IsMaxOn F P xStar) :
    (m - ε) * (F xStar - F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar)) ≤
      F (x ⊓ (xStar ⊓ reducedProjVec x m ε)) := by
  let A : Finset (Fin n) := boundaryCoordSet x m ε
  let z' : Fin n → ℝ := xStar ⊓ reducedProjVec x m ε
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube (mem_reducedDomain_iff.mp hx).1
  have hxStar_cube : xStar ∈ unitCube n := hP.subset_unitCube hxStar
  have hz'_cube : z' ∈ unitCube n := hP.subset_unitCube (inf_reducedProjVec_mem hP hxStar x hm ε)
  rcases lt_or_ge (m - ε) 0 with hneg | hme_nonneg
  · have hc_mem : coordRestrict Aᶜ xStar ∈ P := hP.coordRestrict_mem Aᶜ hxStar
    have hdiff_nonneg : 0 ≤ F xStar - F (coordRestrict Aᶜ xStar) := sub_nonneg.mpr (hopt hc_mem)
    have hinf_cube : x ⊓ z' ∈ unitCube n :=
      mem_unitCube_iff.mpr
        ⟨le_inf (mem_unitCube_iff.mp hx_cube).1 (mem_unitCube_iff.mp hz'_cube).1,
         inf_le_of_left_le (mem_unitCube_iff.mp hx_cube).2⟩
    exact (mul_nonpos_of_nonpos_of_nonneg hneg.le hdiff_nonneg).trans (hnonneg _ hinf_cube)
  · have hx_box : x ∈ reducedBox n m := (mem_reducedDomain_iff_mem_reducedBox.mp hx).2
    have hxw : x ≤ reducedProjVec x m ε := le_reducedProjVec_of_mem_reducedBox hx_box hm.2 ε
    have hxz' : x ⊓ z' = x ⊓ xStar := by
      calc
        x ⊓ (xStar ⊓ reducedProjVec x m ε) = (x ⊓ reducedProjVec x m ε) ⊓ xStar := by ac_rfl
        _ = x ⊓ xStar := by rw [inf_eq_left.mpr hxw]
    let u₁ : Fin n → ℝ := coordRestrict A x ⊔ charVec Aᶜ
    let v : Fin n → ℝ := (coordRestrict Aᶜ x ⊓ coordRestrict Aᶜ xStar) ⊔ coordRestrict A xStar
    have hx0 := (mem_unitCube_iff.mp hx_cube).1
    have hs0 := (mem_unitCube_iff.mp hxStar_cube).1
    have hs1 := (mem_unitCube_iff.mp hxStar_cube).2
    have hu₁_cube : u₁ ∈ unitCube n := by
      have hc1 := coordRestrict_mem_unitCube A hx_cube
      have hc2 := charVec_mem_unitCube Aᶜ
      exact mem_unitCube_iff.mpr ⟨(mem_unitCube_iff.mp hc1).1.trans le_sup_left,
        sup_le (mem_unitCube_iff.mp hc1).2 (mem_unitCube_iff.mp hc2).2⟩
    have hv_cube : v ∈ unitCube n := by
      have ha := coordRestrict_mem_unitCube Aᶜ hx_cube
      have hb := coordRestrict_mem_unitCube Aᶜ hxStar_cube
      have hc := coordRestrict_mem_unitCube A hxStar_cube
      exact mem_unitCube_iff.mpr
        ⟨(le_inf (mem_unitCube_iff.mp ha).1 (mem_unitCube_iff.mp hb).1).trans le_sup_left,
         sup_le (inf_le_of_left_le (mem_unitCube_iff.mp ha).2) (mem_unitCube_iff.mp hc).2⟩
    have hu₁_v : u₁ ⊓ v = x ⊓ xStar := by
      ext i
      have hxi0 : 0 ≤ x i := hx0 i
      have hsi0 : 0 ≤ xStar i := hs0 i
      have hsi1 : xStar i ≤ 1 := hs1 i
      by_cases hi : i ∈ A
      · simp only [u₁, v, Pi.inf_apply, Pi.sup_apply, coordRestrict_apply, charVec_apply,
          Finset.mem_compl, hi, not_true_eq_false, ↓reduceIte, inf_idem]
        rw [sup_eq_left.mpr hxi0, sup_eq_right.mpr hsi0]
      · have hmin0 : 0 ≤ x i ⊓ xStar i := le_inf hxi0 hsi0
        have hmin1 : x i ⊓ xStar i ≤ 1 := (inf_le_right (a := x i) (b := xStar i)).trans hsi1
        simp only [u₁, v, Pi.inf_apply, Pi.sup_apply, coordRestrict_apply, charVec_apply,
          Finset.mem_compl, hi, not_false_eq_true, ↓reduceIte]
        rw [sup_eq_right.mpr zero_le_one, sup_eq_left.mpr hmin0, inf_eq_right.mpr hmin1]
    have hu₁_ge : ∀ i, m - ε ≤ u₁ i := fun i ↦ by
      have hxi0 : 0 ≤ x i := hx0 i
      by_cases hi : i ∈ A
      · have hmem : m - ε ≤ x i := mem_boundaryCoordSet_iff.mp hi
        simp only [u₁, Pi.sup_apply, coordRestrict_apply, charVec_apply, Finset.mem_compl, hi,
          not_true_eq_false, ↓reduceIte]
        rwa [sup_eq_left.mpr hxi0]
      · have hle1 : m - ε ≤ 1 := by linarith [hm.2, hε]
        simp only [u₁, Pi.sup_apply, coordRestrict_apply, charVec_apply, Finset.mem_compl, hi,
          not_false_eq_true, ↓reduceIte]
        rwa [sup_eq_right.mpr zero_le_one]
    have hmeet := drSubmodular_inf_ge_mul_unitCube hf hcont hnonneg hu₁_cube hv_cube
      (by linarith [hm.2, hε]) hu₁_ge
    rw [hu₁_v, ← hxz'] at hmeet
    have hc_cube : coordRestrict Aᶜ xStar ∈ unitCube n :=
      coordRestrict_mem_unitCube Aᶜ hxStar_cube
    have hv_sup : v ⊔ coordRestrict Aᶜ xStar = xStar := by
      ext i
      have hxi0 : 0 ≤ x i := hx0 i
      have hsi0 : 0 ≤ xStar i := hs0 i
      by_cases hi : i ∈ A
      · simp only [v, Pi.sup_apply, Pi.inf_apply, coordRestrict_apply, Finset.mem_compl, hi,
          not_true_eq_false, ↓reduceIte, inf_idem]
        rw [sup_eq_right.mpr hsi0, sup_eq_left.mpr hsi0]
      · have hmin0 : 0 ≤ x i ⊓ xStar i := le_inf hxi0 hsi0
        simp only [v, Pi.sup_apply, Pi.inf_apply, coordRestrict_apply, Finset.mem_compl, hi,
          not_false_eq_true, ↓reduceIte]
        rw [sup_eq_left.mpr hmin0, sup_eq_right.mpr inf_le_right]
    have hv_inf_cube : v ⊓ coordRestrict Aᶜ xStar ∈ unitCube n :=
      mem_unitCube_iff.mpr
        ⟨le_inf (mem_unitCube_iff.mp hv_cube).1 (mem_unitCube_iff.mp hc_cube).1,
         inf_le_of_left_le (mem_unitCube_iff.mp hv_cube).2⟩
    have hsubm : Optimization.IsSubmodularOn (unitCube n) F := by
      rw [unitCube_def] at hf ⊢
      exact hf.isSubmodularOn_Icc
    have hlat := hsubm.apply hv_cube hc_cube
    rw [hv_sup] at hlat
    have hinf_nonneg := hnonneg _ hv_inf_cube
    have hv_ge : F xStar - F (coordRestrict Aᶜ xStar) ≤ F v := by linarith
    exact (mul_le_mul_of_nonneg_left hv_ge hme_nonneg).trans hmeet

/-! ### Golden threshold and `0.309` approximation guarantees -/

/-- The golden-ratio upper threshold `m* = (3 - √5) / 2 ≈ 0.381966` for the reduced feasible
domain. -/
noncomputable def goldenBound : ℝ :=
  (3 - Real.sqrt 5) / 2

/-- Unfolding equation for `goldenBound`. -/
theorem goldenBound_def : goldenBound = (3 - Real.sqrt 5) / 2 := by rfl

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt5_and_lt_three : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have hsq := sqrt5_sq
  have hnn := Real.sqrt_nonneg 5
  constructor <;> nlinarith

/-- `goldenBound` lies in `[0, 1]`. -/
theorem goldenBound_mem_Icc : goldenBound ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h2, h3⟩ := two_lt_sqrt5_and_lt_three
  rw [goldenBound_def]
  exact ⟨by linarith, by linarith⟩

/-- Algebraic identity `(1 - goldenBound) ^ 2 = goldenBound`. -/
theorem one_sub_goldenBound_sq : (1 - goldenBound) ^ 2 = goldenBound := by
  have hsq := sqrt5_sq
  rw [goldenBound_def]
  nlinarith

/-- Algebraic identity `(2 - goldenBound) * goldenBound / 2 = (√5 - 1) / 4`. -/
theorem two_sub_mul_goldenBound_div_two :
    (2 - goldenBound) * goldenBound / 2 = (Real.sqrt 5 - 1) / 4 := by
  have hsq := sqrt5_sq
  rw [goldenBound_def]
  nlinarith

/-- Strict numerical bound `0.309 < (√5 - 1) / 4`. -/
theorem gt_0309_golden_ratio : (309 / 1000 : ℝ) < (Real.sqrt 5 - 1) / 4 := by
  have hsq := sqrt5_sq
  have hnn := Real.sqrt_nonneg 5
  have h559 : (559 / 250 : ℝ) < Real.sqrt 5 := by nlinarith
  linarith

private lemma one_sub_sq_sub_nonneg_of_le_goldenBound {m : ℝ} (hm : m ≤ goldenBound) :
    0 ≤ (1 - m) ^ 2 - m := by
  have hsq := sqrt5_sq
  obtain ⟨h2, _⟩ := two_lt_sqrt5_and_lt_three
  have hfac : (1 - m) ^ 2 - m =
      (goldenBound - m) * ((3 + Real.sqrt 5) / 2 - m) := by
    rw [goldenBound_def]
    nlinarith
  have hf1 : 0 ≤ goldenBound - m := sub_nonneg.mpr hm
  have hf2 : 0 ≤ (3 + Real.sqrt 5) / 2 - m := by
    rw [goldenBound_def] at hm
    linarith
  rw [hfac]
  exact mul_nonneg hf1 hf2

/-- General reduced-domain approximation bound for any threshold `m ∈ [0, goldenBound]` and
`0 ≤ ε`: every stationary point `x` on `reducedDomain P m` satisfies
`((2 - m) * m - ε) / 2 * F xStar ≤ F x`. -/
theorem reduced_stationary_general_m_bound {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) goldenBound) {ε : ℝ} (hε : 0 ≤ ε)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsStationaryPoint (reducedDomain P m) F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    ((2 - m) * m - ε) / 2 * F xStar ≤ F x := by
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hm.1, hm.2.trans goldenBound_mem_Icc.2⟩
  have h10 := reduced_stationary_two_mul_ge_sup_add_inf hP hconv hm_Icc hε hf hcont hstat hdiff
    hxStar
  have h11 := reduced_stationary_sup_proj_ge hP hm_Icc hf hcont hnonneg hstat.mem hxStar hopt ε
  have h12 := reduced_stationary_inf_proj_ge hP hm_Icc hε hf hcont hnonneg hstat.mem hxStar hopt
  have hc_nonneg : 0 ≤ F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar) :=
    hnonneg _ (coordRestrict_mem_unitCube _ (hP.subset_unitCube hxStar))
  have hcoeff_nonneg : 0 ≤ (1 - m) ^ 2 - m + ε := by
    linarith [one_sub_sq_sub_nonneg_of_le_goldenBound hm.2]
  have hrem_nonneg : 0 ≤ ((1 - m) ^ 2 - m + ε) *
      F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar) :=
    mul_nonneg hcoeff_nonneg hc_nonneg
  linarith

/-- Margin-parameterized golden-ratio lower bound on `reducedDomain P goldenBound`: for every
`ε ≥ 0`, any stationary point `x` satisfies `((√5 - 1) / 4 - ε / 2) * F xStar ≤ F x`. -/
theorem reduced_stationary_golden_eps {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {ε : ℝ} (hε : 0 ≤ ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsStationaryPoint (reducedDomain P goldenBound) F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    ((Real.sqrt 5 - 1) / 4 - ε / 2) * F xStar ≤ F x := by
  have hgen := reduced_stationary_general_m_bound hP hconv ⟨goldenBound_mem_Icc.1, le_rfl⟩ hε hf
    hcont hnonneg hstat hdiff hxStar hopt
  have hid : ((2 - goldenBound) * goldenBound - ε) / 2 = (Real.sqrt 5 - 1) / 4 - ε / 2 := by
    linarith [two_sub_mul_goldenBound_div_two]
  rwa [hid] at hgen

/-- Margin-parameterized `0.309` approximation bound on `reducedDomain P goldenBound`: for every
`ε ≥ 0`, any stationary point `x` satisfies `(309 / 1000 - ε / 2) * F xStar ≤ F x`. -/
theorem reduced_stationary_approx_0309_eps {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {ε : ℝ} (hε : 0 ≤ ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsStationaryPoint (reducedDomain P goldenBound) F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    (309 / 1000 - ε / 2) * F xStar ≤ F x := by
  have hgold := reduced_stationary_golden_eps hP hconv hε hf hcont hnonneg hstat hdiff hxStar hopt
  have hF_nonneg : 0 ≤ F xStar := hnonneg xStar (hP.subset_unitCube hxStar)
  have hlt := gt_0309_golden_ratio
  nlinarith

/-- Exact golden-ratio approximation guarantee on `reducedDomain P goldenBound`: every stationary
point `x` satisfies `((√5 - 1) / 4) * F xStar ≤ F x`. -/
theorem reduced_stationary_golden {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsStationaryPoint (reducedDomain P goldenBound) F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    (Real.sqrt 5 - 1) / 4 * F xStar ≤ F x := by
  simpa using reduced_stationary_golden_eps hP hconv le_rfl hf hcont hnonneg hstat hdiff
    hxStar hopt

/-- Exact `0.309` approximation guarantee on `reducedDomain P goldenBound`: every stationary point
`x` satisfies `(309 / 1000) * F xStar ≤ F x`. -/
theorem reduced_stationary_approx_0309 {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsStationaryPoint (reducedDomain P goldenBound) F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    (309 / 1000 : ℝ) * F xStar ≤ F x := by
  simpa using reduced_stationary_approx_0309_eps hP hconv le_rfl hf hcont hnonneg hstat hdiff
    hxStar hopt

/-! ### Approximate Frank-Wolfe stationary points on the reduced domain -/

/-- Approximate first-order (Frank-Wolfe) stationary point `x ∈ P` with Frank-Wolfe duality gap at
most `δ`: `⟨∇F(x), y - x⟩ ≤ δ` for every `y ∈ P`. -/
def IsApproxStationaryPoint {n : ℕ} (P : Set (Fin n → ℝ)) (δ : ℝ)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ δ

/-- Unfolding equation for `IsApproxStationaryPoint`. -/
theorem isApproxStationaryPoint_def {n : ℕ} (P : Set (Fin n → ℝ)) (δ : ℝ)
    (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    IsApproxStationaryPoint P δ F x =
      (x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ δ) := by rfl

/-- Characterization of `IsApproxStationaryPoint`. -/
@[simp]
theorem isApproxStationaryPoint_iff {n : ℕ} {P : Set (Fin n → ℝ)} {δ : ℝ}
    {F : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    IsApproxStationaryPoint P δ F x ↔
      x ∈ P ∧ ∀ y ∈ P, dotProduct (gradVec F x) (y - x) ≤ δ := by rfl

/-- Zero-gap `IsApproxStationaryPoint` coincides with exact `IsStationaryPoint`. -/
theorem isApproxStationaryPoint_zero_iff {n : ℕ} {P : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} :
    IsApproxStationaryPoint P 0 F x ↔ IsStationaryPoint P F x := by
  simp

/-- Projected lattice inequality for a `δ`-approximate stationary point `x` on
`reducedDomain P m` (`m ∈ [0, 1]`) with positive boundary margin `0 < ε`:
`F (x ⊓ z') + F (x ⊔ z') ≤ 2 * F x + δ / min 1 ε`, where `z' = z ⊓ reducedProjVec x m ε`. -/
theorem reduced_approx_stationary_two_mul_ge_sup_add_inf {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) (hconv : Convex ℝ P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    {ε δ : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) {x z : Fin n → ℝ}
    (hstat : IsApproxStationaryPoint (reducedDomain P m) δ F x)
    (hdiff : DifferentiableAt ℝ F x) (hz : z ∈ P) :
    F (x ⊓ (z ⊓ reducedProjVec x m ε)) + F (x ⊔ (z ⊓ reducedProjVec x m ε)) ≤
      2 * F x + δ / min 1 ε := by
  let z' : Fin n → ℝ := z ⊓ reducedProjVec x m ε
  have hx_red : x ∈ reducedDomain P m := hstat.1
  have hx_cube : x ∈ unitCube n := hP.subset_unitCube (mem_reducedDomain_iff.mp hx_red).1
  have hz'_cube : z' ∈ unitCube n := hP.subset_unitCube (inf_reducedProjVec_mem hP hz x hm ε)
  have hbase := sup_inf_le_two_mul_add_dotProduct hf hcont hx_cube hz'_cube hdiff
  let t : ℝ := min 1 ε
  have ht_pos : 0 < t := lt_min zero_lt_one hε
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht_pos, min_le_left 1 ε⟩
  have hcomb_mem : (1 - t) • x + t • z' ∈ reducedDomain P m :=
    convex_comb_mem_reducedDomain hP hconv hm hx_red hz ht fun i hi ↦
      (min_le_right 1 ε).trans (by linarith)
  have hsub : (1 - t) • x + t • z' - x = t • (z' - x) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hvar := hstat.2 _ hcomb_mem
  rw [hsub, dotProduct_smul, smul_eq_mul] at hvar
  have hdot_le : dotProduct (gradVec F x) (z' - x) ≤ δ / t :=
    (le_div_iff₀ ht_pos).mpr (by linarith)
  linarith

/-- General `m ∈ [0, goldenBound]` approximation bound for a `δ`-approximate stationary point on
`reducedDomain P m` with margin `0 < ε`. -/
theorem reduced_approx_stationary_general_m_bound {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) (hconv : Convex ℝ P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) goldenBound)
    {ε δ : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsApproxStationaryPoint (reducedDomain P m) δ F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    ((2 - m) * m - ε) / 2 * F xStar - δ / (2 * min 1 ε) ≤ F x := by
  have hm_Icc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hm.1, hm.2.trans goldenBound_mem_Icc.2⟩
  have h10 := reduced_approx_stationary_two_mul_ge_sup_add_inf hP hconv hm_Icc hε hf hcont hstat
    hdiff hxStar
  have h11 := reduced_stationary_sup_proj_ge hP hm_Icc hf hcont hnonneg hstat.1 hxStar hopt ε
  have h12 := reduced_stationary_inf_proj_ge hP hm_Icc hε.le hf hcont hnonneg hstat.1 hxStar hopt
  have hc_nonneg : 0 ≤ F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar) :=
    hnonneg _ (coordRestrict_mem_unitCube _ (hP.subset_unitCube hxStar))
  have hcoeff_nonneg : 0 ≤ (1 - m) ^ 2 - m + ε := by
    linarith [one_sub_sq_sub_nonneg_of_le_goldenBound hm.2]
  have hrem_nonneg : 0 ≤ ((1 - m) ^ 2 - m + ε) *
      F (coordRestrict (boundaryCoordSet x m ε)ᶜ xStar) :=
    mul_nonneg hcoeff_nonneg hc_nonneg
  have hdiv : (δ / min 1 ε) / 2 = δ / (2 * min 1 ε) := by
    rw [div_div, mul_comm]
  linarith

/-- Golden-ratio approximation guarantee for a `δ`-approximate Frank-Wolfe stationary point on
`reducedDomain P goldenBound` (`0 < ε`). -/
theorem reduced_approx_stationary_golden {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsDownClosed P)
    (hconv : Convex ℝ P) {ε δ : ℝ} (hε : 0 < ε) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsApproxStationaryPoint (reducedDomain P goldenBound) δ F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    ((Real.sqrt 5 - 1) / 4 - ε / 2) * F xStar - δ / (2 * min 1 ε) ≤ F x := by
  have hgen := reduced_approx_stationary_general_m_bound hP hconv ⟨goldenBound_mem_Icc.1, le_rfl⟩
    hε hf hcont hnonneg hstat hdiff hxStar hopt
  have hid : ((2 - goldenBound) * goldenBound - ε) / 2 = (Real.sqrt 5 - 1) / 4 - ε / 2 := by
    linarith [two_sub_mul_goldenBound_div_two]
  rwa [hid] at hgen

/-- Explicit `(0.309 - ε / 2) * F xStar - δ / (2 * min 1 ε)` bound for a `δ`-approximate
Frank-Wolfe stationary point on `reducedDomain P goldenBound` (`0 < ε`). -/
theorem reduced_approx_stationary_approx_0309 {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) (hconv : Convex ℝ P) {ε δ : ℝ} (hε : 0 < ε)
    {F : (Fin n → ℝ) → ℝ} (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsApproxStationaryPoint (reducedDomain P goldenBound) δ F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    (309 / 1000 - ε / 2) * F xStar - δ / (2 * min 1 ε) ≤ F x := by
  have hgold := reduced_approx_stationary_golden hP hconv hε hf hcont hnonneg hstat hdiff hxStar
    hopt
  have hF_nonneg : 0 ≤ F xStar := hnonneg xStar (hP.subset_unitCube hxStar)
  have hlt := gt_0309_golden_ratio
  nlinarith

/-- Explicit `0.309 - O(ε)` Frank-Wolfe approximation bound: when `ε ∈ (0, 1]` and `δ ≤ ε ^ 2`,
any `δ`-approximate stationary point `x` on `reducedDomain P goldenBound` satisfies
`(309 / 1000 - ε / 2) * F xStar - ε / 2 ≤ F x`. -/
theorem reduced_approx_stationary_approx_0309_of_sq {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : IsDownClosed P) (hconv : Convex ℝ P) {ε δ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hδ : δ ≤ ε ^ 2) {F : (Fin n → ℝ) → ℝ}
    (hf : Optimization.IsDRSubmodularOn (unitCube n) F)
    (hcont : ContinuousOn F (unitCube n)) (hnonneg : ∀ y ∈ unitCube n, 0 ≤ F y)
    {x xStar : Fin n → ℝ} (hstat : IsApproxStationaryPoint (reducedDomain P goldenBound) δ F x)
    (hdiff : DifferentiableAt ℝ F x) (hxStar : xStar ∈ P) (hopt : IsMaxOn F P xStar) :
    (309 / 1000 - ε / 2) * F xStar - ε / 2 ≤ F x := by
  have hbase := reduced_approx_stationary_approx_0309 hP hconv hε.1 hf hcont hnonneg hstat hdiff
    hxStar hopt
  have hmin : min 1 ε = ε := min_eq_right hε.2
  rw [hmin] at hbase
  have hdiv_le : δ / (2 * ε) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hε.1) two_pos]
    nlinarith
  linarith

/-! ### Joint intended-domain non-vacuity witness -/

/-- Joint non-vacuity witness on `Fin 2 → ℝ`: a non-box linear packing polytope `P ⊂ unitCube 2`,
a smooth (`IsLSmoothOn 1`), nonnegative, genuinely non-monotone DR-submodular quadratic objective
`F`, a global maximizer `xStar ∈ P \ reducedDomain P goldenBound` with `0 < F xStar`, and a
concrete stationary point `x ∈ reducedDomain P goldenBound` satisfying
`(309 / 1000) * F xStar < F x`. -/
theorem exists_reduced_stationary_0309_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (F : (Fin 2 → ℝ) → ℝ) (x xStar : Fin 2 → ℝ),
      IsDownClosedConvexDomain P ∧ P ≠ unitCube 2 ∧
      IsLSmoothOn 1 (unitCube 2) F ∧ Differentiable ℝ F ∧
      Optimization.IsDRSubmodularOn (unitCube 2) F ∧
      (∀ y ∈ unitCube 2, 0 ≤ F y) ∧ ¬ MonotoneOn F P ∧
      xStar ∈ P ∧ xStar ∉ reducedDomain P goldenBound ∧
      IsMaxOn F P xStar ∧ 0 < F xStar ∧
      IsStationaryPoint (reducedDomain P goldenBound) F x ∧
      (309 / 1000 : ℝ) * F xStar < F x := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1 / 2]]
  let b : Fin 1 → ℝ := ![1]
  let P : Set (Fin 2 → ℝ) := {z ∈ unitCube 2 | A.mulVec z ≤ b}
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![-1, 0]]
  let h : Fin 2 → ℝ := ![1, 1 / 2]
  let F : (Fin 2 → ℝ) → ℝ := nqpObjective H h 0
  let x : Fin 2 → ℝ := ![goldenBound, goldenBound]
  let xStar : Fin 2 → ℝ := ![1, 0]
  have hP_dom : IsDownClosedConvexDomain P :=
    isDownClosedConvexDomain_linearPacking A b
      (fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [A])
      (fun i ↦ by fin_cases i; norm_num [b])
  have hP_ne : P ≠ unitCube 2 := by
    intro heq
    have h1 : (1 : Fin 2 → ℝ) ∈ P := heq.symm ▸ one_mem_unitCube
    have hle := h1.2 0
    simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hle
    linarith
  have hF_eval : ∀ z : Fin 2 → ℝ, F z = z 0 * (1 - z 1) + (1 / 2 : ℝ) * z 1 := fun z ↦ by
    simp only [F, nqpObjective_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, H, h,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  have hH_symm : H.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hgrad : ∀ z : Fin 2 → ℝ, gradVec F z = ![1 - z 1, 1 / 2 - z 0] := fun z ↦ by
    rw [gradVec_nqpObjective hH_symm h 0 z]
    ext i
    fin_cases i <;>
      (simp [H, h, dotProduct, Fin.sum_univ_two]; ring)
  have hF_diff : Differentiable ℝ F := differentiable_nqpObjective H h 0
  have hF_smooth : IsLSmoothOn 1 (unitCube 2) F := by
    rw [isLSmoothOn_iff]
    refine ⟨zero_le_one, fun z _ ↦ hF_diff.differentiableAt, fun u _ v _ ↦ ?_⟩
    rw [hF_eval u, hF_eval v, hgrad u, dotProduct, Fin.sum_univ_two, euclidNormSq_eq_sum_sq,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply]
    nlinarith [sq_nonneg ((v 0 - u 0) - (v 1 - u 1))]
  have hF_dr : Optimization.IsDRSubmodularOn (unitCube 2) F :=
    isDRSubmodularOn_nqpObjective
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [H]) h 0 (unitCube 2)
  have hF_nonneg : ∀ y ∈ unitCube 2, 0 ≤ F y := fun y hy ↦ by
    rw [mem_unitCube_iff] at hy
    have hy0 : 0 ≤ y 0 := hy.1 0
    have hy1_0 : 0 ≤ y 1 := hy.1 1
    have hy1_1 : y 1 ≤ 1 := hy.2 1
    rw [hF_eval y]
    nlinarith
  have hnot_mono : ¬ MonotoneOn F P := by
    intro hmono
    let p₁ : Fin 2 → ℝ := ![3 / 4, 0]
    let p₂ : Fin 2 → ℝ := ![3 / 4, 1 / 2]
    have hp₁ : p₁ ∈ P := ⟨mem_unitCube_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [p₁],
      fun i ↦ by fin_cases i <;> norm_num [p₁]⟩, fun i ↦ by
      fin_cases i; simp [A, b, p₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num⟩
    have hp₂ : p₂ ∈ P := ⟨mem_unitCube_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [p₂],
      fun i ↦ by fin_cases i <;> norm_num [p₂]⟩, fun i ↦ by
      fin_cases i; simp [A, b, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num⟩
    have hp₁₂ : p₁ ≤ p₂ := fun i ↦ by fin_cases i <;> norm_num [p₁, p₂]
    have hle := hmono hp₁ hp₂ hp₁₂
    rw [hF_eval p₁, hF_eval p₂] at hle
    norm_num [p₁, p₂] at hle
  have hxStar_mem : xStar ∈ P := ⟨mem_unitCube_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [xStar],
     fun i ↦ by fin_cases i <;> norm_num [xStar]⟩, fun i ↦ by
    fin_cases i; simp [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨h2, h3⟩ := two_lt_sqrt5_and_lt_three
  have hm_lt_half : goldenBound < 1 / 2 := by rw [goldenBound_def]; linarith
  have hm_pos : 0 < goldenBound := by rw [goldenBound_def]; linarith
  have hxStar_not_red : xStar ∉ reducedDomain P goldenBound := by
    intro hmem
    have h0 := (mem_reducedDomain_iff.mp hmem).2.2 0
    simp only [xStar, Matrix.cons_val_zero] at h0
    linarith
  have hFxStar : F xStar = 1 := by rw [hF_eval xStar]; norm_num [xStar]
  have hopt : IsMaxOn F P xStar := fun z hz ↦ by
    change F z ≤ F xStar
    have hz_cube : z ∈ unitCube 2 := hz.1
    rw [mem_unitCube_iff] at hz_cube
    have hz0 : z 0 ≤ 1 := hz_cube.2 0
    have hz1_0 : 0 ≤ z 1 := hz_cube.1 1
    have hz1_1 : z 1 ≤ 1 := hz_cube.2 1
    rw [hF_eval z, hFxStar]
    nlinarith
  have hx_red : x ∈ reducedDomain P goldenBound := by
    rw [mem_reducedDomain_iff]
    refine ⟨⟨mem_unitCube_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [x, hm_pos.le],
      fun i ↦ by fin_cases i <;> (simp [x]; linarith)⟩, fun i ↦ ?_⟩,
      fun i ↦ by fin_cases i <;> simp [x, hm_pos.le],
      fun i ↦ by fin_cases i <;> simp [x]⟩
    fin_cases i
    simp only [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    linarith
  have hstat : IsStationaryPoint (reducedDomain P goldenBound) F x := by
    rw [isStationaryPoint_iff]
    refine ⟨hx_red, fun y hy ↦ ?_⟩
    have hy_le := (mem_reducedDomain_iff.mp hy).2.2
    have hy0 : y 0 ≤ goldenBound := hy_le 0
    have hy1 : y 1 ≤ goldenBound := hy_le 1
    rw [hgrad x, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, x]
    nlinarith
  have hstrict : (309 / 1000 : ℝ) * F xStar < F x := by
    have hsq := sqrt5_sq
    have h559 : (559 / 250 : ℝ) < Real.sqrt 5 := by
      have hnn := Real.sqrt_nonneg 5
      nlinarith
    rw [hFxStar, hF_eval x]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [goldenBound_def]
    nlinarith
  exact ⟨P, F, x, xStar, hP_dom, hP_ne, hF_smooth, hF_diff, hF_dr, hF_nonneg, hnot_mono,
    hxStar_mem, hxStar_not_red, hopt, by linarith, hstat, hstrict⟩

end Papers.arxiv_2307_09616

end
