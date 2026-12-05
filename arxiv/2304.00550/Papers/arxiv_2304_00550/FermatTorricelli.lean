module

/- Source paper attribution (adapted work):
   Foundational Fermat--Torricelli theory in normed spaces supporting the formalization of
   Daniil A. Ilyukhin, "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/). -/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Foundational Fermat--Torricelli Theory in Real Normed Spaces

Definitions and basic theorems for the Fermat--Torricelli problem in real normed spaces:
objective function, minimizer locus, compactness and convexity, norming functionals,
Durier--Michelot characterizations, Fermat cones, and collinear configurations.
-/

@[expose] public section

open scoped Pointwise

namespace NormedSpace

/-! ### 1. Objective Function and Fermat--Torricelli Locus -/

section Basic

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The Fermat--Torricelli objective `x ↦ ∑ i, ‖x - p i‖` of a finite family `p : ι → X`. -/
def fermatTorricelliObjective {ι : Type*} [Fintype ι] (p : ι → X) (x : X) : ℝ :=
  ∑ i, ‖x - p i‖

/-- Evaluation formula for `fermatTorricelliObjective`. -/
theorem fermatTorricelliObjective_apply {ι : Type*} [Fintype ι] (p : ι → X) (x : X) :
    fermatTorricelliObjective p x = ∑ i, ‖x - p i‖ :=
  rfl

/-- The Fermat--Torricelli solution locus `ft(p)` of a finite family `p : ι → X`. -/
def fermatTorricelliSet {ι : Type*} [Fintype ι] (p : ι → X) : Set X :=
  {x | ∀ y, fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y}

/-- Characterization of membership in `fermatTorricelliSet p` via `fermatTorricelliObjective`. -/
theorem mem_fermatTorricelliSet_iff_objective {ι : Type*} [Fintype ι] {p : ι → X} {x : X} :
    x ∈ fermatTorricelliSet p ↔
      ∀ y, fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y :=
  Iff.rfl

/-- The Fermat--Torricelli solution locus `ft(A)` of a finite set `A : Finset X`. -/
def fermatTorricelliFinset (A : Finset X) : Set X :=
  fermatTorricelliSet (fun a : A ↦ (a : X))

/-- Definitional expansion of `fermatTorricelliFinset`. -/
theorem fermatTorricelliFinset_def (A : Finset X) :
    fermatTorricelliFinset A = fermatTorricelliSet (fun a : A ↦ (a : X)) :=
  rfl

/-- Reindexing a finite family by an equivalence preserves `fermatTorricelliSet`. -/
theorem fermatTorricelliSet_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ι → X) (e : κ ≃ ι) :
    fermatTorricelliSet (p ∘ e) = fermatTorricelliSet p := by
  ext x
  have hobj : ∀ y : X, fermatTorricelliObjective (p ∘ e) y = fermatTorricelliObjective p y :=
    fun y ↦ Equiv.sum_comp e fun i ↦ ‖y - p i‖
  simp only [mem_fermatTorricelliSet_iff_objective, hobj]

/-- `fermatTorricelliFinset (Finset.univ.map emb)` coincides with `fermatTorricelliSet emb`. -/
theorem fermatTorricelliFinset_map_eq {ι : Type*} [Fintype ι] (emb : ι ↪ X) :
    fermatTorricelliFinset (Finset.univ.map emb) = fermatTorricelliSet emb := by
  let e : ι ≃ Finset.univ.map emb :=
    { toFun := fun i ↦ ⟨emb i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
      invFun := fun a ↦ (Finset.mem_map.mp a.2).choose
      left_inv := fun i ↦ emb.injective (Finset.mem_map.mp
        (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
      right_inv := fun a ↦ Subtype.ext (Finset.mem_map.mp a.2).choose_spec.2 }
  exact (fermatTorricelliSet_comp_equiv (fun a : Finset.univ.map emb ↦ (a : X)) e).symm

/-- Translation invariance of `fermatTorricelliSet`. -/
theorem mem_fermatTorricelliSet_sub_const_iff {ι : Type*} [Fintype ι]
    {p : ι → X} {c x : X} :
    x ∈ fermatTorricelliSet (fun i ↦ p i - c) ↔ x + c ∈ fermatTorricelliSet p := by
  simp only [mem_fermatTorricelliSet_iff_objective, fermatTorricelliObjective_apply]
  constructor
  · intro h y
    have hy := h (y - c)
    have h1 : ∀ i, x - (p i - c) = x + c - p i := fun i ↦ by abel
    have h2 : ∀ i, y - c - (p i - c) = y - p i := fun i ↦ by abel
    simpa only [h1, h2] using hy
  · intro h y
    have hy := h (y + c)
    have h1 : ∀ i, x + c - p i = x - (p i - c) := fun i ↦ by abel
    have h2 : ∀ i, y + c - p i = y - (p i - c) := fun i ↦ by abel
    simpa only [h1, h2] using hy

/-- `0 ∈ fermatTorricelliSet (fun i ↦ p i - x₀)` iff `x₀ ∈ fermatTorricelliSet p`. -/
theorem zero_mem_fermatTorricelliSet_sub_iff {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X} :
    (0 : X) ∈ fermatTorricelliSet (fun i ↦ p i - x₀) ↔ x₀ ∈ fermatTorricelliSet p := by
  rw [mem_fermatTorricelliSet_sub_const_iff, zero_add]

/-- Linear isometry equivariance of `fermatTorricelliSet`. -/
theorem fermatTorricelliSet_comp_linearIsometryEquiv
    {Y : Type*} [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} [Fintype ι] (e : X ≃ₗᵢ[ℝ] Y) (p : ι → X) :
    fermatTorricelliSet (e ∘ p) = e '' fermatTorricelliSet p := by
  ext y
  have hobj : ∀ z : X, fermatTorricelliObjective (e ∘ p) (e z) = fermatTorricelliObjective p z :=
    fun z ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  constructor
  · intro hy
    refine ⟨e.symm y, fun z ↦ ?_, e.apply_symm_apply y⟩
    have h := hy (e z)
    rwa [← e.apply_symm_apply y, hobj (e.symm y), hobj z] at h
  · rintro ⟨x, hx, rfl⟩ w
    rw [hobj x, ← e.apply_symm_apply w, hobj (e.symm w)]
    exact hx (e.symm w)

/-- The Fermat--Torricelli locus of a finite family is convex. -/
theorem convex_fermatTorricelliSet [NormedSpace ℝ X] {ι : Type*} [Fintype ι] (p : ι → X) :
    Convex ℝ (fermatTorricelliSet p) := by
  intro x hx y hy a b ha hb hab z
  have hxz : ∑ i, ‖x - p i‖ ≤ ∑ i, ‖z - p i‖ := hx z
  have hyz : ∑ i, ‖y - p i‖ ≤ ∑ i, ‖z - p i‖ := hy z
  simp only [fermatTorricelliObjective_apply]
  have hle : ∑ i, ‖a • x + b • y - p i‖ ≤
      a * ∑ i, ‖x - p i‖ + b * ∑ i, ‖y - p i‖ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdecomp : a • x + b • y - p i = a • (x - p i) + b • (y - p i) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hdecomp]
    calc ‖a • (x - p i) + b • (y - p i)‖
        ≤ ‖a • (x - p i)‖ + ‖b • (y - p i)‖ := norm_add_le _ _
      _ = a * ‖x - p i‖ + b * ‖y - p i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc ∑ i, ‖a • x + b • y - p i‖
      ≤ a * ∑ i, ‖x - p i‖ + b * ∑ i, ‖y - p i‖ := hle
    _ ≤ a * ∑ i, ‖z - p i‖ + b * ∑ i, ‖z - p i‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hxz ha) (mul_le_mul_of_nonneg_left hyz hb)
    _ = (a + b) * ∑ i, ‖z - p i‖ := (add_mul a b _).symm
    _ = ∑ i, ‖z - p i‖ := by rw [hab, one_mul]

/-- The Fermat--Torricelli locus of a finite set is convex. -/
theorem convex_fermatTorricelliFinset [NormedSpace ℝ X] (A : Finset X) :
    Convex ℝ (fermatTorricelliFinset A) :=
  convex_fermatTorricelliSet (fun a : A ↦ (a : X))

end Basic

/-! ### 2. Nonemptiness and Compactness in Finite Dimension -/

section Compactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
private lemma continuous_fermatTorricelliObjective {ι : Type*} [Fintype ι] (p : ι → X) :
    Continuous (fermatTorricelliObjective p) := by
  unfold fermatTorricelliObjective
  fun_prop

/-- In a finite-dimensional real normed space, `fermatTorricelliSet p` is compact for any
nonempty finite family `p : ι → X`. -/
theorem isCompact_fermatTorricelliSet {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → X) :
    IsCompact (fermatTorricelliSet p) := by
  let R : ℝ := ∑ i, ‖p i‖ + 1
  have hsub : fermatTorricelliSet p ⊆ Metric.closedBall (0 : X) (2 * R) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : fermatTorricelliObjective p x ≤ fermatTorricelliObjective p 0 := hx 0
    simp only [fermatTorricelliObjective_apply, zero_sub, norm_neg] at h0
    let i₀ : ι := Classical.arbitrary ι
    have hsingle : ‖x - p i₀‖ ≤ ∑ i, ‖x - p i‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖x - p i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
    have hpi₀ : ‖p i₀‖ ≤ ∑ i, ‖p i‖ :=
      Finset.single_le_sum (f := fun i ↦ ‖p i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
    have hx_le : ‖x‖ ≤ ‖x - p i₀‖ + ‖p i₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - p i₀) (p i₀)
    dsimp [R]
    linarith
  have hclosed : IsClosed (fermatTorricelliSet p) := by
    have heq : fermatTorricelliSet p =
        ⋂ y : X, {x | fermatTorricelliObjective p x ≤ fermatTorricelliObjective p y} := by
      ext x; simp [mem_fermatTorricelliSet_iff_objective]
    rw [heq]
    exact isClosed_iInter fun y ↦
      isClosed_le (continuous_fermatTorricelliObjective p) continuous_const
  exact (isCompact_closedBall (0 : X) (2 * R)).of_isClosed_subset hclosed hsub

/-- In a finite-dimensional real normed space, `fermatTorricelliSet p` is nonempty. -/
theorem fermatTorricelliSet_nonempty {ι : Type*} [Fintype ι] (p : ι → X) :
    (fermatTorricelliSet p).Nonempty := by
  by_cases hne : Nonempty ι
  · let R : ℝ := 2 * (∑ i, ‖p i‖ + 1)
    have hsum_nn : 0 ≤ ∑ i, ‖p i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    have hR : 0 ≤ R := by dsimp [R]; linarith
    have hne_ball : (Metric.closedBall (0 : X) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR⟩
    obtain ⟨x₀, -, hx₀_min⟩ := (isCompact_closedBall (0 : X) R).exists_isMinOn hne_ball
      (continuous_fermatTorricelliObjective p).continuousOn
    refine ⟨x₀, fun y ↦ ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : X) R
    · exact isMinOn_iff.mp hx₀_min y hy
    · have hy_gt : R < ‖y‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy
      have h0_le : fermatTorricelliObjective p x₀ ≤ fermatTorricelliObjective p 0 :=
        isMinOn_iff.mp hx₀_min 0 (Metric.mem_closedBall_self hR)
      let i₀ : ι := Classical.arbitrary ι
      have hsingle : ‖y - p i₀‖ ≤ fermatTorricelliObjective p y :=
        Finset.single_le_sum (f := fun i ↦ ‖y - p i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
      have hpi₀ : ‖p i₀‖ ≤ ∑ i, ‖p i‖ :=
        Finset.single_le_sum (f := fun i ↦ ‖p i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i₀)
      have htri : ‖y‖ ≤ ‖y - p i₀‖ + ‖p i₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - p i₀) (p i₀)
      have hobj0 : fermatTorricelliObjective p 0 = ∑ i, ‖p i‖ := by
        simp [fermatTorricelliObjective_apply]
      dsimp [R] at hy_gt
      linarith
  · refine ⟨0, fun y ↦ ?_⟩
    have : IsEmpty ι := not_nonempty_iff.mp hne
    simp [fermatTorricelliObjective_apply]

/-- In a finite-dimensional real normed space, `fermatTorricelliFinset A` is nonempty. -/
theorem fermatTorricelliFinset_nonempty (A : Finset X) :
    (fermatTorricelliFinset A).Nonempty :=
  fermatTorricelliSet_nonempty (fun a : A ↦ (a : X))

/-- In a finite-dimensional real normed space, `fermatTorricelliFinset A` is compact for any
nonempty finite set `A : Finset X`. -/
theorem isCompact_fermatTorricelliFinset {A : Finset X} (hA : A.Nonempty) :
    IsCompact (fermatTorricelliFinset A) := by
  let _ : Nonempty A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  exact isCompact_fermatTorricelliSet (fun a : A ↦ (a : X))

end Compactness

/-! ### 3. Norming Functionals, Durier--Michelot Criterion, and Fermat Cones -/

section NormingAndCones

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous linear functional `φ : StrongDual ℝ X` is norming for `x : X` if `‖φ‖ = 1`
and `φ x = ‖x‖`. -/
def IsNormingFunctional (φ : StrongDual ℝ X) (x : X) : Prop :=
  ‖φ‖ = 1 ∧ φ x = ‖x‖

/-- Unfolding characterization of `IsNormingFunctional`. -/
@[simp, grind =]
theorem isNormingFunctional_iff {φ : StrongDual ℝ X} {x : X} :
    IsNormingFunctional φ x ↔ ‖φ‖ = 1 ∧ φ x = ‖x‖ :=
  Iff.rfl

theorem IsNormingFunctional.norm_eq {φ : StrongDual ℝ X} {x : X}
    (hφ : IsNormingFunctional φ x) : ‖φ‖ = 1 :=
  hφ.1

theorem IsNormingFunctional.apply_eq {φ : StrongDual ℝ X} {x : X}
    (hφ : IsNormingFunctional φ x) : φ x = ‖x‖ :=
  hφ.2

theorem IsNormingFunctional.le_norm {φ : StrongDual ℝ X} {x : X}
    (hφ : IsNormingFunctional φ x) (y : X) : φ y ≤ ‖y‖ := by
  calc φ y ≤ |φ y| := le_abs_self _
    _ = ‖φ y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖φ‖ * ‖y‖ := φ.le_opNorm y
    _ = ‖y‖ := by rw [hφ.norm_eq, one_mul]

/-- Every nonzero vector in a real normed space admits a norming functional. -/
theorem exists_isNormingFunctional_of_ne_zero {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {x : Y} (hx : x ≠ 0) :
    ∃ φ : StrongDual ℝ Y, IsNormingFunctional φ x := by
  obtain ⟨φ, hnorm, happly⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  exact ⟨φ, hnorm, by simpa using happly⟩

/-- Sufficient norming-functional criterion for membership in `fermatTorricelliSet p`. -/
theorem mem_fermatTorricelliSet_of_norming {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X}
    {φ : ι → StrongDual ℝ X} (hnorm : ∀ i, ‖φ i‖ ≤ 1)
    (happly : ∀ i, φ i (p i - x₀) = ‖p i - x₀‖) (hsum : ∑ i, φ i = 0) :
    x₀ ∈ fermatTorricelliSet p := by
  intro y
  simp only [fermatTorricelliObjective_apply]
  have h1 : ∀ i, φ i (p i - y) ≤ ‖y - p i‖ := fun i ↦ by
    calc φ i (p i - y) ≤ ‖φ i (p i - y)‖ := Real.le_norm_self _
      _ ≤ ‖φ i‖ * ‖p i - y‖ := (φ i).le_opNorm _
      _ ≤ 1 * ‖p i - y‖ := mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg _)
      _ = ‖y - p i‖ := by rw [one_mul, norm_sub_rev]
  have h2 : ∑ i, φ i (p i - y) = ∑ i, ‖x₀ - p i‖ := by
    have hsplit : ∀ i, φ i (p i - y) = φ i (p i - x₀) + φ i (x₀ - y) := fun i ↦ by
      rw [← map_add]; congr 1; abel
    simp_rw [hsplit, Finset.sum_add_distrib, happly, norm_sub_rev]
    have hzero : ∑ i, φ i (x₀ - y) = 0 := by
      have h := DFunLike.congr_fun hsum (x₀ - y)
      simpa using h
    rw [hzero, add_zero]
  rw [← h2]
  exact Finset.sum_le_sum fun i _ ↦ h1 i

/-- The Fermat cone `C(x, φ) = {y | φ (x - y) = ‖x - y‖}`. -/
def fermatCone (x : X) (φ : StrongDual ℝ X) : Set X :=
  {y | φ (x - y) = ‖x - y‖}

/-- Membership characterization for `fermatCone`. -/
@[simp, grind =]
theorem mem_fermatCone_iff {x y : X} {φ : StrongDual ℝ X} :
    y ∈ fermatCone x φ ↔ φ (x - y) = ‖x - y‖ :=
  Iff.rfl

/-- Set-difference form `C(x, φ) = {x} - {a | φ a = ‖a‖}` of `fermatCone`. -/
theorem fermatCone_eq_sub (x : X) (φ : StrongDual ℝ X) :
    fermatCone x φ = ({x} : Set X) - {a : X | φ a = ‖a‖} := by
  ext y
  constructor
  · intro hy
    exact ⟨x, Set.mem_singleton x, x - y, hy, sub_sub_cancel x y⟩
  · rintro ⟨_, rfl, a, ha, rfl⟩
    simpa [mem_fermatCone_iff, sub_sub_cancel] using ha

/-- Durier--Michelot cone-locus representation for a finite family `p : ι → X`. -/
theorem fermatTorricelliSet_eq_iInter_fermatCone {ι : Type*} [Fintype ι] {p : ι → X} {x₀ : X}
    {φ : ι → StrongDual ℝ X} (hx₀ : x₀ ∈ fermatTorricelliSet p)
    (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀)) (hsum : ∑ i, φ i = 0) :
    fermatTorricelliSet p = ⋂ i, fermatCone (p i) (φ i) := by
  ext y
  rw [Set.mem_iInter]
  constructor
  · intro hy i
    have heq_obj : fermatTorricelliObjective p y = fermatTorricelliObjective p x₀ :=
      le_antisymm (hy x₀) (hx₀ y)
    have hsum_phi : ∑ j, φ j (p j - y) = ∑ j, ‖p j - y‖ := by
      have hsplit : ∀ j, φ j (p j - y) = φ j (p j - x₀) + φ j (x₀ - y) := fun j ↦ by
        rw [← map_add]; congr 1; abel
      simp_rw [hsplit, Finset.sum_add_distrib, fun j ↦ (hφ j).apply_eq]
      have hzero : ∑ j, φ j (x₀ - y) = 0 := by simpa using DFunLike.congr_fun hsum (x₀ - y)
      rw [hzero, add_zero]
      have hrev : ∀ z : X, ∑ j, ‖p j - z‖ = fermatTorricelliObjective p z := fun z ↦
        Finset.sum_congr rfl fun j _ ↦ norm_sub_rev (p j) z
      rw [hrev x₀, hrev y, heq_obj]
    have hdiff_zero : ∑ j, (‖p j - y‖ - φ j (p j - y)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_phi, sub_self]
    have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ‖p j - y‖ - φ j (p j - y) := fun j _ ↦
      sub_nonneg.mpr ((hφ j).le_norm _)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero i (Finset.mem_univ i)
    exact (sub_eq_zero.mp hi0).symm
  · intro hy
    exact mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).norm_eq.le)
      (fun i ↦ mem_fermatCone_iff.mp (hy i)) hsum

/-- Durier--Michelot cone-locus representation for a finite set `A : Finset X`. -/
theorem fermatTorricelliFinset_eq_biInter_fermatCone {A : Finset X} {x₀ : X}
    {φ : X → StrongDual ℝ X} (hx₀ : x₀ ∈ fermatTorricelliFinset A)
    (hφ : ∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) (hsum : ∑ a ∈ A, φ a = 0) :
    fermatTorricelliFinset A = ⋂ a ∈ A, fermatCone a (φ a) := by
  have hsum' : ∑ a : A, φ a = 0 := by
    rw [Finset.sum_coe_sort A φ]
    exact hsum
  have h := fermatTorricelliSet_eq_iInter_fermatCone (p := fun a : A ↦ (a : X))
    (φ := fun a : A ↦ φ a) hx₀ (fun a ↦ hφ a.1 a.2) hsum'
  rw [fermatTorricelliFinset_def, h]
  ext y
  simp

/-- Independence of the Durier--Michelot cone intersection from the reference minimizer and
equilibrium norming functionals. -/
theorem iInter_fermatCone_eq_iInter_fermatCone {ι : Type*} [Fintype ι] {p : ι → X} {x₀ x₁ : X}
    {φ ψ : ι → StrongDual ℝ X} (hφ : ∀ i, IsNormingFunctional (φ i) (p i - x₀))
    (hsumφ : ∑ i, φ i = 0) (hψ : ∀ i, IsNormingFunctional (ψ i) (p i - x₁))
    (hsumψ : ∑ i, ψ i = 0) :
    (⋂ i, fermatCone (p i) (φ i)) = ⋂ i, fermatCone (p i) (ψ i) := by
  have hx₀ : x₀ ∈ fermatTorricelliSet p :=
    mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).norm_eq.le)
      (fun i ↦ (hφ i).apply_eq) hsumφ
  have hx₁ : x₁ ∈ fermatTorricelliSet p :=
    mem_fermatTorricelliSet_of_norming (fun i ↦ (hψ i).norm_eq.le)
      (fun i ↦ (hψ i).apply_eq) hsumψ
  rw [← fermatTorricelliSet_eq_iInter_fermatCone hx₀ hφ hsumφ,
    ← fermatTorricelliSet_eq_iInter_fermatCone hx₁ hψ hsumψ]

end NormingAndCones

section DurierMichelot

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Durier--Michelot point characterization for a finite family `p : ι → X` at a point `x₀`
distinct from all `p i`. -/
theorem mem_fermatTorricelliSet_iff_exists_norming {ι : Type*} [Fintype ι]
    {p : ι → X} {x₀ : X} (hx₀ : ∀ i, x₀ ≠ p i) :
    x₀ ∈ fermatTorricelliSet p ↔
      ∃ φ : ι → StrongDual ℝ X,
        (∀ i, IsNormingFunctional (φ i) (p i - x₀)) ∧ ∑ i, φ i = 0 := by
  classical
  constructor
  · intro hmin
    let d₀ : ι → X := fun i ↦ p i - x₀
    let S : ℝ := ∑ i, ‖d₀ i‖
    let q : (ι → X) → ℝ := fun v ↦ ∑ i, ‖v i‖
    have hq_add : ∀ u v : ι → X, q (u + v) ≤ q u + q v := fun u v ↦ by
      dsimp [q]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ norm_add_le (u i) (v i)
    have hq_smul : ∀ (c : ℝ), 0 < c → ∀ v : ι → X, q (c • v) = c * q v := fun c hc v ↦ by
      dsimp [q]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [norm_smul, Real.norm_of_nonneg hc.le]
    have hdom : ∀ (c : ℝ) (h : X), c * S ≤ q (c • d₀ + fun _ ↦ h) := fun c h ↦ by
      rcases lt_trichotomy c 0 with hc | rfl | hc
      · have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
        have hq0 : 0 ≤ q (c • d₀ + fun _ ↦ h) := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
        nlinarith
      · simp only [zero_mul, zero_smul, zero_add]
        exact Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      · have hopt := hmin (x₀ - c⁻¹ • h)
        simp only [fermatTorricelliObjective_apply] at hopt
        have hlhs : S = ∑ i, ‖x₀ - p i‖ := Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (p i) x₀
        have hrhs : q (c • d₀ + fun _ ↦ h) = c * ∑ i, ‖(x₀ - c⁻¹ • h) - p i‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hid : c • d₀ i + h = -(c • ((x₀ - c⁻¹ • h) - p i)) := by
            dsimp [d₀]
            rw [smul_sub, smul_sub, smul_sub, smul_inv_smul₀ hc.ne']
            abel
          change ‖c • d₀ i + h‖ = c * ‖(x₀ - c⁻¹ • h) - p i‖
          rw [hid, norm_neg, norm_smul, Real.norm_of_nonneg hc.le]
        rw [hlhs, hrhs]
        exact mul_le_mul_of_nonneg_left hopt hc.le
    let diagMap : X →ₗ[ℝ] (ι → X) :=
      { toFun := fun h _ ↦ h
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let W : Submodule ℝ (ι → X) := (ℝ ∙ d₀) ⊔ LinearMap.range diagMap
    have hW_mem : ∀ w ∈ W, ∃ (c : ℝ) (h : X), w = c • d₀ + fun _ ↦ h := by
      intro w hw
      rw [Submodule.mem_sup] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rcases hv with ⟨h, rfl⟩
      exact ⟨c, h, rfl⟩
    have huniq : ∀ {c₁ c₂ : ℝ} {h₁ h₂ : X},
        c₁ • d₀ + (fun _ ↦ h₁) = c₂ • d₀ + (fun _ ↦ h₂) → c₁ * S = c₂ * S := by
      intro c₁ c₂ h₁ h₂ heq
      have h0 : (c₁ - c₂) • d₀ + (fun _ ↦ h₁ - h₂) = 0 := by
        ext i
        have hi := congrFun heq i
        simp only [Pi.add_apply, Pi.smul_apply] at hi
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply]
        rw [sub_smul]
        have : c₁ • d₀ i + h₁ - (c₂ • d₀ i + h₂) = 0 := sub_eq_zero.mpr hi
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hle1 : (c₁ - c₂) * S ≤ 0 := by
        simpa [q, h0] using hdom (c₁ - c₂) (h₁ - h₂)
      have h0' : (c₂ - c₁) • d₀ + (fun _ ↦ h₂ - h₁) = 0 := by
        ext i
        have hi := congrFun h0 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at hi ⊢
        rw [show (c₂ - c₁) • d₀ i + (h₂ - h₁) = -((c₁ - c₂) • d₀ i + (h₁ - h₂)) by
          rw [sub_smul, sub_smul]; abel, hi, neg_zero]
      have hle2 : (c₂ - c₁) * S ≤ 0 := by
        simpa [q, h0'] using hdom (c₂ - c₁) (h₂ - h₁)
      linarith
    let f₀Val : W → ℝ := fun w ↦ (hW_mem w.1 w.2).choose * S
    have hf₀Val_eq : ∀ (w : W) (c : ℝ) (h : X), w.1 = c • d₀ + (fun _ ↦ h) →
        f₀Val w = c * S := fun w c h hw ↦ by
      dsimp [f₀Val]
      exact huniq ((hW_mem w.1 w.2).choose_spec.choose_spec.symm.trans hw)
    let f₀ : W →ₗ[ℝ] ℝ :=
      { toFun := f₀Val
        map_add' := fun w₁ w₂ ↦ by
          obtain ⟨c₁, h₁, hw₁⟩ := hW_mem w₁.1 w₁.2
          obtain ⟨c₂, h₂, hw₂⟩ := hW_mem w₂.1 w₂.2
          have hw12 : (w₁ + w₂).1 = (c₁ + c₂) • d₀ + fun _ ↦ h₁ + h₂ := by
            ext i
            have hi₁ := congrFun hw₁ i
            have hi₂ := congrFun hw₂ i
            simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, add_smul] at hi₁ hi₂ ⊢
            rw [hi₁, hi₂]; abel
          rw [hf₀Val_eq (w₁ + w₂) (c₁ + c₂) (h₁ + h₂) hw12,
            hf₀Val_eq w₁ c₁ h₁ hw₁, hf₀Val_eq w₂ c₂ h₂ hw₂, add_mul]
        map_smul' := fun r w ↦ by
          obtain ⟨c, h, hw⟩ := hW_mem w.1 w.2
          have hrw : (r • w).1 = (r * c) • d₀ + fun _ ↦ r • h := by
            ext i
            have hi := congrFun hw i
            simp only [SetLike.val_smul, Pi.smul_apply, Pi.add_apply] at hi ⊢
            rw [hi, smul_add, smul_smul]
          rw [hf₀Val_eq (r • w) (r * c) (r • h) hrw, hf₀Val_eq w c h hw]
          simp [mul_assoc] }
    have hf₀_le : ∀ w : W, f₀ w ≤ q w.1 := fun w ↦ by
      obtain ⟨c, h, hw⟩ := hW_mem w.1 w.2
      rw [show f₀ w = c * S from hf₀Val_eq w c h hw, hw]
      exact hdom c h
    let f₀P : (ι → X) →ₗ.[ℝ] ℝ := ⟨W, f₀⟩
    obtain ⟨Φ, hΦ_ext, hΦ_le⟩ := exists_extension_of_le_sublinear f₀P q hq_smul hq_add hf₀_le
    let φLin : ι → (X →ₗ[ℝ] ℝ) := fun i ↦ Φ.comp (LinearMap.single ℝ (fun _ : ι ↦ X) i)
    have hφ_bd : ∀ (i : ι) (x : X), ‖φLin i x‖ ≤ 1 * ‖x‖ := fun i x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hpos : φLin i x ≤ ‖x‖ := by
        have h := hΦ_le (Pi.single i x)
        have hq_single : q (Pi.single i x) = ‖x‖ := by
          dsimp [q]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        simpa [φLin, hq_single] using h
      have hneg : -φLin i x ≤ ‖x‖ := by
        have h := hΦ_le (Pi.single i (-x))
        have hq_single : q (Pi.single i (-x)) = ‖x‖ := by
          dsimp [q]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hmap : Φ (Pi.single i (-x)) = -φLin i x := by
          dsimp [φLin]; rw [← map_neg]; congr 1
          ext j; by_cases hji : j = i <;> simp [hji]
        simpa [hmap, hq_single] using h
      exact abs_le.mpr ⟨by linarith, hpos⟩
    let φ : ι → StrongDual ℝ X := fun i ↦ (φLin i).mkContinuous 1 (hφ_bd i)
    have hφ_norm_le : ∀ i, ‖φ i‖ ≤ 1 := fun i ↦
      LinearMap.mkContinuous_norm_le (φLin i) zero_le_one (hφ_bd i)
    have hφ_sum : ∑ i, φ i = 0 := by
      ext x
      simp only [sum_apply, zero_apply]
      have hval : ∑ i, φ i x = Φ (∑ i, Pi.single i x) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      have hdiag : (∑ i, Pi.single i x : ι → X) = fun _ ↦ x := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hmem : (fun _ : ι ↦ x) ∈ W := Submodule.mem_sup_right ⟨x, rfl⟩
      rw [hval, hdiag, hΦ_ext ⟨fun _ ↦ x, hmem⟩]
      have h0 := hf₀Val_eq ⟨fun _ ↦ x, hmem⟩ 0 x (by simp)
      simpa [f₀P, f₀] using h0
    have hsum_apply : ∑ i, φ i (d₀ i) = S := by
      have hval : ∑ i, φ i (d₀ i) = Φ (∑ i, Pi.single i (d₀ i)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      have hd₀_sum : (∑ i, Pi.single i (d₀ i) : ι → X) = d₀ := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hmem : d₀ ∈ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self d₀)
      rw [hval, hd₀_sum, hΦ_ext ⟨d₀, hmem⟩]
      have h1 := hf₀Val_eq ⟨d₀, hmem⟩ 1 0 (by ext i; simp)
      simpa [f₀P, f₀] using h1
    have hterm_le : ∀ i, φ i (d₀ i) ≤ ‖d₀ i‖ := fun i ↦ by
      calc φ i (d₀ i) ≤ ‖φ i (d₀ i)‖ := Real.le_norm_self _
        _ ≤ ‖φ i‖ * ‖d₀ i‖ := (φ i).le_opNorm _
        _ ≤ 1 * ‖d₀ i‖ := mul_le_mul_of_nonneg_right (hφ_norm_le i) (norm_nonneg _)
        _ = ‖d₀ i‖ := one_mul _
    have hdiff_zero : ∑ i, (‖d₀ i‖ - φ i (d₀ i)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_apply, sub_self]
    have hterm_eq : ∀ i, φ i (d₀ i) = ‖d₀ i‖ := fun i ↦ by
      have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ ‖d₀ j‖ - φ j (d₀ j) := fun j _ ↦
        sub_nonneg.mpr (hterm_le j)
      exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff_zero i
        (Finset.mem_univ i))).symm
    refine ⟨φ, fun i ↦ ⟨le_antisymm (hφ_norm_le i) ?_, hterm_eq i⟩, hφ_sum⟩
    have hpos : 0 < ‖d₀ i‖ := norm_sub_pos_iff.mpr (hx₀ i).symm
    have hle : ‖d₀ i‖ ≤ ‖φ i‖ * ‖d₀ i‖ := by
      calc ‖d₀ i‖ = φ i (d₀ i) := (hterm_eq i).symm
        _ ≤ ‖φ i (d₀ i)‖ := Real.le_norm_self _
        _ ≤ ‖φ i‖ * ‖d₀ i‖ := (φ i).le_opNorm _
    nlinarith
  · rintro ⟨φ, hφ, hsum⟩
    exact mem_fermatTorricelliSet_of_norming (fun i ↦ (hφ i).norm_eq.le)
      (fun i ↦ (hφ i).apply_eq) hsum

/-- Durier--Michelot point characterization for a finite set `A : Finset X` at `x₀ ∉ A`. -/
theorem mem_fermatTorricelliFinset_iff_exists_norming {A : Finset X} {x₀ : X} (hx₀ : x₀ ∉ A) :
    x₀ ∈ fermatTorricelliFinset A ↔
      ∃ φ : X → StrongDual ℝ X,
        (∀ a ∈ A, IsNormingFunctional (φ a) (a - x₀)) ∧ ∑ a ∈ A, φ a = 0 := by
  classical
  rw [fermatTorricelliFinset_def,
    mem_fermatTorricelliSet_iff_exists_norming (p := fun a : A ↦ (a : X)) (x₀ := x₀)
      (fun a h ↦ hx₀ (h ▸ a.2))]
  constructor
  · rintro ⟨ψ, hψ, hsum⟩
    refine ⟨fun x ↦ if hx : x ∈ A then ψ ⟨x, hx⟩ else 0,
      fun a ha ↦ by simp only [ha, ↓reduceDIte]; exact hψ ⟨a, ha⟩, ?_⟩
    have h1 : ∑ a ∈ A, (if hx : a ∈ A then ψ ⟨a, hx⟩ else 0) = ∑ a : A, ψ a := by
      rw [← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
    rw [h1, hsum]
  · rintro ⟨φ, hφ, hsum⟩
    refine ⟨fun a : A ↦ φ a.1, fun a ↦ hφ a.1 a.2, ?_⟩
    rw [Finset.sum_coe_sort A φ]
    exact hsum

end DurierMichelot

/-! ### 4. Collinear Configurations and Sharpness Counterexample -/

section Collinear

/-- A tuple `p : Fin n → X` is *ordered along a line* if `p i = x₀ + t i • v` for some
monotone scalar sequence `t : Fin n → ℝ`. -/
def IsOrderedAlongLine {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (p : Fin n → X) : Prop :=
  ∃ (x₀ v : X) (t : Fin n → ℝ), Monotone t ∧ ∀ i, p i = x₀ + t i • v

/-- Unfolding characterization of `IsOrderedAlongLine`. -/
@[simp, grind =]
theorem isOrderedAlongLine_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    {p : Fin n → X} :
    IsOrderedAlongLine p ↔
      ∃ (x₀ v : X) (t : Fin n → ℝ), Monotone t ∧ ∀ i, p i = x₀ + t i • v :=
  Iff.rfl

/-- A tuple `p : Fin n → X` is *strictly ordered along a line* if `p i = x₀ + t i • v` for some
nonzero direction `v ≠ 0` and strictly monotone `t : Fin n → ℝ`. -/
def IsStrictlyOrderedAlongLine {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    (p : Fin n → X) : Prop :=
  ∃ (x₀ v : X) (t : Fin n → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, p i = x₀ + t i • v

/-- Unfolding characterization of `IsStrictlyOrderedAlongLine`. -/
@[simp, grind =]
theorem isStrictlyOrderedAlongLine_iff {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ}
    {p : Fin n → X} :
    IsStrictlyOrderedAlongLine p ↔
      ∃ (x₀ v : X) (t : Fin n → ℝ), v ≠ 0 ∧ StrictMono t ∧ ∀ i, p i = x₀ + t i • v :=
  Iff.rfl

/-- Every strictly ordered collinear tuple is ordered along a line. -/
theorem IsStrictlyOrderedAlongLine.isOrderedAlongLine {X : Type*} [AddCommGroup X] [Module ℝ X]
    {n : ℕ} {p : Fin n → X} (hp : IsStrictlyOrderedAlongLine p) : IsOrderedAlongLine p := by
  obtain ⟨x₀, v, t, -, hstrict, hrep⟩ := hp
  exact ⟨x₀, v, t, hstrict.monotone, hrep⟩

/-- For an odd number `2 * k + 1` of points ordered along a line in a real normed space, the
Fermat--Torricelli locus consists solely of the median point `p ⟨k, _⟩`. -/
theorem fermatTorricelliSet_odd_collinear {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} {p : Fin (2 * k + 1) → X} (hp : IsOrderedAlongLine p) :
    fermatTorricelliSet p = {p ⟨k, by omega⟩} := by
  obtain ⟨x₀, v, t, hmono, hrep⟩ := hp
  let mid : Fin (2 * k + 1) := ⟨k, by omega⟩
  have hsum_pair : ∀ y : X, fermatTorricelliObjective p y =
      ‖y - p mid‖ + ∑ j : Fin k, (‖y - p ⟨j.1, by omega⟩‖ +
        ‖y - p ⟨2 * k - j.1, by omega⟩‖) := fun y ↦ by
    unfold fermatTorricelliObjective
    let e : Option (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) :=
      { toFun := fun o ↦ match o with
          | none => mid
          | some (Sum.inl j) => ⟨j.1, by omega⟩
          | some (Sum.inr j) => ⟨2 * k - j.1, by omega⟩
        invFun := fun i ↦
          if hlt : i.1 < k then some (Sum.inl ⟨i.1, hlt⟩)
          else if hgt : k < i.1 then some (Sum.inr ⟨2 * k - i.1, by omega⟩)
          else none
        left_inv := fun o ↦ by
          rcases o with _ | j | j
          · simp [mid]
          · simp [j.2]
          · have h1 : ¬ (2 * k - j.1 < k) := by omega
            have h2 : k < 2 * k - j.1 := by omega
            simp only [h1, ↓reduceDIte, h2, Option.some.injEq, Sum.inr.injEq]
            ext; dsimp only; omega
        right_inv := fun i ↦ by
          by_cases hlt : i.1 < k
          · simp [hlt]
          · by_cases hgt : k < i.1
            · simp only [hlt, ↓reduceDIte, hgt]; ext; dsimp only; omega
            · simp only [hlt, ↓reduceDIte, hgt]; ext; dsimp only [mid]; omega }
    rw [← Equiv.sum_comp e (fun i ↦ ‖y - p i‖), Fintype.sum_option, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    rfl
  have hpair_ge : ∀ (y : X) (j : Fin k),
      ‖p mid - p ⟨j.1, by omega⟩‖ + ‖p mid - p ⟨2 * k - j.1, by omega⟩‖ ≤
        ‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - j.1, by omega⟩‖ := fun y j ↦ by
    have hle1 : (⟨j.1, by omega⟩ : Fin (2 * k + 1)) ≤ mid := by
      change j.1 ≤ k; omega
    have hle2 : mid ≤ (⟨2 * k - j.1, by omega⟩ : Fin (2 * k + 1)) := by
      change k ≤ 2 * k - j.1; omega
    have ht1 : t ⟨j.1, by omega⟩ ≤ t mid := hmono hle1
    have ht2 : t mid ≤ t ⟨2 * k - j.1, by omega⟩ := hmono hle2
    have hnorm_eq : ∀ {a b : Fin (2 * k + 1)}, t a ≤ t b →
        ‖p b - p a‖ = (t b - t a) * ‖v‖ := fun {a b} hab ↦ by
      rw [hrep b, hrep a, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    have hsum_mid : ‖p mid - p ⟨j.1, by omega⟩‖ + ‖p mid - p ⟨2 * k - j.1, by omega⟩‖ =
        ‖p ⟨2 * k - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖ := by
      rw [norm_sub_rev (p mid) (p ⟨2 * k - j.1, by omega⟩),
        hnorm_eq ht1, hnorm_eq ht2, hnorm_eq (ht1.trans ht2)]
      ring
    rw [hsum_mid]
    calc ‖p ⟨2 * k - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖
        = ‖(p ⟨2 * k - j.1, by omega⟩ - y) + (y - p ⟨j.1, by omega⟩)‖ := by
          congr 1; abel
      _ ≤ ‖p ⟨2 * k - j.1, by omega⟩ - y‖ + ‖y - p ⟨j.1, by omega⟩‖ := norm_add_le _ _
      _ = ‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - j.1, by omega⟩‖ := by
          rw [norm_sub_rev, add_comm]
  have hmid_mem : p mid ∈ fermatTorricelliSet p := fun y ↦ by
    rw [hsum_pair (p mid), hsum_pair y, sub_self, norm_zero, zero_add]
    have hsum_le : ∑ j : Fin k,
        (‖p mid - p ⟨j.1, by omega⟩‖ + ‖p mid - p ⟨2 * k - j.1, by omega⟩‖) ≤
        ∑ j : Fin k, (‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - j.1, by omega⟩‖) :=
      Finset.sum_le_sum fun j _ ↦ hpair_ge y j
    linarith [norm_nonneg (y - p mid)]
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · intro hy
    have hle := hy (p mid)
    rw [hsum_pair y, hsum_pair (p mid), sub_self, norm_zero, zero_add] at hle
    have hsum_le : ∑ j : Fin k,
        (‖p mid - p ⟨j.1, by omega⟩‖ + ‖p mid - p ⟨2 * k - j.1, by omega⟩‖) ≤
        ∑ j : Fin k, (‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - j.1, by omega⟩‖) :=
      Finset.sum_le_sum fun j _ ↦ hpair_ge y j
    have hzero : ‖y - p mid‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl
    exact hmid_mem

/-- In a strictly convex real normed space, the Fermat--Torricelli locus of `2 * k` (`k > 0`)
points ordered along a line is the median segment `segment ℝ (p ⟨k - 1, _⟩) (p ⟨k, _⟩)`. -/
theorem fermatTorricelliSet_even_collinear_of_strictConvexSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X]
    {k : ℕ} {p : Fin (2 * k) → X} (hp : IsOrderedAlongLine p) (hk : 0 < k) :
    fermatTorricelliSet p = segment ℝ (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩) := by
  obtain ⟨x₀, v, t, hmono, hrep⟩ := hp
  let lo : Fin (2 * k) := ⟨k - 1, by omega⟩
  let hi : Fin (2 * k) := ⟨k, by omega⟩
  have hsum_pair : ∀ y : X, fermatTorricelliObjective p y =
      ∑ j : Fin k, (‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖) := fun y ↦ by
    unfold fermatTorricelliObjective
    let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
      { toFun := fun s ↦ match s with
          | Sum.inl j => ⟨j.1, by omega⟩
          | Sum.inr j => ⟨2 * k - 1 - j.1, by omega⟩
        invFun := fun i ↦
          if hlt : i.1 < k then Sum.inl ⟨i.1, hlt⟩
          else Sum.inr ⟨2 * k - 1 - i.1, by omega⟩
        left_inv := fun s ↦ by
          rcases s with j | j
          · simp [j.2]
          · have h1 : ¬ (2 * k - 1 - j.1 < k) := by omega
            simp only [h1, ↓reduceDIte, Sum.inr.injEq]; ext; dsimp only; omega
        right_inv := fun i ↦ by
          by_cases hlt : i.1 < k
          · simp [hlt]
          · simp only [hlt, ↓reduceDIte]; ext; dsimp only; omega }
    rw [← Equiv.sum_comp e (fun i ↦ ‖y - p i‖), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    rfl
  have hpair_ge : ∀ (y : X) (j : Fin k),
      ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖ ≤
        ‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖ := fun y j ↦ by
    calc ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖
        = ‖(p ⟨2 * k - 1 - j.1, by omega⟩ - y) + (y - p ⟨j.1, by omega⟩)‖ := by
          congr 1; abel
      _ ≤ ‖p ⟨2 * k - 1 - j.1, by omega⟩ - y‖ + ‖y - p ⟨j.1, by omega⟩‖ := norm_add_le _ _
      _ = ‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖ := by
          rw [norm_sub_rev, add_comm]
  have hseg_eq : ∀ y ∈ segment ℝ (p lo) (p hi), ∀ j : Fin k,
      ‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖ =
        ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖ := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩ j
    let s : ℝ := a * t lo + b * t hi
    have hlo_hi : t lo ≤ t hi := hmono (show lo ≤ hi by change k - 1 ≤ k; omega)
    have hj_lo : t ⟨j.1, by omega⟩ ≤ t lo := hmono (by change j.1 ≤ k - 1; omega)
    have hhi_j : t hi ≤ t ⟨2 * k - 1 - j.1, by omega⟩ :=
      hmono (by change k ≤ 2 * k - 1 - j.1; omega)
    have hs_ge : t ⟨j.1, by omega⟩ ≤ s := by
      calc t ⟨j.1, by omega⟩ = (a + b) * t ⟨j.1, by omega⟩ := by rw [hab, one_mul]
        _ = a * t ⟨j.1, by omega⟩ + b * t ⟨j.1, by omega⟩ := add_mul a b _
        _ ≤ a * t lo + b * t hi :=
            add_le_add (mul_le_mul_of_nonneg_left hj_lo ha)
              (mul_le_mul_of_nonneg_left (hj_lo.trans hlo_hi) hb)
    have hs_le : s ≤ t ⟨2 * k - 1 - j.1, by omega⟩ := by
      calc a * t lo + b * t hi
          ≤ a * t ⟨2 * k - 1 - j.1, by omega⟩ + b * t ⟨2 * k - 1 - j.1, by omega⟩ :=
            add_le_add (mul_le_mul_of_nonneg_left (hlo_hi.trans hhi_j) ha)
              (mul_le_mul_of_nonneg_left hhi_j hb)
        _ = (a + b) * t ⟨2 * k - 1 - j.1, by omega⟩ := (add_mul a b _).symm
        _ = t ⟨2 * k - 1 - j.1, by omega⟩ := by rw [hab, one_mul]
    have hy_eq : a • p lo + b • p hi = x₀ + s • v := by
      rw [hrep lo, hrep hi, smul_add, smul_add, smul_smul, smul_smul]
      have h1 : a • x₀ + b • x₀ = x₀ := by rw [← add_smul, hab, one_smul]
      have h2 : (a * t lo) • v + (b * t hi) • v = s • v := by rw [← add_smul]
      calc a • x₀ + (a * t lo) • v + (b • x₀ + (b * t hi) • v)
          = (a • x₀ + b • x₀) + ((a * t lo) • v + (b * t hi) • v) := by abel
        _ = x₀ + s • v := by rw [h1, h2]
    rw [hy_eq, hrep ⟨j.1, by omega⟩, hrep ⟨2 * k - 1 - j.1, by omega⟩,
      add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← sub_smul, ← sub_smul, ← sub_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hs_ge),
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs_le),
      Real.norm_of_nonneg (sub_nonneg.mpr (hs_ge.trans hs_le))]
    ring
  have hseg_sub : segment ℝ (p lo) (p hi) ⊆ fermatTorricelliSet p := fun y hy z ↦ by
    rw [hsum_pair y, hsum_pair z]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hseg_eq y hy j]
    exact hpair_ge z j
  ext y
  constructor
  · intro hy
    have hlo_mem : p lo ∈ fermatTorricelliSet p := hseg_sub (left_mem_segment ℝ (p lo) (p hi))
    have heq_obj : fermatTorricelliObjective p y = fermatTorricelliObjective p (p lo) :=
      le_antisymm (hy (p lo)) (hlo_mem y)
    rw [hsum_pair y, hsum_pair (p lo)] at heq_obj
    have hsum_lo : ∑ j : Fin k,
        (‖p lo - p ⟨j.1, by omega⟩‖ + ‖p lo - p ⟨2 * k - 1 - j.1, by omega⟩‖) =
        ∑ j : Fin k, ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖ :=
      Finset.sum_congr rfl fun j _ ↦ hseg_eq (p lo) (left_mem_segment ℝ _ _) j
    rw [hsum_lo] at heq_obj
    have hdiff0 : ∑ j : Fin k,
        ((‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖) -
          ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖) = 0 := by
      rw [Finset.sum_sub_distrib, heq_obj, sub_self]
    let j₀ : Fin k := ⟨k - 1, by omega⟩
    have hj₀_eq : ‖y - p lo‖ + ‖y - p hi‖ = ‖p hi - p lo‖ := by
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ (‖y - p ⟨j.1, by omega⟩‖ + ‖y - p ⟨2 * k - 1 - j.1, by omega⟩‖) -
            ‖p ⟨2 * k - 1 - j.1, by omega⟩ - p ⟨j.1, by omega⟩‖ := fun j _ ↦
        sub_nonneg.mpr (hpair_ge y j)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 j₀ (Finset.mem_univ j₀)
      have hhi_idx : (⟨2 * k - 1 - j₀.1, by omega⟩ : Fin (2 * k)) = hi := by
        ext; dsimp [j₀, hi]; omega
      have hlo_idx : (⟨j₀.1, by omega⟩ : Fin (2 * k)) = lo := by
        ext; dsimp [j₀, lo]
      rw [hlo_idx, hhi_idx] at h0
      exact sub_eq_zero.mp h0
    have hadd_eq : ‖(y - p lo) + (p hi - y)‖ = ‖y - p lo‖ + ‖p hi - y‖ := by
      rw [show (y - p lo) + (p hi - y) = p hi - p lo by abel, norm_sub_rev (p hi) y]
      exact hj₀_eq.symm
    have hsr : SameRay ℝ (y - p lo) (p hi - y) :=
      (sameRay_iff_norm_add (x := y - p lo) (y := p hi - y)).mpr hadd_eq
    rcases hsr with h1 | h2 | ⟨r₁, r₂, hr₁, hr₂, hsmul⟩
    · have : y = p lo := sub_eq_zero.mp h1
      rw [this]; exact left_mem_segment ℝ _ _
    · have : y = p hi := (sub_eq_zero.mp h2).symm
      rw [this]; exact right_mem_segment ℝ _ _
    · have hden : 0 < r₁ + r₂ := add_pos hr₁ hr₂
      refine ⟨r₁ / (r₁ + r₂), r₂ / (r₁ + r₂), div_nonneg hr₁.le hden.le,
        div_nonneg hr₂.le hden.le, by rw [← add_div, div_self hden.ne'], ?_⟩
      have hlin : (r₁ + r₂) • y = r₁ • p lo + r₂ • p hi := by
        rw [add_smul]
        have hsub : r₁ • y - r₁ • p lo = r₂ • p hi - r₂ • y := by
          simpa [smul_sub] using hsmul
        calc r₁ • y + r₂ • y = (r₁ • y - r₁ • p lo) + r₁ • p lo + r₂ • y := by abel
          _ = (r₂ • p hi - r₂ • y) + r₁ • p lo + r₂ • y := by rw [hsub]
          _ = r₁ • p lo + r₂ • p hi := by abel
      have hmul := congrArg ((r₁ + r₂)⁻¹ • ·) hlin
      simp only [inv_smul_smul₀ hden.ne', smul_add, smul_smul, inv_mul_eq_div] at hmul
      exact hmul.symm
  · exact fun hy ↦ hseg_sub hy

/-- Counterexample refuting the unqualified even-collinear segment equality in general normed
spaces: in `Fin 2 → ℝ` with the supremum norm, `p 0 = ![0, -1]` and `p 1 = ![0, 1]` are strictly
ordered along a line, yet `![1, 0]` belongs to `fermatTorricelliSet p \ segment ℝ (p 0) (p 1)`. -/
theorem exists_not_fermatTorricelliSet_eq_segment_fin_two :
    ∃ p : Fin 2 → (Fin 2 → ℝ),
      p 0 = ![0, -1] ∧ p 1 = ![0, 1] ∧ IsStrictlyOrderedAlongLine p ∧
      (![1, 0] : Fin 2 → ℝ) ∈ fermatTorricelliSet p \ segment ℝ (p 0) (p 1) ∧
      fermatTorricelliSet p ≠ segment ℝ (p 0) (p 1) := by
  let p : Fin 2 → (Fin 2 → ℝ) := ![![0, -1], ![0, 1]]
  have hp0 : p 0 = ![0, -1] := rfl
  have hp1 : p 1 = ![0, 1] := rfl
  have hstrict : IsStrictlyOrderedAlongLine p := by
    refine ⟨0, ![0, 1], ![-1, 1], fun h ↦ by simpa using congrFun h 1, ?_, fun i ↦ ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i <;> ext j <;> fin_cases j <;> simp [p]
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ fermatTorricelliSet p := by
    intro y
    simp only [fermatTorricelliObjective_apply, Fin.sum_univ_two, hp0, hp1]
    have hnorm1 : ‖(![1, 0] : Fin 2 → ℝ) - ![0, -1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num
    have hnorm2 : ‖(![1, 0] : Fin 2 → ℝ) - ![0, 1]‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> norm_num
    have hdist : (2 : ℝ) ≤ ‖y - ![0, -1]‖ + ‖y - ![0, 1]‖ := by
      have h1 : |y 1 + 1| ≤ ‖y - ![0, -1]‖ := by
        have h := norm_le_pi_norm (y - ![0, -1]) 1
        simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.norm_eq_abs, sub_neg_eq_add] at h
        exact h
      have h2 : |y 1 - 1| ≤ ‖y - ![0, 1]‖ := by
        have h := norm_le_pi_norm (y - ![0, 1]) 1
        simp only [Pi.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Real.norm_eq_abs] at h
        exact h
      have h3 : (2 : ℝ) ≤ |y 1 + 1| + |y 1 - 1| := by
        rcases le_or_gt (y 1) (-1) with hle | hgt
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rcases le_or_gt (y 1) 1 with hle2 | hgt2
          · rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      linarith
    linarith
  have hnotmem : (![1, 0] : Fin 2 → ℝ) ∉ segment ℝ (p 0) (p 1) := by
    rintro ⟨a, b, -, -, -, hab⟩
    have h0 := congrFun hab 0
    simp [hp0, hp1] at h0
  refine ⟨p, hp0, hp1, hstrict, ⟨hmem, hnotmem⟩, fun heq ↦ hnotmem (heq ▸ hmem)⟩

end Collinear

end NormedSpace
