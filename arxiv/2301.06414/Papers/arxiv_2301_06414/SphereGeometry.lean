module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conrad Crowley, Marco Vitturi,
   "A conditional bound on sphere tangencies in all dimensions", arXiv:2301.06414,
   https://arxiv.org/abs/2301.06414v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Sphere Polynomials, Tangency Predicates, and Non-Degeneracy

Foundational geometry and real algebraic properties of spheres in $\mathbb{R}^n$
(`EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin n))`): defining quadratic polynomials, tangency
predicates and their equivalence with Mathlib's internal and external tangency predicates, and
$(B, D)$-non-degeneracy.

## Main declarations

* **Sphere polynomials and carrier bridge**:
  `Papers.arxiv_2301_06414.spherePoly`, `Papers.arxiv_2301_06414.spherePoly_def`,
  `Papers.arxiv_2301_06414.eval_spherePoly_eq`,
  `Papers.arxiv_2301_06414.mem_sphere_iff_eval_spherePoly_eq_zero`,
  `Papers.arxiv_2301_06414.ext_coe_of_pos`.
* **Sphere tangency**:
  `Papers.arxiv_2301_06414.AreTangentAt`, `Papers.arxiv_2301_06414.AreTangent`,
  `Papers.arxiv_2301_06414.areTangentAt_iff_ext_or_int`,
  `Papers.arxiv_2301_06414.areTangent_iff_dist_center`,
  `Papers.arxiv_2301_06414.AreTangentAt.eq_of_mem_inter`,
  `Papers.arxiv_2301_06414.AreTangentAt.lam_ne_one`,
  `Papers.arxiv_2301_06414.AreTangentAt.trans`,
  `Papers.arxiv_2301_06414.tangentPairs`.
* **Non-degeneracy**:
  `Papers.arxiv_2301_06414.NoThreeMutuallyTangent`,
  `Papers.arxiv_2301_06414.IsAlgebraicSubvarietyOfDegree`,
  `Papers.arxiv_2301_06414.IsNonDegenerate`,
  `Papers.arxiv_2301_06414.IsNonDegenerate.mono_subset`,
  `Papers.arxiv_2301_06414.tangentPairs_eq_empty_of_isNonDegenerate_lt_one`.

## Source correspondence

Formalizes preliminaries from `sphere_tangencies.tex`:
- Section 1 (`Definition 1`, lines 56-112): `NoThreeMutuallyTangent`,
  `IsAlgebraicSubvarietyOfDegree`, `IsNonDegenerate`, `tangentPairs`.
- Section 2 (`S_{x,r}`, tangency geometry, lines 114-130):
  `spherePoly`, `AreTangentAt`, `AreTangent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06414

open EuclideanGeometry EuclideanGeometry.Sphere MvPolynomial
open scoped RealInnerProductSpace

/-! ### Sphere polynomials and carrier bridge -/

section SpherePoly

variable {n : ℕ}

/-- The defining quadratic polynomial $S_{x,r}(X) = r^2 - \sum_{j=1}^n (X_j - x_j)^2$ of `σ`. -/
noncomputable def spherePoly (σ : Sphere (EuclideanSpace ℝ (Fin n))) : MvPolynomial (Fin n) ℝ :=
  C (σ.radius ^ 2) - ∑ j : Fin n, (X j - C (σ.center j)) ^ 2

/-- Definitional expansion of `Papers.arxiv_2301_06414.spherePoly`. -/
theorem spherePoly_def (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    spherePoly σ = C (σ.radius ^ 2) - ∑ j : Fin n, (X j - C (σ.center j)) ^ 2 := by
  unfold spherePoly; rfl

@[simp, grind =]
theorem eval_spherePoly_eq (σ : Sphere (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    eval (fun j ↦ x j) (spherePoly σ) = σ.radius ^ 2 - dist x σ.center ^ 2 := by
  rw [spherePoly_def, map_sub, eval_C, map_sum, EuclideanSpace.dist_sq_eq]
  exact congrArg (σ.radius ^ 2 - ·) (Finset.sum_congr rfl fun j _ ↦ by simp [Real.dist_eq, sq_abs])

/-- For `0 ≤ σ.radius`, membership `x ∈ σ` is equivalent to `eval x (spherePoly σ) = 0`. -/
theorem mem_sphere_iff_eval_spherePoly_eq_zero {σ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hr : 0 ≤ σ.radius) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ σ ↔ eval (fun j ↦ x j) (spherePoly σ) = 0 := by
  rw [eval_spherePoly_eq, mem_sphere, sub_eq_zero, eq_comm, sq_eq_sq₀ hr dist_nonneg]

private lemma coeff_X_sub_C_sq_single_two (c : ℝ) (j i : Fin n) :
    ((X j - C c : MvPolynomial (Fin n) ℝ) ^ 2).coeff (Finsupp.single i 2) =
      if j = i then 1 else 0 := by
  have hexp : (X j - C c : MvPolynomial (Fin n) ℝ) ^ 2 =
      X j ^ 2 - C (2 * c) * X j + C (c ^ 2) := by
    rw [sub_sq, C_mul, C_pow, show (C 2 : MvPolynomial (Fin n) ℝ) = 2 from map_ofNat C 2]; ring
  have hs0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 :=
    (Finsupp.single_ne_zero.mpr two_ne_zero).symm
  have hc1 : (C (2 * c) * X j : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i 2) = 0 := by
    rw [C_mul_X_eq_monomial, coeff_monomial, ite_eq_right_iff]; intro h
    have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h
    by_cases hji : j = i <;> simp [hji] at this
  have hc2 : (C (c ^ 2) : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i 2) = 0 := by
    rw [coeff_C, ite_eq_right_iff]; exact fun h ↦ (hs0 h).elim
  rw [hexp, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, hc1, hc2, sub_zero,
    add_zero, X_pow_eq_monomial, coeff_monomial]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Finsupp.single_left_inj two_ne_zero]

private lemma coeff_single_two_spherePoly (σ : Sphere (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    (spherePoly σ).coeff (Finsupp.single i 2) = -1 := by
  classical
  have hs0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 :=
    (Finsupp.single_ne_zero.mpr two_ne_zero).symm
  have hc0 : (C (σ.radius ^ 2) : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i 2) = 0 := by
    rw [coeff_C, ite_eq_right_iff]; exact fun h ↦ (hs0 h).elim
  rw [spherePoly_def, coeff_sub, hc0, zero_sub, coeff_sum]; simp [coeff_X_sub_C_sq_single_two]

/-- In dimension `1 ≤ n`, `spherePoly σ` is nonzero. -/
theorem spherePoly_ne_zero (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    spherePoly σ ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.single ⟨0, hn⟩ 2)) h0
  rw [coeff_single_two_spherePoly] at h; simp at h

@[simp, grind =]
theorem totalDegree_spherePoly (hn : 1 ≤ n) (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    (spherePoly σ).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · rw [spherePoly_def]
    refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
    refine (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun j _ ↦ (totalDegree_pow _ _).trans ?_)
    have hdeg : (X j - C (σ.center j) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))
    omega
  · have hmem : Finsupp.single ⟨0, hn⟩ 2 ∈ (spherePoly σ).support := by
      rw [mem_support_iff, coeff_single_two_spherePoly]; norm_num
    simpa [Finsupp.sum_single_index] using le_totalDegree hmem

/-- Two spheres of positive radii in `ℝⁿ` (`1 ≤ n`) with equal underlying sets are equal. -/
theorem ext_coe_of_pos (hn : 1 ≤ n) {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) :
    (σ₁ : Set (EuclideanSpace ℝ (Fin n))) = (σ₂ : Set (EuclideanSpace ℝ (Fin n))) ↔ σ₁ = σ₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hmem_pm : ∀ i : Fin n,
      σ₁.center + σ₁.radius • EuclideanSpace.single i (1 : ℝ) ∈ σ₂ ∧
      σ₁.center - σ₁.radius • EuclideanSpace.single i (1 : ℝ) ∈ σ₂ := fun i ↦ by
    have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
    have hplus : σ₁.center + σ₁.radius • EuclideanSpace.single i (1 : ℝ) ∈ σ₁ := by
      simp [mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos h₁, hnorm]
    have hminus : σ₁.center - σ₁.radius • EuclideanSpace.single i (1 : ℝ) ∈ σ₁ := by
      simp [mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos h₁, hnorm]
    exact ⟨Set.ext_iff.mp heq _ |>.mp hplus, Set.ext_iff.mp heq _ |>.mp hminus⟩
  have hc : σ₁.center = σ₂.center := by
    rw [← sub_eq_zero]; ext i
    have hp := (hmem_pm i).1; have hm := (hmem_pm i).2
    rw [mem_sphere, dist_eq_norm] at hp hm
    have hp2 : ‖(σ₁.center - σ₂.center) + σ₁.radius • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
        σ₂.radius ^ 2 := by simpa only [add_sub_right_comm] using congrArg (· ^ 2) hp
    have hm2 : ‖(σ₁.center - σ₂.center) - σ₁.radius • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 =
        σ₂.radius ^ 2 := by simpa only [sub_right_comm] using congrArg (· ^ 2) hm
    rw [norm_add_sq_real] at hp2; rw [norm_sub_sq_real] at hm2
    have hinner : ⟪σ₁.center - σ₂.center, σ₁.radius • EuclideanSpace.single i (1 : ℝ)⟫ = 0 := by
      linarith
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right] at hinner
    simp only [one_mul, starRingEnd_apply, star_trivial, mul_eq_zero, h₁.ne', false_or] at hinner
    exact hinner
  have hr : σ₁.radius = σ₂.radius := by
    have hp := (hmem_pm ⟨0, hn⟩).1
    have hnorm : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
    rw [mem_sphere, hc, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm, mul_one,
      Real.norm_eq_abs] at hp
    exact (sq_eq_sq₀ h₁.le h₂.le).mp (by rw [← sq_abs σ₁.radius, hp])
  exact Sphere.ext hc hr

end SpherePoly

/-! ### Sphere tangency predicates and basic geometry -/

section Tangency

variable {n : ℕ}

/-- Two spheres `σ₁` and `σ₂` in `ℝⁿ` are tangent at `x` if `x ∈ σ₁ ∩ σ₂` and the radius vectors
`x - σ₁.center` and `x - σ₂.center` are nonzero scalar multiples of each other. -/
def AreTangentAt (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ σ₁ ∧ x ∈ σ₂ ∧ ∃ lam : ℝ, lam ≠ 0 ∧ x - σ₂.center = lam • (x - σ₁.center)

/-- Definitional characterization of `Papers.arxiv_2301_06414.AreTangentAt`. -/
theorem areTangentAt_def (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    AreTangentAt σ₁ σ₂ x ↔
      x ∈ σ₁ ∧ x ∈ σ₂ ∧ ∃ lam : ℝ, lam ≠ 0 ∧ x - σ₂.center = lam • (x - σ₁.center) := by
  unfold AreTangentAt; exact Iff.rfl

@[simp, grind =]
theorem areTangentAt_iff {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} :
    AreTangentAt σ₁ σ₂ x ↔
      x ∈ σ₁ ∧ x ∈ σ₂ ∧ ∃ lam : ℝ, lam ≠ 0 ∧ x - σ₂.center = lam • (x - σ₁.center) := by
  unfold AreTangentAt; exact Iff.rfl

/-- Symmetry of `AreTangentAt`. -/
theorem AreTangentAt.symm {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h : AreTangentAt σ₁ σ₂ x) : AreTangentAt σ₂ σ₁ x := by
  rcases h with ⟨hx₁, hx₂, lam, hlam, heq⟩
  exact ⟨hx₂, hx₁, lam⁻¹, inv_ne_zero hlam, by rw [heq, smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩

/-- Commutativity of `AreTangentAt`. -/
theorem areTangentAt_comm {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} : AreTangentAt σ₁ σ₂ x ↔ AreTangentAt σ₂ σ₁ x :=
  ⟨AreTangentAt.symm, AreTangentAt.symm⟩

/-- Two spheres `σ₁` and `σ₂` in `ℝⁿ` are tangent if they are distinct and share a point of
tangency. -/
def AreTangent (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))) : Prop :=
  σ₁ ≠ σ₂ ∧ ∃ x, AreTangentAt σ₁ σ₂ x

/-- Definitional characterization of `Papers.arxiv_2301_06414.AreTangent`. -/
theorem areTangent_def (σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))) :
    AreTangent σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ ∃ x, AreTangentAt σ₁ σ₂ x := by
  unfold AreTangent; exact Iff.rfl

@[simp, grind =]
theorem areTangent_iff {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} :
    AreTangent σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ ∃ x, AreTangentAt σ₁ σ₂ x := by
  unfold AreTangent; exact Iff.rfl

/-- Symmetry of `AreTangent`. -/
theorem AreTangent.symm {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} (h : AreTangent σ₁ σ₂) :
    AreTangent σ₂ σ₁ := ⟨h.1.symm, let ⟨x, hx⟩ := h.2; ⟨x, hx.symm⟩⟩

/-- Commutativity of `AreTangent`. -/
theorem areTangent_comm {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))} :
    AreTangent σ₁ σ₂ ↔ AreTangent σ₂ σ₁ := ⟨AreTangent.symm, AreTangent.symm⟩

private lemma wbtw_of_sub_eq_neg_smul {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    {c₁ c₂ x : V} {lam : ℝ} (hlam : lam < 0) (heq : x - c₂ = lam • (x - c₁)) :
    Wbtw ℝ c₁ x c₂ := by
  have hden : 0 < 1 - lam := by linarith
  refine ⟨1 / (1 - lam), ⟨by positivity, div_le_one_of_le₀ (by linarith) hden.le⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have hc₂ : c₂ = c₁ + (1 - lam) • (x - c₁) := by
    calc c₂ = c₁ + ((x - c₁) - (x - c₂)) := by abel
      _ = c₁ + ((x - c₁) - lam • (x - c₁)) := by rw [heq]
      _ = c₁ + (1 - lam) • (x - c₁) := by module
  rw [hc₂, one_div]
  calc (1 - (1 - lam)⁻¹) • c₁ + (1 - lam)⁻¹ • (c₁ + (1 - lam) • (x - c₁))
      = c₁ + ((1 - lam)⁻¹ * (1 - lam)) • (x - c₁) := by module
    _ = c₁ + (1 : ℝ) • (x - c₁) := by rw [inv_mul_cancel₀ hden.ne']
    _ = x := by module

private lemma wbtw_of_sub_eq_pos_le_one_smul {V : Type*} [NormedAddCommGroup V] [Module ℝ V]
    {c₁ c₂ x : V} {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1)
    (heq : x - c₂ = lam • (x - c₁)) : Wbtw ℝ c₁ c₂ x := by
  refine ⟨1 - lam, ⟨by linarith, by linarith⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  have hc₂ : c₂ = c₁ + (1 - lam) • (x - c₁) := by
    calc c₂ = c₁ + ((x - c₁) - (x - c₂)) := by abel
      _ = c₁ + ((x - c₁) - lam • (x - c₁)) := by rw [heq]
      _ = c₁ + (1 - lam) • (x - c₁) := by module
  rw [hc₂]; module

/-- For spheres of positive radius, `AreTangentAt σ₁ σ₂ x` holds if and only if the spheres are
externally tangent at `x` or one is internally tangent to the other at `x`. -/
theorem areTangentAt_iff_ext_or_int {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) {x : EuclideanSpace ℝ (Fin n)} :
    AreTangentAt σ₁ σ₂ x ↔
      σ₁.IsExtTangentAt σ₂ x ∨ σ₁.IsIntTangentAt σ₂ x ∨ σ₂.IsIntTangentAt σ₁ x := by
  constructor
  · rintro ⟨hx₁, hx₂, lam, hlam, heq⟩
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · exact Or.inl ⟨hx₁, hx₂, wbtw_of_sub_eq_neg_smul hneg heq⟩
    · rcases le_or_gt lam 1 with hle | hgt
      · exact Or.inr (Or.inr ⟨hx₂, hx₁, wbtw_of_sub_eq_pos_le_one_smul hpos hle heq⟩)
      · have heq' : x - σ₁.center = lam⁻¹ • (x - σ₂.center) := by
          rw [heq, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
        exact Or.inr (Or.inl ⟨hx₁, hx₂,
          wbtw_of_sub_eq_pos_le_one_smul (inv_pos.mpr hpos) (inv_le_one_of_one_le₀ hgt.le) heq'⟩)
  · rintro (⟨hx₁, hx₂, t, _, hline⟩ | ⟨hx₁, hx₂, t, _, hline⟩ | ⟨hx₂, hx₁, t, _, hline⟩)
    · rw [AffineMap.lineMap_apply_module] at hline
      have ht0 : t ≠ 0 := fun h0 ↦ by
        have hc : x = σ₁.center := by rw [← hline, h0]; simp
        rw [hc, mem_sphere, dist_self] at hx₁; linarith
      have ht1 : t ≠ 1 := fun h1 ↦ by
        have hc : x = σ₂.center := by rw [← hline, h1]; simp
        rw [hc, mem_sphere, dist_self] at hx₂; linarith
      refine ⟨hx₁, hx₂, -((1 - t) / t),
        neg_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr ht1.symm) ht0), ?_⟩
      have h1 : x - σ₁.center = t • (σ₂.center - σ₁.center) := by rw [← hline]; module
      have h2 : x - σ₂.center = -(1 - t) • (σ₂.center - σ₁.center) := by rw [← hline]; module
      rw [h1, h2, smul_smul, neg_mul, div_mul_cancel₀ _ ht0]
    · rw [AffineMap.lineMap_apply_module] at hline
      have h1mt : 1 - t ≠ 0 := fun h0 ↦ by
        have hc : σ₁.center = x := by rw [← hline, show t = 1 by linarith]; simp
        rw [← hc, mem_sphere, dist_self] at hx₁; linarith
      refine ⟨hx₁, hx₂, (1 - t)⁻¹, inv_ne_zero h1mt, ?_⟩
      have hsub : x - σ₁.center = (1 - t) • (x - σ₂.center) := by rw [← hline]; module
      rw [hsub, smul_smul, inv_mul_cancel₀ h1mt, one_smul]
    · rw [AffineMap.lineMap_apply_module] at hline
      have h1mt : 1 - t ≠ 0 := fun h0 ↦ by
        have hc : σ₂.center = x := by rw [← hline, show t = 1 by linarith]; simp
        rw [← hc, mem_sphere, dist_self] at hx₂; linarith
      exact ⟨hx₁, hx₂, 1 - t, h1mt, by rw [← hline]; module⟩

/-- For distinct spheres of positive radius, tangency holds if and only if the distance between
their centers equals either the sum or the absolute difference of their radii. -/
theorem areTangent_iff_dist_center {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    (hne : σ₁ ≠ σ₂) (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius) :
    AreTangent σ₁ σ₂ ↔
      dist σ₁.center σ₂.center = σ₁.radius + σ₂.radius ∨
        dist σ₁.center σ₂.center = |σ₁.radius - σ₂.radius| := by
  rw [areTangent_iff, and_iff_right hne]
  simp_rw [areTangentAt_iff_ext_or_int h₁ h₂, exists_or]
  change (σ₁.IsExtTangent σ₂ ∨ σ₁.IsIntTangent σ₂ ∨ σ₂.IsIntTangent σ₁) ↔ _
  by_cases hn : n = 0
  · subst hn
    have hc : σ₁.center = σ₂.center := Subsingleton.elim _ _
    have hr : σ₁.radius ≠ σ₂.radius := fun h ↦ hne (Sphere.ext hc h)
    constructor
    · rintro (⟨x, hx₁, _, _⟩ | ⟨x, hx₁, _, _⟩ | ⟨x, _, hx₁, _⟩) <;>
        (rw [mem_sphere, Subsingleton.elim x σ₁.center, dist_self] at hx₁; linarith)
    · rw [hc, dist_self]
      rintro (hsum | hdiff)
      · linarith
      · exact (hr (sub_eq_zero.mp (abs_eq_zero.mp hdiff.symm))).elim
  · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      rw [nontrivial_iff]
      refine ⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, fun h ↦ ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, Nat.pos_of_ne_zero hn⟩) h
      simp at h0
    rw [isExtTangent_iff_dist_center, isIntTangent_iff_dist_center,
      isIntTangent_iff_dist_center, dist_comm σ₂.center σ₁.center]
    constructor
    · rintro (⟨hd, _, _⟩ | ⟨hd, _, _⟩ | ⟨hd, _, _⟩)
      · exact Or.inl hd
      · exact Or.inr (by rw [hd, abs_sub_comm, abs_of_nonneg (hd ▸ dist_nonneg)])
      · exact Or.inr (by rw [hd, abs_of_nonneg (hd ▸ dist_nonneg)])
    · rintro (hd | hd)
      · exact Or.inl ⟨hd, h₁.le, h₂.le⟩
      · rcases le_total σ₁.radius σ₂.radius with hle | hle
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hd
          exact Or.inr (Or.inl ⟨hd, h₁.le, h₂.le⟩)
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
          exact Or.inr (Or.inr ⟨hd, h₂.le, h₁.le⟩)

/-- If `x - σ₂.center = lam • (x - σ₁.center)` holds at an intersection point `x` of distinct
spheres `σ₁ ≠ σ₂` with `0 < σ₁.radius` and `0 < σ₂.radius`, then `lam ≠ 0` and `lam ≠ 1`. -/
theorem AreTangentAt.lam_ne_one {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hne : σ₁ ≠ σ₂)
    (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (hx₁ : x ∈ σ₁) (hx₂ : x ∈ σ₂) (hlam : x - σ₂.center = lam • (x - σ₁.center)) :
    lam ≠ 0 ∧ lam ≠ 1 := by
  have hnorm_eq : ‖x - σ₂.center‖ = |lam| * ‖x - σ₁.center‖ := by
    rw [hlam, norm_smul, Real.norm_eq_abs]
  rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hx₁, mem_sphere.mp hx₂] at hnorm_eq
  refine ⟨abs_pos.mp (pos_of_mul_pos_left (hnorm_eq ▸ h₂) h₁.le), fun h1 ↦ ?_⟩
  rw [h1, abs_one, one_mul] at hnorm_eq; rw [h1, one_smul] at hlam
  have hc : σ₁.center = σ₂.center := by
    calc σ₁.center = x - (x - σ₁.center) := by abel
      _ = x - (x - σ₂.center) := by rw [← hlam]
      _ = σ₂.center := by abel
  exact hne (Sphere.ext hc hnorm_eq.symm)

/-- Two distinct tangent spheres of positive radius intersect at a unique point. -/
theorem AreTangentAt.eq_of_mem_inter {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x x' : EuclideanSpace ℝ (Fin n)} (hne : σ₁ ≠ σ₂)
    (h₁_pos : 0 < σ₁.radius) (h₂_pos : 0 < σ₂.radius)
    (h : AreTangentAt σ₁ σ₂ x) (hx₁ : x' ∈ σ₁) (hx₂ : x' ∈ σ₂) : x' = x := by
  rcases h with ⟨h₁, h₂, lam, _, hlam⟩
  have ⟨_, hlam1⟩ := lam_ne_one hne h₁_pos h₂_pos h₁ h₂ hlam
  have hperp : ⟪σ₂.center -ᵥ σ₁.center, x' -ᵥ x⟫ = 0 :=
    inner_vsub_vsub_of_mem_sphere_of_mem_sphere h₁ hx₁ h₂ hx₂
  have hdiff : σ₂.center -ᵥ σ₁.center = (1 - lam) • (x - σ₁.center) := by
    rw [vsub_eq_sub]
    calc σ₂.center - σ₁.center = (x - σ₁.center) - (x - σ₂.center) := by abel
      _ = (x - σ₁.center) - lam • (x - σ₁.center) := by rw [hlam]
      _ = (1 - lam) • (x - σ₁.center) := by module
  rw [hdiff, real_inner_smul_left, vsub_eq_sub, mul_eq_zero] at hperp
  have hinner : ⟪x - σ₁.center, x' - x⟫ = 0 := hperp.resolve_left (sub_ne_zero.mpr hlam1.symm)
  have hsq1 : ‖x' - σ₁.center‖ ^ 2 = σ₁.radius ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp hx₁]
  have hsq2 : ‖x - σ₁.center‖ ^ 2 = σ₁.radius ^ 2 := by rw [← dist_eq_norm, mem_sphere.mp h₁]
  have hdecomp : ‖x' - σ₁.center‖ ^ 2 = ‖x' - x‖ ^ 2 + 2 * ⟪x' - x, x - σ₁.center⟫ +
      ‖x - σ₁.center‖ ^ 2 := by
    rw [show x' - σ₁.center = (x' - x) + (x - σ₁.center) by abel, norm_add_sq_real]
  rw [real_inner_comm, hinner, mul_zero, add_zero, hsq1, hsq2] at hdecomp
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

private lemma eq_of_mem_inter_aux {σ₁ σ₂ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x x' : EuclideanSpace ℝ (Fin n)} (hne : σ₁ ≠ σ₂) (h : AreTangentAt σ₁ σ₂ x)
    (hx₁ : x' ∈ σ₁) (hx₂ : x' ∈ σ₂) : x' = x := by
  rcases h with ⟨h₁, h₂, lam, hlam0, hlam⟩
  by_cases hr₁ : σ₁.radius = 0
  · rw [mem_sphere, hr₁, dist_eq_zero] at h₁ hx₁; exact hx₁.trans h₁.symm
  · by_cases hr₂ : σ₂.radius = 0
    · rw [mem_sphere, hr₂, dist_eq_zero] at h₂ hx₂; exact hx₂.trans h₂.symm
    · exact AreTangentAt.eq_of_mem_inter hne
        (lt_of_le_of_ne (radius_nonneg_of_mem h₁) (Ne.symm hr₁))
        (lt_of_le_of_ne (radius_nonneg_of_mem h₂) (Ne.symm hr₂))
        ⟨h₁, h₂, lam, hlam0, hlam⟩ hx₁ hx₂

/-- Transitivity of `AreTangentAt` for positive-radius spheres at a common point `x`. -/
theorem AreTangentAt.trans {σ₁ σ₂ σ₃ : Sphere (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (h₁ : 0 < σ₁.radius) (h₂ : 0 < σ₂.radius)
    (h₃ : 0 < σ₃.radius) (h₁₂ : AreTangentAt σ₁ σ₂ x) (h₁₃ : AreTangentAt σ₁ σ₃ x) :
    AreTangentAt σ₂ σ₃ x := by
  rcases h₁₂ with ⟨hx₁, hx₂, l₁, _, heq₁⟩; rcases h₁₃ with ⟨_, hx₃, l₂, _, heq₂⟩
  have hn₁ : ‖x - σ₂.center‖ = |l₁| * ‖x - σ₁.center‖ := by rw [heq₁, norm_smul, Real.norm_eq_abs]
  have hn₂ : ‖x - σ₃.center‖ = |l₂| * ‖x - σ₁.center‖ := by rw [heq₂, norm_smul, Real.norm_eq_abs]
  rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hx₁, mem_sphere.mp hx₂] at hn₁
  rw [← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hx₁, mem_sphere.mp hx₃] at hn₂
  have hl₁ : l₁ ≠ 0 := abs_pos.mp (pos_of_mul_pos_left (hn₁ ▸ h₂) h₁.le)
  have hl₂ : l₂ ≠ 0 := abs_pos.mp (pos_of_mul_pos_left (hn₂ ▸ h₃) h₁.le)
  exact ⟨hx₂, hx₃, l₂ * l₁⁻¹, mul_ne_zero hl₂ (inv_ne_zero hl₁),
    by rw [heq₂, heq₁, smul_smul, mul_assoc, inv_mul_cancel₀ hl₁, mul_one]⟩

/-- The finset of ordered distinct tangent pairs `(σ, σ')` in a finite collection `𝒞` of spheres. -/
noncomputable def tangentPairs (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    Finset (Sphere (EuclideanSpace ℝ (Fin n)) × Sphere (EuclideanSpace ℝ (Fin n))) := by
  classical exact (𝒞 ×ˢ 𝒞).filter fun p ↦ p.1 ≠ p.2 ∧ AreTangent p.1 p.2

/-- Definitional membership characterization of `Papers.arxiv_2301_06414.tangentPairs`. -/
theorem tangentPairs_def (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    ∀ p, p ∈ tangentPairs 𝒞 ↔ p.1 ∈ 𝒞 ∧ p.2 ∈ 𝒞 ∧ p.1 ≠ p.2 ∧ AreTangent p.1 p.2 := by
  classical intro p; rw [tangentPairs, Finset.mem_filter, Finset.mem_product]; tauto

@[simp, grind =]
theorem mem_tangentPairs_iff {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {p : Sphere (EuclideanSpace ℝ (Fin n)) × Sphere (EuclideanSpace ℝ (Fin n))} :
    p ∈ tangentPairs 𝒞 ↔ p.1 ∈ 𝒞 ∧ p.2 ∈ 𝒞 ∧ AreTangent p.1 p.2 := by
  rw [tangentPairs_def]
  exact ⟨fun ⟨h1, h2, _, h⟩ ↦ ⟨h1, h2, h⟩, fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.1, h⟩⟩

end Tangency

/-! ### Non-degeneracy conditions -/

section NonDegenerate

variable {n : ℕ}

/-- A collection `𝒞` of spheres has no three mutually tangent spheres at a common point. -/
def NoThreeMutuallyTangent (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, ∀ σ₃ ∈ 𝒞, ∀ x,
    σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
      ¬ (AreTangentAt σ₁ σ₂ x ∧ AreTangentAt σ₁ σ₃ x ∧ AreTangentAt σ₂ σ₃ x)

/-- Definitional characterization of `Papers.arxiv_2301_06414.NoThreeMutuallyTangent`. -/
theorem noThreeMutuallyTangent_def (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) :
    NoThreeMutuallyTangent 𝒞 ↔
      ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, ∀ σ₃ ∈ 𝒞, ∀ x,
        σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
          ¬ (AreTangentAt σ₁ σ₂ x ∧ AreTangentAt σ₁ σ₃ x ∧ AreTangentAt σ₂ σ₃ x) := by
  unfold NoThreeMutuallyTangent; exact Iff.rfl

@[simp, grind =]
theorem noThreeMutuallyTangent_iff {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} :
    NoThreeMutuallyTangent 𝒞 ↔
      ∀ σ₁ ∈ 𝒞, ∀ σ₂ ∈ 𝒞, ∀ σ₃ ∈ 𝒞, ∀ x,
        σ₁ ≠ σ₂ → σ₁ ≠ σ₃ → σ₂ ≠ σ₃ →
          ¬ (AreTangentAt σ₁ σ₂ x ∧ AreTangentAt σ₁ σ₃ x ∧ AreTangentAt σ₂ σ₃ x) := by
  unfold NoThreeMutuallyTangent; exact Iff.rfl

/-- `Γ` is a proper algebraic subvariety of `σ` of degree at most `d` if `Γ ⊂ σ` strictly and `Γ`
is the common zero locus in `ℝⁿ` of finitely many nonzero polynomials whose degree product is at
most `d`. -/
def IsAlgebraicSubvarietyOfDegree (σ : Sphere (EuclideanSpace ℝ (Fin n))) (d : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Γ ⊂ (σ : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin n) ℝ),
      (∀ i, f i ≠ 0) ∧ ((∏ i, max 1 (f i).totalDegree : ℕ) : ℝ) ≤ d ∧
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹' TauCeti.affineZeroLocus f = Γ

/-- Definitional characterization of `Papers.arxiv_2301_06414.IsAlgebraicSubvarietyOfDegree`. -/
theorem isAlgebraicSubvarietyOfDegree_def (σ : Sphere (EuclideanSpace ℝ (Fin n))) (d : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    IsAlgebraicSubvarietyOfDegree σ d Γ ↔
      Γ ⊂ (σ : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin n) ℝ),
          (∀ i, f i ≠ 0) ∧ ((∏ i, max 1 (f i).totalDegree : ℕ) : ℝ) ≤ d ∧
          (fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
            TauCeti.affineZeroLocus f = Γ := by
  unfold IsAlgebraicSubvarietyOfDegree; exact Iff.rfl

@[simp, grind =]
theorem isAlgebraicSubvarietyOfDegree_iff {σ : Sphere (EuclideanSpace ℝ (Fin n))} {d : ℝ}
    {Γ : Set (EuclideanSpace ℝ (Fin n))} :
    IsAlgebraicSubvarietyOfDegree σ d Γ ↔
      Γ ⊂ (σ : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∃ (k : ℕ) (f : Fin k → MvPolynomial (Fin n) ℝ),
          (∀ i, f i ≠ 0) ∧ ((∏ i, max 1 (f i).totalDegree : ℕ) : ℝ) ≤ d ∧
          (fun x : EuclideanSpace ℝ (Fin n) ↦ (x : Fin n → ℝ)) ⁻¹'
            TauCeti.affineZeroLocus f = Γ := by
  unfold IsAlgebraicSubvarietyOfDegree; exact Iff.rfl

/-- A finite collection `𝒞` of spheres is `(B, D)`-non-degenerate if no three spheres are mutually
tangent at a common point and on every sphere `σ ∈ 𝒞`, every proper algebraic subvariety `Γ ⊂ σ`
of degree at most `2 * D` contains at most `B` points of tangency with other spheres of `𝒞`. -/
def IsNonDegenerate (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (B D : ℝ) : Prop :=
  NoThreeMutuallyTangent 𝒞 ∧
    ∀ σ ∈ 𝒞, ∀ Γ, IsAlgebraicSubvarietyOfDegree σ (2 * D) Γ →
      ({x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard : ℝ) ≤ B

/-- Definitional characterization of `Papers.arxiv_2301_06414.IsNonDegenerate`. -/
theorem isNonDegenerate_def (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))) (B D : ℝ) :
    IsNonDegenerate 𝒞 B D ↔
      NoThreeMutuallyTangent 𝒞 ∧
        ∀ σ ∈ 𝒞, ∀ Γ, IsAlgebraicSubvarietyOfDegree σ (2 * D) Γ →
          ({x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard : ℝ) ≤ B := by
  unfold IsNonDegenerate; exact Iff.rfl

@[simp, grind =]
theorem isNonDegenerate_iff {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} {B D : ℝ} :
    IsNonDegenerate 𝒞 B D ↔
      NoThreeMutuallyTangent 𝒞 ∧
        ∀ σ ∈ 𝒞, ∀ Γ, IsAlgebraicSubvarietyOfDegree σ (2 * D) Γ →
          ({x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.ncard : ℝ) ≤ B := by
  unfold IsNonDegenerate; exact Iff.rfl

/-- The set of points at which `σ` is tangent to another sphere in `𝒞` is finite. -/
theorem finite_tangencyPoints (𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n))))
    (σ : Sphere (EuclideanSpace ℝ (Fin n))) :
    {x | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.Finite := by
  classical
  have hsub : {x | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x} ⊆
      ⋃ σ' ∈ (𝒞 : Set (Sphere (EuclideanSpace ℝ (Fin n)))), {x | σ' ≠ σ ∧ AreTangentAt σ σ' x} :=
    fun x ⟨σ', hσ', hne, htan⟩ ↦ Set.mem_biUnion hσ' ⟨hne, htan⟩
  refine (𝒞.finite_toSet.biUnion fun σ' _ ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun x ⟨hne, hx⟩ y ⟨_, hy⟩ ↦
    (eq_of_mem_inter_aux hne.symm hx hy.1 hy.2.1).symm

/-- Non-degeneracy is inherited by subcollections `𝒟 ⊆ 𝒞`. -/
theorem IsNonDegenerate.mono_subset {𝒟 𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))}
    {B D : ℝ} (hsub : 𝒟 ⊆ 𝒞) (h : IsNonDegenerate 𝒞 B D) : IsNonDegenerate 𝒟 B D := by
  refine ⟨fun σ₁ h₁ σ₂ h₂ σ₃ h₃ x h₁₂ h₁₃ h₂₃ ↦
    h.1 σ₁ (hsub h₁) σ₂ (hsub h₂) σ₃ (hsub h₃) x h₁₂ h₁₃ h₂₃, fun σ hσ Γ hΓ ↦ ?_⟩
  have hfin : {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x}.Finite :=
    (finite_tangencyPoints 𝒞 σ).subset fun _ hx ↦ hx.2
  have hinc : {x ∈ Γ | ∃ σ' ∈ 𝒟, σ' ≠ σ ∧ AreTangentAt σ σ' x} ⊆
      {x ∈ Γ | ∃ σ' ∈ 𝒞, σ' ≠ σ ∧ AreTangentAt σ σ' x} :=
    fun _ ⟨hxΓ, σ', hσ', hne, htan⟩ ↦ ⟨hxΓ, σ', hsub hσ', hne, htan⟩
  exact le_trans (by exact_mod_cast Set.ncard_le_ncard hinc hfin) (h.2 σ (hsub hσ) Γ hΓ)

/-- In dimension `2 ≤ n`, if a collection of positive-radius spheres is `(B, D)`-non-degenerate
with `1 ≤ D`, `0 < B`, and `B < 1`, then it contains no tangent pairs. -/
theorem tangentPairs_eq_empty_of_isNonDegenerate_lt_one (hn : 2 ≤ n)
    {𝒞 : Finset (Sphere (EuclideanSpace ℝ (Fin n)))} {B D : ℝ}
    (hD : 1 ≤ D) (hB0 : 0 < B) (hB1 : B < 1) (hpos : ∀ σ ∈ 𝒞, 0 < σ.radius)
    (hnd : IsNonDegenerate 𝒞 B D) : tangentPairs 𝒞 = ∅ := by
  by_contra hne
  obtain ⟨⟨σ, σ'⟩, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rcases mem_tangentPairs_iff.mp hp with ⟨hσ, hσ', htan_pair⟩
  rcases areTangent_iff.mp htan_pair with ⟨hσne, x, htan⟩
  have hn1 : 1 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let f : Fin 2 → MvPolynomial (Fin n) ℝ := ![spherePoly σ, X i0 - C (x i0)]
  let Γ : Set (EuclideanSpace ℝ (Fin n)) :=
    (fun y : EuclideanSpace ℝ (Fin n) ↦ (y : Fin n → ℝ)) ⁻¹' TauCeti.affineZeroLocus f
  have hσpos : 0 < σ.radius := hpos σ hσ
  have hΓsub : Γ ⊂ (σ : Set (EuclideanSpace ℝ (Fin n))) := by
    refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
    · have hy0 := (TauCeti.mem_affineZeroLocus.mp hy) 0
      simp only [f, Matrix.cons_val_zero] at hy0
      exact (mem_sphere_iff_eval_spherePoly_eq_zero hσpos.le).mpr hy0
    · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
      have he0 : ‖e0‖ = 1 := by simp [e0]
      let y₁ := σ.center + σ.radius • e0; let y₂ := σ.center - σ.radius • e0
      have hy₁σ : y₁ ∈ σ := by
        simp [y₁, mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos hσpos, he0]
      have hy₂σ : y₂ ∈ σ := by
        simp [y₂, mem_sphere, norm_smul, Real.norm_eq_abs, abs_of_pos hσpos, he0]
      have hy₁1 := (TauCeti.mem_affineZeroLocus.mp (hsub hy₁σ)) 1
      have hy₂1 := (TauCeti.mem_affineZeroLocus.mp (hsub hy₂σ)) 1
      simp only [f, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_sub, eval_X, eval_C,
        sub_eq_zero] at hy₁1 hy₂1
      have hy1_val : y₁ i0 = σ.center i0 + σ.radius := by simp [y₁, e0]
      have hy2_val : y₂ i0 = σ.center i0 - σ.radius := by simp [y₂, e0]
      have hy1_other : y₁ i1 = σ.center i1 := by simp [y₁, e0, hi01.symm]
      linarith [hy1_other]
  have hf_nz : ∀ i : Fin 2, f i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact spherePoly_ne_zero hn1 σ
    · intro h0
      have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff (Finsupp.single i0 1)) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      change (X i0 - C (x i0) : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single i0 1) = 0 at hc
      rw [coeff_sub, coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, coeff_C] at hc
      have hs0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hs0 h).elim, sub_zero] at hc
      exact one_ne_zero hc
  have hf_deg : ((∏ i : Fin 2, max 1 (f i).totalDegree : ℕ) : ℝ) ≤ 2 * D := by
    have hdeg1 : (X i0 - C (x i0) : MvPolynomial (Fin n) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]) (by rw [totalDegree_C]; omega))
    have hprod : ∏ i : Fin 2, max 1 (f i).totalDegree = 2 := by
      rw [Fin.prod_univ_two]
      change max 1 (spherePoly σ).totalDegree * max 1 (X i0 - C (x i0)).totalDegree = 2
      rw [totalDegree_spherePoly hn1 σ, max_eq_left hdeg1]; omega
    rw [hprod]; norm_num; linarith
  have hxΓ : x ∈ Γ := by
    rw [Set.mem_preimage, TauCeti.mem_affineZeroLocus]; intro i; fin_cases i
    · exact (mem_sphere_iff_eval_spherePoly_eq_zero hσpos.le).mp htan.1
    · simp [f]
  have hfin_set : {y ∈ Γ | ∃ σ'' ∈ 𝒞, σ'' ≠ σ ∧ AreTangentAt σ σ'' y}.Finite :=
    (finite_tangencyPoints 𝒞 σ).subset fun _ ⟨_, h⟩ ↦ h
  have hpos_card : 0 < {y ∈ Γ | ∃ σ'' ∈ 𝒞, σ'' ≠ σ ∧ AreTangentAt σ σ'' y}.ncard :=
    (Set.ncard_pos hfin_set).mpr ⟨x, hxΓ, σ', hσ', hσne.symm, htan⟩
  have hle_B := hnd.2 σ hσ Γ ⟨hΓsub, 2, f, hf_nz, hf_deg, rfl⟩
  have hge1 : (1 : ℝ) ≤ ({y ∈ Γ | ∃ σ'' ∈ 𝒞, σ'' ≠ σ ∧ AreTangentAt σ σ'' y}.ncard : ℝ) := by
    exact_mod_cast hpos_card
  have hB_sq : B * B < B := mul_lt_of_lt_one_left hB0 hB1
  nlinarith [hB_sq, hle_B, hge1]

end NonDegenerate

end Papers.arxiv_2301_06414

end
