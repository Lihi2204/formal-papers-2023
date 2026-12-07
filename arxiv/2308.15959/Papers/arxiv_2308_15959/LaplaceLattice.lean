module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.ConjugateNetsAndDarboux

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidimensional Laplace Transformations and the $Q(A_{N-1})$ Root Lattice

This module formalizes the multidimensional Laplace transformation theory at the end of Section 3.2
of Adam Doliwa, *"Bäcklund transformations as integrable discretization. The geometric approach"*,
`arXiv:2308.15959v3`, under standard Lean axioms.

## Main declarations

* `laplaceTransformND`, `laplaceInvariant`, `laplaceTransformND_eq_darboux`: the `ij`-Laplace
  transform `r^{(i)}_{(j)} = r - a_{ji}⁻¹ • ∂_i r` of an `N`-dimensional conjugate net, its
  Laplace invariant `∂_j a_{ji} - a_{ij} a_{ji}`, and its Darboux-variable representation
  `r - (h_j / β_{ij}) • X_i`.
* `coordPartial_laplaceTransformND_focal`, `coordPartial_laplaceTransformND_parallel`,
  `coordPartial_laplaceTransformND_darboux`, `coordPartial_laplaceTransformND_other`: focal
  tangency of `∂_j r^{(i)}_{(j)}` along the `i`-th tangent congruence line `r^{(i)}_{(j)} - r`,
  the Darboux-variable focal derivative formula, and transverse coordinate derivatives.
* `laplaceTransformCoeff`, `laplaceTransformND_isConjugateNetOn`: explicit transformed Laplace
  coefficients and closure of multidimensional conjugate nets under the `ij`-Laplace
  transformation.
* `laplaceTransformND_involution`, `laplaceTransformND_chain`, `laplaceTransformND_comm_target`,
  `laplaceTransformND_rootLattice_identities`: the three `Q(A_{N-1})` root-lattice identities
  `(r^{(i)}_{(j)})^{(j)}_{(i)} = r`, `(r^{(i)}_{(j)})^{(j)}_{(k)} = r^{(i)}_{(k)}`, and
  `(r^{(i)}_{(j)})^{(k)}_{(i)} = r^{(k)}_{(j)}`.
* `laplaceWitnessDomain`, `laplaceWitnessNet`, `laplaceWitnessCoeff`,
  `laplaceWitness_rootLattice`: smooth curved three-dimensional conjugate net in
  `EuclideanSpace ℝ (Fin 3)` with nonvanishing Laplace invariants and pairwise distinct transformed
  nets satisfying all three `Q(A_2)` identities jointly.

## Source correspondence

Corresponds to `OCNMP_Special_1_Doliwa.tex` (Section 3.2,
lines 613–621):
* Eq. (3.16) and lines 613–616: `laplaceTransformND`, `laplaceInvariant`,
  `laplaceTransformND_eq_darboux`, `coordPartial_laplaceTransformND_focal`,
  `coordPartial_laplaceTransformND_parallel`, `coordPartial_laplaceTransformND_darboux`,
  `laplaceTransformCoeff`, `laplaceTransformND_isConjugateNetOn`.
* Eq. (3.17) and lines 617–621: `laplaceTransformND_involution`, `laplaceTransformND_chain`,
  `laplaceTransformND_comm_target`, `laplaceTransformND_rootLattice_identities`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped ContDiff Topology

namespace Papers.arxiv_2308_15959

open CoordPartial

/-! ### 1. Multidimensional Laplace Transform and Focal Tangency -/

section FocalTangency

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `ij`-Laplace transform `r^{(i)}_{(j)} = r - a_{ji}⁻¹ • ∂_i r`, giving the `j`-th focal
net of the `i`-th tangent congruence of an `N`-dimensional conjugate net `r`. -/
noncomputable def laplaceTransformND (r : (Fin N → ℝ) → E)
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) (i j : Fin N) (x : Fin N → ℝ) : E :=
  r x - (a j i x)⁻¹ • coordPartial r i x

/-- Definitional unfolding of `laplaceTransformND`. -/
theorem laplaceTransformND_def (r : (Fin N → ℝ) → E)
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) (i j : Fin N) (x : Fin N → ℝ) :
    laplaceTransformND r a i j x = r x - (a j i x)⁻¹ • coordPartial r i x := by rfl

/-- Pointwise evaluation of `laplaceTransformND`. -/
@[simp, grind =]
theorem laplaceTransformND_apply (r : (Fin N → ℝ) → E)
    (a : Fin N → Fin N → (Fin N → ℝ) → ℝ) (i j : Fin N) (x : Fin N → ℝ) :
    laplaceTransformND r a i j x = r x - (a j i x)⁻¹ • coordPartial r i x := by rfl

/-- The `(i, j)`-Laplace invariant `∂_j a_{ji} - a_{ij} a_{ji}` governing non-degeneracy of the
`ij`-Laplace transform `r^{(i)}_{(j)}`. -/
noncomputable def laplaceInvariant (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) : ℝ :=
  coordPartial (a j i) j x - a i j x * a j i x

/-- Definitional unfolding of `laplaceInvariant`. -/
theorem laplaceInvariant_def (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    laplaceInvariant a i j x = coordPartial (a j i) j x - a i j x * a j i x := by rfl

/-- Pointwise evaluation of `laplaceInvariant`. -/
@[simp, grind =]
theorem laplaceInvariant_apply (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j : Fin N) (x : Fin N → ℝ) :
    laplaceInvariant a i j x = coordPartial (a j i) j x - a i j x * a j i x := by rfl

/-- Representation of the `ij`-Laplace transform in Darboux variables `(X_i, h_i, β_{ij})`:
`r^{(i)}_{(j)} = r - (h_j / β_{ij}) • X_i`. -/
theorem laplaceTransformND_eq_darboux {r : (Fin N → ℝ) → E}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {X : Fin N → (Fin N → ℝ) → E}
    {h : Fin N → (Fin N → ℝ) → ℝ} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j : Fin N} {x : Fin N → ℝ}
    (hrX : coordPartial r i x = h i x • X i x)
    (haji : a j i x = coordPartial (h j) i x / h j x)
    (hhβ : coordPartial (h j) i x = β i j x * h i x)
    (hhi : h i x ≠ 0) (hhj : h j x ≠ 0) (hβij : β i j x ≠ 0) :
    laplaceTransformND r a i j x = r x - (h j x / β i j x) • X i x := by
  rw [laplaceTransformND_apply, hrX, haji, hhβ, smul_smul]
  congr 2
  field_simp

/-- Focal derivative identity for `r^{(i)}_{(j)}`: its `j`-th coordinate partial derivative is
proportional to `∂_i r` with factor `(∂_j a_{ji} - a_{ij} a_{ji}) / a_{ji}^2`. -/
theorem coordPartial_laplaceTransformND_focal {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hij : i ≠ j)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0) :
    coordPartial (laplaceTransformND r a i j) j x =
      (laplaceInvariant a i j x / a j i x ^ 2) • coordPartial r i x := by
  have hU := hr.isOpen
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hr_j : DifferentiableAt ℝ (fun t ↦ r (Function.update x j t)) (x j) :=
    hr.contDiffOn.differentiableAt_update hU h13 hx j
  have hri_j : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x j t)) (x j) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU h12 hx j
  have ha_j : DifferentiableAt ℝ (fun t ↦ a j i (Function.update x j t)) (x j) :=
    ha.differentiableAt_update hU le_rfl hx j
  have hainv_j : DifferentiableAt ℝ (fun t ↦ (a j i (Function.update x j t))⁻¹) (x j) :=
    ha_j.inv (by simpa using haji)
  have heq : laplaceTransformND r a i j = fun y ↦ r y - (a j i y)⁻¹ • coordPartial r i y := rfl
  nth_rw 1 [heq]
  rw [coordPartial_sub hr_j (hainv_j.smul hri_j), coordPartial_smul hainv_j hri_j,
    coordPartial_inv ha_j haji, hr.laplace_eq hij x hx, laplaceInvariant_apply]
  have h1 : (a j i x)⁻¹ * a j i x = 1 := inv_mul_cancel₀ haji
  have h2 : -(-coordPartial (a j i) j x / a j i x ^ 2) - (a j i x)⁻¹ * a i j x =
      (coordPartial (a j i) j x - a i j x * a j i x) / a j i x ^ 2 := by
    field_simp
  have hvec : coordPartial r j x -
      ((-coordPartial (a j i) j x / a j i x ^ 2) • coordPartial r i x +
        (a j i x)⁻¹ • (a i j x • coordPartial r i x + a j i x • coordPartial r j x)) =
      (-(-coordPartial (a j i) j x / a j i x ^ 2) - (a j i x)⁻¹ * a i j x) • coordPartial r i x +
        (1 - (a j i x)⁻¹ * a j i x) • coordPartial r j x := by
    module
  rw [hvec, h1, h2, sub_self, zero_smul, add_zero]

/-- Focal tangency of `r^{(i)}_{(j)}`: `∂_j r^{(i)}_{(j)}` is parallel to the line segment
`r^{(i)}_{(j)} - r` of the `i`-th tangent congruence of `r`. -/
theorem coordPartial_laplaceTransformND_parallel {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hij : i ≠ j)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0) :
    coordPartial (laplaceTransformND r a i j) j x =
      -(laplaceInvariant a i j x / a j i x) • (laplaceTransformND r a i j x - r x) := by
  rw [coordPartial_laplaceTransformND_focal hr ha hij hx haji, laplaceTransformND_apply,
    sub_sub_cancel_left, smul_neg, neg_smul, neg_neg, smul_smul]
  congr 1
  field_simp

/-- Focal derivative of `r^{(i)}_{(j)}` in Darboux variables `(X, h, β)`:
`∂_j r^{(i)}_{(j)} = -∂_j (h_j / β_{ij}) • X_i`. -/
theorem coordPartial_laplaceTransformND_darboux {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U)
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {X : Fin N → (Fin N → ℝ) → E}
    {h : Fin N → (Fin N → ℝ) → ℝ} {β : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j : Fin N} (hij : i ≠ j)
    (hXi : ContDiffOn ℝ 1 (X i) U) (hhj : ContDiffOn ℝ 1 (h j) U)
    (hβij : ContDiffOn ℝ 1 (β i j) U)
    (hrX : ∀ m, ∀ y ∈ U, coordPartial r m y = h m y • X m y)
    (haji : ∀ p q, p ≠ q → ∀ y ∈ U, a p q y = coordPartial (h p) q y / h p y)
    (hhβ : ∀ p q, p ≠ q → ∀ y ∈ U, coordPartial (h q) p y = β p q y * h p y)
    (hXj : ∀ p q, p ≠ q → ∀ y ∈ U, coordPartial (X p) q y = β p q y • X q y)
    (hhi_ne : ∀ y ∈ U, h i y ≠ 0) (hhj_ne : ∀ y ∈ U, h j y ≠ 0)
    (hβ_ne : ∀ y ∈ U, β i j y ≠ 0) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (laplaceTransformND r a i j) j x =
      -coordPartial (fun y ↦ h j y / β i j y) j x • X i x := by
  have heq : EqOn (laplaceTransformND r a i j)
      (fun y ↦ r y - (h j y / β i j y) • X i y) U :=
    fun y hy ↦ laplaceTransformND_eq_darboux (hrX i y hy) (haji j i hij.symm y hy)
      (hhβ i j hij y hy) (hhi_ne y hy) (hhj_ne y hy) (hβ_ne y hy)
  rw [coordPartial_congrOn hU hx heq]
  have hr_j : DifferentiableAt ℝ (fun t ↦ r (Function.update x j t)) (x j) :=
    hr.differentiableAt_update hU le_rfl hx j
  have hq_cd : ContDiffOn ℝ 1 (fun y ↦ h j y / β i j y) U := hhj.div hβij hβ_ne
  have hq_j : DifferentiableAt ℝ (fun t ↦ h j (Function.update x j t) /
      β i j (Function.update x j t)) (x j) :=
    hq_cd.differentiableAt_update hU le_rfl hx j
  have hXi_j : DifferentiableAt ℝ (fun t ↦ X i (Function.update x j t)) (x j) :=
    hXi.differentiableAt_update hU le_rfl hx j
  rw [coordPartial_sub hr_j (hq_j.smul hXi_j), coordPartial_smul hq_j hXi_j,
    hrX j x hx, hXj i j hij x hx, smul_smul, div_mul_cancel₀ _ (hβ_ne x hx)]
  module

/-- Transverse coordinate derivative `∂_k r^{(i)}_{(j)}` for `k ∉ {i, j}` under the Darboux
equation for `∂_k a_{ji}`. -/
theorem coordPartial_laplaceTransformND_other {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0)
    (hdarboux : coordPartial (a j i) k x =
      a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) :
    coordPartial (laplaceTransformND r a i j) k x =
      ((a j i x - a k i x) / a j i x) •
        (coordPartial r k x - (a j k x / a j i x) • coordPartial r i x) := by
  have hU := hr.isOpen
  have h13 : (1 : WithTop ℕ∞) ≤ 3 := by norm_num
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hr_k : DifferentiableAt ℝ (fun t ↦ r (Function.update x k t)) (x k) :=
    hr.contDiffOn.differentiableAt_update hU h13 hx k
  have hri_k : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x k t)) (x k) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU h12 hx k
  have ha_k : DifferentiableAt ℝ (fun t ↦ a j i (Function.update x k t)) (x k) :=
    ha.differentiableAt_update hU le_rfl hx k
  have hainv_k : DifferentiableAt ℝ (fun t ↦ (a j i (Function.update x k t))⁻¹) (x k) :=
    ha_k.inv (by simpa using haji)
  have heq : laplaceTransformND r a i j = fun y ↦ r y - (a j i y)⁻¹ • coordPartial r i y := rfl
  nth_rw 1 [heq]
  rw [coordPartial_sub hr_k (hainv_k.smul hri_k), coordPartial_smul hainv_k hri_k,
    coordPartial_inv ha_k haji, hdarboux, hr.laplace_eq hik x hx]
  have hc1 : 1 - (a j i x)⁻¹ * a k i x = (a j i x - a k i x) / a j i x := by
    field_simp
  have hc2 : -(-(a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) / a j i x ^ 2) -
      (a j i x)⁻¹ * a i k x =
      -((a j i x - a k i x) / a j i x) * (a j k x / a j i x) := by
    field_simp
    ring
  have hvec : coordPartial r k x -
      ((-(a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) / a j i x ^ 2) •
          coordPartial r i x +
        (a j i x)⁻¹ • (a i k x • coordPartial r i x + a k i x • coordPartial r k x)) =
      (1 - (a j i x)⁻¹ * a k i x) • coordPartial r k x +
        (-(-(a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) / a j i x ^ 2) -
          (a j i x)⁻¹ * a i k x) • coordPartial r i x := by
    module
  rw [hvec, hc1, hc2]
  module

end FocalTangency

/-! ### 2. Conjugate-Net Closure and the $Q(A_{N-1})$ Root-Lattice Identities -/

section RootLattice

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Transformed Laplace coefficients `ã_{pq}` of the `ij`-Laplace transform `r^{(i)}_{(j)}`. -/
noncomputable def laplaceTransformCoeff (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j p q : Fin N) (x : Fin N → ℝ) : ℝ :=
  if p = q then 0
  else if p = i ∧ q = j then
    -laplaceInvariant a i j x / a j i x
  else if p = j ∧ q = i then
    coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) i x /
        (laplaceInvariant a i j x / a j i x ^ 2) +
      a j i x + coordPartial (a j i) i x / a j i x
  else if p = i then
    a j q x * (a j i x - a q i x) / a j i x
  else if q = i then
    coordPartial (fun y ↦ 1 - a p i y / a j i y) i x / (1 - a p i x / a j i x) + a p i x
  else if p = j then
    coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) q x /
        (laplaceInvariant a i j x / a j i x ^ 2) +
      a i q x + a q i x * a j q x / a j i x
  else if q = j then
    laplaceInvariant a i j x * a p i x / (a j i x * (a j i x - a p i x))
  else
    ((a j i x - a q i x) / (a j i x - a p i x)) * (a p q x - a j q x * a p i x / a j i x)

/-- Definitional unfolding of `laplaceTransformCoeff`. -/
theorem laplaceTransformCoeff_def (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j p q : Fin N) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j p q x =
      if p = q then 0
      else if p = i ∧ q = j then
        -laplaceInvariant a i j x / a j i x
      else if p = j ∧ q = i then
        coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) i x /
            (laplaceInvariant a i j x / a j i x ^ 2) +
          a j i x + coordPartial (a j i) i x / a j i x
      else if p = i then
        a j q x * (a j i x - a q i x) / a j i x
      else if q = i then
        coordPartial (fun y ↦ 1 - a p i y / a j i y) i x / (1 - a p i x / a j i x) + a p i x
      else if p = j then
        coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) q x /
            (laplaceInvariant a i j x / a j i x ^ 2) +
          a i q x + a q i x * a j q x / a j i x
      else if q = j then
        laplaceInvariant a i j x * a p i x / (a j i x * (a j i x - a p i x))
      else
        ((a j i x - a q i x) / (a j i x - a p i x)) *
          (a p q x - a j q x * a p i x / a j i x) := by rfl

/-- Pointwise evaluation of `laplaceTransformCoeff`. -/
@[simp, grind =]
theorem laplaceTransformCoeff_apply (a : Fin N → Fin N → (Fin N → ℝ) → ℝ)
    (i j p q : Fin N) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j p q x =
      if p = q then 0
      else if p = i ∧ q = j then
        -laplaceInvariant a i j x / a j i x
      else if p = j ∧ q = i then
        coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) i x /
            (laplaceInvariant a i j x / a j i x ^ 2) +
          a j i x + coordPartial (a j i) i x / a j i x
      else if p = i then
        a j q x * (a j i x - a q i x) / a j i x
      else if q = i then
        coordPartial (fun y ↦ 1 - a p i y / a j i y) i x / (1 - a p i x / a j i x) + a p i x
      else if p = j then
        coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) q x /
            (laplaceInvariant a i j x / a j i x ^ 2) +
          a i q x + a q i x * a j q x / a j i x
      else if q = j then
        laplaceInvariant a i j x * a p i x / (a j i x * (a j i x - a p i x))
      else
        ((a j i x - a q i x) / (a j i x - a p i x)) *
          (a p q x - a j q x * a p i x / a j i x) := by rfl

private lemma laplaceTransformCoeff_ij {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j : Fin N} (hij : i ≠ j) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j i j x = -laplaceInvariant a i j x / a j i x := by
  simp [laplaceTransformCoeff_apply, hij]

private lemma laplaceTransformCoeff_ji {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j : Fin N} (hij : i ≠ j) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j j i x =
      coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) i x /
          (laplaceInvariant a i j x / a j i x ^ 2) +
        a j i x + coordPartial (a j i) i x / a j i x := by
  simp [laplaceTransformCoeff_apply, hij, hij.symm]

private lemma laplaceTransformCoeff_ik {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j k : Fin N} (hik : i ≠ k) (hjk : j ≠ k) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j i k x = a j k x * (a j i x - a k i x) / a j i x := by
  simp [laplaceTransformCoeff_apply, hik, hik.symm, hjk.symm]

private lemma laplaceTransformCoeff_ki {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j k : Fin N} (hik : i ≠ k) (hjk : j ≠ k) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j k i x =
      coordPartial (fun y ↦ 1 - a k i y / a j i y) i x / (1 - a k i x / a j i x) + a k i x := by
  simp [laplaceTransformCoeff_apply, hik.symm, hjk.symm]

private lemma laplaceTransformCoeff_jk {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j j k x =
      coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) k x /
          (laplaceInvariant a i j x / a j i x ^ 2) +
        a i k x + a k i x * a j k x / a j i x := by
  simp [laplaceTransformCoeff_apply, hjk, hij.symm, hik.symm]

private lemma laplaceTransformCoeff_kj {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j k j x =
      laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x)) := by
  simp [laplaceTransformCoeff_apply, hjk.symm, hik.symm, hij.symm]

private lemma laplaceTransformCoeff_pq {a : Fin N → Fin N → (Fin N → ℝ) → ℝ}
    {i j p q : Fin N} (hpq : p ≠ q) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    (x : Fin N → ℝ) :
    laplaceTransformCoeff a i j p q x =
      ((a j i x - a q i x) / (a j i x - a p i x)) *
        (a p q x - a j q x * a p i x / a j i x) := by
  simp [laplaceTransformCoeff_apply, hpq, hpi, hpj, hqi, hqj]

private lemma coordPartial_laplaceTransformND_self {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hU : IsOpen U)
    (hr : ContDiffOn ℝ 2 r U) (ha : ContDiffOn ℝ 1 (a j i) U) {x : Fin N → ℝ} (hx : x ∈ U)
    (haji : a j i x ≠ 0) :
    coordPartial (laplaceTransformND r a i j) i x =
      (1 + coordPartial (a j i) i x / a j i x ^ 2) • coordPartial r i x -
        (a j i x)⁻¹ • coordPartial (coordPartial r i) i x := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have hr_i : DifferentiableAt ℝ (fun t ↦ r (Function.update x i t)) (x i) :=
    hr.differentiableAt_update hU h12 hx i
  have hri_i : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x i t)) (x i) :=
    (hr.coordPartial (n := 1) hU i).differentiableAt_update hU le_rfl hx i
  have ha_i : DifferentiableAt ℝ (fun t ↦ a j i (Function.update x i t)) (x i) :=
    ha.differentiableAt_update hU le_rfl hx i
  have hainv_i : DifferentiableAt ℝ (fun t ↦ (a j i (Function.update x i t))⁻¹) (x i) :=
    ha_i.inv (by simpa using haji)
  have heq : laplaceTransformND r a i j = fun y ↦ r y - (a j i y)⁻¹ • coordPartial r i y := rfl
  nth_rw 1 [heq]
  rw [coordPartial_sub hr_i (hainv_i.smul hri_i), coordPartial_smul hainv_i hri_i,
    coordPartial_inv ha_i haji]
  module

private lemma laplace_pair_ji {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hr : IsConjugateNetOn r U a)
    (haji3 : ContDiffOn ℝ 3 (a j i) U) (haij1 : ContDiffOn ℝ 1 (a i j) U)
    (hij : i ≠ j) (haji_ne : ∀ y ∈ U, a j i y ≠ 0)
    (hinv_ne : ∀ y ∈ U, laplaceInvariant a i j y ≠ 0) {x : Fin N → ℝ} (hx : x ∈ U) :
    coordPartial (coordPartial (laplaceTransformND r a i j) j) i x =
      laplaceTransformCoeff a i j j i x • coordPartial (laplaceTransformND r a i j) j x +
        laplaceTransformCoeff a i j i j x • coordPartial (laplaceTransformND r a i j) i x := by
  have hU := hr.isOpen
  let μ : (Fin N → ℝ) → ℝ := fun y ↦ laplaceInvariant a i j y / a j i y ^ 2
  have hfocal : EqOn (coordPartial (laplaceTransformND r a i j) j)
      (fun y ↦ μ y • coordPartial r i y) U :=
    fun y hy ↦ coordPartial_laplaceTransformND_focal hr (haji3.of_le (by norm_num)) hij hy
      (haji_ne y hy)
  rw [coordPartial_congrOn hU hx hfocal]
  have hajij_cd : ContDiffOn ℝ 1 (coordPartial (a j i) j) U :=
    (haji3.coordPartial (n := 2) hU j).of_le (by norm_num)
  have haji1 : ContDiffOn ℝ 1 (a j i) U := haji3.of_le (by norm_num)
  have hK_cd : ContDiffOn ℝ 1 (laplaceInvariant a i j) U := hajij_cd.sub (haij1.mul haji1)
  have hμ_cd : ContDiffOn ℝ 1 μ U :=
    hK_cd.div (haji1.pow 2) fun y hy ↦ pow_ne_zero 2 (haji_ne y hy)
  have hμ_i : DifferentiableAt ℝ (fun t ↦ μ (Function.update x i t)) (x i) :=
    hμ_cd.differentiableAt_update hU le_rfl hx i
  have hri_i : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x i t)) (x i) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU (by norm_num) hx i
  rw [coordPartial_smul hμ_i hri_i,
    coordPartial_laplaceTransformND_focal hr haji1 hij hx (haji_ne x hx),
    coordPartial_laplaceTransformND_self hU (hr.contDiffOn.of_le (by norm_num)) haji1 hx
      (haji_ne x hx),
    laplaceTransformCoeff_ji hij x, laplaceTransformCoeff_ij hij x]
  have hax := haji_ne x hx
  have hKx := hinv_ne x hx
  have hc1 : -laplaceInvariant a i j x / a j i x * (-(a j i x)⁻¹) = μ x := by
    dsimp only [μ]
    field_simp
  have hc2 : (coordPartial μ i x / μ x + a j i x + coordPartial (a j i) i x / a j i x) * μ x +
      (-laplaceInvariant a i j x / a j i x) * (1 + coordPartial (a j i) i x / a j i x ^ 2) =
      coordPartial μ i x := by
    dsimp only [μ]
    field_simp
    ring
  have hvec : (coordPartial μ i x / μ x + a j i x + coordPartial (a j i) i x / a j i x) •
        (μ x • coordPartial r i x) +
      (-laplaceInvariant a i j x / a j i x) •
        ((1 + coordPartial (a j i) i x / a j i x ^ 2) • coordPartial r i x -
          (a j i x)⁻¹ • coordPartial (coordPartial r i) i x) =
      ((coordPartial μ i x / μ x + a j i x + coordPartial (a j i) i x / a j i x) * μ x +
        (-laplaceInvariant a i j x / a j i x) * (1 + coordPartial (a j i) i x / a j i x ^ 2)) •
          coordPartial r i x +
      (-laplaceInvariant a i j x / a j i x * (-(a j i x)⁻¹)) •
        coordPartial (coordPartial r i) i x := by
    module
  dsimp only [μ] at hvec hc1 hc2 ⊢
  rw [hvec, hc1, hc2]

private lemma laplace_pair_jk {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} {x : Fin N → ℝ}
    (hr : IsConjugateNetOn r U a)
    (haji3 : ContDiffOn ℝ 3 (a j i) U) (haij1 : ContDiffOn ℝ 1 (a i j) U)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (haji_ne : ∀ y ∈ U, a j i y ≠ 0) (hinv_ne : ∀ y ∈ U, laplaceInvariant a i j y ≠ 0)
    (hdiff : a j i x ≠ a k i x)
    (hdarboux : coordPartial (a j i) k x =
      a j i x * a i k x + a j k x * a k i x - a j i x * a j k x)
    (hx : x ∈ U) :
    coordPartial (coordPartial (laplaceTransformND r a i j) j) k x =
      laplaceTransformCoeff a i j j k x • coordPartial (laplaceTransformND r a i j) j x +
        laplaceTransformCoeff a i j k j x • coordPartial (laplaceTransformND r a i j) k x := by
  have hU := hr.isOpen
  let μ : (Fin N → ℝ) → ℝ := fun y ↦ laplaceInvariant a i j y / a j i y ^ 2
  have haji1 : ContDiffOn ℝ 1 (a j i) U := haji3.of_le (by norm_num)
  have hfocal : EqOn (coordPartial (laplaceTransformND r a i j) j)
      (fun y ↦ μ y • coordPartial r i y) U :=
    fun y hy ↦ coordPartial_laplaceTransformND_focal hr haji1 hij hy (haji_ne y hy)
  rw [coordPartial_congrOn hU hx hfocal]
  have hajij_cd : ContDiffOn ℝ 1 (coordPartial (a j i) j) U :=
    (haji3.coordPartial (n := 2) hU j).of_le (by norm_num)
  have hμ_cd : ContDiffOn ℝ 1 μ U :=
    (hajij_cd.sub (haij1.mul haji1)).div (haji1.pow 2) fun y hy ↦ pow_ne_zero 2 (haji_ne y hy)
  have hμ_k : DifferentiableAt ℝ (fun t ↦ μ (Function.update x k t)) (x k) :=
    hμ_cd.differentiableAt_update hU le_rfl hx k
  have hri_k : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x k t)) (x k) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU (by norm_num) hx k
  rw [coordPartial_smul hμ_k hri_k, hr.laplace_eq hik x hx,
    coordPartial_laplaceTransformND_focal hr haji1 hij hx (haji_ne x hx),
    coordPartial_laplaceTransformND_other hr haji1 hik hx (haji_ne x hx) hdarboux,
    laplaceTransformCoeff_jk hij hik hjk x, laplaceTransformCoeff_kj hij hik hjk x]
  have hax := haji_ne x hx
  have hKx := hinv_ne x hx
  have hsub : a j i x - a k i x ≠ 0 := sub_ne_zero.mpr hdiff
  have hc1 : (laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x))) *
      ((a j i x - a k i x) / a j i x) = μ x * a k i x := by
    dsimp only [μ]
    field_simp
  have hc2 : (coordPartial μ k x / μ x + a i k x + a k i x * a j k x / a j i x) * μ x -
      (μ x * a k i x) * (a j k x / a j i x) = coordPartial μ k x + μ x * a i k x := by
    dsimp only [μ]
    field_simp
    ring
  dsimp only [μ] at hc1 hc2 ⊢
  have hvec : (coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) k x /
          (laplaceInvariant a i j x / a j i x ^ 2) +
        a i k x + a k i x * a j k x / a j i x) •
          ((laplaceInvariant a i j x / a j i x ^ 2) • coordPartial r i x) +
      (laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x))) •
        (((a j i x - a k i x) / a j i x) •
          (coordPartial r k x - (a j k x / a j i x) • coordPartial r i x)) =
      ((coordPartial (fun y ↦ laplaceInvariant a i j y / a j i y ^ 2) k x /
            (laplaceInvariant a i j x / a j i x ^ 2) +
          a i k x + a k i x * a j k x / a j i x) *
            (laplaceInvariant a i j x / a j i x ^ 2) -
        ((laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x))) *
          ((a j i x - a k i x) / a j i x)) * (a j k x / a j i x)) • coordPartial r i x +
      ((laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x))) *
        ((a j i x - a k i x) / a j i x)) • coordPartial r k x := by
    module
  rw [hvec, hc1, hc2]
  module

private lemma laplace_pair_ki {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} {x : Fin N → ℝ}
    (hr : IsConjugateNetOn r U a)
    (haji1 : ContDiffOn ℝ 1 (a j i) U) (haki1 : ContDiffOn ℝ 1 (a k i) U)
    (hajk1 : ContDiffOn ℝ 1 (a j k) U) (hik : i ≠ k) (hjk : j ≠ k)
    (haji_ne : ∀ y ∈ U, a j i y ≠ 0) (hdiff : a j i x ≠ a k i x)
    (hdarboux_jik : ∀ y ∈ U, coordPartial (a j i) k y =
      a j i y * a i k y + a j k y * a k i y - a j i y * a j k y)
    (hdarboux_jki : coordPartial (a j k) i x =
      a j k x * a k i x + a j i x * a i k x - a j k x * a j i x)
    (hx : x ∈ U) :
    coordPartial (coordPartial (laplaceTransformND r a i j) k) i x =
      laplaceTransformCoeff a i j k i x • coordPartial (laplaceTransformND r a i j) k x +
        laplaceTransformCoeff a i j i k x • coordPartial (laplaceTransformND r a i j) i x := by
  have hU := hr.isOpen
  let α : (Fin N → ℝ) → ℝ := fun y ↦ 1 - a k i y / a j i y
  let qf : (Fin N → ℝ) → ℝ := fun y ↦ a j k y / a j i y
  let W : (Fin N → ℝ) → E := fun y ↦ coordPartial r k y - qf y • coordPartial r i y
  have hother : EqOn (coordPartial (laplaceTransformND r a i j) k) (fun y ↦ α y • W y) U := by
    intro y hy
    rw [coordPartial_laplaceTransformND_other hr haji1 hik hy (haji_ne y hy) (hdarboux_jik y hy)]
    have h1 : (a j i y - a k i y) / a j i y = α y := by
      dsimp only [α]
      have := haji_ne y hy
      field_simp
    rw [h1]
  rw [coordPartial_congrOn hU hx hother]
  have hax := haji_ne x hx
  have hsub : a j i x - a k i x ≠ 0 := sub_ne_zero.mpr hdiff
  have hαx : α x ≠ 0 := by
    dsimp only [α]
    rw [sub_ne_zero, ne_comm]
    intro hdiv
    exact hdiff ((div_eq_one_iff_eq hax).mp hdiv).symm
  have hα_i : DifferentiableAt ℝ (fun t ↦ α (Function.update x i t)) (x i) :=
    (contDiffOn_const.sub (haki1.div haji1 haji_ne)).differentiableAt_update hU le_rfl hx i
  have hqf_i : DifferentiableAt ℝ (fun t ↦ qf (Function.update x i t)) (x i) :=
    (hajk1.div haji1 haji_ne).differentiableAt_update hU le_rfl hx i
  have hrk_i : DifferentiableAt ℝ (fun t ↦ coordPartial r k (Function.update x i t)) (x i) :=
    (hr.contDiffOn.coordPartial (n := 2) hU k).differentiableAt_update hU (by norm_num) hx i
  have hri_i : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x i t)) (x i) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU (by norm_num) hx i
  have hW_i : DifferentiableAt ℝ (fun t ↦ W (Function.update x i t)) (x i) :=
    hrk_i.sub (hqf_i.smul hri_i)
  have hqf_deriv : coordPartial qf i x =
      (coordPartial (a j k) i x * a j i x - a j k x * coordPartial (a j i) i x) /
        a j i x ^ 2 :=
    coordPartial_div (hajk1.differentiableAt_update hU le_rfl hx i)
      (haji1.differentiableAt_update hU le_rfl hx i) hax
  rw [coordPartial_smul hα_i hW_i]
  have hW_deriv : coordPartial W i x = coordPartial (coordPartial r k) i x -
      (coordPartial qf i x • coordPartial r i x + qf x • coordPartial (coordPartial r i) i x) := by
    dsimp only [W]
    rw [coordPartial_sub hrk_i (hqf_i.smul hri_i), coordPartial_smul hqf_i hri_i]
  rw [hW_deriv, hr.laplace_eq hik.symm x hx, hqf_deriv, hdarboux_jki,
    coordPartial_laplaceTransformND_other hr haji1 hik hx hax (hdarboux_jik x hx),
    coordPartial_laplaceTransformND_self hU (hr.contDiffOn.of_le (by norm_num)) haji1 hx hax,
    laplaceTransformCoeff_ki hik hjk x, laplaceTransformCoeff_ik hik hjk x]
  dsimp only [W, qf]
  have hα_eq : (a j i x - a k i x) / a j i x = α x := by
    dsimp only [α]
    field_simp
  rw [hα_eq]
  have hc_rk : (coordPartial α i x / α x + a k i x) * α x =
      coordPartial α i x + α x * a k i x := by
    field_simp
  have hc_rii : (a j k x * (a j i x - a k i x) / a j i x) * (-(a j i x)⁻¹) =
      -(α x * (a j k x / a j i x)) := by
    dsimp only [α]
    field_simp
  have hc_ri : -((coordPartial α i x / α x + a k i x) * α x * (a j k x / a j i x)) +
      (a j k x * (a j i x - a k i x) / a j i x) *
        (1 + coordPartial (a j i) i x / a j i x ^ 2) =
      -(coordPartial α i x * (a j k x / a j i x)) + α x * a i k x -
        α x * ((a j k x * a k i x + a j i x * a i k x - a j k x * a j i x) * a j i x -
          a j k x * coordPartial (a j i) i x) / a j i x ^ 2 := by
    dsimp only [α] at hαx ⊢
    field_simp
    ring
  dsimp only [α] at hc_rk hc_rii hc_ri ⊢
  have hvec : (coordPartial (fun y ↦ 1 - a k i y / a j i y) i x / (1 - a k i x / a j i x) +
        a k i x) • ((1 - a k i x / a j i x) •
          (coordPartial r k x - (a j k x / a j i x) • coordPartial r i x)) +
      (a j k x * (a j i x - a k i x) / a j i x) •
        ((1 + coordPartial (a j i) i x / a j i x ^ 2) • coordPartial r i x -
          (a j i x)⁻¹ • coordPartial (coordPartial r i) i x) =
      ((coordPartial (fun y ↦ 1 - a k i y / a j i y) i x / (1 - a k i x / a j i x) + a k i x) *
        (1 - a k i x / a j i x)) • coordPartial r k x +
      (-((coordPartial (fun y ↦ 1 - a k i y / a j i y) i x / (1 - a k i x / a j i x) + a k i x) *
          (1 - a k i x / a j i x) * (a j k x / a j i x)) +
        (a j k x * (a j i x - a k i x) / a j i x) *
          (1 + coordPartial (a j i) i x / a j i x ^ 2)) • coordPartial r i x +
      ((a j k x * (a j i x - a k i x) / a j i x) * (-(a j i x)⁻¹)) •
        coordPartial (coordPartial r i) i x := by
    module
  rw [hvec, hc_ri, hc_rk, hc_rii]
  module

private lemma laplace_pair_pq {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j p q : Fin N} {x : Fin N → ℝ}
    (hr : IsConjugateNetOn r U a)
    (haji1 : ContDiffOn ℝ 1 (a j i) U) (hapi1 : ContDiffOn ℝ 1 (a p i) U)
    (hajp1 : ContDiffOn ℝ 1 (a j p) U)
    (hij : i ≠ j) (hpq : p ≠ q) (hpi : p ≠ i) (hpj : p ≠ j)
    (hqi : q ≠ i) (hqj : q ≠ j)
    (haji_ne : ∀ y ∈ U, a j i y ≠ 0) (hdiff_p : a j i x ≠ a p i x) (hdiff_q : a j i x ≠ a q i x)
    (hdarboux : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → ∀ y ∈ U,
      coordPartial (a u v) w y = a u v y * a v w y + a u w y * a w v y - a u v y * a u w y)
    (hx : x ∈ U) :
    coordPartial (coordPartial (laplaceTransformND r a i j) p) q x =
      laplaceTransformCoeff a i j p q x • coordPartial (laplaceTransformND r a i j) p x +
        laplaceTransformCoeff a i j q p x • coordPartial (laplaceTransformND r a i j) q x := by
  have hU := hr.isOpen
  let αp : (Fin N → ℝ) → ℝ := fun y ↦ 1 - a p i y / a j i y
  let qp : (Fin N → ℝ) → ℝ := fun y ↦ a j p y / a j i y
  let Wp : (Fin N → ℝ) → E := fun y ↦ coordPartial r p y - qp y • coordPartial r i y
  have hother_p : EqOn (coordPartial (laplaceTransformND r a i j) p) (fun y ↦ αp y • Wp y) U := by
    intro y hy
    rw [coordPartial_laplaceTransformND_other hr haji1 hpi.symm hy (haji_ne y hy)
      (hdarboux j i p hij.symm hpi.symm hpj.symm y hy)]
    have h1 : (a j i y - a p i y) / a j i y = αp y := by
      dsimp only [αp]
      have := haji_ne y hy
      field_simp
    rw [h1]
  rw [coordPartial_congrOn hU hx hother_p]
  have hax := haji_ne x hx
  have hsub_p : a j i x - a p i x ≠ 0 := sub_ne_zero.mpr hdiff_p
  have hsub_q : a j i x - a q i x ≠ 0 := sub_ne_zero.mpr hdiff_q
  have hαp_q : DifferentiableAt ℝ (fun t ↦ αp (Function.update x q t)) (x q) :=
    (contDiffOn_const.sub (hapi1.div haji1 haji_ne)).differentiableAt_update hU le_rfl hx q
  have hqp_q : DifferentiableAt ℝ (fun t ↦ qp (Function.update x q t)) (x q) :=
    (hajp1.div haji1 haji_ne).differentiableAt_update hU le_rfl hx q
  have hrp_q : DifferentiableAt ℝ (fun t ↦ coordPartial r p (Function.update x q t)) (x q) :=
    (hr.contDiffOn.coordPartial (n := 2) hU p).differentiableAt_update hU (by norm_num) hx q
  have hri_q : DifferentiableAt ℝ (fun t ↦ coordPartial r i (Function.update x q t)) (x q) :=
    (hr.contDiffOn.coordPartial (n := 2) hU i).differentiableAt_update hU (by norm_num) hx q
  have hWp_q : DifferentiableAt ℝ (fun t ↦ Wp (Function.update x q t)) (x q) :=
    hrp_q.sub (hqp_q.smul hri_q)
  have hαp_deriv : coordPartial αp q x =
      -((a p i x * a i q x + a p q x * a q i x - a p i x * a p q x) * a j i x -
        a p i x * (a j i x * a i q x + a j q x * a q i x - a j i x * a j q x)) /
          a j i x ^ 2 := by
    dsimp only [αp]
    have hdiv_d : DifferentiableAt ℝ
        (fun t ↦ a p i (Function.update x q t) / a j i (Function.update x q t)) (x q) :=
      (hapi1.div haji1 haji_ne).differentiableAt_update hU le_rfl hx q
    rw [coordPartial_sub (differentiableAt_const (1 : ℝ)) hdiv_d, coordPartial_const, zero_sub,
      coordPartial_div (hapi1.differentiableAt_update hU le_rfl hx q)
        (haji1.differentiableAt_update hU le_rfl hx q) hax,
      hdarboux p i q hpi hqi.symm hpq x hx, hdarboux j i q hij.symm hqi.symm hqj.symm x hx,
      neg_div]
  have hqp_deriv : coordPartial qp q x =
      ((a j p x * a p q x + a j q x * a q p x - a j p x * a j q x) * a j i x -
        a j p x * (a j i x * a i q x + a j q x * a q i x - a j i x * a j q x)) /
          a j i x ^ 2 := by
    dsimp only [qp]
    rw [coordPartial_div (hajp1.differentiableAt_update hU le_rfl hx q)
        (haji1.differentiableAt_update hU le_rfl hx q) hax,
      hdarboux j p q hpj.symm hpq hqj.symm x hx,
      hdarboux j i q hij.symm hqi.symm hqj.symm x hx]
  have hWp_deriv : coordPartial Wp q x = coordPartial (coordPartial r p) q x -
      (coordPartial qp q x • coordPartial r i x + qp x • coordPartial (coordPartial r i) q x) := by
    dsimp only [Wp]
    rw [coordPartial_sub hrp_q (hqp_q.smul hri_q), coordPartial_smul hqp_q hri_q]
  rw [coordPartial_smul hαp_q hWp_q, hWp_deriv, hr.laplace_eq hpq x hx,
    hr.laplace_eq hqi.symm x hx, hαp_deriv, hqp_deriv,
    coordPartial_laplaceTransformND_other hr haji1 hpi.symm hx hax
      (hdarboux j i p hij.symm hpi.symm hpj.symm x hx),
    coordPartial_laplaceTransformND_other hr haji1 hqi.symm hx hax
      (hdarboux j i q hij.symm hqi.symm hqj.symm x hx),
    laplaceTransformCoeff_pq hpq hpi hpj hqi hqj x,
    laplaceTransformCoeff_pq hpq.symm hqi hqj hpi hpj x]
  dsimp only [Wp, qp, αp]
  set cp := ((a j i x - a q i x) / (a j i x - a p i x)) *
    (a p q x - a j q x * a p i x / a j i x)
  set cq := ((a j i x - a p i x) / (a j i x - a q i x)) *
    (a q p x - a j p x * a q i x / a j i x)
  have h_rp : cp * ((a j i x - a p i x) / a j i x) =
      -((a p i x * a i q x + a p q x * a q i x - a p i x * a p q x) * a j i x -
          a p i x * (a j i x * a i q x + a j q x * a q i x - a j i x * a j q x)) /
            a j i x ^ 2 +
        (1 - a p i x / a j i x) * a p q x := by
    dsimp only [cp]
    field_simp
    ring
  have h_rq : cq * ((a j i x - a q i x) / a j i x) =
      (1 - a p i x / a j i x) * (a q p x - a j p x / a j i x * a q i x) := by
    dsimp only [cq]
    field_simp
  have h_ri : -(cp * ((a j i x - a p i x) / a j i x) * (a j p x / a j i x)) -
      cq * ((a j i x - a q i x) / a j i x) * (a j q x / a j i x) =
      -((-( (a p i x * a i q x + a p q x * a q i x - a p i x * a p q x) * a j i x -
            a p i x * (a j i x * a i q x + a j q x * a q i x - a j i x * a j q x)) /
              a j i x ^ 2) * (a j p x / a j i x)) -
        (1 - a p i x / a j i x) *
          (((a j p x * a p q x + a j q x * a q p x - a j p x * a j q x) * a j i x -
            a j p x * (a j i x * a i q x + a j q x * a q i x - a j i x * a j q x)) /
              a j i x ^ 2 +
            a j p x / a j i x * a i q x) := by
    dsimp only [cp, cq]
    field_simp
    ring
  have hvec : cp • (((a j i x - a p i x) / a j i x) •
        (coordPartial r p x - (a j p x / a j i x) • coordPartial r i x)) +
      cq • (((a j i x - a q i x) / a j i x) •
        (coordPartial r q x - (a j q x / a j i x) • coordPartial r i x)) =
      (cp * ((a j i x - a p i x) / a j i x)) • coordPartial r p x +
      (cq * ((a j i x - a q i x) / a j i x)) • coordPartial r q x +
      (-(cp * ((a j i x - a p i x) / a j i x) * (a j p x / a j i x)) -
        cq * ((a j i x - a q i x) / a j i x) * (a j q x / a j i x)) • coordPartial r i x := by
    module
  rw [hvec, h_ri, h_rp, h_rq]
  module

/-- **Conjugate-net closure under the multidimensional Laplace transformation**: for a `C⁴`
conjugate net `r` on an open set `U` whose Laplace coefficients `a_{pq}` satisfy the Darboux
equations with `a_{ji} ≠ 0`, `laplaceInvariant a i j ≠ 0`, and `a_{ji} ≠ a_{ki}` (`k ∉ {i, j}`),
the `ij`-Laplace transform `r^{(i)}_{(j)}` is again a conjugate net on `U` with Laplace
coefficients `laplaceTransformCoeff a i j`. -/
theorem laplaceTransformND_isConjugateNetOn {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hr : IsConjugateNetOn r U a)
    (hr4 : ContDiffOn ℝ 4 r U) (hij : i ≠ j)
    (haji3 : ContDiffOn ℝ 3 (a j i) U)
    (ha1 : ∀ p q, p ≠ q → ContDiffOn ℝ 1 (a p q) U)
    (hdarboux : ∀ p q s, p ≠ q → q ≠ s → p ≠ s → ∀ y ∈ U,
      coordPartial (a p q) s y = a p q y * a q s y + a p s y * a s q y - a p q y * a p s y)
    (haji_ne : ∀ y ∈ U, a j i y ≠ 0)
    (hinv_ne : ∀ y ∈ U, laplaceInvariant a i j y ≠ 0)
    (hdiff_ne : ∀ k, k ≠ i → k ≠ j → ∀ y ∈ U, a j i y ≠ a k i y) :
    IsConjugateNetOn (laplaceTransformND r a i j) U (laplaceTransformCoeff a i j) := by
  have hU := hr.isOpen
  have hr3 : ContDiffOn ℝ 3 r U := hr4.of_le (by norm_num)
  have hri3 : ContDiffOn ℝ 3 (coordPartial r i) U := hr4.coordPartial (n := 3) hU i
  have hr_tilde_cd : ContDiffOn ℝ 3 (laplaceTransformND r a i j) U :=
    hr3.sub ((haji3.inv haji_ne).smul hri3)
  have hr_tilde_cd2 : ContDiffOn ℝ 2 (laplaceTransformND r a i j) U :=
    hr_tilde_cd.of_le (by norm_num)
  refine ⟨hU, hr_tilde_cd, fun {p q} hpq x hx ↦ ?_⟩
  by_cases hpi : p = i
  · subst hpi
    by_cases hqj : q = j
    · subst hqj
      rw [coordPartial_comm hU hr_tilde_cd2 hx p q, add_comm]
      exact laplace_pair_ji hr haji3 (ha1 p q hpq) hpq haji_ne hinv_ne hx
    · rw [coordPartial_comm hU hr_tilde_cd2 hx p q, add_comm]
      exact laplace_pair_ki hr (ha1 j p hij.symm) (ha1 q p hpq.symm)
        (ha1 j q (Ne.symm hqj)) hpq (Ne.symm hqj) haji_ne
        (hdiff_ne q hpq.symm hqj x hx)
        (hdarboux j p q hij.symm hpq (Ne.symm hqj))
        (hdarboux j q p (Ne.symm hqj) hpq.symm hij.symm x hx) hx
  · by_cases hqi : q = i
    · subst hqi
      by_cases hpj : p = j
      · subst hpj
        exact laplace_pair_ji hr haji3 (ha1 q p hpq.symm) hpq.symm haji_ne hinv_ne hx
      · exact laplace_pair_ki hr (ha1 j q hij.symm) (ha1 p q hpq)
          (ha1 j p (Ne.symm hpj)) hpq.symm (Ne.symm hpj) haji_ne
          (hdiff_ne p hpi hpj x hx)
          (hdarboux j q p hij.symm hpq.symm (Ne.symm hpj))
          (hdarboux j p q (Ne.symm hpj) hpq hij.symm x hx) hx
    · by_cases hpj : p = j
      · subst hpj
        exact laplace_pair_jk hr haji3 (ha1 i p hij) hij (Ne.symm hqi) hpq
          haji_ne hinv_ne (hdiff_ne q hqi hpq.symm x hx)
          (hdarboux p i q hij.symm (Ne.symm hqi) hpq x hx) hx
      · by_cases hqj : q = j
        · subst hqj
          rw [coordPartial_comm hU hr_tilde_cd2 hx p q, add_comm]
          exact laplace_pair_jk hr haji3 (ha1 i q hij) hij (Ne.symm hpi) hpq.symm
            haji_ne hinv_ne (hdiff_ne p hpi hpj x hx)
            (hdarboux q i p hij.symm (Ne.symm hpi) hpq.symm x hx) hx
        · exact laplace_pair_pq hr (ha1 j i hij.symm) (ha1 p i hpi)
            (ha1 j p (Ne.symm hpj)) hij hpq hpi hpj hqi hqj haji_ne
            (hdiff_ne p hpi hpj x hx) (hdiff_ne q hqi hqj x hx) hdarboux hx

/-- **First `Q(A_{N-1})` root-lattice Laplace identity (involution)**:
`(r^{(i)}_{(j)})^{(j)}_{(i)} = r` for `i ≠ j`. -/
theorem laplaceTransformND_involution {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hij : i ≠ j)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0)
    (hinv : laplaceInvariant a i j x ≠ 0) :
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) j i x =
      r x := by
  rw [laplaceTransformND_apply, laplaceTransformCoeff_ij hij x,
    coordPartial_laplaceTransformND_focal hr ha hij hx haji,
    laplaceTransformND_apply, smul_smul]
  have hc : (-laplaceInvariant a i j x / a j i x)⁻¹ *
      (laplaceInvariant a i j x / a j i x ^ 2) = -(a j i x)⁻¹ := by
    field_simp
  rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- **Second `Q(A_{N-1})` root-lattice Laplace identity (chain composition)**:
`(r^{(i)}_{(j)})^{(j)}_{(k)} = r^{(i)}_{(k)}` for distinct `i, j, k`. -/
theorem laplaceTransformND_chain {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0) (haki : a k i x ≠ 0)
    (hdiff : a j i x ≠ a k i x) (hinv : laplaceInvariant a i j x ≠ 0) :
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) j k x =
      laplaceTransformND r a i k x := by
  rw [laplaceTransformND_apply, laplaceTransformCoeff_kj hij hik hjk x,
    coordPartial_laplaceTransformND_focal hr ha hij hx haji,
    laplaceTransformND_apply, laplaceTransformND_apply, smul_smul]
  have hsub : a j i x - a k i x ≠ 0 := sub_ne_zero.mpr hdiff
  have hc : (a j i x)⁻¹ +
      (laplaceInvariant a i j x * a k i x / (a j i x * (a j i x - a k i x)))⁻¹ *
        (laplaceInvariant a i j x / a j i x ^ 2) = (a k i x)⁻¹ := by
    field_simp
    ring
  rw [sub_sub, ← add_smul, hc]

/-- **Third `Q(A_{N-1})` root-lattice Laplace identity (target commutation)**:
`(r^{(i)}_{(j)})^{(k)}_{(i)} = r^{(k)}_{(j)}` for distinct `i, j, k`. -/
theorem laplaceTransformND_comm_target {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0) (hajk : a j k x ≠ 0)
    (hdiff : a j i x ≠ a k i x)
    (hdarboux : coordPartial (a j i) k x =
      a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) :
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) k i x =
      laplaceTransformND r a k j x := by
  rw [laplaceTransformND_apply, laplaceTransformCoeff_ik hik hjk x,
    coordPartial_laplaceTransformND_other hr ha hik hx haji hdarboux,
    laplaceTransformND_apply, laplaceTransformND_apply, smul_smul]
  have hsub : a j i x - a k i x ≠ 0 := sub_ne_zero.mpr hdiff
  have hc1 : (a j k x * (a j i x - a k i x) / a j i x)⁻¹ *
      ((a j i x - a k i x) / a j i x) = (a j k x)⁻¹ := by
    field_simp
  have hc2 : (a j k x)⁻¹ * (a j k x / a j i x) = (a j i x)⁻¹ := by
    field_simp
  rw [hc1, smul_sub, smul_smul, hc2]
  module

/-- Combined `Q(A_{N-1})` root-lattice Laplace transformation identities on an open domain `U`. -/
theorem laplaceTransformND_rootLattice_identities {r : (Fin N → ℝ) → E} {U : Set (Fin N → ℝ)}
    {a : Fin N → Fin N → (Fin N → ℝ) → ℝ} {i j k : Fin N} (hr : IsConjugateNetOn r U a)
    (ha : ContDiffOn ℝ 1 (a j i) U) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {x : Fin N → ℝ} (hx : x ∈ U) (haji : a j i x ≠ 0) (haki : a k i x ≠ 0)
    (hajk : a j k x ≠ 0) (hdiff : a j i x ≠ a k i x) (hinv : laplaceInvariant a i j x ≠ 0)
    (hdarboux : coordPartial (a j i) k x =
      a j i x * a i k x + a j k x * a k i x - a j i x * a j k x) :
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) j i x = r x ∧
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) j k x =
      laplaceTransformND r a i k x ∧
    laplaceTransformND (laplaceTransformND r a i j) (laplaceTransformCoeff a i j) k i x =
      laplaceTransformND r a k j x :=
  ⟨laplaceTransformND_involution hr ha hij hx haji hinv,
    laplaceTransformND_chain hr ha hij hjk hik hx haji haki hdiff hinv,
    laplaceTransformND_comm_target hr ha hjk hik hx haji hajk hdiff hdarboux⟩

end RootLattice

/-! ### 3. Non-Vacuous Curved 3D Conjugate Net Witness for the $Q(A_2)$ Laplace Lattice -/

section Witness3D

/-- Open unit cube `(0, 1)³ ⊆ Fin 3 → ℝ` serving as the parameter domain of the curved 3D
conjugate net witness. -/
def laplaceWitnessDomain : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional unfolding of `laplaceWitnessDomain`. -/
theorem laplaceWitnessDomain_def :
    laplaceWitnessDomain = Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := by rfl

private def witnessDenom (x : Fin 3 → ℝ) : ℝ :=
  1 + x 0 + x 1 + x 2

private noncomputable def witnessPot (x : Fin 3 → ℝ) : ℝ :=
  (x 0 + x 0 ^ 2 / 2) + (3 * x 1 + x 1 ^ 2 / 2) + (5 * x 2 + x 2 ^ 2 / 2) - 20

private def witnessShift (i : Fin 3) : ℝ :=
  1 + 2 * (i.val : ℝ)

private noncomputable def laplaceWitnessLame (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  witnessShift i + x i - witnessPot x / witnessDenom x

/-- Laplace coefficients `a_{ij}(x) = ∂_j h_i(x) / h_i(x)` of the 3D Laplace-lattice witness. -/
noncomputable def laplaceWitnessCoeff (i j : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  coordPartial (laplaceWitnessLame i) j x / laplaceWitnessLame i x

/-- Smooth curved 3D conjugate net `r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)` obtained by a
non-trivial scalar Darboux transformation on `(0, 1)³`. -/
noncomputable def laplaceWitnessNet (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun m ↦
    witnessShift m * x m + x m ^ 2 / 2 - (witnessPot x / witnessDenom x) * x m

private lemma witnessDenom_pos {x : Fin 3 → ℝ} (hx : x ∈ laplaceWitnessDomain) :
    0 < witnessDenom x := by
  have h0 := (hx 0 (Set.mem_univ 0)).1
  have h1 := (hx 1 (Set.mem_univ 1)).1
  have h2 := (hx 2 (Set.mem_univ 2)).1
  dsimp only [witnessDenom]
  linarith

private lemma witnessPot_neg {x : Fin 3 → ℝ} (hx : x ∈ laplaceWitnessDomain) :
    witnessPot x < 0 := by
  have h0a := (hx 0 (Set.mem_univ 0)).1
  have h0b := (hx 0 (Set.mem_univ 0)).2
  have h1a := (hx 1 (Set.mem_univ 1)).1
  have h1b := (hx 1 (Set.mem_univ 1)).2
  have h2a := (hx 2 (Set.mem_univ 2)).1
  have h2b := (hx 2 (Set.mem_univ 2)).2
  dsimp only [witnessPot]
  nlinarith

private lemma laplaceWitnessLame_pos (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    0 < laplaceWitnessLame i x := by
  have hi := (hx i (Set.mem_univ i)).1
  have hsh : 0 < witnessShift i := by
    dsimp only [witnessShift]
    positivity
  have hquot : witnessPot x / witnessDenom x < 0 :=
    div_neg_of_neg_of_pos (witnessPot_neg hx) (witnessDenom_pos hx)
  dsimp only [laplaceWitnessLame]
  linarith

private lemma contDiff_witnessDenom : ContDiff ℝ (⊤ : ℕ∞) witnessDenom := by
  unfold witnessDenom
  fun_prop

private lemma contDiff_witnessPot : ContDiff ℝ (⊤ : ℕ∞) witnessPot := by
  unfold witnessPot
  fun_prop

private lemma coordPartial_witnessDenom (i : Fin 3) (x : Fin 3 → ℝ) :
    coordPartial witnessDenom i x = 1 := by
  have hd : ∀ m : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x i t m) (x i) := fun m ↦
    ((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn).differentiableAt_update
      isOpen_univ le_rfl (Set.mem_univ x) i
  have h01 := (differentiableAt_const (1 : ℝ)).add (hd 0)
  have h012 := h01.add (hd 1)
  unfold witnessDenom
  rw [coordPartial_add h012 (hd 2), coordPartial_add h01 (hd 1),
    coordPartial_add (differentiableAt_const (1 : ℝ)) (hd 0),
    coordPartial_const, coordPartial_apply, coordPartial_apply, coordPartial_apply]
  fin_cases i <;> simp

private lemma coordPartial_witnessPot (i : Fin 3) (x : Fin 3 → ℝ) :
    coordPartial witnessPot i x = witnessShift i + x i := by
  have hd : ∀ m : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ ↦ Function.update x i t m) (x i) := fun m ↦
    ((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn).differentiableAt_update
      isOpen_univ le_rfl (Set.mem_univ x) i
  have hterm : ∀ (c : ℝ) (m : Fin 3),
      DifferentiableAt ℝ (fun t : ℝ ↦ c * Function.update x i t m +
        Function.update x i t m ^ 2 / 2) (x i) ∧
      coordPartial (fun y : Fin 3 → ℝ ↦ c * y m + y m ^ 2 / 2) i x =
        if m = i then c + x m else 0 := by
    intro c m
    have hm1 := (differentiableAt_const c).mul (hd m)
    have hm2 := ((hd m).pow 2).div_const 2
    refine ⟨hm1.add hm2, ?_⟩
    rw [coordPartial_add hm1 hm2, coordPartial_mul (differentiableAt_const c) (hd m),
      coordPartial_div ((hd m).pow 2) (differentiableAt_const 2) two_ne_zero,
      coordPartial_pow 2 (hd m), coordPartial_const, coordPartial_apply]
    by_cases hmi : m = i
    · subst hmi
      simp
      ring
    · simp [hmi]
  have heq : witnessPot = fun y : Fin 3 → ℝ ↦
      ((1 * y 0 + y 0 ^ 2 / 2) + (3 * y 1 + y 1 ^ 2 / 2) + (5 * y 2 + y 2 ^ 2 / 2)) - 20 := by
    ext y
    simp [witnessPot]
  rw [heq, coordPartial_sub (((hterm 1 0).1.add (hterm 3 1).1).add (hterm 5 2).1)
      (differentiableAt_const 20),
    coordPartial_add ((hterm 1 0).1.add (hterm 3 1).1) (hterm 5 2).1,
    coordPartial_add (hterm 1 0).1 (hterm 3 1).1,
    (hterm 1 0).2, (hterm 3 1).2, (hterm 5 2).2, coordPartial_const]
  fin_cases i <;> simp [witnessShift] <;> ring

private lemma coordPartial_quot_witness (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    coordPartial (fun y ↦ witnessPot y / witnessDenom y) i x =
      laplaceWitnessLame i x / witnessDenom x := by
  have hp : DifferentiableAt ℝ (fun t ↦ witnessPot (Function.update x i t)) (x i) :=
    (contDiff_witnessPot.of_le (by norm_num)).contDiffOn.differentiableAt_update
      isOpen_univ le_rfl (Set.mem_univ x) i
  have hd : DifferentiableAt ℝ (fun t ↦ witnessDenom (Function.update x i t)) (x i) :=
    (contDiff_witnessDenom.of_le (by norm_num)).contDiffOn.differentiableAt_update
      isOpen_univ le_rfl (Set.mem_univ x) i
  have hden_ne : witnessDenom x ≠ 0 := (witnessDenom_pos hx).ne'
  rw [coordPartial_div hp hd hden_ne, coordPartial_witnessPot, coordPartial_witnessDenom,
    laplaceWitnessLame]
  field_simp

private lemma coordPartial_laplaceWitnessLame_ne {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    coordPartial (laplaceWitnessLame j) i x =
      (-1 / witnessDenom x) * laplaceWitnessLame i x := by
  have h1 : DifferentiableAt ℝ (fun t ↦ witnessShift j + Function.update x i t j) (x i) := by
    have heq : (fun t ↦ witnessShift j + Function.update x i t j) =
        fun _ ↦ witnessShift j + x j := by
      ext t
      simp [Function.update_of_ne hij.symm]
    rw [heq]
    exact differentiableAt_const _
  have h2 : DifferentiableAt ℝ
      (fun t ↦ witnessPot (Function.update x i t) / witnessDenom (Function.update x i t)) (x i) :=
    (((contDiff_witnessPot.of_le (by norm_num)).contDiffOn.div
      (contDiff_witnessDenom.of_le (by norm_num)).contDiffOn
      fun y hy ↦ (witnessDenom_pos hy).ne')).differentiableAt_update
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo) le_rfl hx i
  have heq : laplaceWitnessLame j =
      fun y ↦ (witnessShift j + y j) - witnessPot y / witnessDenom y := rfl
  nth_rw 1 [heq]
  rw [coordPartial_sub h1 h2, coordPartial_quot_witness i hx]
  have hconst : coordPartial (fun y : Fin 3 → ℝ ↦ witnessShift j + y j) i x = 0 := by
    rw [coordPartial_add (differentiableAt_const _)
      (((contDiff_pi.mp (contDiff_id (n := 1)) j).contDiffOn).differentiableAt_update
        isOpen_univ le_rfl (Set.mem_univ x) i)]
    simp [hij.symm]
  rw [hconst]
  ring

private noncomputable def witnessTangent (i : Fin 3) (x : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun m ↦
    (if m = i then (1 : ℝ) else 0) - x m / witnessDenom x

private lemma coordPartial_witnessTangent {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    coordPartial (witnessTangent i) j x = (-1 / witnessDenom x) • witnessTangent j x := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let f : (Fin 3 → ℝ) → Fin 3 → ℝ :=
    fun y m ↦ (if m = i then (1 : ℝ) else 0) - y m / witnessDenom y
  have hden_ne : witnessDenom x ≠ 0 := (witnessDenom_pos hx).ne'
  have hf_m : ∀ m : Fin 3, HasDerivAt (fun t ↦ f (Function.update x j t) m)
      ((-1 / witnessDenom x) * ((if m = j then (1 : ℝ) else 0) - x m / witnessDenom x)) (x j) := by
    intro m
    have hd_den : HasDerivAt (fun t ↦ witnessDenom (Function.update x j t)) 1 (x j) := by
      have hdf := ((contDiff_witnessDenom.of_le (by norm_num)).contDiffOn.differentiableAt_update
        isOpen_univ le_rfl (Set.mem_univ x) j).hasDerivAt
      rwa [← coordPartial_def, coordPartial_witnessDenom] at hdf
    by_cases hmj : m = j
    · subst hmj
      have hmi : m ≠ i := hij.symm
      have hnum : HasDerivAt (fun t : ℝ ↦ Function.update x m t m) 1 (x m) := by
        have heq : (fun t : ℝ ↦ Function.update x m t m) = id := funext fun t ↦ by simp
        rw [heq]
        exact hasDerivAt_id (x m)
      have hq := hnum.fun_div hd_den (by simpa using hden_ne)
      convert (hasDerivAt_const (x m) (0 : ℝ)).fun_sub hq using 1
      · ext t
        simp [f, hmi]
      · simp
        field_simp
    · have hnum : HasDerivAt (fun t : ℝ ↦ Function.update x j t m) 0 (x j) := by
        have heq : (fun t : ℝ ↦ Function.update x j t m) = fun _ ↦ x m := by
          ext t
          simp [Function.update_of_ne hmj]
        rw [heq]
        exact hasDerivAt_const _ _
      have hq := hnum.fun_div hd_den (by simpa using hden_ne)
      convert (hasDerivAt_const (x j) (if m = i then (1 : ℝ) else 0)).fun_sub hq using 1
      simp [hmj]
      field_simp
  have hpi : HasDerivAt (fun t ↦ f (Function.update x j t))
      ((-1 / witnessDenom x) • fun m ↦
        (if m = j then (1 : ℝ) else 0) - x m / witnessDenom x) (x j) := by
    rw [hasDerivAt_pi]
    exact hf_m
  have hL := L.hasFDerivAt.comp_hasDerivAt (x j) hpi
  rw [coordPartial_def]
  simpa [L, f, witnessTangent, map_smul, Function.comp_def] using hL.deriv

private lemma coordPartial_laplaceWitnessNet (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    coordPartial laplaceWitnessNet i x = laplaceWitnessLame i x • witnessTangent i x := by
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let f : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y m ↦
    witnessShift m * y m + y m ^ 2 / 2 - (witnessPot y / witnessDenom y) * y m
  have hq_hd : HasDerivAt
      (fun t ↦ witnessPot (Function.update x i t) / witnessDenom (Function.update x i t))
      (laplaceWitnessLame i x / witnessDenom x) (x i) := by
    have hU : IsOpen laplaceWitnessDomain :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hq_cd : ContDiffOn ℝ 1 (fun y ↦ witnessPot y / witnessDenom y) laplaceWitnessDomain :=
      ((contDiff_witnessPot.of_le (by norm_num)).contDiffOn).div
        ((contDiff_witnessDenom.of_le (by norm_num)).contDiffOn)
        fun y hy ↦ (witnessDenom_pos hy).ne'
    have hdf := (hq_cd.differentiableAt_update hU le_rfl hx i).hasDerivAt
    rwa [← coordPartial_def (fun y ↦ witnessPot y / witnessDenom y) i x,
      coordPartial_quot_witness i hx] at hdf
  have hf_m : ∀ m : Fin 3, HasDerivAt (fun t ↦ f (Function.update x i t) m)
      (laplaceWitnessLame i x * ((if m = i then (1 : ℝ) else 0) - x m / witnessDenom x)) (x i) := by
    intro m
    by_cases hmi : m = i
    · subst hmi
      have h1 : HasDerivAt (fun t : ℝ ↦ witnessShift m * t + t ^ 2 / 2)
          (witnessShift m + x m) (x m) := by
        have ha : HasDerivAt (fun t : ℝ ↦ witnessShift m * t) (witnessShift m) (x m) := by
          simpa using (hasDerivAt_id (x m)).const_mul (witnessShift m)
        have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x m) (x m) := by
          convert (hasDerivAt_pow 2 (x m)).div_const 2 using 1
          ring
        exact ha.fun_add hb
      have hid : HasDerivAt (fun t : ℝ ↦ t) 1 (x m) := hasDerivAt_id (x m)
      have h2 := hq_hd.fun_mul hid
      convert h1.fun_sub h2 using 1
      · ext t
        simp [f]
      · simp [laplaceWitnessLame]
        ring
    · have h1 : HasDerivAt (fun _ : ℝ ↦ witnessShift m * x m + x m ^ 2 / 2) 0 (x i) :=
        hasDerivAt_const _ _
      have h2 := hq_hd.mul_const (x m)
      convert h1.fun_sub h2 using 1
      · ext t
        simp [f, Function.update_of_ne hmi]
      · simp [hmi]
        ring
  have hpi : HasDerivAt (fun t ↦ f (Function.update x i t))
      (laplaceWitnessLame i x • fun m ↦
        (if m = i then (1 : ℝ) else 0) - x m / witnessDenom x) (x i) := by
    rw [hasDerivAt_pi]
    exact hf_m
  have hL := L.hasFDerivAt.comp_hasDerivAt (x i) hpi
  rw [coordPartial_def]
  simpa [L, f, laplaceWitnessNet, witnessTangent, map_smul, Function.comp_def] using hL.deriv

private lemma witness_isConjugateNetOn :
    IsConjugateNetOn laplaceWitnessNet laplaceWitnessDomain laplaceWitnessCoeff := by
  have hI : ∀ i : Fin 3, IsOpen (Set.Ioo (0 : ℝ) 1) := fun _ ↦ isOpen_Ioo
  have hU : IsOpen laplaceWitnessDomain := isOpen_set_pi Set.finite_univ fun i _ ↦ hI i
  have hden_ne : ∀ y ∈ laplaceWitnessDomain, witnessDenom y ≠ 0 :=
    fun y hy ↦ (witnessDenom_pos hy).ne'
  have hpot_cd : ContDiffOn ℝ 3 witnessPot laplaceWitnessDomain :=
    (contDiff_witnessPot.of_le (by norm_num)).contDiffOn
  have hden_cd : ContDiffOn ℝ 3 witnessDenom laplaceWitnessDomain :=
    (contDiff_witnessDenom.of_le (by norm_num)).contDiffOn
  have hquot_cd : ContDiffOn ℝ 3 (fun y ↦ witnessPot y / witnessDenom y) laplaceWitnessDomain :=
    hpot_cd.div hden_cd hden_ne
  have hr_cd : ContDiffOn ℝ 3 laplaceWitnessNet laplaceWitnessDomain := by
    let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    have hpi_cd : ContDiffOn ℝ 3 (fun y : Fin 3 → ℝ ↦ fun m : Fin 3 ↦
        witnessShift m * y m + y m ^ 2 / 2 - (witnessPot y / witnessDenom y) * y m)
        laplaceWitnessDomain := by
      rw [contDiffOn_pi]
      intro m
      have hid_m : ContDiffOn ℝ 3 (fun y : Fin 3 → ℝ ↦ y m) laplaceWitnessDomain :=
        (contDiff_pi.mp (contDiff_id (n := 3)) m).contDiffOn
      exact ((contDiffOn_const.mul hid_m).add ((hid_m.pow 2).div_const 2)).sub
        (hquot_cd.mul hid_m)
    exact L.contDiff.comp_contDiffOn hpi_cd
  have hh_cd : ∀ i, ContDiffOn ℝ 2 (laplaceWitnessLame i) laplaceWitnessDomain := by
    intro i
    have hid_i : ContDiffOn ℝ 3 (fun y : Fin 3 → ℝ ↦ y i) laplaceWitnessDomain :=
      (contDiff_pi.mp (contDiff_id (n := 3)) i).contDiffOn
    exact ((contDiffOn_const.add hid_i).sub hquot_cd).of_le (by norm_num)
  have hX_cd : ∀ i, ContDiffOn ℝ 1 (witnessTangent i) laplaceWitnessDomain := by
    intro i
    let L := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    have hpi_cd : ContDiffOn ℝ 1 (fun y : Fin 3 → ℝ ↦ fun m : Fin 3 ↦
        (if m = i then (1 : ℝ) else 0) - y m / witnessDenom y) laplaceWitnessDomain := by
      rw [contDiffOn_pi]
      intro m
      exact contDiffOn_const.sub (((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn).div
        (hden_cd.of_le (by norm_num)) hden_ne)
    exact L.contDiff.comp_contDiffOn hpi_cd
  have hβ_cd : ∀ i j : Fin 3, i ≠ j →
      ContDiffOn ℝ 1 (fun y ↦ -1 / witnessDenom y) laplaceWitnessDomain :=
    fun _ _ _ ↦ contDiffOn_const.div (hden_cd.of_le (by norm_num)) hden_ne
  have hβk : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ x ∈ laplaceWitnessDomain,
      coordPartial (fun y ↦ -1 / witnessDenom y) k x =
        (-1 / witnessDenom x) * (-1 / witnessDenom x) := by
    intro _ _ k _ _ _ x hx
    have hd : DifferentiableAt ℝ (fun t ↦ witnessDenom (Function.update x k t)) (x k) :=
      (hden_cd.of_le (by norm_num)).differentiableAt_update hU le_rfl hx k
    rw [coordPartial_div (differentiableAt_const (-1)) hd (hden_ne x hx),
      coordPartial_const, coordPartial_witnessDenom]
    have := hden_ne x hx
    field_simp
    ring
  exact (isConjugateNetOn_of_scaledTangents_and_rotationCoeffs hU hr_cd hX_cd hh_cd
    (fun i x hx ↦ (laplaceWitnessLame_pos i hx).ne') hβ_cd
    (fun i x hx ↦ coordPartial_laplaceWitnessNet i hx)
    (fun i j hij x hx ↦ coordPartial_witnessTangent hij hx)
    (fun i j hij x hx ↦ coordPartial_laplaceWitnessLame_ne hij hx) hβk).1

private lemma laplaceWitnessCoeff_eq {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    laplaceWitnessCoeff i j x =
      -laplaceWitnessLame j x / (witnessDenom x * laplaceWitnessLame i x) := by
  rw [laplaceWitnessCoeff, coordPartial_laplaceWitnessLame_ne hij.symm hx]
  have := (witnessDenom_pos hx).ne'
  have := (laplaceWitnessLame_pos i hx).ne'
  field_simp

private lemma laplaceWitnessInvariant_pos {i j : Fin 3} (hij : i ≠ j) {x : Fin 3 → ℝ}
    (hx : x ∈ laplaceWitnessDomain) :
    0 < laplaceInvariant laplaceWitnessCoeff i j x := by
  have hU : IsOpen laplaceWitnessDomain :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hden_pos := witnessDenom_pos hx
  have hhi_pos := laplaceWitnessLame_pos i hx
  have hhj_pos := laplaceWitnessLame_pos j hx
  have heq : EqOn (laplaceWitnessCoeff j i)
      (fun y ↦ -laplaceWitnessLame i y / (witnessDenom y * laplaceWitnessLame j y))
      laplaceWitnessDomain :=
    fun y hy ↦ laplaceWitnessCoeff_eq hij.symm hy
  rw [laplaceInvariant_apply, coordPartial_congrOn hU hx heq,
    laplaceWitnessCoeff_eq hij hx, laplaceWitnessCoeff_eq hij.symm hx]
  have hpot_cd : ContDiffOn ℝ 1 witnessPot laplaceWitnessDomain :=
    (contDiff_witnessPot.of_le (by norm_num)).contDiffOn
  have hden_cd : ContDiffOn ℝ 1 witnessDenom laplaceWitnessDomain :=
    (contDiff_witnessDenom.of_le (by norm_num)).contDiffOn
  have hquot_cd : ContDiffOn ℝ 1 (fun y ↦ witnessPot y / witnessDenom y) laplaceWitnessDomain :=
    hpot_cd.div hden_cd fun y hy ↦ (witnessDenom_pos hy).ne'
  have hh_cd : ∀ m, ContDiffOn ℝ 1 (laplaceWitnessLame m) laplaceWitnessDomain := fun m ↦
    (contDiffOn_const.add ((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn)).sub hquot_cd
  have hnum_d : DifferentiableAt ℝ (fun t ↦ -laplaceWitnessLame i (Function.update x j t)) (x j) :=
    ((hh_cd i).differentiableAt_update hU le_rfl hx j).neg
  have hden_d : DifferentiableAt ℝ
      (fun t ↦ witnessDenom (Function.update x j t) *
        laplaceWitnessLame j (Function.update x j t)) (x j) :=
    (hden_cd.differentiableAt_update hU le_rfl hx j).mul
      ((hh_cd j).differentiableAt_update hU le_rfl hx j)
  have hhj_deriv : coordPartial (laplaceWitnessLame j) j x =
      1 - laplaceWitnessLame j x / witnessDenom x := by
    have h1 : DifferentiableAt ℝ (fun t ↦ witnessShift j + Function.update x j t j) (x j) := by
      have heq' : (fun t ↦ witnessShift j + Function.update x j t j) = fun t ↦ witnessShift j + t :=
        funext fun t ↦ by simp
      rw [heq']
      exact (differentiableAt_const _).add differentiableAt_id
    have h2 := hquot_cd.differentiableAt_update hU le_rfl hx j
    have heq' : laplaceWitnessLame j =
        fun y ↦ (witnessShift j + y j) - witnessPot y / witnessDenom y := rfl
    nth_rw 1 [heq']
    rw [coordPartial_sub h1 h2, coordPartial_quot_witness j hx]
    have h3 : coordPartial (fun y : Fin 3 → ℝ ↦ witnessShift j + y j) j x = 1 := by
      rw [coordPartial_add (differentiableAt_const _)
        (((contDiff_pi.mp (contDiff_id (n := 1)) j).contDiffOn).differentiableAt_update
          isOpen_univ le_rfl (Set.mem_univ x) j)]
      simp
    rw [h3]
  rw [coordPartial_div hnum_d hden_d (mul_pos hden_pos hhj_pos).ne',
    coordPartial_neg, coordPartial_laplaceWitnessLame_ne hij.symm hx,
    coordPartial_mul (hden_cd.differentiableAt_update hU le_rfl hx j)
      ((hh_cd j).differentiableAt_update hU le_rfl hx j),
    coordPartial_witnessDenom, hhj_deriv]
  have halg : ((-((-1 / witnessDenom x) * laplaceWitnessLame j x) *
          (witnessDenom x * laplaceWitnessLame j x) -
        -laplaceWitnessLame i x *
          (1 * laplaceWitnessLame j x +
            witnessDenom x * (1 - laplaceWitnessLame j x / witnessDenom x))) /
          (witnessDenom x * laplaceWitnessLame j x) ^ 2) -
      (-laplaceWitnessLame j x / (witnessDenom x * laplaceWitnessLame i x)) *
        (-laplaceWitnessLame i x / (witnessDenom x * laplaceWitnessLame j x)) =
      laplaceWitnessLame i x / (witnessDenom x * laplaceWitnessLame j x ^ 2) := by
    have := hden_pos.ne'
    have := hhi_pos.ne'
    have := hhj_pos.ne'
    field_simp
    ring
  rw [halg]
  positivity

/-- **Joint 3D `Q(A_2)` Laplace-lattice witness**: on `(0, 1)³`, `laplaceWitnessNet` is a curved
3D conjugate net with strictly positive Laplace invariants and nonvanishing distinct Laplace
coefficients where all three `Q(A_2)` identities hold and the transformed nets are distinct from
the base net and from one another. -/
theorem laplaceWitness_rootLattice :
    let x₀ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x₀ ∈ laplaceWitnessDomain ∧
    IsConjugateNetOn laplaceWitnessNet laplaceWitnessDomain laplaceWitnessCoeff ∧
    0 < laplaceInvariant laplaceWitnessCoeff 0 1 x₀ ∧
    laplaceWitnessCoeff 1 0 x₀ ≠ laplaceWitnessCoeff 2 0 x₀ ∧
    laplaceTransformND (laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1)
      (laplaceTransformCoeff laplaceWitnessCoeff 0 1) 1 0 x₀ = laplaceWitnessNet x₀ ∧
    laplaceTransformND (laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1)
      (laplaceTransformCoeff laplaceWitnessCoeff 0 1) 1 2 x₀ =
      laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 2 x₀ ∧
    laplaceTransformND (laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1)
      (laplaceTransformCoeff laplaceWitnessCoeff 0 1) 2 0 x₀ =
      laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 2 1 x₀ ∧
    laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1 x₀ ≠ laplaceWitnessNet x₀ ∧
    laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1 x₀ ≠
      laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 2 x₀ := by
  dsimp only
  let x₀ : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ laplaceWitnessDomain := fun _ _ ↦ by norm_num
  have hr := witness_isConjugateNetOn
  have ha10_cd : ContDiffOn ℝ 1 (laplaceWitnessCoeff 1 0) laplaceWitnessDomain := by
    have hpot_cd : ContDiffOn ℝ 1 witnessPot laplaceWitnessDomain :=
      (contDiff_witnessPot.of_le (by norm_num)).contDiffOn
    have hden_cd : ContDiffOn ℝ 1 witnessDenom laplaceWitnessDomain :=
      (contDiff_witnessDenom.of_le (by norm_num)).contDiffOn
    have hquot_cd : ContDiffOn ℝ 1 (fun y ↦ witnessPot y / witnessDenom y) laplaceWitnessDomain :=
      hpot_cd.div hden_cd fun y hy ↦ (witnessDenom_pos hy).ne'
    have hh_cd : ∀ m, ContDiffOn ℝ 1 (laplaceWitnessLame m) laplaceWitnessDomain := fun m ↦
      (contDiffOn_const.add ((contDiff_pi.mp (contDiff_id (n := 1)) m).contDiffOn)).sub hquot_cd
    refine ((hh_cd 0).neg.div (hden_cd.mul (hh_cd 1))
      fun y hy ↦ (mul_pos (witnessDenom_pos hy) (laplaceWitnessLame_pos 1 hy)).ne').congr
      fun y hy ↦ laplaceWitnessCoeff_eq (by decide) hy
  have hinv01 : 0 < laplaceInvariant laplaceWitnessCoeff 0 1 x₀ :=
    laplaceWitnessInvariant_pos (by decide) hx₀
  have ha_ne : ∀ p q : Fin 3, p ≠ q → laplaceWitnessCoeff p q x₀ ≠ 0 := by
    intro p q hpq
    rw [laplaceWitnessCoeff_eq hpq hx₀]
    exact div_ne_zero (neg_ne_zero.mpr (laplaceWitnessLame_pos q hx₀).ne')
      (mul_pos (witnessDenom_pos hx₀) (laplaceWitnessLame_pos p hx₀)).ne'
  have hh1_ne_h2 : laplaceWitnessLame 1 x₀ ≠ laplaceWitnessLame 2 x₀ := by
    intro heq
    have hsub : laplaceWitnessLame 2 x₀ - laplaceWitnessLame 1 x₀ = 2 := by
      dsimp only [laplaceWitnessLame, witnessShift, x₀]
      norm_num
    linarith
  have hdiff12 : laplaceWitnessCoeff 1 0 x₀ ≠ laplaceWitnessCoeff 2 0 x₀ := by
    rw [laplaceWitnessCoeff_eq (by decide) hx₀, laplaceWitnessCoeff_eq (by decide) hx₀]
    intro heq
    have h0 := (laplaceWitnessLame_pos 0 hx₀).ne'
    have h1 := (laplaceWitnessLame_pos 1 hx₀).ne'
    have h2 := (laplaceWitnessLame_pos 2 hx₀).ne'
    have hd := (witnessDenom_pos hx₀).ne'
    apply hh1_ne_h2
    have hmul : -laplaceWitnessLame 0 x₀ * (witnessDenom x₀ * laplaceWitnessLame 2 x₀) =
        -laplaceWitnessLame 0 x₀ * (witnessDenom x₀ * laplaceWitnessLame 1 x₀) :=
      (div_eq_div_iff (mul_ne_zero hd h1) (mul_ne_zero hd h2)).mp heq
    exact mul_left_cancel₀ hd (mul_left_cancel₀ (neg_ne_zero.mpr h0) hmul).symm
  have hli : LinearIndependent ℝ
      ![coordPartial laplaceWitnessNet 0 x₀, coordPartial laplaceWitnessNet 1 x₀,
        coordPartial laplaceWitnessNet 2 x₀] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : ∀ m : Fin 3,
        ∑ p : Fin 3, g p * (laplaceWitnessLame p x₀ *
          ((if m = p then (1 : ℝ) else 0) - x₀ m / witnessDenom x₀)) = 0 := by
      intro m
      have hm := congrArg (fun v ↦ (EuclideanSpace.equiv (Fin 3) ℝ v) m) hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        coordPartial_laplaceWitnessNet _ hx₀, witnessTangent, map_add, map_smul, map_zero,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hm ⊢
      exact hm
    have h0 := hsum 0
    have h1 := hsum 1
    have h2 := hsum 2
    simp only [Fin.sum_univ_three, Fin.isValue, x₀, witnessDenom] at h0 h1 h2
    norm_num at h0 h1 h2
    have hl0 := laplaceWitnessLame_pos 0 hx₀
    have hl1 := laplaceWitnessLame_pos 1 hx₀
    have hl2 := laplaceWitnessLame_pos 2 hx₀
    have hc0 : g 0 * laplaceWitnessLame 0 x₀ = 0 := by linarith
    have hc1 : g 1 * laplaceWitnessLame 1 x₀ = 0 := by linarith
    have hc2 : g 2 * laplaceWitnessLame 2 x₀ = 0 := by linarith
    fin_cases i
    · exact (mul_eq_zero.mp hc0).resolve_right hl0.ne'
    · exact (mul_eq_zero.mp hc1).resolve_right hl1.ne'
    · exact (mul_eq_zero.mp hc2).resolve_right hl2.ne'
  have hli102 : LinearIndependent ℝ
      ![coordPartial laplaceWitnessNet 1 x₀, coordPartial laplaceWitnessNet 0 x₀,
        coordPartial laplaceWitnessNet 2 x₀] := by
    have hcomp := hli.comp ![1, 0, 2] (by decide)
    convert hcomp using 1
    ext m
    fin_cases m <;> rfl
  have hdarboux102 :=
    (darbouxEqLaplace_of_isConjugateNet hr (by decide) (by decide) (by decide) hx₀ hli102).1
  have hids := laplaceTransformND_rootLattice_identities hr ha10_cd
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    hx₀ (ha_ne 1 0 (by decide)) (ha_ne 2 0 (by decide)) (ha_ne 1 2 (by decide))
    hdiff12 hinv01.ne' hdarboux102
  have hv0_ne : coordPartial laplaceWitnessNet 0 x₀ ≠ 0 :=
    hli.ne_zero (0 : Fin 3)
  have hne_base : laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1 x₀ ≠
      laplaceWitnessNet x₀ := by
    rw [laplaceTransformND_apply, ne_eq, sub_eq_self]
    exact smul_ne_zero (inv_ne_zero (ha_ne 1 0 (by decide))) hv0_ne
  have hne_02 : laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 1 x₀ ≠
      laplaceTransformND laplaceWitnessNet laplaceWitnessCoeff 0 2 x₀ := by
    rw [laplaceTransformND_apply, laplaceTransformND_apply]
    intro heq
    have hsmul : (laplaceWitnessCoeff 1 0 x₀)⁻¹ • coordPartial laplaceWitnessNet 0 x₀ =
        (laplaceWitnessCoeff 2 0 x₀)⁻¹ • coordPartial laplaceWitnessNet 0 x₀ := by
      have := congrArg (fun v ↦ laplaceWitnessNet x₀ - v) heq
      simpa only [sub_sub_cancel] using this
    have hsub0 : ((laplaceWitnessCoeff 1 0 x₀)⁻¹ - (laplaceWitnessCoeff 2 0 x₀)⁻¹) •
        coordPartial laplaceWitnessNet 0 x₀ = 0 := by
      rw [sub_smul, hsmul, sub_self]
    have hinv_eq : (laplaceWitnessCoeff 1 0 x₀)⁻¹ = (laplaceWitnessCoeff 2 0 x₀)⁻¹ :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv0_ne)
    exact hdiff12 (inv_injective hinv_eq)
  exact ⟨hx₀, hr, hinv01, hdiff12, hids.1, hids.2.1, hids.2.2, hne_base, hne_02⟩

end Witness3D

end Papers.arxiv_2308_15959
