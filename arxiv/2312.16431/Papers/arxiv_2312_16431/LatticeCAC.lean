module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v1), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2312_16431.Defs

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consistency Around a Cube and Tetrahedron Properties of the 2D System

Formalization of Appendix A of Nobutaka Nakazono,
*"A higher-order generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v1`.

## Main declarations

- `CubeFaceEqs.Holds`, `cubeFaceEqs_holds_iff`: conjunction of the six face equations of a 3D
  consistency cube.
- `lattice2DPDE_iff_alternatingCubes`: equivalence between the 2D partial difference system
  `Lattice2DPDE` and the alternating 3D cube equations `evenCube` (for $l + m$ even) and
  `oddCube` (for $l + m$ odd).
- `evenCube_tetrahedron`, `oddCube_tetrahedron`: tetrahedron identities implied by `evenCube` and
  `oddCube`.
- `evenCube_cac_consistency`, `oddCube_cac_consistency`: existence, uniqueness, and three-face
  determination coincidence (consistency around a cube) for $C^{(e)}_{l,m}$ and $C^{(o)}_{l,m}$.
- `evenCube_rat_nondegenerate`, `oddCube_rat_nondegenerate`: concrete non-degenerate cube
  witnesses over $\mathbb{Q}$ with $\gamma \neq \delta$, nonzero parameters, and all eight
  vertices nonzero satisfying all six face equations and both tetrahedron relations.

## Source correspondence

- Appendix A (`\label{section:system_CAC_proof}`, `\eqref{eqns:UV_cube_even}`–
  `\eqref{eqns:UV_cube_odd}`): `CubeFaceEqs.Holds`, `lattice2DPDE_iff_alternatingCubes`,
  `evenCube_tetrahedron`, `oddCube_tetrahedron`, `evenCube_v11_determinations`,
  `evenCube_cac_consistency`, `oddCube_v11_determinations`, `oddCube_cac_consistency`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section CubeHelpers

/-- Conjunction of all six face equations $(\mathcal{A}, \mathcal{A}', \mathcal{B}, \mathcal{B}',
\mathcal{C}, \mathcal{C}')$ of a 3D consistency cube. -/
def CubeFaceEqs.Holds {K : Type*} (C : CubeFaceEqs K) : Prop :=
  C.faceA ∧ C.faceAA ∧ C.faceB ∧ C.faceBB ∧ C.faceC ∧ C.faceCC

/-- Unfolding equivalence for `CubeFaceEqs.Holds`. -/
@[simp, grind =]
theorem cubeFaceEqs_holds_iff {K : Type*} (C : CubeFaceEqs K) :
    C.Holds ↔ C.faceA ∧ C.faceAA ∧ C.faceB ∧ C.faceBB ∧ C.faceC ∧ C.faceCC := by
  rfl

private lemma pde2DA_iff {K : Type*} [Field K] (α β : ℤ → K) (γ : K) (U : ℤ → ℤ → K) (l m : ℤ) :
    pde2DA α β γ U l m ↔
      U (l + 1) (m + 1) / U l m + gammaSeq γ (l + m) ^ 4 * (U l (m + 1) / U (l + 1) m) +
        α l * β m * gammaSeq γ (l + m) = 0 := Iff.rfl

private lemma pde2DA'_iff {K : Type*} [Field K] (α β : ℤ → K) (δ : K) (V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DA' α β δ V l m ↔
      V (l + 1) (m + 1) / V l m + gammaSeq δ (l + m) ^ 4 * (V l (m + 1) / V (l + 1) m) +
        α l * β m * gammaSeq δ (l + m) = 0 := Iff.rfl

private lemma pde2DB_iff {K : Type*} [Field K] (β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DB β γ δ U V l m ↔
      if Even (l + m) then U l (m + 1) / V l m = V l (m + 1) / U l m
      else U l (m + 1) / V l m =
        (γ ^ 4 / δ ^ 4) *
          (V l (m + 1) / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1)) := Iff.rfl

private lemma pde2DC_iff {K : Type*} [Field K] (α : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    pde2DC α γ δ U V l m ↔
      if Even (l + m) then U l m / V (l + 1) m =
        (γ ^ 3 / δ ^ 3) * (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
      else U l m / V (l + 1) m =
        (γ / δ) *
          (U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))⁻¹ := Iff.rfl

private lemma evenCube_holds_iff {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    (evenCube α β γ δ U V l m).Holds ↔
      (U (l + 1) (m + 1) / U l m + γ ^ 4 * U l (m + 1) / U (l + 1) m + α l * β m * γ = 0) ∧
      (V (l + 1) (m + 1) / V l m + δ ^ 4 * V l (m + 1) / V (l + 1) m + α l * β m * δ = 0) ∧
      (U l (m + 1) / V l m = V l (m + 1) / U l m) ∧
      (U (l + 1) (m + 1) / V (l + 1) m = (γ ^ 4 / δ ^ 4) *
        (V (l + 1) (m + 1) / U (l + 1) m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m))) ∧
      (U l m / V (l + 1) m = (γ ^ 3 / δ ^ 3) *
        (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))) ∧
      (U l (m + 1) / V (l + 1) (m + 1) = (γ / δ) *
        (U (l + 1) (m + 1) / V l (m + 1) +
          γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3)))⁻¹) := Iff.rfl

private lemma oddCube_holds_iff {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    (oddCube α β γ δ U V l m).Holds ↔
      (U (l + 1) (m + 1) / U l m + U l (m + 1) / (γ ^ 4 * U (l + 1) m) + α l * β m / γ = 0) ∧
      (V (l + 1) (m + 1) / V l m + V l (m + 1) / (δ ^ 4 * V (l + 1) m) + α l * β m / δ = 0) ∧
      (U l (m + 1) / V l m = (γ ^ 4 / δ ^ 4) *
        (V l (m + 1) / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1))) ∧
      (U (l + 1) (m + 1) / V (l + 1) m = V (l + 1) (m + 1) / U (l + 1) m) ∧
      (U l m / V (l + 1) m = (γ / δ) *
        (U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))⁻¹) ∧
      (U l (m + 1) / V (l + 1) (m + 1) = (γ ^ 3 / δ ^ 3) *
        (V l (m + 1) / U (l + 1) (m + 1) -
          δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2)))) := Iff.rfl

private lemma evenCubeTetrahedron_iff {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    evenCubeTetrahedron α β γ δ U V l m ↔
      (U (l + 1) m * U l (m + 1) - (α l * (γ * δ) ^ (l - 2 * m - 3) / (δ * (γ - δ))) *
        (U (l + 1) m * V (l + 1) (m + 1) + γ ^ 3 * δ * U l (m + 1) * V l m +
          α l * β m * δ * U (l + 1) m * V l m) = 0) ∧
      (V (l + 1) m * V l (m + 1) + (α l * (γ * δ) ^ (l - 2 * m - 3) / (γ * (γ - δ))) *
        (U (l + 1) (m + 1) * V (l + 1) m + γ * δ ^ 3 * U l m * V l (m + 1) +
          α l * β m * γ * U l m * V (l + 1) m) = 0) := Iff.rfl

private lemma oddCubeTetrahedron_iff {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (U V : ℤ → ℤ → K) (l m : ℤ) :
    oddCubeTetrahedron α β γ δ U V l m ↔
      (V l m * V (l + 1) (m + 1) + (α l * (γ * δ) ^ (l - 2 * m - 2) / (γ ^ 3 * (γ - δ))) *
        (U l (m + 1) * V l m + γ ^ 3 * δ * U (l + 1) m * V (l + 1) (m + 1) +
          α l * β m * γ ^ 3 * U (l + 1) m * V l m) = 0) ∧
      (U l m * U (l + 1) (m + 1) - (α l * (γ * δ) ^ (l - 2 * m - 2) / (δ ^ 3 * (γ - δ))) *
        (U l m * V l (m + 1) + γ * δ ^ 3 * U (l + 1) (m + 1) * V (l + 1) m +
          α l * β m * δ ^ 3 * U l m * V (l + 1) m) = 0) := Iff.rfl

end CubeHelpers

section AppendixACubeEquiv

/-- Equivalence between `Lattice2DPDE` on $\mathbb{Z}^2$ and the space-filling arrangement of
even cubes $C^{(e)}_{l,m}$ (for $l + m$ even) and odd cubes $C^{(o)}_{l,m}$ (for $l + m$ odd). -/
theorem lattice2DPDE_iff_alternatingCubes {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) :
    Lattice2DPDE α β γ δ U V ↔
      ∀ l m : ℤ,
        (Even (l + m) → (evenCube α β γ δ U V l m).Holds) ∧
        (¬ Even (l + m) → (oddCube α β γ δ U V l m).Holds) := by
  rw [lattice2DPDE_def]
  constructor
  · intro hPDE l m
    constructor
    · intro hlm
      obtain ⟨hA, hAA, hB, hC⟩ := hPDE l m
      have hB1 := (hPDE (l + 1) m).2.2.1
      have hC1 := (hPDE l (m + 1)).2.2.2
      have hlm1 : ¬ Even ((l + 1) + m) := by
        rw [show (l + 1) + m = (l + m) + 1 from by ring, Int.even_add_one]
        exact not_not.mpr hlm
      have hlm2 : ¬ Even (l + (m + 1)) := by
        rw [show l + (m + 1) = (l + m) + 1 from by ring, Int.even_add_one]
        exact not_not.mpr hlm
      rw [pde2DA_iff] at hA; rw [pde2DA'_iff] at hAA
      rw [pde2DB_iff] at hB hB1; rw [pde2DC_iff] at hC hC1
      rw [evenCube_holds_iff]; rw [gammaSeq_even hlm] at hA hAA
      simp only [hlm, ↓reduceIte] at hB hC
      simp only [hlm1, ↓reduceIte] at hB1; simp only [hlm2, ↓reduceIte] at hC1
      refine ⟨by simpa [mul_div_assoc] using hA, by simpa [mul_div_assoc] using hAA, hB, ?_, hC, ?_⟩
      · simpa [show (l + 1) - 2 * m - 1 = l - 2 * m from by ring] using hB1
      · simpa [show l - 2 * (m + 1) - 1 = l - 2 * m - 3 from by ring] using hC1
    · intro hlm
      obtain ⟨hA, hAA, hB, hC⟩ := hPDE l m
      have hB1 := (hPDE (l + 1) m).2.2.1
      have hC1 := (hPDE l (m + 1)).2.2.2
      have hlm1 : Even ((l + 1) + m) := by
        rw [show (l + 1) + m = (l + m) + 1 from by ring, Int.even_add_one]; exact hlm
      have hlm2 : Even (l + (m + 1)) := by
        rw [show l + (m + 1) = (l + m) + 1 from by ring, Int.even_add_one]; exact hlm
      rw [pde2DA_iff] at hA; rw [pde2DA'_iff] at hAA
      rw [pde2DB_iff] at hB hB1; rw [pde2DC_iff] at hC hC1
      rw [oddCube_holds_iff]; rw [gammaSeq_odd hlm] at hA hAA
      simp only [hlm, ↓reduceIte] at hB hC
      simp only [hlm1, ↓reduceIte] at hB1; simp only [hlm2, ↓reduceIte] at hC1
      refine ⟨?_, ?_, hB, hB1, hC, ?_⟩
      · simp only [div_eq_mul_inv, mul_inv, inv_pow] at hA ⊢; linear_combination hA
      · simp only [div_eq_mul_inv, mul_inv, inv_pow] at hAA ⊢; linear_combination hAA
      · simpa [show l - 2 * (m + 1) = l - 2 * m - 2 from by ring] using hC1
  · intro hCube l m
    by_cases hlm : Even (l + m)
    · obtain ⟨hA, hAA, hB, _, hC, _⟩ := (evenCube_holds_iff α β γ δ U V l m).mp ((hCube l m).1 hlm)
      rw [pde2DA_iff, pde2DA'_iff, pde2DB_iff, pde2DC_iff, gammaSeq_even hlm, gammaSeq_even hlm]
      simp only [hlm, ↓reduceIte]
      exact ⟨by rw [← mul_div_assoc]; exact hA, by rw [← mul_div_assoc]; exact hAA, hB, hC⟩
    · obtain ⟨hA, hAA, hB, _, hC, _⟩ := (oddCube_holds_iff α β γ δ U V l m).mp ((hCube l m).2 hlm)
      rw [pde2DA_iff, pde2DA'_iff, pde2DB_iff, pde2DC_iff, gammaSeq_odd hlm, gammaSeq_odd hlm]
      simp only [hlm, ↓reduceIte]
      refine ⟨?_, ?_, hB, hC⟩
      · simp only [div_eq_mul_inv, mul_inv, inv_pow] at hA ⊢; linear_combination hA
      · simp only [div_eq_mul_inv, mul_inv, inv_pow] at hAA ⊢; linear_combination hAA

end AppendixACubeEquiv

section TetrahedronIdentities

/-- Tetrahedron identities for the even cube $C^{(e)}_{l,m}$: under nonvanishing denominators
and nonzero vertex values, the six face equations of $C^{(e)}_{l,m}$ imply both tetrahedron
relations. -/
theorem evenCube_tetrahedron {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hγδ : γ ≠ δ)
    (hU00 : U l m ≠ 0) (hU10 : U (l + 1) m ≠ 0)
    (hU01 : U l (m + 1) ≠ 0) (_hU11 : U (l + 1) (m + 1) ≠ 0)
    (hV00 : V l m ≠ 0) (_hV10 : V (l + 1) m ≠ 0)
    (hV01 : V l (m + 1) ≠ 0) (hV11 : V (l + 1) (m + 1) ≠ 0)
    (hCube : (evenCube α β γ δ U V l m).Holds) :
    evenCubeTetrahedron α β γ δ U V l m := by
  have hsub : γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  set u := U l m; set u10 := U (l + 1) m; set u01 := U l (m + 1); set u11 := U (l + 1) (m + 1)
  set v := V l m; set v10 := V (l + 1) m; set v01 := V l (m + 1); set v11 := V (l + 1) (m + 1)
  set a := α l; set b := β m; set E := (γ * δ) ^ (l - 2 * m)
  have hE : E ≠ 0 := zpow_ne_zero _ hgd
  have hE3 : (γ * δ) ^ (l - 2 * m - 3) = E / (γ * δ) ^ 3 := by
    rw [show l - 2 * m - 3 = (l - 2 * m) - 3 from by ring, zpow_sub₀ hgd]
    have h3 : (γ * δ) ^ (3 : ℤ) = (γ * δ) ^ 3 := by norm_num
    rw [h3]
  obtain ⟨hA, hAA, hB, hBB, hC, hCC⟩ := (evenCube_holds_iff α β γ δ U V l m).mp hCube
  rw [hE3] at hCC
  change u11 / u + γ ^ 4 * u01 / u10 + a * b * γ = 0 at hA
  change v11 / v + δ ^ 4 * v01 / v10 + a * b * δ = 0 at hAA
  change u01 / v = v01 / u at hB
  change u11 / v10 = (γ ^ 4 / δ ^ 4) * (v11 / u10 + b * δ ^ 4 * (γ - δ) / E) at hBB
  change u / v10 = (γ ^ 3 / δ ^ 3) * (v / u10 - δ ^ 3 * (γ - δ) / (a * E)) at hC
  change u01 / v11 = (γ / δ) * (u11 / v01 + γ * (γ - δ) / (a * (E / (γ * δ) ^ 3)))⁻¹ at hCC
  have hA' : u10 * u11 + γ ^ 4 * u * u01 + a * b * γ * u * u10 = 0 := by
    field_simp at hA; linear_combination hA
  have hAA' : v10 * v11 + δ ^ 4 * v * v01 + a * b * δ * v * v10 = 0 := by
    field_simp at hAA; linear_combination hAA
  have hB' : u * u01 = v * v01 := by field_simp at hB; linear_combination hB
  have hBB' : δ ^ 4 * u10 * u11 * E =
      γ ^ 4 * v10 * v11 * E + b * γ ^ 4 * δ ^ 4 * (γ - δ) * u10 * v10 := by
    field_simp at hBB; linear_combination hBB
  have hC' : δ ^ 3 * u * u10 * a * E =
      γ ^ 3 * v * v10 * a * E - γ ^ 3 * δ ^ 3 * (γ - δ) * u10 * v10 := by
    field_simp at hC; linear_combination hC
  have hCCnz : u11 / v01 + γ * (γ - δ) / (a * (E / (γ * δ) ^ 3)) ≠ 0 := by
    intro hz; rw [hz, inv_zero, mul_zero] at hCC; exact div_ne_zero hU01 hV11 hCC
  have hCC' : γ * v01 * v11 * a * E =
      δ * u01 * u11 * a * E + γ ^ 4 * δ ^ 4 * (γ - δ) * u01 * v01 := by
    have h1 : (u01 / v11) * (u11 / v01 + γ * (γ - δ) / (a * (E / (γ * δ) ^ 3))) = γ / δ := by
      rw [hCC, mul_assoc, inv_mul_cancel₀ hCCnz, mul_one]
    field_simp at h1; linear_combination -h1
  rw [evenCubeTetrahedron_iff]
  change (u10 * u01 - (a * (γ * δ) ^ (l - 2 * m - 3) / (δ * (γ - δ))) *
      (u10 * v11 + γ ^ 3 * δ * u01 * v + a * b * δ * u10 * v) = 0) ∧
    (v10 * v01 + (a * (γ * δ) ^ (l - 2 * m - 3) / (γ * (γ - δ))) *
      (u11 * v10 + γ * δ ^ 3 * u * v01 + a * b * γ * u * v10) = 0)
  rw [hE3]
  constructor
  · field_simp
    have hpoly : γ * u * u01 *
        (γ ^ 3 * δ ^ 4 * (γ - δ) * u10 * u01 -
          a * E * (u10 * v11 + γ ^ 3 * δ * u01 * v + a * b * δ * u10 * v)) = 0 := by
      linear_combination -u10 * v * hCC' -
        (γ * u10 * v11 * a * E - γ ^ 4 * δ ^ 4 * (γ - δ) * u10 * u01) * hB' -
        δ * u01 * v * a * E * hA'
    have h0 := (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (mul_ne_zero hγ hU00) hU01)
    linear_combination h0
  · field_simp
    have hpoly : δ ^ 4 * u10 *
        (γ ^ 4 * δ ^ 3 * (γ - δ) * v10 * v01 +
          a * E * (u11 * v10 + γ * δ ^ 3 * u * v01 + a * b * γ * u * v10)) = 0 := by
      linear_combination a * v10 * hBB' + γ ^ 4 * a * E * v10 * hAA' +
        γ * δ * (δ ^ 3 * v01 + a * b * v10) * hC'
    have h0 := (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (pow_ne_zero 4 hδ) hU10)
    linear_combination h0

/-- Tetrahedron identities for the odd cube $C^{(o)}_{l,m}$: under nonvanishing denominators
and nonzero vertex values, the six face equations of $C^{(o)}_{l,m}$ imply both tetrahedron
relations. -/
theorem oddCube_tetrahedron {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hγδ : γ ≠ δ)
    (hU00 : U l m ≠ 0) (hU10 : U (l + 1) m ≠ 0)
    (_hU01 : U l (m + 1) ≠ 0) (_hU11 : U (l + 1) (m + 1) ≠ 0)
    (hV00 : V l m ≠ 0) (hV10 : V (l + 1) m ≠ 0)
    (_hV01 : V l (m + 1) ≠ 0) (_hV11 : V (l + 1) (m + 1) ≠ 0)
    (hCube : (oddCube α β γ δ U V l m).Holds) :
    oddCubeTetrahedron α β γ δ U V l m := by
  have hsub : γ - δ ≠ 0 := sub_ne_zero.mpr hγδ
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  set u := U l m; set u10 := U (l + 1) m; set u01 := U l (m + 1); set u11 := U (l + 1) (m + 1)
  set v := V l m; set v10 := V (l + 1) m; set v01 := V l (m + 1); set v11 := V (l + 1) (m + 1)
  set a := α l; set b := β m; set E := (γ * δ) ^ (l - 2 * m - 1)
  have hE : E ≠ 0 := zpow_ne_zero _ hgd
  have hE2 : (γ * δ) ^ (l - 2 * m - 2) = E / (γ * δ) := by
    rw [show l - 2 * m - 2 = (l - 2 * m - 1) - 1 from by ring, zpow_sub₀ hgd, zpow_one]
  obtain ⟨hA, hAA, _, hBB, hC, _⟩ := (oddCube_holds_iff α β γ δ U V l m).mp hCube
  change u11 / u + u01 / (γ ^ 4 * u10) + a * b / γ = 0 at hA
  change v11 / v + v01 / (δ ^ 4 * v10) + a * b / δ = 0 at hAA
  change u11 / v10 = v11 / u10 at hBB
  change u / v10 = (γ / δ) * (u10 / v + γ * (γ - δ) / (a * E))⁻¹ at hC
  have hA' : γ ^ 4 * u10 * u11 + u * u01 + a * b * γ ^ 3 * u * u10 = 0 := by
    field_simp at hA; linear_combination hA
  have hAA' : δ ^ 4 * v10 * v11 + v * v01 + a * b * δ ^ 3 * v * v10 = 0 := by
    field_simp at hAA; linear_combination hAA
  have hBB' : u10 * u11 = v10 * v11 := by field_simp at hBB; linear_combination hBB
  have hCnz : u10 / v + γ * (γ - δ) / (a * E) ≠ 0 := by
    intro hz; rw [hz, inv_zero, mul_zero] at hC; exact div_ne_zero hU00 hV10 hC
  have hC' : γ * v * v10 * a * E = δ * u * u10 * a * E + γ * δ * (γ - δ) * u * v := by
    have h1 : (u / v10) * (u10 / v + γ * (γ - δ) / (a * E)) = γ / δ := by
      rw [hC, mul_assoc, inv_mul_cancel₀ hCnz, mul_one]
    field_simp at h1; linear_combination -h1
  rw [oddCubeTetrahedron_iff]
  change (v * v11 + (a * (γ * δ) ^ (l - 2 * m - 2) / (γ ^ 3 * (γ - δ))) *
      (u01 * v + γ ^ 3 * δ * u10 * v11 + a * b * γ ^ 3 * u10 * v) = 0) ∧
    (u * u11 - (a * (γ * δ) ^ (l - 2 * m - 2) / (δ ^ 3 * (γ - δ))) *
      (u * v01 + γ * δ ^ 3 * u11 * v10 + a * b * δ ^ 3 * u * v10) = 0)
  rw [hE2]
  constructor
  · field_simp
    have h0 : γ ^ 4 * δ * (γ - δ) * v * v11 +
        a * E * (u01 * v + γ ^ 3 * δ * u10 * v11 + a * b * γ ^ 3 * u10 * v) = 0 := by
      have hpoly : u *
          (γ ^ 4 * δ * (γ - δ) * v * v11 +
            a * E * (u01 * v + γ ^ 3 * δ * u10 * v11 + a * b * γ ^ 3 * u10 * v)) = 0 := by
        linear_combination a * E * v * hA' - γ ^ 4 * a * E * v * hBB' - γ ^ 3 * v11 * hC'
      exact (mul_eq_zero.mp hpoly).resolve_left hU00
    linear_combination h0
  · field_simp
    have h0 : γ * δ ^ 4 * (γ - δ) * u * u11 -
        a * E * (u * v01 + γ * δ ^ 3 * u11 * v10 + a * b * δ ^ 3 * u * v10) = 0 := by
      have hpoly : v *
          (γ * δ ^ 4 * (γ - δ) * u * u11 -
            a * E * (u * v01 + γ * δ ^ 3 * u11 * v10 + a * b * δ ^ 3 * u * v10)) = 0 := by
        linear_combination -a * E * u * hAA' - δ ^ 4 * a * E * u * hBB' - δ ^ 3 * u11 * hC'
      exact (mul_eq_zero.mp hpoly).resolve_left hV00
    linear_combination h0

end TetrahedronIdentities

section ConsistencyAroundCube

/-- Field $U$ updated at $(l + 1, m + 1)$ to $\widetilde{\overline{U}} = u_{11}$. -/
def cubeUpdateU {K : Type*} (U : ℤ → ℤ → K) (l m : ℤ) (u11 : K) : ℤ → ℤ → K :=
  fun i j ↦ if i = l + 1 ∧ j = m + 1 then u11 else U i j

/-- Field $V$ updated at $(l + 1, m)$, $(l, m + 1)$, and $(l + 1, m + 1)$ to
$\overline{V} = v_{10}$, $\widetilde{V} = v_{01}$, and $\widetilde{\overline{V}} = v_{11}$. -/
def cubeUpdateV {K : Type*} (V : ℤ → ℤ → K) (l m : ℤ) (v10 v01 v11 : K) : ℤ → ℤ → K :=
  fun i j ↦
    if i = l + 1 ∧ j = m then v10
    else if i = l ∧ j = m + 1 then v01
    else if i = l + 1 ∧ j = m + 1 then v11
    else V i j

@[simp] private lemma cubeUpdateU_00 {K : Type*} (U : ℤ → ℤ → K) (l m : ℤ) (u11 : K) :
    cubeUpdateU U l m u11 l m = U l m := by simp [cubeUpdateU]
@[simp] private lemma cubeUpdateU_10 {K : Type*} (U : ℤ → ℤ → K) (l m : ℤ) (u11 : K) :
    cubeUpdateU U l m u11 (l + 1) m = U (l + 1) m := by simp [cubeUpdateU]
@[simp] private lemma cubeUpdateU_01 {K : Type*} (U : ℤ → ℤ → K) (l m : ℤ) (u11 : K) :
    cubeUpdateU U l m u11 l (m + 1) = U l (m + 1) := by simp [cubeUpdateU]
@[simp] private lemma cubeUpdateU_11 {K : Type*} (U : ℤ → ℤ → K) (l m : ℤ) (u11 : K) :
    cubeUpdateU U l m u11 (l + 1) (m + 1) = u11 := by simp [cubeUpdateU]
@[simp] private lemma cubeUpdateV_00 {K : Type*} (V : ℤ → ℤ → K) (l m : ℤ) (v10 v01 v11 : K) :
    cubeUpdateV V l m v10 v01 v11 l m = V l m := by simp [cubeUpdateV]
@[simp] private lemma cubeUpdateV_10 {K : Type*} (V : ℤ → ℤ → K) (l m : ℤ) (v10 v01 v11 : K) :
    cubeUpdateV V l m v10 v01 v11 (l + 1) m = v10 := by simp [cubeUpdateV]
@[simp] private lemma cubeUpdateV_01 {K : Type*} (V : ℤ → ℤ → K) (l m : ℤ) (v10 v01 v11 : K) :
    cubeUpdateV V l m v10 v01 v11 l (m + 1) = v01 := by simp [cubeUpdateV]
@[simp] private lemma cubeUpdateV_11 {K : Type*} (V : ℤ → ℤ → K) (l m : ℤ) (v10 v01 v11 : K) :
    cubeUpdateV V l m v10 v01 v11 (l + 1) (m + 1) = v11 := by simp [cubeUpdateV]

/-- Evolved vertex $\widetilde{\overline{U}}$ for the even cube $C^{(e)}_{l,m}$ from face
$\mathcal{A}$. -/
def evenCubeU11 {K : Type*} [Field K] (α β : ℤ → K) (γ : K) (u u10 u01 : K) (l m : ℤ) : K :=
  -u * (γ ^ 4 * u01 / u10 + α l * β m * γ)

/-- Evolved vertex $\widetilde{V}$ for the even cube $C^{(e)}_{l,m}$ from face $\mathcal{B}$. -/
def evenCubeV01 {K : Type*} [Field K] (u u01 v : K) : K :=
  u * u01 / v

/-- Evolved vertex $\overline{V}$ for the even cube $C^{(e)}_{l,m}$ from face $\mathcal{C}$. -/
def evenCubeV10 {K : Type*} [Field K] (α : ℤ → K) (γ δ : K) (u u10 v : K) (l m : ℤ) : K :=
  u / ((γ ^ 3 / δ ^ 3) * (v / u10 - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m))))

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(e)}_{l,m}$ from face $\mathcal{A}'$. -/
def evenCubeV11FromAA {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  -v * (δ ^ 4 * evenCubeV01 u u01 v / evenCubeV10 α γ δ u u10 v l m + α l * β m * δ)

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(e)}_{l,m}$ from face $\mathcal{B}'$. -/
def evenCubeV11FromBB {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  u10 * ((δ ^ 4 / γ ^ 4) * (evenCubeU11 α β γ u u10 u01 l m / evenCubeV10 α γ δ u u10 v l m) -
    β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m))

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(e)}_{l,m}$ from face $\mathcal{C}'$. -/
def evenCubeV11FromCC {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  u01 * (δ / γ) * (evenCubeU11 α β γ u u10 u01 l m / evenCubeV01 u u01 v +
    γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3)))

/-- Coincidence of the three determinations of $\widetilde{\overline{V}}$ from faces
$\mathcal{A}'$, $\mathcal{B}'$, and $\mathcal{C}'$ for $C^{(e)}_{l,m}$. -/
theorem evenCube_v11_determinations {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (u u10 u01 v : K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hu : u ≠ 0) (hu10 : u10 ≠ 0) (hu01 : u01 ≠ 0) (hv : v ≠ 0)
    (hC : v / u10 ≠ δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m))) :
    evenCubeV11FromAA α β γ δ u u10 u01 v l m =
      evenCubeV11FromBB α β γ δ u u10 u01 v l m ∧
    evenCubeV11FromBB α β γ δ u u10 u01 v l m =
      evenCubeV11FromCC α β γ δ u u10 u01 v l m := by
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  have hE : (γ * δ) ^ (l - 2 * m) ≠ 0 := zpow_ne_zero _ hgd
  have hE3 : (γ * δ) ^ (l - 2 * m - 3) = (γ * δ) ^ (l - 2 * m) / (γ * δ) ^ 3 := by
    rw [show l - 2 * m - 3 = (l - 2 * m) - 3 from by ring, zpow_sub₀ hgd]
    have h3 : (γ * δ) ^ (3 : ℤ) = (γ * δ) ^ 3 := by norm_num
    rw [h3]
  have hsub : v / u10 - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)) ≠ 0 := sub_ne_zero.mpr hC
  have hv10 : evenCubeV10 α γ δ u u10 v l m ≠ 0 :=
    div_ne_zero hu (mul_ne_zero (div_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 3 hδ)) hsub)
  have hv01 : evenCubeV01 u u01 v ≠ 0 := div_ne_zero (mul_ne_zero hu hu01) hv
  constructor
  · simp only [evenCubeV11FromAA, evenCubeV11FromBB, evenCubeU11, evenCubeV01, evenCubeV10]
    field_simp; ring
  · simp only [evenCubeV11FromBB, evenCubeV11FromCC, evenCubeU11, evenCubeV01, evenCubeV10, hE3]
    field_simp; ring

/-- Consistency Around a Cube (CAC) for the even cube $C^{(e)}_{l,m}$: given nonzero initial
values $(U, \overline{U}, \widetilde{U}, V)$ away from the pole of face $\mathcal{C}$, there
exist unique $(\overline{V}, \widetilde{V}, \widetilde{\overline{U}}, \widetilde{\overline{V}})$
satisfying all six face equations of $C^{(e)}_{l,m}$, and all three determinations of
$\widetilde{\overline{V}}$ from $\mathcal{A}'$, $\mathcal{B}'$, and $\mathcal{C}'$ coincide. -/
theorem evenCube_cac_consistency {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hU00 : U l m ≠ 0) (hU10 : U (l + 1) m ≠ 0)
    (hU01 : U l (m + 1) ≠ 0) (hV00 : V l m ≠ 0)
    (hC : V l m / U (l + 1) m ≠ δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m))) :
    (∃! x : K × K × K × K,
      (evenCube α β γ δ (cubeUpdateU U l m x.2.2.1)
        (cubeUpdateV V l m x.1 x.2.1 x.2.2.2) l m).Holds) ∧
    (evenCubeV11FromAA α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m =
      evenCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m ∧
     evenCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m =
      evenCubeV11FromCC α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m) := by
  have hdet := evenCube_v11_determinations α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
    l m hα hγ hδ hU00 hU10 hU01 hV00 hC
  refine ⟨?_, hdet⟩
  let v10 := evenCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m
  let v01 := evenCubeV01 (U l m) (U l (m + 1)) (V l m)
  let u11 := evenCubeU11 α β γ (U l m) (U (l + 1) m) (U l (m + 1)) l m
  let v11 := evenCubeV11FromAA α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  have hE : (γ * δ) ^ (l - 2 * m) ≠ 0 := zpow_ne_zero _ hgd
  have hsub : V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)) ≠ 0 :=
    sub_ne_zero.mpr hC
  have hv10 : v10 ≠ 0 :=
    div_ne_zero hU00 (mul_ne_zero (div_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 3 hδ)) hsub)
  have hv01 : v01 ≠ 0 := div_ne_zero (mul_ne_zero hU00 hU01) hV00
  refine ⟨(v10, v01, u11, v11), ?_, ?_⟩
  · dsimp only
    rw [evenCube_holds_iff]
    simp only [cubeUpdateU_00, cubeUpdateU_10, cubeUpdateU_01, cubeUpdateU_11,
      cubeUpdateV_00, cubeUpdateV_10, cubeUpdateV_01, cubeUpdateV_11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [u11, evenCubeU11]; field_simp; ring
    · dsimp only [v11, evenCubeV11FromAA]
      have hv10' : evenCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m ≠ 0 := hv10
      field_simp; ring
    · dsimp only [v01, evenCubeV01]; field_simp
    · have hv11B : v11 = evenCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
          l m := hdet.1
      rw [hv11B]; dsimp only [evenCubeV11FromBB]
      have hv10' : evenCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m ≠ 0 := hv10
      change u11 / evenCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m =
        (γ ^ 4 / δ ^ 4) *
          (U (l + 1) m *
              ((δ ^ 4 / γ ^ 4) * (u11 / evenCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m) -
                β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m)) / U (l + 1) m +
            β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m))
      field_simp; ring
    · dsimp only [v10, evenCubeV10]
      set D := (γ ^ 3 / δ ^ 3) *
        (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
      have hD : D ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 3 hδ)) hsub
      field_simp
    · have hv11C : v11 = evenCubeV11FromCC α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
          l m := hdet.1.trans hdet.2
      rw [hv11C]; dsimp only [evenCubeV11FromCC]
      change U l (m + 1) /
          (U l (m + 1) * (δ / γ) *
            (u11 / v01 + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3)))) =
        (γ / δ) * (u11 / v01 + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3)))⁻¹
      set S : K := u11 / v01 + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 3))
      by_cases hS : S = 0 <;> [simp [hS]; field_simp]
  · rintro ⟨v10', v01', u11', v11'⟩ hCube
    dsimp only at hCube; rw [evenCube_holds_iff] at hCube
    simp only [cubeUpdateU_00, cubeUpdateU_10, cubeUpdateU_01, cubeUpdateU_11,
      cubeUpdateV_00, cubeUpdateV_10, cubeUpdateV_01, cubeUpdateV_11] at hCube
    obtain ⟨hA, hAA, hB, _, hCeq, _⟩ := hCube
    have hu11' : u11' = u11 := by
      have h1 : u11' / U l m = -(γ ^ 4 * U l (m + 1) / U (l + 1) m + α l * β m * γ) := by
        linear_combination hA
      rw [← div_mul_cancel₀ u11' hU00, h1]; dsimp only [u11, evenCubeU11]; ring
    have hv01' : v01' = v01 := by
      rw [← div_mul_cancel₀ v01' hU00, ← hB]; dsimp only [v01, evenCubeV01]; ring
    have hv10' : v10' = v10 := by
      set D := (γ ^ 3 / δ ^ 3) *
        (V l m / U (l + 1) m - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m)))
      have hD : D ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 3 hδ)) hsub
      have hv10nz : v10' ≠ 0 := fun hz ↦ by rw [hz, div_zero] at hCeq; exact hD hCeq.symm
      rw [← mul_div_cancel_left₀ v10' hD, ← (div_eq_iff hv10nz).mp hCeq]; rfl
    have hv11' : v11' = v11 := by
      have h1 : v11' / V l m = -(δ ^ 4 * v01' / v10' + α l * β m * δ) := by linear_combination hAA
      rw [← div_mul_cancel₀ v11' hV00, h1, hv01', hv10']; dsimp only [v11, evenCubeV11FromAA]; ring
    rw [hv10', hv01', hu11', hv11']

/-- Evolved vertex $\widetilde{\overline{U}}$ for the odd cube $C^{(o)}_{l,m}$ from face
$\mathcal{A}$. -/
def oddCubeU11 {K : Type*} [Field K] (α β : ℤ → K) (γ : K) (u u10 u01 : K) (l m : ℤ) : K :=
  -u * (u01 / (γ ^ 4 * u10) + α l * β m / γ)

/-- Evolved vertex $\widetilde{V}$ for the odd cube $C^{(o)}_{l,m}$ from face $\mathcal{B}$. -/
def oddCubeV01 {K : Type*} [Field K] (β : ℤ → K) (γ δ : K) (u u01 v : K) (l m : ℤ) : K :=
  u * ((δ ^ 4 / γ ^ 4) * (u01 / v) - β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1))

/-- Evolved vertex $\overline{V}$ for the odd cube $C^{(o)}_{l,m}$ from face $\mathcal{C}$. -/
def oddCubeV10 {K : Type*} [Field K] (α : ℤ → K) (γ δ : K) (u u10 v : K) (l m : ℤ) : K :=
  u * (δ / γ) * (u10 / v + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)))

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(o)}_{l,m}$ from face $\mathcal{A}'$. -/
def oddCubeV11FromAA {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  -v * (oddCubeV01 β γ δ u u01 v l m / (δ ^ 4 * oddCubeV10 α γ δ u u10 v l m) + α l * β m / δ)

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(o)}_{l,m}$ from face $\mathcal{B}'$. -/
def oddCubeV11FromBB {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  u10 * (oddCubeU11 α β γ u u10 u01 l m / oddCubeV10 α γ δ u u10 v l m)

/-- Determination of $\widetilde{\overline{V}}$ in $C^{(o)}_{l,m}$ from face $\mathcal{C}'$. -/
def oddCubeV11FromCC {K : Type*} [Field K] (α β : ℤ → K) (γ δ : K)
    (u u10 u01 v : K) (l m : ℤ) : K :=
  u01 / ((γ ^ 3 / δ ^ 3) * (oddCubeV01 β γ δ u u01 v l m / oddCubeU11 α β γ u u10 u01 l m -
    δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2))))

private lemma oddCube_cc_denom_eq {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (u u10 u01 v : K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hu : u ≠ 0) (hu10 : u10 ≠ 0) (hv : v ≠ 0)
    (hC : u10 / v + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)) ≠ 0)
    (hA : u01 / (γ ^ 4 * u10) + α l * β m / γ ≠ 0) :
    oddCubeV01 β γ δ u u01 v l m / oddCubeU11 α β γ u u10 u01 l m -
      δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2)) =
      (δ ^ 3 / γ ^ 3) * (u01 / (u10 * (oddCubeU11 α β γ u u10 u01 l m /
        oddCubeV10 α γ δ u u10 v l m))) := by
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  let E : K := (γ * δ) ^ (l - 2 * m - 1)
  have hE : E ≠ 0 := zpow_ne_zero _ hgd
  have hE1 : (γ * δ) ^ (l - 2 * m - 1) = E := rfl
  have hE2 : (γ * δ) ^ (l - 2 * m - 2) = E / (γ * δ) := by
    rw [show l - 2 * m - 2 = (l - 2 * m - 1) - 1 from by ring, zpow_sub₀ hgd, zpow_one]
  set NA : K := u01 + α l * β m * γ ^ 3 * u10
  set NC : K := u10 * α l * E + γ * (γ - δ) * v
  have hNA : NA ≠ 0 := fun hz ↦ by apply hA; field_simp; linear_combination hz
  have hNC : NC ≠ 0 := fun hz ↦ by
    have hC' : u10 / v + γ * (γ - δ) / (α l * E) ≠ 0 := hC
    apply hC'; field_simp; linear_combination hz
  have hfU11 : oddCubeU11 α β γ u u10 u01 l m = -u * NA / (γ ^ 4 * u10) := by
    simp only [oddCubeU11, NA]; field_simp
  have hfV01 : oddCubeV01 β γ δ u u01 v l m =
      u * δ ^ 4 * (u01 * E - β m * γ ^ 4 * (γ - δ) * v) / (γ ^ 4 * v * E) := by
    simp only [oddCubeV01, hE1]; field_simp
  have hfV10 : oddCubeV10 α γ δ u u10 v l m = u * δ * NC / (γ * v * α l * E) := by
    simp only [oddCubeV10, hE1, NC]; field_simp
  rw [hfV01, hfU11, hfV10, hE2]; field_simp; simp only [NA, NC]; ring

/-- Coincidence of the three determinations of $\widetilde{\overline{V}}$ from faces
$\mathcal{A}'$, $\mathcal{B}'$, and $\mathcal{C}'$ for $C^{(o)}_{l,m}$. -/
theorem oddCube_v11_determinations {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (u u10 u01 v : K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hu : u ≠ 0) (hu10 : u10 ≠ 0) (hu01 : u01 ≠ 0) (hv : v ≠ 0)
    (hC : u10 / v + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)) ≠ 0)
    (hA : u01 / (γ ^ 4 * u10) + α l * β m / γ ≠ 0) :
    oddCubeV11FromAA α β γ δ u u10 u01 v l m =
      oddCubeV11FromBB α β γ δ u u10 u01 v l m ∧
    oddCubeV11FromBB α β γ δ u u10 u01 v l m =
      oddCubeV11FromCC α β γ δ u u10 u01 v l m := by
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  let E : K := (γ * δ) ^ (l - 2 * m - 1)
  have hE : E ≠ 0 := zpow_ne_zero _ hgd
  have hE1 : (γ * δ) ^ (l - 2 * m - 1) = E := rfl
  set NA : K := u01 + α l * β m * γ ^ 3 * u10
  set NC : K := u10 * α l * E + γ * (γ - δ) * v
  have hNA : NA ≠ 0 := fun hz ↦ by apply hA; field_simp; linear_combination hz
  have hNC : NC ≠ 0 := fun hz ↦ by
    have hC' : u10 / v + γ * (γ - δ) / (α l * E) ≠ 0 := hC
    apply hC'; field_simp; linear_combination hz
  have hfU11 : oddCubeU11 α β γ u u10 u01 l m = -u * NA / (γ ^ 4 * u10) := by
    simp only [oddCubeU11, NA]; field_simp
  have hfV01 : oddCubeV01 β γ δ u u01 v l m =
      u * δ ^ 4 * (u01 * E - β m * γ ^ 4 * (γ - δ) * v) / (γ ^ 4 * v * E) := by
    simp only [oddCubeV01, hE1]; field_simp
  have hfV10 : oddCubeV10 α γ δ u u10 v l m = u * δ * NC / (γ * v * α l * E) := by
    simp only [oddCubeV10, hE1, NC]; field_simp
  have hid := oddCube_cc_denom_eq α β γ δ u u10 u01 v l m hα hγ hδ hu hu10 hv hC hA
  constructor
  · simp only [oddCubeV11FromAA, oddCubeV11FromBB]
    rw [hfV01, hfU11, hfV10]; field_simp; simp only [NA, NC]; ring
  · simp only [oddCubeV11FromBB, oddCubeV11FromCC]
    rw [hid, hfU11, hfV10]; field_simp

/-- Consistency Around a Cube (CAC) for the odd cube $C^{(o)}_{l,m}$: given nonzero initial
values $(U, \overline{U}, \widetilde{U}, V)$ away from the poles of faces $\mathcal{C}$ and
$\mathcal{C}'$, there exist unique
$(\overline{V}, \widetilde{V}, \widetilde{\overline{U}}, \widetilde{\overline{V}})$
satisfying all six face equations of $C^{(o)}_{l,m}$, and all three determinations of
$\widetilde{\overline{V}}$ from $\mathcal{A}'$, $\mathcal{B}'$, and $\mathcal{C}'$ coincide. -/
theorem oddCube_cac_consistency {K : Type*} [Field K]
    (α β : ℤ → K) (γ δ : K) (U V : ℤ → ℤ → K) (l m : ℤ)
    (hα : α l ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hU00 : U l m ≠ 0) (hU10 : U (l + 1) m ≠ 0)
    (hU01 : U l (m + 1) ≠ 0) (hV00 : V l m ≠ 0)
    (hC : U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1)) ≠ 0)
    (hA : U l (m + 1) / (γ ^ 4 * U (l + 1) m) + α l * β m / γ ≠ 0) :
    (∃! x : K × K × K × K,
      (oddCube α β γ δ (cubeUpdateU U l m x.2.2.1)
        (cubeUpdateV V l m x.1 x.2.1 x.2.2.2) l m).Holds) ∧
    (oddCubeV11FromAA α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m =
      oddCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m ∧
     oddCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m =
      oddCubeV11FromCC α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m) := by
  have hdet := oddCube_v11_determinations α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
    l m hα hγ hδ hU00 hU10 hU01 hV00 hC hA
  refine ⟨?_, hdet⟩
  let v10 := oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m
  let v01 := oddCubeV01 β γ δ (U l m) (U l (m + 1)) (V l m) l m
  let u11 := oddCubeU11 α β γ (U l m) (U (l + 1) m) (U l (m + 1)) l m
  let v11 := oddCubeV11FromAA α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m
  have hgd : γ * δ ≠ 0 := mul_ne_zero hγ hδ
  let E : K := (γ * δ) ^ (l - 2 * m - 1)
  have hE : E ≠ 0 := zpow_ne_zero _ hgd
  have hE1 : (γ * δ) ^ (l - 2 * m - 1) = E := rfl
  have hv10 : v10 ≠ 0 := mul_ne_zero (mul_ne_zero hU00 (div_ne_zero hδ hγ)) hC
  have hu11 : u11 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hU00) hA
  refine ⟨(v10, v01, u11, v11), ?_, ?_⟩
  · dsimp only; rw [oddCube_holds_iff]
    simp only [cubeUpdateU_00, cubeUpdateU_10, cubeUpdateU_01, cubeUpdateU_11,
      cubeUpdateV_00, cubeUpdateV_10, cubeUpdateV_01, cubeUpdateV_11]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [u11, oddCubeU11]; field_simp; ring
    · dsimp only [v11, oddCubeV11FromAA]
      have hv10' : oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m ≠ 0 := hv10
      change -(V l m) * (v01 / (δ ^ 4 * oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m) +
          α l * β m / δ) / V l m +
        v01 / (δ ^ 4 * oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m) + α l * β m / δ = 0
      field_simp; ring
    · dsimp only [v01, oddCubeV01]; rw [hE1]; field_simp; ring
    · have hv11B : v11 = oddCubeV11FromBB α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
          l m := hdet.1
      rw [hv11B]; dsimp only [oddCubeV11FromBB]
      have hv10' : oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m ≠ 0 := hv10
      change u11 / oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m =
        U (l + 1) m * (u11 / oddCubeV10 α γ δ (U l m) (U (l + 1) m) (V l m) l m) / U (l + 1) m
      field_simp
    · dsimp only [v10, oddCubeV10]
      set S := U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1))
      have hS : S ≠ 0 := hC
      field_simp
    · have hv11C : v11 = oddCubeV11FromCC α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m)
          l m := hdet.1.trans hdet.2
      have hid := oddCube_cc_denom_eq α β γ δ (U l m) (U (l + 1) m) (U l (m + 1)) (V l m) l m
        hα hγ hδ hU00 hU10 hV00 hC hA
      have hden : v01 / u11 - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2)) ≠ 0 := by
        rw [hid]
        exact mul_ne_zero (div_ne_zero (pow_ne_zero 3 hδ) (pow_ne_zero 3 hγ))
          (div_ne_zero hU01 (mul_ne_zero hU10 (div_ne_zero hu11 hv10)))
      rw [hv11C, oddCubeV11FromCC]
      set D := (γ ^ 3 / δ ^ 3) *
        (v01 / u11 - δ ^ 3 * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 2)))
      have hD : D ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero 3 hγ) (pow_ne_zero 3 hδ)) hden
      change U l (m + 1) / (U l (m + 1) / D) = D
      field_simp
  · rintro ⟨v10', v01', u11', v11'⟩ hCube
    dsimp only at hCube; rw [oddCube_holds_iff] at hCube
    simp only [cubeUpdateU_00, cubeUpdateU_10, cubeUpdateU_01, cubeUpdateU_11,
      cubeUpdateV_00, cubeUpdateV_10, cubeUpdateV_01, cubeUpdateV_11] at hCube
    obtain ⟨hAeq, hAA, hB, _, hCeq, _⟩ := hCube
    have hu11' : u11' = u11 := by
      have h1 : u11' / U l m = -(U l (m + 1) / (γ ^ 4 * U (l + 1) m) + α l * β m / γ) := by
        linear_combination hAeq
      rw [← div_mul_cancel₀ u11' hU00, h1]; dsimp only [u11, oddCubeU11]; ring
    have hv01' : v01' = v01 := by
      have h1 : v01' / U l m = (δ ^ 4 / γ ^ 4) * (U l (m + 1) / V l m) -
          β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1) := by
        have hB' : (δ ^ 4 / γ ^ 4) * (U l (m + 1) / V l m) =
            v01' / U l m + β m * δ ^ 4 * (γ - δ) / (γ * δ) ^ (l - 2 * m - 1) := by
          rw [hB, ← mul_assoc, div_mul_div_cancel₀ (pow_ne_zero 4 hγ),
            div_self (pow_ne_zero 4 hδ), one_mul]
        linear_combination -hB'
      rw [← div_mul_cancel₀ v01' hU00, h1]; dsimp only [v01, oddCubeV01]; ring
    have hv10' : v10' = v10 := by
      set S := U (l + 1) m / V l m + γ * (γ - δ) / (α l * (γ * δ) ^ (l - 2 * m - 1))
      have hS : S ≠ 0 := hC
      set D := (γ / δ) * S⁻¹
      have hD : D ≠ 0 := mul_ne_zero (div_ne_zero hγ hδ) (inv_ne_zero hS)
      have hv10nz : v10' ≠ 0 := fun hz ↦ by rw [hz, div_zero] at hCeq; exact hD hCeq.symm
      rw [← mul_div_cancel_left₀ v10' hD, ← (div_eq_iff hv10nz).mp hCeq]
      change U l m / D = U l m * (δ / γ) * S; simp only [D]; field_simp
    have hv11' : v11' = v11 := by
      have h1 : v11' / V l m = -(v01' / (δ ^ 4 * v10') + α l * β m / δ) := by linear_combination hAA
      rw [← div_mul_cancel₀ v11' hV00, h1, hv01', hv10']; dsimp only [v11, oddCubeV11FromAA]; ring
    rw [hv10', hv01', hu11', hv11']

end ConsistencyAroundCube

section NondegenerateCubeWitnesses

/-- Concrete non-degenerate rational witness for the even cube $C^{(e)}_{0,0}$ with
$\gamma = 2 \neq 1 = \delta$, $\alpha_0 = \beta_0 = 1$, all eight vertices nonzero, and both
`(evenCube ...).Holds` and `evenCubeTetrahedron` satisfied. -/
theorem evenCube_rat_nondegenerate :
    ∃ (α β : ℤ → ℚ) (γ δ : ℚ) (U V : ℤ → ℤ → ℚ),
      α 0 ≠ 0 ∧ β 0 ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0 ∧ γ ≠ δ ∧
      U 0 0 ≠ 0 ∧ U 1 0 ≠ 0 ∧ U 0 1 ≠ 0 ∧ U 1 1 ≠ 0 ∧
      V 0 0 ≠ 0 ∧ V 1 0 ≠ 0 ∧ V 0 1 ≠ 0 ∧ V 1 1 ≠ 0 ∧
      (evenCube α β γ δ U V 0 0).Holds ∧
      evenCubeTetrahedron α β γ δ U V 0 0 := by
  let α : ℤ → ℚ := fun _ ↦ 1; let β : ℤ → ℚ := fun _ ↦ 1
  let U : ℤ → ℤ → ℚ := cubeUpdateU (fun _ _ ↦ 1) 0 0 (-18)
  let V : ℤ → ℤ → ℚ := cubeUpdateV (fun _ _ ↦ 2) 0 0 (1 / 8) (1 / 2) (-10)
  have hHold : (evenCube α β 2 1 U V 0 0).Holds := by
    rw [evenCube_holds_iff]; simp only [α, β, U, V, cubeUpdateU, cubeUpdateV]; norm_num
  have hTet : evenCubeTetrahedron α β 2 1 U V 0 0 :=
    evenCube_tetrahedron α β 2 1 U V 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [U]) (by simp [U, cubeUpdateU])
      (by simp [U, cubeUpdateU]) (by simp [U, cubeUpdateU])
      (by simp [V]) (by simp [V, cubeUpdateV])
      (by simp [V, cubeUpdateV]) (by simp [V, cubeUpdateV]) hHold
  refine ⟨α, β, 2, 1, U, V, ?_⟩; simp only [α, β, U, V, cubeUpdateU, cubeUpdateV]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hHold, hTet⟩

/-- Concrete non-degenerate rational witness for the odd cube $C^{(o)}_{1,0}$ with
$\gamma = 2 \neq 1 = \delta$, $\alpha_1 = \beta_0 = 1$, all eight vertices nonzero, and both
`(oddCube ...).Holds` and `oddCubeTetrahedron` satisfied. -/
theorem oddCube_rat_nondegenerate :
    ∃ (α β : ℤ → ℚ) (γ δ : ℚ) (U V : ℤ → ℤ → ℚ),
      α 1 ≠ 0 ∧ β 0 ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0 ∧ γ ≠ δ ∧
      U 1 0 ≠ 0 ∧ U 2 0 ≠ 0 ∧ U 1 1 ≠ 0 ∧ U 2 1 ≠ 0 ∧
      V 1 0 ≠ 0 ∧ V 2 0 ≠ 0 ∧ V 1 1 ≠ 0 ∧ V 2 1 ≠ 0 ∧
      (oddCube α β γ δ U V 1 0).Holds ∧
      oddCubeTetrahedron α β γ δ U V 1 0 := by
  let α : ℤ → ℚ := fun _ ↦ 1; let β : ℤ → ℚ := fun _ ↦ 1
  let U : ℤ → ℤ → ℚ := cubeUpdateU (fun _ _ ↦ 1) 1 0 (-9 / 16)
  let V : ℤ → ℤ → ℚ := cubeUpdateV (fun _ _ ↦ 1) 1 0 (3 / 2) (-15 / 16) (-3 / 8)
  have hHold : (oddCube α β 2 1 U V 1 0).Holds := by
    rw [oddCube_holds_iff]; simp only [α, β, U, V, cubeUpdateU, cubeUpdateV]; norm_num
  have hTet : oddCubeTetrahedron α β 2 1 U V 1 0 :=
    oddCube_tetrahedron α β 2 1 U V 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [U]) (by simp [U, cubeUpdateU])
      (by simp [U, cubeUpdateU]) (by simp [U, cubeUpdateU])
      (by simp [V]) (by simp [V, cubeUpdateV])
      (by simp [V, cubeUpdateV]) (by simp [V, cubeUpdateV]) hHold
  refine ⟨α, β, 2, 1, U, V, ?_⟩; simp only [α, β, U, V, cubeUpdateU, cubeUpdateV]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hHold, hTet⟩

end NondegenerateCubeWitnesses

end Papers.arxiv_2312_16431
