module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Schlüter, Henning Müller, Sikang Yan, Erik Faust, Ralf Müller, "A Lattice Boltzmann
Method for Elastic Solids Under Plane Strain Deformation", arXiv:2301.00228 (v1),
https://arxiv.org/abs/2301.00228v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_00228.CoupledScheme
public import Papers.arxiv_2301_00228.WaveWitnesses

/-!
# Finite-Difference Lattices and Plane-Strain Benchmark Instantiations

Second-order finite-difference operators on $\mathbb{Z}^2$ and bounded $(M+3) \times (N+3)$
rectangular lattices, discrete Hooke stress, D2Q5 upwind neighbor lookup, benchmark tensile/shear
loading profiles, circular-hole benchmark geometry, and concrete end-to-end parameter and
$5 \times 5$ solver instantiations for Section 3.2 and Section 4 of Schlüter, Müller, Yan, Faust,
and Müller (`arXiv:2301.00228v1`).

## Main declarations

- `Papers.arxiv_2301_00228.centralDiffX`, `Papers.arxiv_2301_00228.centralDiffY`,
  `Papers.arxiv_2301_00228.centralFdDiv`, `Papers.arxiv_2301_00228.centralFdCurl`,
  `Papers.arxiv_2301_00228.centralFdGrad`, `Papers.arxiv_2301_00228.centralFdRotGrad`,
  `Papers.arxiv_2301_00228.centralDiffX_quadratic_exact`,
  `Papers.arxiv_2301_00228.centralFdCurl_centralFdGrad_eq_zero`,
  `Papers.arxiv_2301_00228.centralFdDiv_centralFdRotGrad_eq_zero`:
  second-order central finite-difference operators on $\mathbb{Z}^2$, quadratic exactness, and
  discrete vector-calculus identities $\nabla_h \times (\nabla_h f) = 0$ and
  $\nabla_h \cdot (\nabla_h^\perp \psi) = 0$.
- `Papers.arxiv_2301_00228.rectDiff1D`, `Papers.arxiv_2301_00228.rectDiff1D_quadratic_exact`,
  `Papers.arxiv_2301_00228.rectDiffX`, `Papers.arxiv_2301_00228.rectDiffY`,
  `Papers.arxiv_2301_00228.rectFdDiv`, `Papers.arxiv_2301_00228.rectFdCurl`,
  `Papers.arxiv_2301_00228.rectFdGrad`, `Papers.arxiv_2301_00228.rectFdRotGrad`,
  `Papers.arxiv_2301_00228.rectFdStrain`, `Papers.arxiv_2301_00228.rectFdCauchyStress`,
  `Papers.arxiv_2301_00228.rectIsBoundary`, `Papers.arxiv_2301_00228.rectUpwindNode`,
  `Papers.arxiv_2301_00228.rectUpwindNode_isSome_of_interior`,
  `Papers.arxiv_2301_00228.rectElasticLattice`:
  second-order one-sided/central finite-difference operators, discrete Hooke stress, D2Q5 upwind
  streaming links, and bounded $(M+3) \times (N+3)$ rectangular lattices.
- `Papers.arxiv_2301_00228.tensionLoadProfile`, `Papers.arxiv_2301_00228.shearLoadProfile`,
  `Papers.arxiv_2301_00228.rectShearBoundaryAcc`,
  `Papers.arxiv_2301_00228.rectShearBenchmarkLattice`,
  `Papers.arxiv_2301_00228.rectShearBenchmarkLattice_bottom_dirichlet`,
  `Papers.arxiv_2301_00228.rectShearBenchmarkLattice_topEdge_neumann`,
  `Papers.arxiv_2301_00228.rectShearBenchmarkLattice_topLeftCorner_neumann`,
  `Papers.arxiv_2301_00228.rectShearBenchmarkLattice_cell_closure`,
  `Papers.arxiv_2301_00228.plateWithHole_pointQ_valid`,
  `Papers.arxiv_2301_00228.benchSquareParams_instantiation`,
  `Papers.arxiv_2301_00228.coupledAlgorithmStep_concrete_witness`:
  Section 4 tensile/shear traction profiles, circular-hole probe geometry, continuum/discrete
  parameter instantiation, and concrete $5 \times 5$ rectangular shear-benchmark verification.

## Source correspondence

Corresponds to `templateArxiv.tex` (`arXiv:2301.00228v1`),
Sections 3.2 and 4 (`templateArxiv.tex:360-364, 404-405, 518-598`):
- Second-order finite-difference stencils and discrete Hooke stress
  (`templateArxiv.tex:360-364, 404-405`):
  `centralDiffX`, `centralDiffY`, `centralFdDiv`, `centralFdCurl`, `centralFdGrad`,
  `centralFdRotGrad`, `rectDiff1D`, `rectDiff1D_quadratic_exact`, `rectFdDiv`, `rectFdCurl`,
  `rectFdGrad`, `rectFdRotGrad`, `rectFdStrain`, `rectFdCauchyStress`, `rectElasticLattice`.
- Section 4 benchmark regimes (`templateArxiv.tex:518-598`): `tensionLoadProfile`,
  `shearLoadProfile`, `rectShearBenchmarkLattice`, `plateWithHole_pointQ_valid`,
  `benchSquareParams_instantiation`, `coupledAlgorithmStep_concrete_witness`.

## Formalization notes

All proofs in this module rely only on standard Lean axioms. For collegial notes on source
conventions and minor typographical discrepancies, see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_00228

open Elasticity InnerProductSpace Matrix

/-! ### 1. Canonical Second-Order Finite Differences and Bounded Rectangular Lattices -/

section FiniteDifferenceLattices

/-- Second-order central difference in the $x$-direction on $\mathbb{Z}^2$:
$(D_x f)(i, j) = \frac{f(i + 1, j) - f(i - 1, j)}{2 \Delta h}$. -/
noncomputable def centralDiffX (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  (f (x.1 + 1, x.2) - f (x.1 - 1, x.2)) / (2 * dh)

/-- Definitional unfolding of `centralDiffX`. -/
theorem centralDiffX_def (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralDiffX dh f x = (f (x.1 + 1, x.2) - f (x.1 - 1, x.2)) / (2 * dh) := by
  rfl

/-- Second-order central difference in the $y$-direction on $\mathbb{Z}^2$:
$(D_y f)(i, j) = \frac{f(i, j + 1) - f(i, j - 1)}{2 \Delta h}$. -/
noncomputable def centralDiffY (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ :=
  (f (x.1, x.2 + 1) - f (x.1, x.2 - 1)) / (2 * dh)

/-- Definitional unfolding of `centralDiffY`. -/
theorem centralDiffY_def (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralDiffY dh f x = (f (x.1, x.2 + 1) - f (x.1, x.2 - 1)) / (2 * dh) := by
  rfl

/-- Second-order central discrete divergence on $\mathbb{Z}^2$:
$\nabla_h \cdot \mathbf{u} = D_x u_0 + D_y u_1$. -/
noncomputable def centralFdDiv (dh : ℝ) (u : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (x : ℤ × ℤ) : ℝ :=
  centralDiffX dh (fun y ↦ u y 0) x + centralDiffY dh (fun y ↦ u y 1) x

/-- Definitional unfolding of `centralFdDiv`. -/
theorem centralFdDiv_def (dh : ℝ) (u : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (x : ℤ × ℤ) :
    centralFdDiv dh u x =
      centralDiffX dh (fun y ↦ u y 0) x + centralDiffY dh (fun y ↦ u y 1) x := by
  rfl

/-- Second-order central discrete scalar curl on $\mathbb{Z}^2$:
$(\nabla_h \times \mathbf{u})_z = D_x u_1 - D_y u_0$. -/
noncomputable def centralFdCurl (dh : ℝ) (u : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (x : ℤ × ℤ) : ℝ :=
  centralDiffX dh (fun y ↦ u y 1) x - centralDiffY dh (fun y ↦ u y 0) x

/-- Definitional unfolding of `centralFdCurl`. -/
theorem centralFdCurl_def (dh : ℝ) (u : ℤ × ℤ → EuclideanSpace ℝ (Fin 2)) (x : ℤ × ℤ) :
    centralFdCurl dh u x =
      centralDiffX dh (fun y ↦ u y 1) x - centralDiffY dh (fun y ↦ u y 0) x := by
  rfl

/-- Second-order central discrete gradient on $\mathbb{Z}^2$:
$\nabla_h f = (D_x f, D_y f)$. -/
noncomputable def centralFdGrad (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (centralDiffX dh f x) (centralDiffY dh f x)

/-- Definitional unfolding of `centralFdGrad`. -/
theorem centralFdGrad_def (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralFdGrad dh f x = planarRealVecMk (centralDiffX dh f x) (centralDiffY dh f x) := by
  rfl

/-- Second-order central discrete rotated gradient on $\mathbb{Z}^2$:
$\nabla_h^\perp \psi = (D_y \psi, -D_x \psi)$. -/
noncomputable def centralFdRotGrad (dh : ℝ) (psi : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (centralDiffY dh psi x) (-centralDiffX dh psi x)

/-- Definitional unfolding of `centralFdRotGrad`. -/
theorem centralFdRotGrad_def (dh : ℝ) (psi : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralFdRotGrad dh psi x =
      planarRealVecMk (centralDiffY dh psi x) (-centralDiffX dh psi x) := by
  rfl

/-- Second-order exactness of `centralDiffX` on quadratic polynomials in the $x$-coordinate for
$\Delta h \ne 0$. -/
theorem centralDiffX_quadratic_exact {dh : ℝ} (hdh : dh ≠ 0) (c₀ c₁ c₂ : ℝ) (x : ℤ × ℤ) :
    centralDiffX dh (fun y ↦ c₀ + c₁ * ((y.1 : ℝ) * dh) + c₂ * ((y.1 : ℝ) * dh) ^ 2) x =
      c₁ + 2 * c₂ * ((x.1 : ℝ) * dh) := by
  rw [centralDiffX_def]
  push_cast
  field_simp [hdh]
  ring

/-- Exact discrete curl-of-gradient vanishing $\nabla_h \times (\nabla_h f) = 0$ on
$\mathbb{Z}^2$. -/
theorem centralFdCurl_centralFdGrad_eq_zero (dh : ℝ) (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralFdCurl dh (centralFdGrad dh f) x = 0 := by
  simp only [centralFdCurl_def, centralFdGrad_def, planarRealVecMk_zero_apply,
    planarRealVecMk_one_apply, centralDiffX_def, centralDiffY_def]
  ring

/-- Exact discrete divergence-of-rotated-gradient vanishing
$\nabla_h \cdot (\nabla_h^\perp \psi) = 0$ on $\mathbb{Z}^2$. -/
theorem centralFdDiv_centralFdRotGrad_eq_zero (dh : ℝ) (psi : ℤ × ℤ → ℝ) (x : ℤ × ℤ) :
    centralFdDiv dh (centralFdRotGrad dh psi) x = 0 := by
  simp only [centralFdDiv_def, centralFdRotGrad_def, planarRealVecMk_zero_apply,
    planarRealVecMk_one_apply, centralDiffX_def, centralDiffY_def]
  ring

/-- One-dimensional second-order finite-difference derivative on a bounded grid `Fin (M + 3)`,
using the 3-point forward stencil at `i = 0`, the 3-point backward stencil at `i = M + 2`, and the
central 2-point stencil at all interior indices `0 < i < M + 2`. -/
noncomputable def rectDiff1D {M : ℕ} (dh : ℝ) (f : Fin (M + 3) → ℝ) (i : Fin (M + 3)) : ℝ :=
  if h0 : i.val = 0 then
    (-3 * f ⟨0, by omega⟩ + 4 * f ⟨1, by omega⟩ - f ⟨2, by omega⟩) / (2 * dh)
  else if htop : i.val = M + 2 then
    (3 * f ⟨M + 2, by omega⟩ - 4 * f ⟨M + 1, by omega⟩ + f ⟨M, by omega⟩) / (2 * dh)
  else
    (f ⟨i.val + 1, by omega⟩ - f ⟨i.val - 1, by omega⟩) / (2 * dh)

/-- Definitional unfolding of `rectDiff1D`. -/
theorem rectDiff1D_def {M : ℕ} (dh : ℝ) (f : Fin (M + 3) → ℝ) (i : Fin (M + 3)) :
    rectDiff1D dh f i =
      if h0 : i.val = 0 then
        (-3 * f ⟨0, by omega⟩ + 4 * f ⟨1, by omega⟩ - f ⟨2, by omega⟩) / (2 * dh)
      else if htop : i.val = M + 2 then
        (3 * f ⟨M + 2, by omega⟩ - 4 * f ⟨M + 1, by omega⟩ + f ⟨M, by omega⟩) / (2 * dh)
      else
        (f ⟨i.val + 1, by omega⟩ - f ⟨i.val - 1, by omega⟩) / (2 * dh) := by
  rfl

/-- Second-order exactness of `rectDiff1D`: for $\Delta h \ne 0$, `rectDiff1D` differentiates every
quadratic polynomial $c_0 + c_1 (k \Delta h) + c_2 (k \Delta h)^2$ without error at every boundary
and interior node `i : Fin (M + 3)`. -/
theorem rectDiff1D_quadratic_exact {M : ℕ} {dh : ℝ} (hdh : dh ≠ 0) (c₀ c₁ c₂ : ℝ)
    (i : Fin (M + 3)) :
    rectDiff1D dh
        (fun k : Fin (M + 3) ↦ c₀ + c₁ * ((k.val : ℝ) * dh) + c₂ * ((k.val : ℝ) * dh) ^ 2) i =
      c₁ + 2 * c₂ * ((i.val : ℝ) * dh) := by
  rw [rectDiff1D_def]
  split_ifs with h0 htop
  · simp only [h0, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp [hdh]
    ring
  · have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    have hM2 : ((M + 2 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
    simp only [htop, hM1, hM2]
    field_simp [hdh]
    ring
  · have hi_pos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr h0
    have hsub : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
      rw [Nat.cast_sub hi_pos, Nat.cast_one]
    have hadd : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
    simp only [hsub, hadd]
    field_simp [hdh]
    ring

/-- Second-order partial difference in the $x$-direction on a bounded $(M+3) \times (N+3)$
rectangular grid. -/
noncomputable def rectDiffX {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) : ℝ :=
  rectDiff1D dh (fun i ↦ f (i, k.2)) k.1

/-- Definitional unfolding of `rectDiffX`. -/
theorem rectDiffX_def {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectDiffX dh f k = rectDiff1D dh (fun i ↦ f (i, k.2)) k.1 := by
  rfl

/-- Second-order partial difference in the $y$-direction on a bounded $(M+3) \times (N+3)$
rectangular grid. -/
noncomputable def rectDiffY {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) : ℝ :=
  rectDiff1D dh (fun j ↦ f (k.1, j)) k.2

/-- Definitional unfolding of `rectDiffY`. -/
theorem rectDiffY_def {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectDiffY dh f k = rectDiff1D dh (fun j ↦ f (k.1, j)) k.2 := by
  rfl

/-- Discrete second-order divergence on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdDiv {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) : ℝ :=
  rectDiffX dh (fun p ↦ u p 0) k + rectDiffY dh (fun p ↦ u p 1) k

/-- Definitional unfolding of `rectFdDiv`. -/
theorem rectFdDiv_def {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdDiv dh u k = rectDiffX dh (fun p ↦ u p 0) k + rectDiffY dh (fun p ↦ u p 1) k := by
  rfl

/-- Discrete second-order scalar curl on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdCurl {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) : ℝ :=
  rectDiffX dh (fun p ↦ u p 1) k - rectDiffY dh (fun p ↦ u p 0) k

/-- Definitional unfolding of `rectFdCurl`. -/
theorem rectFdCurl_def {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdCurl dh u k = rectDiffX dh (fun p ↦ u p 1) k - rectDiffY dh (fun p ↦ u p 0) k := by
  rfl

/-- Discrete second-order gradient on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdGrad {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (rectDiffX dh f k) (rectDiffY dh f k)

/-- Definitional unfolding of `rectFdGrad`. -/
theorem rectFdGrad_def {M N : ℕ} (dh : ℝ) (f : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdGrad dh f k = planarRealVecMk (rectDiffX dh f k) (rectDiffY dh f k) := by
  rfl

/-- Discrete second-order rotated gradient on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdRotGrad {M N : ℕ} (dh : ℝ) (psi : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk (rectDiffY dh psi k) (-rectDiffX dh psi k)

/-- Definitional unfolding of `rectFdRotGrad`. -/
theorem rectFdRotGrad_def {M N : ℕ} (dh : ℝ) (psi : Fin (M + 3) × Fin (N + 3) → ℝ)
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdRotGrad dh psi k = planarRealVecMk (rectDiffY dh psi k) (-rectDiffX dh psi k) := by
  rfl

/-- Discrete symmetric linearized $2 \times 2$ strain tensor $\varepsilon_h(\mathbf{u})$ computed
by second-order finite differences on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdStrain {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦
    (2 : ℝ)⁻¹ *
      ((if s = 0 then rectDiffX dh (fun p ↦ u p r) k else rectDiffY dh (fun p ↦ u p r) k) +
        (if r = 0 then rectDiffX dh (fun p ↦ u p s) k else rectDiffY dh (fun p ↦ u p s) k))

/-- Definitional unfolding of `rectFdStrain`. -/
theorem rectFdStrain_def {M N : ℕ} (dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdStrain dh u k =
      Matrix.of fun r s ↦
        (2 : ℝ)⁻¹ *
          ((if s = 0 then rectDiffX dh (fun p ↦ u p r) k else rectDiffY dh (fun p ↦ u p r) k) +
            (if r = 0 then rectDiffX dh (fun p ↦ u p s) k
              else rectDiffY dh (fun p ↦ u p s) k)) := by
  rfl

/-- Discrete plane-strain Hooke Cauchy stress tensor
$\sigma_h(\mathbf{u}) = \lambda \, \mathrm{tr}(\varepsilon_h(\mathbf{u})) I +
2\mu \varepsilon_h(\mathbf{u})$ on a bounded $(M+3) \times (N+3)$ rectangular grid. -/
noncomputable def rectFdCauchyStress {M N : ℕ} (lam mu dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let eps := rectFdStrain dh u k
  (lam * eps.trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • eps

/-- Definitional unfolding of `rectFdCauchyStress`. -/
theorem rectFdCauchyStress_def {M N : ℕ} (lam mu dh : ℝ)
    (u : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    (k : Fin (M + 3) × Fin (N + 3)) :
    rectFdCauchyStress lam mu dh u k =
      (lam * (rectFdStrain dh u k).trace) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (2 * mu) • rectFdStrain dh u k := by
  rfl

/-- Boundary indicator for a bounded $(M+3) \times (N+3)$ rectangular grid: `true` iff the node
lies on one of the four outer edges `i = 0`, `i = M + 2`, `j = 0`, or `j = N + 2`. -/
def rectIsBoundary {M N : ℕ} (k : Fin (M + 3) × Fin (N + 3)) : Bool :=
  decide (k.1.val = 0 ∨ k.1.val = M + 2 ∨ k.2.val = 0 ∨ k.2.val = N + 2)

/-- Definitional unfolding of `rectIsBoundary`. -/
theorem rectIsBoundary_def {M N : ℕ} (k : Fin (M + 3) × Fin (N + 3)) :
    rectIsBoundary k =
      decide (k.1.val = 0 ∨ k.1.val = M + 2 ∨ k.2.val = 0 ∨ k.2.val = N + 2) := by
  rfl

/-- Genuine D2Q5 upwind predecessor lookup `(i - e_{α,x}, j - e_{α,y})` on `Fin (M + 3) ×
Fin (N + 3)`, returning `some src` whenever the shifted integer coordinates lie inside the grid. -/
def rectUpwindNode {M N : ℕ} (k : Fin (M + 3) × Fin (N + 3)) (α : D2Q5Dir) :
    Option (Fin (M + 3) × Fin (N + 3)) :=
  let ix : ℤ := (k.1.val : ℤ) - (d2q5Shift α).1
  let iy : ℤ := (k.2.val : ℤ) - (d2q5Shift α).2
  if h : 0 ≤ ix ∧ ix < (M + 3 : ℤ) ∧ 0 ≤ iy ∧ iy < (N + 3 : ℤ) then
    some (⟨ix.toNat, by omega⟩, ⟨iy.toNat, by omega⟩)
  else
    none

/-- Definitional unfolding of `rectUpwindNode`. -/
theorem rectUpwindNode_def {M N : ℕ} (k : Fin (M + 3) × Fin (N + 3)) (α : D2Q5Dir) :
    rectUpwindNode k α =
      let ix : ℤ := (k.1.val : ℤ) - (d2q5Shift α).1
      let iy : ℤ := (k.2.val : ℤ) - (d2q5Shift α).2
      if h : 0 ≤ ix ∧ ix < (M + 3 : ℤ) ∧ 0 ≤ iy ∧ iy < (N + 3 : ℤ) then
        some (⟨ix.toNat, by omega⟩, ⟨iy.toNat, by omega⟩)
      else
        none := by
  rfl

/-- At every interior node (`rectIsBoundary k = false`), the upwind D2Q5 neighbor exists inside
`Fin (M + 3) × Fin (N + 3)` for all five lattice directions `α`. -/
theorem rectUpwindNode_isSome_of_interior {M N : ℕ} {k : Fin (M + 3) × Fin (N + 3)}
    (hk : rectIsBoundary k = false) (α : D2Q5Dir) :
    (rectUpwindNode k α).isSome = true := by
  have hb : ¬ (k.1.val = 0 ∨ k.1.val = M + 2 ∨ k.2.val = 0 ∨ k.2.val = N + 2) :=
    of_decide_eq_false hk
  have hx0 : 1 ≤ k.1.val := by omega
  have hx1 : k.1.val ≤ M + 1 := by omega
  have hy0 : 1 ≤ k.2.val := by omega
  have hy1 : k.2.val ≤ N + 1 := by omega
  have hsx : -1 ≤ (d2q5Shift α).1 ∧ (d2q5Shift α).1 ≤ 1 := by
    fin_cases α <;> exact ⟨by decide, by decide⟩
  have hsy : -1 ≤ (d2q5Shift α).2 ∧ (d2q5Shift α).2 ≤ 1 := by
    fin_cases α <;> exact ⟨by decide, by decide⟩
  rw [rectUpwindNode_def]
  dsimp only []
  split_ifs with h
  · rfl
  · omega

/-- Bounded $(M+3) \times (N+3)$ rectangular `DiscreteElasticLattice` equipped with second-order
finite-difference divergence, curl, gradient, and rotated gradient operators and a prescribed
boundary acceleration law `bAcc`. -/
noncomputable def rectElasticLattice (M N : ℕ) (dh : ℝ)
    (bAcc : Fin (M + 3) × Fin (N + 3) →
      (Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) →
      (Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    DiscreteElasticLattice (Fin (M + 3) × Fin (N + 3)) where
  coord k := ((k.1.val : ℤ), (k.2.val : ℤ))
  isBoundary := rectIsBoundary
  fdDiv := rectFdDiv dh
  fdCurl := rectFdCurl dh
  fdGrad := rectFdGrad dh
  fdRotGrad := rectFdRotGrad dh
  boundaryAcc := bAcc

/-- Definitional unfolding of `rectElasticLattice`. -/
theorem rectElasticLattice_def (M N : ℕ) (dh : ℝ)
    (bAcc : Fin (M + 3) × Fin (N + 3) →
      (Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) →
      (Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)) :
    rectElasticLattice M N dh bAcc =
      { coord := fun k ↦ ((k.1.val : ℤ), (k.2.val : ℤ))
        isBoundary := rectIsBoundary
        fdDiv := rectFdDiv dh
        fdCurl := rectFdCurl dh
        fdGrad := rectFdGrad dh
        fdRotGrad := rectFdRotGrad dh
        boundaryAcc := bAcc } := by
  rfl

end FiniteDifferenceLattices

/-! ### 2. Benchmark Traction Profiles, Hole Geometry, and Concrete $5 \times 5$ Verification -/

section BenchmarkInstantiation

/-- Time-dependent tensile stress ramp $\sigma_0(t)$: zero for $t \le 0$, increasing linearly to
$0.005 \mu$ at $t = L / c_s$, and held constant at $0.005 \mu$ for $t > L / c_s$. -/
noncomputable def tensionLoadProfile (mu len cShear t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ len / cShear then (0.005 * mu * cShear / len) * t else 0.005 * mu

/-- Definitional unfolding of `tensionLoadProfile`. -/
theorem tensionLoadProfile_def (mu len cShear t : ℝ) :
    tensionLoadProfile mu len cShear t =
      if t ≤ 0 then 0
      else if t ≤ len / cShear then (0.005 * mu * cShear / len) * t else 0.005 * mu := by
  rfl

/-- For $t \le 0$, `tensionLoadProfile` vanishes. -/
theorem tensionLoadProfile_of_nonpos (mu len cShear : ℝ) {t : ℝ} (ht : t ≤ 0) :
    tensionLoadProfile mu len cShear t = 0 := by
  rw [tensionLoadProfile_def]
  simp [ht]

/-- At the ramp completion time $t = L / c_s$ (with $0 < L$ and $0 < c_s$), `tensionLoadProfile`
reaches $0.005 \mu$. -/
theorem tensionLoadProfile_at_ramp_end (mu : ℝ) {len cShear : ℝ}
    (hlen : 0 < len) (hc : 0 < cShear) :
    tensionLoadProfile mu len cShear (len / cShear) = 0.005 * mu := by
  have hpos : ¬ len / cShear ≤ 0 := not_le.mpr (div_pos hlen hc)
  rw [tensionLoadProfile_def]
  simp only [hpos, ↓reduceIte, le_refl]
  field_simp [hlen.ne', hc.ne']

/-- For $t \ge L / c_s$ (with $0 < L$ and $0 < c_s$), `tensionLoadProfile` remains constant at
$0.005 \mu$. -/
theorem tensionLoadProfile_of_ge (mu : ℝ) {len cShear t : ℝ}
    (hlen : 0 < len) (hc : 0 < cShear) (ht : len / cShear ≤ t) :
    tensionLoadProfile mu len cShear t = 0.005 * mu := by
  have hpos : ¬ t ≤ 0 := not_le.mpr (lt_of_lt_of_le (div_pos hlen hc) ht)
  rw [tensionLoadProfile_def]
  simp only [hpos, ↓reduceIte]
  split_ifs with hle
  · have heq : t = len / cShear := le_antisymm hle ht
    rw [heq]
    field_simp [hlen.ne', hc.ne']
  · rfl

/-- Time-dependent linear shear traction profile $\sigma_0(t) = 0.005 t \mu c_s / L$. -/
noncomputable def shearLoadProfile (mu len cShear t : ℝ) : ℝ :=
  0.005 * t * mu * cShear / len

/-- Definitional unfolding of `shearLoadProfile`. -/
theorem shearLoadProfile_def (mu len cShear t : ℝ) :
    shearLoadProfile mu len cShear t = 0.005 * t * mu * cShear / len := by
  rfl

/-- At $t = 0$, `shearLoadProfile` vanishes. -/
@[simp]
theorem shearLoadProfile_zero (mu len cShear : ℝ) :
    shearLoadProfile mu len cShear 0 = 0 := by
  rw [shearLoadProfile_def]
  ring

/-- At $t = L / c_s$ (with $0 < L$ and $0 < c_s$), `shearLoadProfile` equals $0.005 \mu$. -/
theorem shearLoadProfile_at_ramp_end (mu : ℝ) {len cShear : ℝ}
    (hlen : 0 < len) (hc : 0 < cShear) :
    shearLoadProfile mu len cShear (len / cShear) = 0.005 * mu := by
  rw [shearLoadProfile_def]
  field_simp [hlen.ne', hc.ne']

/-- Boundary acceleration operator for the $(M+3) \times (N+3)$ rectangular shear-benchmark
lattice at physical time `t`: enforces homogeneous Dirichlet clamping ($\mathbf{u}^* = 0$) via
`dirichletBoundaryAcc` on the bottom edge `j = 0`, and applies the finite-volume
`neumannBoundaryAcc` cell balance (Section 3.1, Eq. (29), `templateArxiv.tex:310-313, 345-363`;
Section 4.2, `templateArxiv.tex:541-566`) on every non-bottom boundary node using the exact
intersection of the centered $\Delta h \times \Delta h$ cell with
$[0, (M+2)\Delta h] \times [0, (N+2)\Delta h]$:
- flat top/left/right edge cells have volume $\Delta h^2 / 2$ and three active internal neighbors
  (one perpendicular face of length $\Delta h$ and two lateral half-faces of length $\Delta h / 2$),
- top-left and top-right corner cells have volume $\Delta h^2 / 4$ and two orthogonal internal faces
  of length $\Delta h / 2$, and
- the top external segment of length `hx` ($\Delta h$ on flat top nodes, $\Delta h / 2$ at top
  corners) carries horizontal shear traction `shearLoadProfile mu len P.cShear t`, while lateral
  external edges are traction-free. -/
@[expose] noncomputable def rectShearBoundaryAcc (M N : ℕ) (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ) (k : Fin (M + 3) × Fin (N + 3))
    (u uDot : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if k.2.val = 0 then
    dirichletBoundaryAcc P.dt 0 (u k) (uDot k)
  else
    let hx : ℝ := if k.1.val = 0 ∨ k.1.val = M + 2 then P.dh / 2 else P.dh
    let hy : ℝ := if k.2.val = N + 2 then P.dh / 2 else P.dh
    let vCell : ℝ := hx * hy
    let hasNbr : Fin 4 → Bool :=
      ![decide (0 < k.1.val), decide (k.1.val < M + 2),
        decide (0 < k.2.val), decide (k.2.val < N + 2)]
    let neighbors : Finset (Fin 4) := Finset.univ.filter (fun d ↦ hasNbr d = true)
    let nbrNode : Fin 4 → Fin (M + 3) × Fin (N + 3) := fun d ↦
      if d = 0 then (⟨k.1.val - 1, by omega⟩, k.2)
      else if d = 1 then
        if _ : k.1.val < M + 2 then (⟨k.1.val + 1, by omega⟩, k.2) else k
      else if d = 2 then (k.1, ⟨k.2.val - 1, by omega⟩)
      else
        if _ : k.2.val < N + 2 then (k.1, ⟨k.2.val + 1, by omega⟩) else k
    let sigmaK := rectFdCauchyStress lam mu P.dh u k
    let sigmaNbr : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun d ↦ rectFdCauchyStress lam mu P.dh u (nbrNode d)
    let segLen : Fin 4 → ℝ := ![hy, hy, hx, hx]
    let nIn : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![-planarBasis 0, planarBasis 0, -planarBasis 1, planarBasis 1]
    let extTraction : EuclideanSpace ℝ (Fin 2) :=
      if k.2.val = N + 2 then
        (hx * shearLoadProfile mu len P.cShear t) • planarBasis 0
      else 0
    neumannBoundaryAcc neighbors rho vCell sigmaK sigmaNbr segLen nIn extTraction

/-- Concrete $(M+3) \times (N+3)$ rectangular shear-benchmark lattice at physical time `t`
with bottom Dirichlet clamping (`j = 0`) and multi-neighbor finite-volume Neumann cells on all
remaining boundary nodes (`rectShearBoundaryAcc`). -/
noncomputable def rectShearBenchmarkLattice (M N : ℕ) (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ) :
    DiscreteElasticLattice (Fin (M + 3) × Fin (N + 3)) :=
  rectElasticLattice M N P.dh (rectShearBoundaryAcc M N lam mu rho len P t)

/-- Definitional unfolding of `rectShearBenchmarkLattice`. -/
theorem rectShearBenchmarkLattice_def (M N : ℕ) (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ) :
    rectShearBenchmarkLattice M N lam mu rho len P t =
      rectElasticLattice M N P.dh (rectShearBoundaryAcc M N lam mu rho len P t) := by rfl

/-- Bottom-edge homogeneous Dirichlet acceleration in `rectShearBenchmarkLattice`: whenever
`k.2.val = 0`, `boundaryAcc` reduces to `dirichletBoundaryAcc P.dt 0 (u k) (uDot k)`. -/
theorem rectShearBenchmarkLattice_bottom_dirichlet {M N : ℕ} (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ)
    (u uDot : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    {k : Fin (M + 3) × Fin (N + 3)} (hk : k.2.val = 0) :
    (rectShearBenchmarkLattice M N lam mu rho len P t).boundaryAcc k u uDot =
      dirichletBoundaryAcc P.dt 0 (u k) (uDot k) := by
  have hdef := rectShearBenchmarkLattice_def M N lam mu rho len P t
  rw [hdef, rectElasticLattice_def]
  dsimp only []
  rw [rectShearBoundaryAcc]
  simp only [hk, ↓reduceIte]

/-- Top flat-edge Neumann cell balance in `rectShearBenchmarkLattice`: for `0 < k.1.val`,
`k.1.val < M + 2`, and `k.2.val = N + 2`, `boundaryAcc` evaluates `neumannBoundaryAcc` on the
half-cell of volume `P.dh ^ 2 / 2` with all three internal neighbors (left, right, and bottom) of
lengths `P.dh / 2`, `P.dh / 2`, and `P.dh`. -/
theorem rectShearBenchmarkLattice_topEdge_neumann {M N : ℕ} (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ)
    (u uDot : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2))
    {k : Fin (M + 3) × Fin (N + 3)}
    (hkx0 : 0 < k.1.val) (hkx1 : k.1.val < M + 2) (hky : k.2.val = N + 2) :
    (rectShearBenchmarkLattice M N lam mu rho len P t).boundaryAcc k u uDot =
      let sigmaK := rectFdCauchyStress lam mu P.dh u k
      let nbrs : Fin 3 → Fin (M + 3) × Fin (N + 3) :=
        ![(⟨k.1.val - 1, by omega⟩, k.2),
          (⟨k.1.val + 1, by omega⟩, k.2),
          (k.1, ⟨k.2.val - 1, by omega⟩)]
      let segLen : Fin 3 → ℝ := ![P.dh / 2, P.dh / 2, P.dh]
      let nIn : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
        ![-planarBasis 0, planarBasis 0, -planarBasis 1]
      let extTraction : EuclideanSpace ℝ (Fin 2) :=
        (P.dh * shearLoadProfile mu len P.cShear t) • planarBasis 0
      neumannBoundaryAcc Finset.univ rho (P.dh ^ 2 / 2) sigmaK
        (fun r ↦ rectFdCauchyStress lam mu P.dh u (nbrs r)) segLen nIn extTraction := by
  have hkx_not : ¬ (k.1.val = 0 ∨ k.1.val = M + 2) := by omega
  have hN0 : N + 2 ≠ 0 := by omega
  have hNpos : 0 < N + 2 := by omega
  have hNlt : ¬ (N + 2 < N + 2) := by omega
  rw [rectShearBenchmarkLattice_def, rectElasticLattice_def]
  dsimp only []
  rw [rectShearBoundaryAcc]
  simp only [hkx_not, hky, hN0, hNpos, hNlt, ↓reduceIte, hkx0, hkx1, decide_true, decide_false]
  have hfilt : (Finset.univ.filter fun d : Fin 4 ↦
      (![true, true, true, false] : Fin 4 → Bool) d = true) = ({0, 1, 2} : Finset (Fin 4)) := by
    decide
  have hv : P.dh * (P.dh / 2) = P.dh ^ 2 / 2 := by ring
  rw [hfilt, hv]
  simp only [neumannBoundaryAcc_def, Fin.sum_univ_three]
  congr 2
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp [add_assoc]

/-- Top-left corner Neumann quarter-cell balance in `rectShearBenchmarkLattice`: at `(0, N + 2)`,
`boundaryAcc` evaluates `neumannBoundaryAcc` on the quarter-cell of volume `P.dh ^ 2 / 4` with
two orthogonal internal faces of length `P.dh / 2` (right and bottom) and half-width top shear
traction `((P.dh / 2) * shearLoadProfile ...) • e_0`. -/
theorem rectShearBenchmarkLattice_topLeftCorner_neumann (M N : ℕ) (lam mu rho len : ℝ)
    (P : PlaneStrainLBMParams) (t : ℝ)
    (u uDot : Fin (M + 3) × Fin (N + 3) → EuclideanSpace ℝ (Fin 2)) :
    let k : Fin (M + 3) × Fin (N + 3) := (0, ⟨N + 2, by omega⟩)
    let sigmaK := rectFdCauchyStress lam mu P.dh u k
    let nbrs : Fin 2 → Fin (M + 3) × Fin (N + 3) :=
      ![(⟨1, by omega⟩, ⟨N + 2, by omega⟩), (0, ⟨N + 1, by omega⟩)]
    let segLen : Fin 2 → ℝ := ![P.dh / 2, P.dh / 2]
    let nIn : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarBasis 0, -planarBasis 1]
    let extTraction : EuclideanSpace ℝ (Fin 2) :=
      ((P.dh / 2) * shearLoadProfile mu len P.cShear t) • planarBasis 0
    (rectShearBenchmarkLattice M N lam mu rho len P t).boundaryAcc k u uDot =
      neumannBoundaryAcc Finset.univ rho (P.dh ^ 2 / 4) sigmaK
        (fun r ↦ rectFdCauchyStress lam mu P.dh u (nbrs r)) segLen nIn extTraction := by
  intro k sigmaK nbrs segLen nIn extTraction
  have hk0 : k.1.val = 0 := rfl
  have hk1 : k.2.val = N + 2 := rfl
  have hN0 : N + 2 ≠ 0 := by omega
  have hNpos : 0 < N + 2 := by omega
  have hMpos : 0 < M + 2 := by omega
  rw [rectShearBenchmarkLattice_def, rectElasticLattice_def]
  dsimp only []
  rw [rectShearBoundaryAcc]
  simp only [hk0, hk1, hN0, hNpos, hMpos, true_or, ↓reduceIte, lt_irrefl, decide_false,
    decide_true]
  have hfilt : (Finset.univ.filter fun d : Fin 4 ↦
      (![false, true, true, false] : Fin 4 → Bool) d = true) = ({1, 2} : Finset (Fin 4)) := by
    decide
  have hv : (P.dh / 2) * (P.dh / 2) = P.dh ^ 2 / 4 := by ring
  rw [hfilt, hv]
  simp only [neumannBoundaryAcc_def, Fin.sum_univ_two]
  congr 2
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  rw [Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
  simp [k, sigmaK, nbrs, segLen, nIn]

/-- Closed-cell normal balance for `rectShearBenchmarkLattice`: at every non-bottom boundary node
(`k.2.val ≠ 0`), the sum of internal interface vectors `l_{kr} n_{kr}` plus the external boundary
face vectors vanishes identically (validating both 3-neighbor flat edges and 2-neighbor top
corners). -/
theorem rectShearBenchmarkLattice_cell_closure {M N : ℕ} (P : PlaneStrainLBMParams)
    {k : Fin (M + 3) × Fin (N + 3)} (hk2 : k.2.val ≠ 0) :
    let hx : ℝ := if k.1.val = 0 ∨ k.1.val = M + 2 then P.dh / 2 else P.dh
    let hy : ℝ := if k.2.val = N + 2 then P.dh / 2 else P.dh
    let hasNbr : Fin 4 → Bool :=
      ![decide (0 < k.1.val), decide (k.1.val < M + 2),
        decide (0 < k.2.val), decide (k.2.val < N + 2)]
    let neighbors : Finset (Fin 4) := Finset.univ.filter (fun d ↦ hasNbr d = true)
    let segLen : Fin 4 → ℝ := ![hy, hy, hx, hx]
    let nIn : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![-planarBasis 0, planarBasis 0, -planarBasis 1, planarBasis 1]
    let extTop : EuclideanSpace ℝ (Fin 2) :=
      if k.2.val = N + 2 then hx • planarBasis 1 else 0
    let extLeft : EuclideanSpace ℝ (Fin 2) :=
      if k.1.val = 0 then hy • (-planarBasis 0) else 0
    let extRight : EuclideanSpace ℝ (Fin 2) :=
      if k.1.val = M + 2 then hy • planarBasis 0 else 0
    (∑ d ∈ neighbors, segLen d • nIn d) + (extTop + extLeft + extRight) = 0 := by
  intro hx hy hasNbr neighbors segLen nIn extTop extLeft extRight
  have hsum : (∑ d ∈ neighbors, segLen d • nIn d) =
      ∑ d : Fin 4, if hasNbr d = true then segLen d • nIn d else 0 := by
    simp [neighbors, Finset.sum_filter]
  rw [hsum, Fin.sum_univ_four]
  have h0 : hasNbr 0 = decide (0 < k.1.val) := rfl
  have h1 : hasNbr 1 = decide (k.1.val < M + 2) := rfl
  have h2 : hasNbr 2 = decide (0 < k.2.val) := rfl
  have h3 : hasNbr 3 = decide (k.2.val < N + 2) := rfl
  have hky : 0 < k.2.val := Nat.pos_of_ne_zero hk2
  have hkyFin : (0 : Fin (N + 3)) < k.2 := hky
  have hne : (0 : ℕ) ≠ M + 2 := by omega
  by_cases hx0 : k.1.val = 0 <;> by_cases hxM : k.1.val = M + 2 <;>
    by_cases hyN : k.2.val = N + 2
  · omega
  · omega
  · simp [h0, h1, h2, h3, hx0, hyN, extTop, extLeft, extRight, segLen, nIn]
  · have hltM : k.1.val < M + 2 := by omega
    have hltN : k.2.val < N + 2 := by omega
    simp [h0, h1, h2, h3, hx0, hyN, hltN, hkyFin, extTop, extLeft, extRight, segLen, nIn]
  · simp [h0, h1, h2, h3, hxM, hyN, extTop, extLeft, extRight, segLen, nIn]
  · have hposX : 0 < k.1.val := by omega
    have hltN : k.2.val < N + 2 := by omega
    simp [h0, h1, h2, h3, hxM, hyN, hltN, hkyFin, extTop, extLeft, extRight, segLen, nIn]
  · have hposX : 0 < k.1.val := by omega
    have hltM : k.1.val < M + 2 := by omega
    simp [h0, h1, h2, h3, hx0, hxM, hyN, hposX, hltM, extTop, extLeft, extRight, segLen, nIn]
  · have hposX : 0 < k.1.val := by omega
    have hltM : k.1.val < M + 2 := by omega
    have hltN : k.2.val < N + 2 := by omega
    simp [h0, h1, h2, h3, hx0, hxM, hyN, hposX, hltM, hltN, hkyFin, extTop, extLeft, extRight,
      segLen, nIn]

/-- Geometric validity of probe point $Q = (-0.175 L, 0.025 L)$ for the plate-with-a-circular-hole
benchmark (square domain $[-L/2, L/2]^2$ with centered circular hole of diameter $0.266 L$, i.e.
radius $0.133 L$): for every $L > 0$, $Q$ lies strictly inside the square and strictly outside the
circular hole. -/
theorem plateWithHole_pointQ_valid {L : ℝ} (hL : 0 < L) :
    let q : EuclideanSpace ℝ (Fin 2) := planarRealVecMk (-0.175 * L) (0.025 * L)
    let rHole : ℝ := 0.266 * L / 2
    (-L / 2) < q 0 ∧ q 0 < L / 2 ∧ -L / 2 < q 1 ∧ q 1 < L / 2 ∧
      rHole ^ 2 < q 0 ^ 2 + q 1 ^ 2 ∧ rHole < ‖q‖ := by
  intro q rHole
  have hq0 : q 0 = -0.175 * L := planarRealVecMk_zero_apply _ _
  have hq1 : q 1 = 0.025 * L := planarRealVecMk_one_apply _ _
  have hsq : rHole ^ 2 < q 0 ^ 2 + q 1 ^ 2 := by
    rw [hq0, hq1]
    dsimp only [rHole]
    nlinarith [sq_pos_of_pos hL]
  have hnorm : ‖q‖ = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine ⟨by linarith, by linarith, by linarith, by linarith, hsq, ?_⟩
  rw [hnorm]
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Concrete non-degenerate intended-domain witness for the plane-strain benchmark parameter regime
($\lambda = 1$, $\mu = 1$, $\rho = 1$, $\Delta h = 1/10$, $a_{0,\phi} = 0.9999$,
$c_s / c_d = 1/\sqrt{3}$): jointly inhabits continuum strong ellipticity/coercivity, traveling P
and S plane waves, and coupled lattice Boltzmann parameters satisfying $c_d \Delta t / \Delta h \le
1$. -/
theorem benchSquareParams_instantiation :
    ∃ (lam mu rho : ℝ) (P : PlaneStrainLBMParams),
      0 < rho ∧ IsPlanarEnergyCoercive lam mu ∧
      P.cDil = pWaveSpeed lam mu rho ∧
      P.cShear = sWaveSpeed mu rho ∧
      P.cShear / P.cDil = 1 / Real.sqrt 3 ∧
      P.a0Phi = (9999 : ℝ) / 10000 ∧
      P.cDil * P.dt / P.dh ≤ 1 ∧
      (∀ x t, SatisfiesNavierCauchyAt lam mu rho
        (longitudinalWaveWitness P.cDil) x t) ∧
      (∀ x t, SatisfiesNavierCauchyAt lam mu rho
        (transverseWaveWitness P.cShear) x t) := by
  let P : PlaneStrainLBMParams :=
    { cDil := pWaveSpeed 1 1 1
      cShear := sWaveSpeed 1 1
      dh := (1 : ℝ) / 10
      aPhi := (1 : ℝ) / 40000
      cShear_pos := sWaveSpeed_pos (by norm_num) (by norm_num)
      cShear_lt_cDil := sWaveSpeed_lt_pWaveSpeed (by norm_num) ⟨by norm_num, by norm_num⟩
      dh_pos := by norm_num
      aPhi_pos := by norm_num
      aPhi_le_quarter := by norm_num }
  refine ⟨1, 1, 1, P, by norm_num, ⟨by norm_num, by norm_num⟩, rfl, rfl, ?_, ?_,
    P.cfl_dilatation_le_one, ?_, ?_⟩
  · simp only [P, sWaveSpeed_def, pWaveSpeed_def]
    norm_num
  · rw [PlaneStrainLBMParams.a0Phi_def]
    simp only [P]
    norm_num
  · intro x t
    exact longitudinalWaveWitness_satisfiesNavierCauchyAt (by norm_num) (by norm_num) x t
  · intro x t
    exact transverseWaveWitness_satisfiesNavierCauchyAt (by norm_num) (by norm_num) x t

/-- End-to-end verification on a genuine $5 \times 5$ bounded rectangular shear-benchmark lattice
(`Fin 5 × Fin 5`, `M = 2, N = 2`) with `paperBenchmarkParams`, genuine D2Q5 upwind links
`rectUpwindNode`, and non-zero initial shear-displacement state `initGridState`:
1. Node `(2, 2)` is strictly interior (`isBoundary = false`),
2. Node `(2, 1)` is a second-row interior node (`isBoundary = false`) whose D2Q5 north-streaming
   upwind predecessor `rectUpwindNode (2, 1) 2` is the bottom boundary node `some (2, 0)` with
   `isBoundary (2, 0) = true` (exercising the boundary-averaged `modifiedBGKCollision` branch),
3. Bottom Dirichlet clamping drives the updated displacement at `(2, 0)` identically to `0`,
4. An unsynchronized step (`doSync = false`) has zero consistency error on all boundary nodes, and
5. Both a single synchronized step (`doSync = true`) and a 50-step `coupledMultiStep` run with
   `syncPeriod = 50` achieve identically zero consistency error at all 25 lattice nodes. -/
theorem coupledAlgorithmStep_concrete_witness :
    let P := PlaneStrainLBMParams.paperBenchmarkParams 1 (1 / 4) (by norm_num) (by norm_num)
    let latStep : ℕ → DiscreteElasticLattice (Fin 5 × Fin 5) :=
      fun m ↦ rectShearBenchmarkLattice 2 2 1 1 1 1 P ((m : ℝ) * P.dt)
    let lat0 := latStep 0
    let u0 : Fin 5 × Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ (0.001 * (k.2.val : ℝ)) • planarBasis 0
    let st0 := initGridState lat0 P u0 (fun _ ↦ 0)
    let stUnsync := coupledAlgorithmStep lat0 P rectUpwindNode false st0
    let stSync := coupledAlgorithmStep lat0 P rectUpwindNode true st0
    let st50 := coupledMultiStep latStep P rectUpwindNode 50 50 st0
    let lat49 := latStep 49
    lat0.isBoundary (2, 2) = false ∧
      lat0.isBoundary (2, 1) = false ∧
      rectUpwindNode (M := 2) (N := 2) (2, 1) 2 = some (2, 0) ∧
      lat0.isBoundary (2, 0) = true ∧
      (∀ k, consistencyError (st0.fPsi k) (st0.fPhi k)
        (lat0.fdCurl st0.u k) (lat0.fdDiv st0.u k) = 0) ∧
      stUnsync.u (2, 0) = 0 ∧
      (∀ k, lat0.isBoundary k = true →
        consistencyError (stUnsync.fPsi k) (stUnsync.fPhi k)
          (lat0.fdCurl stUnsync.u k) (lat0.fdDiv stUnsync.u k) = 0) ∧
      (∀ k, consistencyError (stSync.fPsi k) (stSync.fPhi k)
        (lat0.fdCurl stSync.u k) (lat0.fdDiv stSync.u k) = 0) ∧
      (∀ k, consistencyError (st50.fPsi k) (st50.fPhi k)
        (lat49.fdCurl st50.u k) (lat49.fdDiv st50.u k) = 0) := by
  intro P latStep lat0 u0 st0 stUnsync stSync st50 lat49
  have h22 : lat0.isBoundary (2, 2) = false := by
    dsimp only [lat0, latStep, rectShearBenchmarkLattice, rectElasticLattice]
    decide
  have h21 : lat0.isBoundary (2, 1) = false := by
    dsimp only [lat0, latStep, rectShearBenchmarkLattice, rectElasticLattice]
    decide
  have h20 : lat0.isBoundary (2, 0) = true := by
    dsimp only [lat0, latStep, rectShearBenchmarkLattice, rectElasticLattice]
    decide
  refine ⟨h22, h21, by decide, h20, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact initGridState_consistencyError_eq_zero lat0 P u0 (fun _ ↦ 0) k
  · have hacc : computeGridAcc lat0 P st0 (2, 0) =
        dirichletBoundaryAcc P.dt 0 (st0.u (2, 0)) (st0.uDot (2, 0)) := by
      rw [computeGridAcc_def]
      simp only [h20, ↓reduceIte]
      exact rectShearBenchmarkLattice_bottom_dirichlet 1 1 1 1 P _ st0.u st0.uDot rfl
    dsimp only [stUnsync]
    rw [coupledAlgorithmStep_def]
    simp only [Bool.false_eq_true, ↓reduceIte, hacc]
    exact newmarkDispStep_dirichletBoundaryAcc P.dt_pos.ne' 0 (st0.u (2, 0)) (st0.uDot (2, 0))
  · intro k hk
    exact boundaryStep_consistencyError_eq_zero lat0 P rectUpwindNode false st0 hk
  · intro k
    exact syncStep_consistencyError_eq_zero lat0 P rectUpwindNode st0 k
  · intro k
    exact coupledMultiStep_sync_consistencyError_eq_zero latStep P rectUpwindNode
      (by norm_num) (by norm_num) (dvd_refl 50) st0 k

end BenchmarkInstantiation

end Papers.arxiv_2301_00228
