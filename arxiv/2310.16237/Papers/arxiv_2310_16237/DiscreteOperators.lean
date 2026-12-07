module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.DiscreteSpaces

/-!
# Discrete Curvilinear Differential Operators, GLL Quadrature, and Element SBP

Formalization of the collocated strong-form discrete curvilinear divergence, gradient, and curl
operators, Gauss–Lobatto–Legendre (GLL) quadrature inner products and diagonal mass-matrix
inversion, conforming periodic interface trace algebra, element-wise summation-by-parts (SBP)
identity, and boundary arc-length metric-factor counterexample for `arXiv:2310.16237v3`, proved
under standard Lean axioms.

## Source correspondence

- Section 3.2 of `arXiv:2310.16237v3` (Eqs. (44)–(47)): `discreteDiv`, `discreteGrad`,
  `discreteCurlTangential`, `discreteCurlNormal`.
- Section 3.3 of `arXiv:2310.16237v3` (Eqs. (48)–(55) and Lemma 3.1): `elemScalarInner`,
  `globalScalarInner`, `elemVecInner`, `globalVecInner`, `elemBdryInner`, `avg`, `jump`, `jump_mul`,
  `element_sbp_nodal`, `element_sbp`.
- Note on Section 3.3, Eq. (52) of `arXiv:2310.16237v3` (`main.tex:463–467`): the printed display
  swaps $|\mathbf{g}_1|$ and $|\mathbf{g}_2|$ on constant-$\xi$ and constant-$\eta$ edges;
  `erratum_swapped_bdry_quadrature_breaks_sbp` proves this yields $16 \ne 8$ on $[0, 4] \times
  [0, 2]$ and breaks Lemma 3.1, whereas `elemBdryInner` uses `bdryMetricFactor` so `element_sbp`
  holds identically.
-/

public section

namespace Papers.arxiv_2310_16237

open scoped Matrix
open NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.SummationByParts

/-! ### Discrete Curvilinear Differential Operators -/

section DiscreteDiffOps
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- First contravariant nodal component $w^1 = \mathbf{w} \cdot \mathbf{g}^1$ at $(m, i, j)$. -/
@[expose] noncomputable def contraComp1 (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ := w m i j ⬝ᵥ nodalContra1 M m i j

/-- Second contravariant nodal component $w^2 = \mathbf{w} \cdot \mathbf{g}^2$ at $(m, i, j)$. -/
@[expose] noncomputable def contraComp2 (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ := w m i j ⬝ᵥ nodalContra2 M m i j

/-- First covariant nodal component $w_1 = \mathbf{w} \cdot \mathbf{g}_1$ at $(m, i, j)$. -/
noncomputable def covComp1 (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ := w m i j ⬝ᵥ nodalCov1 M m i j

/-- Second covariant nodal component $w_2 = \mathbf{w} \cdot \mathbf{g}_2$ at $(m, i, j)$. -/
noncomputable def covComp2 (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ := w m i j ⬝ᵥ nodalCov2 M m i j

/-- Discrete curvilinear divergence $(\nabla_d \cdot \mathbf{w})_{ij}^m$. -/
noncomputable def discreteDiv (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ :=
  (nodalJacobian M m i j)⁻¹ *
    ((∑ k : Fin (p + 1), gllDiffMatrix p i k * (nodalJacobian M m k j * contraComp1 M w m k j)) +
      (∑ l : Fin (p + 1), gllDiffMatrix p j l * (nodalJacobian M m i l * contraComp2 M w m i l)))
/-- Definitional expansion of `discreteDiv`. -/
theorem discreteDiv_def (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : discreteDiv M w m i j = (nodalJacobian M m i j)⁻¹ *
      ((∑ k : Fin (p + 1), gllDiffMatrix p i k * (nodalJacobian M m k j * contraComp1 M w m k j)) +
        (∑ l : Fin (p + 1),
          gllDiffMatrix p j l * (nodalJacobian M m i l * contraComp2 M w m i l)))  := by rfl

/-- Discrete curvilinear gradient $(\nabla_d \phi)_{ij}^m$. -/
noncomputable def discreteGrad (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : M.Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  (∑ k : Fin (p + 1), gllDiffMatrix p i k * ϕ m k j) • nodalContra1 M m i j +
    (∑ l : Fin (p + 1), gllDiffMatrix p j l * ϕ m i l) • nodalContra2 M m i j
/-- Definitional expansion of `discreteGrad`. -/
theorem discreteGrad_def (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : M.Elem) (i j : Fin (p + 1)) : discreteGrad M ϕ m i j =
      (∑ k : Fin (p + 1), gllDiffMatrix p i k * ϕ m k j) • nodalContra1 M m i j +
        (∑ l : Fin (p + 1), gllDiffMatrix p j l * ϕ m i l) • nodalContra2 M m i j  := by rfl

/-- Discrete curl of a tangential vector field $(\nabla_d \times \mathbf{w})_{ij}^m$. -/
noncomputable def discreteCurlTangential (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ))
    (m : M.Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  ((nodalJacobian M m i j)⁻¹ *
    ((∑ l : Fin (p + 1), gllDiffMatrix p j l * covComp2 M w m i l) -
      (∑ k : Fin (p + 1), gllDiffMatrix p i k * covComp1 M w m k j))) • nodalSurfNormal M m i j

/-- Discrete curl of a normal vector field $(\nabla_d \times (\phi \mathbf{k}))_{ij}^m$. -/
@[expose] noncomputable def discreteCurlNormal (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : M.Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  (nodalJacobian M m i j)⁻¹ •
    ((∑ l : Fin (p + 1), gllDiffMatrix p j l * ϕ m i l) • nodalCov1 M m i j -
      (∑ k : Fin (p + 1), gllDiffMatrix p i k * ϕ m k j) • nodalCov2 M m i j)
/-- Definitional expansion of `discreteCurlNormal`. -/
theorem discreteCurlNormal_def (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (m : M.Elem) (i j : Fin (p + 1)) : discreteCurlNormal M ϕ m i j = (nodalJacobian M m i j)⁻¹ •
      ((∑ l : Fin (p + 1), gllDiffMatrix p j l * ϕ m i l) • nodalCov1 M m i j -
        (∑ k : Fin (p + 1), gllDiffMatrix p i k * ϕ m k j) • nodalCov2 M m i j)  := by rfl

/-- `discreteGrad` vanishes on element-wise constant scalar fields. -/
@[simp] theorem discreteGrad_const_eq_zero (c : ℝ) (m : M.Elem) (i j : Fin (p + 1)) :
    discreteGrad M (fun _ _ _ ↦ c) m i j = 0 := by
  rw [discreteGrad_def, ← Finset.sum_mul, ← Finset.sum_mul, sum_gllDiffMatrix_row p i,
    sum_gllDiffMatrix_row p j]; simp

/-- `discreteCurlNormal` vanishes on element-wise constant scalar fields. -/
@[simp] theorem discreteCurlNormal_const_eq_zero (c : ℝ) (m : M.Elem) (i j : Fin (p + 1)) :
    discreteCurlNormal M (fun _ _ _ ↦ c) m i j = 0 := by
  rw [discreteCurlNormal_def, ← Finset.sum_mul, ← Finset.sum_mul, sum_gllDiffMatrix_row p j,
    sum_gllDiffMatrix_row p i]; simp

end DiscreteDiffOps

/-! ### GLL Quadrature Inner Products and Diagonal Mass-Matrix Nondegeneracy -/

/-- Strict positivity of the 2D GLL quadrature weight $\omega_i \omega_j J_{ij}^m > 0$ for
$p \ge 1$. -/
theorem gllQuadratureWeight_pos {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : 0 < gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j :=
  mul_pos (mul_pos (gllRefWeights_pos hp i) (gllRefWeights_pos hp j)) (nodalJacobian_pos M m i j)

section QuadratureAPI
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Element GLL quadrature scalar inner product $\langle f, g \rangle_{\Omega^m}$. -/
noncomputable def elemScalarInner (m : M.Elem) (f g : Fin (p + 1) → Fin (p + 1) → ℝ) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * (f i j * g i j)
/-- Definitional expansion of `elemScalarInner`. -/
theorem elemScalarInner_def (m : M.Elem) (f g : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m f g = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * (f i j * g i j)  := by rfl

/-- Global GLL quadrature scalar inner product $\langle f, g \rangle_\Omega$. -/
noncomputable def globalScalarInner (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) : ℝ :=
  ∑ m : M.Elem, elemScalarInner M m (f m) (g m)
/-- Definitional expansion of `globalScalarInner`. -/
theorem globalScalarInner_def (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M f g = ∑ m : M.Elem, elemScalarInner M m (f m) (g m)  := by rfl

/-- Element GLL quadrature vector inner product $\langle \mathbf{f}, \mathbf{g}
\rangle_{\Omega^m}$. -/
@[expose] noncomputable def elemVecInner (m : M.Elem)
    (f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) : ℝ :=
  ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
    gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * (f i j ⬝ᵥ g i j)
/-- Definitional expansion of `elemVecInner`. -/
theorem elemVecInner_def (m : M.Elem) (f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m f g = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * (f i j ⬝ᵥ g i j)  := by rfl

/-- Global GLL quadrature vector inner product $\langle \mathbf{f}, \mathbf{g} \rangle_\Omega$. -/
noncomputable def globalVecInner (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) : ℝ :=
  ∑ m : M.Elem, elemVecInner M m (f m) (g m)
/-- Definitional expansion of `globalVecInner`. -/
theorem globalVecInner_def (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M f g = ∑ m : M.Elem, elemVecInner M m (f m) (g m)  := by rfl

/-- Symmetry of `elemScalarInner`. -/
theorem elemScalarInner_comm (m : M.Elem) (f g : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m f g = elemScalarInner M m g f :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Left additivity of `elemScalarInner`. -/
theorem elemScalarInner_add_left (m : M.Elem) (f₁ f₂ g : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m (f₁ + f₂) g = elemScalarInner M m f₁ g + elemScalarInner M m f₂ g := by
  simp only [elemScalarInner_def, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
/-- Right additivity of `elemScalarInner`. -/
theorem elemScalarInner_add_right (m : M.Elem) (f g₁ g₂ : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m f (g₁ + g₂) = elemScalarInner M m f g₁ + elemScalarInner M m f g₂ := by
  simp only [elemScalarInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Left scalar linearity of `elemScalarInner`. -/
theorem elemScalarInner_smul_left (m : M.Elem) (c : ℝ) (f g : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m (c • f) g = c * elemScalarInner M m f g := by
  simp only [elemScalarInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right scalar linearity of `elemScalarInner`. -/
theorem elemScalarInner_smul_right (m : M.Elem) (c : ℝ) (f g : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m f (c • g) = c * elemScalarInner M m f g := by
  rw [elemScalarInner_comm, elemScalarInner_smul_left, elemScalarInner_comm]
/-- Testing `elemScalarInner` against `Pi.single i (Pi.single j 1)` extracts
$\omega_i \omega_j J_{ij}^m f_{ij}$. -/
@[simp] theorem elemScalarInner_single_left (m : M.Elem) (i j : Fin (p + 1))
    (f : Fin (p + 1) → Fin (p + 1) → ℝ) :
    elemScalarInner M m (Pi.single i (Pi.single j 1)) f =
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * f i j := by
  simp [elemScalarInner_def, Pi.single_apply, ite_apply]

/-- Symmetry of `globalScalarInner`. -/
theorem globalScalarInner_comm (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M f g = globalScalarInner M g f :=
  Finset.sum_congr rfl fun m _ ↦ elemScalarInner_comm M m (f m) (g m)
/-- Left additivity of `globalScalarInner`. -/
theorem globalScalarInner_add_left (f₁ f₂ g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M (f₁ + f₂) g = globalScalarInner M f₁ g + globalScalarInner M f₂ g := by
  simp only [globalScalarInner_def, Pi.add_apply, elemScalarInner_add_left, Finset.sum_add_distrib]
/-- Right additivity of `globalScalarInner`. -/
theorem globalScalarInner_add_right (f g₁ g₂ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M f (g₁ + g₂) = globalScalarInner M f g₁ + globalScalarInner M f g₂ := by
  simp only [globalScalarInner_def, Pi.add_apply, elemScalarInner_add_right, Finset.sum_add_distrib]
/-- Left scalar linearity of `globalScalarInner`. -/
theorem globalScalarInner_smul_left (c : ℝ) (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M (c • f) g = c * globalScalarInner M f g := by
  simp only [globalScalarInner_def, Pi.smul_apply, elemScalarInner_smul_left, Finset.mul_sum]
/-- Right scalar linearity of `globalScalarInner`. -/
theorem globalScalarInner_smul_right (c : ℝ) (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M f (c • g) = c * globalScalarInner M f g := by
  rw [globalScalarInner_comm, globalScalarInner_smul_left, globalScalarInner_comm]
/-- Testing `globalScalarInner` against `Pi.single m (Pi.single i (Pi.single j 1))` extracts
$\omega_i \omega_j J_{ij}^m f_{ijm}$. -/
@[simp] theorem globalScalarInner_single_left (m : M.Elem) (i j : Fin (p + 1))
    (f : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M (Pi.single m (Pi.single i (Pi.single j 1))) f =
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * f m i j := by
  simp [globalScalarInner_def, elemScalarInner_def, Pi.single_apply, ite_apply]

/-- Explicit diagonal GLL mass-matrix inverse representing any linear functional on nodal scalar
arrays with respect to `globalScalarInner`. -/
@[expose] noncomputable def rieszScalarNodal (L : (M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ)
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ :=
  (gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j)⁻¹ *
    L (Pi.single m (Pi.single i (Pi.single j 1)))

/-- Symmetry of `elemVecInner`. -/
theorem elemVecInner_comm (m : M.Elem) (f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m f g = elemVecInner M m g f :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [dotProduct_comm]
/-- Left additivity of `elemVecInner`. -/
theorem elemVecInner_add_left (m : M.Elem) (f₁ f₂ g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m (f₁ + f₂) g = elemVecInner M m f₁ g + elemVecInner M m f₂ g := by
  simp only [elemVecInner_def, Pi.add_apply, add_dotProduct, mul_add, Finset.sum_add_distrib]
/-- Right additivity of `elemVecInner`. -/
theorem elemVecInner_add_right (m : M.Elem) (f g₁ g₂ : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m f (g₁ + g₂) = elemVecInner M m f g₁ + elemVecInner M m f g₂ := by
  simp only [elemVecInner_def, Pi.add_apply, dotProduct_add, mul_add, Finset.sum_add_distrib]
/-- Left scalar linearity of `elemVecInner`. -/
theorem elemVecInner_smul_left (m : M.Elem) (c : ℝ)
    (f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m (c • f) g = c * elemVecInner M m f g := by
  simp only [elemVecInner_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Right scalar linearity of `elemVecInner`. -/
theorem elemVecInner_smul_right (m : M.Elem) (c : ℝ)
    (f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m f (c • g) = c * elemVecInner M m f g := by
  rw [elemVecInner_comm, elemVecInner_smul_left, elemVecInner_comm]
/-- Testing `elemVecInner` against `Pi.single i (Pi.single j (Pi.single k 1))` extracts
$\omega_i \omega_j J_{ij}^m f_{ijk}$. -/
@[simp] theorem elemVecInner_single_left (m : M.Elem) (i j : Fin (p + 1)) (k : Fin 3)
    (f : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemVecInner M m (Pi.single i (Pi.single j (Pi.single k 1))) f =
      gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j * f i j k := by
  simp [elemVecInner_def, dotProduct, Pi.single_apply, ite_apply]

/-- Symmetry of `globalVecInner`. -/
theorem globalVecInner_comm (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M f g = globalVecInner M g f :=
  Finset.sum_congr rfl fun m _ ↦ elemVecInner_comm M m (f m) (g m)
/-- Left additivity of `globalVecInner`. -/
theorem globalVecInner_add_left (f₁ f₂ g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M (f₁ + f₂) g = globalVecInner M f₁ g + globalVecInner M f₂ g := by
  simp only [globalVecInner_def, Pi.add_apply, elemVecInner_add_left, Finset.sum_add_distrib]
/-- Right additivity of `globalVecInner`. -/
theorem globalVecInner_add_right (f g₁ g₂ : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M f (g₁ + g₂) = globalVecInner M f g₁ + globalVecInner M f g₂ := by
  simp only [globalVecInner_def, Pi.add_apply, elemVecInner_add_right, Finset.sum_add_distrib]
/-- Left scalar linearity of `globalVecInner`. -/
theorem globalVecInner_smul_left (c : ℝ)
    (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M (c • f) g = c * globalVecInner M f g := by
  simp only [globalVecInner_def, Pi.smul_apply, elemVecInner_smul_left, Finset.mul_sum]
/-- Right scalar linearity of `globalVecInner`. -/
theorem globalVecInner_smul_right (c : ℝ)
    (f g : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    globalVecInner M f (c • g) = c * globalVecInner M f g := by
  rw [globalVecInner_comm, globalVecInner_smul_left, globalVecInner_comm]

end QuadratureAPI

/-- Nondegeneracy of `elemScalarInner`: equality against all nodal test functions implies $f = g$.
-/
theorem eq_of_forall_elemScalarInner_eq {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p) (m : M.Elem)
    {f g : Fin (p + 1) → Fin (p + 1) → ℝ}
    (h : ∀ ϕ, elemScalarInner M m ϕ f = elemScalarInner M m ϕ g) : f = g := by
  ext i j; have hij := h (Pi.single i (Pi.single j 1))
  rw [elemScalarInner_single_left, elemScalarInner_single_left] at hij
  exact mul_left_cancel₀ (gllQuadratureWeight_pos hp M m i j).ne' hij

/-- Nondegeneracy of `globalScalarInner` on global nodal scalar arrays. -/
theorem eq_of_forall_globalScalarInner_eq {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p)
    {f g : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ}
    (h : ∀ ϕ, globalScalarInner M ϕ f = globalScalarInner M ϕ g) : f = g := by
  ext m i j; have hij := h (Pi.single m (Pi.single i (Pi.single j 1)))
  rw [globalScalarInner_single_left, globalScalarInner_single_left] at hij
  exact mul_left_cancel₀ (gllQuadratureWeight_pos hp M m i j).ne' hij

/-- Riesz uniqueness on `dgScalarSpace M` with respect to `globalScalarInner`. -/
theorem dgScalar_eq_of_forall_globalScalarInner_eq {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p)
    {f g : dgScalarSpace M}
    (h : ∀ ϕ : dgScalarSpace M, globalScalarInner M (nodalScalar M ϕ) (nodalScalar M f) =
      globalScalarInner M (nodalScalar M ϕ) (nodalScalar M g)) : f = g := by
  apply (dgScalarNodalEquiv M).injective
  refine eq_of_forall_globalScalarInner_eq hp M fun c ↦ ?_
  simpa only [dgScalarNodalEquiv_apply, nodalScalar_dgScalarNodalEquiv_symm] using
    h ((dgScalarNodalEquiv M).symm c)

/-- Diagonal GLL mass-matrix Riesz representation identity:
`globalScalarInner M ϕ (rieszScalarNodal M L) = L ϕ`. -/
theorem globalScalarInner_rieszScalarNodal {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p)
    (L : (M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ℝ)
    (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    globalScalarInner M ϕ (rieszScalarNodal M L) = L ϕ := by
  have hϕ : ϕ = ∑ m : M.Elem, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      ϕ m i j • Pi.single m (Pi.single i (Pi.single j (1 : ℝ))) := by
    ext m' i' j'; simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_rhs => rw [hϕ]
  simp only [map_sum, map_smul, smul_eq_mul, globalScalarInner_def, elemScalarInner_def,
    rieszScalarNodal]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 := (gllRefWeights_pos hp i).ne'; have h2 := (gllRefWeights_pos hp j).ne'
  have h3 := (nodalJacobian_pos M m i j).ne'; field_simp [h1, h2, h3]

/-- Nondegeneracy of `elemVecInner` on nodal vector arrays. -/
theorem eq_of_forall_elemVecInner_eq {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p) (m : M.Elem)
    {f g : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)}
    (h : ∀ v, elemVecInner M m v f = elemVecInner M m v g) : f = g := by
  ext i j k; have hijk := h (Pi.single i (Pi.single j (Pi.single k 1)))
  rw [elemVecInner_single_left, elemVecInner_single_left] at hijk
  exact mul_left_cancel₀ (gllQuadratureWeight_pos hp M m i j).ne' hijk

/-- Riesz uniqueness on `dgVectorSpace M` with respect to `globalVecInner`. -/
theorem dgVector_eq_of_forall_globalVecInner_eq {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p)
    {w₁ w₂ : dgVectorSpace M}
    (h : ∀ v : dgVectorSpace M, globalVecInner M (nodalVec M v) (nodalVec M w₁) =
      globalVecInner M (nodalVec M v) (nodalVec M w₂)) : w₁ = w₂ := by
  apply (dgVectorNodalEquiv M).injective; apply Subtype.ext; change nodalVec M w₁ = nodalVec M w₂
  set d := nodalVec M (w₁ - w₂)
  have hnn : ∀ m i j, 0 ≤ gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j *
      (d m i j ⬝ᵥ d m i j) := fun m i j ↦
    mul_nonneg (gllQuadratureWeight_pos hp M m i j).le
      (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (d m i j k))
  have hdiff : globalVecInner M d d = 0 := by
    have hval : d = nodalVec M w₁ + (-1 : ℝ) • nodalVec M w₂ := by
      ext m i j k; simp [d, nodalVec_apply, sub_eq_add_neg]
    rw [show globalVecInner M d d = globalVecInner M d (nodalVec M w₁ + (-1 : ℝ) • nodalVec M w₂)
      by rw [← hval], globalVecInner_add_right, globalVecInner_smul_right, h (w₁ - w₂)]; ring
  rw [globalVecInner_def, Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ by
    rw [elemVecInner_def]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn m i j)] at hdiff
  ext m i j k; have hm := hdiff m (Finset.mem_univ m)
  rw [elemVecInner_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn m i j)] at hm
  have hi := hm i (Finset.mem_univ i)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hnn m i j)] at hi
  have hj : ∑ r : Fin 3, d m i j r * d m i j r = 0 :=
    (mul_eq_zero.mp (hi j (Finset.mem_univ j))).resolve_left
      (gllQuadratureWeight_pos hp M m i j).ne'
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hj
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hj k (Finset.mem_univ k)))

/-! ### Boundary Trace Algebra and Periodic Interface Decompositions -/

/-- Global boundary GLL trace of an element-indexed nodal array along edge $e = (m, s)$ at node $j$.
-/
@[expose] def bdryTrace {α : Type*} {p : ℕ} {Elem : Type*}
    (f : Elem → Fin (p + 1) → Fin (p + 1) → α) (e : Elem × Fin 4) (j : Fin (p + 1)) : α :=
  f e.1 (bdryRefIdx p e.2 j).1 (bdryRefIdx p e.2 j).2

/-- Single-element boundary GLL trace along side $s \in \mathrm{Fin}\;4$ at node $j$. -/
@[expose] def elemBdryTrace {α : Type*} {p : ℕ}
    (f : Fin (p + 1) → Fin (p + 1) → α) (s : Fin 4) (j : Fin (p + 1)) : α :=
  f (bdryRefIdx p s j).1 (bdryRefIdx p s j).2

section BoundaryTrace
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Element boundary GLL quadrature sum $\sum_{s, j} \omega_j |\mathbf{g}_\perp|\,a_{sj}$ on
$\partial \Omega^m$. -/
@[expose] noncomputable def elemBdryScalar (m : M.Elem) (a : Fin 4 → Fin (p + 1) → ℝ) : ℝ :=
  ∑ s : Fin 4, ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M (m, s) j * a s j
/-- Definitional expansion of `elemBdryScalar`. -/
theorem elemBdryScalar_def (m : M.Elem) (a : Fin 4 → Fin (p + 1) → ℝ) : elemBdryScalar M m a =
    ∑ s : Fin 4, ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M (m, s) j * a s j  := by
  rfl

/-- Element boundary normal flux quadrature pairing
$\langle \mathbf{f}, \mathbf{n} \rangle_{\partial \Omega^m}$. -/
@[expose] noncomputable def elemBdryInner (m : M.Elem)
    (f : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) : ℝ :=
  elemBdryScalar M m (fun s j ↦ elemBdryTrace f s j ⬝ᵥ bdryConormal M (m, s) j)
/-- Definitional expansion of `elemBdryInner`. -/
theorem elemBdryInner_def (m : M.Elem) (f : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemBdryInner M m f =
      elemBdryScalar M m (fun s j ↦ elemBdryTrace f s j ⬝ᵥ bdryConormal M (m, s) j)  := by rfl

end BoundaryTrace

/-- Interface arithmetic average $\{\!\{a\}\!\} = \frac{1}{2}(a^+ + a^-)$. -/
noncomputable def avg {V : Type*} [AddCommGroup V] [Module ℝ V] (aPlus aMinus : V) : V :=
  (1 / 2 : ℝ) • (aPlus + aMinus)
/-- Definitional expansion of `avg`. -/
theorem avg_def {V : Type*} [AddCommGroup V] [Module ℝ V] (aPlus aMinus : V) :
    avg aPlus aMinus = (1 / 2 : ℝ) • (aPlus + aMinus)  := by rfl

/-- Interface jump $[\![a]\!] = a^+ - a^-$. -/
def jump {V : Type*} [AddCommGroup V] (aPlus aMinus : V) : V := aPlus - aMinus
/-- Definitional expansion of `jump`. -/
theorem jump_def {V : Type*} [AddCommGroup V] (aPlus aMinus : V) :
    jump aPlus aMinus = aPlus - aMinus  := by rfl

/-- Algebraic interface product rule $[\![ab]\!] = \{\!\{a\}\!\}\,[\![b]\!] +
[\![a]\!]\,\{\!\{b\}\!\}$. -/
theorem jump_mul (aPlus aMinus bPlus bMinus : ℝ) :
    jump (aPlus * bPlus) (aMinus * bMinus) =
      avg aPlus aMinus * jump bPlus bMinus + jump aPlus aMinus * avg bPlus bMinus := by
  simp only [jump_def, avg_def, smul_eq_mul]; ring

section PeriodicSeamSums
variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Involutive bijection `(e, j) ↦ (M.seam e, M.nodeMap e j)` on boundary quadrature nodes. -/
def seamNodeEquiv : (M.Elem × Fin 4) × Fin (p + 1) ≃ (M.Elem × Fin 4) × Fin (p + 1) where
  toFun x := (M.seam x.1, M.nodeMap x.1 x.2)
  invFun x := (M.seam x.1, M.nodeMap x.1 x.2)
  left_inv x := Prod.ext (M.seam_involutive x.1) (M.nodeMap_involutive x.1 x.2)
  right_inv x := Prod.ext (M.seam_involutive x.1) (M.nodeMap_involutive x.1 x.2)

private theorem sum_elemBdryScalar_antisymm_eq_zero (a : M.Elem × Fin 4 → Fin (p + 1) → ℝ)
    (ha : ∀ e j, a (M.seam e) (M.nodeMap e j) = -a e j) :
    (∑ m : M.Elem, elemBdryScalar M m (fun s j ↦ a (m, s) j)) = 0 := by
  let term : (M.Elem × Fin 4) × Fin (p + 1) → ℝ := fun x ↦
    gllRefWeights p x.2 * bdryMetricFactor M x.1 x.2 * a x.1 x.2
  have hflat : (∑ m : M.Elem, elemBdryScalar M m (fun s j ↦ a (m, s) j)) = ∑ x, term x := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; simp only [elemBdryScalar_def, term]
  have hneg : ∑ x, term x = -(∑ x, term x) := by
    conv_lhs => rw [← (seamNodeEquiv M).sum_comp]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only [term, seamNodeEquiv, Equiv.coe_fn_mk]
    rw [M.weight_nodeMap x.1 x.2, ← M.seam_metricFactor_eq x.1 x.2, ha x.1 x.2]; ring
  rw [hflat]; linarith

/-- Summing a single-valued interface vector dotted with `bdryConormal` over all elements gives 0.
-/
theorem sum_elemBdryScalar_singleValued_conormal_eq_zero
    (qHat : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ))
    (hq : ∀ e j, qHat (M.seam e) (M.nodeMap e j) = qHat e j) :
    (∑ m : M.Elem,
      elemBdryScalar M m (fun s j ↦ qHat (m, s) j ⬝ᵥ bdryConormal M (m, s) j)) = 0 :=
  sum_elemBdryScalar_antisymm_eq_zero M (fun e j ↦ qHat e j ⬝ᵥ bdryConormal M e j) fun e j ↦ by
    rw [hq e j, M.seam_conormal_neg e j, dotProduct_neg]

/-- Summing a single-valued interface vector dotted with `bdryTangent` over all elements gives 0. -/
theorem sum_elemBdryScalar_singleValued_tangent_eq_zero
    (uHat : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ))
    (hu : ∀ e j, uHat (M.seam e) (M.nodeMap e j) = uHat e j) :
    (∑ m : M.Elem,
      elemBdryScalar M m (fun s j ↦ uHat (m, s) j ⬝ᵥ bdryTangent M (m, s) j)) = 0 :=
  sum_elemBdryScalar_antisymm_eq_zero M (fun e j ↦ uHat e j ⬝ᵥ bdryTangent M e j) fun e j ↦ by
    rw [hu e j, M.bdryTangent_seam e j, dotProduct_neg]

/-- Interface jump decomposition on a conforming periodic mesh: summing $\mathbf{q} \cdot
\mathbf{n}$ over all element boundaries equals the sum over `+`-tagged edges of
$[\![\mathbf{q}]\!] \cdot \mathbf{n}^+$. -/
theorem sum_elemBdryScalar_conormal_eq_plus_jump
    (q : M.Elem × Fin 4 → Fin (p + 1) → (Fin 3 → ℝ)) :
    (∑ m : M.Elem, elemBdryScalar M m (fun s j ↦ q (m, s) j ⬝ᵥ bdryConormal M (m, s) j)) =
      ∑ e ∈ Finset.univ.filter (fun e : M.Elem × Fin 4 ↦ M.isPlusSide e = true),
        ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
          (jump (q e j) (q (M.seam e) (M.nodeMap e j)) ⬝ᵥ bdryConormal M e j) := by
  let g : M.Elem × Fin 4 → ℝ := fun e ↦
    ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j * (q e j ⬝ᵥ bdryConormal M e j)
  have hflat : (∑ m : M.Elem, elemBdryScalar M m
      (fun s j ↦ q (m, s) j ⬝ᵥ bdryConormal M (m, s) j)) = ∑ e : M.Elem × Fin 4, g e := by
    rw [Fintype.sum_prod_type]; simp only [elemBdryScalar_def, g]
  rw [hflat, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e ↦ M.isPlusSide e = true) g]
  have hminus : (∑ e ∈ Finset.univ.filter (fun e ↦ ¬M.isPlusSide e = true), g e) =
      ∑ e ∈ Finset.univ.filter (fun e ↦ M.isPlusSide e = true), g (M.seam e) := by
    refine Finset.sum_bij (fun e _ ↦ M.seam e) ?_ ?_ ?_ ?_
    · intro e he; rw [Finset.mem_filter] at he ⊢
      refine ⟨Finset.mem_univ _, ?_⟩; rw [M.isPlusSide_seam]; cases h : M.isPlusSide e <;> simp_all
    · intro e₁ _ e₂ _ hEq
      have := congrArg M.seam hEq; rwa [M.seam_involutive, M.seam_involutive] at this
    · intro e he; rw [Finset.mem_filter] at he
      refine ⟨M.seam e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, M.seam_involutive e⟩
      rw [M.isPlusSide_seam, he.2]; decide
    · intro e _; rw [M.seam_involutive]
  rw [hminus, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hseam_sum : g (M.seam e) = ∑ j : Fin (p + 1), gllRefWeights p j * bdryMetricFactor M e j *
      (q (M.seam e) (M.nodeMap e j) ⬝ᵥ (-bdryConormal M e j)) := by
    dsimp only [g]
    let bij : Fin (p + 1) ≃ Fin (p + 1) :=
      { toFun := M.nodeMap e, invFun := M.nodeMap (M.seam e), left_inv := M.nodeMap_involutive e,
        right_inv := fun k ↦ by
          have := M.nodeMap_involutive (M.seam e) k; rwa [M.seam_involutive] at this }
    rw [← bij.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [bij, Equiv.coe_fn_mk]
    rw [M.weight_nodeMap e j, ← M.seam_metricFactor_eq e j, M.seam_conormal_neg e j]
  rw [hseam_sum]; dsimp only [g]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [dotProduct_neg, jump_def, sub_dotProduct]; ring

end PeriodicSeamSums

/-! ### Element-Wise Summation-by-Parts Identity -/

private theorem one_dim_gll_ibp {p : ℕ} (hp : 1 ≤ p) (u v : Fin (p + 1) → ℝ) :
    (∑ i : Fin (p + 1), gllRefWeights p i * u i * (∑ k : Fin (p + 1), gllDiffMatrix p i k * v k)) +
      (∑ i : Fin (p + 1), gllRefWeights p i *
        (∑ k : Fin (p + 1), gllDiffMatrix p i k * u k) * v i) =
      u (Fin.last p) * v (Fin.last p) - u 0 * v 0 := by
  have hibp := (isFSBPOperator_gll hp).discrete_ibp_endpoints (Nat.succ_pos p) u v
  have hlast : (⟨p + 1 - 1, by omega⟩ : Fin (p + 1)) = Fin.last p := by ext; simp
  rw [hlast, show (⟨0, Nat.succ_pos p⟩ : Fin (p + 1)) = 0 from rfl] at hibp
  have ht1 : u ⬝ᵥ (Matrix.diagonal (gllRefWeights p) *ᵥ (gllDiffMatrix p *ᵥ v)) =
      ∑ i : Fin (p + 1), gllRefWeights p i * u i *
        (∑ k : Fin (p + 1), gllDiffMatrix p i k * v k) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht2 : u ⬝ᵥ ((gllDiffMatrix p)ᵀ *ᵥ (Matrix.diagonal (gllRefWeights p) *ᵥ v)) =
      ∑ i : Fin (p + 1), gllRefWeights p i *
        (∑ k : Fin (p + 1), gllDiffMatrix p i k * u k) * v i := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]; simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← ht1, ← ht2, hibp]

/-- **Nodal element-wise summation-by-parts identity**: for $p \ge 1$ and arbitrary nodal scalar and
vector arrays $\phi, \mathbf{w}$ on element $\Omega^m$,
$\langle \phi, \nabla_d \cdot \mathbf{w} \rangle_{\Omega^m} +
\langle \nabla_d \phi, \mathbf{w} \rangle_{\Omega^m} =
\langle \phi \mathbf{w}, \mathbf{n} \rangle_{\partial \Omega^m}$. -/
theorem element_sbp_nodal {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p) (m : M.Elem)
    (ϕ : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ)
    (w : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    elemScalarInner M m (ϕ m) (discreteDiv M w m) +
      elemVecInner M m (discreteGrad M ϕ m) (w m) =
      elemBdryInner M m (fun i j ↦ ϕ m i j • w m i j) := by
  let F1 (i j : Fin (p + 1)) := nodalJacobian M m i j * contraComp1 M w m i j
  let F2 (i j : Fin (p + 1)) := nodalJacobian M m i j * contraComp2 M w m i j
  have hpt_div (i j : Fin (p + 1)) : gllRefWeights p i * gllRefWeights p j * nodalJacobian M m i j *
      (ϕ m i j * discreteDiv M w m i j) =
      gllRefWeights p j * (gllRefWeights p i * ϕ m i j * ∑ k, gllDiffMatrix p i k * F1 k j) +
      gllRefWeights p i * (gllRefWeights p j * ϕ m i j * ∑ l, gllDiffMatrix p j l * F2 i l) := by
    have hJ := (nodalJacobian_pos M m i j).ne'; rw [discreteDiv_def]; dsimp only [F1, F2]
    field_simp [hJ]
  have hpt_grad (i j : Fin (p + 1)) : gllRefWeights p i * gllRefWeights p j *
      nodalJacobian M m i j * (discreteGrad M ϕ m i j ⬝ᵥ w m i j) =
      gllRefWeights p j * (gllRefWeights p i * (∑ k, gllDiffMatrix p i k * ϕ m k j) * F1 i j) +
      gllRefWeights p i * (gllRefWeights p j * (∑ l, gllDiffMatrix p j l * ϕ m i l) * F2 i j) := by
    rw [discreteGrad_def, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_comm (nodalContra1 M m i j), dotProduct_comm (nodalContra2 M m i j),
      smul_eq_mul, smul_eq_mul]; dsimp only [F1, F2, contraComp1, contraComp2]; ring
  have hdiv : elemScalarInner M m (ϕ m) (discreteDiv M w m) =
      (∑ j, gllRefWeights p j * ∑ i, gllRefWeights p i * ϕ m i j *
        ∑ k, gllDiffMatrix p i k * F1 k j) +
      (∑ i, gllRefWeights p i * ∑ j, gllRefWeights p j * ϕ m i j *
        ∑ l, gllDiffMatrix p j l * F2 i l) := by
    rw [elemScalarInner_def]; simp_rw [hpt_div, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have hgrad : elemVecInner M m (discreteGrad M ϕ m) (w m) =
      (∑ j, gllRefWeights p j * ∑ i, gllRefWeights p i * (∑ k, gllDiffMatrix p i k * ϕ m k j) *
        F1 i j) + (∑ i, gllRefWeights p i * ∑ j, gllRefWeights p j *
        (∑ l, gllDiffMatrix p j l * ϕ m i l) * F2 i j) := by
    rw [elemVecInner_def]; simp_rw [hpt_grad, Finset.sum_add_distrib]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  have h1 : (∑ j, gllRefWeights p j * ∑ i, gllRefWeights p i * ϕ m i j *
        ∑ k, gllDiffMatrix p i k * F1 k j) + (∑ j, gllRefWeights p j * ∑ i, gllRefWeights p i *
        (∑ k, gllDiffMatrix p i k * ϕ m k j) * F1 i j) =
      ∑ j, gllRefWeights p j * (ϕ m (Fin.last p) j * F1 (Fin.last p) j - ϕ m 0 j * F1 0 j) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, one_dim_gll_ibp hp (fun i ↦ ϕ m i j) (fun i ↦ F1 i j)]
  have h2 : (∑ i, gllRefWeights p i * ∑ j, gllRefWeights p j * ϕ m i j *
        ∑ l, gllDiffMatrix p j l * F2 i l) + (∑ i, gllRefWeights p i * ∑ j, gllRefWeights p j *
        (∑ l, gllDiffMatrix p j l * ϕ m i l) * F2 i j) =
      ∑ j, gllRefWeights p j * (ϕ m j (Fin.last p) * F2 j (Fin.last p) - ϕ m j 0 * F2 j 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, one_dim_gll_ibp hp (fun j ↦ ϕ m i j) (fun j ↦ F2 i j)]
  rw [hdiv, hgrad, add_add_add_comm, h1, h2, elemBdryInner_def, elemBdryScalar_def,
    Fin.sum_univ_four, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc0 := jacobian_mul_contraVec1_eq_edge0
    (M.cross_ne_zero m (bdryRefPoint_mem_refSquare p 0 j)) (ϕ m (Fin.last p) j • w m (Fin.last p) j)
  have hc1 := neg_jacobian_mul_contraVec1_eq_edge1
    (M.cross_ne_zero m (bdryRefPoint_mem_refSquare p 1 j)) (ϕ m 0 j • w m 0 j)
  have hc2 := jacobian_mul_contraVec2_eq_edge2
    (M.cross_ne_zero m (bdryRefPoint_mem_refSquare p 2 j)) (ϕ m j (Fin.last p) • w m j (Fin.last p))
  have hc3 := neg_jacobian_mul_contraVec2_eq_edge3
    (M.cross_ne_zero m (bdryRefPoint_mem_refSquare p 3 j)) (ϕ m j 0 • w m j 0)
  simp only [bdryRefPoint_def, bdryMetricFactor_def, bdryConormal_def, elemBdryTrace,
    bdryRefIdx_zero, bdryRefIdx_one, bdryRefIdx_two, bdryRefIdx_three, smul_dotProduct,
    smul_eq_mul] at hc0 hc1 hc2 hc3 ⊢
  simp only [F1, F2, nodalJacobian_def, contraComp1, contraComp2, nodalContra1_def,
    nodalContra2_def]
  linear_combination gllRefWeights p j * (hc0 + hc1 + hc2 + hc3)

/-- **Element-wise summation-by-parts property on $S \times V$**: for $p \ge 1$, every element
$\Omega^m$ of `M`, every $\phi \in S$, and every $\mathbf{w} \in V$,
$\langle \phi, \nabla_d \cdot \mathbf{w} \rangle_{\Omega^m} +
\langle \nabla_d \phi, \mathbf{w} \rangle_{\Omega^m} =
\langle \phi \mathbf{w}, \mathbf{n} \rangle_{\partial \Omega^m}$. -/
theorem element_sbp {p : ℕ} (hp : 1 ≤ p) (M : CurvilinearDGMesh p) (m : M.Elem)
    (ϕ : dgScalarSpace M) (w : dgVectorSpace M) :
    elemScalarInner M m (nodalScalar M ϕ m) (discreteDiv M (nodalVec M w) m) +
      elemVecInner M m (discreteGrad M (nodalScalar M ϕ) m) (nodalVec M w m) =
      elemBdryInner M m (fun i j ↦ nodalScalar M ϕ m i j • nodalVec M w m i j) :=
  element_sbp_nodal hp M m (nodalScalar M ϕ) (nodalVec M w)

/-! ### Counterexample to Swapped Boundary Arc-Length Metric Factors -/

/-- Boundary quadrature expression with $|\mathbf{g}_1|$ on the $i = 0, p$ constant-$\xi$ edges and
$|\mathbf{g}_2|$ on the $j = 0, p$ constant-$\eta$ edges (swapping the physical edge arc-length
factors). -/
noncomputable def rawPrintedBdryInner {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (f : Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) : ℝ :=
  ∑ j : Fin (p + 1), gllRefWeights p j *
    (Real.sqrt (nodalCov1 M m 0 j ⬝ᵥ nodalCov1 M m 0 j) * (f 0 j ⬝ᵥ bdryConormal M (m, 1) j) +
      Real.sqrt (nodalCov1 M m (Fin.last p) j ⬝ᵥ nodalCov1 M m (Fin.last p) j) *
        (f (Fin.last p) j ⬝ᵥ bdryConormal M (m, 0) j) +
      Real.sqrt (nodalCov2 M m j 0 ⬝ᵥ nodalCov2 M m j 0) * (f j 0 ⬝ᵥ bdryConormal M (m, 3) j) +
      Real.sqrt (nodalCov2 M m j (Fin.last p) ⬝ᵥ nodalCov2 M m j (Fin.last p)) *
        (f j (Fin.last p) ⬝ᵥ bdryConormal M (m, 2) j))

/-- Reference-to-physical map for cell `m` of the $2 \times 2$ $[0, 4] \times [0, 2]$ mesh. -/
@[expose] def rectInvRefMap (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![4 * (m.1.1 : ℝ) + 2 * (ξ 0 + 1), 2 * (m.2.1 : ℝ) + (ξ 1 + 1), 0]

/-- Periodic neighbor seam pairing on the $2 \times 2$ rectangular mesh. -/
@[expose] def rectSeam (e : (Fin 2 × Fin 2) × Fin 4) : (Fin 2 × Fin 2) × Fin 4 :=
  let flip : Fin 2 → Fin 2 := fun | 0 => 1 | 1 => 0
  match e.2 with
  | 0 => ((flip e.1.1, e.1.2), 1) | 1 => ((flip e.1.1, e.1.2), 0)
  | 2 => ((e.1.1, flip e.1.2), 3) | 3 => ((e.1.1, flip e.1.2), 2)

private theorem sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem fderiv_rect_coord0 (m : Fin 2 × Fin 2) (ξ v : Fin 2 → ℝ) :
    fderiv ℝ (fun s : Fin 2 → ℝ ↦ 4 * (m.1.1 : ℝ) + 2 * (s 0 + 1)) ξ v = 2 * v 0 := by
  let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  have hfn : (fun s : Fin 2 → ℝ ↦ 4 * (m.1.1 : ℝ) + 2 * (s 0 + 1)) =
      ⇑(p0 + p0) + fun _ ↦ 4 * (m.1.1 : ℝ) + 2 := by ext s; simp [p0]; ring
  rw [hfn, ((p0 + p0).hasFDerivAt.add (hasFDerivAt_const _ ξ)).fderiv]; simp [p0]; ring

private theorem fderiv_rect_coord1 (m : Fin 2 × Fin 2) (ξ v : Fin 2 → ℝ) :
    fderiv ℝ (fun s : Fin 2 → ℝ ↦ 2 * (m.2.1 : ℝ) + (s 1 + 1)) ξ v = v 1 := by
  let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hfn : (fun s : Fin 2 → ℝ ↦ 2 * (m.2.1 : ℝ) + (s 1 + 1)) =
      ⇑p1 + fun _ ↦ 2 * (m.2.1 : ℝ) + 1 := by ext s; simp [p1]; ring
  rw [hfn, (p1.hasFDerivAt.add (hasFDerivAt_const _ ξ)).fderiv]; simp [p1]

private theorem covVec1_rectInvRefMap (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    covVec1 (rectInvRefMap m) ξ = ![2, 0, 0] := by
  ext k; fin_cases k
  · exact (fderiv_rect_coord0 m ξ (Pi.single 0 1)).trans (by simp)
  · exact (fderiv_rect_coord1 m ξ (Pi.single 0 1)).trans (by simp)
  · change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ξ (Pi.single 0 1) = 0
    rw [(hasFDerivAt_const (0 : ℝ) ξ).fderiv]; simp

private theorem covVec2_rectInvRefMap (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    covVec2 (rectInvRefMap m) ξ = ![0, 1, 0] := by
  ext k; fin_cases k
  · exact (fderiv_rect_coord0 m ξ (Pi.single 1 1)).trans (by simp)
  · exact (fderiv_rect_coord1 m ξ (Pi.single 1 1)).trans (by simp)
  · change fderiv ℝ (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ξ (Pi.single 1 1) = 0
    rw [(hasFDerivAt_const (0 : ℝ) ξ).fderiv]; simp

private theorem cross_rectInvRefMap (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    crossProduct (covVec1 (rectInvRefMap m) ξ) (covVec2 (rectInvRefMap m) ξ) = ![0, 0, 2] := by
  rw [covVec1_rectInvRefMap, covVec2_rectInvRefMap]; ext k; fin_cases k <;> simp [cross_apply]

private theorem elemUnitNormal_rectInvRefMap (m : Fin 2 × Fin 2) (ξ : Fin 2 → ℝ) :
    elemUnitNormal (rectInvRefMap m) ξ = ![0, 0, 1] := by
  have hd : (![0, 0, 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 2] = 4 := by simp; norm_num
  rw [elemUnitNormal_def, elemJacobian_def, cross_rectInvRefMap, hd, sqrt_four_eq_two]
  ext k; fin_cases k <;> simp

private theorem edgeMetricFactor_rect (m : Fin 2 × Fin 2) (s : Fin 4) (ξ : Fin 2 → ℝ) :
    edgeMetricFactor (rectInvRefMap m) s ξ =
      match s with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 := by
  have h1 : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by simp; norm_num
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp
  fin_cases s <;> simp [covVec1_rectInvRefMap, covVec2_rectInvRefMap, h1, h2, sqrt_four_eq_two]

private theorem outwardConormal_rect (m : Fin 2 × Fin 2) (s : Fin 4) (ξ : Fin 2 → ℝ) :
    outwardConormal (rectInvRefMap m) s ξ =
      match s with
      | 0 => ![1, 0, 0] | 1 => ![-1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, -1, 0] := by
  have h1 : (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 := by simp; norm_num
  have h2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by simp
  fin_cases s <;> (ext k; fin_cases k <;>
    simp [covVec1_rectInvRefMap, covVec2_rectInvRefMap, elemUnitNormal_rectInvRefMap,
      h1, h2, sqrt_four_eq_two, cross_apply])

/-- Concrete $2 \times 2$ conforming periodic rectangular `CurvilinearDGMesh 1` tiling
$[0, 8] \times [0, 4]$ by $[0, 4] \times [0, 2]$ elements with zero self-loop seams. -/
@[expose] noncomputable def rectPeriodicMesh : CurvilinearDGMesh 1 where
  Elem := Fin 2 × Fin 2
  instFintype := inferInstance
  instDecidableEq := inferInstance
  nonempty_elem := ⟨(0, 0)⟩
  invRefMap := rectInvRefMap
  refMap m x := ![(x 0 - 4 * (m.1.1 : ℝ)) / 2 - 1, x 1 - 2 * (m.2.1 : ℝ) - 1]
  contDiff_invRefMap m := by
    rw [contDiff_pi]; intro k; fin_cases k
    · change ContDiff ℝ 1 (fun s : Fin 2 → ℝ ↦ 4 * (m.1.1 : ℝ) + 2 * (s 0 + 1))
      exact contDiff_const.add
        (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).add contDiff_const))
    · change ContDiff ℝ 1 (fun s : Fin 2 → ℝ ↦ 2 * (m.2.1 : ℝ) + (s 1 + 1))
      exact contDiff_const.add ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).add contDiff_const)
    · exact contDiff_const
  left_inv_refMap m {ξ} _ := by ext c; fin_cases c <;> simp [rectInvRefMap]
  cross_ne_zero m {ξ} _ := by
    rw [cross_rectInvRefMap]; intro h; have h2 := congr_fun h 2; norm_num at h2
  seam := rectSeam
  nodeMap _ j := j
  seamOffset e := match e.2 with
    | 0 => if e.1.1 = 1 then ![-8, 0, 0] else ![0, 0, 0]
    | 1 => if e.1.1 = 0 then ![8, 0, 0] else ![0, 0, 0]
    | 2 => if e.1.2 = 1 then ![0, -4, 0] else ![0, 0, 0]
    | 3 => if e.1.2 = 0 then ![0, 4, 0] else ![0, 0, 0]
  isPlusSide e := match e.2 with | 0 => true | 1 => false | 2 => true | 3 => false
  seam_involutive := by rintro ⟨⟨a, b⟩, s⟩; fin_cases a <;> fin_cases b <;> fin_cases s <;> rfl
  seam_ne_self := by rintro ⟨⟨a, b⟩, s⟩; fin_cases a <;> fin_cases b <;> fin_cases s <;> decide
  isPlusSide_seam := by rintro ⟨⟨a, b⟩, s⟩; fin_cases a <;> fin_cases b <;> fin_cases s <;> rfl
  nodeMap_involutive _ _ := rfl
  weight_nodeMap _ _ := rfl
  seamOffset_seam := by
    rintro ⟨⟨a, b⟩, s⟩; fin_cases a <;> fin_cases b <;> fin_cases s <;>
      (ext k; fin_cases k <;> simp [rectSeam])
  seam_invRefMap_eq := by
    have hg0 : gllRefNodes 1 0 = -1 := gllRefNodes_zero 1
    have hg1 : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
    rintro ⟨⟨a, b⟩, s⟩ j; fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases j <;>
      (ext k; fin_cases k <;>
        norm_num [rectSeam, rectInvRefMap, bdryRefPoint_def, gllPoint2D_def, Fin.last, hg0, hg1])
  seam_elemUnitNormal_eq := by rintro ⟨⟨a, b⟩, s⟩ j; simp [elemUnitNormal_rectInvRefMap]
  seam_edgeMetricFactor_eq := by
    rintro ⟨⟨a, b⟩, s⟩ j; fin_cases s <;> simp only [rectSeam, edgeMetricFactor_rect]
  seam_outwardConormal_neg := by
    rintro ⟨⟨a, b⟩, s⟩ j
    fin_cases s <;> (ext k; fin_cases k <;> (simp only [rectSeam, outwardConormal_rect]; simp))

private theorem gllRefWeights_one_eq : ∀ j : Fin 2, gllRefWeights 1 j = 1 := by
  have hsum := sum_gllRefWeights (N := 1) le_rfl; rw [Fin.sum_univ_two] at hsum
  have hd : ∀ i : Fin 2, ∑ k : Fin 2, gllDiffMatrix 1 i k * gllRefNodes 1 k = 1 := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct] using
      congr_fun (gllDiffMatrix_mulVec_eval_poly (P := 1) Polynomial.natDegree_X_le) i
  have hibp := one_dim_gll_ibp (p := 1) le_rfl (gllRefNodes 1) (gllRefNodes 1)
  simp only [hd, mul_one] at hibp
  rw [Fin.sum_univ_two, gllRefNodes_zero 1,
    show gllRefNodes 1 (Fin.last 1) = 1 from gllRefNodes_last (P := 1) le_rfl,
    show gllRefNodes 1 1 = 1 from gllRefNodes_last (P := 1) le_rfl] at hibp
  intro j; fin_cases j <;> [change gllRefWeights 1 0 = 1; change gllRefWeights 1 1 = 1] <;> linarith

/-- **Counterexample to swapped boundary quadrature metric factors**: on cell $m = (0, 0)$
($[0, 4] \times [0, 2]$) of `rectPeriodicMesh` with $\phi = 1 \in S$ and
$\mathbf{w}(x, y) = (x, 0, 0) \in V$, the discrete SBP volume left-hand side equals $8$ (matching
`elemBdryInner = 8`), whereas `rawPrintedBdryInner` with $|\mathbf{g}_1| = 2$ on the $x = 0, 4$
edges gives $16 \ne 8$. -/
theorem erratum_swapped_bdry_quadrature_breaks_sbp :
    ∃ (ϕ : dgScalarSpace rectPeriodicMesh) (w : dgVectorSpace rectPeriodicMesh),
      let m : rectPeriodicMesh.Elem := (0, 0)
      elemScalarInner rectPeriodicMesh m (nodalScalar rectPeriodicMesh ϕ m)
          (discreteDiv rectPeriodicMesh (nodalVec rectPeriodicMesh w) m) +
        elemVecInner rectPeriodicMesh m (discreteGrad rectPeriodicMesh
          (nodalScalar rectPeriodicMesh ϕ) m) (nodalVec rectPeriodicMesh w m) = 8 ∧
      rawPrintedBdryInner rectPeriodicMesh m
        (fun i j ↦ nodalScalar rectPeriodicMesh ϕ m i j •
          nodalVec rectPeriodicMesh w m i j) = 16 ∧
      elemScalarInner rectPeriodicMesh m (nodalScalar rectPeriodicMesh ϕ m)
          (discreteDiv rectPeriodicMesh (nodalVec rectPeriodicMesh w) m) +
        elemVecInner rectPeriodicMesh m (discreteGrad rectPeriodicMesh
          (nodalScalar rectPeriodicMesh ϕ) m) (nodalVec rectPeriodicMesh w m) ≠
        rawPrintedBdryInner rectPeriodicMesh m
          (fun i j ↦ nodalScalar rectPeriodicMesh ϕ m i j •
            nodalVec rectPeriodicMesh w m i j) := by
  let m0 : rectPeriodicMesh.Elem := (0, 0)
  let ϕ : dgScalarSpace rectPeriodicMesh :=
    ⟨fun _ _ ↦ 1, const_mem_dgScalarSpace rectPeriodicMesh 1⟩
  let W : nodalTangentSubmodule rectPeriodicMesh :=
    ⟨fun m i j ↦ ![(gllPhysNode rectPeriodicMesh m i j).1 0, 0, 0], fun m i j ↦ by
      have hn : nodalSurfNormal rectPeriodicMesh m i j = ![0, 0, 1] :=
        elemUnitNormal_rectInvRefMap m (gllPoint2D 1 i j)
      rw [hn]; simp⟩
  let w : dgVectorSpace rectPeriodicMesh := (dgVectorNodalEquiv rectPeriodicMesh).symm W
  have hw_nodal : nodalVec rectPeriodicMesh w = W.1 :=
    nodalVec_dgVectorNodalEquiv_symm rectPeriodicMesh W
  refine ⟨ϕ, w, ?_⟩
  have hsbp := element_sbp (p := 1) le_rfl rectPeriodicMesh m0 ϕ w
  have hg0 : gllRefNodes 1 0 = -1 := gllRefNodes_zero 1
  have hg1 : gllRefNodes 1 1 = 1 := gllRefNodes_last (P := 1) le_rfl
  have hlast1 : (Fin.last 1 : Fin 2) = 1  := by rfl
  have hnodal_ϕ : ∀ i j : Fin 2, nodalScalar rectPeriodicMesh ϕ m0 i j = 1 := fun _ _ ↦ rfl
  have hnodal_w0 : ∀ j : Fin 2, nodalVec rectPeriodicMesh w m0 0 j = ![0, 0, 0] := fun j ↦ by
    rw [hw_nodal]; dsimp only [W]; rw [gllPhysNode_coe]
    change ![rectInvRefMap (0, 0) (gllPoint2D 1 0 j) 0, 0, 0] = ![0, 0, 0]
    ext k; fin_cases k <;> simp [rectInvRefMap, hg0]
  have hnodal_w1 : ∀ j : Fin 2, nodalVec rectPeriodicMesh w m0 1 j = ![4, 0, 0] := fun j ↦ by
    rw [hw_nodal]; dsimp only [W]; rw [gllPhysNode_coe]
    change ![rectInvRefMap (0, 0) (gllPoint2D 1 1 j) 0, 0, 0] = ![4, 0, 0]
    ext k; fin_cases k <;> [norm_num [rectInvRefMap, gllPoint2D_def, hg1]; rfl; rfl]
  have hnodal_wb : ∀ (i j : Fin 2) (y : ℝ),
      nodalVec rectPeriodicMesh w m0 i j ⬝ᵥ ![0, y, 0] = 0 := fun i j y ↦ by
    rw [hw_nodal]; dsimp only [W]; simp
  have hmf : ∀ (s : Fin 4) (j : Fin 2), bdryMetricFactor rectPeriodicMesh (m0, s) j =
      match s with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 := fun s j ↦
    edgeMetricFactor_rect (0, 0) s (bdryRefPoint 1 s j)
  have hcn : ∀ (s : Fin 4) (j : Fin 2), bdryConormal rectPeriodicMesh (m0, s) j =
      match s with
      | 0 => ![1, 0, 0] | 1 => ![-1, 0, 0] | 2 => ![0, 1, 0] | 3 => ![0, -1, 0] := fun s j ↦
    outwardConormal_rect (0, 0) s (bdryRefPoint 1 s j)
  have hbdry : elemBdryInner rectPeriodicMesh m0 (fun i j ↦
      nodalScalar rectPeriodicMesh ϕ m0 i j • nodalVec rectPeriodicMesh w m0 i j) = 8 := by
    rw [elemBdryInner_def, elemBdryScalar_def, Fin.sum_univ_four]
    simp only [gllRefWeights_one_eq, one_mul, hmf, hcn, elemBdryTrace, bdryRefIdx_zero,
      bdryRefIdx_one, bdryRefIdx_two, bdryRefIdx_three, hlast1, hnodal_ϕ, one_smul, hnodal_w0,
      hnodal_w1, hnodal_wb]; simp; norm_num
  have hraw : rawPrintedBdryInner rectPeriodicMesh m0 (fun i j ↦
      nodalScalar rectPeriodicMesh ϕ m0 i j • nodalVec rectPeriodicMesh w m0 i j) = 16 := by
    have hc1 : ∀ i j : Fin 2, Real.sqrt (nodalCov1 rectPeriodicMesh m0 i j ⬝ᵥ
        nodalCov1 rectPeriodicMesh m0 i j) = 2 := fun i j ↦ by
      rw [show nodalCov1 rectPeriodicMesh m0 i j = ![2, 0, 0] from
        covVec1_rectInvRefMap (0, 0) (gllPoint2D 1 i j),
        show (![2, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![2, 0, 0] = 4 by simp; norm_num, sqrt_four_eq_two]
    have hc2 : ∀ i j : Fin 2, Real.sqrt (nodalCov2 rectPeriodicMesh m0 i j ⬝ᵥ
        nodalCov2 rectPeriodicMesh m0 i j) = 1 := fun i j ↦ by
      rw [show nodalCov2 rectPeriodicMesh m0 i j = ![0, 1, 0] from
        covVec2_rectInvRefMap (0, 0) (gllPoint2D 1 i j),
        show (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 by simp]; norm_num
    rw [rawPrintedBdryInner, Fin.sum_univ_two]
    simp only [gllRefWeights_one_eq, one_mul, hc1, hc2, hlast1, hnodal_ϕ, one_smul, hcn,
      hnodal_w0, hnodal_w1]; simp; norm_num
  change elemScalarInner rectPeriodicMesh m0 (nodalScalar rectPeriodicMesh ϕ m0)
        (discreteDiv rectPeriodicMesh (nodalVec rectPeriodicMesh w) m0) +
      elemVecInner rectPeriodicMesh m0 (discreteGrad rectPeriodicMesh
        (nodalScalar rectPeriodicMesh ϕ) m0) (nodalVec rectPeriodicMesh w m0) = 8 ∧ _
  rw [hsbp, hbdry, hraw]; exact ⟨rfl, rfl, by norm_num⟩

end Papers.arxiv_2310_16237
