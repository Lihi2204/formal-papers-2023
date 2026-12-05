module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2309_06220.ExteriorWedge

/-!
# Quadratic Forms in Six Variables: Upper-Triangular Coordinates, Hessians, and Duality

Characteristic-free quadratic form infrastructure on `Fin 6 → R` over arbitrary commutative rings
`R`, including symmetric Hessian matrices, upper-triangular coefficients, `MvPolynomial` second
partial derivatives, base change along ring homomorphisms, the twisted `GL_4` action, and duality
compatibility from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2 Jacobians*
(`arXiv:2309.06220`, Sections 1, 3, and 5).

## Main declarations

* `Papers.«arxiv-2309.06220».hessianMat`, `Papers.«arxiv-2309.06220».hessianMat_comp`,
  `Papers.«arxiv-2309.06220».hessianMat_kleinG`: symmetric polar Hessian matrix.
* `Papers.«arxiv-2309.06220».coeffUpper`, `Papers.«arxiv-2309.06220».quadOfUpper`,
  `Papers.«arxiv-2309.06220».quadOfUpper_coeffUpper`,
  `Papers.«arxiv-2309.06220».quad_ext_iff_coeffUpper_eq`: characteristic-free upper-triangular
  quadratic form coordinates.
* `Papers.«arxiv-2309.06220».quadToMvPoly`,
  `Papers.«arxiv-2309.06220».pderiv_pderiv_quadToMvPoly`: multivariate polynomial representation and
  second partial derivatives.
* `Papers.«arxiv-2309.06220».mapQuad`, `Papers.«arxiv-2309.06220».mapQuad_comp_mulVecLin`:
  ring-homomorphism base change.
* `Papers.«arxiv-2309.06220».dualQuad`,
  `Papers.«arxiv-2309.06220».det_inv_smul_comp_wedge2_mul`,
  `Papers.«arxiv-2309.06220».det_inv_smul_comp_wedge2_scalar`,
  `Papers.«arxiv-2309.06220».dualQuad_det_inv_smul_comp_wedge2`: dual quadratic form and action
  compatibility.

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 1.1 (`\label{sec:models}`, `\label{def:action}`): `det_inv_smul_comp_wedge2_mul`,
  `det_inv_smul_comp_wedge2_scalar`.
- Section 3 (`\label{rem:dual}`, lines 466–485): `dualQuad`, `dualQuad_dualQuad`,
  `dualQuad_apply`, `dualQuad_det_inv_smul_comp_wedge2`.
- Section 5 (`H_{ij}` upper-triangular coordinates, lines 694–699): `coeffUpper`, `quadOfUpper`,
  `quadOfUpper_coeffUpper`, `coeffUpper_quadOfUpper`, `quad_ext_iff_coeffUpper_eq`,
  `quadToMvPoly`, `eval_quadToMvPoly`, `pderiv_pderiv_quadToMvPoly`, `mapQuad`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Hessian Polar Matrix, Upper-Triangular Coefficients, and MvPolynomial -/

section QuadraticForms

/-- The `6 × 6` symmetric Hessian polar matrix of `H : QuadraticForm R (Fin 6 → R)` in the
standard basis `Pi.basisFun R (Fin 6)`. -/
noncomputable def hessianMat {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    Matrix (Fin 6) (Fin 6) R :=
  LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin 6)) H.polarBilin

/-- Definitional unfolding of `hessianMat`. -/
theorem hessianMat_def {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    hessianMat H = LinearMap.BilinForm.toMatrix (Pi.basisFun R (Fin 6)) H.polarBilin :=
  rfl

/-- Entrywise formula for `hessianMat H`. -/
@[simp, grind =]
theorem hessianMat_apply {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (i j : Fin 6) :
    hessianMat H i j = QuadraticMap.polar H (Pi.single i 1) (Pi.single j 1) := by
  rw [hessianMat_def, LinearMap.BilinForm.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_apply,
    QuadraticMap.polarBilin_apply_apply]

/-- `hessianMat H` is symmetric. -/
theorem hessianMat_isSymm {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    (hessianMat H).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMat_apply, QuadraticMap.polar_comm]

/-- Pullback of `hessianMat` along a matrix linear map `M.mulVecLin`. -/
theorem hessianMat_comp {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (M : Matrix (Fin 6) (Fin 6) R) :
    hessianMat (H.comp M.mulVecLin) = Mᵀ * hessianMat H * M := by
  rw [hessianMat_def, hessianMat_def, LinearMap.BilinForm.toMatrix_basisFun,
    QuadraticMap.polarBilin_comp]
  change LinearMap.toMatrix₂' R _ = Mᵀ * LinearMap.toMatrix₂' R _ * M
  rw [LinearMap.toMatrix₂'_compl₁₂, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

/-- Scalar homogeneity of `hessianMat`. -/
@[simp]
theorem hessianMat_smul {R : Type*} [CommRing R] (c : R) (H : QuadraticForm R (Fin 6 → R)) :
    hessianMat (c • H) = c • hessianMat H := by
  ext i j
  simp [hessianMat_apply, QuadraticMap.polar_smul]

/-- Additivity of `hessianMat`. -/
@[simp]
theorem hessianMat_add {R : Type*} [CommRing R] (H₁ H₂ : QuadraticForm R (Fin 6 → R)) :
    hessianMat (H₁ + H₂) = hessianMat H₁ + hessianMat H₂ := by
  ext i j
  simp [hessianMat_apply, QuadraticMap.polar_add]

/-- The Hessian matrix of the zero quadratic form is zero. -/
@[simp]
theorem hessianMat_zero (R : Type*) [CommRing R] :
    hessianMat (0 : QuadraticForm R (Fin 6 → R)) = 0 := by
  ext i j
  simp [QuadraticMap.polar]

/-- The Hessian matrix of `kleinG R` equals `bG R`. -/
@[simp]
theorem hessianMat_kleinG (R : Type*) [CommRing R] :
    hessianMat (kleinG R) = bG R :=
  toMatrix_polarBilin_kleinG R

/-- Characteristic-free symmetric upper-triangular coefficients `H_{ij}` of a quadratic form
`H : QuadraticForm R (Fin 6 → R)`, with `H_{ii} = H(e_i)` and `H_{ij} = polar H e_i e_j` for
`i ≠ j`. -/
def coeffUpper {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) (i j : Fin 6) : R :=
  if i = j then H (Pi.single i 1) else QuadraticMap.polar H (Pi.single i 1) (Pi.single j 1)

/-- Definitional unfolding of `coeffUpper`. -/
theorem coeffUpper_def {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) (i j : Fin 6) :
    coeffUpper H i j =
      if i = j then H (Pi.single i 1) else QuadraticMap.polar H (Pi.single i 1) (Pi.single j 1) :=
  rfl

/-- Diagonal upper-triangular coefficient `coeffUpper H i i` equals `H (Pi.single i 1)`. -/
@[simp]
theorem coeffUpper_diag {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) (i : Fin 6) :
    coeffUpper H i i = H (Pi.single i 1) := by
  simp [coeffUpper]

/-- Off-diagonal upper-triangular coefficient `coeffUpper H i j` equals the polar pairing
`QuadraticMap.polar H (Pi.single i 1) (Pi.single j 1)`. -/
theorem coeffUpper_of_ne {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    {i j : Fin 6} (h : i ≠ j) :
    coeffUpper H i j = QuadraticMap.polar H (Pi.single i 1) (Pi.single j 1) := by
  simp [coeffUpper, h]

/-- `coeffUpper H` is symmetric: `coeffUpper H j i = coeffUpper H i j`. -/
theorem coeffUpper_symm {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (i j : Fin 6) :
    coeffUpper H j i = coeffUpper H i j := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp [coeffUpper, hij, Ne.symm hij, QuadraticMap.polar_comm]

/-- Upper-triangular coefficients of the zero quadratic form vanish. -/
@[simp]
theorem coeffUpper_zero (R : Type*) [CommRing R] :
    coeffUpper (0 : QuadraticForm R (Fin 6 → R)) = 0 := by
  ext i j
  simp [coeffUpper, QuadraticMap.polar]

/-- Additivity of `coeffUpper`. -/
@[simp]
theorem coeffUpper_add {R : Type*} [CommRing R] (H₁ H₂ : QuadraticForm R (Fin 6 → R)) :
    coeffUpper (H₁ + H₂) = coeffUpper H₁ + coeffUpper H₂ := by
  ext i j
  simp only [coeffUpper, Pi.add_apply, add_apply, QuadraticMap.polar]
  split_ifs <;> ring

/-- Scalar linearity of `coeffUpper`. -/
@[simp]
theorem coeffUpper_smul {R : Type*} [CommRing R] (c : R) (H : QuadraticForm R (Fin 6 → R)) :
    coeffUpper (c • H) = c • coeffUpper H := by
  ext i j
  simp only [coeffUpper, smul_apply, Pi.smul_apply, smul_eq_mul, QuadraticMap.polar]
  split_ifs <;> ring

/-- Off the diagonal, `hessianMat H` agrees with `coeffUpper H`. -/
theorem hessianMat_eq_coeffUpper_of_ne {R : Type*} [CommRing R]
    (H : QuadraticForm R (Fin 6 → R)) {i j : Fin 6} (h : i ≠ j) :
    hessianMat H i j = coeffUpper H i j := by
  rw [hessianMat_apply, coeffUpper_of_ne H h]

/-- On the diagonal, `hessianMat H i i = 2 * coeffUpper H i i`. -/
theorem hessianMat_diag {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) (i : Fin 6) :
    hessianMat H i i = 2 * coeffUpper H i i := by
  rw [hessianMat_apply, coeffUpper_diag, QuadraticMap.polar_self, two_smul, two_mul]

/-- Reconstruct a quadratic form on `Fin 6 → R` from upper-triangular coefficients
`c i j` (`i ≤ j`) via `∑ i, ∑ j ∈ Finset.Ici i, c i j * z i * z j`. -/
def quadOfUpper {R : Type*} [CommRing R] (c : Fin 6 → Fin 6 → R) :
    QuadraticForm R (Fin 6 → R) :=
  ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, c i j • QuadraticMap.proj i j

/-- Definitional unfolding of `quadOfUpper`. -/
theorem quadOfUpper_def {R : Type*} [CommRing R] (c : Fin 6 → Fin 6 → R) :
    quadOfUpper c = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, c i j • QuadraticMap.proj i j :=
  rfl

/-- Pointwise evaluation of `quadOfUpper c`. -/
@[simp, grind =]
theorem quadOfUpper_apply {R : Type*} [CommRing R] (c : Fin 6 → Fin 6 → R) (z : Fin 6 → R) :
    quadOfUpper c z = ∑ i : Fin 6, ∑ j ∈ Finset.Ici i, c i j * z i * z j := by
  simp [quadOfUpper, smul_eq_mul, mul_assoc]

private theorem quadraticMap_sum_fin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticMap R M R) : ∀ {m : ℕ} (v : Fin m → M),
      Q (∑ i : Fin m, v i) =
        ∑ i : Fin m, (Q (v i) + ∑ j ∈ Finset.Ioi i, QuadraticMap.polar Q (v i) (v j))
  | 0, _ => by simp
  | m + 1, v => by
    have ih := quadraticMap_sum_fin Q (v ∘ Fin.succ)
    rw [Fin.sum_univ_succ, QuadraticMap.map_add Q (v 0) _]
    erw [ih]
    have hpol : QuadraticMap.polar Q (v 0) (∑ i : Fin m, v i.succ) =
        ∑ i : Fin m, QuadraticMap.polar Q (v 0) (v i.succ) := by
      simp only [← QuadraticMap.polarBilin_apply_apply, map_sum]
    have hIoi0 : Finset.Ioi (0 : Fin (m + 1)) = Finset.univ.map (Fin.succEmb m) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, Fin.coe_succEmb, true_and]
      exact ⟨fun hj ↦ ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ Fin.succ_pos k⟩
    have hIoiSucc (i : Fin m) : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb m) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
      refine ⟨fun hj ↦ ⟨j.pred (Fin.ne_zero_of_lt hj), ?_, Fin.succ_pred _ _⟩, ?_⟩
      · exact Fin.succ_lt_succ_iff.mp (by simpa [Fin.succ_pred] using hj)
      · rintro ⟨k, hk, rfl⟩
        exact Fin.succ_lt_succ_iff.mpr hk
    rw [hpol]
    conv_rhs =>
      rw [Fin.sum_univ_succ, hIoi0, Finset.sum_map]
    simp only [Fin.coe_succEmb, Function.comp_apply, hIoiSucc, Finset.sum_map,
      Finset.sum_add_distrib]
    ring

/-- Every quadratic form on `Fin 6 → R` is recovered from its upper-triangular coefficients
`coeffUpper H` over any commutative ring `R` (including characteristic `2`). -/
theorem quadOfUpper_coeffUpper {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    quadOfUpper (coeffUpper H) = H := by
  ext z
  rw [quadOfUpper_apply]
  have hz : z = ∑ i : Fin 6, z i • Pi.single i (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  conv_rhs => rw [hz, quadraticMap_sum_fin H]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hIci : Finset.Ici i = insert i (Finset.Ioi i) := by
    ext j
    simp [Finset.mem_Ici]
  have hi_not : i ∉ Finset.Ioi i := Finset.notMem_Ioi_self
  rw [hIci, Finset.sum_insert hi_not, H.map_smul, coeffUpper_diag]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
      coeffUpper_of_ne H hij]
    ring

private theorem sum_Ici_single_single {R : Type*} [CommRing R] (c : Fin 6 → Fin 6 → R)
    (hc : ∀ a b, c b a = c a b) (i j : Fin 6) :
    ∑ k : Fin 6, ∑ l ∈ Finset.Ici k,
        c k l * ((Pi.single i (1 : R) : Fin 6 → R) k * (Pi.single j (1 : R) : Fin 6 → R) l +
          (Pi.single i (1 : R) : Fin 6 → R) l * (Pi.single j (1 : R) : Fin 6 → R) k) =
      if i = j then 2 * c i i else c i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.ne, Pi.single_eq_of_ne hij.ne']
      · intro l _ hlj
        simp [Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hij.ne]
      · intro hjmem
        exact False.elim (hjmem (Finset.mem_Ici.mpr hij.le))
    · intro k _ hki
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        have hli : l ≠ i := fun h ↦ not_le_of_gt hij (Finset.mem_Ici.mp (h ▸ hl))
        simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hli]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    · simp
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp; ring
      · intro l _ hli
        simp [Pi.single_eq_of_ne hli]
      · simp
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Pi.single_eq_of_ne hki]
    · simp
  · simp only [hji.ne', ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne hji.ne, Pi.single_eq_of_ne hji.ne', hc i j]
      · intro l _ hli
        simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hji.ne]
      · intro himem
        exact False.elim (himem (Finset.mem_Ici.mpr hji.le))
    · intro k _ hkj
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      by_cases hki : k = i
      · subst hki
        have hlj : l ≠ j := fun h ↦ not_le_of_gt hji (Finset.mem_Ici.mp (h ▸ hl))
        simp [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hlj]
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    · simp

/-- If `c` is symmetric (`c j i = c i j`), then `coeffUpper (quadOfUpper c) = c`. -/
theorem coeffUpper_quadOfUpper {R : Type*} [CommRing R] {c : Fin 6 → Fin 6 → R}
    (hc : ∀ i j, c j i = c i j) :
    coeffUpper (quadOfUpper c) = c := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [coeffUpper_diag, quadOfUpper_apply, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · simp
    · intro k _ hki
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [Pi.single_eq_of_ne hki]
    · simp
  · rw [coeffUpper_of_ne _ hij]
    have hpol :
        QuadraticMap.polar (quadOfUpper c) (Pi.single i 1) (Pi.single j 1) =
          ∑ k : Fin 6, ∑ l ∈ Finset.Ici k,
            c k l * ((Pi.single i (1 : R) : Fin 6 → R) k * (Pi.single j (1 : R) : Fin 6 → R) l +
              (Pi.single i (1 : R) : Fin 6 → R) l * (Pi.single j (1 : R) : Fin 6 → R) k) := by
      simp only [QuadraticMap.polar, quadOfUpper_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hpol, sum_Ici_single_single c hc i j]
    simp only [hij, ↓reduceIte]

/-- Two quadratic forms on `Fin 6 → R` are equal if and only if their upper-triangular
coefficients `coeffUpper` agree. -/
theorem quad_ext_iff_coeffUpper_eq {R : Type*} [CommRing R]
    {H₁ H₂ : QuadraticForm R (Fin 6 → R)} :
    H₁ = H₂ ↔ coeffUpper H₁ = coeffUpper H₂ :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ by rw [← quadOfUpper_coeffUpper H₁, ← quadOfUpper_coeffUpper H₂, h]⟩

/-- Multivariate polynomial representation of a quadratic form `H : QuadraticForm R (Fin 6 → R)`
as `∑ i, ∑ j ∈ Finset.Ici i, C (coeffUpper H i j) * X i * X j`. -/
noncomputable def quadToMvPoly {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    MvPolynomial (Fin 6) R :=
  ∑ i : Fin 6, ∑ j ∈ Finset.Ici i,
    MvPolynomial.C (coeffUpper H i j) * MvPolynomial.X i * MvPolynomial.X j

/-- Definitional unfolding of `quadToMvPoly`. -/
theorem quadToMvPoly_def {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    quadToMvPoly H =
      ∑ i : Fin 6, ∑ j ∈ Finset.Ici i,
        MvPolynomial.C (coeffUpper H i j) * MvPolynomial.X i * MvPolynomial.X j :=
  rfl

/-- Evaluating `quadToMvPoly H` at `z : Fin 6 → R` recovers `H z`. -/
@[simp, grind =]
theorem eval_quadToMvPoly {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (z : Fin 6 → R) :
    MvPolynomial.eval z (quadToMvPoly H) = H z := by
  rw [quadToMvPoly_def, map_sum]
  simp_rw [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [← quadOfUpper_apply, quadOfUpper_coeffUpper]

/-- `quadToMvPoly H` is homogeneous of degree `2`. -/
theorem isHomogeneous_quadToMvPoly {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    (quadToMvPoly H).IsHomogeneous 2 := by
  rw [quadToMvPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
  have h1 : (MvPolynomial.C (coeffUpper H i j) * MvPolynomial.X i :
      MvPolynomial (Fin 6) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_C_mul_X _ _
  exact h1.mul (MvPolynomial.isHomogeneous_X R j)

/-- Second formal partial derivatives of `quadToMvPoly H` compute the Hessian matrix entries
`hessianMat H i j` over every commutative ring `R`. -/
theorem pderiv_pderiv_quadToMvPoly {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (i j : Fin 6) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j (quadToMvPoly H)) =
      MvPolynomial.C (hessianMat H i j) := by
  rw [quadToMvPoly_def, map_sum, map_sum]
  have hterm (k l : Fin 6) :
      MvPolynomial.pderiv i (MvPolynomial.pderiv j
        (MvPolynomial.C (coeffUpper H k l) * MvPolynomial.X k * MvPolynomial.X l)) =
        MvPolynomial.C (coeffUpper H k l *
          ((Pi.single i (1 : R) : Fin 6 → R) k * (Pi.single j (1 : R) : Fin 6 → R) l +
            (Pi.single i (1 : R) : Fin 6 → R) l * (Pi.single j (1 : R) : Fin 6 → R) k)) := by
    rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    simp only [MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  simp_rw [map_sum, hterm, ← map_sum, sum_Ici_single_single (coeffUpper H) (coeffUpper_symm H)]
  by_cases hij : i = j
  · subst hij
    rw [hessianMat_diag]
    simp
  · rw [hessianMat_eq_coeffUpper_of_ne H hij]
    simp [hij]

/-! ### 2. Base Change, Dual Quadratic Form, and Action Compatibility -/

/-- Base change of a quadratic form `H : QuadraticForm R (Fin 6 → R)` along a ring
homomorphism `φ : R →+* S`, mapping upper-triangular coefficients via `φ`. -/
def mapQuad {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) :
    QuadraticForm S (Fin 6 → S) :=
  quadOfUpper fun i j ↦ φ (coeffUpper H i j)

/-- Definitional unfolding of `mapQuad`. -/
theorem mapQuad_def {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) :
    mapQuad φ H = quadOfUpper fun i j ↦ φ (coeffUpper H i j) :=
  rfl

/-- Base change preserves `coeffUpper` entrywise. -/
@[simp]
theorem coeffUpper_mapQuad {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) (i j : Fin 6) :
    coeffUpper (mapQuad φ H) i j = φ (coeffUpper H i j) := by
  have hsymm : ∀ a b, φ (coeffUpper H b a) = φ (coeffUpper H a b) := fun a b ↦ by
    rw [coeffUpper_symm]
  exact congrFun (congrFun (coeffUpper_quadOfUpper hsymm) i) j

/-- Base change commutes entrywise with `hessianMat`. -/
theorem hessianMat_mapQuad {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) :
    hessianMat (mapQuad φ H) = (hessianMat H).map φ := by
  ext i j
  rw [Matrix.map_apply]
  by_cases hij : i = j
  · subst hij
    rw [hessianMat_diag, hessianMat_diag, coeffUpper_mapQuad, map_mul, map_ofNat]
  · rw [hessianMat_eq_coeffUpper_of_ne _ hij, hessianMat_eq_coeffUpper_of_ne _ hij,
      coeffUpper_mapQuad]

/-- Base change evaluation: `mapQuad φ H (φ ∘ z) = φ (H z)`. -/
theorem mapQuad_apply_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) (z : Fin 6 → R) :
    mapQuad φ H (φ ∘ z) = φ (H z) := by
  rw [mapQuad_def, quadOfUpper_apply]
  conv_rhs => rw [← quadOfUpper_coeffUpper H, quadOfUpper_apply]
  simp only [map_sum, map_mul, Function.comp_apply]

/-- Base change commutes with `quadToMvPoly`. -/
theorem map_quadToMvPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) :
    MvPolynomial.map φ (quadToMvPoly H) = quadToMvPoly (mapQuad φ H) := by
  rw [quadToMvPoly_def, quadToMvPoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [map_mul, MvPolynomial.map_C, MvPolynomial.map_X, coeffUpper_mapQuad]

/-- Base change sends the zero quadratic form to zero. -/
@[simp]
theorem mapQuad_zero {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapQuad φ (0 : QuadraticForm R (Fin 6 → R)) = 0 := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  simp

/-- Base change commutes with addition of quadratic forms. -/
@[simp]
theorem mapQuad_add {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H₁ H₂ : QuadraticForm R (Fin 6 → R)) :
    mapQuad φ (H₁ + H₂) = mapQuad φ H₁ + mapQuad φ H₂ := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  simp

/-- Base change commutes with scalar multiplication of quadratic forms. -/
@[simp]
theorem mapQuad_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : R) (H : QuadraticForm R (Fin 6 → R)) :
    mapQuad φ (c • H) = φ c • mapQuad φ H := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  simp

/-- Base change commutes with linear pullback along any `6 × 6` matrix `M`. -/
theorem mapQuad_comp_mulVecLin {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (H : QuadraticForm R (Fin 6 → R)) (M : Matrix (Fin 6) (Fin 6) R) :
    mapQuad φ (H.comp M.mulVecLin) = (mapQuad φ H).comp (M.map φ).mulVecLin := by
  have hcol (i : Fin 6) : (M.map φ) *ᵥ Pi.single i (1 : S) = φ ∘ (M *ᵥ Pi.single i (1 : R)) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply]
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  rw [coeffUpper_mapQuad]
  by_cases hij : i = j
  · subst hij
    simp only [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hcol,
      mapQuad_apply_comp]
  · simp only [coeffUpper_of_ne _ hij, QuadraticMap.polar, QuadraticMap.comp_apply,
      Matrix.mulVecLin_apply]
    have hadd :
        (M.map φ) *ᵥ (Pi.single i (1 : S) + Pi.single j 1) =
          φ ∘ (M *ᵥ (Pi.single i (1 : R) + Pi.single j 1)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hcol i, hcol j]
      ext k
      simp [Pi.add_apply, map_add]
    rw [hadd, hcol i, hcol j, mapQuad_apply_comp, mapQuad_apply_comp, mapQuad_apply_comp,
      map_sub, map_sub]

/-- Base change along `RingHom.id R` is the identity on quadratic forms. -/
@[simp]
theorem mapQuad_id {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    mapQuad (RingHom.id R) H = H := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  simp

/-- Functoriality of `mapQuad` under composition of ring homomorphisms. -/
theorem mapQuad_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ψ : S →+* T) (φ : R →+* S) (H : QuadraticForm R (Fin 6 → R)) :
    mapQuad (ψ.comp φ) H = mapQuad ψ (mapQuad φ H) := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  simp

/-- Base change preserves the Klein form `kleinG`. -/
@[simp]
theorem mapQuad_kleinG {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapQuad φ (kleinG R) = kleinG S := by
  rw [quad_ext_iff_coeffUpper_eq]
  ext i j
  rw [coeffUpper_mapQuad]
  fin_cases i <;> fin_cases j <;> simp [coeffUpper, polar_kleinG]

/-- The dual quadratic form `dualQuad H := H.comp (bG R).mulVecLin`. -/
def dualQuad {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    QuadraticForm R (Fin 6 → R) :=
  H.comp (bG R).mulVecLin

/-- Definitional unfolding of `dualQuad`. -/
theorem dualQuad_def {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    dualQuad H = H.comp (bG R).mulVecLin :=
  rfl

/-- `dualQuad` is an involution: `dualQuad (dualQuad H) = H`. -/
@[simp]
theorem dualQuad_dualQuad {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R)) :
    dualQuad (dualQuad H) = H := by
  ext z
  simp only [dualQuad_def, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    bG_mul_self, Matrix.one_mulVec]

/-- Explicit coordinate formula: `dualQuad H z = H ![z 5, -z 4, z 3, z 2, -z 1, z 0]`. -/
theorem dualQuad_apply {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (z : Fin 6 → R) :
    dualQuad H z = H ![z 5, -z 4, z 3, z 2, -z 1, z 0] := by
  rw [dualQuad_def, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, bG_mulVec]

/-- `kleinG R` is self-dual under `dualQuad`. -/
@[simp]
theorem dualQuad_kleinG (R : Type*) [CommRing R] :
    dualQuad (kleinG R) = kleinG R := by
  ext z
  rw [dualQuad_apply, kleinG_apply, kleinG_apply]
  simp
  ring

/-- Right composition of `wedge2` on quadratic forms corresponds to multiplication in
`Matrix (Fin 4) (Fin 4) R`. -/
theorem comp_wedge2_comp_wedge2 {R : Type*} [CommRing R] (H : QuadraticForm R (Fin 6 → R))
    (P Q : Matrix (Fin 4) (Fin 4) R) :
    (H.comp (wedge2 P).mulVecLin).comp (wedge2 Q).mulVecLin =
      H.comp (wedge2 (P * Q)).mulVecLin := by
  ext z
  simp [QuadraticMap.comp_apply, wedge2_mul, Matrix.mulVec_mulVec]

/-- Well-definedness of the twisted `GL_4` action on quadratic forms on `GL_4 × GL_4` products. -/
theorem det_inv_smul_comp_wedge2_mul {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P Q : GL (Fin 4) K) :
    ((P * Q).1.det)⁻¹ • H.comp (wedge2 (P * Q).1).mulVecLin =
      (Q.1.det)⁻¹ • ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin).comp
        (wedge2 Q.1).mulVecLin := by
  ext z
  simp only [smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
    Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, mul_inv, wedge2_mul, Matrix.mulVec_mulVec,
    smul_eq_mul]
  ring

/-- Scalar matrices in `GL_4(K)` act trivially under `P ↦ (det P)⁻¹ • H ∘ (wedge2 P)`,
yielding well-definedness on `PGL_4(K)`. -/
theorem det_inv_smul_comp_wedge2_scalar {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (u : Kˣ) (P : GL (Fin 4) K) :
    ((Matrix.GeneralLinearGroup.scalar (Fin 4) u * P).1.det)⁻¹ •
        H.comp (wedge2 (Matrix.GeneralLinearGroup.scalar (Fin 4) u * P).1).mulVecLin =
      (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin := by
  ext z
  have hmat :
      ((Matrix.GeneralLinearGroup.scalar (Fin 4) u * P : GL (Fin 4) K) :
          Matrix (Fin 4) (Fin 4) K) = u.1 • P.1 := by
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.smul_eq_diagonal_mul]
  change ((Matrix.GeneralLinearGroup.scalar (Fin 4) u * P : GL (Fin 4) K) :
      Matrix (Fin 4) (Fin 4) K).det⁻¹ •
      H.comp (wedge2 ((Matrix.GeneralLinearGroup.scalar (Fin 4) u * P : GL (Fin 4) K) :
        Matrix (Fin 4) (Fin 4) K)).mulVecLin z = _
  rw [hmat, Matrix.det_smul, Fintype.card_fin, wedge2_smul]
  simp only [smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    H.map_smul, smul_eq_mul, mul_inv]
  have hu : u.1 ≠ 0 := u.ne_zero
  field_simp

/-- Remark 3.2 action compatibility over any commutative ring `R` for `P : GL (Fin 4) R`. -/
theorem dualQuad_unitDet_inv_smul_comp_wedge2 {R : Type*} [CommRing R]
    (H : QuadraticForm R (Fin 6 → R)) (P : GL (Fin 4) R) :
    dualQuad (((P.det⁻¹ : Rˣ) : R) • H.comp (wedge2 P.1).mulVecLin) =
      P.1.det • (dualQuad H).comp (wedge2 (↑P⁻¹ : Matrix (Fin 4) (Fin 4) R)ᵀ).mulVecLin := by
  ext z
  rw [wedge2_inv_transpose]
  simp only [dualQuad_def, smul_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply]
  simp_rw [Matrix.mulVec_mulVec]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, bG_mul_self,
    Matrix.one_mul, Matrix.smul_mulVec, H.map_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← mul_assoc, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- **Remark 3.2 action compatibility** over a field `K`: for `P : GL (Fin 4) K`,
`dualQuad ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin) = ((↑P⁻¹)ᵀ.det)⁻¹ •
(dualQuad H).comp (wedge2 (↑P⁻¹)ᵀ).mulVecLin`. -/
theorem dualQuad_det_inv_smul_comp_wedge2 {K : Type*} [Field K]
    (H : QuadraticForm K (Fin 6 → K)) (P : GL (Fin 4) K) :
    dualQuad ((P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin) =
      ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ.det)⁻¹ •
        (dualQuad H).comp (wedge2 (↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ).mulVecLin := by
  have hdet : ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ.det)⁻¹ = P.1.det := by
    rw [Matrix.det_transpose, Matrix.GeneralLinearGroup.coe_inv, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, inv_inv]
  rw [hdet, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_inv_eq_inv_val]
  exact dualQuad_unitDet_inv_smul_comp_wedge2 H P

end QuadraticForms

/-! ### 3. Characteristic-`2` Separation Witness -/

section Witnesses

/-- Characteristic-`2` separation witness over `ZMod 2`: the diagonal quadratic form
`H(z) = z_0^2` has `coeffUpper H 0 0 = 1`, whereas `hessianMat H = 0` because `2 = 0` in
`ZMod 2`; `quadOfUpper (coeffUpper H) = H` still holds. -/
theorem witness_zmod_two_coeffUpper_vs_hessianMat :
    let H : QuadraticForm (ZMod 2) (Fin 6 → ZMod 2) :=
      QuadraticMap.proj (R := ZMod 2) (n := Fin 6) 0 0
    coeffUpper H 0 0 = 1 ∧ hessianMat H = 0 ∧ quadOfUpper (coeffUpper H) = H := by
  intro H
  refine ⟨by simp [coeffUpper, H], ?_, quadOfUpper_coeffUpper H⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [hessianMat_diag]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  · rw [hessianMat_eq_coeffUpper_of_ne H hij, coeffUpper_of_ne H hij]
    fin_cases i <;> fin_cases j <;> simp_all [H, QuadraticMap.polar]

end Witnesses

end Papers.arxiv_2309_06220
