module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00787.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat

/-!
# Decomposition of Multi-Dimensional Linear Fractional Maps

This module formalizes Section 3 (*Decomposition of Linear Fractional Maps*) of Michael R. Pilla,
*Linear Fractional Self-Maps of the Unit Ball in $\mathbb{C}^N$* (`arXiv:2310.00787`):

* Reflections (`LinearFractionalMap.reflection`, `LinearFractionalMap.IsReflection`),
  corresponding to transpositions in the homogeneous $(n + 1) \times (n + 1)$ matrix, together with
  explicit coordinate and domain formulas.
* Preservation of the distinguished boundary $\mathbb{T}^n$ of the unit polydisc by every
  reflection (`LinearFractionalMap.IsReflection.bijOn_polydiscDistinguishedBoundary`),
  contrasted with the uniqueness of unit-sphere inversion to $n = 1$
  (`LinearFractionalMap.swapLast_mapsTo_sphere_iff` and
  `LinearFractionalMap.exists_pole_on_sphere_of_norm_D_lt_norm_C`) and the existence of a pole on
  both the unit sphere and the polydisc frontier when $n \ge 2$.
* Multi-linear maps (`LinearFractionalMap.IsMultiLinear`), their equivalence with globally
  defined affine maps (`LinearFractionalMap.isMultiLinear_iff_affine`), and the fact that
  invertible upper-triangular homogeneous matrices yield multi-linear maps
  (`LinearFractionalMap.upperTriangular_isMultiLinear`).
* Bruhat factorization of any linear fractional map with invertible associated matrix into
  invertible multi-linear maps and reflections
  (`LinearFractionalMap.exists_factorization_multiLinear_or_reflection`) together with an open
  dense domain on which homogeneous matrix composition agrees with pointwise composition
  (`LinearFractionalMap.exists_open_dense_eqOn_foldr`).
* Concrete `Fin 2` non-vacuity witnesses on `examplePhi`.

## Main declarations

* `LinearFractionalMap.reflection`, `LinearFractionalMap.IsReflection`,
  `LinearFractionalMap.IsReflection.isUnit_matrix`.
* `polydiscDistinguishedBoundary`,
  `LinearFractionalMap.IsReflection.bijOn_polydiscDistinguishedBoundary`,
  `LinearFractionalMap.swapLast_mapsTo_sphere_iff`,
  `LinearFractionalMap.exists_pole_on_sphere_of_norm_D_lt_norm_C`,
  `LinearFractionalMap.single_mem_frontier_polydisc_and_notMem_domain_swapLast`.
* `LinearFractionalMap.IsMultiLinear`, `LinearFractionalMap.isMultiLinear_iff_affine`,
  `LinearFractionalMap.upperTriangular_isMultiLinear`.
* `LinearFractionalMap.exists_factorization_multiLinear_or_reflection`,
  `LinearFractionalMap.exists_open_dense_eqOn_foldr`.
* `examplePhi_factorization`, `examplePhi_explicit_factorization`.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`, Section 3, compiled text before
  `\end{document}` excluding the `\iffalse ... \fi` block):
  * Reflection definition: `LinearFractionalMap.reflection`, `LinearFractionalMap.IsReflection`.
  * Polydisc boundary preservation and $N = 1$ uniqueness of ball-sphere inversion:
    `polydiscDistinguishedBoundary`,
    `LinearFractionalMap.IsReflection.bijOn_polydiscDistinguishedBoundary`,
    `LinearFractionalMap.swapLast_mapsTo_sphere_iff`,
    `LinearFractionalMap.exists_pole_on_sphere_of_norm_D_lt_norm_C`.
  * Multi-linear map definition: `LinearFractionalMap.IsMultiLinear`,
    `LinearFractionalMap.isMultiLinear_iff_affine`.
  * Factorization theorem: `LinearFractionalMap.exists_factorization_multiLinear_or_reflection`,
    `LinearFractionalMap.exists_open_dense_eqOn_foldr`.

## Formalization Notes

* Every reflection maps the distinguished boundary
  $\mathbb{T}^n = \{z \in \mathbb{C}^n : \|z_i\| = 1\;\forall i\}$
  (`polydiscDistinguishedBoundary`) bijectively onto itself without poles, whereas for $n \ge 2$
  an inversion reflection `reflection i.castSucc (Fin.last n)` has a pole on the full topological
  frontier of the unit polydisc (and on the unit sphere) at `Pi.single j 1` for `j ≠ i`
  (`LinearFractionalMap.single_mem_frontier_polydisc_and_notMem_domain_swapLast`).
* The source definition of multi-linear map displays the $n = 2$ tuple
  $(\langle z, \alpha_1 \rangle + c_1, \langle z, \alpha_2 \rangle + c_2)$; here
  `LinearFractionalMap.IsMultiLinear` and `LinearFractionalMap.isMultiLinear_iff_affine`
  formulate the general $n$-coordinate affine definition with nonvanishing denominator
  (`φ.domain = Set.univ`, equivalently `φ.C = 0 ∧ φ.D ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2310_00787

open scoped Matrix

noncomputable section

namespace LinearFractionalMap

section MatrixFinHom

variable {n : ℕ}

/-- Injectivity of `LinearFractionalMap.matrixFin`. -/
theorem matrixFin_injective : Function.Injective (matrixFin : LinearFractionalMap n → _) :=
  fun φ ψ h ↦ by rw [← ofMatrixFin_matrixFin φ, ← ofMatrixFin_matrixFin ψ, h]

@[simp] theorem ofMatrixFin_one :
    ofMatrixFin (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = LinearFractionalMap.id n :=
  matrixFin_injective (by simp)

@[simp] theorem ofMatrixFin_mul (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ofMatrixFin (M * N) = (ofMatrixFin M).comp (ofMatrixFin N) :=
  matrixFin_injective (by simp)

@[simp] theorem comp_id (φ : LinearFractionalMap n) : φ.comp (LinearFractionalMap.id n) = φ :=
  matrixFin_injective (by simp)

@[simp] theorem id_comp (φ : LinearFractionalMap n) : (LinearFractionalMap.id n).comp φ = φ :=
  matrixFin_injective (by simp)

/-- Reconstructing an LFM from a product of $(n + 1) \times (n + 1)$ matrices agrees with `foldr`
composition of the reconstructed factors. -/
theorem ofMatrixFin_listProd (L : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) :
    ofMatrixFin L.prod =
      (L.map ofMatrixFin).foldr LinearFractionalMap.comp (LinearFractionalMap.id n) := by
  induction L with
  | nil => simp
  | cons M Ms ih => simp [ih]

@[simp] theorem isUnit_matrix_ofMatrixFin_iff (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    IsUnit (ofMatrixFin M).matrix ↔ IsUnit M := by
  rw [← isUnit_matrixFin_iff, matrixFin_ofMatrixFin]

end MatrixFinHom

section Reflections

variable {n : ℕ}

/-- Reflection LFM associated with the transposition matrix swapping homogeneous coordinates `i`
and `j` in `Fin (n + 1)`. -/
def reflection (i j : Fin (n + 1)) : LinearFractionalMap n :=
  ofMatrixFin ((Equiv.swap i j).permMatrix ℂ)

/-- Unfolded definition of `LinearFractionalMap.reflection`. -/
theorem reflection_def (i j : Fin (n + 1)) :
    reflection i j = ofMatrixFin ((Equiv.swap i j).permMatrix ℂ) := rfl

@[simp] theorem matrixFin_reflection (i j : Fin (n + 1)) :
    (reflection i j).matrixFin = (Equiv.swap i j).permMatrix ℂ :=
  matrixFin_ofMatrixFin _

theorem reflection_symm (i j : Fin (n + 1)) : reflection j i = reflection i j := by
  rw [reflection_def, reflection_def, Equiv.swap_comm]

@[simp] theorem reflection_self (i : Fin (n + 1)) :
    reflection i i = LinearFractionalMap.id n := by simp [reflection_def]

@[simp] theorem reflection_comp_self (i j : Fin (n + 1)) :
    (reflection i j).comp (reflection i j) = LinearFractionalMap.id n :=
  matrixFin_injective <| by
    rw [matrixFin_comp, matrixFin_reflection, matrixFin_id, ← Matrix.permMatrix_mul,
      Equiv.swap_mul_self, Matrix.permMatrix_one]

/-- Every reflection matrix `reflection i j` has an invertible associated matrix. -/
theorem isUnit_matrix_reflection (i j : Fin (n + 1)) : IsUnit (reflection i j).matrix := by
  rw [← isUnit_matrixFin_iff, matrixFin_reflection]
  refine ⟨⟨(Equiv.swap i j).permMatrix ℂ, (Equiv.swap i j).permMatrix ℂ, ?_, ?_⟩, rfl⟩
  all_goals rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]

/-- A linear fractional map is a **reflection** if its $(n + 1) \times (n + 1)$ homogeneous matrix
is the permutation matrix of a nontrivial transposition swapping two homogeneous coordinates. -/
def IsReflection (φ : LinearFractionalMap n) : Prop :=
  ∃ i j : Fin (n + 1), i ≠ j ∧ φ.matrixFin = (Equiv.swap i j).permMatrix ℂ

/-- Unfolded predicate definition of `LinearFractionalMap.IsReflection`. -/
theorem isReflection_def :
    (IsReflection : LinearFractionalMap n → Prop) =
      fun φ ↦ ∃ i j : Fin (n + 1), i ≠ j ∧ φ.matrixFin = (Equiv.swap i j).permMatrix ℂ := rfl

/-- Characterization of `IsReflection` in terms of `LinearFractionalMap.reflection`. -/
theorem isReflection_iff (φ : LinearFractionalMap n) :
    φ.IsReflection ↔ ∃ i j : Fin (n + 1), i ≠ j ∧ φ = reflection i j := by
  simp only [isReflection_def, reflection_def]
  exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, matrixFin_injective (by rw [h, matrixFin_ofMatrixFin])⟩,
    fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, by rw [h, matrixFin_ofMatrixFin]⟩⟩

@[simp]
theorem isReflection_reflection_iff (i j : Fin (n + 1)) :
    (reflection i j).IsReflection ↔ i ≠ j := by
  constructor
  · rintro ⟨a, b, hab, h⟩ rfl
    have h0 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) a b =
        ((Equiv.swap a b).permMatrix ℂ) a b := by
      have h' : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
          (Equiv.swap a b).permMatrix ℂ := by simpa using h
      exact congr_fun (congr_fun h' a) b
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hab] at h0
  · exact fun hij ↦ ⟨i, j, hij, matrixFin_reflection i j⟩

/-- `reflection i j` is a reflection whenever `i ≠ j`. -/
theorem isReflection_reflection {i j : Fin (n + 1)} (hij : i ≠ j) :
    (reflection i j).IsReflection :=
  (isReflection_reflection_iff i j).mpr hij

/-- Every reflection has an invertible associated matrix. -/
theorem IsReflection.isUnit_matrix {φ : LinearFractionalMap n} (hφ : φ.IsReflection) :
    IsUnit φ.matrix := by
  obtain ⟨i, j, _, rfl⟩ := (isReflection_iff φ).mp hφ
  exact isUnit_matrix_reflection i j

private lemma permMatrix_swap_apply {m : ℕ} (a b x y : Fin m) :
    ((Equiv.swap a b).permMatrix ℂ) x y = if Equiv.swap a b x = y then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- Denominator of a coordinate-swap reflection `reflection i.castSucc j.castSucc`. -/
theorem denom_reflection_castSucc (i j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    (reflection i.castSucc j.castSucc).denom z = 1 := by
  have hC : (reflection i.castSucc j.castSucc).C = 0 := by
    ext k
    have hk : starRingEnd ℂ ((reflection i.castSucc j.castSucc).C k) = 0 := by
      rw [← matrixFin_last_castSucc, matrixFin_reflection, permMatrix_swap_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne']
      simp [(Fin.castSucc_lt_last k).ne']
    have hk' := congrArg (starRingEnd ℂ) hk
    simpa using hk'
  have hD : (reflection i.castSucc j.castSucc).D = 1 := by
    rw [← matrixFin_last_last, matrixFin_reflection, permMatrix_swap_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last i).ne' (Fin.castSucc_lt_last j).ne']
    simp
  simp [denom_apply, hC, hD]

@[simp]
theorem domain_reflection_castSucc (i j : Fin n) :
    (reflection i.castSucc j.castSucc).domain = Set.univ := by
  ext z; simp only [mem_domain_iff, denom_reflection_castSucc, Set.mem_univ, iff_true]
  exact one_ne_zero

/-- Coordinate formula for the coordinate-swap reflection `reflection i.castSucc j.castSucc`. -/
theorem reflection_castSucc_apply (i j : Fin n) (z : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (reflection i.castSucc j.castSucc).apply z k = z (Equiv.swap i j k) := by
  have hsw (a : Fin n) :
      Equiv.swap i.castSucc j.castSucc a.castSucc = (Equiv.swap i j a).castSucc := by
    by_cases hai : a = i <;> by_cases haj : a = j <;> simp [Equiv.swap_apply_def, hai, haj]
  have hA : (reflection i.castSucc j.castSucc).A = (Equiv.swap i j).permMatrix ℂ := by
    ext a b
    rw [← matrixFin_castSucc_castSucc, matrixFin_reflection, permMatrix_swap_apply,
      permMatrix_swap_apply, hsw]
    simp [Fin.castSucc_inj]
  have hB : (reflection i.castSucc j.castSucc).B = 0 := by
    ext a
    rw [← matrixFin_castSucc_last, matrixFin_reflection, permMatrix_swap_apply, hsw]
    simp [(Fin.castSucc_lt_last _).ne]
  rw [apply_def, PiLp.smul_apply, denom_reflection_castSucc, inv_one, smul_eq_mul, one_mul,
    num_apply, PiLp.add_apply, hB, PiLp.zero_apply, add_zero]
  change ((reflection i.castSucc j.castSucc).A *ᵥ z.ofLp) k = z (Equiv.swap i j k)
  rw [hA, Matrix.permMatrix_mulVec, Function.comp_apply]

/-- Denominator of the inversion reflection `reflection i.castSucc (Fin.last n)`. -/
theorem denom_reflection_castSucc_last (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    (reflection i.castSucc (Fin.last n)).denom z = z i := by
  have hC : ∀ k : Fin n, (reflection i.castSucc (Fin.last n)).C k = if k = i then 1 else 0 := by
    intro k
    have hk : starRingEnd ℂ ((reflection i.castSucc (Fin.last n)).C k) =
        if k = i then 1 else 0 := by
      rw [← matrixFin_last_castSucc, matrixFin_reflection, permMatrix_swap_apply,
        Equiv.swap_apply_right]
      simp [Fin.castSucc_inj, eq_comm]
    have hk' := congrArg (starRingEnd ℂ) hk
    by_cases hki : k = i <;> simpa [hki] using hk'
  have hD : (reflection i.castSucc (Fin.last n)).D = 0 := by
    rw [← matrixFin_last_last, matrixFin_reflection, permMatrix_swap_apply, Equiv.swap_apply_right]
    simp [(Fin.castSucc_lt_last i).ne]
  rw [denom_apply, hD, add_zero, PiLp.inner_apply]
  simp [hC]

/-- Domain membership characterization for `reflection i.castSucc (Fin.last n)`. -/
theorem mem_domain_reflection_castSucc_last_iff (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    z ∈ (reflection i.castSucc (Fin.last n)).domain ↔ z i ≠ 0 := by
  rw [mem_domain_iff, denom_reflection_castSucc_last]

/-- Domain of the inversion reflection `reflection i.castSucc (Fin.last n)`. -/
theorem domain_reflection_castSucc_last (i : Fin n) :
    (reflection i.castSucc (Fin.last n)).domain = {z | z i ≠ 0} := by
  ext z
  exact mem_domain_reflection_castSucc_last_iff i z

/-- Coordinate formula for the inversion reflection `reflection i.castSucc (Fin.last n)`. -/
theorem reflection_castSucc_last_apply (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (reflection i.castSucc (Fin.last n)).apply z k =
      if k = i then (z i)⁻¹ else z k / z i := by
  have hB : ∀ a : Fin n, (reflection i.castSucc (Fin.last n)).B a = if a = i then 1 else 0 := by
    intro a
    rw [← matrixFin_castSucc_last, matrixFin_reflection, permMatrix_swap_apply]
    by_cases hai : a = i
    · subst hai; simp
    · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hai)
        (Fin.castSucc_lt_last a).ne, (Fin.castSucc_lt_last a).ne, hai]
  have hA : ∀ a b : Fin n, (reflection i.castSucc (Fin.last n)).A a b =
      if a = i then 0 else if a = b then 1 else 0 := by
    intro a b
    rw [← matrixFin_castSucc_castSucc, matrixFin_reflection, permMatrix_swap_apply]
    by_cases hai : a = i
    · subst hai; simp [(Fin.castSucc_lt_last b).ne']
    · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_inj.ne.mpr hai)
        (Fin.castSucc_lt_last a).ne, Fin.castSucc_inj, hai]
  rw [apply_def, PiLp.smul_apply, denom_reflection_castSucc_last, num_apply, PiLp.add_apply,
    smul_eq_mul]
  change (z i)⁻¹ * (((reflection i.castSucc (Fin.last n)).A *ᵥ z.ofLp) k +
    (reflection i.castSucc (Fin.last n)).B k) = _
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hA, hB]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, div_eq_inv_mul]

end Reflections

end LinearFractionalMap

section PolydiscAndSphere

/-- Distinguished boundary $\mathbb{T}^n = \{z \in \mathbb{C}^n : \|z_i\| = 1\;\forall i\}$ of the
unit polydisc in `EuclideanSpace ℂ (Fin n)`. -/
def polydiscDistinguishedBoundary (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ∀ i : Fin n, ‖z i‖ = 1}

/-- Unfolded set definition of `polydiscDistinguishedBoundary`. -/
theorem polydiscDistinguishedBoundary_def (n : ℕ) :
    polydiscDistinguishedBoundary n = {z | ∀ i : Fin n, ‖z i‖ = 1} := rfl

@[simp]
theorem mem_polydiscDistinguishedBoundary_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ polydiscDistinguishedBoundary n ↔ ∀ i : Fin n, ‖z i‖ = 1 := Iff.rfl

namespace LinearFractionalMap

private lemma reflection_castSucc_bijOn_polydisc {n : ℕ} (i j : Fin n) :
    polydiscDistinguishedBoundary n ⊆ (reflection i.castSucc j.castSucc).domain ∧
      Set.BijOn (reflection i.castSucc j.castSucc).apply
        (polydiscDistinguishedBoundary n) (polydiscDistinguishedBoundary n) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · exact fun z hz k ↦ by
      rw [mem_polydiscDistinguishedBoundary_iff] at hz; rw [reflection_castSucc_apply]
      exact hz (Equiv.swap i j k)
  · exact (injOn_domain_of_isUnit_matrix (isUnit_matrix_reflection _ _)).mono (by simp)
  · intro w hw
    refine ⟨(reflection i.castSucc j.castSucc).apply w, ?_, ?_⟩
    · exact fun k ↦ by rw [reflection_castSucc_apply]; exact hw (Equiv.swap i j k)
    · ext k; simp [reflection_castSucc_apply]

private lemma reflection_castSucc_last_bijOn_polydisc {n : ℕ} (i : Fin n) :
    polydiscDistinguishedBoundary n ⊆ (reflection i.castSucc (Fin.last n)).domain ∧
      Set.BijOn (reflection i.castSucc (Fin.last n)).apply
        (polydiscDistinguishedBoundary n) (polydiscDistinguishedBoundary n) := by
  have hsub : polydiscDistinguishedBoundary n ⊆ (reflection i.castSucc (Fin.last n)).domain := by
    intro z hz; rw [mem_domain_reflection_castSucc_last_iff]
    exact norm_ne_zero_iff.mp (by rw [hz i]; exact one_ne_zero)
  refine ⟨hsub, ⟨?_, ?_, ?_⟩⟩
  · intro z hz k
    rw [mem_polydiscDistinguishedBoundary_iff] at hz; rw [reflection_castSucc_last_apply]
    split_ifs <;> simp [hz i, hz k]
  · exact (injOn_domain_of_isUnit_matrix (isUnit_matrix_reflection _ _)).mono hsub
  · intro w hw
    have hw_ne : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw i]; exact one_ne_zero)
    refine ⟨(reflection i.castSucc (Fin.last n)).apply w, ?_, ?_⟩
    · intro k; rw [reflection_castSucc_last_apply]; split_ifs <;> simp [hw i, hw k]
    · ext k
      by_cases hki : k = i
      · subst hki; simp [reflection_castSucc_last_apply]
      · have hwi : (reflection i.castSucc (Fin.last n)).apply w i = (w i)⁻¹ := by
          simp [reflection_castSucc_last_apply]
        have hwk : (reflection i.castSucc (Fin.last n)).apply w k = w k / w i := by
          simp [reflection_castSucc_last_apply, hki]
        rw [reflection_castSucc_last_apply]; split_ifs
        rw [hwk, hwi, div_inv_eq_mul, div_mul_cancel₀ _ hw_ne]

/-- Every reflection is pole-free on the distinguished boundary `polydiscDistinguishedBoundary n`
and maps it bijectively onto itself. -/
theorem IsReflection.bijOn_polydiscDistinguishedBoundary {n : ℕ} {φ : LinearFractionalMap n}
    (hφ : φ.IsReflection) :
    polydiscDistinguishedBoundary n ⊆ φ.domain ∧
      Set.BijOn φ.apply (polydiscDistinguishedBoundary n) (polydiscDistinguishedBoundary n) := by
  obtain ⟨a, b, hab, rfl⟩ := (isReflection_iff φ).mp hφ
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact absurd rfl hab
    | cast j => rw [reflection_symm]; exact reflection_castSucc_last_bijOn_polydisc j
  | cast i =>
    induction b using Fin.lastCases with
    | last => exact reflection_castSucc_last_bijOn_polydisc i
    | cast j => exact reflection_castSucc_bijOn_polydisc i j

private lemma norm_toLp_single_one {n : ℕ} (j : Fin n) :
    ‖WithLp.toLp 2 (Pi.single j 1 : Fin n → ℂ)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp [Pi.single_apply, apply_ite norm]

/-- For distinct coordinates `j ≠ i`, the standard basis vector `Pi.single j 1` lies on the
Euclidean unit sphere `Metric.sphere 0 1` and outside the domain of the inversion reflection
`reflection i.castSucc (Fin.last n)`. -/
theorem single_mem_sphere_and_notMem_domain_swapLast {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    WithLp.toLp 2 (Pi.single j 1 : Fin n → ℂ) ∈
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      WithLp.toLp 2 (Pi.single j 1 : Fin n → ℂ) ∉
        (reflection i.castSucc (Fin.last n)).domain := by
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_toLp_single_one]
  · rw [mem_domain_reflection_castSucc_last_iff, not_not]
    change (Pi.single j 1 : Fin n → ℂ) i = 0
    exact Pi.single_eq_of_ne hij.symm _

/-- For distinct coordinates `j ≠ i`, the standard basis vector `Pi.single j 1` lies on the
topological boundary `frontier (Metric.ball (0 : Fin n → ℂ) 1)` of the unit polydisc and outside
the domain of the inversion reflection `reflection i.castSucc (Fin.last n)`. -/
theorem single_mem_frontier_polydisc_and_notMem_domain_swapLast {n : ℕ} {i j : Fin n}
    (hij : j ≠ i) :
    Pi.single j (1 : ℂ) ∈ frontier (Metric.ball (0 : Fin n → ℂ) 1) ∧
      WithLp.toLp 2 (Pi.single j 1 : Fin n → ℂ) ∉
        (reflection i.castSucc (Fin.last n)).domain := by
  refine ⟨?_, (single_mem_sphere_and_notMem_domain_swapLast hij).2⟩
  rw [frontier_ball (0 : Fin n → ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right,
    Pi.norm_single, norm_one]

/-- An inversion reflection `reflection i.castSucc (Fin.last n)` is pole-free on the Euclidean
unit sphere and maps it into itself if and only if `n = 1`. -/
theorem swapLast_mapsTo_sphere_iff {n : ℕ} (i : Fin n) :
    (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆
          (reflection i.castSucc (Fin.last n)).domain ∧
        Set.MapsTo (reflection i.castSucc (Fin.last n)).apply
          (Metric.sphere 0 1) (Metric.sphere 0 1)) ↔
      n = 1 := by
  constructor
  · rintro ⟨hdom, _⟩
    by_contra hn
    have hnpos : 0 < n := Fin.pos i
    have htwo : 2 ≤ n := by omega
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr htwo
    obtain ⟨j, hj⟩ := exists_ne i
    have hsing := single_mem_sphere_and_notMem_domain_swapLast (i := i) hj
    exact hsing.2 (hdom hsing.1)
  · intro hn
    subst hn
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hdom : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆
        (reflection (0 : Fin 1).castSucc (Fin.last 1)).domain := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one,
        Real.sqrt_sq (norm_nonneg _)] at hz
      rw [mem_domain_reflection_castSucc_last_iff]
      exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    refine ⟨hdom, fun z hz ↦ ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_one,
      Real.sqrt_sq (norm_nonneg _)] at hz ⊢
    rw [reflection_castSucc_last_apply]
    simp [hz]

/-- In dimension $n \ge 2$, any linear fractional map with a pole in the open unit ball
(`‖φ.D‖ < ‖φ.C‖`) also has a pole on the unit sphere `Metric.sphere 0 1`; consequently, inversion
of the unit ball onto its exterior without poles on the sphere is unique to $n = 1$. -/
theorem exists_pole_on_sphere_of_norm_D_lt_norm_C {n : ℕ} (hn : 2 ≤ n)
    {φ : LinearFractionalMap n} (hDC : ‖φ.D‖ < ‖φ.C‖) :
    ∃ z ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, z ∉ φ.domain := by
  classical
  have hC_pos : 0 < ‖φ.C‖ := lt_of_le_of_lt (norm_nonneg _) hDC
  have hC_ne : φ.C ≠ 0 := norm_pos_iff.mp hC_pos
  have hC_coord : ∃ i : Fin n, φ.C i ≠ 0 := by
    by_contra hall; push Not at hall; exact hC_ne (by ext k; exact hall k)
  obtain ⟨i, hi⟩ := hC_coord
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j, hji⟩ := exists_ne i
  let v₀ : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun k ↦ if k = i then starRingEnd ℂ (φ.C j)
      else if k = j then -(starRingEnd ℂ (φ.C i)) else 0)
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hj : v₀ j = 0 := congr_arg (fun x : EuclideanSpace ℂ (Fin n) ↦ x j) h0
    simp [v₀, hji, hi] at hj
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hv₀_orth : inner ℂ φ.C v₀ = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_add i j hji.symm (by
      intro k _ h; simp [v₀, h.1, h.2]) (fun h ↦ (h (Finset.mem_univ i)).elim)
      (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [v₀, hji, mul_comm]
  let v : EuclideanSpace ℂ (Fin n) := ((‖v₀‖ : ℝ) : ℂ)⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hv₀_pos.le, inv_mul_cancel₀ hv₀_pos.ne']
  have hv_orth : inner ℂ φ.C v = 0 := by rw [inner_smul_right, hv₀_orth, mul_zero]
  let z₀ : EuclideanSpace ℂ (Fin n) := -(φ.D / ((‖φ.C‖ : ℝ) : ℂ) ^ 2) • φ.C
  have hC_neC : ((‖φ.C‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  have hz₀_norm : ‖z₀‖ = ‖φ.D‖ / ‖φ.C‖ := by
    simp only [z₀, norm_neg, norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    field_simp [hC_pos.ne']
  have hz₀_lt : ‖z₀‖ < 1 := by rw [hz₀_norm]; exact (div_lt_one hC_pos).mpr hDC
  have hz₀_den : φ.denom z₀ = 0 := by
    rw [denom_apply]; simp [z₀, inner_smul_right, inner_self_eq_norm_sq_to_K, hC_neC]
  have hz₀_orth : inner ℂ z₀ v = 0 := by
    simp [z₀, inner_neg_left, inner_smul_left, hv_orth]
  let r : ℝ := Real.sqrt (1 - ‖z₀‖ ^ 2)
  have hr_sq : r ^ 2 = 1 - ‖z₀‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z₀])
  let z : EuclideanSpace ℂ (Fin n) := z₀ + (r : ℂ) • v
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = 1 := by
      have hre : (inner ℂ z z).re = ‖z‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hz₀_re : (inner ℂ z₀ z₀).re = ‖z₀‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hv_re : (inner ℂ v v).re = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hv_norm]; norm_num
      have hvz₀ : inner ℂ v z₀ = 0 := by rw [← inner_conj_symm, hz₀_orth, map_zero]
      rw [← hre]
      simp only [z, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hz₀_orth, hvz₀, mul_zero, add_zero, zero_add, Complex.add_re, hz₀_re,
        Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, hr_sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, hv_re]
      ring
    nlinarith [norm_nonneg z]
  · rw [mem_domain_iff, not_not]
    dsimp only [z]
    rw [denom_apply, inner_add_right,
      show inner ℂ φ.C ((r : ℂ) • v) = 0 by rw [inner_smul_right, hv_orth, mul_zero],
      add_zero, ← denom_apply]
    exact hz₀_den

end LinearFractionalMap

end PolydiscAndSphere

namespace LinearFractionalMap

section MultiLinear

variable {n : ℕ}

/-- A linear fractional map `φ` is **multi-linear** (a globally defined complex affine map) when
its denominator has vanishing linear part (`φ.C = 0`) and nonvanishing constant term
(`φ.D ≠ 0`). -/
def IsMultiLinear (φ : LinearFractionalMap n) : Prop :=
  φ.C = 0 ∧ φ.D ≠ 0

/-- Unfolded predicate definition of `LinearFractionalMap.IsMultiLinear`. -/
theorem isMultiLinear_def :
    (IsMultiLinear : LinearFractionalMap n → Prop) = fun φ ↦ φ.C = 0 ∧ φ.D ≠ 0 := rfl

@[simp] theorem isMultiLinear_iff (φ : LinearFractionalMap n) :
    φ.IsMultiLinear ↔ φ.C = 0 ∧ φ.D ≠ 0 := Iff.rfl

/-- A multi-linear map has full domain `Set.univ`. -/
theorem IsMultiLinear.domain_eq_univ {φ : LinearFractionalMap n} (hφ : φ.IsMultiLinear) :
    φ.domain = Set.univ := by ext z; simp [hφ.1, hφ.2]

private lemma isMultiLinear_iff_domain_eq_univ (φ : LinearFractionalMap n) :
    φ.IsMultiLinear ↔ φ.domain = Set.univ := by
  refine ⟨IsMultiLinear.domain_eq_univ, fun hdom ↦ ?_⟩
  have hD : φ.D ≠ 0 := by
    have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ φ.domain := hdom.symm ▸ Set.mem_univ _
    simpa using h0
  refine ⟨?_, hD⟩
  by_contra hC
  have hC_pos : 0 < ‖φ.C‖ := norm_pos_iff.mpr hC
  have hC_ne : ((‖φ.C‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  let z : EuclideanSpace ℂ (Fin n) := -(φ.D / ((‖φ.C‖ : ℝ) : ℂ) ^ 2) • φ.C
  have hz_mem : z ∈ φ.domain := hdom.symm ▸ Set.mem_univ _
  rw [mem_domain_iff, denom_apply] at hz_mem
  apply hz_mem; simp [z, inner_smul_right, inner_self_eq_norm_sq_to_K, hC_ne]

/-- A linear fractional map is multi-linear if and only if its domain is all of $\mathbb{C}^n$
and its evaluation has the affine form `i ↦ inner ℂ (α i) z + c i`. -/
theorem isMultiLinear_iff_affine (φ : LinearFractionalMap n) :
    φ.IsMultiLinear ↔
      φ.domain = Set.univ ∧
        ∃ (α : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ),
          ∀ z i, φ.apply z i = inner ℂ (α i) z + c i := by
  constructor
  · intro hφ
    refine ⟨hφ.domain_eq_univ, fun i ↦ WithLp.toLp 2 (fun j ↦ starRingEnd ℂ (φ.D⁻¹ * φ.A i j)),
      fun i ↦ φ.D⁻¹ * φ.B i, fun z i ↦ ?_⟩
    rw [apply_def, PiLp.smul_apply, denom_apply, hφ.1, inner_zero_left, zero_add, num_apply,
      PiLp.add_apply, smul_eq_mul, PiLp.inner_apply]
    change φ.D⁻¹ * ((φ.A *ᵥ z.ofLp) i + φ.B i) = _
    rw [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring
  · exact fun ⟨hdom, _⟩ ↦ (isMultiLinear_iff_domain_eq_univ φ).mpr hdom

/-- Every invertible upper-triangular matrix in `GL (Fin (n + 1)) ℂ` induces a multi-linear
linear fractional map via `ofMatrixFin`. -/
theorem upperTriangular_isMultiLinear {g : GL (Fin (n + 1)) ℂ}
    (hg : g ∈ TauCeti.upperTriangularGroup (Fin (n + 1)) ℂ) :
    IsMultiLinear (ofMatrixFin (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) := by
  rw [isMultiLinear_iff]
  refine ⟨?_, ?_⟩
  · ext j
    have hj : starRingEnd ℂ
        ((ofMatrixFin (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).C j) = 0 := by
      rw [← matrixFin_last_castSucc, matrixFin_ofMatrixFin]
      exact (TauCeti.UpperTriangularGroup.mem_iff.mp hg) (Fin.castSucc_lt_last j)
    have hj' := congrArg (starRingEnd ℂ) hj; simpa using hj'
  · rw [← matrixFin_last_last, matrixFin_ofMatrixFin,
      ← TauCeti.UpperTriangularGroup.diag_apply_val ⟨g, hg⟩ (Fin.last n)]
    exact Units.ne_zero _

end MultiLinear

section BruhatFactorization

variable {n : ℕ}

private lemma exists_swap_list_permMatrix {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∃ swaps : List (Fin m × Fin m),
      (∀ p ∈ swaps, p.1 ≠ p.2) ∧
        σ.permMatrix ℂ = (swaps.map fun p ↦ (Equiv.swap p.1 p.2).permMatrix ℂ).prod := by
  refine σ.swap_induction_on ⟨[], fun _ hp ↦ by simp at hp, by simp⟩ fun π i j hij ih ↦ ?_
  rcases ih with ⟨swaps, hne, hprod⟩
  refine ⟨swaps ++ [(i, j)], fun p hp ↦ ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hne p hp
    · exact hij
  · rw [Matrix.permMatrix_mul, hprod, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

/-- **Bruhat Factorization Theorem**: every linear fractional map on $\mathbb{C}^n$ with
invertible associated matrix factors in homogeneous matrix composition as a finite product of
invertible multi-linear maps and reflections. -/
theorem exists_factorization_multiLinear_or_reflection (φ : LinearFractionalMap n)
    (hφ : IsUnit φ.matrix) :
    ∃ factors : List (LinearFractionalMap n),
      (∀ ψ ∈ factors, IsUnit ψ.matrix ∧ (IsMultiLinear ψ ∨ IsReflection ψ)) ∧
        φ = factors.foldr LinearFractionalMap.comp (LinearFractionalMap.id n) := by
  have hφ_fin : IsUnit φ.matrixFin := (isUnit_matrixFin_iff φ).mpr hφ
  let g : GL (Fin (n + 1)) ℂ := hφ_fin.unit
  have hg_coe : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = φ.matrixFin := IsUnit.unit_spec _
  obtain ⟨τ, hτ⟩ := TauCeti.exists_mem_doubleCoset_permutationGL g
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hτ
  obtain ⟨swaps, hswaps_ne, hswaps_prod⟩ := exists_swap_list_permMatrix τ⁻¹
  have hτ_mat : (TauCeti.permutationGL (k := ℂ) τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      (swaps.map fun p ↦ (Equiv.swap p.1 p.2).permMatrix ℂ).prod := by
    rw [TauCeti.permutationGL_coe, hswaps_prod]
  let matList : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
    [(x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)] ++
      swaps.map (fun p ↦ (Equiv.swap p.1 p.2).permMatrix ℂ) ++
      [(y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)]
  refine ⟨matList.map ofMatrixFin, ?_, ?_⟩
  · intro ψ hψ
    simp only [matList, List.map_append, List.map_cons, List.map_nil, List.map_map,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hψ
    rcases hψ with (rfl | ⟨p, hp, rfl⟩) | rfl
    · exact ⟨(isUnit_matrix_ofMatrixFin_iff _).mpr x.isUnit,
        Or.inl (upperTriangular_isMultiLinear hx)⟩
    · exact ⟨isUnit_matrix_reflection p.1 p.2,
        Or.inr (isReflection_reflection (hswaps_ne p hp))⟩
    · exact ⟨(isUnit_matrix_ofMatrixFin_iff _).mpr y.isUnit,
        Or.inl (upperTriangular_isMultiLinear hy)⟩
  · rw [← ofMatrixFin_listProd]
    have hprod : matList.prod = φ.matrixFin := by
      simp only [matList, List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← hτ_mat]
      rw [← Units.val_mul, ← Units.val_mul, ← hxy, hg_coe]
    rw [hprod, ofMatrixFin_matrixFin]

private lemma continuous_denom (φ : LinearFractionalMap n) : Continuous φ.denom := by
  have h : φ.denom = fun z ↦ inner ℂ φ.C z + φ.D := funext fun z ↦ denom_apply φ z
  rw [h]; exact (continuous_const.inner continuous_id).add continuous_const

private lemma continuous_num (φ : LinearFractionalMap n) : Continuous φ.num := by
  have h : φ.num = fun z ↦ WithLp.toLp 2 (fun i ↦ ∑ j, φ.A i j * z j) + φ.B := by
    funext z; ext i; simp [num_apply, Matrix.mulVec, dotProduct]
  rw [h]
  refine Continuous.add ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℂ)).comp
    (continuous_pi fun i ↦ ?_)) continuous_const
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuous_const]) ?_
  intro a s ha ih; simp only [Finset.sum_insert ha]
  exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℂ) a)).add ih

private lemma continuousOn_apply (φ : LinearFractionalMap n) : ContinuousOn φ.apply φ.domain := by
  have h : φ.apply = fun z ↦ (φ.denom z)⁻¹ • φ.num z := funext fun z ↦ apply_def φ z
  rw [h]
  exact ((continuous_denom φ).continuousOn.inv₀ (fun _ hz ↦ hz)).smul
    (continuous_num φ).continuousOn

private lemma dense_domain_of_isUnit_matrix {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix) :
    Dense φ.domain := by
  have hCD : φ.C ≠ 0 ∨ φ.D ≠ 0 := by
    by_contra hboth; push Not at hboth
    obtain ⟨u, hu⟩ := hφ
    have hmul : φ.matrix * ((u⁻¹ : (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)ˣ) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) = 1 := by rw [← hu]; exact Units.mul_inv u
    have h1 : (φ.matrix * ((u⁻¹ : (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)ˣ) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)) (Sum.inr ()) (Sum.inr ()) = 1 := by
      rw [hmul, Matrix.one_apply_eq]
    have h0 : (φ.matrix * ((u⁻¹ : (Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)ˣ) :
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ)) (Sum.inr ()) (Sum.inr ()) = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      intro k _
      rcases k with k | ⟨⟩
      · have hCk : φ.matrix (Sum.inr ()) (Sum.inl k) = 0 := by simp [matrix_def, hboth.1]
        rw [hCk, zero_mul]
      · have hDk : φ.matrix (Sum.inr ()) (Sum.inr ()) = 0 := by simp [matrix_def, hboth.2]
        rw [hDk, zero_mul]
    rw [h0] at h1; exact zero_ne_one h1
  by_cases hC : φ.C = 0
  · have hD : φ.D ≠ 0 := hCD.resolve_left (not_not.mpr hC)
    have hdom : φ.domain = Set.univ := ((isMultiLinear_iff φ).mpr ⟨hC, hD⟩).domain_eq_univ
    rw [hdom]
    exact dense_univ
  · rw [Metric.dense_iff]
    intro z ε hε
    by_cases hz : z ∈ φ.domain
    · exact ⟨z, Metric.mem_ball_self hε, hz⟩
    · have hz0 : φ.denom z = 0 := not_not.mp (by simpa [mem_domain_iff] using hz)
      have hC_pos : 0 < ‖φ.C‖ := norm_pos_iff.mpr hC
      let t : ℝ := ε / (2 * ‖φ.C‖)
      have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hC_pos)
      let w : EuclideanSpace ℂ (Fin n) := z + (t : ℂ) • φ.C
      refine ⟨w, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, show w - z = (t : ℂ) • φ.C by simp [w],
          norm_smul, Complex.norm_of_nonneg ht_pos.le]
        have hmul : t * ‖φ.C‖ = ε / 2 := by
          dsimp [t]
          field_simp [hC_pos.ne']
        rw [hmul]
        linarith
      · rw [mem_domain_iff, denom_apply, inner_add_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, add_right_comm, ← denom_apply, hz0, zero_add]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne')
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hC_pos.ne'))

private lemma isOpen_and_dense_preimage_domain {φ : LinearFractionalMap n}
    (hφ : IsUnit φ.matrix) {V : Set (EuclideanSpace ℂ (Fin n))}
    (hV_open : IsOpen V) (hV_dense : Dense V) :
    IsOpen (φ.domain ∩ φ.apply ⁻¹' V) ∧ Dense (φ.domain ∩ φ.apply ⁻¹' V) := by
  refine ⟨(continuousOn_apply φ).isOpen_inter_preimage (isOpen_domain φ) hV_open, ?_⟩
  rw [dense_iff_inter_open]
  intro O hO_open ⟨z₀, hz₀⟩
  obtain ⟨z₁, hz₁_O, hz₁_dom⟩ :=
    (dense_domain_of_isUnit_matrix hφ).inter_open_nonempty O hO_open ⟨z₀, hz₀⟩
  let O' : Set (EuclideanSpace ℂ (Fin n)) := φ.inv.domain ∩ φ.inv.apply ⁻¹' (O ∩ φ.domain)
  have hO'_open : IsOpen O' :=
    (continuousOn_apply φ.inv).isOpen_inter_preimage (isOpen_domain φ.inv)
      (hO_open.inter (isOpen_domain φ))
  have hw₀ : φ.apply z₁ ∈ O' := by
    have hinv := apply_inv_left hφ hz₁_dom
    exact ⟨hinv.1, by simpa [hinv.2] using ⟨hz₁_O, hz₁_dom⟩⟩
  obtain ⟨w, ⟨hw_inv_dom, hinv_w_mem⟩, hw_V⟩ :=
    hV_dense.inter_open_nonempty O' hO'_open ⟨φ.apply z₁, hw₀⟩
  have hright := apply_inv_right hφ hw_inv_dom
  exact ⟨φ.inv.apply w, hinv_w_mem.1, hright.1, by simpa [hright.2] using hw_V⟩

private lemma isUnit_matrix_foldr (factors : List (LinearFractionalMap n))
    (hfactors : ∀ ψ ∈ factors, IsUnit ψ.matrix) :
    IsUnit (factors.foldr LinearFractionalMap.comp (LinearFractionalMap.id n)).matrix := by
  induction factors with
  | nil =>
    simp only [List.foldr_nil, matrix_id]
    exact isUnit_one
  | cons ψ rest ih =>
    simp only [List.foldr_cons, matrix_comp]
    exact (hfactors ψ (by simp)).mul (ih fun χ hχ ↦ hfactors χ (by simp [hχ]))

/-- For any finite list of invertible LFMs, there is an open dense subset of
`EuclideanSpace ℂ (Fin n)` contained in the domain of the composite LFM on which the homogeneous
matrix composition agrees with pointwise function composition. -/
theorem exists_open_dense_eqOn_foldr (factors : List (LinearFractionalMap n))
    (hfactors : ∀ ψ ∈ factors, IsUnit ψ.matrix) :
    ∃ U : Set (EuclideanSpace ℂ (Fin n)),
      IsOpen U ∧ Dense U ∧
        U ⊆ (factors.foldr LinearFractionalMap.comp (LinearFractionalMap.id n)).domain ∧
        ∀ z ∈ U,
          (factors.foldr LinearFractionalMap.comp (LinearFractionalMap.id n)).apply z =
            factors.foldr (fun ψ g w ↦ ψ.apply (g w)) _root_.id z := by
  induction factors with
  | nil => exact ⟨Set.univ, isOpen_univ, dense_univ, by simp, fun z _ ↦ by simp⟩
  | cons ψ rest ih =>
    have hψ : IsUnit ψ.matrix := hfactors ψ (by simp)
    have hrest : ∀ χ ∈ rest, IsUnit χ.matrix := fun χ hχ ↦ hfactors χ (by simp [hχ])
    obtain ⟨U_rest, hU_open, hU_dense, hU_sub, hU_eq⟩ := ih hrest
    let R : LinearFractionalMap n := rest.foldr LinearFractionalMap.comp (LinearFractionalMap.id n)
    have hR_unit : IsUnit R.matrix := isUnit_matrix_foldr rest hrest
    obtain ⟨hV_open, hV_dense⟩ :=
      isOpen_and_dense_preimage_domain hR_unit (isOpen_domain ψ) (dense_domain_of_isUnit_matrix hψ)
    refine ⟨U_rest ∩ (R.domain ∩ R.apply ⁻¹' ψ.domain), hU_open.inter hV_open,
      hU_dense.inter_of_isOpen_left hV_dense hU_open, ?_, ?_⟩
    · exact fun z ⟨_, hz_R, hz_ψ⟩ ↦ (apply_comp hz_R hz_ψ).1
    · intro z ⟨hz_rest, hz_R, hz_ψ⟩
      simpa [R, hU_eq z hz_rest] using (apply_comp hz_R hz_ψ).2

end BruhatFactorization

end LinearFractionalMap

section ConcreteWitness

/-- Non-vacuity witness on `Fin 2`: `examplePhi` factors into invertible multi-linear maps
and reflections, with pointwise composition agreeing with `examplePhi.apply` on an open dense
set. -/
theorem examplePhi_factorization :
    ∃ factors : List (LinearFractionalMap 2),
      (∀ ψ ∈ factors, IsUnit ψ.matrix ∧ (ψ.IsMultiLinear ∨ ψ.IsReflection)) ∧
        examplePhi = factors.foldr LinearFractionalMap.comp (LinearFractionalMap.id 2) ∧
        ∃ U : Set (EuclideanSpace ℂ (Fin 2)),
          IsOpen U ∧ Dense U ∧ U ⊆ examplePhi.domain ∧
            ∀ z ∈ U, examplePhi.apply z = factors.foldr (fun ψ g w ↦ ψ.apply (g w)) id z := by
  obtain ⟨factors, hfactors, hfold⟩ :=
    examplePhi.exists_factorization_multiLinear_or_reflection isUnit_examplePhi_matrix
  obtain ⟨U, hU_open, hU_dense, hU_sub, hU_eq⟩ :=
    LinearFractionalMap.exists_open_dense_eqOn_foldr factors fun ψ hψ ↦ (hfactors ψ hψ).1
  refine ⟨factors, hfactors, hfold, U, hU_open, hU_dense, ?_, ?_⟩
  · simpa [← hfold] using hU_sub
  · exact fun z hz ↦ by simpa [← hfold] using hU_eq z hz

private lemma matrixFin_finTwo_apply (φ : LinearFractionalMap 2) (i j : Fin 3) :
    φ.matrixFin i j =
      if i = 0 then (if j = 0 then φ.A 0 0 else if j = 1 then φ.A 0 1 else φ.B 0)
      else if i = 1 then (if j = 0 then φ.A 1 0 else if j = 1 then φ.A 1 1 else φ.B 1)
      else (if j = 0 then starRingEnd ℂ (φ.C 0)
        else if j = 1 then starRingEnd ℂ (φ.C 1) else φ.D) := by
  fin_cases i <;> fin_cases j <;> dsimp
  · exact LinearFractionalMap.matrixFin_castSucc_castSucc φ 0 0
  · exact LinearFractionalMap.matrixFin_castSucc_castSucc φ 0 1
  · exact LinearFractionalMap.matrixFin_castSucc_last φ 0
  · exact LinearFractionalMap.matrixFin_castSucc_castSucc φ 1 0
  · exact LinearFractionalMap.matrixFin_castSucc_castSucc φ 1 1
  · exact LinearFractionalMap.matrixFin_castSucc_last φ 1
  · exact LinearFractionalMap.matrixFin_last_castSucc φ 0
  · exact LinearFractionalMap.matrixFin_last_castSucc φ 1
  · exact LinearFractionalMap.matrixFin_last_last φ

private lemma isUnit_upperDiag_finTwo (a₀ a₁ b d : ℂ) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hd : d ≠ 0) :
    let φ : LinearFractionalMap 2 :=
      { A := Matrix.diagonal ![a₀, a₁], B := WithLp.toLp 2 ![b, 0], C := 0, D := d }
    IsUnit φ.matrix := by
  intro φ
  rw [← LinearFractionalMap.isUnit_matrixFin_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, Matrix.det_fin_three]
  simp only [matrixFin_finTwo_apply]
  simpa [φ] using mul_ne_zero (mul_ne_zero ha₀ ha₁) hd

/-- Explicit three-factor Bruhat decomposition witness for `examplePhi` into two invertible
multi-linear maps and one inversion reflection `reflection 0 (Fin.last 2)`. -/
theorem examplePhi_explicit_factorization :
    let ψ₁ : LinearFractionalMap 2 :=
      { A := Matrix.diagonal ![1, 2], B := WithLp.toLp 2 ![-1, 0], C := 0, D := 1 }
    let ψ₂ : LinearFractionalMap 2 :=
      LinearFractionalMap.reflection (0 : Fin 2).castSucc (Fin.last 2)
    let ψ₃ : LinearFractionalMap 2 :=
      { A := Matrix.diagonal ![-1, 1], B := WithLp.toLp 2 ![3, 0], C := 0, D := 4 }
    IsUnit ψ₁.matrix ∧ ψ₁.IsMultiLinear ∧
      IsUnit ψ₂.matrix ∧ ψ₂.IsReflection ∧
      IsUnit ψ₃.matrix ∧ ψ₃.IsMultiLinear ∧
      examplePhi = [ψ₁, ψ₂, ψ₃].foldr LinearFractionalMap.comp (LinearFractionalMap.id 2) := by
  intro ψ₁ ψ₂ ψ₃
  refine ⟨isUnit_upperDiag_finTwo 1 2 (-1) 1 one_ne_zero two_ne_zero one_ne_zero,
    ⟨rfl, one_ne_zero⟩, LinearFractionalMap.isUnit_matrix_reflection _ _,
    LinearFractionalMap.isReflection_reflection (Fin.castSucc_lt_last 0).ne,
    isUnit_upperDiag_finTwo (-1) 1 3 4 (by norm_num) one_ne_zero (by norm_num),
    ⟨rfl, by norm_num⟩, ?_⟩
  apply LinearFractionalMap.matrixFin_injective
  rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    LinearFractionalMap.comp_id, LinearFractionalMap.matrixFin_comp,
    LinearFractionalMap.matrixFin_comp]
  dsimp only [ψ₂]; rw [LinearFractionalMap.matrixFin_reflection]
  ext i j; simp only [Matrix.mul_apply, matrixFin_finTwo_apply]; rw [examplePhi_def]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, ψ₁, ψ₃, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.swap_apply_def]
  norm_num

end ConcreteWitness

end

end Papers.arxiv_2310_00787
