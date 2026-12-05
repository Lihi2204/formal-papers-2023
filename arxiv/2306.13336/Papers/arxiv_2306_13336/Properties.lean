module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armend Salihu, Orgest Zaka, "The
   Determinant of Cubic-Matrix of order 2 and order 3: Some basic Properties and Algorithms",
   arXiv:2306.13336 (v1), https://arxiv.org/abs/2306.13336v1, DOI:
   https://doi.org/10.55549/epstem.1605538. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13336.Defs

/-!
# Basic Properties of Cubic-Matrix Determinants

Formalization of Section 3 of Armend Salihu and Orgest Zaka, *The Determinant of Cubic-Matrix of
order 2 and order 3: Some basic Properties and Algorithms* (`arXiv:2306.13336v1`).

Every property in Section 3 is proved in full generality for arbitrary order $n \in \mathbb{N}$ over
an arbitrary commutative ring $R$, and explicitly specialized to orders $2$ and $3$ (`detOrder2`
and `detOrder3`):

1. **Unit cubic matrix** (`cubicDet_unitCubicMatrix`): $\det(I_n) = 1$.
2. **Zero plane** (`cubicDet_eq_zero_of_zero_plane`): if any horizontal layer, vertical page, or
   vertical layer consists entirely of zeros, then $\det(A) = 0$.
3. **Single-plane scaling** (`cubicDet_scaleHorizontal`, `cubicDet_scaleLateral`,
   `cubicDet_scaleFrontal`): multiplying any single horizontal layer, vertical page, or vertical
   layer by any scalar $\alpha \in R$ multiplies $\det(A)$ by $\alpha$ (generalizing the paper's
   $\alpha \neq 0$ hypothesis).
4. **Horizontal-layer permutations and swaps** (`cubicDet_permuteHorizontal`,
   `cubicDet_swapHorizontal`): permuting or interchanging horizontal layers preserves $\det(A)$.
5. **Vertical-page and vertical-layer permutations and swaps** (`cubicDet_permuteLateral`,
   `cubicDet_permuteFrontal`, `cubicDet_swapLateral`, `cubicDet_swapFrontal`): permuting vertical
   pages or vertical layers multiplies $\det(A)$ by $\mathrm{sgn}(\pi)$; in particular,
   interchanging any two distinct vertical pages or vertical layers negates $\det(A)$.

## Main declarations

- `cubicDet_unitCubicMatrix`, `detOrder2_unitCubicMatrix`, `detOrder3_unitCubicMatrix`.
- `cubicDet_eq_zero_of_horizontalSlice_eq_zero`, `cubicDet_eq_zero_of_lateralSlice_eq_zero`,
  `cubicDet_eq_zero_of_frontalSlice_eq_zero`, `cubicDet_eq_zero_of_zero_plane`,
  `detOrder2_eq_zero_of_zero_plane`, `detOrder3_eq_zero_of_zero_plane`.
- `cubicDet_scaleHorizontal`, `cubicDet_scaleLateral`, `cubicDet_scaleFrontal`,
  `detOrder2_scaleHorizontal`, `detOrder2_scaleLateral`, `detOrder2_scaleFrontal`,
  `detOrder3_scaleHorizontal`, `detOrder3_scaleLateral`, `detOrder3_scaleFrontal`.
- `cubicDet_permuteHorizontal`, `cubicDet_swapHorizontal`,
  `detOrder2_swapHorizontal`, `detOrder3_swapHorizontal`.
- `cubicDet_permuteLateral`, `cubicDet_permuteFrontal`,
  `cubicDet_swapLateral`, `cubicDet_swapFrontal`,
  `detOrder2_swapLateral`, `detOrder2_swapFrontal`,
  `detOrder3_swapLateral`, `detOrder3_swapFrontal`.

## Source correspondence

Compiled source: `SalihuZaka-paper1-22Jun2023.tex`
(`arXiv:2306.13336v1`):

- Section 3, Proposition 1 (L357–416): `cubicDet_unitCubicMatrix`, `detOrder2_unitCubicMatrix`,
  `detOrder3_unitCubicMatrix`.
- Section 3, Theorem 1 (L418–832): `cubicDet_eq_zero_of_horizontalSlice_eq_zero`,
  `cubicDet_eq_zero_of_lateralSlice_eq_zero`, `cubicDet_eq_zero_of_frontalSlice_eq_zero`,
  `cubicDet_eq_zero_of_zero_plane`, `detOrder2_eq_zero_of_zero_plane`,
  `detOrder3_eq_zero_of_zero_plane`.
- Section 3, Proposition 2 (L834–1269): `cubicDet_scaleHorizontal`, `cubicDet_scaleLateral`,
  `cubicDet_scaleFrontal` and their `detOrder2`/`detOrder3` specializations.
- Section 3, Theorem 2 (L1289–1398): `cubicDet_permuteHorizontal`, `cubicDet_swapHorizontal`,
  `detOrder2_swapHorizontal`, `detOrder3_swapHorizontal`.
- Section 3, Theorem 3 (L1482–1757): `cubicDet_permuteLateral`, `cubicDet_permuteFrontal`,
  `cubicDet_swapLateral`, `cubicDet_swapFrontal` and their `detOrder2`/`detOrder3`
  specializations.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2306_13336

private lemma prod_ite_mul {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (α : R) (f : ι → R) :
    (∏ i : ι, if i = i₀ then α * f i else f i) = α * ∏ i : ι, f i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
  simp only [↓reduceIte, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  exact ite_eq_right fun h ↦ (Finset.ne_of_mem_erase hi h).elim

/-! ### 1. Determinant of the Unit Cubic Matrix -/

section UnitMatrix

/-- The determinant of the order-`n` unit cubic matrix $I_n$ over any commutative ring `R`
equals `1`. -/
theorem cubicDet_unitCubicMatrix (R : Type*) [CommRing R] (n : ℕ) :
    cubicDet (unitCubicMatrix R n) = 1 := by
  rw [cubicDet_def]
  refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) ?_ ?_).trans ?_
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.1 (mt Equiv.ext hσ)
    have hne : i ≠ σ i := fun h ↦ hi h.symm
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hzero : ∏ k : Fin n, unitCubicMatrix R n k (σ k) (τ k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hne]
    rw [hzero, smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) ?_ ?_).trans ?_
    · intro τ _ hτ
      obtain ⟨i, hi⟩ := not_forall.1 (mt Equiv.ext hτ)
      have hne : i ≠ τ i := fun h ↦ hi h.symm
      have hzero : ∏ k : Fin n, unitCubicMatrix R n k ((1 : Equiv.Perm (Fin n)) k) (τ k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [hne]
      rw [hzero, smul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
    · simp

/-- The order-2 determinant of the unit cubic matrix $I_2$ over any commutative ring `R`
equals `1`. -/
theorem detOrder2_unitCubicMatrix (R : Type*) [CommRing R] :
    detOrder2 (unitCubicMatrix R 2) = 1 := by
  rw [← cubicDet_two_eq, cubicDet_unitCubicMatrix]

/-- The order-3 determinant of the unit cubic matrix $I_3$ over any commutative ring `R`
equals `1`. -/
theorem detOrder3_unitCubicMatrix (R : Type*) [CommRing R] :
    detOrder3 (unitCubicMatrix R 3) = 1 := by
  rw [← cubicDet_three_eq, cubicDet_unitCubicMatrix]

end UnitMatrix

variable {R : Type*} [CommRing R]

/-! ### 2. Vanishing Under a Zero Plane -/

section ZeroPlane

/-- If some horizontal layer (fixed first index `i₀`) of `A` is identically zero, then
`cubicDet A = 0`. -/
theorem cubicDet_eq_zero_of_horizontalSlice_eq_zero {n : ℕ}
    (A : TubalTensor.Tensor3 R n n n) {i₀ : Fin n}
    (h : TubalTensor.horizontalSlice A i₀ = 0) :
    cubicDet A = 0 := by
  rw [cubicDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  have hzero : ∏ i : Fin n, A i (σ i) (τ i) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have hentry := congrFun (congrFun h (σ i₀)) (τ i₀)
    simpa [TubalTensor.horizontalSlice_apply] using hentry
  rw [hzero, smul_zero]

/-- If some vertical page (fixed second index `j₀`) of `A` is identically zero, then
`cubicDet A = 0`. -/
theorem cubicDet_eq_zero_of_lateralSlice_eq_zero {n : ℕ}
    (A : TubalTensor.Tensor3 R n n n) {j₀ : Fin n}
    (h : TubalTensor.lateralSlice A j₀ = 0) :
    cubicDet A = 0 := by
  rw [cubicDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  have hzero : ∏ i : Fin n, A i (σ i) (τ i) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j₀)) ?_
    have hentry := congrFun (congrFun h (σ.symm j₀)) (τ (σ.symm j₀))
    simpa [TubalTensor.lateralSlice_apply] using hentry
  rw [hzero, smul_zero]

/-- If some vertical layer / frontal slice (fixed third index `k₀`) of `A` is identically zero,
then `cubicDet A = 0`. -/
theorem cubicDet_eq_zero_of_frontalSlice_eq_zero {n : ℕ}
    (A : TubalTensor.Tensor3 R n n n) {k₀ : Fin n}
    (h : TubalTensor.frontalSlice A k₀ = 0) :
    cubicDet A = 0 := by
  rw [cubicDet_def]
  refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
  have hzero : ∏ i : Fin n, A i (σ i) (τ i) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (τ.symm k₀)) ?_
    have hentry := congrFun (congrFun h (τ.symm k₀)) (σ (τ.symm k₀))
    simpa [TubalTensor.frontalSlice_apply] using hentry
  rw [hzero, smul_zero]

/-- If any plane (horizontal layer, vertical page, or vertical layer) of an order-`n` cubic matrix
`A` consists entirely of zeros, then `cubicDet A = 0`. -/
theorem cubicDet_eq_zero_of_zero_plane {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (h : (∃ i₀ : Fin n, TubalTensor.horizontalSlice A i₀ = 0) ∨
      (∃ j₀ : Fin n, TubalTensor.lateralSlice A j₀ = 0) ∨
      (∃ k₀ : Fin n, TubalTensor.frontalSlice A k₀ = 0)) :
    cubicDet A = 0 := by
  rcases h with ⟨i₀, hi⟩ | ⟨j₀, hj⟩ | ⟨k₀, hk⟩
  · exact cubicDet_eq_zero_of_horizontalSlice_eq_zero A hi
  · exact cubicDet_eq_zero_of_lateralSlice_eq_zero A hj
  · exact cubicDet_eq_zero_of_frontalSlice_eq_zero A hk

/-- If any plane of a $2 \times 2 \times 2$ cubic matrix `A` is zero, then `detOrder2 A = 0`. -/
theorem detOrder2_eq_zero_of_zero_plane (A : TubalTensor.Tensor3 R 2 2 2)
    (h : (∃ i₀ : Fin 2, TubalTensor.horizontalSlice A i₀ = 0) ∨
      (∃ j₀ : Fin 2, TubalTensor.lateralSlice A j₀ = 0) ∨
      (∃ k₀ : Fin 2, TubalTensor.frontalSlice A k₀ = 0)) :
    detOrder2 A = 0 := by
  rw [← cubicDet_two_eq]
  exact cubicDet_eq_zero_of_zero_plane A h

/-- If any plane of a $3 \times 3 \times 3$ cubic matrix `A` is zero, then `detOrder3 A = 0`. -/
theorem detOrder3_eq_zero_of_zero_plane (A : TubalTensor.Tensor3 R 3 3 3)
    (h : (∃ i₀ : Fin 3, TubalTensor.horizontalSlice A i₀ = 0) ∨
      (∃ j₀ : Fin 3, TubalTensor.lateralSlice A j₀ = 0) ∨
      (∃ k₀ : Fin 3, TubalTensor.frontalSlice A k₀ = 0)) :
    detOrder3 A = 0 := by
  rw [← cubicDet_three_eq]
  exact cubicDet_eq_zero_of_zero_plane A h

end ZeroPlane

/-! ### 3. Scaling a Single Plane by a Scalar -/

section Scaling

/-- Scaling the `i₀`-th horizontal layer of `A` by any scalar `α : R` multiplies `cubicDet A`
by `α`. -/
theorem cubicDet_scaleHorizontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (i₀ : Fin n) (α : R) :
    cubicDet (scaleHorizontal A i₀ α) = α * cubicDet A := by
  rw [cubicDet_eq_sum_mul, cubicDet_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [scaleHorizontal_apply]
  rw [prod_ite_mul i₀ α (fun i ↦ A i (σ i) (τ i)), mul_left_comm]

/-- Scaling the `j₀`-th vertical page of `A` by any scalar `α : R` multiplies `cubicDet A`
by `α`. -/
theorem cubicDet_scaleLateral {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (j₀ : Fin n) (α : R) :
    cubicDet (scaleLateral A j₀ α) = α * cubicDet A := by
  rw [cubicDet_eq_sum_mul, cubicDet_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [scaleLateral_apply, ← Equiv.eq_symm_apply]
  rw [prod_ite_mul (σ.symm j₀) α (fun i ↦ A i (σ i) (τ i)), mul_left_comm]

/-- Scaling the `k₀`-th vertical layer / frontal slice of `A` by any scalar `α : R` multiplies
`cubicDet A` by `α`. -/
theorem cubicDet_scaleFrontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (k₀ : Fin n) (α : R) :
    cubicDet (scaleFrontal A k₀ α) = α * cubicDet A := by
  rw [cubicDet_eq_sum_mul, cubicDet_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [scaleFrontal_apply, ← Equiv.eq_symm_apply]
  rw [prod_ite_mul (τ.symm k₀) α (fun i ↦ A i (σ i) (τ i)), mul_left_comm]

/-- Scaling a horizontal layer of a $2 \times 2 \times 2$ cubic matrix by `α` multiplies
`detOrder2` by `α`. -/
theorem detOrder2_scaleHorizontal (A : TubalTensor.Tensor3 R 2 2 2) (i₀ : Fin 2) (α : R) :
    detOrder2 (scaleHorizontal A i₀ α) = α * detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_scaleHorizontal]

/-- Scaling a vertical page of a $2 \times 2 \times 2$ cubic matrix by `α` multiplies
`detOrder2` by `α`. -/
theorem detOrder2_scaleLateral (A : TubalTensor.Tensor3 R 2 2 2) (j₀ : Fin 2) (α : R) :
    detOrder2 (scaleLateral A j₀ α) = α * detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_scaleLateral]

/-- Scaling a vertical layer of a $2 \times 2 \times 2$ cubic matrix by `α` multiplies
`detOrder2` by `α`. -/
theorem detOrder2_scaleFrontal (A : TubalTensor.Tensor3 R 2 2 2) (k₀ : Fin 2) (α : R) :
    detOrder2 (scaleFrontal A k₀ α) = α * detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_scaleFrontal]

/-- Scaling a horizontal layer of a $3 \times 3 \times 3$ cubic matrix by `α` multiplies
`detOrder3` by `α`. -/
theorem detOrder3_scaleHorizontal (A : TubalTensor.Tensor3 R 3 3 3) (i₀ : Fin 3) (α : R) :
    detOrder3 (scaleHorizontal A i₀ α) = α * detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_scaleHorizontal]

/-- Scaling a vertical page of a $3 \times 3 \times 3$ cubic matrix by `α` multiplies
`detOrder3` by `α`. -/
theorem detOrder3_scaleLateral (A : TubalTensor.Tensor3 R 3 3 3) (j₀ : Fin 3) (α : R) :
    detOrder3 (scaleLateral A j₀ α) = α * detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_scaleLateral]

/-- Scaling a vertical layer of a $3 \times 3 \times 3$ cubic matrix by `α` multiplies
`detOrder3` by `α`. -/
theorem detOrder3_scaleFrontal (A : TubalTensor.Tensor3 R 3 3 3) (k₀ : Fin 3) (α : R) :
    detOrder3 (scaleFrontal A k₀ α) = α * detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_scaleFrontal]

end Scaling

/-! ### 4. Permuting and Interchanging Horizontal Layers -/

section PermuteHorizontal

/-- Permuting the horizontal layers (first index) of an order-`n` cubic matrix by any permutation
`π : Equiv.Perm (Fin n)` leaves `cubicDet` invariant. -/
theorem cubicDet_permuteHorizontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (π : Equiv.Perm (Fin n)) :
    cubicDet (permuteHorizontal A π) = cubicDet A := by
  rw [cubicDet_def, cubicDet_def]
  rw [← Equiv.sum_comp (Equiv.mulRight π)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.mulRight π)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hprod :
      ∏ i : Fin n, permuteHorizontal A π i ((σ * π) i) ((τ * π) i) =
        ∏ i : Fin n, A i (σ i) (τ i) := by
    simp only [permuteHorizontal_apply, Equiv.Perm.mul_apply]
    exact Equiv.prod_comp π (fun i ↦ A i (σ i) (τ i))
  have hsign : Equiv.Perm.sign (σ * π) * Equiv.Perm.sign (τ * π) =
      Equiv.Perm.sign σ * Equiv.Perm.sign τ := by
    rw [map_mul, map_mul, mul_mul_mul_comm, Int.units_mul_self, mul_one]
  change (Equiv.Perm.sign (σ * π) * Equiv.Perm.sign (τ * π)) •
      ∏ i : Fin n, permuteHorizontal A π i ((σ * π) i) ((τ * π) i) = _
  rw [hsign, hprod]

/-- Interchanging any two horizontal layers `i₁` and `i₂` of `A` leaves `cubicDet A` unchanged. -/
theorem cubicDet_swapHorizontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n) (i₁ i₂ : Fin n) :
    cubicDet (swapHorizontal A i₁ i₂) = cubicDet A := by
  rw [swapHorizontal_def, cubicDet_permuteHorizontal]

/-- Interchanging any two horizontal layers of a $2 \times 2 \times 2$ cubic matrix preserves
`detOrder2`. -/
theorem detOrder2_swapHorizontal (A : TubalTensor.Tensor3 R 2 2 2) (i₁ i₂ : Fin 2) :
    detOrder2 (swapHorizontal A i₁ i₂) = detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_swapHorizontal]

/-- Interchanging any two horizontal layers of a $3 \times 3 \times 3$ cubic matrix preserves
`detOrder3`. -/
theorem detOrder3_swapHorizontal (A : TubalTensor.Tensor3 R 3 3 3) (i₁ i₂ : Fin 3) :
    detOrder3 (swapHorizontal A i₁ i₂) = detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_swapHorizontal]

end PermuteHorizontal

/-! ### 5. Permuting and Interchanging Vertical Pages and Vertical Layers -/

section PermuteLateralFrontal

/-- Permuting the vertical pages (second index) of `A` by `π : Equiv.Perm (Fin n)` multiplies
`cubicDet A` by `Equiv.Perm.sign π`. -/
theorem cubicDet_permuteLateral {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (π : Equiv.Perm (Fin n)) :
    cubicDet (permuteLateral A π) = Equiv.Perm.sign π • cubicDet A := by
  rw [cubicDet_def, cubicDet_def, Finset.smul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft π⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (Equiv.Perm.sign (π⁻¹ * σ) * Equiv.Perm.sign τ) •
      ∏ i : Fin n, permuteLateral A π i ((π⁻¹ * σ) i) (τ i) = _
  have hprod :
      ∏ i : Fin n, permuteLateral A π i ((π⁻¹ * σ) i) (τ i) =
        ∏ i : Fin n, A i (σ i) (τ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [permuteLateral_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
  rw [hprod, map_mul, map_inv, Int.units_inv_eq_self, smul_smul, mul_assoc]

/-- Permuting the vertical layers / frontal slices (third index) of `A` by
`π : Equiv.Perm (Fin n)` multiplies `cubicDet A` by `Equiv.Perm.sign π`. -/
theorem cubicDet_permuteFrontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    (π : Equiv.Perm (Fin n)) :
    cubicDet (permuteFrontal A π) = Equiv.Perm.sign π • cubicDet A := by
  rw [cubicDet_def, cubicDet_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft π⁻¹)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (Equiv.Perm.sign σ * Equiv.Perm.sign (π⁻¹ * τ)) •
      ∏ i : Fin n, permuteFrontal A π i (σ i) ((π⁻¹ * τ) i) = _
  have hprod :
      ∏ i : Fin n, permuteFrontal A π i (σ i) ((π⁻¹ * τ) i) =
        ∏ i : Fin n, A i (σ i) (τ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [permuteFrontal_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
      Equiv.apply_symm_apply]
  rw [hprod, map_mul, map_inv, Int.units_inv_eq_self, smul_smul, mul_left_comm]

/-- Interchanging two distinct vertical pages `j₁ ≠ j₂` of `A` negates `cubicDet A`. -/
theorem cubicDet_swapLateral {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    cubicDet (swapLateral A j₁ j₂) = -cubicDet A := by
  rw [swapLateral_def, cubicDet_permuteLateral, Equiv.Perm.sign_swap h, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_zsmul]

/-- Interchanging two distinct vertical layers / frontal slices `k₁ ≠ k₂` of `A` negates
`cubicDet A`. -/
theorem cubicDet_swapFrontal {n : ℕ} (A : TubalTensor.Tensor3 R n n n)
    {k₁ k₂ : Fin n} (h : k₁ ≠ k₂) :
    cubicDet (swapFrontal A k₁ k₂) = -cubicDet A := by
  rw [swapFrontal_def, cubicDet_permuteFrontal, Equiv.Perm.sign_swap h, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_zsmul]

/-- Interchanging two distinct vertical pages of a $2 \times 2 \times 2$ cubic matrix negates
`detOrder2`. -/
theorem detOrder2_swapLateral (A : TubalTensor.Tensor3 R 2 2 2)
    {j₁ j₂ : Fin 2} (h : j₁ ≠ j₂) :
    detOrder2 (swapLateral A j₁ j₂) = -detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_swapLateral A h]

/-- Interchanging two distinct vertical layers of a $2 \times 2 \times 2$ cubic matrix negates
`detOrder2`. -/
theorem detOrder2_swapFrontal (A : TubalTensor.Tensor3 R 2 2 2)
    {k₁ k₂ : Fin 2} (h : k₁ ≠ k₂) :
    detOrder2 (swapFrontal A k₁ k₂) = -detOrder2 A := by
  rw [← cubicDet_two_eq, ← cubicDet_two_eq, cubicDet_swapFrontal A h]

/-- Interchanging two distinct vertical pages of a $3 \times 3 \times 3$ cubic matrix negates
`detOrder3`. -/
theorem detOrder3_swapLateral (A : TubalTensor.Tensor3 R 3 3 3)
    {j₁ j₂ : Fin 3} (h : j₁ ≠ j₂) :
    detOrder3 (swapLateral A j₁ j₂) = -detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_swapLateral A h]

/-- Interchanging two distinct vertical layers of a $3 \times 3 \times 3$ cubic matrix negates
`detOrder3`. -/
theorem detOrder3_swapFrontal (A : TubalTensor.Tensor3 R 3 3 3)
    {k₁ k₂ : Fin 3} (h : k₁ ≠ k₂) :
    detOrder3 (swapFrontal A k₁ k₂) = -detOrder3 A := by
  rw [← cubicDet_three_eq, ← cubicDet_three_eq, cubicDet_swapFrontal A h]

end PermuteLateralFrontal

end Papers.arxiv_2306_13336
