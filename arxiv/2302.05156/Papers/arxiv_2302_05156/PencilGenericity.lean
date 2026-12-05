module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achim Ilchmann, Jonas Kirchhoff, Manuel
   Schaller, "Port-Hamiltonian descriptor systems are relative generically controllable and
   stabilizable", arXiv:2302.05156, https://arxiv.org/abs/2302.05156v1, DOI:
   https://doi.org/10.1007/s00498-024-00392-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05156.HamiltonianPairs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Polynomial Pencil Minors, Sylvester Variety, and Port-Hamiltonian Witnesses

Algebraic pencil-rank machinery and port-Hamiltonian normal-form witnesses for Proposition 3.11 of
`arXiv:2302.05156v1` (Ilchmann, Kirchhoff, and Schaller, *Port-Hamiltonian descriptor systems are
relative generically controllable and stabilizable*).

## Main declarations

* `Papers.arxiv_2302_05156.IsAlgebraicSetVS.iInter_of_isRealPolyMap`,
  `IsZariskiOpenVS.exists_ne_zero_of_isRealPolyMap`,
  `IsZariskiOpenVS.preimage_of_isRealPolyMap`: Hilbert-basis arbitrary intersections of real
  polynomial zero loci and Zariski-open preimages.
* `Papers.arxiv_2302_05156.pencilMinorMaxDeg`, `coeff_matrixMinor_daePencilPoly`,
  `rank_daePencilRatFunc_eq_min_of_rank_blockCols2`,
  `exists_complex_pencil_rank_lt_of_eq_add`: maximal degree and top coefficient of polynomial
  pencil minors, rational-pencil rank inheritance, and square-pencil root existence.
* `Papers.arxiv_2302_05156.PencilSylvesterIdx`, `pencilSylvesterDet`,
  `pencilDropAlgebraicSet`, `pencilCoprimeOpenSet`, `isZariskiOpenVS_pencilCoprimeOpenSet`,
  `rank_daePencilComplex_eq_min_of_mem_pencilCoprimeOpenSet`: Sylvester-resultant Zariski-open locus
  for full complex pencil rank across all `z ∈ ℂ`.
* `Papers.arxiv_2302_05156.exists_blockCols2_rank_eq_min_of_rank_eq_min`,
  `exists_sigmaH_blockCols3_rank_eq_min_of_gt_add`,
  `exists_sigmaH_mem_pencilCoprimeOpenSet`: port-Hamiltonian witnesses on full-rank `E` fibers.

## Source correspondence

* Section 3, Proposition 3.11 (`lem:main_result_1`, Steps `(i_1)`–`(i_5)` and Case `ℓ < n`)

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2302_05156
open Matrix Polynomial Set
open scoped ComplexOrder

/-! ### Arbitrary Polynomial Intersections and Zariski-Open Preimages -/

section PolyZariski
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

/-- Arbitrary intersections `{x : E | ∀ α, f α x = 0}` of real polynomial maps are algebraic sets by
Hilbert's basis theorem (`isAlgebraicSet_iff_exists_ideal`). -/
theorem IsAlgebraicSetVS.iInter_of_isRealPolyMap {ι : Type*} {f : ι → E → F}
    (hf : ∀ α : ι, IsRealPolyMap (f α)) : IsAlgebraicSetVS { x : E | ∀ α : ι, f α x = 0 } := by
  let φ : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFun
  let ψ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  have hf' : ∀ α : ι, ∃ p : Fin (Module.finrank ℝ F) → MvPolynomial (Fin (Module.finrank ℝ E)) ℝ,
      ∀ x : E, ψ (f α x) = fun j ↦ MvPolynomial.eval (φ x) (p j) := fun α ↦ by
    have h := hf α; rw [isRealPolyMap_def] at h
    exact h (Module.finrank ℝ E) (Module.finrank ℝ F) φ ψ
  choose p hp using hf'
  let S : Set (MvPolynomial (Fin (Module.finrank ℝ E)) ℝ) :=
    Set.range fun q : ι × Fin (Module.finrank ℝ F) ↦ p q.1 q.2
  rw [isAlgebraicSetVS_iff_of_linearEquiv φ, isAlgebraicSet_iff_exists_ideal]
  refine ⟨Ideal.span S, ?_⟩
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxy⟩ g hg ↦ ?_, fun hy ↦ ⟨φ.symm y, fun α ↦ ?_, φ.apply_symm_apply y⟩⟩
  · subst hxy
    have hker : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval (φ x)) :=
      Ideal.span_le.mpr fun r ⟨q, hr⟩ ↦ by
        subst hr; have h0 : ψ (f q.1 x) q.2 = 0 := by simp [hx q.1]
        simpa [RingHom.mem_ker] using (congrFun (hp q.1 x) q.2).symm.trans h0
    exact hker hg
  · apply ψ.injective; rw [map_zero, hp α (φ.symm y), φ.apply_symm_apply]
    ext j; exact hy (p α j) (Ideal.subset_span ⟨(α, j), rfl⟩)

/-- Arbitrary unions `{x : E | ∃ α, f α x ≠ 0}` of nonvanishing loci of real polynomial maps are
Zariski-open. -/
theorem IsZariskiOpenVS.exists_ne_zero_of_isRealPolyMap {ι : Type*} {f : ι → E → F}
    (hf : ∀ α : ι, IsRealPolyMap (f α)) : IsZariskiOpenVS { x : E | ∃ α : ι, f α x ≠ 0 } := by
  rw [isZariskiOpenVS_iff,
    show ({ x : E | ∃ α : ι, f α x ≠ 0 } : Set E)ᶜ = { x : E | ∀ α : ι, f α x = 0 } by ext; simp]
  exact IsAlgebraicSetVS.iInter_of_isRealPolyMap hf

/-- Preimages of algebraic sets along real polynomial maps are algebraic sets. -/
theorem IsAlgebraicSetVS.preimage_of_isRealPolyMap {W : Set F} (hW : IsAlgebraicSetVS W)
    {f : E → F} (hf : IsRealPolyMap f) : IsAlgebraicSetVS (f ⁻¹' W) := by
  let ψ : F ≃ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun
  rcases isAlgebraicSet_iff.mp ((isAlgebraicSetVS_iff_of_linearEquiv ψ).mp hW) with ⟨k, p, hpW⟩
  have hcoord (j : Fin (Module.finrank ℝ F)) : IsRealPolyMap (fun x : E ↦ ψ (f x) j) :=
    (IsRealPolyMap.of_linearMap ((LinearMap.proj j).comp ψ.toLinearMap)).comp hf
  have heval (q : MvPolynomial (Fin (Module.finrank ℝ F)) ℝ) :
      IsRealPolyMap (fun x : E ↦ MvPolynomial.eval (ψ (f x)) q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using IsRealPolyMap.const a
    | add q₁ q₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | mul_X q₁ j ih => simpa only [map_mul, MvPolynomial.eval_X] using ih.mul_real (hcoord j)
  have hmem (x : E) : f x ∈ W ↔ ψ (f x) ∈ ψ '' W :=
    ⟨fun h ↦ ⟨f x, h, rfl⟩, fun ⟨y, hy, heq⟩ ↦ ψ.injective heq ▸ hy⟩
  have hpre : f ⁻¹' W = { x : E | ∀ i : Fin k, MvPolynomial.eval (ψ (f x)) (p i) = 0 } := by
    ext x; simp [Set.mem_preimage, hmem x, hpW]
  rw [hpre]; exact IsAlgebraicSetVS.iInter_of_isRealPolyMap fun i ↦ heval (p i)

/-- Preimages of Zariski-open sets along real polynomial maps are Zariski-open. -/
theorem IsZariskiOpenVS.preimage_of_isRealPolyMap {O : Set F} (hO : IsZariskiOpenVS O)
    {f : E → F} (hf : IsRealPolyMap f) : IsZariskiOpenVS (f ⁻¹' O) := by
  rw [isZariskiOpenVS_iff, ← Set.preimage_compl]
  exact (isZariskiOpenVS_iff.mp hO).preimage_of_isRealPolyMap hf
end PolyZariski

/-! ### Polynomial Pencil Minor Degree, Top Coefficient, and Square Root Criterion -/

private lemma poly_sum_coeff {S ι : Type*} [Semiring S] (s : Finset ι) (f : ι → S[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by simp

private lemma coeff_prod_sum_of_natDegree_le {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (p : ι → R[X]) (deg : ι → ℕ) (hdeg : ∀ j ∈ s, (p j).natDegree ≤ deg j) :
    (∏ j ∈ s, p j).natDegree ≤ ∑ j ∈ s, deg j ∧
      (∏ j ∈ s, p j).coeff (∑ j ∈ s, deg j) = ∏ j ∈ s, (p j).coeff (deg j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    obtain ⟨hds, hcs⟩ := ih fun j hj ↦ hdeg j (Finset.mem_insert_of_mem hj)
    have hda := hdeg a (Finset.mem_insert_self a s)
    simp only [Finset.prod_insert has, Finset.sum_insert has]
    refine ⟨(Polynomial.natDegree_mul_le (p := p a) (q := ∏ j ∈ s, p j)).trans
      (Nat.add_le_add hda hds), ?_⟩
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (deg a, ∑ j ∈ s, deg j)]
    · rw [hcs]
    · rintro ⟨k₁, k₂⟩ hmem hne
      rw [Finset.mem_antidiagonal] at hmem
      have hne' : k₁ ≠ deg a ∨ k₂ ≠ ∑ j ∈ s, deg j := by
        by_contra hall; push Not at hall; exact hne (Prod.ext hall.1 hall.2)
      by_cases hk₁ : deg a < k₁
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hda.trans_lt hk₁), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hds.trans_lt (by omega)), mul_zero]
    · simp [Finset.mem_antidiagonal]

/-- Formal degree bound `γ(π) = #{j : Fin d | π(j) < n₀}` on an order-`d` minor of
`daePencilPoly E A B` selecting column indices `π`. -/
def pencilMinorMaxDeg {d n m : ℕ} (n₀ : ℕ) (π : Fin d ↪o Fin (n + m)) : ℕ :=
  ∑ j : Fin d, if (π j : ℕ) < n₀ then 1 else 0

theorem pencilMinorMaxDeg_def {d n m : ℕ} (n₀ : ℕ) (π : Fin d ↪o Fin (n + m)) :
    pencilMinorMaxDeg n₀ π = ∑ j : Fin d, if (π j : ℕ) < n₀ then 1 else 0 := by rfl

/-- Every order-`d` minor `matrixMinor σ π (daePencilPoly E A B)` has `natDegree ≤ γ` with
`γ = pencilMinorMaxDeg n π`, and its `X^γ` coefficient equals `matrixMinor σ π (blockCols2 E B)`. -/
theorem coeff_matrixMinor_daePencilPoly {𝕜 : Type*} [CommRing 𝕜] {d ℓ n m : ℕ}
    (σ : Fin d ↪o Fin ℓ) (π : Fin d ↪o Fin (n + m))
    (E A : Matrix (Fin ℓ) (Fin n) 𝕜) (B : Matrix (Fin ℓ) (Fin m) 𝕜) :
    (matrixMinor σ π (daePencilPoly E A B)).natDegree ≤ pencilMinorMaxDeg n π ∧
      (matrixMinor σ π (daePencilPoly E A B)).coeff (pencilMinorMaxDeg n π) =
        matrixMinor σ π (blockCols2 E B) := by
  let deg : Fin d → ℕ := fun j ↦ if (π j : ℕ) < n then 1 else 0
  have hentry (i : Fin ℓ) (j : Fin d) :
      (daePencilPoly E A B i (π j)).natDegree ≤ deg j ∧
        (daePencilPoly E A B i (π j)).coeff (deg j) = blockCols2 E B i (π j) := by
    obtain ⟨j₁ | j₂, hj⟩ := finSumFinEquiv.surjective (π j)
    · have hlt : (π j : ℕ) < n := by rw [← hj]; simp
      have hdj : deg j = 1 := by simp [deg, hlt]
      rw [hdj, ← hj]; simp only [daePencilPoly_def, finSumFinEquiv_apply_left,
        blockCols2_apply_castAdd, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      refine ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp)), by simp⟩
      exact (Polynomial.natDegree_mul_le (p := X) (q := C _)).trans
        (by simpa using Polynomial.natDegree_X_le)
    · have hge : ¬ (π j : ℕ) < n := by rw [← hj]; simp
      have hdj : deg j = 0 := by simp [deg, hge]
      rw [hdj, ← hj]; simp [daePencilPoly_def]
  have hterm (τ : Equiv.Perm (Fin d)) :
      (∏ j : Fin d, daePencilPoly E A B (σ (τ j)) (π j)).natDegree ≤ pencilMinorMaxDeg n π ∧
        (∏ j : Fin d, daePencilPoly E A B (σ (τ j)) (π j)).coeff (pencilMinorMaxDeg n π) =
          ∏ j : Fin d, blockCols2 E B (σ (τ j)) (π j) := by
    obtain ⟨hd, hc⟩ := coeff_prod_sum_of_natDegree_le Finset.univ
      (fun j ↦ daePencilPoly E A B (σ (τ j)) (π j)) deg (fun j _ ↦ (hentry (σ (τ j)) j).1)
    exact ⟨hd, hc.trans (Finset.prod_congr rfl fun j _ ↦ (hentry (σ (τ j)) j).2)⟩
  rw [matrixMinor_eq_sum_perm, matrixMinor_eq_sum_perm]
  refine ⟨(Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun τ _ ↦ ?_), ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, (hterm τ).1]
  · refine (poly_sum_coeff Finset.univ _ _).trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h, (hterm τ).2]

/-- Full rank of `[E, B]` implies full rank of `[X E - A, B]` over `RatFunc 𝕜` (Proposition 3.11(c),
`lem:main_result_1`). -/
theorem rank_daePencilRatFunc_eq_min_of_rank_blockCols2 {𝕜 : Type*} [Field 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (A : Matrix (Fin ℓ) (Fin n) 𝕜)
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (h : (blockCols2 E B).rank = min ℓ (n + m)) :
    (daePencilRatFunc E A B).rank = min ℓ (n + m) := by
  rw [rank_daePencilRatFunc_eq_min_iff]
  obtain ⟨σ, π, hne⟩ := (rank_eq_min_iff_exists_matrixMinor_ne_zero (blockCols2 E B)).mp h
  refine ⟨σ, π, fun hzero ↦ hne ?_⟩
  have hc := (coeff_matrixMinor_daePencilPoly σ π E A B).2
  rwa [hzero, Polynomial.coeff_zero, eq_comm] at hc

/-- Step `(i_1)` of Proposition 3.11: when `0 < n`, `ℓ = n + m`, and `rk [E, B] = min ℓ (n + m)`,
there exists `z ∈ ℂ` where `daePencilComplex E A B z` drops rank. -/
theorem exists_complex_pencil_rank_lt_of_eq_add {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hℓ : ℓ = n + m) {E A : Matrix (Fin ℓ) (Fin n) 𝕜}
    {B : Matrix (Fin ℓ) (Fin m) 𝕜} (hEB : (blockCols2 E B).rank = min ℓ (n + m)) :
    ∃ z : ℂ, (daePencilComplex E A B z).rank < min ℓ (n + m) := by
  subst hℓ
  obtain ⟨σ, π, hne⟩ := (rank_eq_min_iff_exists_matrixMinor_ne_zero (blockCols2 E B)).mp hEB
  let eσ : Fin (min (n + m) (n + m)) ≃ Fin (n + m) := Equiv.ofBijective σ
    ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨σ.injective, by simp⟩)
  let eπ : Fin (min (n + m) (n + m)) ≃ Fin (n + m) := Equiv.ofBijective π
    ((Fintype.bijective_iff_injective_and_card π).mpr ⟨π.injective, by simp⟩)
  have hγ : pencilMinorMaxDeg n π = n := by
    rw [pencilMinorMaxDeg_def]
    have hsum := Fintype.sum_equiv eπ (fun j ↦ if (π j : ℕ) < n then 1 else 0)
      (fun k : Fin (n + m) ↦ if (k : ℕ) < n then 1 else 0) (fun _ ↦ rfl)
    rw [hsum, Fin.sum_univ_add]; simp
  obtain ⟨hdeg, hcoeff⟩ := coeff_matrixMinor_daePencilPoly σ π E A B
  rw [hγ] at hdeg hcoeff
  let φ : 𝕜 →+* ℂ := (rclikeToComplex 𝕜).toRingHom
  let q : ℂ[X] := (matrixMinor σ π (daePencilPoly E A B)).map φ
  have hqn : q.coeff n ≠ 0 := by
    rw [Polynomial.coeff_map, hcoeff]; exact (rclikeToComplex_eq_zero (𝕜 := 𝕜)).not.mpr hne
  obtain ⟨z, hz⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp
    (lt_of_lt_of_le hn (Polynomial.le_natDegree_of_ne_zero hqn)))
  rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
  refine ⟨z, (rank_lt_iff_forall_matrixMinor_eq_zero _).mpr fun σ' π' ↦ ?_⟩
  have h0 : matrixMinor σ π (daePencilComplex E A B z) = 0 := by rwa [matrixMinor_daePencilComplex]
  let eσ' : Fin (min (n + m) (n + m)) ≃ Fin (n + m) := Equiv.ofBijective σ'
    ((Fintype.bijective_iff_injective_and_card σ').mpr ⟨σ'.injective, by simp⟩)
  let eπ' : Fin (min (n + m) (n + m)) ≃ Fin (n + m) := Equiv.ofBijective π'
    ((Fintype.bijective_iff_injective_and_card π').mpr ⟨π'.injective, by simp⟩)
  have hsub : (daePencilComplex E A B z).submatrix σ' π' =
      (((daePencilComplex E A B z).submatrix σ π).submatrix (eσ'.trans eσ.symm) id).submatrix
        id (eπ'.trans eπ.symm) := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Equiv.trans_apply]
    exact congr_arg₂ _ (eσ.apply_symm_apply (σ' i)).symm (eπ.apply_symm_apply (π' j)).symm
  rw [matrixMinor_def, hsub, Matrix.det_permute', Matrix.det_permute, ← matrixMinor_def, h0,
    mul_zero, mul_zero]

/-! ### Sylvester Resultant Variety and Zariski-Open Coprime Pencil Set (Step `(i_2)`) -/

private def blockDiag2 {R : Type*} [Zero R] {n₁ n₂ : ℕ}
    (T₁ : Matrix (Fin n₁) (Fin n₁) R) (T₂ : Matrix (Fin n₂) (Fin n₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks T₁ 0 0 T₂)

private lemma blockCols2_mul_blockDiag2 {R : Type*} [Semiring R] {ℓ n₁ n₂ : ℕ}
    (M₁ : Matrix (Fin ℓ) (Fin n₁) R) (M₂ : Matrix (Fin ℓ) (Fin n₂) R)
    (T₁ : Matrix (Fin n₁) (Fin n₁) R) (T₂ : Matrix (Fin n₂) (Fin n₂) R) :
    blockCols2 M₁ M₂ * blockDiag2 T₁ T₂ = blockCols2 (M₁ * T₁) (M₂ * T₂) := by
  ext i j; rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j <;> simp [blockDiag2, ← Matrix.mul_apply]

private lemma det_blockDiag2 {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (T₁ : Matrix (Fin n₁) (Fin n₁) R) (T₂ : Matrix (Fin n₂) (Fin n₂) R) :
    (blockDiag2 T₁ T₂).det = T₁.det * T₂.det := by simp [blockDiag2]

/-- Index bundle `((P, T), (σ₁, π₁), (σ₂, π₂))` for padded Sylvester determinants of transformed
order-`d` pencil minors with positive total degree bound `0 < γ(π₁) + γ(π₂)`. -/
abbrev PencilSylvesterIdx (𝕜 : Type*) [CommRing 𝕜] (ℓ n m : ℕ) : Type _ :=
  { idx : ((Matrix (Fin ℓ) (Fin ℓ) 𝕜)ˣ × (Matrix (Fin n) (Fin n) 𝕜)ˣ) ×
      ((Fin (min ℓ (n + m)) ↪o Fin ℓ) × (Fin (min ℓ (n + m)) ↪o Fin (n + m))) ×
      ((Fin (min ℓ (n + m)) ↪o Fin ℓ) × (Fin (min ℓ (n + m)) ↪o Fin (n + m))) //
    0 < pencilMinorMaxDeg n idx.2.1.2 + pencilMinorMaxDeg n idx.2.2.2 }

/-- Padded Sylvester determinant `p_{σ₁, π₁, σ₂, π₂}^{P, T}(E, A, B)` from `eq:Sylvester_operator`
evaluated on a DAE triple `S = (E, A, B)`. -/
noncomputable def pencilSylvesterDet {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    (α : PencilSylvesterIdx 𝕜 ℓ n m) (S : DAETuple 𝕜 ℓ n m) : 𝕜 :=
  let M := daePencilPoly (α.1.1.1.1 * S.1 * α.1.1.2.1) (α.1.1.1.1 * S.2.1 * α.1.1.2.1)
    (α.1.1.1.1 * S.2.2)
  (Polynomial.sylvester (matrixMinor α.1.2.1.1 α.1.2.1.2 M) (matrixMinor α.1.2.2.1 α.1.2.2.2 M)
    (pencilMinorMaxDeg n α.1.2.1.2) (pencilMinorMaxDeg n α.1.2.2.2)).det

theorem pencilSylvesterDet_def {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    (α : PencilSylvesterIdx 𝕜 ℓ n m) (S : DAETuple 𝕜 ℓ n m) :
    pencilSylvesterDet α S =
      let M := daePencilPoly (α.1.1.1.1 * S.1 * α.1.1.2.1) (α.1.1.1.1 * S.2.1 * α.1.1.2.1)
        (α.1.1.1.1 * S.2.2)
      (Polynomial.sylvester (matrixMinor α.1.2.1.1 α.1.2.1.2 M) (matrixMinor α.1.2.2.1 α.1.2.2.2 M)
        (pencilMinorMaxDeg n α.1.2.1.2) (pencilMinorMaxDeg n α.1.2.2.2)).det := by rfl

/-- Every `pencilSylvesterDet α` is a coordinate-free real polynomial map on `DAETuple 𝕜 ℓ n m`. -/
theorem isRealPolyMap_pencilSylvesterDet {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (α : PencilSylvesterIdx 𝕜 ℓ n m) : IsRealPolyMap (pencilSylvesterDet α) := by
  let idD := IsRealPolyMap.id (E := DAETuple 𝕜 ℓ n m)
  let hP := IsRealPolyMap.const (E := DAETuple 𝕜 ℓ n m) α.1.1.1.1
  let hT := IsRealPolyMap.const (E := DAETuple 𝕜 ℓ n m) α.1.1.2.1
  have hPenc := ((hP.matrixMul idD.fst).matrixMul hT).polyCoeff_daePencilPoly
    ((hP.matrixMul idD.snd.fst).matrixMul hT) (hP.matrixMul idD.snd.snd)
  exact IsRealPolyMap.sylvesterDet
    (IsRealPolyMap.polyCoeff_matrixMinor α.1.2.1.1 α.1.2.1.2 hPenc)
    (IsRealPolyMap.polyCoeff_matrixMinor α.1.2.2.1 α.1.2.2.2 hPenc) _ _

/-- Common zero locus `𝕍 ⊆ DAETuple 𝕜 ℓ n m` of all `pencilSylvesterDet α` (Step `(i_2)`). -/
def pencilDropAlgebraicSet (𝕜 : Type*) [CommRing 𝕜] (ℓ n m : ℕ) : Set (DAETuple 𝕜 ℓ n m) :=
  { S | ∀ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S = 0 }

theorem pencilDropAlgebraicSet_def (𝕜 : Type*) [CommRing 𝕜] (ℓ n m : ℕ) :
    pencilDropAlgebraicSet 𝕜 ℓ n m =
      { S | ∀ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S = 0 } := by rfl

@[simp] lemma mem_pencilDropAlgebraicSet_iff {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    {S : DAETuple 𝕜 ℓ n m} : S ∈ pencilDropAlgebraicSet 𝕜 ℓ n m ↔
      ∀ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S = 0 := by rfl

/-- Complement `𝕍ᶜ ⊆ DAETuple 𝕜 ℓ n m` where some transformed Sylvester resultant is nonzero. -/
def pencilCoprimeOpenSet (𝕜 : Type*) [CommRing 𝕜] (ℓ n m : ℕ) : Set (DAETuple 𝕜 ℓ n m) :=
  { S | ∃ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S ≠ 0 }

theorem pencilCoprimeOpenSet_def (𝕜 : Type*) [CommRing 𝕜] (ℓ n m : ℕ) :
    pencilCoprimeOpenSet 𝕜 ℓ n m =
      { S | ∃ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S ≠ 0 } := by rfl

@[simp] lemma mem_pencilCoprimeOpenSet_iff {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    {S : DAETuple 𝕜 ℓ n m} : S ∈ pencilCoprimeOpenSet 𝕜 ℓ n m ↔
      ∃ α : PencilSylvesterIdx 𝕜 ℓ n m, pencilSylvesterDet α S ≠ 0 := by rfl

/-- `pencilDropAlgebraicSet 𝕜 ℓ n m` is an algebraic subset of `DAETuple 𝕜 ℓ n m`. -/
theorem isAlgebraicSetVS_pencilDropAlgebraicSet (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsAlgebraicSetVS (pencilDropAlgebraicSet 𝕜 ℓ n m) :=
  IsAlgebraicSetVS.iInter_of_isRealPolyMap isRealPolyMap_pencilSylvesterDet

/-- `pencilCoprimeOpenSet 𝕜 ℓ n m` is a Zariski-open subset of `DAETuple 𝕜 ℓ n m`. -/
theorem isZariskiOpenVS_pencilCoprimeOpenSet (𝕜 : Type*) [RCLike 𝕜] (ℓ n m : ℕ) :
    IsZariskiOpenVS (pencilCoprimeOpenSet 𝕜 ℓ n m) :=
  IsZariskiOpenVS.exists_ne_zero_of_isRealPolyMap isRealPolyMap_pencilSylvesterDet

private lemma isUnit_map_det_of_unit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {k : ℕ} (U : (Matrix (Fin k) (Fin k) R)ˣ) : IsUnit ((U.1.map f).det) := by
  have h : (U.1.map f).det = f U.1.det := by
    simpa [RingHom.mapMatrix_apply] using (RingHom.map_det f U.1).symm
  rw [h]; exact ((Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit).map f

/-- Every triple `(E, A, B) ∈ pencilCoprimeOpenSet 𝕜 ℓ n m` has full complex pencil rank
`min ℓ (n + m)` for all `z ∈ ℂ` (chain of implications after `eq:properties_p_polynomials`). -/
theorem rank_daePencilComplex_eq_min_of_mem_pencilCoprimeOpenSet {𝕜 : Type*} [RCLike 𝕜]
    {ℓ n m : ℕ} {S : DAETuple 𝕜 ℓ n m} (hS : S ∈ pencilCoprimeOpenSet 𝕜 ℓ n m) (z : ℂ) :
    (daePencilComplex S.1 S.2.1 S.2.2 z).rank = min ℓ (n + m) := by
  rcases hS with ⟨α, hne⟩
  let P : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := α.1.1.1
  let T : Matrix (Fin n) (Fin n) 𝕜 := α.1.1.2
  let σ₁ := α.1.2.1.1; let π₁ := α.1.2.1.2; let σ₂ := α.1.2.2.1; let π₂ := α.1.2.2.2
  let M := daePencilPoly (P * S.1 * T) (P * S.2.1 * T) (P * S.2.2)
  have hd₁ := (coeff_matrixMinor_daePencilPoly σ₁ π₁ (P * S.1 * T) (P * S.2.1 * T) (P * S.2.2)).1
  have hd₂ := (coeff_matrixMinor_daePencilPoly σ₂ π₂ (P * S.1 * T) (P * S.2.1 * T) (P * S.2.2)).1
  have hnot := (sylvester_det_eq_zero_iff hd₁ hd₂ α.2).not.mp hne
  push Not at hnot
  let φ : 𝕜 →+* ℂ := (rclikeToComplex 𝕜).toRingHom
  have hmul : P.map (rclikeToComplex 𝕜) * daePencilComplex S.1 S.2.1 S.2.2 z *
      blockDiag2 (T.map (rclikeToComplex 𝕜)) (1 : Matrix (Fin m) (Fin m) ℂ) =
        daePencilComplex (P * S.1 * T) (P * S.2.1 * T) (P * S.2.2) z := by
    rw [map_rclikeToComplex_mul_daePencilComplex, daePencilComplex_def, daePencilComplex_def,
      blockCols2_mul_blockDiag2, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul]
    simp only [← Matrix.map_mul (f := rclikeToComplex 𝕜)]
  have hP_det : IsUnit (P.map (rclikeToComplex 𝕜)).det := by
    simpa [show P.map (rclikeToComplex 𝕜) = P.map φ by ext; rfl] using
      isUnit_map_det_of_unit φ α.1.1.1
  have hT_det : IsUnit (T.map (rclikeToComplex 𝕜)).det := by
    simpa [show T.map (rclikeToComplex 𝕜) = T.map φ by ext; rfl] using
      isUnit_map_det_of_unit φ α.1.1.2
  have hTR_det :
      IsUnit (blockDiag2 (T.map (rclikeToComplex 𝕜)) (1 : Matrix (Fin m) (Fin m) ℂ)).det := by
    simpa [det_blockDiag2] using hT_det
  have hr_eq : (daePencilComplex (P * S.1 * T) (P * S.2.1 * T) (P * S.2.2) z).rank =
      (daePencilComplex S.1 S.2.1 S.2.2 z).rank := by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hTR_det,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP_det]
  rw [← hr_eq, rank_eq_min_iff_exists_matrixMinor_ne_zero]
  by_cases h1 : Polynomial.eval₂ φ z (matrixMinor σ₁ π₁ M) = 0
  · exact ⟨σ₂, π₂, by rw [matrixMinor_daePencilComplex]; exact hnot.2 z h1⟩
  · exact ⟨σ₁, π₁, by rw [matrixMinor_daePencilComplex]; exact h1⟩

/-! ### SVD Unit Normalization and Port-Hamiltonian Witnesses (Steps `(i_4)`, `(i_5)`, `ℓ < n`) -/

private def rectId (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (ℓ n : ℕ) : Matrix (Fin ℓ) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private def tridiagSkew (𝕜 : Type*) [Ring 𝕜] (ℓ : ℕ) : Matrix (Fin ℓ) (Fin ℓ) 𝕜 :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then -1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

private lemma tridiagSkew_skew {𝕜 : Type*} [Ring 𝕜] [StarRing 𝕜] (ℓ : ℕ) :
    tridiagSkew 𝕜 ℓ = -(tridiagSkew 𝕜 ℓ)ᴴ := by
  ext i j; simp only [tridiagSkew, Matrix.of_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
  split_ifs <;> simp; omega

private lemma tridiagSkew_mul_rectId_apply {𝕜 : Type*} [Ring 𝕜] {ℓ n : ℕ}
    (i : Fin ℓ) (j : Fin n) :
    (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) i j =
      if (j : ℕ) < ℓ then
        (if (i : ℕ) + 1 = (j : ℕ) then -1 else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : (j : ℕ) < ℓ
  · simp only [hj, ↓reduceIte]; rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp [tridiagSkew, rectId]
    · intro k _ hk; simp [rectId, show (k : ℕ) ≠ (j : ℕ) from fun h ↦ hk (Fin.ext h)]
    · simp
  · simp only [hj, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [rectId, show (k : ℕ) ≠ j by omega]

private lemma finSplitEquiv_symm_of_lt {k m : ℕ} (hkm : k ≤ m) {i : Fin m} (hi : (i : ℕ) < k) :
    (finSplitEquiv hkm).symm i = Sum.inl ⟨i, hi⟩ :=
  (finSplitEquiv hkm).symm_apply_eq.mpr (Fin.ext (by simp [finSplitEquiv_def]))

private lemma finSplitEquiv_symm_of_ge {k m : ℕ} (hkm : k ≤ m) {i : Fin m} (hi : k ≤ (i : ℕ)) :
    (finSplitEquiv hkm).symm i = Sum.inr ⟨i - k, by omega⟩ :=
  (finSplitEquiv hkm).symm_apply_eq.mpr (Fin.ext (by simp [finSplitEquiv_def]; omega))

private lemma exists_units_mul_eq_rectId {𝕜 : Type*} [RCLike 𝕜] {ℓ n : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n) :
    ∃ (L : (Matrix (Fin ℓ) (Fin ℓ) 𝕜)ˣ) (T : (Matrix (Fin n) (Fin n) 𝕜)ˣ),
      (L : Matrix (Fin ℓ) (Fin ℓ) 𝕜) * E * (T : Matrix (Fin n) (Fin n) 𝕜) = rectId 𝕜 ℓ n := by
  obtain ⟨hkℓ, hkn, P, T, σ, _, _, _, hP, hT, hσ, _, hPET, _⟩ :=
    exists_unitary_svd_symmPair (E := E) (Q := 0) (by simp)
  let d : Fin ℓ → 𝕜 := fun i ↦ if hi : (i : ℕ) < E.rank then ((σ ⟨i, hi⟩ : 𝕜))⁻¹ else 1
  have hd (i : Fin ℓ) : d i ≠ 0 := by
    dsimp only [d]; split_ifs with hi
    · exact inv_ne_zero (RCLike.ofReal_ne_zero.mpr (hσ ⟨i, hi⟩).ne')
    · exact one_ne_zero
  have hDu : IsUnit (Matrix.diagonal d) := (Matrix.isUnit_iff_isUnit_det _).mpr <|
    Matrix.det_diagonal (d := d) ▸ IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)
  have hPP : P * Pᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hP
  have hTT : T * Tᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hT
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr <|
    IsUnit.of_mul_eq_one Pᴴ.det (by rw [← Matrix.det_mul, hPP, Matrix.det_one])
  have hTu : IsUnit T := (Matrix.isUnit_iff_isUnit_det T).mpr <|
    IsUnit.of_mul_eq_one Tᴴ.det (by rw [← Matrix.det_mul, hTT, Matrix.det_one])
  refine ⟨(hDu.mul hPu).unit, hTu.unit, ?_⟩
  change Matrix.diagonal d * P * E * T = rectId 𝕜 ℓ n
  rw [show Matrix.diagonal d * P * E * T = Matrix.diagonal d * (P * E * T) by
    simp only [Matrix.mul_assoc], hPET]
  ext i j; rw [Matrix.diagonal_mul, splitBlock2x2_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  by_cases hi : (i : ℕ) < E.rank
  · by_cases hj : (j : ℕ) < E.rank
    · rw [finSplitEquiv_symm_of_lt hkℓ hi, finSplitEquiv_symm_of_lt hkn hj]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hfin : (⟨i, hi⟩ : Fin E.rank) = ⟨j, hj⟩ := Fin.ext hij
        have hnz : (σ ⟨j, hj⟩ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hσ ⟨j, hj⟩).ne'
        have hdi : d i = ((σ ⟨j, hj⟩ : 𝕜))⁻¹ := by simp only [d, hi, ↓reduceDIte, hfin]
        rw [Matrix.fromBlocks_apply₁₁, hfin, Matrix.diagonal_apply_eq, hdi, inv_mul_cancel₀ hnz]
        simp [rectId, hij]
      · have hfin : (⟨i, hi⟩ : Fin E.rank) ≠ ⟨j, hj⟩ := fun h ↦ hij (congrArg Fin.val h)
        rw [Matrix.fromBlocks_apply₁₁, Matrix.diagonal_apply_ne _ hfin]; simp [hij, rectId]
    · rw [finSplitEquiv_symm_of_lt hkℓ hi, finSplitEquiv_symm_of_ge hkn (Nat.le_of_not_lt hj)]
      simp [rectId, show (i : ℕ) ≠ (j : ℕ) by omega]
  · rw [finSplitEquiv_symm_of_ge hkℓ (Nat.le_of_not_lt hi)]
    by_cases hj : (j : ℕ) < E.rank
    · rw [finSplitEquiv_symm_of_lt hkn hj]; simp [rectId, show (i : ℕ) ≠ (j : ℕ) by omega]
    · rw [finSplitEquiv_symm_of_ge hkn (Nat.le_of_not_lt hj)]
      simp [rectId, show (i : ℕ) ≠ (j : ℕ) by omega]

private lemma exists_sigmaH_slice_of_model {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n)
    (J_std : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (hJ : J_std = -J_stdᴴ) (B_std : Matrix (Fin ℓ) (Fin m) 𝕜) :
    ∃ (L : (Matrix (Fin ℓ) (Fin ℓ) 𝕜)ˣ) (T : (Matrix (Fin n) (Fin n) 𝕜)ˣ)
      (J₀ : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (Q₀ : Matrix (Fin ℓ) (Fin n) 𝕜)
      (B₀ : Matrix (Fin ℓ) (Fin m) 𝕜),
      (E, J₀, Q₀, B₀) ∈ sigmaH 𝕜 ℓ n m ∧
        (L : Matrix (Fin ℓ) (Fin ℓ) 𝕜) * E * (T : Matrix (Fin n) (Fin n) 𝕜) = rectId 𝕜 ℓ n ∧
        (L : Matrix (Fin ℓ) (Fin ℓ) 𝕜) * (J₀ * Q₀) * (T : Matrix (Fin n) (Fin n) 𝕜) =
          J_std * rectId 𝕜 ℓ n ∧
        (L : Matrix (Fin ℓ) (Fin ℓ) 𝕜) * B₀ = B_std := by
  obtain ⟨L, T, hLET⟩ := exists_units_mul_eq_rectId hE
  let Lm : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := L
  let Linv : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := ↑L⁻¹
  let Tm : Matrix (Fin n) (Fin n) 𝕜 := T
  have hLL : Lm * Linv = 1 := L.mul_inv
  let J₀ : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := Linv * J_std * Linvᴴ
  let Q₀ : Matrix (Fin ℓ) (Fin n) 𝕜 := Lmᴴ * (Lm * E)
  let B₀ : Matrix (Fin ℓ) (Fin m) 𝕜 := Linv * B_std
  have hLB : Lm * B₀ = B_std := by dsimp only [B₀]; rw [← Matrix.mul_assoc, hLL, Matrix.one_mul]
  refine ⟨L, T, J₀, Q₀, B₀, ?_, hLET, ?_, hLB⟩
  · rw [mem_sigmaH_iff]; refine ⟨?_, ?_⟩
    · have hJh : J_stdᴴ = -J_std := by conv_rhs => rw [hJ, neg_neg]
      dsimp only [J₀]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hJh]
      simp [Matrix.mul_assoc]
    · have hgram : Eᴴ * Q₀ = (Lm * E)ᴴ * (Lm * E) := by
        simp only [Q₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hgram]; exact Matrix.posSemidef_conjTranspose_mul_self (Lm * E)
  · calc Lm * (J₀ * Q₀) * Tm
        = (Lm * Linv) * J_std * (Lm * Linv)ᴴ * (Lm * E * Tm) := by
            simp only [J₀, Q₀, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = J_std * rectId 𝕜 ℓ n := by
            rw [hLL, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hLET]

/-- Given `E` with `E.rank = min ℓ n`, there exists `B` with `(blockCols2 E B).rank = min ℓ (n + m)`
(basis-completion step of Proposition 3.11(a)). -/
theorem exists_blockCols2_rank_eq_min_of_rank_eq_min {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n) :
    ∃ B : Matrix (Fin ℓ) (Fin m) 𝕜, (blockCols2 E B).rank = min ℓ (n + m) := by
  let B_comp : Matrix (Fin ℓ) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ if (i : ℕ) = n + (j : ℕ) then 1 else 0
  obtain ⟨L, T, _, _, B₀, _, hLET, _, hLB⟩ := exists_sigmaH_slice_of_model hE 0 (by simp) B_comp
  refine ⟨B₀, ?_⟩
  let Lm : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := L
  let Tm : Matrix (Fin n) (Fin n) 𝕜 := T
  have hmul : Lm * blockCols2 E B₀ * blockDiag2 Tm (1 : Matrix (Fin m) (Fin m) 𝕜) =
      blockCols2 (rectId 𝕜 ℓ n) B_comp := by
    rw [mul_blockCols2, blockCols2_mul_blockDiag2, Matrix.mul_one, hLET, hLB]
  have hTRdet : IsUnit (blockDiag2 Tm (1 : Matrix (Fin m) (Fin m) 𝕜)).det := by
    simpa [det_blockDiag2] using (Matrix.isUnit_iff_isUnit_det Tm).mp T.isUnit
  have hLdet := (Matrix.isUnit_iff_isUnit_det Lm).mp L.isUnit
  have hrank : (blockCols2 E B₀).rank = (blockCols2 (rectId 𝕜 ℓ n) B_comp).rank := by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hTRdet,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hLdet]
  rw [hrank, rank_eq_min_iff_exists_matrixMinor_ne_zero]
  let σ : Fin (min ℓ (n + m)) ↪o Fin ℓ := Fin.castLEOrderEmb (Nat.min_le_left ℓ (n + m))
  let π : Fin (min ℓ (n + m)) ↪o Fin (n + m) := Fin.castLEOrderEmb (Nat.min_le_right ℓ (n + m))
  refine ⟨σ, π, ?_⟩
  have hsub : (blockCols2 (rectId 𝕜 ℓ n) B_comp).submatrix σ π = 1 := by
    ext i j; obtain ⟨j₁ | j₂, hj⟩ := finSumFinEquiv.surjective (π j)
    · have hval : (j₁ : ℕ) = (j : ℕ) := by simpa [π] using congrArg Fin.val hj
      rw [Matrix.submatrix_apply, ← hj, finSumFinEquiv_apply_left, blockCols2_apply_castAdd]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; simp [σ, rectId, hval]
      · simp [σ, rectId, hval, Matrix.one_apply_ne hij, Fin.val_ne_of_ne hij]
    · have hval : n + (j₂ : ℕ) = (j : ℕ) := by simpa [π] using congrArg Fin.val hj
      rw [Matrix.submatrix_apply, ← hj, finSumFinEquiv_apply_right, blockCols2_apply_natAdd]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq]; simp [σ, B_comp, hval]
      · simp [σ, B_comp, hval, Matrix.one_apply_ne hij, Fin.val_ne_of_ne hij]
  rw [matrixMinor_def, hsub, Matrix.det_one]; exact one_ne_zero

/-- Given `0 < n`, `n + m < ℓ`, and `E` with `E.rank = min ℓ n`, there exist `(J, Q, B)` with
`(E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m` and `(blockCols3 E (J * Q) B).rank = min ℓ (2 * n + m)`
(Proposition 3.11(b), `lem:main_result_1`). -/
theorem exists_sigmaH_blockCols3_rank_eq_min_of_gt_add {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (hn : 0 < n) (hgt : n + m < ℓ) {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n) :
    ∃ (J : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (Q : Matrix (Fin ℓ) (Fin n) 𝕜)
      (B : Matrix (Fin ℓ) (Fin m) 𝕜),
      (E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m ∧ (blockCols3 E (J * Q) B).rank = min ℓ (2 * n + m) := by
  let J_sh : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := Matrix.of fun i j ↦
    if (i : ℕ) = n + m + (j : ℕ) then 1 else if (j : ℕ) = n + m + (i : ℕ) then -1 else 0
  have hJ_sh : J_sh = -J_shᴴ := by
    ext i j; simp only [J_sh, Matrix.of_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
    split_ifs <;> simp; omega
  let B_comp : Matrix (Fin ℓ) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ if (i : ℕ) = n + (j : ℕ) then 1 else 0
  obtain ⟨L, T, J₀, Q₀, B₀, hmem, hLET, hLJQ, hLB⟩ :=
    exists_sigmaH_slice_of_model hE J_sh hJ_sh B_comp
  refine ⟨J₀, Q₀, B₀, hmem, ?_⟩
  let Lm : Matrix (Fin ℓ) (Fin ℓ) 𝕜 := L
  let Tm : Matrix (Fin n) (Fin n) 𝕜 := T
  let TR := blockDiag2 (blockDiag2 Tm Tm) (1 : Matrix (Fin m) (Fin m) 𝕜)
  have hTR_det : IsUnit TR.det := by
    have hTu := (Matrix.isUnit_iff_isUnit_det Tm).mp T.isUnit
    simpa [TR, det_blockDiag2] using hTu.mul hTu
  have hL_det := (Matrix.isUnit_iff_isUnit_det Lm).mp L.isUnit
  have hmul : Lm * blockCols3 E (J₀ * Q₀) B₀ * TR =
      blockCols3 (rectId 𝕜 ℓ n) (J_sh * rectId 𝕜 ℓ n) B_comp := by
    rw [mul_blockCols3, blockCols3_def, blockCols2_mul_blockDiag2, blockCols2_mul_blockDiag2,
      Matrix.mul_one, hLET, hLJQ, hLB, ← blockCols3_def]
  have hrank : (blockCols3 E (J₀ * Q₀) B₀).rank =
      (blockCols3 (rectId 𝕜 ℓ n) (J_sh * rectId 𝕜 ℓ n) B_comp).rank := by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hTR_det,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL_det]
  rw [hrank]
  let M₃ := blockCols3 (rectId 𝕜 ℓ n) (J_sh * rectId 𝕜 ℓ n) B_comp
  have hh : M₃.rank ≤ ℓ := by simpa using Matrix.rank_le_card_height M₃
  have hw : M₃.rank ≤ 2 * n + m := by
    have h0 : M₃.rank ≤ n + n + m := by simpa using Matrix.rank_le_card_width M₃
    omega
  refine le_antisymm (le_min hh hw) (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ?_)
  let d := min ℓ (2 * n + m)
  let colMap : Fin d → Fin (n + n + m) := fun k ↦
    if hk1 : (k : ℕ) < n then Fin.castAdd m (Fin.castAdd n ⟨k, hk1⟩)
    else if hk2 : (k : ℕ) < n + m then Fin.natAdd (n + n) ⟨(k : ℕ) - n, by omega⟩
    else Fin.castAdd m (Fin.natAdd n ⟨(k : ℕ) - (n + m), by omega⟩)
  have hcol_inj : Function.Injective colMap := by
    intro a b hab; dsimp only [colMap] at hab
    split_ifs at hab <;> simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hab <;> omega
  let rowEmb := Fin.castLEEmb (Nat.min_le_left ℓ (2 * n + m))
  refine ⟨rowEmb, Function.Embedding.mk colMap hcol_inj, ?_⟩
  have hsub : M₃.submatrix rowEmb (Function.Embedding.mk colMap hcol_inj) = 1 := by
    ext i j; have hij_iff : i = j ↔ (i : ℕ) = (j : ℕ) := Fin.ext_iff
    have hrow : (rowEmb i : ℕ) = i := rfl
    change M₃ (rowEmb i) (colMap j) = (1 : Matrix (Fin d) (Fin d) 𝕜) i j
    by_cases hj1 : (j : ℕ) < n
    · have hcol : colMap j = Fin.castAdd m (Fin.castAdd n ⟨j, hj1⟩) := by simp [colMap, hj1]
      rw [hcol]; dsimp only [M₃]; rw [blockCols3_def, blockCols2_apply_castAdd,
        blockCols2_apply_castAdd, rectId, Matrix.of_apply]
      simp only [hrow, Matrix.one_apply, hij_iff]
    · by_cases hj2 : (j : ℕ) < n + m
      · have hcol : colMap j = Fin.natAdd (n + n) ⟨(j : ℕ) - n, by omega⟩ := by
          simp [colMap, hj1, hj2]
        rw [hcol]; dsimp only [M₃, B_comp]; rw [blockCols3_def, blockCols2_apply_natAdd,
          Matrix.of_apply]; simp only [hrow, Matrix.one_apply, hij_iff]
        split_ifs <;> first | rfl | omega
      · have hcol : colMap j = Fin.castAdd m (Fin.natAdd n ⟨(j : ℕ) - (n + m), by omega⟩) := by
          simp [colMap, hj1, hj2]
        rw [hcol]; dsimp only [M₃]; rw [blockCols3_def, blockCols2_apply_castAdd,
          blockCols2_apply_natAdd, Matrix.mul_apply,
          Finset.sum_eq_single ⟨(j : ℕ) - (n + m), by omega⟩]
        · dsimp only [J_sh, rectId]; rw [Matrix.of_apply, Matrix.of_apply]
          simp only [hrow, ↓reduceIte, mul_one, Matrix.one_apply, hij_iff]
          split_ifs <;> first | rfl | omega
        · intro r _ hr; simp [rectId, show (r : ℕ) ≠ (j : ℕ) - (n + m) from fun h ↦ hr (Fin.ext h)]
        · simp
  change (M₃.submatrix rowEmb (Function.Embedding.mk colMap hcol_inj)).det ≠ 0
  rw [hsub, Matrix.det_one]; exact one_ne_zero

private lemma mem_pencilCoprimeOpenSet_of_model {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n) (B_std : Matrix (Fin ℓ) (Fin m) 𝕜)
    (σ₁ σ₂ : Fin (min ℓ (n + m)) ↪o Fin ℓ) (π₁ π₂ : Fin (min ℓ (n + m)) ↪o Fin (n + m))
    (hdeg_pos : 0 < pencilMinorMaxDeg n π₁)
    (hM₁ : matrixMinor σ₁ π₁ (blockCols2 (rectId 𝕜 ℓ n) B_std) ≠ 0) (c : 𝕜) (hc : c ≠ 0)
    (hM₂ : matrixMinor σ₂ π₂
      (daePencilPoly (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) B_std) = Polynomial.C c) :
    ∃ J Q B, (E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m ∧
      conservativeToDAE (E, J, Q, B) ∈ pencilCoprimeOpenSet 𝕜 ℓ n m := by
  obtain ⟨L, T, J₀, Q₀, B₀, hmem, hLET, hLJQ, hLB⟩ :=
    exists_sigmaH_slice_of_model hE (tridiagSkew 𝕜 ℓ) (tridiagSkew_skew ℓ) B_std
  have hsum_pos : 0 < pencilMinorMaxDeg n π₁ + pencilMinorMaxDeg n π₂ := by omega
  let α : PencilSylvesterIdx 𝕜 ℓ n m := ⟨((L, T), (σ₁, π₁), (σ₂, π₂)), hsum_pos⟩
  refine ⟨J₀, Q₀, B₀, hmem, ⟨α, ?_⟩⟩
  rw [pencilSylvesterDet_def, conservativeToDAE_mk]; dsimp only [α]; rw [hLET, hLJQ, hLB]
  let P₀ := daePencilPoly (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) B_std
  obtain ⟨hd₁, hc₁⟩ := coeff_matrixMinor_daePencilPoly σ₁ π₁
    (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) B_std
  obtain ⟨hd₂, _⟩ := coeff_matrixMinor_daePencilPoly σ₂ π₂
    (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) B_std
  have hlead : (matrixMinor σ₁ π₁ P₀).coeff (pencilMinorMaxDeg n π₁) ≠ 0 ∨
      (matrixMinor σ₂ π₂ P₀).coeff (pencilMinorMaxDeg n π₂) ≠ 0 := Or.inl (hc₁.symm ▸ hM₁)
  intro hzero
  obtain ⟨z, _, hz₂⟩ := (sylvester_det_eq_zero_iff_of_coeff_ne_zero hd₁ hd₂ hsum_pos hlead).mp hzero
  rw [hM₂, Polynomial.eval₂_C] at hz₂
  exact hc ((rclikeToComplex_eq_zero (𝕜 := 𝕜)).mp hz₂)

private lemma blockCols2_rectId_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {ℓ n m : ℕ}
    (b : ℕ → ℕ → 𝕜) (r : Fin ℓ) (c : Fin (n + m)) :
    blockCols2 (rectId 𝕜 ℓ n) (Matrix.of fun i j ↦ b i j) r c =
      if (c : ℕ) < n then (if (r : ℕ) = (c : ℕ) then 1 else 0) else b r ((c : ℕ) - n) := by
  obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective c
  · rw [finSumFinEquiv_apply_left, blockCols2_apply_castAdd, rectId, Matrix.of_apply]
    simp only [Fin.val_castAdd, j₁.isLt, ↓reduceIte]
  · simp

private lemma daePencilPoly_model_apply {𝕜 : Type*} [CommRing 𝕜] {ℓ n m : ℕ}
    (b : ℕ → ℕ → 𝕜) (r : Fin ℓ) (c : Fin (n + m)) (hcℓ : (c : ℕ) < n → (c : ℕ) < ℓ) :
    daePencilPoly (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n) (Matrix.of fun i j ↦ b i j) r c =
      if (c : ℕ) < n then
        (if (r : ℕ) = (c : ℕ) then Polynomial.X else 0) -
          Polynomial.C (if (r : ℕ) + 1 = (c : ℕ) then -1
            else if (c : ℕ) + 1 = (r : ℕ) then 1 else 0)
      else Polynomial.C (b r ((c : ℕ) - n)) := by
  obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective c
  · have hj₁ℓ : (j₁ : ℕ) < ℓ := hcℓ (by simp)
    rw [finSumFinEquiv_apply_left, daePencilPoly_def, blockCols2_apply_castAdd, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul,
      tridiagSkew_mul_rectId_apply, rectId, Matrix.of_apply]
    simp only [Fin.val_castAdd, j₁.isLt, hj₁ℓ, ↓reduceIte]; split_ifs <;> simp
  · simp [daePencilPoly_def]

private lemma det_eq_one_of_lower {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (hlow : A.IsLowerTriangular) (hdiag : ∀ j, A j j = 1) : A.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular A hlow, Finset.prod_congr rfl fun j _ ↦ hdiag j]; simp

private lemma det_eq_one_of_upper {R : Type*} [CommRing R] {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (hup : A.IsUpperTriangular) (hdiag : ∀ j, A j j = 1) : A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hup, Finset.prod_congr rfl fun j _ ↦ hdiag j]; simp

/-- Master witness theorem for Proposition 3.11(i)–(j): whenever `0 < ℓ`, `0 < n`, `0 < m`,
`ℓ ≠ n + m`, and `E.rank = min ℓ n`, there exist `(J, Q, B)` with `(E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m`
and `(E, J * Q, B) ∈ pencilCoprimeOpenSet 𝕜 ℓ n m`. -/
theorem exists_sigmaH_mem_pencilCoprimeOpenSet {𝕜 : Type*} [RCLike 𝕜] {ℓ n m : ℕ}
    (hℓ : 0 < ℓ) (hn : 0 < n) (hm : 0 < m) (hne : ℓ ≠ n + m)
    {E : Matrix (Fin ℓ) (Fin n) 𝕜} (hE : E.rank = min ℓ n) :
    ∃ (J : Matrix (Fin ℓ) (Fin ℓ) 𝕜) (Q : Matrix (Fin ℓ) (Fin n) 𝕜)
      (B : Matrix (Fin ℓ) (Fin m) 𝕜),
      (E, J, Q, B) ∈ sigmaH 𝕜 ℓ n m ∧
        conservativeToDAE (E, J, Q, B) ∈ pencilCoprimeOpenSet 𝕜 ℓ n m := by
  let σ₁ : Fin (min ℓ (n + m)) ↪o Fin ℓ := Fin.castLEOrderEmb (Nat.min_le_left ℓ (n + m))
  let π₁ : Fin (min ℓ (n + m)) ↪o Fin (n + m) := Fin.castLEOrderEmb (Nat.min_le_right ℓ (n + m))
  have hσ₁ (x : Fin (min ℓ (n + m))) : (σ₁ x : ℕ) = x := rfl
  have hπ₁ (x : Fin (min ℓ (n + m))) : (π₁ x : ℕ) = x := rfl
  have hdeg_pos : 0 < pencilMinorMaxDeg n π₁ := by
    rw [pencilMinorMaxDeg_def]
    have h0 : (⟨0, by omega⟩ : Fin (min ℓ (n + m))) ∈ Finset.univ := Finset.mem_univ _
    exact lt_of_lt_of_le (by simp [hπ₁, hn]) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)
  by_cases hlt_state : ℓ < n
  · -- Case `ℓ < n` (lines 1612–1674)
    let b : ℕ → ℕ → 𝕜 := fun r c ↦ if r + 1 = ℓ ∧ c = 0 then 1 else 0
    let f₂ : Fin (min ℓ (n + m)) → Fin (n + m) :=
      fun k ↦ if (k : ℕ) + 1 < ℓ then ⟨(k : ℕ) + 1, by omega⟩ else ⟨n, by omega⟩
    let π₂ : Fin (min ℓ (n + m)) ↪o Fin (n + m) := OrderEmbedding.ofStrictMono f₂
      (fun x y hxy ↦ by
        have hx := x.2; have hy := y.2; have hxy' : (x : ℕ) < (y : ℕ) := hxy
        change (f₂ x : ℕ) < (f₂ y : ℕ); dsimp only [f₂]; split_ifs <;> simp only <;> omega)
    have hπ₂ (k : Fin (min ℓ (n + m))) :
        (π₂ k : ℕ) = if (k : ℕ) + 1 < ℓ then (k : ℕ) + 1 else n := by
      change (f₂ k : ℕ) = _; dsimp only [f₂]; split_ifs <;> rfl
    refine mem_pencilCoprimeOpenSet_of_model hE (Matrix.of fun i j ↦ b i j) σ₁ σ₁ π₁ π₂ hdeg_pos ?_
      1 one_ne_zero ?_
    · rw [matrixMinor_def, det_eq_one_of_lower _ (fun i j hij ↦ ?_) (fun j ↦ ?_)]
      · exact one_ne_zero
      · have hij' : (i : ℕ) < (j : ℕ) := hij
        change blockCols2 _ _ (σ₁ i) (π₁ j) = 0; rw [blockCols2_rectId_apply, hσ₁, hπ₁]
        (split_ifs <;> try omega); rfl
      · have hj := j.2
        change blockCols2 _ _ (σ₁ j) (π₁ j) = 1; rw [blockCols2_rectId_apply, hσ₁, hπ₁]
        (split_ifs <;> try omega); rfl
    · have hcℓ (k : Fin (min ℓ (n + m))) : (π₂ k : ℕ) < n → (π₂ k : ℕ) < ℓ := by
        rw [hπ₂]; split_ifs <;> omega
      rw [matrixMinor_def, map_one, det_eq_one_of_lower _ (fun i k hik ↦ ?_) (fun k ↦ ?_)]
      · have hik' : (i : ℕ) < (k : ℕ) := hik; have hk_lt := k.2
        change daePencilPoly _ _ _ (σ₁ i) (π₂ k) = 0
        rw [daePencilPoly_model_apply b (σ₁ i) (π₂ k) (hcℓ k), hσ₁, hπ₂]; dsimp only [b]
        (split_ifs <;> try omega); all_goals simp
      · have hk_lt := k.2; change daePencilPoly _ _ _ (σ₁ k) (π₂ k) = 1
        rw [daePencilPoly_model_apply b (σ₁ k) (π₂ k) (hcℓ k), hσ₁, hπ₂]; dsimp only [b]
        (split_ifs <;> try omega); all_goals simp
  · have hnℓ : n ≤ ℓ := Nat.le_of_not_lt hlt_state
    rcases lt_or_gt_of_ne hne with hlt_add | hgt_add
    · -- Step `(i_4)` (`n ≤ ℓ` and `ℓ < n + m`)
      let b : ℕ → ℕ → 𝕜 := fun r c ↦ if r = n + c ∨ r + 1 = n + c then 1 else 0
      let π₂ : Fin (min ℓ (n + m)) ↪o Fin (n + m) := OrderEmbedding.ofStrictMono
        (fun k ↦ ⟨(k : ℕ) + 1, by omega⟩) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      have hπ₂ (k : Fin (min ℓ (n + m))) : (π₂ k : ℕ) = (k : ℕ) + 1 := rfl
      refine mem_pencilCoprimeOpenSet_of_model hE (Matrix.of fun i j ↦ b i j) σ₁ σ₁ π₁ π₂ hdeg_pos
        ?_ 1 one_ne_zero ?_
      · rw [matrixMinor_def, det_eq_one_of_upper _ (fun i j hij ↦ ?_) (fun j ↦ ?_)]
        · exact one_ne_zero
        · have hij' : (j : ℕ) < (i : ℕ) := hij; change blockCols2 _ _ (σ₁ i) (π₁ j) = 0
          rw [blockCols2_rectId_apply, hσ₁, hπ₁]; dsimp only [b]
          (split_ifs <;> try omega); all_goals rfl
        · change blockCols2 _ _ (σ₁ j) (π₁ j) = 1; rw [blockCols2_rectId_apply, hσ₁, hπ₁]
          dsimp only [b]; (split_ifs <;> try omega); all_goals rfl
      · rw [matrixMinor_def, map_one, det_eq_one_of_lower _ (fun i k hik ↦ ?_) (fun k ↦ ?_)]
        · have hik' : (i : ℕ) < (k : ℕ) := hik; change daePencilPoly _ _ _ (σ₁ i) (π₂ k) = 0
          rw [daePencilPoly_model_apply b (σ₁ i) (π₂ k) (by omega), hσ₁, hπ₂]; dsimp only [b]
          (split_ifs <;> try omega); all_goals simp
        · change daePencilPoly _ _ _ (σ₁ k) (π₂ k) = 1
          rw [daePencilPoly_model_apply b (σ₁ k) (π₂ k) (by omega), hσ₁, hπ₂]; dsimp only [b]
          (split_ifs <;> try omega); all_goals simp
    · -- Step `(i_5)` (`n + m < ℓ`)
      let b : ℕ → ℕ → 𝕜 := fun r c ↦ if r = n + c ∨ r = n + c + 1 then 1 else 0
      let σ₂ : Fin (min ℓ (n + m)) ↪o Fin ℓ := OrderEmbedding.ofStrictMono
        (fun i ↦ ⟨(i : ℕ) + 1, by omega⟩) (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      have hσ₂ (i : Fin (min ℓ (n + m))) : (σ₂ i : ℕ) = (i : ℕ) + 1 := rfl
      refine mem_pencilCoprimeOpenSet_of_model hE (Matrix.of fun i j ↦ b i j) σ₁ σ₂ π₁ π₁ hdeg_pos
        ?_ ((-1 : 𝕜) ^ n) (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) ?_
      · rw [matrixMinor_def, det_eq_one_of_lower _ (fun i j hij ↦ ?_) (fun j ↦ ?_)]
        · exact one_ne_zero
        · have hij' : (i : ℕ) < (j : ℕ) := hij; change blockCols2 _ _ (σ₁ i) (π₁ j) = 0
          rw [blockCols2_rectId_apply, hσ₁, hπ₁]; dsimp only [b]
          (split_ifs <;> try omega); all_goals rfl
        · change blockCols2 _ _ (σ₁ j) (π₁ j) = 1; rw [blockCols2_rectId_apply, hσ₁, hπ₁]
          dsimp only [b]; (split_ifs <;> try omega); all_goals rfl
      · rw [matrixMinor_def]
        let A₂ := (daePencilPoly (rectId 𝕜 ℓ n) (tridiagSkew 𝕜 ℓ * rectId 𝕜 ℓ n)
          (Matrix.of fun i j ↦ b i j)).submatrix σ₂ π₁
        have hup : A₂.IsUpperTriangular := fun i k hik ↦ by
          have hik' : (k : ℕ) < (i : ℕ) := hik; change daePencilPoly _ _ _ (σ₂ i) (π₁ k) = 0
          rw [daePencilPoly_model_apply b (σ₂ i) (π₁ k) (by omega), hσ₂, hπ₁]; dsimp only [b]
          (split_ifs <;> try omega); all_goals simp
        have hdiag (k : Fin (min ℓ (n + m))) :
            A₂ k k = if (k : ℕ) < n then Polynomial.C (-1) else 1 := by
          change daePencilPoly _ _ _ (σ₂ k) (π₁ k) = _
          rw [daePencilPoly_model_apply b (σ₂ k) (π₁ k) (by omega), hσ₂, hπ₁]; dsimp only [b]
          (split_ifs <;> try omega); all_goals simp
        change A₂.det = Polynomial.C ((-1 : 𝕜) ^ n)
        rw [Matrix.det_of_isUpperTriangular hup, Finset.prod_congr rfl fun k _ ↦ hdiag k]
        let e : Fin (n + m) ≃ Fin (min ℓ (n + m)) :=
          finCongr (Nat.min_eq_right (Nat.le_of_lt hgt_add)).symm
        rw [← Equiv.prod_comp e, Fin.prod_univ_add]; simp [e]
end Papers.arxiv_2302_05156
