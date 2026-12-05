module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06516.ExtendedRKCore

/-!
# Quadratic Invariants and Symplecticity of Extended Runge–Kutta Methods

Formalization of Section 3 (Proposition 3: quadratic-invariant conservation and symplectic flow
preservation under $V^\top M V = 0$ and vanishing auxiliary weights $b_i = 0$ for $i > s$, together
with equivalence to `ButcherTableau.IsSymplecticTableau` on the reduced $s$-stage tableau and
local smooth symplectic flow preservation on Banach spaces) of Robert I McLachlan, *"Runge--Kutta
methods determined from extended phase space methods for Hamiltonian systems"*,
`arXiv:2308.06516v1`.

## Main declarations

- `Papers.arxiv_2308_06516.ExtendedRKTableau.paddedMatrix`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.symplecticMatrix`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.transpose_symplecticMatrix`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.IsNullspaceBasis`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.HasFullRankConstraints.exists_isNullspaceBasis`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.exists_nullspace_expansion_of_ker_le`: zero-padded
  stage matrix, symmetric `m × m` extended symplecticity matrix `M`, constraint nullspace bases
  `V`, and module-level nullspace slope expansion.
- `Papers.arxiv_2308_06516.ExtendedRKTableau.bilinear_stepOut_sub_self`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.preserves_quadratic_of_nullspace_symplecticMatrix`,
  `Papers.arxiv_2308_06516.ExtendedRKTableau.omega_fderiv_stepOut_of_nullspace_symplecticMatrix`:
  Proposition 3 quadratic increment identity, conservation of arbitrary symmetric bilinear
  quadratic invariants, and preservation of continuous bilinear symplectic forms.
- `ExtendedRKTableau.canonicalNullspaceMatrix`,
  `ExtendedRKTableau.isNullspaceBasis_canonicalNullspaceMatrix`,
  `ExtendedRKTableau.canonicalNullspaceMatrix_symplecticMatrix_eq_neg_burrageButcher`,
  `ExtendedRKTableau.toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix`,
  `ExtendedRKTableau.eventually_omega_fderiv_localExtendedStep`:
  exact equivalence between `Vᵀ * M * V = 0` and symplecticity of the reduced `s`-stage tableau,
  and unconditional local symplectic step existence on Banach spaces.

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Section 3):
  - Proposition 3 (lines 227–241): `ExtendedRKTableau.paddedMatrix`,
    `ExtendedRKTableau.symplecticMatrix`, `ExtendedRKTableau.IsNullspaceBasis`,
    `ExtendedRKTableau.HasFullRankConstraints.exists_isNullspaceBasis`,
    `ExtendedRKTableau.exists_nullspace_expansion_of_ker_le`,
    `ExtendedRKTableau.bilinear_stepOut_sub_self`,
    `ExtendedRKTableau.preserves_quadratic_of_nullspace_symplecticMatrix`,
    `ExtendedRKTableau.omega_fderiv_stepOut_of_nullspace_symplecticMatrix`,
    `ExtendedRKTableau.toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix`,
    `ExtendedRKTableau.eventually_omega_fderiv_localExtendedStep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff Topology Matrix

namespace Papers.arxiv_2308_06516
namespace ExtendedRKTableau

/-! ### Proposition 3: Quadratic-Preserving and Symplectic Extended Runge–Kutta Methods -/

section SymplecticAndQuadratic
variable {s m : ℕ}

private def splitFinEquivSymp (hs : s ≤ m) : Fin s ⊕ Fin (m - s) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hs))

private lemma sum_fin_split_symp {M : Type*} [AddCommMonoid M] (hs : s ≤ m) (g : Fin m → M) :
    (∑ j : Fin m, g j) =
      (∑ i : Fin s, g (Fin.castLE hs i)) + ∑ l : Fin (m - s), g (auxIndex hs l) := by
  rw [← Equiv.sum_comp (splitFinEquivSymp hs), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1

/-- Zero-row-padded `m × m` stage matrix extending `T.matrix` by `a_{ij} = 0` for `i ≥ s`. -/
def paddedMatrix (T : ExtendedRKTableau s m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < s then T.matrix ⟨i.1, hi⟩ j else 0

/-- Definitional unfolding of `ExtendedRKTableau.paddedMatrix`. -/
lemma paddedMatrix_def (T : ExtendedRKTableau s m) :
    T.paddedMatrix = Matrix.of fun i j ↦ if hi : i.1 < s then T.matrix ⟨i.1, hi⟩ j else 0 := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.paddedMatrix`. -/
@[simp, grind =] lemma paddedMatrix_apply (T : ExtendedRKTableau s m) (i j : Fin m) :
    T.paddedMatrix i j = if hi : i.1 < s then T.matrix ⟨i.1, hi⟩ j else 0 := rfl

/-- For `i : Fin s` and `hs : s ≤ m`, `T.paddedMatrix (Fin.castLE hs i) j = T.matrix i j`. -/
@[grind =] lemma paddedMatrix_castLE (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (i : Fin s) (j : Fin m) :
    T.paddedMatrix (Fin.castLE hs i) j = T.matrix i j := by
  simp [paddedMatrix_apply, i.2]

/-- Rows `i.1 ≥ s` of `ExtendedRKTableau.paddedMatrix` vanish identically. -/
@[grind =] lemma paddedMatrix_of_le (T : ExtendedRKTableau s m) {i : Fin m}
    (hi : s ≤ i.1) (j : Fin m) :
    T.paddedMatrix i j = 0 := by
  simp [paddedMatrix_apply, not_lt.mpr hi]

/-- The symmetric `m × m` extended symplecticity matrix
`M_{ij} = b_i b_j - b_i a_{ij} - b_j a_{ji}`, where `a_{ij} = 0` for `i ≥ s`. -/
def symplecticMatrix (T : ExtendedRKTableau s m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    T.weights i * T.weights j -
      T.weights i * T.paddedMatrix i j -
      T.weights j * T.paddedMatrix j i

/-- Definitional unfolding of `ExtendedRKTableau.symplecticMatrix`. -/
lemma symplecticMatrix_def (T : ExtendedRKTableau s m) :
    T.symplecticMatrix = Matrix.of fun i j ↦
      T.weights i * T.weights j -
        T.weights i * T.paddedMatrix i j -
        T.weights j * T.paddedMatrix j i := rfl

/-- Entrywise evaluation of `ExtendedRKTableau.symplecticMatrix`. -/
@[simp, grind =] lemma symplecticMatrix_apply (T : ExtendedRKTableau s m) (i j : Fin m) :
    T.symplecticMatrix i j =
      T.weights i * T.weights j -
        T.weights i * T.paddedMatrix i j -
        T.weights j * T.paddedMatrix j i := rfl

/-- Symmetry (`Mᵀ = M`) of `ExtendedRKTableau.symplecticMatrix`. -/
@[simp, grind =] theorem transpose_symplecticMatrix (T : ExtendedRKTableau s m) :
    T.symplecticMatrixᵀ = T.symplecticMatrix := by
  ext i j; simp [symplecticMatrix_apply]; ring

/-- A matrix `V : Matrix (Fin m) (Fin s) ℝ` is a nullspace basis for the constraints of `T` if its
columns `V.col` are linearly independent over `ℝ` and span `ker T.constraints.mulVecLin`. -/
def IsNullspaceBasis (T : ExtendedRKTableau s m) (V : Matrix (Fin m) (Fin s) ℝ) : Prop :=
  LinearIndependent ℝ V.col ∧
    LinearMap.range V.mulVecLin = LinearMap.ker T.constraints.mulVecLin

/-- Definitional equality unfolding `ExtendedRKTableau.IsNullspaceBasis`. -/
lemma isNullspaceBasis_def (T : ExtendedRKTableau s m) (V : Matrix (Fin m) (Fin s) ℝ) :
    T.IsNullspaceBasis V =
      (LinearIndependent ℝ V.col ∧
        LinearMap.range V.mulVecLin = LinearMap.ker T.constraints.mulVecLin) := rfl

/-- Characterization of `ExtendedRKTableau.IsNullspaceBasis`. -/
@[simp, grind =] lemma isNullspaceBasis_iff {T : ExtendedRKTableau s m}
    {V : Matrix (Fin m) (Fin s) ℝ} :
    T.IsNullspaceBasis V ↔
      LinearIndependent ℝ V.col ∧
        LinearMap.range V.mulVecLin = LinearMap.ker T.constraints.mulVecLin := Iff.rfl

/-- Every full-rank `(s, m)`-stage extended Runge–Kutta tableau admits an `m × s` nullspace basis
matrix `V` for its constraint matrix `T.constraints`. -/
theorem HasFullRankConstraints.exists_isNullspaceBasis {T : ExtendedRKTableau s m}
    (hT : T.HasFullRankConstraints) :
    ∃ V : Matrix (Fin m) (Fin s) ℝ, T.IsNullspaceBasis V := by
  obtain ⟨hs, hsurj⟩ := hasFullRankConstraints_iff.mp hT
  let N : Submodule ℝ (Fin m → ℝ) := LinearMap.ker T.constraints.mulVecLin
  have hnull := LinearMap.finrank_range_add_finrank_ker T.constraints.mulVecLin
  have hrange : Module.finrank ℝ (LinearMap.range T.constraints.mulVecLin) = m - s := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hdom : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  have hfinrank_N : Module.finrank ℝ N = s := by dsimp only [N]; omega
  let b : Module.Basis (Fin s) ℝ N := Module.finBasisOfFinrankEq ℝ N hfinrank_N
  let V : Matrix (Fin m) (Fin s) ℝ := Matrix.of fun i p ↦ (b p : Fin m → ℝ) i
  refine ⟨V, ?_, ?_⟩
  · have hcol : V.col = fun p : Fin s ↦ (b p : Fin m → ℝ) := by ext p i; rfl
    rw [hcol]
    exact b.linearIndependent.map' N.subtype N.ker_subtype
  · apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      have hsum : V.mulVecLin c = ∑ p : Fin s, c p • (b p : Fin m → ℝ) := by
        ext i; simp [Matrix.mulVec, dotProduct, V, mul_comm]
      rw [hsum]
      exact Submodule.sum_mem N fun p _ ↦ Submodule.smul_mem N (c p) (b p).2
    · intro x hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      have hsub := congrArg N.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at hsub
      have hbx : ∑ p : Fin s, b.repr ⟨x, hx⟩ p • (b p : Fin m → ℝ) = x := hsub
      ext i
      simpa [Matrix.mulVec, dotProduct, V, mul_comm] using congrFun hbx i

section ModuleNullspace
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma exists_splitting_matrices_of_ker_le {T : ExtendedRKTableau s m}
    {V : Matrix (Fin m) (Fin s) ℝ}
    (hker : LinearMap.ker T.constraints.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    ∃ (P : Matrix (Fin s) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin (m - s)) ℝ),
      (1 : Matrix (Fin m) (Fin m) ℝ) = V * P + Q * T.constraints := by
  let K : Submodule ℝ (Fin m → ℝ) := LinearMap.ker T.constraints.mulVecLin
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let πK : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := K.projection W hKW
  let πW : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) := W.projection K hKW.symm
  have hP_ex : ∀ j : Fin m, ∃ c : Fin s → ℝ, V.mulVecLin c = πK (Pi.single j 1) := fun j ↦
    hker (Submodule.projection_apply_mem hKW (Pi.single j 1))
  choose c hc using hP_ex
  let P : Matrix (Fin s) (Fin m) ℝ := Matrix.of fun p j ↦ c j p
  have hVP_single : ∀ j : Fin m, (V * P) *ᵥ Pi.single j 1 = πK (Pi.single j 1) := fun j ↦ by
    have hPj : P *ᵥ Pi.single j 1 = c j := by
      ext p; simp [P, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← Matrix.mulVec_mulVec, hPj, ← Matrix.mulVecLin_apply, hc j]
  have hVP_vec : ∀ x : Fin m → ℝ, (V * P) *ᵥ x = πK x := fun x ↦ by
    have hx : x = ∑ j : Fin m, x j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul, hVP_single]
  let dRest : W →ₗ[ℝ] (Fin (m - s) → ℝ) := T.constraints.mulVecLin.comp W.subtype
  have hdRest_inj : Function.Injective dRest := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨w, hwW⟩ hker_w
    have hw0 : w ∈ K ⊓ W := ⟨hker_w, hwW⟩
    rw [hKW.inf_eq_bot, Submodule.mem_bot] at hw0
    exact Subtype.ext hw0
  let Rsub : Submodule ℝ (Fin (m - s) → ℝ) := LinearMap.range dRest
  obtain ⟨U, hRU⟩ := Submodule.exists_isCompl Rsub
  let eW : W ≃ₗ[ℝ] Rsub := LinearEquiv.ofInjective dRest hdRest_inj
  let qLin : (Fin (m - s) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    W.subtype.comp (eW.symm.toLinearMap.comp (Rsub.projectionOnto U hRU))
  have hq_comp : ∀ x : Fin m → ℝ, qLin (T.constraints.mulVecLin x) = πW x := fun x ↦ by
    have hdecomp := (Submodule.projection_add_projection_eq_self hKW x).symm
    have hπK_zero : T.constraints.mulVecLin (πK x) = 0 := Submodule.projection_apply_mem hKW x
    let wSub : W := ⟨πW x, Submodule.projection_apply_mem hKW.symm x⟩
    have hdw_eq : T.constraints.mulVecLin x = dRest wSub := by
      conv_lhs => rw [hdecomp]
      rw [map_add, hπK_zero, zero_add]; rfl
    rw [hdw_eq]
    have hproj : Rsub.projectionOnto U hRU (dRest wSub) = eW wSub :=
      Submodule.projectionOnto_apply_left hRU (eW wSub)
    change W.subtype (eW.symm (Rsub.projectionOnto U hRU (dRest wSub))) = πW x
    rw [hproj, eW.symm_apply_apply]; rfl
  let Q : Matrix (Fin m) (Fin (m - s)) ℝ := LinearMap.toMatrix' qLin
  have hQd_vec : ∀ x : Fin m → ℝ, (Q * T.constraints) *ᵥ x = πW x := fun x ↦ by
    rw [← Matrix.mulVec_mulVec]; dsimp only [Q]
    rw [LinearMap.toMatrix'_mulVec qLin, ← Matrix.mulVecLin_apply, hq_comp x]
  refine ⟨P, Q, Matrix.ext_of_mulVec_single fun j ↦ ?_⟩
  rw [Matrix.one_mulVec, Matrix.add_mulVec, hVP_vec, hQd_vec]
  exact (Submodule.projection_add_projection_eq_self hKW (Pi.single j 1)).symm

/-- **Module-Level Nullspace Basis Expansion**: if `ker T.constraints.mulVecLin` is contained in
`range V.mulVecLin` (in particular, when `T.IsNullspaceBasis V`), then for *any* real module `E`
and any slope tuple `k : Fin m → E` satisfying `∑_j d_{rj} • k_j = 0` for all `r`, there exists
`kHat : Fin s → E` such that `k_i = ∑_{p=1}^s V_{ip} • kHat_p` for all `i : Fin m`. -/
theorem exists_nullspace_expansion_of_ker_le {T : ExtendedRKTableau s m}
    {V : Matrix (Fin m) (Fin s) ℝ}
    (hker : LinearMap.ker T.constraints.mulVecLin ≤ LinearMap.range V.mulVecLin)
    {k : Fin m → E} (hcon : ∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • k j = 0) :
    ∃ kHat : Fin s → E, ∀ i : Fin m, k i = ∑ p : Fin s, V i p • kHat p := by
  obtain ⟨P, Q, hsplit⟩ := exists_splitting_matrices_of_ker_le hker
  refine ⟨fun p ↦ ∑ j : Fin m, P p j • k j, fun i ↦ ?_⟩
  have hone : k i = ∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j • k j := by
    simp [Matrix.one_apply]
  have hVP :
      (∑ j : Fin m, (V * P) i j • k j) =
        ∑ p : Fin s, V i p • ∑ j : Fin m, P p j • k j := by
    simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  have hQd : (∑ j : Fin m, (Q * T.constraints) i j • k j) = 0 := by
    have hcomm :
        (∑ j : Fin m, (Q * T.constraints) i j • k j) =
          ∑ r : Fin (m - s), Q i r • ∑ j : Fin m, T.constraints r j • k j := by
      simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    rw [hcomm]; simp [hcon]
  rw [hone, hsplit]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, hVP, hQd, add_zero]

private lemma sum_congruence_zero_of_matrix_zero {M : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin m) (Fin s) ℝ} (hVMV : Vᵀ * M * V = 0)
    (Φ : E → E → ℝ)
    (hΦ_sum_left : ∀ (g : Fin s → E) (y : E), Φ (∑ p : Fin s, g p) y = ∑ p : Fin s, Φ (g p) y)
    (hΦ_sum_right : ∀ (x : E) (g : Fin s → E), Φ x (∑ q : Fin s, g q) = ∑ q : Fin s, Φ x (g q))
    (hΦ_smul_left : ∀ (c : ℝ) x y, Φ (c • x) y = c * Φ x y)
    (hΦ_smul_right : ∀ (c : ℝ) x y, Φ x (c • y) = c * Φ x y)
    {k₁ k₂ : Fin m → E} {kHat₁ kHat₂ : Fin s → E}
    (hk₁ : ∀ i : Fin m, k₁ i = ∑ p : Fin s, V i p • kHat₁ p)
    (hk₂ : ∀ j : Fin m, k₂ j = ∑ q : Fin s, V j q • kHat₂ q) :
    (∑ i : Fin m, ∑ j : Fin m, M i j * Φ (k₁ i) (k₂ j)) = 0 := by
  have hstep1 : ∀ (i j : Fin m),
      M i j * Φ (k₁ i) (k₂ j) =
        ∑ p : Fin s, ∑ q : Fin s, (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q) := fun i j ↦ by
    rw [hk₁ i, hk₂ j, hΦ_sum_left]
    simp_rw [hΦ_sum_right, hΦ_smul_left, hΦ_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m, M i j * Φ (k₁ i) (k₂ j)) =
        ∑ p : Fin s, ∑ q : Fin s, (Vᵀ * M * V) p q * Φ (kHat₁ p) (kHat₂ q) := by
    simp_rw [hstep1]
    have hswap1 :
        (∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin s, ∑ q : Fin s,
            (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q)) =
          ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m,
            (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q) := by
      have hsA :
          (∑ i : Fin m, ∑ j : Fin m, ∑ p : Fin s, ∑ q : Fin s,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q)) =
            ∑ i : Fin m, ∑ p : Fin s, ∑ j : Fin m, ∑ q : Fin s,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      have hsB :
          (∑ i : Fin m, ∑ p : Fin s, ∑ j : Fin m, ∑ q : Fin s,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q)) =
            ∑ p : Fin s, ∑ i : Fin m, ∑ q : Fin s, ∑ j : Fin m,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      have hsC :
          (∑ p : Fin s, ∑ i : Fin m, ∑ q : Fin s, ∑ j : Fin m,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q)) =
            ∑ p : Fin s, ∑ q : Fin s, ∑ i : Fin m, ∑ j : Fin m,
              (V i p * M i j * V j q) * Φ (kHat₁ p) (kHat₂ q) :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      exact (hsA.trans hsB).trans hsC
    rw [hswap1]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hmat_pq :
        (Vᵀ * M * V) p q = ∑ i : Fin m, ∑ j : Fin m, V i p * M i j * V j q := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmat_pq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hexp, hVMV]; simp

/-- **Quadratic Increment Formula for Extended Runge–Kutta Methods** (`extendedrk.tex` line 239):
for any symmetric bilinear form `B` on a real module `E`, vector field `f : E → E` satisfying
`B z (f z) = 0` everywhere, `hs : s ≤ m`, vanishing auxiliary quadrature weights (`b_i = 0` for
`i ≥ s`), and stage-slope solution `(Z, k)`, the step output `z₁ = T.stepOut h z₀ k` satisfies
`B z₁ z₁ - B z₀ z₀ = h ^ 2 * ∑_{i, j} T.symplecticMatrix i j * B (k i) (k j)`. -/
theorem bilinear_stepOut_sub_self {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    {f : E → E} (hfB : ∀ z : E, B z (f z) = 0) {h : ℝ} {z₀ : E}
    {Z : Fin s → E} {k : Fin m → E} (hsol : T.IsStageSlopeSolution f h z₀ Z k) :
    B (T.stepOut h z₀ k) (T.stepOut h z₀ k) - B z₀ z₀ =
      h ^ 2 * ∑ i : Fin m, ∑ j : Fin m, T.symplecticMatrix i j * B (k i) (k j) := by
  obtain ⟨hZ, hk_lead, -⟩ := (isStageSlopeSolution_iff_of_le hs).mp hsol
  have hexp :
      B (T.stepOut h z₀ k) (T.stepOut h z₀ k) - B z₀ z₀ =
        2 * h * (∑ i : Fin m, T.weights i * B z₀ (k i)) +
          h ^ 2 * ∑ i : Fin m, ∑ j : Fin m, (T.weights i * T.weights j) * B (k i) (k j) := by
    rw [stepOut_apply]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, smul_eq_mul]
    have hsym_z0 : (∑ i : Fin m, T.weights i * B (k i) z₀) =
        ∑ i : Fin m, T.weights i * B z₀ (k i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hB_symm (k i) z₀]
    have hq :
        (∑ i : Fin m, T.weights i * (B z₀ (k i) +
            h * ∑ j : Fin m, T.weights j * B (k j) (k i))) =
          (∑ i : Fin m, T.weights i * B z₀ (k i)) +
            h * ∑ i : Fin m, ∑ j : Fin m, (T.weights i * T.weights j) * B (k i) (k j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (T.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsym_z0, hq]; ring
  have hterm : ∀ i : Fin m,
      T.weights i * B z₀ (k i) =
        -h * ∑ j : Fin m, T.weights i * T.paddedMatrix i j * B (k i) (k j) := fun i ↦ by
    by_cases hi : i.1 < s
    · let i₀ : Fin s := ⟨i.1, hi⟩
      have hcast : Fin.castLE hs i₀ = i := by ext; rfl
      have hki : k i = f (Z i₀) := by rw [← hcast, hk_lead i₀]
      have hz₀_sub : z₀ = Z i₀ - h • ∑ j : Fin m, T.matrix i₀ j • k j := by
        have hZi := hZ i₀; rw [stageEval_apply] at hZi; rw [hZi]; abel
      have hB_Zi_ki : B (Z i₀) (k i) = 0 := by rw [hki, hfB (Z i₀)]
      have hpad_i : ∀ j : Fin m, T.paddedMatrix i j = T.matrix i₀ j := fun j ↦ by
        simp [paddedMatrix_apply, hi, i₀]
      have hBz₀ : B z₀ (k i) = -h * ∑ j : Fin m, T.paddedMatrix i j * B (k i) (k j) := by
        rw [hz₀_sub]
        simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sum,
          LinearMap.sum_apply, smul_eq_mul, hB_Zi_ki, zero_sub]
        simp_rw [hpad_i, hB_symm (k _) (k i)]
        ring
      rw [hBz₀, ← mul_assoc, mul_comm (T.weights i) (-h), mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [hb i (not_lt.mp hi)]
  have hcross :
      2 * h * (∑ i : Fin m, T.weights i * B z₀ (k i)) =
        -h ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
          (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
            B (k i) (k j) := by
    simp_rw [hterm, ← Finset.mul_sum]
    have hsymm :
        (∑ i : Fin m, ∑ j : Fin m,
            (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
              B (k i) (k j)) =
          2 * ∑ i : Fin m, ∑ j : Fin m,
            T.weights i * T.paddedMatrix i j * B (k i) (k j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hswap :
          (∑ i : Fin m, ∑ j : Fin m, T.weights j * T.paddedMatrix j i * B (k i) (k j)) =
            ∑ i : Fin m, ∑ j : Fin m, T.weights i * T.paddedMatrix i j * B (k i) (k j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB_symm (k j) (k i)]
      rw [hswap]; ring
    rw [hsymm]; ring
  have hcomb :
      (∑ i : Fin m, ∑ j : Fin m, T.symplecticMatrix i j * B (k i) (k j)) =
        (∑ i : Fin m, ∑ j : Fin m, (T.weights i * T.weights j) * B (k i) (k j)) -
          ∑ i : Fin m, ∑ j : Fin m,
            (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
              B (k i) (k j) := by
    simp_rw [symplecticMatrix_apply, sub_sub, sub_mul, Finset.sum_sub_distrib]
  rw [hexp, hcross, hcomb]; ring

/-- **Proposition 3, Part 1 (Conservation of Quadratic Invariants)**: let `T` be an `(s, m)`-stage
extended Runge–Kutta tableau with `s ≤ m`, `V : Matrix (Fin m) (Fin s) ℝ` a nullspace basis for
`T.constraints`, `b_i = 0` for `i ≥ s`, and `Vᵀ * T.symplecticMatrix * V = 0`. For any symmetric
bilinear form `B` on a real module `E`, vector field `f : E → E` satisfying `B z (f z) = 0`
everywhere, and stage-slope solution `(Z, k)` at `(h, z₀)`, the output `z₁ = T.stepOut h z₀ k`
satisfies `B z₁ z₁ = B z₀ z₀`. -/
theorem preserves_quadratic_of_nullspace_symplecticMatrix {T : ExtendedRKTableau s m}
    (hs : s ≤ m) {V : Matrix (Fin m) (Fin s) ℝ} (hV : T.IsNullspaceBasis V)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0)
    (hVMV : Vᵀ * T.symplecticMatrix * V = 0)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v : E, B u v = B v u)
    {f : E → E} (hfB : ∀ z : E, B z (f z) = 0) {h : ℝ} {z₀ : E}
    {Z : Fin s → E} {k : Fin m → E} (hsol : T.IsStageSlopeSolution f h z₀ Z k) :
    B (T.stepOut h z₀ k) (T.stepOut h z₀ k) = B z₀ z₀ := by
  have hdiff := T.bilinear_stepOut_sub_self hs hb B hB_symm hfB hsol
  obtain ⟨-, -, hcon⟩ := isStageSlopeSolution_iff.mp hsol
  obtain ⟨kHat, hkHat⟩ :=
    exists_nullspace_expansion_of_ker_le (isNullspaceBasis_iff.mp hV).2.ge hcon
  have hquad0 :
      (∑ i : Fin m, ∑ j : Fin m, T.symplecticMatrix i j * B (k i) (k j)) = 0 :=
    sum_congruence_zero_of_matrix_zero hVMV (fun u v ↦ B u v)
      (fun g y ↦ by simp [map_sum, LinearMap.sum_apply])
      (fun x g ↦ by simp [map_sum])
      (fun c x y ↦ by simp) (fun c x y ↦ by simp) hkHat hkHat
  rw [hquad0, mul_zero] at hdiff
  exact sub_eq_zero.mp hdiff

end ModuleNullspace

section NormedSymplectic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition 3, Part 2 (Symplectic Flow Preservation)**: let `T` be an `(s, m)`-stage extended
Runge–Kutta tableau with `s ≤ m`, `V : Matrix (Fin m) (Fin s) ℝ` a nullspace basis for
`T.constraints`, `b_i = 0` for `i ≥ s`, and `Vᵀ * T.symplecticMatrix * V = 0`. If `f : E → E` is
differentiable and infinitesimally `Ω`-symplectic on an open set `U ⊆ E`, and `(Z, k)` is a local
stage-slope solution branch differentiable at `z₀` with `Z z₀ i ∈ U`, then the Fréchet derivative of
`z ↦ T.stepOut h z (k z)` at `z₀` preserves `Ω`. -/
theorem omega_fderiv_stepOut_of_nullspace_symplecticMatrix {T : ExtendedRKTableau s m}
    (hs : s ≤ m) {V : Matrix (Fin m) (Fin s) ℝ} (hV : T.IsNullspaceBasis V)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0)
    (hVMV : Vᵀ * T.symplecticMatrix * V = 0)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {h : ℝ} {Z : E → Fin s → E} {k : E → Fin m → E} {z₀ : E}
    (hZ_diff : DifferentiableAt ℝ Z z₀) (hk_diff : DifferentiableAt ℝ k z₀)
    (hZ_mem : ∀ i : Fin s, Z z₀ i ∈ U)
    (hsol_ev : ∀ᶠ z in 𝓝 z₀, T.IsStageSlopeSolution f h z (Z z) (k z)) :
    ∀ ξ η : E,
      Ω (fderiv ℝ (fun z ↦ T.stepOut h z (k z)) z₀ ξ)
        (fderiv ℝ (fun z ↦ T.stepOut h z (k z)) z₀ η) = Ω ξ η := by
  intro ξ η
  let Ψ : Fin s → E →L[ℝ] E := fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ Z z₀)
  let K : Fin m → E →L[ℝ] E := fun j ↦ (ContinuousLinearMap.proj (R := ℝ) j).comp (fderiv ℝ k z₀)
  have hZi_deriv : ∀ i : Fin s, HasFDerivAt (fun z ↦ Z z i) (Ψ i) z₀ := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ E) i).hasFDerivAt).comp z₀
      hZ_diff.hasFDerivAt
  have hkj_deriv : ∀ j : Fin m, HasFDerivAt (fun z ↦ k z j) (K j) z₀ := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ E) j).hasFDerivAt).comp z₀
      hk_diff.hasFDerivAt
  have hΨ_eq : ∀ i : Fin s,
      Ψ i = ContinuousLinearMap.id ℝ E + h • ∑ j : Fin m, T.matrix i j • K j := fun i ↦ by
    have hrhs_deriv : HasFDerivAt (fun z ↦ z + h • ∑ j : Fin m, T.matrix i j • k z j)
        (ContinuousLinearMap.id ℝ E + h • ∑ j : Fin m, T.matrix i j • K j) z₀ :=
      (hasFDerivAt_id z₀).add
        ((HasFDerivAt.fun_sum fun j _ ↦ (hkj_deriv j).const_smul (T.matrix i j)).const_smul h)
    have hev : (fun z ↦ Z z i) =ᶠ[𝓝 z₀] fun z ↦ z + h • ∑ j : Fin m, T.matrix i j • k z j :=
      hsol_ev.mono fun z hz ↦ ((isStageSlopeSolution_iff_of_le hs).mp hz).1 i
    exact (hZi_deriv i).unique (hrhs_deriv.congr_of_eventuallyEq hev)
  have hK_lead : ∀ i : Fin s, K (Fin.castLE hs i) = (fderiv ℝ f (Z z₀ i)).comp (Ψ i) := fun i ↦ by
    have hfZ : HasFDerivAt (fun z ↦ f (Z z i)) ((fderiv ℝ f (Z z₀ i)).comp (Ψ i)) z₀ :=
      (hf.differentiableAt (hU.mem_nhds (hZ_mem i))).hasFDerivAt.comp z₀ (hZi_deriv i)
    have hev : (fun z ↦ k z (Fin.castLE hs i)) =ᶠ[𝓝 z₀] fun z ↦ f (Z z i) :=
      hsol_ev.mono fun z hz ↦ ((isStageSlopeSolution_iff_of_le hs).mp hz).2.1 i
    exact (hkj_deriv (Fin.castLE hs i)).unique (hfZ.congr_of_eventuallyEq hev)
  have hK_con : ∀ r : Fin (m - s), ∑ j : Fin m, T.constraints r j • K j = 0 := fun r ↦ by
    have hsum_deriv : HasFDerivAt (fun z ↦ ∑ j : Fin m, T.constraints r j • k z j)
        (∑ j : Fin m, T.constraints r j • K j) z₀ :=
      HasFDerivAt.fun_sum fun j _ ↦ (hkj_deriv j).const_smul (T.constraints r j)
    have hev : (fun z ↦ ∑ j : Fin m, T.constraints r j • k z j) =ᶠ[𝓝 z₀] fun _ ↦ (0 : E) :=
      hsol_ev.mono fun z hz ↦ ((isStageSlopeSolution_iff_of_le hs).mp hz).2.2 r
    exact hsum_deriv.unique ((hasFDerivAt_const (0 : E) z₀).congr_of_eventuallyEq hev)
  have hout_eq : fderiv ℝ (fun z ↦ T.stepOut h z (k z)) z₀ =
      ContinuousLinearMap.id ℝ E + h • ∑ i : Fin m, T.weights i • K i :=
    ((hasFDerivAt_id z₀).add
      ((HasFDerivAt.fun_sum fun i _ ↦ (hkj_deriv i).const_smul (T.weights i)).const_smul h)).fderiv
  have hexp :
      Ω ((ContinuousLinearMap.id ℝ E + h • ∑ i : Fin m, T.weights i • K i) ξ)
          ((ContinuousLinearMap.id ℝ E + h • ∑ i : Fin m, T.weights i • K i) η) =
        Ω ξ η + h * (∑ i : Fin m, T.weights i * (Ω (K i ξ) η + Ω ξ (K i η))) +
          h ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
            (T.weights i * T.weights j) * Ω (K i ξ) (K j η) := by
    simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply, map_add,
      map_smul, map_sum, smul_eq_mul]
    have h1 :
        (∑ x : Fin m, T.weights x * ((Ω ξ) ((K x) η) +
            h * ∑ x_1 : Fin m, T.weights x_1 * (Ω ((K x_1) ξ)) ((K x) η))) =
          (∑ i : Fin m, T.weights i * Ω ξ (K i η)) +
            h * ∑ i : Fin m, ∑ j : Fin m, (T.weights i * T.weights j) * Ω (K i ξ) (K j η) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (T.weights _) h,
        mul_assoc, ← Finset.mul_sum]
      congr 2; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        (∑ i : Fin m, T.weights i * Ω (K i ξ) η) +
            (∑ i : Fin m, T.weights i * Ω ξ (K i η)) =
          ∑ i : Fin m, T.weights i * (Ω (K i ξ) η + Ω ξ (K i η)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1]
    linear_combination h * h2
  have hlin_term : ∀ i : Fin m,
      T.weights i * (Ω (K i ξ) η + Ω ξ (K i η)) =
        -h * ∑ j : Fin m,
          T.weights i * T.paddedMatrix i j * (Ω (K i ξ) (K j η) + Ω (K j ξ) (K i η)) := fun i ↦ by
    by_cases hi : i.1 < s
    · let i₀ : Fin s := ⟨i.1, hi⟩
      have hcast : Fin.castLE hs i₀ = i := by ext; rfl
      have hKi : K i = (fderiv ℝ f (Z z₀ i₀)).comp (Ψ i₀) := by rw [← hcast, hK_lead i₀]
      have hKΨ : Ω (K i ξ) (Ψ i₀ η) + Ω (Ψ i₀ ξ) (K i η) = 0 := by
        rw [hKi]; exact hsymp (Z z₀ i₀) (hZ_mem i₀) (Ψ i₀ ξ) (Ψ i₀ η)
      have hξ_sub : ξ = Ψ i₀ ξ - h • ∑ j : Fin m, T.matrix i₀ j • K j ξ := by
        have hΨξ := DFunLike.congr_fun (hΨ_eq i₀) ξ
        simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply] at hΨξ
        rw [hΨξ]; abel
      have hη_sub : η = Ψ i₀ η - h • ∑ j : Fin m, T.matrix i₀ j • K j η := by
        have hΨη := DFunLike.congr_fun (hΨ_eq i₀) η
        simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply, sum_apply] at hΨη
        rw [hΨη]; abel
      have ht1 : Ω (K i ξ) η =
          Ω (K i ξ) (Ψ i₀ η) - h * ∑ j : Fin m, T.matrix i₀ j * Ω (K i ξ) (K j η) := by
        conv_lhs => arg 2; rw [hη_sub]
        simp [map_sub, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
      have ht2 : Ω ξ (K i η) =
          Ω (Ψ i₀ ξ) (K i η) - h * ∑ j : Fin m, T.matrix i₀ j * Ω (K j ξ) (K i η) := by
        conv_lhs => arg 1; rw [hξ_sub]
        simp [sub_apply, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
      have hsum_ij :
          (∑ j : Fin m, T.matrix i₀ j * Ω (K i ξ) (K j η)) +
              (∑ j : Fin m, T.matrix i₀ j * Ω (K j ξ) (K i η)) =
            ∑ j : Fin m, T.matrix i₀ j * (Ω (K i ξ) (K j η) + Ω (K j ξ) (K i η)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hinner :
          Ω (K i ξ) η + Ω ξ (K i η) =
            -h * ∑ j : Fin m, T.matrix i₀ j * (Ω (K i ξ) (K j η) + Ω (K j ξ) (K i η)) := by
        rw [ht1, ht2]
        linear_combination hKΨ - h * hsum_ij
      have hpad_i : ∀ j : Fin m, T.paddedMatrix i j = T.matrix i₀ j := fun j ↦ by
        simp [paddedMatrix_apply, hi, i₀]
      rw [hinner]
      simp_rw [hpad_i]
      rw [← mul_assoc, mul_comm (T.weights i) (-h), mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp [hb i (not_lt.mp hi)]
  have hcross :
      h * (∑ i : Fin m, T.weights i * (Ω (K i ξ) η + Ω ξ (K i η))) =
        -h ^ 2 * ∑ i : Fin m, ∑ j : Fin m,
          (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
            Ω (K i ξ) (K j η) := by
    simp_rw [hlin_term, ← Finset.mul_sum]
    have hswap :
        (∑ i : Fin m, ∑ j : Fin m,
            T.weights i * T.paddedMatrix i j * (Ω (K i ξ) (K j η) + Ω (K j ξ) (K i η))) =
          ∑ i : Fin m, ∑ j : Fin m,
            (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
              Ω (K i ξ) (K j η) := by
      simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_comm]
    rw [hswap]; ring
  obtain ⟨KHat, hKHat⟩ :=
    exists_nullspace_expansion_of_ker_le (E := E →L[ℝ] E) (isNullspaceBasis_iff.mp hV).2.ge hK_con
  have hKξ : ∀ i : Fin m, K i ξ = ∑ p : Fin s, V i p • KHat p ξ := fun i ↦ by
    have hi := DFunLike.congr_fun (hKHat i) ξ
    simpa [sum_apply, smul_apply] using hi
  have hKη : ∀ j : Fin m, K j η = ∑ q : Fin s, V j q • KHat q η := fun j ↦ by
    have hj := DFunLike.congr_fun (hKHat j) η
    simpa [sum_apply, smul_apply] using hj
  have hquad :
      (∑ i : Fin m, ∑ j : Fin m, T.symplecticMatrix i j * Ω (K i ξ) (K j η)) = 0 :=
    sum_congruence_zero_of_matrix_zero hVMV (fun u v ↦ Ω u v)
      (fun g y ↦ by simp [map_sum, sum_apply])
      (fun x g ↦ by simp [map_sum])
      (fun c x y ↦ by simp [smul_apply])
      (fun c x y ↦ by simp) hKξ hKη
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin m,
          (T.weights i * T.weights j) * Ω (K i ξ) (K j η)) -
        (∑ i : Fin m, ∑ j : Fin m,
          (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
            Ω (K i ξ) (K j η)) = 0 := by
    have hz :
        (∑ i : Fin m, ∑ j : Fin m, T.symplecticMatrix i j * Ω (K i ξ) (K j η)) =
          (∑ i : Fin m, ∑ j : Fin m,
              (T.weights i * T.weights j) * Ω (K i ξ) (K j η)) -
            (∑ i : Fin m, ∑ j : Fin m,
              (T.weights i * T.paddedMatrix i j + T.weights j * T.paddedMatrix j i) *
                Ω (K i ξ) (K j η)) := by
      simp_rw [symplecticMatrix_apply, sub_sub, sub_mul, Finset.sum_sub_distrib]
    rwa [hz] at hquad
  rw [hout_eq, hexp, hcross]
  linear_combination h ^ 2 * hsplit

end NormedSymplectic
end SymplecticAndQuadratic

/-! ### Canonical Nullspace Basis, Reduced Symplecticity Equivalence, and Unconditional Flow -/

section ReducedSymplecticEquivalence
variable {s m : ℕ}

/-- Canonical `m × s` nullspace basis matrix `V_0` associated with `hs : s ≤ m` and nonsingular
`T.auxConstraintBlock hs`, having identity top `s × s` block and bottom `(m - s) × s` block
`-(T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs`. -/
noncomputable def canonicalNullspaceMatrix (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    Matrix (Fin m) (Fin s) ℝ :=
  let W := -((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)
  Matrix.of fun j p ↦
    if hj : j.1 < s then (1 : Matrix (Fin s) (Fin s) ℝ) ⟨j.1, hj⟩ p
    else W ⟨j.1 - s, by omega⟩ p

/-- Definitional unfolding of `ExtendedRKTableau.canonicalNullspaceMatrix`. -/
lemma canonicalNullspaceMatrix_def (T : ExtendedRKTableau s m) (hs : s ≤ m) :
    T.canonicalNullspaceMatrix hs =
      let W := -((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)
      Matrix.of fun j p ↦
        if hj : j.1 < s then (1 : Matrix (Fin s) (Fin s) ℝ) ⟨j.1, hj⟩ p
        else W ⟨j.1 - s, by omega⟩ p := rfl

/-- Top `s × s` block entry evaluation of `ExtendedRKTableau.canonicalNullspaceMatrix`. -/
@[simp, grind =] lemma canonicalNullspaceMatrix_castLE (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (i p : Fin s) :
    T.canonicalNullspaceMatrix hs (Fin.castLE hs i) p =
      (1 : Matrix (Fin s) (Fin s) ℝ) i p := by
  simp [canonicalNullspaceMatrix_def, i.2]
  rfl

/-- Bottom `(m - s) × s` block entry evaluation of `ExtendedRKTableau.canonicalNullspaceMatrix`. -/
@[simp, grind =] lemma canonicalNullspaceMatrix_auxIndex (T : ExtendedRKTableau s m) (hs : s ≤ m)
    (l : Fin (m - s)) (p : Fin s) :
    T.canonicalNullspaceMatrix hs (auxIndex hs l) p =
      (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p := by
  simp [canonicalNullspaceMatrix_def]

/-- When `T.auxConstraintBlock hs` has unit determinant, `T.canonicalNullspaceMatrix hs` is a
nullspace basis for `T.constraints`. -/
theorem isNullspaceBasis_canonicalNullspaceMatrix {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det) :
    T.IsNullspaceBasis (T.canonicalNullspaceMatrix hs) := by
  let V₀ := T.canonicalNullspaceMatrix hs
  have hmulVec_eq : ∀ c : Fin s → ℝ, V₀ *ᵥ c = fun j ↦
      if hj : j.1 < s then c ⟨j.1, hj⟩
      else ∑ p : Fin s,
        (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
          ⟨j.1 - s, by omega⟩ p * c p := fun c ↦ by
    ext j
    by_cases hj : j.1 < s
    · simp [V₀, canonicalNullspaceMatrix_def, hj, Matrix.mulVec, dotProduct, Matrix.one_apply]
    · simp [V₀, canonicalNullspaceMatrix_def, hj, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h0 : V₀ *ᵥ c = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using congrFun hc j
    have hp := congrFun h0 (Fin.castLE hs p)
    rw [hmulVec_eq] at hp
    simpa [p.2] using hp
  · apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hmulVec_eq]
      ext r
      rw [Matrix.mulVec, dotProduct, sum_fin_split_symp hs]
      have hmul :
          T.auxConstraintBlock hs *
            (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) =
            -T.stageConstraintBlock hs := by
        rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ haux, Matrix.one_mul]
      have hleft :
          (∑ i : Fin s, T.constraints r (Fin.castLE hs i) *
            if hj : (Fin.castLE hs i).1 < s then c ⟨(Fin.castLE hs i).1, hj⟩
            else ∑ p : Fin s,
              (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
                ⟨(Fin.castLE hs i).1 - s, by omega⟩ p * c p) =
            ∑ i : Fin s, T.stageConstraintBlock hs r i * c i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
      have hright :
          (∑ l : Fin (m - s), T.constraints r (auxIndex hs l) *
            if hj : (auxIndex hs l).1 < s then c ⟨(auxIndex hs l).1, hj⟩
            else ∑ p : Fin s,
              (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
                ⟨(auxIndex hs l).1 - s, by omega⟩ p * c p) =
            ∑ p : Fin s, (-T.stageConstraintBlock hs) r p * c p := by
        have h1 :
            (∑ l : Fin (m - s), T.constraints r (auxIndex hs l) *
              if hj : (auxIndex hs l).1 < s then c ⟨(auxIndex hs l).1, hj⟩
              else ∑ p : Fin s,
                (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs))
                  ⟨(auxIndex hs l).1 - s, by omega⟩ p * c p) =
              ∑ l : Fin (m - s), T.auxConstraintBlock hs r l *
                ∑ p : Fin s,
                  (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p * c p :=
          Finset.sum_congr rfl fun l _ ↦ by simp
        rw [h1]
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_mul]
        exact congrArg (· * c p) (congrFun (congrFun hmul r) p)
      rw [hleft, hright, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ ↦ by simp
    · intro x hx
      refine ⟨fun i ↦ x (Fin.castLE hs i), ?_⟩
      rw [Matrix.mulVecLin_apply, hmulVec_eq]
      have hrel : ∀ r : Fin (m - s),
          (∑ l : Fin (m - s), T.auxConstraintBlock hs r l * x (auxIndex hs l)) =
            -(∑ p : Fin s, T.stageConstraintBlock hs r p * x (Fin.castLE hs p)) := fun r ↦ by
        have hr := congrFun hx r
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sum_fin_split_symp hs] at hr
        exact eq_neg_of_add_eq_zero_right hr
      ext j
      by_cases hj : j.1 < s
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        let l : Fin (m - s) := ⟨j.1 - s, by omega⟩
        have hinv_mul : (T.auxConstraintBlock hs)⁻¹ * T.auxConstraintBlock hs = 1 :=
          Matrix.nonsing_inv_mul _ haux
        have haux_j : auxIndex hs l = j := by ext; simp [l]; omega
        have hswap_sum :
            (∑ p : Fin s,
              (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p *
                x (Fin.castLE hs p)) =
            ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r *
              (-(∑ p : Fin s, T.stageConstraintBlock hs r p * x (Fin.castLE hs p))) := by
          simp_rw [Matrix.neg_apply, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib,
            Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [← mul_neg]
          rw [← Finset.mul_sum]
        calc
          (∑ p : Fin s,
              (-((T.auxConstraintBlock hs)⁻¹ * T.stageConstraintBlock hs)) l p *
                x (Fin.castLE hs p))
              = ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r *
                  (-(∑ p : Fin s, T.stageConstraintBlock hs r p * x (Fin.castLE hs p))) :=
                hswap_sum
          _ = ∑ r : Fin (m - s), (T.auxConstraintBlock hs)⁻¹ l r *
                ∑ q : Fin (m - s), T.auxConstraintBlock hs r q * x (auxIndex hs q) := by
                simp_rw [hrel]
          _ = ∑ q : Fin (m - s),
                ((T.auxConstraintBlock hs)⁻¹ * T.auxConstraintBlock hs) l q *
                  x (auxIndex hs q) := by
                simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
                rw [Finset.sum_comm]
          _ = x (auxIndex hs l) := by simp [hinv_mul, Matrix.one_apply]
          _ = x j := by rw [haux_j]

/-- For `hs : s ≤ m` and vanishing auxiliary quadrature weights (`b_i = 0` for `i ≥ s`), the
congruence `(T.canonicalNullspaceMatrix hs)ᵀ * T.symplecticMatrix * T.canonicalNullspaceMatrix hs`
equals the negative of `(T.toButcherTableau hs).burrageButcherMatrix`. -/
theorem canonicalNullspaceMatrix_symplecticMatrix_eq_neg_burrageButcher (T : ExtendedRKTableau s m)
    (hs : s ≤ m) (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0) :
    (T.canonicalNullspaceMatrix hs)ᵀ * T.symplecticMatrix * T.canonicalNullspaceMatrix hs =
      -(T.toButcherTableau hs).burrageButcherMatrix := by
  let V₀ := T.canonicalNullspaceMatrix hs
  have hb_red : (T.toButcherTableau hs).weights = T.stageWeights hs :=
    T.toButcherTableau_weights_of_aux_zero hs hb
  have hAV : ∀ (i : Fin s) (q : Fin s),
      (T.paddedMatrix * V₀) (Fin.castLE hs i) q = (T.toButcherTableau hs).matrix i q :=
    fun i q ↦ by
      rw [Matrix.mul_apply, sum_fin_split_symp hs]
      simp only [paddedMatrix_castLE, V₀, canonicalNullspaceMatrix_castLE, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        canonicalNullspaceMatrix_auxIndex, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib,
        toButcherTableau_matrix, Matrix.sub_apply, stageMatrixBlock_apply, sub_eq_add_neg]
      congr 2
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply]
  have hbV : ∀ p : Fin s,
      (∑ i : Fin m, V₀ i p * T.weights i) = (T.toButcherTableau hs).weights p := fun p ↦ by
    rw [sum_fin_split_symp hs]
    have haux_w : (∑ l : Fin (m - s), V₀ (auxIndex hs l) p * T.weights (auxIndex hs l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hb (auxIndex hs l) (by simp), mul_zero]
    rw [haux_w, add_zero, hb_red, stageWeights_apply]
    simp [V₀, canonicalNullspaceMatrix_castLE, Matrix.one_apply]
  have hbAV : ∀ (p q : Fin s),
      (∑ i : Fin m, ∑ j : Fin m,
          V₀ i p * (T.weights i * T.paddedMatrix i j) * V₀ j q) =
        (T.toButcherTableau hs).weights p * (T.toButcherTableau hs).matrix p q := fun p q ↦ by
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, V₀ i p * (T.weights i * T.paddedMatrix i j) * V₀ j q) =
          V₀ i p * T.weights i * (T.paddedMatrix * V₀) i q := fun i ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hinner]
    rw [sum_fin_split_symp hs]
    have haux0 :
        (∑ l : Fin (m - s),
            V₀ (auxIndex hs l) p * T.weights (auxIndex hs l) *
              (T.paddedMatrix * V₀) (auxIndex hs l) q) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hb (auxIndex hs l) (by simp), mul_zero, zero_mul]
    rw [haux0, add_zero, hb_red, stageWeights_apply]
    simp [V₀, canonicalNullspaceMatrix_castLE, Matrix.one_apply, hAV]
  ext p q
  have hentry :
      (V₀ᵀ * T.symplecticMatrix * V₀) p q =
        ∑ i : Fin m, ∑ j : Fin m, V₀ i p * T.symplecticMatrix i j * V₀ j q := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hbb :
      (∑ i : Fin m, ∑ j : Fin m, V₀ i p * (T.weights i * T.weights j) * V₀ j q) =
        (T.toButcherTableau hs).weights p * (T.toButcherTableau hs).weights q := by
    rw [← hbV p, ← hbV q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbAV_swap :
      (∑ i : Fin m, ∑ j : Fin m,
          V₀ i p * (T.weights j * T.paddedMatrix j i) * V₀ j q) =
        (T.toButcherTableau hs).weights q * (T.toButcherTableau hs).matrix q p := by
    rw [Finset.sum_comm, ← hbAV q p]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hsplit_pq :
      (∑ i : Fin m, ∑ j : Fin m, V₀ i p * T.symplecticMatrix i j * V₀ j q) =
        (∑ i : Fin m, ∑ j : Fin m, V₀ i p * (T.weights i * T.weights j) * V₀ j q) -
          (∑ i : Fin m, ∑ j : Fin m,
            V₀ i p * (T.weights i * T.paddedMatrix i j) * V₀ j q) -
          (∑ i : Fin m, ∑ j : Fin m,
            V₀ i p * (T.weights j * T.paddedMatrix j i) * V₀ j q) := by
    have hinner_sub : ∀ (i j : Fin m),
        V₀ i p * T.symplecticMatrix i j * V₀ j q =
          V₀ i p * (T.weights i * T.weights j) * V₀ j q -
            V₀ i p * (T.weights i * T.paddedMatrix i j) * V₀ j q -
            V₀ i p * (T.weights j * T.paddedMatrix j i) * V₀ j q := fun i j ↦ by
      rw [symplecticMatrix_apply]; ring
    simp_rw [hinner_sub, Finset.sum_sub_distrib]
  rw [hentry, hsplit_pq, hbb, hbAV p q, hbAV_swap, Matrix.neg_apply,
    ButcherTableau.burrageButcherMatrix_apply]
  ring

private lemma nullspaceBasis_congruence_eq_zero_iff {T : ExtendedRKTableau s m}
    {V₁ V₂ : Matrix (Fin m) (Fin s) ℝ}
    (hV₁ : T.IsNullspaceBasis V₁) (hV₂ : T.IsNullspaceBasis V₂)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    V₁ᵀ * M * V₁ = 0 ↔ V₂ᵀ * M * V₂ = 0 := by
  have hfactor : ∀ {U W : Matrix (Fin m) (Fin s) ℝ},
      LinearMap.range U.mulVecLin ≤ LinearMap.range W.mulVecLin →
        ∃ C : Matrix (Fin s) (Fin s) ℝ, U = W * C := by
    intro U W hle
    have hex : ∀ p : Fin s, ∃ c : Fin s → ℝ, W.mulVecLin c = U.mulVecLin (Pi.single p 1) :=
      fun p ↦ hle ⟨Pi.single p 1, rfl⟩
    choose c hc using hex
    refine ⟨Matrix.of fun q p ↦ c p q, ?_⟩
    apply Matrix.ext_of_mulVec_single
    intro p
    have hCp : (Matrix.of fun q p' ↦ c p' q) *ᵥ Pi.single p 1 = c p := by
      ext q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← Matrix.mulVec_mulVec, hCp]
    simpa [Matrix.mulVecLin_apply] using (hc p).symm
  have hr_eq : LinearMap.range V₁.mulVecLin = LinearMap.range V₂.mulVecLin :=
    (isNullspaceBasis_iff.mp hV₁).2.trans (isNullspaceBasis_iff.mp hV₂).2.symm
  obtain ⟨C₁₂, h12⟩ := hfactor hr_eq.le
  obtain ⟨C₂₁, h21⟩ := hfactor hr_eq.ge
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · calc
      V₂ᵀ * M * V₂ = C₂₁ᵀ * (V₁ᵀ * M * V₁) * C₂₁ := by
        rw [h21, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  · calc
      V₁ᵀ * M * V₁ = C₁₂ᵀ * (V₂ᵀ * M * V₂) * C₁₂ := by
        rw [h12, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2, Matrix.mul_zero, Matrix.zero_mul]

/-- **Reduced Symplectic Tableau Equivalence**: when `s ≤ m`, `T.auxConstraintBlock hs` is
invertible, `b_i = 0` for `i ≥ s`, and `V` is any nullspace basis for `T.constraints`, the reduced
`s`-stage tableau `T.toButcherTableau hs` is symplectic (`IsSymplecticTableau`) if and only if
`Vᵀ * T.symplecticMatrix * V = 0`. -/
theorem toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix
    {T : ExtendedRKTableau s m} (hs : s ≤ m)
    (haux : IsUnit (T.auxConstraintBlock hs).det)
    {V : Matrix (Fin m) (Fin s) ℝ} (hV : T.IsNullspaceBasis V)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0) :
    (T.toButcherTableau hs).IsSymplecticTableau ↔ Vᵀ * T.symplecticMatrix * V = 0 := by
  have hV₀ := T.isNullspaceBasis_canonicalNullspaceMatrix hs haux
  rw [← nullspaceBasis_congruence_eq_zero_iff hV₀ hV T.symplecticMatrix,
    T.canonicalNullspaceMatrix_symplecticMatrix_eq_neg_burrageButcher hs hb,
    neg_eq_zero, ButcherTableau.isSymplecticTableau_iff]

section UnconditionalSymplecticFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Unconditional Local Symplectic Extended Step Corollary on Banach Spaces**: let `T` be an
`(s, m)`-stage extended Runge–Kutta tableau with `s ≤ m`, invertible `T.auxConstraintBlock hs`,
nullspace basis `V`, vanishing auxiliary weights (`b_i = 0` for `i ≥ s`), and
`Vᵀ * T.symplecticMatrix * V = 0`. For any $C^\infty$ vector field `f : E → E` on a real Banach
space `E` that is infinitesimally `Ω`-symplectic on an open set `U` containing `z₀`, for all
sufficiently small step sizes `h` near `0` there exists a local step map `Φ : E → E` that is
$C^\infty$ at `z₀`, realizes `T.IsExtendedStep f h z (Φ z)` near `z₀`, and whose Fréchet derivative
at `z₀` preserves `Ω`. -/
theorem eventually_omega_fderiv_localExtendedStep {T : ExtendedRKTableau s m}
    (hs : s ≤ m) (haux : IsUnit (T.auxConstraintBlock hs).det)
    {V : Matrix (Fin m) (Fin s) ℝ} (hV : T.IsNullspaceBasis V)
    (hb : ∀ i : Fin m, s ≤ i.1 → T.weights i = 0)
    (hVMV : Vᵀ * T.symplecticMatrix * V = 0)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {z₀ : E} (hz₀ : z₀ ∈ U) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ Φ : E → E,
      ContDiffAt ℝ ∞ Φ z₀ ∧
      (∀ᶠ z in 𝓝 z₀, T.IsExtendedStep f h z (Φ z)) ∧
      ∀ ξ η : E, Ω (fderiv ℝ Φ z₀ ξ) (fderiv ℝ Φ z₀ η) = Ω ξ η := by
  have hB_symp : (T.toButcherTableau hs).IsSymplecticTableau :=
    (T.toButcherTableau_isSymplecticTableau_iff_nullspace_symplecticMatrix hs haux hV hb).mpr hVMV
  refine (PaperLib.ButcherTableau.IsSymplecticTableau.eventually_omega_fderiv_localStep
      hB_symp hU hf hsymp hz₀).mono ?_
  rintro h ⟨Y, hY_cd, hY_sol, hY_omega⟩
  let Φ : E → E := fun z ↦ (T.toButcherTableau hs).stageOut f h z (Y z)
  have hΦ_cd : ContDiffAt ℝ ∞ Φ z₀ := by
    dsimp only [Φ, ButcherTableau.stageOut_apply]
    have hsum : ContDiffAt ℝ ∞
        (fun z : E ↦ ∑ i : Fin s, (T.toButcherTableau hs).weights i • f (Y z i)) z₀ :=
      ContDiffAt.sum fun i _ ↦ contDiffAt_const.smul
        (hf.contDiffAt.comp z₀
          ((contDiff_apply ℝ (fun _ : Fin s ↦ E) i).contDiffAt.comp z₀ hY_cd))
    exact contDiffAt_id.add (contDiffAt_const.smul hsum)
  refine ⟨Φ, hΦ_cd, ?_, hY_omega⟩
  refine hY_sol.mono fun z hz ↦ ?_
  rw [T.isExtendedStep_iff_butcherTableau hs haux]
  exact ⟨Y z, hz, rfl⟩

end UnconditionalSymplecticFlow
end ReducedSymplecticEquivalence
end ExtendedRKTableau
end Papers.arxiv_2308_06516
