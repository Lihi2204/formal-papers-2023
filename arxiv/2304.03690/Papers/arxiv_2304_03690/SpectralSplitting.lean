module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral Splitting and Boundary Stabilization for Friedrichs' Systems

This module establishes the finite-dimensional matrix spectral-splitting, kernel-preservation,
and positivity lemmas used in the well-posedness and stabilization analysis of $hp$-HDG methods
for one-field and two-field Friedrichs' PDE systems, together with the column-injectivity
conditions and closed-form boundary absolute-value operators for the elliptic and
convection-diffusion model problems.

## Main declarations

### Matrix spectral splitting and positivity
* `posDef_of_posSemidef_dotProduct_eq_zero`: a positive semidefinite real matrix whose
  quadratic form vanishes only at `0` is positive definite.
* `cfc_abs_eq_of_posSemidef_sq`: uniqueness of the positive semidefinite square root of
  `Aᴴ * A`, identifying `CFC.abs A`.
* `posSemidef_half_add_abs`: `(1 / 2 : ℝ) • A + CFC.abs A` is positive semidefinite for
  Hermitian `A`.
* `posSemidef_half_neg_add_abs` and `posSemidef_abs_sub_half`:
  `-(1 / 2 : ℝ) • A + CFC.abs A` and `CFC.abs A - (1 / 2 : ℝ) • A` are positive semidefinite for
  Hermitian `A`.
* `cfc_abs_mulVec_eq_zero_iff`, `dotProduct_cfc_abs_mulVec_eq_zero_iff`, and
  `ker_cfc_abs_eq`: `CFC.abs A` has the same kernel and quadratic null vectors as `A`.
* `posDef_cfc_abs_of_ker_eq_bot`: `CFC.abs A` is positive definite when `A` has trivial
  kernel.
* `posDef_half_add_abs_of_ker_eq_bot`, `posDef_half_neg_add_abs_of_ker_eq_bot`,
  and `posDef_neg_half_add_abs_of_ker_eq_bot`: `(1 / 2 : ℝ) • A + CFC.abs A`,
  `CFC.abs A - (1 / 2 : ℝ) • A`, and `-(1 / 2 : ℝ) • A + CFC.abs A` are positive definite when `A`
  is Hermitian with trivial kernel.

### Column-injectivity and model boundary operators
* `JointlyInjectiveCol` (with `_def` and `_iff`): direct-sum injectivity of a
  family of coupling matrices `B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ`.
* `ker_sum_smul_eq_bot_of_linearIndependent` and
  `ker_sum_smul_eq_bot_of_jointlyInjectiveCol`: triviality of
  $\mathcal{N}(\sum_k n_k B_k)$ for every nonzero normal vector `n`.
* `jointlyInjectiveCol_fin_two_iff` and
  `exists_not_ker_sum_smul_eq_bot_fin_three`: equivalence with the intersection
  of ranges in dimension `d = 2` and a counterexample showing insufficiency for `d = 3`.
* `canonicalBasisColVec` and
  `jointlyInjectiveCol_canonicalBasisColVec`: canonical basis vectors
  `e_k ∈ ℝ^{d × 1}` satisfy `JointlyInjectiveCol`.
* `ellipticBoundaryOp` and `cfc_abs_ellipticBoundaryOp`:
  closed-form expression for `|A|` in the mixed elliptic Friedrichs' system.
* `convDiffBoundaryOp` and `cfc_abs_convDiffBoundaryOp`:
  closed-form expression for `|A|` in the convection-diffusion Friedrichs' system.

## Source correspondence

Corresponds to `arXiv:2304.03690`:
* `eq:Fds_one_hdg_bc`, `eq:Fds_one_hp_globalCon1`, `theo:Fds_one_hp_globalCon`,
  `lem:Fds_one_hp_localCon`: spectral splitting `(1 / 2) A + |A| ≥ 0`, `|A| - (1 / 2) A ≥ 0`,
  and `N(A) = {0} → N(|A|) = {0}`.
* `itm:F1c`, `theo:Fds_two_full_hp_globalCon`, `lem:Fds_two_partial_hp_localCon`,
  `theo:Fds_two_partial_hp_globalCon`: triviality of `N(B)` and `N(∑_k n_k B_k)` for nonzero
  normal vectors `n`.
* `eq:Fds_block_mat_elliptic`, `eq:Fds_block_mat_mixed`, and the closed-form boundary operator
  modulus displays in the elliptic and convection-diffusion well-posedness proofs.

## Formalization Notes

* In `itm:F1c`, `theo:Fds_two_full_hp_globalCon`, `lem:Fds_two_partial_hp_localCon`,
  `theo:Fds_two_partial_hp_globalCon`, and the numerical model discussions, the paper writes
  $\bigcap_{k=1}^d \mathrm{Range}(B_k) = \emptyset$; because an intersection of linear subspaces
  always contains `0`, $\{0\}$ is intended. Moreover, for $d \ge 3$ (or when pairwise
  intersections are nontrivial), $\bigcap_{k=1}^d \mathrm{Range}(B_k) = \{0\}$ together with
  $\mathcal{N}(B_k) = \{0\}$ does not imply $\mathcal{N}(\sum_{k=1}^d n_k B_k) = \{0\}$ for all
  $n \ne 0$ (witnessed by `exists_not_ker_sum_smul_eq_bot_fin_three`), whereas in $d = 2$ it is
  equivalent to `JointlyInjectiveCol` (`jointlyInjectiveCol_fin_two_iff`). For general $d$, we
  formulate the strengthened hypothesis `JointlyInjectiveCol` (and the weaker pointwise
  `LinearIndependent` hypothesis for the boundary kernel conclusion).
* In the elliptic boundary modulus display, the $(2,2)$-entry of $|A|$ is written as
  $\|n\|_2^2$ rather than $\|n\|_2$; on unit outward normals (`n ⬝ᵥ n = 1`) both equal `1`, and we
  state `cfc_abs_ellipticBoundaryOp` under `n ⬝ᵥ n = 1`.
-/

@[expose] public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2304_03690

/-! ### Matrix spectral splitting and positivity -/

section SpectralSplitting

open Matrix

variable {n : Type*} [Fintype n]

/-- A positive semidefinite real matrix whose quadratic form vanishes only at `0` is positive
definite. -/
theorem posDef_of_posSemidef_dotProduct_eq_zero {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hker : ∀ x, x ⬝ᵥ (P *ᵥ x) = 0 → x = 0) : P.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hP.isHermitian, fun x hx ↦ ?_⟩
  have hnn : 0 ≤ x ⬝ᵥ (P *ᵥ x) := by
    simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x
  have hne : x ⬝ᵥ (P *ᵥ x) ≠ 0 := fun h0 ↦ hx (hker x h0)
  simpa only [star_trivial] using lt_of_le_of_ne hnn hne.symm

section AbsSplitting

attribute [local instance] Classical.decEq

/-- If `M` is positive semidefinite and `M * M = Aᴴ * A`, then `CFC.abs A = M`. -/
theorem cfc_abs_eq_of_posSemidef_sq {A M : Matrix n n ℝ} (hM : M.PosSemidef)
    (hsq : M * M = Aᴴ * A) : CFC.abs A = M := by
  rw [CFC.abs, star_eq_conjTranspose]
  exact CFC.sqrt_unique hsq hM.nonneg

/-- For a Hermitian real matrix `A`, `(1 / 2 : ℝ) • A + CFC.abs A` is positive semidefinite. -/
theorem posSemidef_half_add_abs {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ((1 / 2 : ℝ) • A + CFC.abs A).PosSemidef := by
  have hposPart : (0 : Matrix n n ℝ) ≤ CFC.abs A + A := by
    rw [CFC.abs_add_self A hA.isSelfAdjoint]
    exact nsmul_nonneg (CFC.posPart_nonneg A) 2
  have hsplit : (1 / 2 : ℝ) • A + CFC.abs A =
      (1 / 2 : ℝ) • (CFC.abs A + A) + (1 / 2 : ℝ) • CFC.abs A := by
    module
  rw [hsplit]
  exact nonneg_iff_posSemidef.mp <| add_nonneg (smul_nonneg (by norm_num) hposPart)
    (smul_nonneg (by norm_num) (CFC.abs_nonneg A))

/-- For a Hermitian real matrix `A`, `-(1 / 2 : ℝ) • A + CFC.abs A` is positive semidefinite. -/
theorem posSemidef_half_neg_add_abs {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (-(1 / 2 : ℝ) • A + CFC.abs A).PosSemidef := by
  simpa only [smul_neg, neg_smul, CFC.abs_neg] using posSemidef_half_add_abs hA.neg

/-- For a Hermitian real matrix `A`, `CFC.abs A - (1 / 2 : ℝ) • A` is positive semidefinite. -/
theorem posSemidef_abs_sub_half {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (CFC.abs A - (1 / 2 : ℝ) • A).PosSemidef := by
  simpa only [sub_eq_neg_add, neg_smul] using posSemidef_half_neg_add_abs hA

/-- For any real square matrix `A`, `CFC.abs A` and `A` have the same right-multiplication
null vectors. -/
theorem cfc_abs_mulVec_eq_zero_iff (A : Matrix n n ℝ) (x : n → ℝ) :
    CFC.abs A *ᵥ x = 0 ↔ A *ᵥ x = 0 := by
  have habs_psd : (CFC.abs A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)
  have hnorm_eq : (CFC.abs A *ᵥ x) ⬝ᵥ (CFC.abs A *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    calc
      (CFC.abs A *ᵥ x) ⬝ᵥ (CFC.abs A *ᵥ x)
          = star (CFC.abs A *ᵥ x) ⬝ᵥ (CFC.abs A *ᵥ x) := by rw [star_trivial]
      _ = star x ⬝ᵥ ((CFC.abs A)ᴴ *ᵥ (CFC.abs A *ᵥ x)) := by
          rw [star_mulVec, ← dotProduct_mulVec]
      _ = star x ⬝ᵥ (((CFC.abs A)ᴴ * CFC.abs A) *ᵥ x) := by rw [mulVec_mulVec]
      _ = x ⬝ᵥ ((CFC.abs A * CFC.abs A) *ᵥ x) := by
          rw [star_trivial, habs_psd.isHermitian.eq]
      _ = x ⬝ᵥ ((Aᴴ * A) *ᵥ x) := by rw [CFC.abs_mul_abs, star_eq_conjTranspose]
      _ = star x ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ x)) := by rw [star_trivial, mulVec_mulVec]
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
          rw [dotProduct_mulVec, ← star_mulVec, star_trivial]
  rw [← dotProduct_self_eq_zero, ← dotProduct_self_eq_zero (v := A *ᵥ x), hnorm_eq]

/-- A vector `x` satisfies `x ⬝ᵥ (CFC.abs A *ᵥ x) = 0` if and only if `A *ᵥ x = 0`. -/
theorem dotProduct_cfc_abs_mulVec_eq_zero_iff (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (CFC.abs A *ᵥ x) = 0 ↔ A *ᵥ x = 0 := by
  have habs_psd : (CFC.abs A).PosSemidef := nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)
  rw [← cfc_abs_mulVec_eq_zero_iff A x, ← habs_psd.dotProduct_mulVec_zero_iff, star_trivial]

/-- For any real square matrix `A`, `CFC.abs A` and `A` have identical kernels. -/
theorem ker_cfc_abs_eq (A : Matrix n n ℝ) :
    LinearMap.ker (CFC.abs A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  exact cfc_abs_mulVec_eq_zero_iff A x

/-- If `A` has trivial kernel, then `CFC.abs A` is positive definite. -/
theorem posDef_cfc_abs_of_ker_eq_bot (A : Matrix n n ℝ) (hker : ∀ x, A *ᵥ x = 0 → x = 0) :
    (CFC.abs A).PosDef := by
  refine posDef_of_posSemidef_dotProduct_eq_zero (nonneg_iff_posSemidef.mp (CFC.abs_nonneg A))
    fun x hx ↦ ?_
  exact hker x ((dotProduct_cfc_abs_mulVec_eq_zero_iff A x).mp hx)

/-- If `A` is Hermitian with trivial kernel, then `(1 / 2 : ℝ) • A + CFC.abs A` is positive
definite. -/
theorem posDef_half_add_abs_of_ker_eq_bot {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hker : ∀ x, A *ᵥ x = 0 → x = 0) : ((1 / 2 : ℝ) • A + CFC.abs A).PosDef := by
  refine posDef_of_posSemidef_dotProduct_eq_zero (posSemidef_half_add_abs hA) fun x hx ↦ ?_
  have hP₁ : ((1 / 2 : ℝ) • (CFC.abs A + A)).PosSemidef := by
    refine nonneg_iff_posSemidef.mp (smul_nonneg (by norm_num) ?_)
    rw [CFC.abs_add_self A hA.isSelfAdjoint]
    exact nsmul_nonneg (CFC.posPart_nonneg A) 2
  have hP₂ : ((1 / 2 : ℝ) • CFC.abs A).PosSemidef :=
    nonneg_iff_posSemidef.mp (smul_nonneg (by norm_num) (CFC.abs_nonneg A))
  have hsplit : (1 / 2 : ℝ) • A + CFC.abs A =
      (1 / 2 : ℝ) • (CFC.abs A + A) + (1 / 2 : ℝ) • CFC.abs A := by
    module
  have hsum : x ⬝ᵥ (((1 / 2 : ℝ) • (CFC.abs A + A)) *ᵥ x) +
      x ⬝ᵥ (((1 / 2 : ℝ) • CFC.abs A) *ᵥ x) = 0 := by
    simpa only [hsplit, add_mulVec, dotProduct_add] using hx
  have hq₁ : 0 ≤ x ⬝ᵥ (((1 / 2 : ℝ) • (CFC.abs A + A)) *ᵥ x) := by
    simpa only [star_trivial] using hP₁.dotProduct_mulVec_nonneg x
  have hq₂ : 0 ≤ x ⬝ᵥ (((1 / 2 : ℝ) • CFC.abs A) *ᵥ x) := by
    simpa only [star_trivial] using hP₂.dotProduct_mulVec_nonneg x
  have hq₂_zero : x ⬝ᵥ (((1 / 2 : ℝ) • CFC.abs A) *ᵥ x) = 0 := by linarith
  have habs_zero : x ⬝ᵥ (CFC.abs A *ᵥ x) = 0 := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at hq₂_zero
    exact (mul_eq_zero.mp hq₂_zero).resolve_left (by norm_num)
  exact hker x ((dotProduct_cfc_abs_mulVec_eq_zero_iff A x).mp habs_zero)

/-- If `A` is Hermitian with trivial kernel, then `CFC.abs A - (1 / 2 : ℝ) • A` is positive
definite. -/
theorem posDef_half_neg_add_abs_of_ker_eq_bot {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hker : ∀ x, A *ᵥ x = 0 → x = 0) : (CFC.abs A - (1 / 2 : ℝ) • A).PosDef := by
  have hneg := posDef_half_add_abs_of_ker_eq_bot hA.neg fun x hx ↦
    hker x (neg_eq_zero.mp (by simpa only [neg_mulVec] using hx))
  simpa only [smul_neg, CFC.abs_neg, add_comm, ← sub_eq_add_neg] using hneg

/-- If `A` is Hermitian with trivial kernel, then `-(1 / 2 : ℝ) • A + CFC.abs A` is positive
definite. -/
theorem posDef_neg_half_add_abs_of_ker_eq_bot {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (hker : ∀ x, A *ᵥ x = 0 → x = 0) : (-(1 / 2 : ℝ) • A + CFC.abs A).PosDef := by
  simpa only [neg_smul, neg_add_eq_sub] using posDef_half_neg_add_abs_of_ker_eq_bot hA hker

end AbsSplitting

end SpectralSplitting

/-! ### Column-injectivity and model boundary operators -/

open Matrix

section ColumnInjectivity

/-- Direct-sum injectivity of a family of coupling matrices `B_1, …, B_d ∈ ℝ^{m_σ × m_u}`:
`∑ k, B k *ᵥ v k = 0` implies `v k = 0` for every `k`. -/
def JointlyInjectiveCol {d mSigma mU : ℕ}
    (B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ) : Prop :=
  ∀ v : Fin d → (Fin mU → ℝ), (∑ k : Fin d, B k *ᵥ v k = 0) → ∀ k, v k = 0

/-- Definitional characterization of `JointlyInjectiveCol`. -/
theorem jointlyInjectiveCol_def {d mSigma mU : ℕ}
    (B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ) :
    JointlyInjectiveCol B ↔
      ∀ v : Fin d → (Fin mU → ℝ), (∑ k : Fin d, B k *ᵥ v k = 0) → ∀ k, v k = 0 :=
  Iff.rfl

@[simp, grind =]
theorem jointlyInjectiveCol_iff {d mSigma mU : ℕ}
    (B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ) :
    JointlyInjectiveCol B ↔
      ∀ v : Fin d → (Fin mU → ℝ), (∑ k : Fin d, B k *ᵥ v k = 0) → ∀ k, v k = 0 :=
  Iff.rfl

/-- Dot-notation projection extracting `v k = 0` from `JointlyInjectiveCol B` and
`∑ k, B k *ᵥ v k = 0`. -/
theorem JointlyInjectiveCol.eq_zero_of_sum_mulVec_eq_zero {d mSigma mU : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B)
    {v : Fin d → (Fin mU → ℝ)} (hv : ∑ k : Fin d, B k *ᵥ v k = 0) (k : Fin d) : v k = 0 :=
  hB v hv k

/-- Under `JointlyInjectiveCol B`, each individual matrix `B k` has injective `mulVec`. -/
theorem JointlyInjectiveCol.mulVec_injective {d mSigma mU : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B) (k : Fin d) :
    Function.Injective (B k).mulVec := by
  classical
  refine (injective_iff_map_eq_zero (B k).mulVecLin).mpr fun u hu ↦ ?_
  have hsum : ∑ j : Fin d, B j *ᵥ (if j = k then u else 0) = 0 := by
    rw [Finset.sum_eq_single k]
    · simpa [Matrix.mulVecLin_apply] using hu
    · intro j _ hjk
      simp [hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simpa using hB (fun j ↦ if j = k then u else 0) hsum k

/-- Under `JointlyInjectiveCol B`, the vectors `(B k) *ᵥ u` are linearly independent for every
nonzero `u`. -/
theorem JointlyInjectiveCol.linearIndependent {d mSigma mU : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B)
    {u : Fin mU → ℝ} (hu : u ≠ 0) : LinearIndependent ℝ (fun k : Fin d ↦ B k *ᵥ u) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k ↦ ?_
  have hsum : ∑ j : Fin d, B j *ᵥ (c j • u) = 0 := by
    simpa only [Matrix.mulVec_smul] using hc
  have hck : c k • u = 0 := hB (fun j ↦ c j • u) hsum k
  exact (smul_eq_zero.mp hck).resolve_right hu

/-- If `(B k) *ᵥ u` are linearly independent for every nonzero `u`, then every nontrivial linear
combination `∑ k, n k • B k` has trivial kernel. -/
theorem ker_sum_smul_eq_bot_of_linearIndependent {d mSigma mU : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ}
    (hLI : ∀ u : Fin mU → ℝ, u ≠ 0 → LinearIndependent ℝ (fun k : Fin d ↦ B k *ᵥ u)) :
    ∀ n : Fin d → ℝ, n ≠ 0 → ∀ u, (∑ k, n k • B k) *ᵥ u = 0 → u = 0 := by
  intro n hn u hu
  by_contra hu0
  have hsum : ∑ k : Fin d, n k • (B k *ᵥ u) = 0 := by
    simpa only [Matrix.sum_mulVec, Matrix.smul_mulVec] using hu
  have hzero : ∀ k : Fin d, n k = 0 := Fintype.linearIndependent_iff.mp (hLI u hu0) n hsum
  exact hn (funext hzero)

/-- If `JointlyInjectiveCol B` holds, then every nontrivial linear combination `∑ k, n k • B k`
has trivial kernel. -/
theorem ker_sum_smul_eq_bot_of_jointlyInjectiveCol {d mSigma mU : ℕ}
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B) :
    ∀ n : Fin d → ℝ, n ≠ 0 → ∀ u, (∑ k, n k • B k) *ᵥ u = 0 → u = 0 :=
  ker_sum_smul_eq_bot_of_linearIndependent fun _ hu ↦ hB.linearIndependent hu

/-- In spatial dimension `d = 2`, `JointlyInjectiveCol B` is equivalent to each `B k` having
trivial kernel together with `range (B 0) ⊓ range (B 1) = ⊥`. -/
theorem jointlyInjectiveCol_fin_two_iff {mSigma mU : ℕ}
    (B : Fin 2 → Matrix (Fin mSigma) (Fin mU) ℝ) :
    JointlyInjectiveCol B ↔
      (∀ k : Fin 2, ∀ u : Fin mU → ℝ, B k *ᵥ u = 0 → u = 0) ∧
        LinearMap.range (B 0).mulVecLin ⊓ LinearMap.range (B 1).mulVecLin = ⊥ := by
  constructor
  · intro hB
    refine ⟨fun k u hu ↦ (injective_iff_map_eq_zero (B k).mulVecLin).mp
        (hB.mulVec_injective k) u hu, ?_⟩
    rw [eq_bot_iff]
    rintro y ⟨⟨u₀, hu₀⟩, ⟨u₁, hu₁⟩⟩
    have hsum : ∑ k : Fin 2, B k *ᵥ (![u₀, -u₁] k) = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec_neg]
      rw [Matrix.mulVecLin_apply] at hu₀ hu₁
      rw [hu₀, hu₁, add_neg_cancel]
    have h0 : u₀ = 0 := by simpa using hB (![u₀, -u₁]) hsum 0
    simp only [Submodule.mem_bot]
    rw [← hu₀, Matrix.mulVecLin_apply, h0, Matrix.mulVec_zero]
  · rintro ⟨hker, hinter⟩ v hv k
    rw [Fin.sum_univ_two] at hv
    have hmem : B 0 *ᵥ v 0 ∈
        LinearMap.range (B 0).mulVecLin ⊓ LinearMap.range (B 1).mulVecLin := by
      refine ⟨⟨v 0, rfl⟩, ⟨-v 1, ?_⟩⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg]
      exact (eq_neg_of_add_eq_zero_left hv).symm
    rw [hinter, Submodule.mem_bot] at hmem
    have hv0 : v 0 = 0 := hker 0 (v 0) hmem
    have hv1 : v 1 = 0 := hker 1 (v 1) (by simpa [hv0] using hv)
    fin_cases k
    · exact hv0
    · exact hv1

/-- Counterexample in dimension `d = 3`: the family `B = [(1, 0)ᵀ, (0, 1)ᵀ, (1, 1)ᵀ]` satisfies
trivial individual kernels and `⨅ k, range (B k) = ⊥`, yet `(1, 1, -1)` gives a nontrivial
combination with zero matrix and hence fails `JointlyInjectiveCol` and the boundary kernel
property. -/
theorem exists_not_ker_sum_smul_eq_bot_fin_three :
    ∃ B : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ,
      (∀ k : Fin 3, ∀ u : Fin 1 → ℝ, B k *ᵥ u = 0 → u = 0) ∧
      (⨅ k : Fin 3, LinearMap.range (B k).mulVecLin) = ⊥ ∧
      ¬ JointlyInjectiveCol B ∧
      ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∃ u : Fin 1 → ℝ, u ≠ 0 ∧ (∑ k, n k • B k) *ᵥ u = 0 := by
  let B : Fin 3 → Matrix (Fin 2) (Fin 1) ℝ :=
    ![Matrix.replicateCol (Fin 1) ![1, 0],
      Matrix.replicateCol (Fin 1) ![0, 1],
      Matrix.replicateCol (Fin 1) ![1, 1]]
  refine ⟨B, ?_, ?_, ?_, ![1, 1, -1], ?_, ![1], ?_, ?_⟩
  · intro k u hu
    ext j
    fin_cases j
    fin_cases k
    · have h0 := congr_fun hu 0
      simpa [B, Matrix.mulVec, dotProduct] using h0
    · have h1 := congr_fun hu 1
      simpa [B, Matrix.mulVec, dotProduct] using h1
    · have h0 := congr_fun hu 0
      simpa [B, Matrix.mulVec, dotProduct] using h0
  · rw [eq_bot_iff]
    intro y hy
    simp only [Submodule.mem_iInf, LinearMap.mem_range, Matrix.mulVecLin_apply] at hy
    obtain ⟨u₀, hu₀⟩ := hy 0
    obtain ⟨u₁, hu₁⟩ := hy 1
    have hy0 : y 0 = 0 := by
      have h := congr_fun hu₁ 0
      simpa [B, Matrix.mulVec, dotProduct] using h.symm
    have hy1 : y 1 = 0 := by
      have h := congr_fun hu₀ 1
      simpa [B, Matrix.mulVec, dotProduct] using h.symm
    ext i
    fin_cases i
    · exact hy0
    · exact hy1
  · intro hB
    have hsum : ∑ k : Fin 3, B k *ᵥ (![![1], ![1], ![-1]] k) = 0 := by
      rw [Fin.sum_univ_three]
      ext i
      fin_cases i <;> simp [B, Matrix.vecHead]
    have h0 := congr_fun (hB (![![1], ![1], ![-1]]) hsum 0) 0
    simp at h0
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · intro h
    have h0 := congr_fun h 0
    simp at h0
  · rw [Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct]

/-- The `k`-th canonical basis column vector `e_k ∈ ℝ^{d × 1}`. -/
def canonicalBasisColVec (d : ℕ) (k : Fin d) : Matrix (Fin d) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) (Pi.single k 1)

/-- Definitional equation for `canonicalBasisColVec`. -/
theorem canonicalBasisColVec_def (d : ℕ) (k : Fin d) :
    canonicalBasisColVec d k = Matrix.replicateCol (Fin 1) (Pi.single k 1) :=
  rfl

@[simp, grind =]
theorem canonicalBasisColVec_apply (d : ℕ) (k i : Fin d) (j : Fin 1) :
    canonicalBasisColVec d k i j = (Pi.single k (1 : ℝ) : Fin d → ℝ) i :=
  rfl

@[simp]
theorem canonicalBasisColVec_mulVec (d : ℕ) (k : Fin d) (u : Fin 1 → ℝ) :
    canonicalBasisColVec d k *ᵥ u = u 0 • Pi.single k (1 : ℝ) := by
  ext i
  simp only [canonicalBasisColVec, Matrix.mulVec, dotProduct, Matrix.replicateCol_apply,
    Fintype.sum_unique, Fin.default_eq_zero, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Weighting the canonical basis columns by `n : Fin d → ℝ` yields the column matrix `n`. -/
theorem sum_smul_canonicalBasisColVec (d : ℕ) (n : Fin d → ℝ) :
    ∑ k : Fin d, n k • canonicalBasisColVec d k = Matrix.replicateCol (Fin 1) n := by
  ext i j
  simp [Matrix.sum_apply, canonicalBasisColVec, Pi.single_apply]

/-- Weighting the transposed canonical basis columns by `n : Fin d → ℝ` yields the row matrix
`nᵀ`. -/
theorem sum_smul_transpose_canonicalBasisColVec (d : ℕ) (n : Fin d → ℝ) :
    ∑ k : Fin d, n k • (canonicalBasisColVec d k)ᵀ = Matrix.replicateRow (Fin 1) n := by
  rw [← Matrix.transpose_replicateCol, ← sum_smul_canonicalBasisColVec d n, Matrix.transpose_sum]
  simp only [Matrix.transpose_smul]

/-- The canonical basis column vectors `(e_k)_{k=1}^d` satisfy `JointlyInjectiveCol`. -/
theorem jointlyInjectiveCol_canonicalBasisColVec (d : ℕ) :
    JointlyInjectiveCol (canonicalBasisColVec d) := by
  intro v hv k
  ext j
  fin_cases j
  have hk := congr_fun hv k
  simp only [Finset.sum_apply, canonicalBasisColVec_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.zero_apply] at hk
  exact hk

end ColumnInjectivity

section ModelBoundaryOperators

/-- Boundary flux matrix `A = ∑ k, n_k A_k` for the mixed elliptic Friedrichs' system in block
form `[[0, n], [nᵀ, 0]]` on `Fin d ⊕ Fin 1`. -/
def ellipticBoundaryOp {d : ℕ} (n : Fin d → ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n) (Matrix.replicateRow (Fin 1) n) 0

/-- Definitional equation for `ellipticBoundaryOp`. -/
theorem ellipticBoundaryOp_def {d : ℕ} (n : Fin d → ℝ) :
    ellipticBoundaryOp n =
      Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n) (Matrix.replicateRow (Fin 1) n) 0 :=
  rfl

@[simp]
theorem ellipticBoundaryOp_toBlocks₁₁ {d : ℕ} (n : Fin d → ℝ) :
    (ellipticBoundaryOp n).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem ellipticBoundaryOp_toBlocks₁₂ {d : ℕ} (n : Fin d → ℝ) :
    (ellipticBoundaryOp n).toBlocks₁₂ = Matrix.replicateCol (Fin 1) n :=
  rfl

@[simp]
theorem ellipticBoundaryOp_toBlocks₂₁ {d : ℕ} (n : Fin d → ℝ) :
    (ellipticBoundaryOp n).toBlocks₂₁ = Matrix.replicateRow (Fin 1) n :=
  rfl

@[simp]
theorem ellipticBoundaryOp_toBlocks₂₂ {d : ℕ} (n : Fin d → ℝ) :
    (ellipticBoundaryOp n).toBlocks₂₂ = 0 :=
  rfl

/-- `ellipticBoundaryOp n` is Hermitian (symmetric). -/
theorem isHermitian_ellipticBoundaryOp {d : ℕ} (n : Fin d → ℝ) :
    (ellipticBoundaryOp n).IsHermitian := by
  rw [Matrix.IsHermitian, ellipticBoundaryOp_def, Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `ellipticBoundaryOp n` equals the normal combination `∑ k, n k • A_k` of the elliptic
Friedrichs' flux matrices. -/
theorem ellipticBoundaryOp_eq_sum {d : ℕ} (n : Fin d → ℝ) :
    ellipticBoundaryOp n =
      ∑ k : Fin d,
        n k • Matrix.fromBlocks 0 (canonicalBasisColVec d k) (canonicalBasisColVec d k)ᵀ 0 := by
  ext (i | i) (j | j)
  · simp [ellipticBoundaryOp, Matrix.sum_apply]
  · simp [ellipticBoundaryOp, Matrix.sum_apply, canonicalBasisColVec, Pi.single_apply]
  · simp [ellipticBoundaryOp, Matrix.sum_apply, canonicalBasisColVec, Pi.single_apply]
  · simp [ellipticBoundaryOp, Matrix.sum_apply]

private lemma vecMulVec_mulVec {d : ℕ} (n x : Fin d → ℝ) :
    Matrix.vecMulVec n n *ᵥ x = (n ⬝ᵥ x) • n := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma vecMulVec_mul_vecMulVec {d : ℕ} (n : Fin d → ℝ) :
    Matrix.vecMulVec n n * Matrix.vecMulVec n n = (n ⬝ᵥ n) • Matrix.vecMulVec n n := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma replicateRow_mul_replicateCol_fin_one {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    Matrix.replicateRow (Fin 1) n * Matrix.replicateCol (Fin 1) n =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [hn]

private lemma vecMulVec_mul_replicateCol {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    Matrix.vecMulVec n n * Matrix.replicateCol (Fin 1) n = Matrix.replicateCol (Fin 1) n := by
  rw [Matrix.vecMulVec_eq (Fin 1) n n, Matrix.mul_assoc, replicateRow_mul_replicateCol_fin_one hn,
    Matrix.mul_one]

private lemma replicateRow_mul_vecMulVec {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    Matrix.replicateRow (Fin 1) n * Matrix.vecMulVec n n = Matrix.replicateRow (Fin 1) n := by
  rw [Matrix.vecMulVec_eq (Fin 1) n n, ← Matrix.mul_assoc,
    replicateRow_mul_replicateCol_fin_one hn, Matrix.one_mul]

private lemma dotProduct_replicateCol_mulVec {d : ℕ} (n u : Fin d → ℝ) (v : Fin 1 → ℝ) :
    u ⬝ᵥ (Matrix.replicateCol (Fin 1) n *ᵥ v) = (n ⬝ᵥ u) * v 0 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.replicateCol_apply, Fintype.sum_unique,
    Fin.default_eq_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_replicateRow_mulVec {d : ℕ} (n u : Fin d → ℝ) (v : Fin 1 → ℝ) :
    v ⬝ᵥ (Matrix.replicateRow (Fin 1) n *ᵥ u) = (n ⬝ᵥ u) * v 0 := by
  simp [dotProduct, Matrix.mulVec, mul_comm]

private lemma replicateCol_mul_replicateRow_eq {d : ℕ} (n : Fin d → ℝ) :
    Matrix.replicateCol (Fin 1) n * Matrix.replicateRow (Fin 1) n = Matrix.vecMulVec n n :=
  (Matrix.vecMulVec_eq (Fin 1) n n).symm

/-- Closed-form expression for `CFC.abs (ellipticBoundaryOp n)` on a unit normal `n ⬝ᵥ n = 1`:
`CFC.abs (ellipticBoundaryOp n) = Matrix.fromBlocks (Matrix.vecMulVec n n) 0 0 1`. -/
theorem cfc_abs_ellipticBoundaryOp {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    CFC.abs (ellipticBoundaryOp n) = Matrix.fromBlocks (Matrix.vecMulVec n n) 0 0 1 := by
  let M : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (Matrix.vecMulVec n n) 0 0 1
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp [M, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x ↦ ?_
    rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.one_mulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (x ∘ Sum.inl) n]
    exact add_nonneg (mul_self_nonneg (n ⬝ᵥ (x ∘ Sum.inl)))
      (dotProduct_self_star_nonneg (x ∘ Sum.inr))
  have hsq : M * M = (ellipticBoundaryOp n)ᴴ * ellipticBoundaryOp n := by
    rw [(isHermitian_ellipticBoundaryOp n).eq]
    have hM_sq : M * M = Matrix.fromBlocks (Matrix.vecMulVec n n) 0 0 1 := by
      simp only [M, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.one_mul, vecMulVec_mul_vecMulVec, hn, one_smul]
    have hA_sq : ellipticBoundaryOp n * ellipticBoundaryOp n =
        Matrix.fromBlocks (Matrix.vecMulVec n n) 0 0 1 := by
      simp only [ellipticBoundaryOp, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        add_zero, zero_add, replicateRow_mul_replicateCol_fin_one hn,
        replicateCol_mul_replicateRow_eq]
    rw [hM_sq, hA_sq]
  exact cfc_abs_eq_of_posSemidef_sq hM_psd hsq

/-- Boundary flux matrix `A = ∑ k, n_k A_k` for the convection-diffusion Friedrichs' system in
block form `[[0, n], [nᵀ, βn]]` on `Fin d ⊕ Fin 1`, where `βn = β ⬝ᵥ n`. -/
def convDiffBoundaryOp {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n) (Matrix.replicateRow (Fin 1) n)
    (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ))

/-- Definitional equation for `convDiffBoundaryOp`. -/
theorem convDiffBoundaryOp_def {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    convDiffBoundaryOp n βn =
      Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n) (Matrix.replicateRow (Fin 1) n)
        (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  rfl

@[simp]
theorem convDiffBoundaryOp_toBlocks₁₁ {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    (convDiffBoundaryOp n βn).toBlocks₁₁ = 0 :=
  rfl

@[simp]
theorem convDiffBoundaryOp_toBlocks₁₂ {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    (convDiffBoundaryOp n βn).toBlocks₁₂ = Matrix.replicateCol (Fin 1) n :=
  rfl

@[simp]
theorem convDiffBoundaryOp_toBlocks₂₁ {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    (convDiffBoundaryOp n βn).toBlocks₂₁ = Matrix.replicateRow (Fin 1) n :=
  rfl

@[simp]
theorem convDiffBoundaryOp_toBlocks₂₂ {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    (convDiffBoundaryOp n βn).toBlocks₂₂ = βn • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
  rfl

/-- `convDiffBoundaryOp n βn` is Hermitian (symmetric). -/
theorem isHermitian_convDiffBoundaryOp {d : ℕ} (n : Fin d → ℝ) (βn : ℝ) :
    (convDiffBoundaryOp n βn).IsHermitian := by
  rw [Matrix.IsHermitian, convDiffBoundaryOp_def, Matrix.fromBlocks_conjTranspose]
  simp [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- `convDiffBoundaryOp n (β ⬝ᵥ n)` equals the normal combination `∑ k, n k • A_k` of the
convection-diffusion Friedrichs' flux matrices. -/
theorem convDiffBoundaryOp_eq_sum {d : ℕ} (n β : Fin d → ℝ) :
    convDiffBoundaryOp n (β ⬝ᵥ n) =
      ∑ k : Fin d,
        n k • Matrix.fromBlocks 0 (canonicalBasisColVec d k) (canonicalBasisColVec d k)ᵀ
          (β k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  ext (i | i) (j | j)
  · simp [convDiffBoundaryOp, Matrix.sum_apply]
  · simp [convDiffBoundaryOp, Matrix.sum_apply, canonicalBasisColVec, Pi.single_apply]
  · simp [convDiffBoundaryOp, Matrix.sum_apply, canonicalBasisColVec, Pi.single_apply]
  · fin_cases i
    fin_cases j
    simp [convDiffBoundaryOp, Matrix.sum_apply, dotProduct, mul_comm]

/-- Closed-form expression for `CFC.abs (convDiffBoundaryOp n βn)` on a unit normal
`n ⬝ᵥ n = 1`. -/
theorem cfc_abs_convDiffBoundaryOp {d : ℕ} {n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) (βn : ℝ) :
    CFC.abs (convDiffBoundaryOp n βn) =
      (1 / Real.sqrt (βn ^ 2 + 4)) •
        Matrix.fromBlocks ((2 : ℝ) • Matrix.vecMulVec n n)
          (βn • Matrix.replicateCol (Fin 1) n)
          (βn • Matrix.replicateRow (Fin 1) n)
          ((βn ^ 2 + 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let r : ℝ := Real.sqrt (βn ^ 2 + 4)
  have hpos : 0 < βn ^ 2 + 4 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = βn ^ 2 + 4 := Real.sq_sqrt hpos.le
  let N : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • Matrix.vecMulVec n n)
      (βn • Matrix.replicateCol (Fin 1) n)
      (βn • Matrix.replicateRow (Fin 1) n)
      ((βn ^ 2 + 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let M : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ := (1 / r) • N
  have hN_herm : N.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp [N, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hN_psd : N.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hN_herm fun x ↦ ?_
    rw [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec, dotProduct_add,
      vecMulVec_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct_replicateCol_mulVec, dotProduct_replicateRow_mulVec]
    set s : ℝ := n ⬝ᵥ (x ∘ Sum.inl)
    set y : ℝ := x (Sum.inr 0)
    have h11 : (x ∘ Sum.inl) ⬝ᵥ n = s := dotProduct_comm (x ∘ Sum.inl) n
    have hy0 : (x ∘ Sum.inr) 0 = y := rfl
    have h22 : (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) = y ^ 2 := by
      simp [y, dotProduct, sq]
    rw [h11, hy0, h22]
    have hid : 2 * (s * s) + βn * (s * y) + (βn * (s * y) + (βn ^ 2 + 2) * y ^ 2) =
        s ^ 2 + (s + βn * y) ^ 2 + 2 * y ^ 2 := by ring
    rw [hid]
    positivity
  have hM_psd : M.PosSemidef := hN_psd.smul (by positivity)
  have hN_sq : N * N = (βn ^ 2 + 4) • (convDiffBoundaryOp n βn * convDiffBoundaryOp n βn) := by
    have hA_sq : convDiffBoundaryOp n βn * convDiffBoundaryOp n βn =
        Matrix.fromBlocks (Matrix.vecMulVec n n)
          (βn • Matrix.replicateCol (Fin 1) n)
          (βn • Matrix.replicateRow (Fin 1) n)
          ((1 + βn ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      simp only [convDiffBoundaryOp, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
        zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
        replicateRow_mul_replicateCol_fin_one hn, replicateCol_mul_replicateRow_eq]
      simp only [Matrix.fromBlocks_inj, smul_smul, ← sq, true_and]
      rw [add_smul, one_smul]
    have hN_mul : N * N =
        Matrix.fromBlocks ((βn ^ 2 + 4) • Matrix.vecMulVec n n)
          (((βn ^ 2 + 4) * βn) • Matrix.replicateCol (Fin 1) n)
          (((βn ^ 2 + 4) * βn) • Matrix.replicateRow (Fin 1) n)
          (((βn ^ 2 + 4) * (1 + βn ^ 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      simp only [N, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_one, Matrix.one_mul, vecMulVec_mul_vecMulVec, hn, one_smul,
        vecMulVec_mul_replicateCol hn, replicateRow_mul_vecMulVec hn,
        replicateRow_mul_replicateCol_fin_one hn, replicateCol_mul_replicateRow_eq,
        ← add_smul, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> congr 1 <;> ring
    rw [hN_mul, hA_sq, Matrix.fromBlocks_smul]
    simp only [smul_smul]
  have hsq : M * M = (convDiffBoundaryOp n βn)ᴴ * convDiffBoundaryOp n βn := by
    rw [(isHermitian_convDiffBoundaryOp n βn).eq]
    calc
      M * M = (1 / r) • N * ((1 / r) • N) := rfl
      _ = (1 / r ^ 2) • (N * N) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1
          ring
      _ = (1 / (βn ^ 2 + 4)) •
            ((βn ^ 2 + 4) • (convDiffBoundaryOp n βn * convDiffBoundaryOp n βn)) := by
          rw [hr_sq, hN_sq]
      _ = convDiffBoundaryOp n βn * convDiffBoundaryOp n βn := by
          rw [smul_smul, one_div_mul_cancel hpos.ne', one_smul]
  exact cfc_abs_eq_of_posSemidef_sq hM_psd hsq

end ModelBoundaryOperators

end Papers.arxiv_2304_03690
