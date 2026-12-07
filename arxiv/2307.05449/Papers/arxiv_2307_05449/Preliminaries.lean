module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Cem Güneri, Tekgül
   Kalaycı, "On the hull and complementarity of one generator quasi-cyclic codes and
   four-circulant codes", arXiv:2307.05449 (v2), https://arxiv.org/abs/2307.05449. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.InformationTheory.Coding.Hull
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

/-!
# Section 2 (Part 1): Hulls, Complementarity, and Quasi-Cyclic Polynomial Modules

Formalizes the first part of Section 2 of Aliabadi, Güneri, and Kalaycı,
*On the Hull and Complementarity of One Generator Quasi-Cyclic Codes and Four-Circulant Codes*
(`arXiv:2307.05449v2`):

1. **Euclidean and Hermitian hulls and Gram-matrix rank formulas (Equations (1)–(2) and (12))**:
   Euclidean hull `Submodule.euclideanHull` and hull dimension `Submodule.hullDim` from
   `PaperLib.InformationTheory.Coding.Hull`, Hermitian hull `hermitianHull σ C` and Hermitian
   hull dimension `hermitianHullDim σ C` built on `RingEquiv.galoisDual`, Guenda–Jitman–Gulliver
   Gram rank formulas `hullDim_generatedBy_eq_card_sub_rank` (Eq. (1)) and
   `hermitianHullDim_generatedBy_eq_card_sub_rank` (Eq. (2)), and the Guenda–Gulliver–Jitman–
   Thipworawimon dual-intersection rank formula `finrank_inf_euclideanDual_generatedBy_eq_sub_rank`
   (Eq. (12)).
2. **Linear complementary dual (LCD) codes, linear complementary pairs (LCP), and security
   parameter**: `IsLCP C D` (`IsCompl C D`), `isLCD_iff_isLCP_euclideanDual`, and security
   parameter `lcpSecurityParam C D = min C.hammingMinDist D.euclideanDual.hammingMinDist` collapsing
   to `C.hammingMinDist` when `D = C.euclideanDual`.
3. **Index-`\ell` quasi-cyclic (`\ell`-QC) codes and polynomial-module isomorphism `\phi`**:
   array representation on `Fin m × Fin l → F`, row cyclic shift `qcRowShiftEquiv`, `IsQCCode`,
   quotient ring `Rm F m = F[X] ⧸ Ideal.span {X ^ m - 1}`, the columnwise polynomial identification
   `qcPolyEquiv : (Fin m × Fin l → F) ≃ₗ[F] (Fin l → Rm F m)`, and the one-to-one correspondence
   between `\ell`-QC codes in `Fin m × Fin l → F` and `Rm F m`-submodules of `Fin l → Rm F m`
   (Ling–Solé Lemma 3.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05449

open Finset Polynomial Matrix TauCeti
open scoped Matrix

/-! ### 1. Euclidean hull, Hermitian hull, and Gram-matrix rank formulas (Equations (1)–(2)) -/

section HullAndGramRank

variable {F ι κ μ : Type*} [Field F] [Fintype ι] [Fintype κ] [Fintype μ]

/-- A row combination `a ᵥ* G₁` lies in the Euclidean dual of `G₂.generatedBy` if and only if
`a ᵥ* (G₁ * G₂ᵀ) = 0`. -/
theorem vecMul_mem_euclideanDual_generatedBy_right_iff
    (G₁ : Matrix κ ι F) (G₂ : Matrix μ ι F) (a : κ → F) :
    a ᵥ* G₁ ∈ G₂.generatedBy.euclideanDual ↔ a ᵥ* (G₁ * G₂ᵀ) = 0 := by
  rw [← checkedBy_eq_euclideanDual_generatedBy, mem_checkedBy_iff, ← vecMul_transpose,
    vecMul_vecMul]

/-- Encoding via `G₁.vecMulLinear` maps `LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear` onto
`G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual`. -/
theorem map_vecMulLinear_ker_mul_transpose_right (G₁ : Matrix κ ι F) (G₂ : Matrix μ ι F) :
    (LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear).map G₁.vecMulLinear =
      G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual := by
  ext x
  rw [Submodule.mem_map, Submodule.mem_inf, mem_generatedBy_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply] at ha
    exact ⟨⟨a, rfl⟩, (vecMul_mem_euclideanDual_generatedBy_right_iff G₁ G₂ a).mpr ha⟩
  · rintro ⟨⟨a, rfl⟩, hdual⟩
    refine ⟨a, ?_, rfl⟩
    rw [LinearMap.mem_ker, vecMulLinear_apply]
    exact (vecMul_mem_euclideanDual_generatedBy_right_iff G₁ G₂ a).mp hdual

/-- When `G₁` has linearly independent rows, encoding via `G₁.vecMulLinear` restricts to an
`F`-linear equivalence between `LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear` and
`G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual`. -/
def kerVecMulLinearEquivInfEuclideanDual {G₁ : Matrix κ ι F} (hli : LinearIndependent F G₁.row)
    (G₂ : Matrix μ ι F) :
    LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear ≃ₗ[F]
      ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) :=
  (Submodule.equivMapOfInjective G₁.vecMulLinear (vecMul_injective_iff.mpr hli)
    (LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear)).trans
    (LinearEquiv.ofEq _ _ (map_vecMulLinear_ker_mul_transpose_right G₁ G₂))

/-- **Dual-intersection Gram rank formula (Guenda et al. Theorem 2.1, Eq. (12))**: for
`G₁ : Matrix κ ι F` with linearly independent rows and any `G₂ : Matrix μ ι F`,
`(G₁ * G₂ᵀ).rank + Module.finrank F ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) =
Fintype.card κ`. -/
theorem rank_mul_transpose_add_finrank_inf_euclideanDual {G₁ : Matrix κ ι F}
    (hli : LinearIndependent F G₁.row) (G₂ : Matrix μ ι F) :
    (G₁ * G₂ᵀ).rank + Module.finrank F ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) =
      Fintype.card κ := by
  have hrn := (G₁ * G₂ᵀ).vecMulLinear.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrange :
      Module.finrank F (LinearMap.range (G₁ * G₂ᵀ).vecMulLinear) = (G₁ * G₂ᵀ).rank := by
    rw [← rank_transpose, Matrix.rank]
    have htr : (G₁ * G₂ᵀ)ᵀ.mulVecLin = (G₁ * G₂ᵀ).vecMulLinear := by
      ext a
      simp [← vecMul_transpose]
    rw [htr]
  have hker :
      Module.finrank F (LinearMap.ker (G₁ * G₂ᵀ).vecMulLinear) =
        Module.finrank F ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) :=
    (kerVecMulLinearEquivInfEuclideanDual hli G₂).finrank_eq
  omega

/-- Subtracted form of the dual-intersection Gram rank formula (Eq. (12)):
`Module.finrank F ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) =
Fintype.card κ - (G₁ * G₂ᵀ).rank`. -/
theorem finrank_inf_euclideanDual_generatedBy_eq_sub_rank {G₁ : Matrix κ ι F}
    (hli : LinearIndependent F G₁.row) (G₂ : Matrix μ ι F) :
    Module.finrank F ↥(G₁.generatedBy ⊓ G₂.generatedBy.euclideanDual) =
      Fintype.card κ - (G₁ * G₂ᵀ).rank := by
  have h := rank_mul_transpose_add_finrank_inf_euclideanDual hli G₂
  omega

/-- **Equation (1)**: for a generator matrix `G : Matrix κ ι F` with linearly
independent rows, `G.generatedBy.hullDim = Fintype.card κ - (G * Gᵀ).rank`. -/
theorem hullDim_generatedBy_eq_card_sub_rank {G : Matrix κ ι F}
    (hli : LinearIndependent F G.row) :
    G.generatedBy.hullDim = Fintype.card κ - (G * Gᵀ).rank := by
  have h := Matrix.rank_mul_transpose_add_hullDim_generatedBy hli
  omega

/-- **Equation (1) (`main.tex:201–203`, code-dimension form)**: for a full-row-rank generator matrix
`G` of a linear code `C`, `C.hullDim = Module.finrank F C - (G * Gᵀ).rank`. -/
theorem hullDim_eq_finrank_sub_rank_of_isGeneratorMatrix {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.hullDim = Module.finrank F C - (G * Gᵀ).rank := by
  rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG]
  have h := Matrix.rank_mul_transpose_add_hullDim_generatedBy_eq_finrank hli
  omega

/-- The **Hermitian hull** (or `σ`-Galois hull) `C ⊓ σ.galoisDual C` of a linear code `C` with
respect to a field automorphism `σ : F ≃+* F`. -/
@[expose] def hermitianHull (σ : F ≃+* F) (C : LinearCode F ι) : LinearCode F ι :=
  C ⊓ σ.galoisDual C

/-- Definitional unfolding of `hermitianHull`. -/
theorem hermitianHull_def (σ : F ≃+* F) (C : LinearCode F ι) :
    hermitianHull σ C = C ⊓ σ.galoisDual C := rfl

/-- Membership in `hermitianHull σ C`. -/
@[simp]
theorem mem_hermitianHull_iff {σ : F ≃+* F} {C : LinearCode F ι} {x : ι → F} :
    x ∈ hermitianHull σ C ↔ x ∈ C ∧ x ∈ σ.galoisDual C := Iff.rfl

/-- The **Hermitian hull dimension** `h_h(C) = dim(C ⊓ C^{\perp_h})` of a linear code `C` with
respect to `σ : F ≃+* F`. -/
@[expose] def hermitianHullDim (σ : F ≃+* F) (C : LinearCode F ι) : ℕ :=
  Module.finrank F (hermitianHull σ C)

/-- Definitional unfolding of `hermitianHullDim`. -/
theorem hermitianHullDim_def (σ : F ≃+* F) (C : LinearCode F ι) :
    hermitianHullDim σ C = Module.finrank F (hermitianHull σ C) := rfl

/-- The Hermitian hull is trivial (`⊥`) if and only if the Hermitian hull dimension is `0`. -/
theorem hermitianHull_eq_bot_iff_hermitianHullDim_eq_zero (σ : F ≃+* F) (C : LinearCode F ι) :
    hermitianHull σ C = ⊥ ↔ hermitianHullDim σ C = 0 :=
  Submodule.finrank_eq_zero.symm

/-- For an involutive automorphism `σ : F ≃+* F`, the `σ`-Galois dual of `G.generatedBy` equals the
Euclidean dual of `(G.map σ).generatedBy`. -/
theorem galoisDual_generatedBy_eq_euclideanDual_map (σ : F ≃+* F) (hσ : Function.Involutive σ)
    (G : Matrix κ ι F) :
    σ.galoisDual G.generatedBy = (G.map σ).generatedBy.euclideanDual := by
  rw [Matrix.generatedBy_def,
    RingEquiv.galoisDual_range_vecMulLinear_of_involutive σ hσ G,
    ← Matrix.checkedBy_def, checkedBy_eq_euclideanDual_generatedBy]

/-- **Equation (2)**: for an involutive automorphism `σ : F ≃+* F` and a
generator matrix `G : Matrix κ ι F` with linearly independent rows,
`hermitianHullDim σ G.generatedBy = Fintype.card κ - (G * (G.map σ)ᵀ).rank`. -/
theorem hermitianHullDim_generatedBy_eq_card_sub_rank (σ : F ≃+* F) (hσ : Function.Involutive σ)
    {G : Matrix κ ι F} (hli : LinearIndependent F G.row) :
    hermitianHullDim σ G.generatedBy = Fintype.card κ - (G * (G.map σ)ᵀ).rank := by
  rw [hermitianHullDim_def, hermitianHull_def, galoisDual_generatedBy_eq_euclideanDual_map σ hσ G,
    finrank_inf_euclideanDual_generatedBy_eq_sub_rank hli (G.map σ)]

end HullAndGramRank

/-! ### 2. Linear complementary pairs (LCP), LCD codes, and security parameter -/

section LCPAndSecurityParam

variable {F ι : Type*} [Field F]

/-- A pair `(C, D)` of linear codes in `ι → F` is a **linear complementary pair (LCP)** if
`C ⊕ D = F^ι`, i.e., `IsCompl C D` in the submodule lattice of `ι → F`. -/
def IsLCP (C D : LinearCode F ι) : Prop :=
  IsCompl C D

/-- Definitional unfolding of `IsLCP`. -/
theorem isLCP_def (C D : LinearCode F ι) :
    IsLCP C D ↔ IsCompl C D := Iff.rfl

/-- `(C, D)` is an LCP of codes if and only if `C ⊓ D = ⊥` and `C ⊔ D = ⊤`. -/
theorem isLCP_iff_inf_eq_bot_and_sup_eq_top {C D : LinearCode F ι} :
    IsLCP C D ↔ C ⊓ D = ⊥ ∧ C ⊔ D = ⊤ := by
  rw [isLCP_def, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Symmetry of `IsLCP`. -/
theorem IsLCP.symm {C D : LinearCode F ι} (h : IsLCP C D) : IsLCP D C :=
  IsCompl.symm h

variable [Fintype ι]

/-- If `(C, D)` is an LCP of codes in `ι → F`, then `dim C + dim D = |ι|`. -/
theorem IsLCP.finrank_add_finrank_eq {C D : LinearCode F ι} (h : IsLCP C D) :
    Module.finrank F C + Module.finrank F D = Fintype.card ι := by
  obtain ⟨hinf, hsup⟩ := isLCP_iff_inf_eq_bot_and_sup_eq_top.mp h
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card] at hsum
  exact hsum.symm

/-- Two codes `C, D` whose dimensions sum to `|ι|` form an LCP if and only if `C ⊓ D = ⊥`. -/
theorem isLCP_iff_inf_eq_bot_of_finrank_add_eq {C D : LinearCode F ι}
    (hdim : Module.finrank F C + Module.finrank F D = Fintype.card ι) :
    IsLCP C D ↔ C ⊓ D = ⊥ := by
  rw [isLCP_iff_inf_eq_bot_and_sup_eq_top]
  refine ⟨And.left, fun hinf ↦ ⟨hinf, ?_⟩⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq C D
  rw [hinf, finrank_bot, add_zero, hdim, ← Module.finrank_fintype_fun_eq_card F] at hsum
  exact Submodule.eq_top_of_finrank_eq hsum

/-- A linear code `C` is LCD if and only if `(C, C.euclideanDual)` is an LCP of codes. -/
theorem isLCD_iff_isLCP_euclideanDual (C : LinearCode F ι) :
    C.IsLCD ↔ IsLCP C C.euclideanDual :=
  Submodule.isLCD_iff_isCompl

/-- The **security parameter** `\min \{d(C), d(D^\perp)\}` of a pair `(C, D)` of linear codes. -/
@[expose] def lcpSecurityParam [DecidableEq F] (C D : LinearCode F ι) : ℕ :=
  min (Set.hammingMinDist (C : Set (ι → F)))
    (Set.hammingMinDist (D.euclideanDual : Set (ι → F)))

/-- Definitional unfolding of `lcpSecurityParam`. -/
theorem lcpSecurityParam_def [DecidableEq F] (C D : LinearCode F ι) :
    lcpSecurityParam C D =
      min (Set.hammingMinDist (C : Set (ι → F)))
        (Set.hammingMinDist (D.euclideanDual : Set (ι → F))) := rfl

/-- For the pair `(C, C^\perp)` associated to an LCD code `C`, the security parameter equals
`d(C)`. -/
@[simp]
theorem lcpSecurityParam_euclideanDual [DecidableEq F] (C : LinearCode F ι) :
    lcpSecurityParam C C.euclideanDual = Set.hammingMinDist (C : Set (ι → F)) := by
  rw [lcpSecurityParam_def, Submodule.euclideanDual_euclideanDual, min_self]

end LCPAndSecurityParam

/-! ### 3. Quasi-cyclic codes in `F^{m × l}` and the polynomial-module isomorphism `\phi` -/

section QuasiCyclicAndRm

/-- The quotient polynomial ring `R_m := R[X] ⧸ Ideal.span {X ^ m - 1}`. -/
abbrev Rm (R : Type*) [CommRing R] (m : ℕ) : Type _ :=
  R[X] ⧸ Ideal.span ({X ^ m - 1} : Set R[X])

/-- The canonical quotient ring homomorphism `R[X] →+* Rm R m`. -/
@[expose] def toRm {R : Type*} [CommRing R] (m : ℕ) : R[X] →+* Rm R m :=
  Ideal.Quotient.mk (Ideal.span ({X ^ m - 1} : Set R[X]))

/-- `toRm m` preserves scalar multiplication by elements of `R`. -/
@[simp]
theorem toRm_smul {R : Type*} [CommRing R] (m : ℕ) (a : R) (f : R[X]) :
    toRm m (a • f) = a • toRm m f := rfl

/-- `toRm m (C a * f) = a • toRm m f`. -/
theorem toRm_C_mul {R : Type*} [CommRing R] (m : ℕ) (a : R) (f : R[X]) :
    toRm m (C a * f) = a • toRm m f := by
  rw [← smul_eq_C_mul, toRm_smul]

/-- Two polynomials have the same image under `toRm m` if and only if `X ^ m - 1` divides their
difference. -/
theorem toRm_eq_iff_dvd_sub {R : Type*} [CommRing R] {m : ℕ} {f g : R[X]} :
    toRm m f = toRm m g ↔ (X ^ m - 1 : R[X]) ∣ f - g := by
  rw [toRm, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- A polynomial maps to `0` in `Rm R m` if and only if `X ^ m - 1` divides it. -/
@[simp]
theorem toRm_eq_zero_iff_dvd {R : Type*} [CommRing R] {m : ℕ} {f : R[X]} :
    toRm m f = 0 ↔ (X ^ m - 1 : R[X]) ∣ f := by
  rw [← map_zero (toRm m), toRm_eq_iff_dvd_sub, sub_zero]

/-- In `Rm R m`, `toRm m (X ^ m) = 1`. -/
@[simp]
theorem toRm_X_pow_self {R : Type*} [CommRing R] (m : ℕ) :
    toRm m (X ^ m : R[X]) = 1 := by
  rw [← map_one (toRm m), toRm_eq_iff_dvd_sub]

/-- In `Rm R m`, `toRm m (X ^ k) = toRm m (X ^ (k % m))`. -/
theorem toRm_X_pow_mod {R : Type*} [CommRing R] {m : ℕ} (k : ℕ) :
    toRm m (X ^ k : R[X]) = toRm m (X ^ (k % m) : R[X]) := by
  conv_lhs => rw [← Nat.mod_add_div k m]
  rw [pow_add, pow_mul, map_mul, map_pow (toRm m) (X ^ m : R[X]), toRm_X_pow_self, one_pow,
    mul_one]

/-- The row cyclic-shift permutation on `Fin m × Fin l` shifting the row coordinate `i : Fin m` by
`TauCeti.cyclicShiftPerm m` across all columns `j : Fin l`. -/
@[expose] def qcRowShiftPerm (m l : ℕ) : Equiv.Perm (Fin m × Fin l) :=
  (TauCeti.cyclicShiftPerm m).prodCongr (Equiv.refl (Fin l))

/-- The row cyclic-shift linear equivalence on the array space `Fin m × Fin l → R`. -/
@[expose] def qcRowShiftEquiv (R : Type*) [Semiring R] (m l : ℕ) :
    (Fin m × Fin l → R) ≃ₗ[R] (Fin m × Fin l → R) :=
  LinearEquiv.funCongrLeft R R (qcRowShiftPerm m l).symm

/-- Coordinate evaluation of `qcRowShiftEquiv`. -/
@[simp]
theorem qcRowShiftEquiv_apply {R : Type*} [Semiring R] (m l : ℕ)
    (c : Fin m × Fin l → R) (p : Fin m × Fin l) :
    qcRowShiftEquiv R m l c p = c ((TauCeti.cyclicShiftPerm m).symm p.1, p.2) := rfl

/-- The row cyclic shift on column `j : Fin l` coincides with `TauCeti.cyclicShift R m`. -/
theorem qcRowShiftEquiv_col {R : Type*} [Semiring R] (m l : ℕ)
    (c : Fin m × Fin l → R) (j : Fin l) :
    (fun i : Fin m ↦ qcRowShiftEquiv R m l c (i, j)) =
      TauCeti.cyclicShift R m (fun i : Fin m ↦ c (i, j)) := rfl

/-- A linear code `C : LinearCode R (Fin m × Fin l)` in the `m × l` array space is an
**`l`-quasi-cyclic (`l`-QC) code** of co-index `m` if it is closed under `qcRowShiftEquiv R m l`. -/
def IsQCCode {R : Type*} [Semiring R] {m l : ℕ} (C : LinearCode R (Fin m × Fin l)) : Prop :=
  ∀ c ∈ C, qcRowShiftEquiv R m l c ∈ C

/-- Unfolding `IsQCCode`. -/
@[simp]
theorem isQCCode_iff {R : Type*} [Semiring R] {m l : ℕ} {C : LinearCode R (Fin m × Fin l)} :
    IsQCCode C ↔ ∀ c ∈ C, qcRowShiftEquiv R m l c ∈ C := Iff.rfl

/-- The row cyclic shift preserves the Euclidean dot product on `Fin m × Fin l → R`. -/
@[simp]
theorem dotProduct_qcRowShiftEquiv {R : Type*} [CommSemiring R] {m l : ℕ}
    (u v : Fin m × Fin l → R) :
    qcRowShiftEquiv R m l u ⬝ᵥ qcRowShiftEquiv R m l v = u ⬝ᵥ v :=
  Equiv.sum_comp (qcRowShiftPerm m l).symm (fun p ↦ u p * v p)

private lemma qcRowShiftPerm_pow_apply (m l k : ℕ) (p : Fin m × Fin l) :
    ((qcRowShiftPerm m l) ^ k) p = (((TauCeti.cyclicShiftPerm m) ^ k) p.1, p.2) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- The `m`-th power of `qcRowShiftPerm m l` is the identity permutation. -/
@[simp]
theorem qcRowShiftPerm_pow_self (m l : ℕ) : (qcRowShiftPerm m l) ^ m = 1 := by
  ext ⟨i, j⟩
  · rw [qcRowShiftPerm_pow_apply, TauCeti.cyclicShiftPerm_pow_self, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply]
  · rw [qcRowShiftPerm_pow_apply, Equiv.Perm.one_apply]

/-- The `m`-th power of `qcRowShiftEquiv R m l` is the identity equivalence. -/
@[simp]
theorem qcRowShiftEquiv_pow_self (R : Type*) [Semiring R] (m l : ℕ) :
    (qcRowShiftEquiv R m l) ^ m = 1 := by
  have hpow : ∀ (k : ℕ) (c : Fin m × Fin l → R) (p : Fin m × Fin l),
      (((qcRowShiftEquiv R m l) ^ k) c) p = c (((qcRowShiftPerm m l) ^ k).symm p) := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro c p
      rw [pow_succ', mul_apply_eq_comp, qcRowShiftEquiv_apply, ih]
      rfl
  ext c p
  rw [hpow m c p, qcRowShiftPerm_pow_self]
  rfl

/-- The Euclidean dual of an `l`-QC code is an `l`-QC code. -/
theorem IsQCCode.euclideanDual {R : Type*} [CommSemiring R] {m l : ℕ}
    {C : LinearCode R (Fin m × Fin l)} (hC : IsQCCode C) :
    IsQCCode C.euclideanDual := by
  have hpow : ∀ {k : ℕ} {c : Fin m × Fin l → R}, c ∈ C →
      (((qcRowShiftEquiv R m l) ^ k) c) ∈ C := by
    intro k c hc
    induction k with
    | zero => simpa using hc
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hC _ ih
  intro y hy
  rw [Submodule.mem_euclideanDual] at hy ⊢
  intro x hx
  cases m with
  | zero =>
    rw [Subsingleton.elim x 0, zero_dotProduct]
  | succ m' =>
    have hx' : (((qcRowShiftEquiv R (m' + 1) l) ^ m') x) ∈ C := hpow hx
    have hshift :
        qcRowShiftEquiv R (m' + 1) l (((qcRowShiftEquiv R (m' + 1) l) ^ m') x) = x := by
      rw [← mul_apply_eq_comp, ← pow_succ', qcRowShiftEquiv_pow_self]
      rfl
    rw [← hshift, dotProduct_qcRowShiftEquiv]
    exact hy _ hx'

/-- The polynomial-module identification map
`\phi : (Fin m × Fin l → R) ≃ₗ[R] (Fin l → Rm R m)` sending an `m × l` array `c` to the `l`-tuple
of column polynomials `(c_0(x), …, c_{l-1}(x))` in `Rm R m^l` (Section 2, p. 2). -/
@[expose] def qcPolyEquiv (R : Type*) [CommRing R] (m l : ℕ) [NeZero m] :
    (Fin m × Fin l → R) ≃ₗ[R] (Fin l → Rm R m) where
  toFun c j := TauCeti.cyclicQuotLinearEquiv R m (fun i : Fin m ↦ c (i, j))
  invFun p ij := (TauCeti.cyclicQuotLinearEquiv R m).symm (p ij.2) ij.1
  left_inv c := by
    ext ⟨i, j⟩
    exact congrFun ((TauCeti.cyclicQuotLinearEquiv R m).symm_apply_apply (fun i' ↦ c (i', j))) i
  right_inv p := by
    ext j
    exact (TauCeti.cyclicQuotLinearEquiv R m).apply_symm_apply (p j)
  map_add' c₁ c₂ := funext fun j ↦ map_add (TauCeti.cyclicQuotLinearEquiv R m) _ _
  map_smul' a c := funext fun j ↦ map_smul (TauCeti.cyclicQuotLinearEquiv R m) a _

/-- Column evaluation of `qcPolyEquiv`. -/
@[simp]
theorem qcPolyEquiv_apply {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (c : Fin m × Fin l → R) (j : Fin l) :
    qcPolyEquiv R m l c j =
      toRm m (TauCeti.codewordToPoly (fun i : Fin m ↦ c (i, j))) := rfl

/-- Coordinate evaluation of `(qcPolyEquiv R m l).symm` on a tuple of polynomials lifted via
`toRm m`. -/
@[simp]
theorem qcPolyEquiv_symm_apply_toRm {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (f : Fin l → R[X]) (p : Fin m × Fin l) :
    (qcPolyEquiv R m l).symm (fun j ↦ toRm m (f j)) p =
      TauCeti.polyToCodeword m ((f p.2) %ₘ (X ^ m - 1)) p.1 := rfl

/-- `qcPolyEquiv` intertwines the row cyclic shift `qcRowShiftEquiv` with scalar multiplication by
`toRm m (X : R[X])` in `Fin l → Rm R m`. -/
theorem qcPolyEquiv_qcRowShiftEquiv {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (c : Fin m × Fin l → R) :
    qcPolyEquiv R m l (qcRowShiftEquiv R m l c) =
      (toRm m (X : R[X])) • qcPolyEquiv R m l c := by
  ext j
  exact TauCeti.cyclicQuotLinearEquiv_cyclicShift (fun i : Fin m ↦ c (i, j))

/-- Inverse form: scalar multiplication by `toRm m (X : R[X])` in `Fin l → Rm R m` corresponds under
`(qcPolyEquiv R m l).symm` to `qcRowShiftEquiv R m l`. -/
theorem qcPolyEquiv_symm_smul_X {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (w : Fin l → Rm R m) :
    (qcPolyEquiv R m l).symm ((toRm m (X : R[X])) • w) =
      qcRowShiftEquiv R m l ((qcPolyEquiv R m l).symm w) := by
  apply (qcPolyEquiv R m l).injective
  rw [LinearEquiv.apply_symm_apply, qcPolyEquiv_qcRowShiftEquiv, LinearEquiv.apply_symm_apply]

/-- Iterated form: scalar multiplication by `toRm m (X ^ k)` in `Fin l → Rm R m` corresponds under
`(qcPolyEquiv R m l).symm` to `((qcRowShiftEquiv R m l) ^ k)`. -/
theorem qcPolyEquiv_symm_smul_X_pow {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (k : ℕ) (w : Fin l → Rm R m) :
    (qcPolyEquiv R m l).symm ((toRm m (X ^ k : R[X])) • w) =
      ((qcRowShiftEquiv R m l) ^ k) ((qcPolyEquiv R m l).symm w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, mul_smul, qcPolyEquiv_symm_smul_X, ih, pow_succ',
      mul_apply_eq_comp]

/-- **Ling–Solé Correspondence (Lemma 3.1 of [AQC], Section 2, p. 2)**: the image under
`(qcPolyEquiv R m l).symm` of any `Rm R m`-submodule `M` of `Fin l → Rm R m` is an `l`-QC linear
code in `Fin m × Fin l → R`. -/
theorem isQCCode_map_qcPolyEquiv_symm {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    (M : Submodule (Rm R m) (Fin l → Rm R m)) :
    IsQCCode ((M.restrictScalars R).map (qcPolyEquiv R m l).symm.toLinearMap) := by
  rintro _ ⟨w, hw, rfl⟩
  refine ⟨(toRm m (X : R[X])) • w, M.smul_mem (toRm m (X : R[X])) hw, ?_⟩
  exact qcPolyEquiv_symm_smul_X w

/-- **Ling–Solé Correspondence (conversely)**: an `R`-submodule `C ≤ Fin m × Fin l → R` is an
`l`-QC code if and only if its image under `qcPolyEquiv R m l` is closed under scalar multiplication
by every element of `Rm R m`. -/
theorem isQCCode_iff_forall_toRm_smul_mem {R : Type*} [CommRing R] {m l : ℕ} [NeZero m]
    {C : LinearCode R (Fin m × Fin l)} :
    IsQCCode C ↔
      ∀ r : Rm R m, ∀ c ∈ C, (qcPolyEquiv R m l).symm (r • qcPolyEquiv R m l c) ∈ C := by
  constructor
  · intro hQC r c hc
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    change (qcPolyEquiv R m l).symm ((toRm m f) • qcPolyEquiv R m l c) ∈ C
    induction f using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, add_smul, map_add]
      exact C.add_mem hp hq
    | monomial k a =>
      have hsmul :
          (toRm m (Polynomial.monomial k a) : Rm R m) • qcPolyEquiv R m l c =
            a • ((toRm m (X ^ k : R[X])) • qcPolyEquiv R m l c) := by
        ext j
        change toRm m (Polynomial.monomial k a) * qcPolyEquiv R m l c j =
          a • (toRm m (X ^ k : R[X]) * qcPolyEquiv R m l c j)
        rw [← C_mul_X_pow_eq_monomial, toRm_C_mul, smul_mul_assoc]
      rw [hsmul, LinearEquiv.map_smul, qcPolyEquiv_symm_smul_X_pow,
        LinearEquiv.symm_apply_apply]
      refine C.smul_mem a ?_
      clear a hsmul
      induction k with
      | zero => simpa using hc
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hQC _ ih
  · intro h c hc
    have hX := h (toRm m (X : R[X])) c hc
    rwa [qcPolyEquiv_symm_smul_X, LinearEquiv.symm_apply_apply] at hX

end QuasiCyclicAndRm

end Papers.arxiv_2307_05449
