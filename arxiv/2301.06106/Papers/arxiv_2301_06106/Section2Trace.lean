module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Submodule.EndomorphismOrder.InvariantFactors
public import PaperLib.LinearAlgebra.Matrix.RationalCanonicalForm
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2301_06106.Defs

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.End.FiniteOrder

/-!
# Trace Obstructions, Companion Base Cases, and Counterexamples

Formalizes the trace-based necessary conditions, companion-matrix sufficient conditions in
extension fields, invariant-factor and elementary-divisor corollaries, and counterexamples from
Section 2 of `arXiv:2301.06106`. All proofs use only standard Lean axioms.

## Source correspondence

* Section 2, Remark 2.2 (`\label{trace}`, `main.tex:111-121`): `trace_eq_zero_of_isNilpotent`,
  `trace_eq_of_isNilpotent_sub`, `minpoly_dvd_X_pow_sub_one`,
  `eigenvalue_pow_eq_one_of_pow_eq_one`, `isSemisimple_of_pow_eq_one_separable`,
  `isDiagonalizable_of_pow_eq_one_separable_splits`, `trace_isAlgebraic_primeSubfield_of_decomp`,
  `not_decomp_of_not_isAlgebraic_trace`, `transcendental_invertible_not_decomp_witness`.
* Section 2, Proposition 2.3 (`\label{basecasetorsion}`, `main.tex:129-162`):
  `companion_decomp_two_of_trace_eq_sum_distinct_rootsOfUnity`,
  `companion_decomp_two_of_trace_in_one_neg_one_zero`.
* Section 2, Corollary 2.4 (`main.tex:166-170`):
  `decomp_two_of_invariantFactors_trace_eq_sum_distinct_rootsOfUnity`,
  `decomp_two_of_elementaryDivisors_trace_eq_sum_distinct_rootsOfUnity`.
* Section 2, Remark 2.5 (`\label{counterexamplenxn}`, `main.tex:174-184`):
  `scalar_not_decomp_two_of_not_isOfFinOrder`, `half_eye_fin_two_counterexample`.
* Section 2, Remark 2.6 (`main.tex:186-203`):
  `companion_not_decomp_two_of_trace_eq_nsmul_rootOfUnity`,
  `companion_X_sub_one_cube_not_decomp_two`.

## Formalization Notes

None.
-/

public section

namespace Matrix

open Polynomial

/-- Dot-notation alias for `PaperLib.Matrix.invariantFactors`. -/
noncomputable abbrev invariantFactors {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) : List K[X] :=
  PaperLib.Matrix.invariantFactors A

/-- A square matrix over a field is diagonalizable if it is similar to a diagonal matrix. -/
@[expose]
def IsDiagonalizable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) : Prop :=
  ∃ (P : (Matrix n n K)ˣ) (d : n → K), (↑P⁻¹ : Matrix n n K) * A * P.val = Matrix.diagonal d

/-- Definitional characterization of `Matrix.IsDiagonalizable`. -/
theorem isDiagonalizable_iff {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix n n K) :
    A.IsDiagonalizable ↔
      ∃ (P : (Matrix n n K)ˣ) (d : n → K), (↑P⁻¹ : Matrix n n K) * A * P.val = Matrix.diagonal d :=
  Iff.rfl

/-- A matrix is diagonalizable iff the eigenspaces of `A.mulVecLin` span the full space. -/
theorem isDiagonalizable_iff_iSup_eigenspace_eq_top {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] {A : Matrix n n K} :
    A.IsDiagonalizable ↔ ⨆ μ : K, Module.End.eigenspace A.mulVecLin μ = ⊤ := by
  constructor
  · rintro ⟨P, d, hPd⟩
    have hAP : A * P.val = P.val * Matrix.diagonal d := by
      calc A * P.val = P.val * ((↑P⁻¹ : Matrix n n K) * A * P.val) := by simp [mul_assoc]
        _ = P.val * Matrix.diagonal d := by rw [hPd]
    rw [eq_top_iff]
    intro v _
    have hcol : ∀ j : n,
        P.val *ᵥ Pi.single j (1 : K) ∈ ⨆ μ : K, Module.End.eigenspace A.mulVecLin μ := by
      intro j
      refine Submodule.mem_iSup_of_mem (d j) ?_
      rw [Module.End.mem_eigenspace_iff]
      change A *ᵥ (P.val *ᵥ Pi.single j 1) = d j • (P.val *ᵥ Pi.single j 1)
      rw [Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec,
        show Matrix.diagonal d *ᵥ Pi.single j (1 : K) = d j • Pi.single j 1 from funext fun i ↦ by
          by_cases hij : i = j <;> simp [hij, Matrix.mulVec_diagonal],
        Matrix.mulVec_smul]
    have hv : v = ∑ j : n, ((↑P⁻¹ : Matrix n n K) *ᵥ v) j • (P.val *ᵥ Pi.single j (1 : K)) := by
      have hw : (↑P⁻¹ : Matrix n n K) *ᵥ v =
          ∑ j : n, ((↑P⁻¹ : Matrix n n K) *ᵥ v) j • Pi.single j (1 : K) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      calc v = (P.val * (↑P⁻¹ : Matrix n n K)) *ᵥ v := by simp
        _ = P.val *ᵥ ((↑P⁻¹ : Matrix n n K) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = P.val *ᵥ ∑ j : n, ((↑P⁻¹ : Matrix n n K) *ᵥ v) j • Pi.single j (1 : K) := by
          conv_lhs => rw [hw]
        _ = ∑ j : n, ((↑P⁻¹ : Matrix n n K) *ᵥ v) j • (P.val *ᵥ Pi.single j (1 : K)) := by
          simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hcol j)
  · intro htop
    classical
    let S : Set (n → K) := {v | ∃ μ : K, v ∈ Module.End.eigenspace A.mulVecLin μ}
    have hspanS : Submodule.span K S = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact iSup_le fun μ v hv ↦ Submodule.subset_span ⟨μ, hv⟩
    obtain ⟨t, htS, htspan, htli⟩ := exists_linearIndependent K S
    let b₀ : Module.Basis t K (n → K) := Module.Basis.mk htli (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, htspan, hspanS])
    let e : n ≃ t := (Pi.basisFun K n).indexEquiv b₀
    let b : Module.Basis n K (n → K) := b₀.reindex e.symm
    have hbeig : ∀ j : n, ∃ μ : K, b j ∈ Module.End.eigenspace A.mulVecLin μ := fun j ↦ by
      have hmem : b j ∈ t := by
        simp [b, b₀]
      exact htS hmem
    let d : n → K := fun j ↦ Classical.choose (hbeig j)
    have hd : ∀ j : n, A *ᵥ b j = d j • b j := fun j ↦
      Module.End.mem_eigenspace_iff.mp (Classical.choose_spec (hbeig j))
    let Pmat : Matrix n n K := (Pi.basisFun K n).toMatrix b
    let Pinv : Matrix n n K := b.toMatrix (Pi.basisFun K n)
    have hmul1 : Pmat * Pinv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun K n) b
    have hmul2 : Pinv * Pmat = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (Pi.basisFun K n)
    refine ⟨⟨Pmat, Pinv, hmul1, hmul2⟩, d, ?_⟩
    have hAP : A * Pmat = Pmat * Matrix.diagonal d := by
      ext i j
      have hcol : Pmat *ᵥ Pi.single j (1 : K) = b j := by
        ext k
        simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply, Module.Basis.toMatrix_apply]
      have h1 : (A * Pmat) i j = (A *ᵥ b j) i := by
        rw [← hcol, Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have h2 : (Pmat * Matrix.diagonal d) i j = d j * b j i := by
        rw [Matrix.mul_diagonal, mul_comm]
        simp [Pmat, Module.Basis.toMatrix_apply]
      rw [h1, hd j, Pi.smul_apply, smul_eq_mul, h2]
    calc Pinv * A * Pmat = Pinv * (A * Pmat) := by rw [mul_assoc]
      _ = Pinv * (Pmat * Matrix.diagonal d) := by rw [hAP]
      _ = (Pinv * Pmat) * Matrix.diagonal d := by rw [mul_assoc]
      _ = Matrix.diagonal d := by rw [hmul2, one_mul]

/-- Over an algebraically closed field, a matrix is diagonalizable iff `A.mulVecLin` is
semisimple. -/
theorem isDiagonalizable_iff_isSemisimple {n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [IsAlgClosed K] {A : Matrix n n K} :
    A.IsDiagonalizable ↔ Module.End.IsSemisimple A.mulVecLin := by
  rw [isDiagonalizable_iff_iSup_eigenspace_eq_top]
  exact ⟨TauCeti.isSemisimple_of_iSup_eigenspace_eq_top,
    Module.End.IsSemisimple.iSup_eigenspace_eq_top⟩

end Matrix

namespace Papers.arxiv_2301_06106

universe u v

open PaperLib Polynomial
open scoped Matrix

/-! ### Trace, minimal polynomial, semisimplicity, and algebraicity over the prime subfield -/

section TraceAndSemisimplicity

private lemma mulVecLin_pow {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (k : ℕ) : (A ^ k).mulVecLin = A.mulVecLin ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]; rfl

private lemma trace_mulVecLin {n R : Type*} [Fintype n] [CommRing R] (A : Matrix n n R) :
    LinearMap.trace R (n → R) A.mulVecLin = A.trace := by
  classical exact Matrix.trace_toLin'_eq A

private lemma trace_map_eq {n R S : Type*} [Fintype n] [Semiring R] [Semiring S] (φ : R →+* S)
    (A : Matrix n n R) : (A.map φ).trace = φ A.trace := by
  simp [Matrix.trace, map_sum]

/-- Every nilpotent matrix over a field has trace zero. -/
theorem trace_eq_zero_of_isNilpotent {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {N : Matrix n n F} (hN : IsNilpotent N) : N.trace = 0 := by
  obtain ⟨k, hk⟩ := hN
  let K := AlgebraicClosure F
  let f : Module.End K (n → K) := (N.map (algebraMap F K)).mulVecLin
  have hfk : f ^ k = 0 := by
    rw [← mulVecLin_pow, ← Matrix.map_pow, hk, Matrix.map_zero (algebraMap F K) (map_zero _),
      Matrix.mulVecLin_zero]
  have hroots : ∀ μ ∈ f.charpoly.roots, μ = 0 := fun μ hμ ↦ by
    obtain ⟨x, hx⟩ := ((f.hasEigenvalue_iff_isRoot_charpoly μ).mpr
      (Polynomial.isRoot_of_mem_roots hμ)).exists_hasEigenvector
    have hpow := hx.pow_apply k
    rw [hfk, LinearMap.zero_apply] at hpow
    exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right hx.2)
  have hzero : algebraMap F K N.trace = 0 := by
    rw [← trace_map_eq, ← trace_mulVecLin,
      Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    exact Multiset.sum_eq_zero hroots
  exact (algebraMap F K).injective (hzero.trans (map_zero _).symm)

/-- If `A = T + N` with `N` nilpotent over a field, then `A.trace = T.trace`. -/
theorem trace_eq_of_isNilpotent_sub {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {A T N : Matrix n n F} (hA : A = T + N) (hN : IsNilpotent N) : A.trace = T.trace := by
  rw [hA, Matrix.trace_add, trace_eq_zero_of_isNilpotent hN, add_zero]

/-- If `T ^ s = 1`, then the minimal polynomial of `T` divides `X ^ s - 1`. -/
theorem minpoly_dvd_X_pow_sub_one {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {T : Matrix n n F} {s : ℕ} (hT : T ^ s = 1) : minpoly F T ∣ X ^ s - 1 :=
  minpoly.dvd F T (by simp [hT])

/-- Every eigenvalue of a matrix `T` satisfying `T ^ s = 1` over any field extension `K / F` is an
`s`-th root of unity. -/
theorem eigenvalue_pow_eq_one_of_pow_eq_one {n F K : Type*} [Fintype n] [DecidableEq n]
    [Field F] [Field K] [Algebra F K] {T : Matrix n n F} {s : ℕ} (hT : T ^ s = 1)
    {μ : K} (hμ : Module.End.HasEigenvalue (T.map (algebraMap F K)).mulVecLin μ) :
    μ ^ s = 1 := by
  have hpow : (T.map (algebraMap F K)).mulVecLin ^ s = 1 := by
    rw [← mulVecLin_pow, ← Matrix.map_pow, hT,
      Matrix.map_one (algebraMap F K) (map_zero _) (map_one _), Matrix.mulVecLin_one]; rfl
  exact Module.End.pow_eq_one_of_hasEigenvalue hpow hμ

/-- If `T ^ s = 1` and `X ^ s - 1` is separable over `F`, then `T.mulVecLin` is semisimple. -/
theorem isSemisimple_of_pow_eq_one_separable {n F : Type*} [Fintype n] [DecidableEq n]
    [Field F] {T : Matrix n n F} {s : ℕ} (hT : T ^ s = 1)
    (hsep : (X ^ s - 1 : F[X]).Separable) : Module.End.IsSemisimple T.mulVecLin := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ s - 1) hsep.squarefree ?_
  rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← mulVecLin_pow, hT, Matrix.mulVecLin_one]
  exact sub_self 1

private lemma iSup_eigenspace_eq_top_of_prod_X_sub_C {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (f : Module.End K V) (S : Finset K)
    (hkill : Polynomial.aeval f (∏ μ ∈ S, (X - C μ)) = 0) :
    (⨆ μ : K, f.eigenspace μ) = ⊤ := by
  classical
  suffices ∀ (T : Finset K) (v : V),
      Polynomial.aeval f (∏ μ ∈ T, (X - C μ)) v = 0 → v ∈ ⨆ μ ∈ T, f.eigenspace μ from
    eq_top_iff.mpr fun v _ ↦ (iSup₂_le fun μ _ ↦ le_iSup f.eigenspace μ)
      (this S v (by rw [hkill]; rfl))
  intro T
  induction T using Finset.induction_on with
  | empty => intro v hv; simp only [Finset.prod_empty, map_one, one_apply_eq_self] at hv; simp [hv]
  | insert a T ha ih =>
    intro v hv
    rw [Finset.prod_insert ha, map_mul, _root_.mul_apply_eq_comp] at hv
    obtain ⟨u, w, huw⟩ := IsCoprime.prod_right (x := X - C a) fun b hb ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ ha (h ▸ hb)))
    set v₁ : V := Polynomial.aeval f (u * (X - C a)) v
    set v₂ : V := Polynomial.aeval f (w * ∏ μ ∈ T, (X - C μ)) v
    have hsum : v₁ + v₂ = v := by
      simpa [v₁, v₂, map_add, map_one] using
        LinearMap.congr_fun (congrArg (Polynomial.aeval f) huw) v
    have hv₁ : v₁ ∈ ⨆ μ ∈ T, f.eigenspace μ := ih v₁ <| by
      change (Polynomial.aeval f (∏ μ ∈ T, (X - C μ)) * Polynomial.aeval f (u * (X - C a))) v = 0
      rw [← map_mul, show (∏ μ ∈ T, (X - C μ)) * (u * (X - C a)) =
          u * ((X - C a) * ∏ μ ∈ T, (X - C μ)) by ring,
        map_mul, _root_.mul_apply_eq_comp, map_mul, _root_.mul_apply_eq_comp, hv, map_zero]
    have hv₂ : v₂ ∈ f.eigenspace a := by
      rw [Module.End.mem_eigenspace_iff]
      have hkill₂ : Polynomial.aeval f (X - C a) v₂ = 0 := by
        change (Polynomial.aeval f (X - C a) * Polynomial.aeval f (w * ∏ μ ∈ T, (X - C μ))) v = 0
        rw [← map_mul, show (X - C a) * (w * ∏ μ ∈ T, (X - C μ)) =
            w * ((X - C a) * ∏ μ ∈ T, (X - C μ)) by ring,
          map_mul, _root_.mul_apply_eq_comp, map_mul, _root_.mul_apply_eq_comp, hv, map_zero]
      exact sub_eq_zero.mp (by simpa [map_sub, Algebra.smul_def] using hkill₂)
    rw [← hsum, Finset.iSup_insert]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hv₁) (Submodule.mem_sup_left hv₂)

/-- If `T ^ s = 1`, `X ^ s - 1` is separable over `F`, and `X ^ s - 1` splits over an extension
`K / F`, then `T.map (algebraMap F K)` is diagonalizable over `K`. -/
theorem isDiagonalizable_of_pow_eq_one_separable_splits {n F K : Type*} [Fintype n]
    [DecidableEq n] [Field F] [Field K] [Algebra F K] {T : Matrix n n F} {s : ℕ} (hT : T ^ s = 1)
    (hsep : (X ^ s - 1 : F[X]).Separable)
    (hsplits : ((X ^ s - 1 : F[X]).map (algebraMap F K)).Splits) :
    (T.map (algebraMap F K)).IsDiagonalizable := by
  classical
  rw [Matrix.isDiagonalizable_iff_iSup_eigenspace_eq_top]
  set q : K[X] := (X ^ s - 1 : F[X]).map (algebraMap F K)
  have hq_sep : q.Separable := hsep.map
  have hq_prod : q = C q.leadingCoeff * ∏ μ ∈ q.roots.toFinset, (X - C μ) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hq_sep).dedup]
    exact hsplits.eq_prod_roots
  have hq_kill : Polynomial.aeval (T.map (algebraMap F K)).mulVecLin q = 0 := by
    have hpow : (T.map (algebraMap F K)).mulVecLin ^ s = 1 := by
      rw [← mulVecLin_pow, ← Matrix.map_pow, hT,
        Matrix.map_one (algebraMap F K) (map_zero _) (map_one _), Matrix.mulVecLin_one]; rfl
    rw [show q = X ^ s - 1 by simp [q], map_sub, map_pow, Polynomial.aeval_X, map_one, hpow,
      sub_self]
  rw [hq_prod, map_mul, Polynomial.aeval_C] at hq_kill
  have hprod :
      Polynomial.aeval (T.map (algebraMap F K)).mulVecLin
        (∏ μ ∈ q.roots.toFinset, (X - C μ)) = 0 :=
    (smul_eq_zero.mp (by simpa [Algebra.smul_def] using hq_kill)).resolve_left
      (Polynomial.leadingCoeff_ne_zero.mpr hq_sep.ne_zero)
  exact iSup_eigenspace_eq_top_of_prod_X_sub_C _ _ hprod

/-- Every matrix over a field that decomposes as `T + N` with `T` torsion and `N ^ k = 0` has trace
algebraic over the prime subfield `(⊥ : Subfield F)`. -/
theorem trace_isAlgebraic_primeSubfield_of_decomp {n F : Type*} [Fintype n] [DecidableEq n]
    [Field F] {A : Matrix n n F} {k : ℕ} (hA : IsTorsionNilpotentDecomp A k) :
    IsAlgebraic (⊥ : Subfield F) A.trace := by
  obtain ⟨T, N, hT, hNk, rfl⟩ := hA
  rw [trace_eq_of_isNilpotent_sub rfl ⟨k, hNk⟩]
  obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
  have hlin_pow : T.mulVecLin ^ s = 1 := by
    rw [← mulVecLin_pow, hs_pow, Matrix.mulVecLin_one]; rfl
  obtain ⟨p, hp_monic, hp_eval⟩ : IsIntegral ℤ T.trace := by
    rw [← trace_mulVecLin]; exact Module.End.isIntegral_trace_of_pow_eq_one hs_pos.ne' hlin_pow
  let φ : ℤ →+* (⊥ : Subfield F) := Int.castRingHom (⊥ : Subfield F)
  refine ⟨p.map φ, (hp_monic.map φ).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap (⊥ : Subfield F) F).comp φ = Int.castRingHom F from RingHom.ext_int _ _]
  simpa [Polynomial.aeval_def] using hp_eval

/-- A matrix whose trace is transcendental over the prime subfield admits no decomposition as a sum
of a torsion matrix and a nilpotent matrix. -/
theorem not_decomp_of_not_isAlgebraic_trace {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    {A : Matrix n n F} (hA : ¬ IsAlgebraic (⊥ : Subfield F) A.trace) (k : ℕ) :
    ¬ IsTorsionNilpotentDecomp A k :=
  fun h ↦ hA (trace_isAlgebraic_primeSubfield_of_decomp h)

/-- Concrete full-rank invertible witness over `RatFunc ℚ`: the matrix with trace `RatFunc.X` and
determinant `-1` is invertible yet admits no torsion plus nilpotent decomposition for any `k`. -/
theorem transcendental_invertible_not_decomp_witness :
    let A : Matrix (Fin 2) (Fin 2) (RatFunc ℚ) := Matrix.of ![![RatFunc.X, 1], ![1, 0]]
    IsUnit A ∧ A.rank = 2 ∧ ∀ k : ℕ, ¬ IsTorsionNilpotentDecomp A k := by
  intro A
  have hunit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, show A.det = -1 by simp [A, Matrix.det_fin_two]]
    exact isUnit_one.neg
  have hrank : A.rank = 2 := by
    obtain ⟨U, hU⟩ := hunit
    have hsurj : Function.Surjective A.mulVecLin := fun y ↦
      ⟨U.inv *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hU, U.val_inv,
        Matrix.one_mulVec]⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hnotalg : ¬ IsAlgebraic (⊥ : Subfield (RatFunc ℚ)) A.trace := by
    rw [show A.trace = RatFunc.X by simp [A, Matrix.trace, Fin.sum_univ_two]]
    rintro ⟨p, hp_ne, hp_eval⟩
    have hsurj : Function.Surjective (algebraMap ℚ (⊥ : Subfield (RatFunc ℚ))) := fun x ↦ by
      obtain ⟨q, hq⟩ :=
        (bot_le : (⊥ : Subfield (RatFunc ℚ)) ≤ (algebraMap ℚ (RatFunc ℚ)).fieldRange) x.2
      exact ⟨q, Subtype.ext hq⟩
    let e : (⊥ : Subfield (RatFunc ℚ)) ≃+* ℚ :=
      (RingEquiv.ofBijective (algebraMap ℚ (⊥ : Subfield (RatFunc ℚ)))
        ⟨(algebraMap ℚ _).injective, hsurj⟩).symm
    have hq_ne : p.map e.toRingHom ≠ 0 := fun h0 ↦ hp_ne <| by
      ext i
      have hi : e (p.coeff i) = 0 := by simpa [Polynomial.coeff_map] using congrArg (·.coeff i) h0
      rw [Polynomial.coeff_zero]
      exact congrArg Subtype.val (e.injective (hi.trans (map_zero e).symm))
    have hq_eval : Polynomial.aeval (RatFunc.X : RatFunc ℚ) (p.map e.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        show (algebraMap ℚ (RatFunc ℚ)).comp e.toRingHom =
          algebraMap (⊥ : Subfield (RatFunc ℚ)) _ from
            RingHom.ext fun x ↦ congrArg Subtype.val (e.symm_apply_apply x)]
      simpa [Polynomial.aeval_def] using hp_eval
    have haeval_eq : ∀ q : ℚ[X],
        Polynomial.aeval (RatFunc.X : RatFunc ℚ) q = algebraMap ℚ[X] (RatFunc ℚ) q := fun q ↦ by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp [map_add, hf, hg]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        simp
    rw [haeval_eq] at hq_eval
    exact hq_ne ((IsFractionRing.injective ℚ[X] (RatFunc ℚ)) (hq_eval.trans (map_zero _).symm))
  exact ⟨hunit, hrank, fun k ↦ not_decomp_of_not_isAlgebraic_trace hnotalg k⟩

end TraceAndSemisimplicity

/-! ### Companion matrix decompositions and field-extension base cases -/

section CompanionBaseCase

private lemma companion_sub_companion_sq_eq_zero {R : Type*} [Ring R] {d : ℕ} {f g : R[X]}
    (hcoeff : f.coeff d = g.coeff d) :
    (Matrix.companion (d + 1) f - Matrix.companion (d + 1) g) ^ 2 = 0 := by
  rw [sq, matrix_eq_iff_mulVec_single]
  intro j; rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  ext i
  rw [Matrix.companion_sub_companion_mulVec, Matrix.companion_sub_companion_mulVec, Fin.val_last,
    hcoeff, sub_self, zero_mul, mul_zero, Pi.zero_apply]

private lemma nextCoeff_prod_X_sub_C {ι K : Type*} [Field K] (s : Finset ι) (α : ι → K) :
    (∏ i ∈ s, (X - C (α i))).nextCoeff = -∑ i ∈ s, α i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.nextCoeff]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add,
      (Polynomial.monic_X_sub_C (α a)).nextCoeff_mul
        (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)),
      Polynomial.nextCoeff_X_sub_C, ih]

private lemma coeff_prod_X_sub_C {K : Type*} [Field K] {d : ℕ} (α : Fin (d + 1) → K) :
    (∏ i : Fin (d + 1), (X - C (α i))).coeff d = -∑ i : Fin (d + 1), α i := by
  set q : K[X] := ∏ i : Fin (d + 1), (X - C (α i))
  have hdeg : q.natDegree = d + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]; simp
  have hnext : q.nextCoeff = q.coeff d := by
    rw [Polynomial.nextCoeff, ite_eq_right (by omega : q.natDegree ≠ 0), hdeg]; rfl
  rw [← hnext]; exact nextCoeff_prod_X_sub_C Finset.univ α

/-- If the trace `-p.coeff (n - 1)` of `Matrix.companion n p` (`1 ≤ n`) is a sum of `n` distinct
roots of unity in a field extension `K / F`, then `Matrix.companion n p` decomposes over `K` as
`T + N` with `T` torsion and `N ^ 2 = 0`. -/
theorem companion_decomp_two_of_trace_eq_sum_distinct_rootsOfUnity
    {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ} (hn : 1 ≤ n) (p : F[X])
    (α : Fin n → K) (hinj : Function.Injective α) (hfin : ∀ i, IsOfFinOrder (α i))
    (htrace : ∑ i, α i = algebraMap F K (-p.coeff (n - 1))) :
    IsTorsionNilpotentDecomp ((Matrix.companion n p).map (algebraMap F K)) 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let q : K[X] := ∏ i : Fin (d + 1), (X - C (α i))
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)
  have hq_deg : q.degree = (d + 1 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (α i)]; simp
  let S : ℕ := ∏ i : Fin (d + 1), orderOf (α i)
  have hq_dvd : q ∣ X ^ S - 1 := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne hij)))) fun i _ ↦ ?_
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j ↦ orderOf (α j)) (Finset.mem_univ i)
    rw [show S = orderOf (α i) * m from hm, pow_mul, pow_orderOf_eq_one, one_pow, sub_self]
  have hT_tor : IsOfFinOrder (Matrix.companion (d + 1) q) :=
    isOfFinOrder_iff_pow_eq_one.mpr
      ⟨S, Finset.prod_pos fun i _ ↦ orderOf_pos_iff.mpr (hfin i),
        (Matrix.companion_pow_eq_one_iff_dvd hq_monic hq_deg S).mpr hq_dvd⟩
  have hcoeff : (p.map (algebraMap F K)).coeff d = q.coeff d := by
    rw [Polynomial.coeff_map, coeff_prod_X_sub_C, htrace, Nat.succ_sub_one, map_neg, neg_neg]
  refine ⟨Matrix.companion (d + 1) q,
    Matrix.companion (d + 1) (p.map (algebraMap F K)) - Matrix.companion (d + 1) q,
    hT_tor, companion_sub_companion_sq_eq_zero hcoeff, by rw [Matrix.companion_map, add_sub_cancel]⟩

private lemma exists_distinct_rootsOfUnity_sum_one {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n) :
    ∃ α : Fin n → K, Function.Injective α ∧ (∀ i, IsOfFinOrder (α i)) ∧ ∑ i, α i = 1 := by
  by_cases hn2 : n = 2
  · subst hn2
    have : NeZero (6 : K) := ⟨by norm_num⟩
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_isPrimitiveRoot (K := K) 6
    have hω3 : ω ^ 3 = -1 := by
      have h6 : (ω ^ 3 - 1) * (ω ^ 3 + 1) = 0 := by
        rw [show (ω ^ 3 - 1) * (ω ^ 3 + 1) = ω ^ 6 - 1 by ring, hω.pow_eq_one, sub_self]
      have hne : ω ^ 3 ≠ 1 := hω.pow_ne_one_of_pos_of_lt (by decide) (by decide)
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hne))
    have hω2 : ω ^ 2 - ω + 1 = 0 := by
      have hfac : (ω + 1) * (ω ^ 2 - ω + 1) = 0 := by
        rw [show (ω + 1) * (ω ^ 2 - ω + 1) = ω ^ 3 + 1 by ring, hω3, neg_add_cancel]
      have hne : ω + 1 ≠ 0 := fun h0 ↦ by
        have hsq : ω ^ 2 = 1 := by rw [eq_neg_of_add_eq_zero_left h0]; ring
        exact hω.pow_ne_one_of_pos_of_lt (by decide) (by decide) hsq
      exact (mul_eq_zero.mp hfac).resolve_left hne
    refine ⟨![ω, ω ^ 5], fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> try rfl
      · exfalso
        have := hω.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 1 < 6)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 5 < 6)))
          (by simpa [pow_one] using hij)
        omega
      · exfalso
        have := hω.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 5 < 6)))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by decide : 1 < 6)))
          (by simpa [pow_one] using hij)
        omega
    · refine isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, ?_⟩
      fin_cases i
      · exact hω.pow_eq_one
      · dsimp; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show ω ^ 5 = -ω ^ 2 by rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 by ring, hω3, neg_one_mul]]
      linear_combination -hω2
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have : NeZero ((2 * m : ℕ) : K) := ⟨by exact_mod_cast (by omega : 2 * m ≠ 0)⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_isPrimitiveRoot (K := K) (2 * m)
    let exp : Fin (m + 1) → ℕ := fun i ↦ if i.1 = 0 then 0 else 2 * (i.1 - 1) + 1
    have hexp_lt : ∀ i : Fin (m + 1), exp i < 2 * m := fun i ↦ by dsimp [exp]; split_ifs <;> omega
    have hexp_inj : Function.Injective exp := fun i j hij ↦ by
      dsimp [exp] at hij; split_ifs at hij <;> exact Fin.ext (by omega)
    refine ⟨fun i ↦ ζ ^ exp i, fun i j hij ↦ hexp_inj (hζ.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hexp_lt i)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (hexp_lt j))) hij),
      fun i ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * m, by omega, by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩, ?_⟩
    rw [Fin.sum_univ_succ]
    have hpow : IsPrimitiveRoot (ζ ^ 2) m := by
      simpa [Nat.mul_div_cancel_left m (by decide : 0 < 2)] using
        hζ.pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right 2 m)
    have hgeom : ∑ k : Fin m, (ζ ^ 2) ^ (k : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun t ↦ (ζ ^ 2) ^ t) m]
      exact hpow.geom_sum_eq_zero (by omega)
    have htail : ∑ k : Fin m, ζ ^ exp k.succ = ζ * ∑ k : Fin m, (ζ ^ 2) ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show exp k.succ = 2 * k.1 + 1 by simp [exp], pow_succ', pow_mul]
    rw [htail, hgeom, mul_zero, add_zero]; simp [exp]

/-- A companion matrix of a polynomial of size `2 ≤ n` whose trace `-p.coeff (n - 1)` is `1`, `-1`,
or `0` admits a torsion plus square-zero decomposition in some field extension of `F`. -/
theorem companion_decomp_two_of_trace_in_one_neg_one_zero
    {F : Type u} [Field F] {n : ℕ} (hn : 2 ≤ n) (p : F[X])
    (htrace : -p.coeff (n - 1) = 1 ∨ -p.coeff (n - 1) = -1 ∨ -p.coeff (n - 1) = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      IsTorsionNilpotentDecomp ((Matrix.companion n p).map (algebraMap F K)) 2 := by
  by_cases hch : ringChar F = 0
  · have : CharP F 0 := hch ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    let K := AlgebraicClosure F
    refine ⟨K, inferInstance, inferInstance, ?_⟩
    obtain ⟨α, hinj, hfin, hsum⟩ :
        ∃ α : Fin n → K, Function.Injective α ∧ (∀ i, IsOfFinOrder (α i)) ∧
          ∑ i, α i = algebraMap F K (-p.coeff (n - 1)) := by
      rcases htrace with h1 | hneg1 | h0
      · obtain ⟨α, hinj, hfin, hsum⟩ := exists_distinct_rootsOfUnity_sum_one (K := K) hn
        exact ⟨α, hinj, hfin, by rw [hsum, h1, map_one]⟩
      · obtain ⟨α, hinj, hfin, hsum⟩ := exists_distinct_rootsOfUnity_sum_one (K := K) hn
        refine ⟨fun i ↦ -α i, neg_injective.comp hinj, fun i ↦ ?_, by
          rw [Finset.sum_neg_distrib, hsum, hneg1, map_neg, map_one]⟩
        obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hfin i)
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * s, by omega, by
          rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 s, pow_mul, hs_pow, one_pow]⟩
      · have : NeZero (n : K) := ⟨by exact_mod_cast (by omega : n ≠ 0)⟩
        obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_isPrimitiveRoot (K := K) n
        refine ⟨fun i : Fin n ↦ ζ ^ (i : ℕ), fun i j hij ↦ Fin.ext (hζ.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr j.2)) hij),
          fun i ↦ isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, by
            rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩, by
          rw [h0, map_zero, Fin.sum_univ_eq_sum_range (fun t ↦ ζ ^ t) n]
          exact hζ.geom_sum_eq_zero (by omega)⟩
    exact companion_decomp_two_of_trace_eq_sum_distinct_rootsOfUnity (by omega) p α hinj hfin hsum
  · obtain ⟨r, hr_prime, hr_char⟩ : ∃ r, Nat.Prime r ∧ CharP F r :=
      ⟨ringChar F, (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hch,
        ringChar.charP F⟩
    have : Fact r.Prime := ⟨hr_prime⟩
    have : CharP F r := hr_char
    let φ : ZMod r →+* F := ZMod.castHom dvd_rfl F
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ZMod r, φ t₀ = -p.coeff (n - 1) := by
      rcases htrace with h1 | hneg1 | h0
      · exact ⟨1, by rw [map_one, h1]⟩
      · exact ⟨-1, by rw [map_neg, map_one, hneg1]⟩
      · exact ⟨0, by rw [map_zero, h0]⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let q₀ : (ZMod r)[X] := X ^ (d + 1) - C t₀ * X ^ d - 1
    have hq₀_0 : q₀.coeff 0 = -1 := by
      simp [q₀, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ d by omega]
    have hq₀_d : q₀.coeff d = -t₀ := by
      simp [q₀, Polynomial.coeff_X_pow, Polynomial.coeff_one, show d ≠ 0 by omega]
    have hT₀_tor : IsOfFinOrder (Matrix.companion (d + 1) q₀) := by
      have hunit : IsUnit (Matrix.companion (d + 1) q₀) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_companion, hq₀_0]
        exact (isUnit_one.neg.pow (d + 1)).mul isUnit_one.neg
      obtain ⟨U, hU⟩ := hunit
      obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite U)
      exact isOfFinOrder_iff_pow_eq_one.mpr
        ⟨s, hs_pos, by simpa [← hU] using congrArg Units.val hs_pow⟩
    let q : F[X] := q₀.map φ
    have hT_tor : IsOfFinOrder (Matrix.companion (d + 1) q) := by
      obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT₀_tor
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs_pos, by
        rw [← Matrix.companion_map, ← Matrix.map_pow, hs_pow,
          Matrix.map_one φ (map_zero _) (map_one _)]⟩
    have hcoeff : p.coeff d = q.coeff d := by
      rw [Polynomial.coeff_map, hq₀_d, map_neg, ht₀, Nat.succ_sub_one, neg_neg]
    refine ⟨F, inferInstance, Algebra.id F, Matrix.companion (d + 1) q,
      Matrix.companion (d + 1) p - Matrix.companion (d + 1) q, hT_tor,
      companion_sub_companion_sq_eq_zero hcoeff, by simp [Matrix.map_id]⟩

end CompanionBaseCase

/-! ### Invariant-factor and elementary-divisor corollaries -/

section InvariantFactorsAndElementaryDivisors

private lemma lift_distinct_rootsOfUnity_to_algClosure {F : Type u} {L : Type v}
    [Field F] [Field L] [Algebra F L] {n : ℕ} {t : F}
    (α : Fin n → L) (hinj : Function.Injective α) (hfin : ∀ i, IsOfFinOrder (α i))
    (hsum : ∑ i, α i = algebraMap F L t) :
    ∃ β : Fin n → AlgebraicClosure F,
      Function.Injective β ∧ (∀ i, IsOfFinOrder (β i)) ∧
      ∑ i, β i = algebraMap F (AlgebraicClosure F) t := by
  let E : IntermediateField F L := IntermediateField.adjoin F (Set.range α)
  have halg : Algebra.IsAlgebraic F E := IntermediateField.isAlgebraic_adjoin fun _ ⟨i, hx⟩ ↦ by
    subst hx
    obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hfin i)
    exact ⟨X ^ s - 1, Polynomial.monic_X_pow_sub_C 1 hs_pos.ne', by simp [hs_pow]⟩
  let ψ : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let gen : Fin n → E := fun i ↦ ⟨α i, IntermediateField.subset_adjoin F (Set.range α) ⟨i, rfl⟩⟩
  refine ⟨fun i ↦ ψ (gen i), fun i j hij ↦ hinj (congrArg Subtype.val (ψ.injective hij)),
    fun i ↦ ?_, by rw [← map_sum ψ, show ∑ i : Fin n, gen i = algebraMap F E t from
      Subtype.ext (by simpa [gen] using hsum), ψ.commutes]⟩
  obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp (hfin i)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs_pos, by
    simpa [← map_pow] using congrArg ψ (Subtype.ext hs_pow : gen i ^ s = 1)⟩

private lemma isTorsionNilpotentDecomp_blockDiagonal' {ι R : Type*} {m : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] [Ring R]
    {B : ∀ i, Matrix (m i) (m i) R} {k : ℕ}
    (hB : ∀ i, IsTorsionNilpotentDecomp (B i) k) :
    IsTorsionNilpotentDecomp (Matrix.blockDiagonal' B) k := by
  choose T N hT hNk hadd using hB
  choose s hs_pos hs_pow using fun i ↦ isOfFinOrder_iff_pow_eq_one.mp (hT i)
  let S : ℕ := ∏ i : ι, s i
  refine ⟨Matrix.blockDiagonal' T, Matrix.blockDiagonal' N,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨S, Finset.prod_pos fun i _ ↦ hs_pos i, ?_⟩, ?_, ?_⟩
  · rw [← Matrix.blockDiagonal'_pow, show T ^ S = 1 from funext fun i ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
      change T i ^ S = 1
      rw [show S = s i * q from hq, pow_mul, hs_pow i, one_pow], Matrix.blockDiagonal'_one]
  · rw [← Matrix.blockDiagonal'_pow, show N ^ k = 0 from funext hNk, Matrix.blockDiagonal'_zero]
  · rw [← Matrix.blockDiagonal'_add]; exact congrArg Matrix.blockDiagonal' (funext hadd)

private lemma isTorsionNilpotentDecomp_reindex_iff {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Ring R] (e : m ≃ n) (A : Matrix m m R) (k : ℕ) :
    IsTorsionNilpotentDecomp (A.reindex e e) k ↔ IsTorsionNilpotentDecomp A k := by
  let φ : Matrix m m R ≃+* Matrix n n R := Matrix.reindexRingEquiv R e
  refine ⟨fun ⟨T, N, hT, hNk, hadd⟩ ↦ ⟨φ.symm T, φ.symm N, ?_, by rw [← map_pow, hNk, map_zero],
      by simpa [φ, map_add] using congrArg φ.symm hadd⟩,
    fun ⟨T, N, hT, hNk, hadd⟩ ↦ ⟨φ T, φ N, ?_, by rw [← map_pow, hNk, map_zero],
      by simpa [φ, map_add] using congrArg φ hadd⟩⟩ <;>
  · obtain ⟨s, hs_pos, hs_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨s, hs_pos, by rw [← map_pow, hs_pow, map_one]⟩

private lemma isSimilar_map {m R S : Type*} [Fintype m] [DecidableEq m] [Ring R] [Ring S]
    (φ : R →+* S) {A B : Matrix m m R} (hAB : Matrix.IsSimilar A B) :
    Matrix.IsSimilar (A.map φ) (B.map φ) := by
  obtain ⟨P, hP⟩ := hAB
  rw [Matrix.isSimilar_iff]
  refine ⟨Units.map φ.mapMatrix.toMonoidHom P, ?_⟩
  change P.val.map φ * A.map φ * P.inv.map φ = B.map φ
  rw [← Matrix.map_mul, ← Matrix.map_mul, hP]

/-- If every invariant factor `p ∈ A.invariantFactors` of a square matrix `A` over `F` has trace
equal to a sum of `p.natDegree` distinct roots of unity in some extension of `F`, then `A` admits
a torsion plus square-zero decomposition in a field extension of `F`. -/
theorem decomp_two_of_invariantFactors_trace_eq_sum_distinct_rootsOfUnity
    {F : Type u} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι F)
    (htrace : ∀ p ∈ A.invariantFactors,
      ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (α : Fin p.natDegree → L),
        Function.Injective α ∧ (∀ j, IsOfFinOrder (α j)) ∧
        ∑ j, α j = algebraMap F L (-p.coeff (p.natDegree - 1))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      IsTorsionNilpotentDecomp (A.map (algebraMap F K)) 2 := by
  let K := AlgebraicClosure F
  refine ⟨K, inferInstance, inferInstance, ?_⟩
  obtain ⟨e, hconj⟩ := Matrix.exists_equiv_isConj_blockDiagonal'_companion_invariantFactors A
  have hchain := Matrix.isInvariantFactorChain_invariantFactors A
  have hmap :
      (Matrix.blockDiagonal' fun i : Fin A.invariantFactors.length ↦
        Matrix.companion A.invariantFactors[i].natDegree A.invariantFactors[i]).map
          (algebraMap F K) =
      Matrix.blockDiagonal' fun i : Fin A.invariantFactors.length ↦
        (Matrix.companion A.invariantFactors[i].natDegree A.invariantFactors[i]).map
          (algebraMap F K) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; by_cases h : i₁ = i₂ <;> simp [Matrix.blockDiagonal'_apply, h]
  have hblock : IsTorsionNilpotentDecomp
      ((Matrix.blockDiagonal' fun i : Fin A.invariantFactors.length ↦
        Matrix.companion A.invariantFactors[i].natDegree A.invariantFactors[i]).map
          (algebraMap F K)) 2 := by
    rw [hmap]
    refine isTorsionNilpotentDecomp_blockDiagonal' fun i ↦ ?_
    have hmem : A.invariantFactors[i] ∈ A.invariantFactors := List.getElem_mem i.2
    obtain ⟨L, _, _, α, hinj, hfin, hsum⟩ := htrace _ hmem
    obtain ⟨β, hinjβ, hfinβ, hsumβ⟩ := lift_distinct_rootsOfUnity_to_algClosure α hinj hfin hsum
    exact companion_decomp_two_of_trace_eq_sum_distinct_rootsOfUnity
      (hchain.natDegree_pos hmem) _ β hinjβ hfinβ hsumβ
  have hsim0 : Matrix.IsSimilar (A.reindex e e)
      (Matrix.blockDiagonal' fun i : Fin A.invariantFactors.length ↦
        Matrix.companion A.invariantFactors[i].natDegree A.invariantFactors[i]) := by
    obtain ⟨P, hP⟩ := hconj
    exact Matrix.isSimilar_iff.mpr ⟨P, by rw [hP.eq, mul_assoc, P.val_inv, mul_one]⟩
  have hre := isTorsionNilpotentDecomp_of_isSimilar (isSimilar_map (algebraMap F K) hsim0) hblock
  have hmap_re : (A.reindex e e).map (algebraMap F K) = (A.map (algebraMap F K)).reindex e e := rfl
  rwa [hmap_re, isTorsionNilpotentDecomp_reindex_iff] at hre

/-- If every primary elementary divisor `p i ^ e i` in a primary rational canonical form of `A`
has trace equal to a sum of `(p i ^ e i).natDegree` distinct roots of unity in some extension of
`F`, then `A` admits a torsion plus square-zero decomposition in a field extension of `F`. -/
theorem decomp_two_of_elementaryDivisors_trace_eq_sum_distinct_rootsOfUnity
    {F : Type u} [Field F] {n s : ℕ} (A : Matrix (Fin n) (Fin n) F)
    {p : Fin s → F[X]} {e : Fin s → ℕ}
    (hsum : ∑ i : Fin s, (p i ^ e i).natDegree = n)
    (hp : ∀ i : Fin s, (p i).Monic ∧ Irreducible (p i) ∧ 1 ≤ e i)
    (hsim : Matrix.IsSimilar A (Matrix.sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum
      (fun i ↦ Matrix.companion (p i ^ e i).natDegree (p i ^ e i))))
    (htrace : ∀ i : Fin s,
      ∃ (L : Type v) (_ : Field L) (_ : Algebra F L) (α : Fin (p i ^ e i).natDegree → L),
        Function.Injective α ∧ (∀ j, IsOfFinOrder (α j)) ∧
        ∑ j, α j = algebraMap F L (-(p i ^ e i).coeff ((p i ^ e i).natDegree - 1))) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      IsTorsionNilpotentDecomp (A.map (algebraMap F K)) 2 := by
  let K := AlgebraicClosure F
  refine ⟨K, inferInstance, inferInstance, ?_⟩
  have hmap :
      (Matrix.sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum
        (fun i ↦ Matrix.companion (p i ^ e i).natDegree (p i ^ e i))).map (algebraMap F K) =
      Matrix.sigmaBlockDiag (fun i ↦ (p i ^ e i).natDegree) hsum
        (fun i ↦ (Matrix.companion (p i ^ e i).natDegree (p i ^ e i)).map (algebraMap F K)) := by
    ext a b; simp only [Matrix.map_apply, Matrix.sigmaBlockDiag_apply]; split_ifs <;> simp
  refine isTorsionNilpotentDecomp_of_isSimilar (hmap ▸ isSimilar_map (algebraMap F K) hsim) ?_
  rw [Matrix.sigmaBlockDiag_def, isTorsionNilpotentDecomp_reindex_iff]
  refine isTorsionNilpotentDecomp_blockDiagonal' fun i ↦ ?_
  obtain ⟨hmon, hirr, he⟩ := hp i
  have hdeg_pos : 1 ≤ (p i ^ e i).natDegree := by
    rw [hmon.natDegree_pow]; exact Nat.mul_pos (by omega) (Nat.succ_le_of_lt hirr.natDegree_pos)
  obtain ⟨L, _, _, α, hinj, hfin, hsum_α⟩ := htrace i
  obtain ⟨β, hinjβ, hfinβ, hsumβ⟩ := lift_distinct_rootsOfUnity_to_algClosure α hinj hfin hsum_α
  exact companion_decomp_two_of_trace_eq_sum_distinct_rootsOfUnity hdeg_pos _ β hinjβ hfinβ hsumβ

end InvariantFactorsAndElementaryDivisors

/-! ### Scalar and characteristic-zero companion counterexamples -/

section Counterexamples

private lemma smul_one_sub_pow_of_sq_eq_zero {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
    (a : F) {N : Matrix n n F} (hN : N ^ 2 = 0) {k : ℕ} (hk : 1 ≤ k) :
    (a • (1 : Matrix n n F) - N) ^ k =
      a ^ k • (1 : Matrix n n F) - ((k : F) * a ^ (k - 1)) • N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih (by omega)]
    have hNN : N * N = 0 := by simpa [sq] using hN
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hNN,
      smul_zero, sub_zero, smul_smul]
    rw [show a * a ^ m.succ = a ^ (m + 1).succ by
          rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]; ring,
      ← sub_add_eq_sub_sub, ← add_smul]
    congr 2
    rw [Nat.succ_sub_one, Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- A scalar matrix `a • 1` (`1 ≤ n`) over a field where `a` is not a root of unity admits no
decomposition as `T + N` with `T` torsion and `N ^ 2 = 0`. -/
theorem scalar_not_decomp_two_of_not_isOfFinOrder {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {a : F} (ha : ¬ IsOfFinOrder a) :
    ¬ IsTorsionNilpotentDecomp (a • (1 : Matrix (Fin n) (Fin n) F)) 2 := by
  rintro ⟨T, N, hT, hN2, hsum⟩
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
  have hT_eq : T = a • (1 : Matrix (Fin n) (Fin n) F) - N := eq_sub_of_add_eq hsum.symm
  have hpow : (1 : Matrix (Fin n) (Fin n) F) =
      a ^ m • (1 : Matrix (Fin n) (Fin n) F) - ((m : F) * a ^ (m - 1)) • N := by
    calc (1 : Matrix (Fin n) (Fin n) F) = T ^ m := hm_pow.symm
      _ = (a • (1 : Matrix (Fin n) (Fin n) F) - N) ^ m := by rw [hT_eq]
      _ = a ^ m • (1 : Matrix (Fin n) (Fin n) F) - ((m : F) * a ^ (m - 1)) • N :=
        smul_one_sub_pow_of_sq_eq_zero a hN2 hm_pos
  have heq : (a ^ m - 1) • (1 : Matrix (Fin n) (Fin n) F) = ((m : F) * a ^ (m - 1)) • N := by
    rw [sub_smul, one_smul]; exact sub_eq_of_eq_add' (eq_add_of_sub_eq hpow.symm)
  have hsq : ((a ^ m - 1) ^ 2) • (1 : Matrix (Fin n) (Fin n) F) = 0 := by
    calc ((a ^ m - 1) ^ 2) • (1 : Matrix (Fin n) (Fin n) F)
        = ((a ^ m - 1) • (1 : Matrix (Fin n) (Fin n) F)) ^ 2 := by
          rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
      _ = (((m : F) * a ^ (m - 1)) • N) ^ 2 := by rw [heq]
      _ = (((m : F) * a ^ (m - 1)) ^ 2) • N ^ 2 := by
          rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq]
      _ = 0 := by rw [hN2, smul_zero]
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) F ↦ M ⟨0, hn⟩ ⟨0, hn⟩) hsq
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply]
    at hentry
  exact ha (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨m, hm_pos, sub_eq_zero.mp (eq_zero_of_pow_eq_zero hentry)⟩)

/-- Concrete `2 × 2` scalar counterexample `(1 / 2) • I₂`: it has rank `2` and its trace `1` is
the sum of two distinct `6`-th roots of unity `1 / 2 ± (√3 / 2) i`, yet it admits no torsion plus
square-zero decomposition over `ℂ` or `ℚ`. -/
theorem half_eye_fin_two_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    A.rank = 2 ∧
    (∃ α₁ α₂ : ℂ, α₁ ≠ α₂ ∧ α₁ ^ 6 = 1 ∧ α₂ ^ 6 = 1 ∧ A.trace = α₁ + α₂) ∧
    ¬ IsTorsionNilpotentDecomp A 2 ∧
    ¬ IsTorsionNilpotentDecomp ((1 / 2 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) 2 := by
  intro A
  have hrank : A.rank = 2 := by
    have hsurj : Function.Surjective A.mulVecLin := fun y ↦ ⟨(2 : ℂ) • y, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
      simp only [A, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]; norm_num⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hroots : ∃ α₁ α₂ : ℂ, α₁ ≠ α₂ ∧ α₁ ^ 6 = 1 ∧ α₂ ^ 6 = 1 ∧ A.trace = α₁ + α₂ := by
    let s : ℝ := Real.sqrt 3 / 2
    have hs2 : s ^ 2 = 3 / 4 := by
      dsimp [s]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hsixth : ∀ t : ℝ, t ^ 2 = 3 / 4 → (⟨1 / 2, t⟩ : ℂ) ^ 6 = 1 := fun t ht ↦ by
      have hcube : (⟨1 / 2, t⟩ : ℂ) ^ 3 = -1 := by
        apply Complex.ext
        · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
            Complex.neg_re, Complex.one_re]; linear_combination -(3 / 2) * ht
        · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
            Complex.neg_im, Complex.one_im]; linear_combination -t * ht
      rw [show (⟨1 / 2, t⟩ : ℂ) ^ 6 = ((⟨1 / 2, t⟩ : ℂ) ^ 3) ^ 2 by ring, hcube]; norm_num
    refine ⟨⟨1 / 2, s⟩, ⟨1 / 2, -s⟩, fun h ↦ by linarith [congrArg Complex.im h],
      hsixth s hs2, hsixth (-s) (by nlinarith), ?_⟩
    apply Complex.ext
    · simp [A, Matrix.trace]; norm_num
    · simp [A, Matrix.trace]
  have hnotC : ¬ IsOfFinOrder (1 / 2 : ℂ) := fun h ↦ by
    obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have hnorm : (1 / 2 : ℝ) ^ m = 1 := by simpa [norm_pow] using congrArg norm hm_pow
    linarith [pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm_pos.ne']
  have hnotQ : ¬ IsOfFinOrder (1 / 2 : ℚ) := fun h ↦ by
    obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    linarith [pow_lt_one₀ (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) hm_pos.ne']
  exact ⟨hrank, hroots, scalar_not_decomp_two_of_not_isOfFinOrder (by decide) hnotC,
    scalar_not_decomp_two_of_not_isOfFinOrder (by decide) hnotQ⟩

private lemma eq_one_of_pow_eq_one_of_trace_eq_card {F : Type*} [Field F] [CharZero F]
    {n M : ℕ} (hM : 0 < M) {S : Matrix (Fin n) (Fin n) F}
    (hS : S ^ M = 1) (htr : S.trace = (n : F)) : S = 1 := by
  let K := AlgebraicClosure F
  let SK : Matrix (Fin n) (Fin n) K := S.map (algebraMap F K)
  have hSK_pow : SK ^ M = 1 := by
    rw [← Matrix.map_pow, hS, Matrix.map_one (algebraMap F K) (map_zero _) (map_one _)]
  have hSK_tr : SK.trace = (n : K) := by rw [trace_map_eq, htr, map_natCast]
  have hSK_diag : SK.IsDiagonalizable := by
    rw [Matrix.isDiagonalizable_iff_isSemisimple]
    refine Module.End.isSemisimple_of_pow_eq_one (Nat.cast_ne_zero.mpr hM.ne') ?_
    rw [← mulVecLin_pow, hSK_pow, Matrix.mulVecLin_one]; rfl
  obtain ⟨P, d, hPd⟩ := (Matrix.isDiagonalizable_iff SK).mp hSK_diag
  have hd_pow : ∀ i : Fin n, d i ^ M = 1 := fun i ↦ by
    have hconj : ∀ k : ℕ, ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) * SK * P.val) ^ k =
        (↑P⁻¹ : Matrix (Fin n) (Fin n) K) * SK ^ k * P.val := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc, Units.mul_inv_cancel_left]
    have hdiag_pow : (Matrix.diagonal d) ^ M = 1 := by
      rw [← hPd, hconj M, hSK_pow, mul_one, Units.inv_mul]
    simpa [Matrix.diagonal_pow] using congrArg (fun B : Matrix (Fin n) (Fin n) K ↦ B i i) hdiag_pow
  have hd_sum : ∑ i : Fin n, d i = (n : K) := by
    simpa [Matrix.trace_diagonal, hSK_tr] using
      (by rw [← hPd, Matrix.trace_mul_cycle, Units.mul_inv, one_mul] :
        (Matrix.diagonal d).trace = SK.trace)
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range d)
  have halg : Algebra.IsAlgebraic ℚ L := IntermediateField.isAlgebraic_adjoin fun _ ⟨i, hx⟩ ↦ by
    subst hx; exact ⟨X ^ M - 1, Polynomial.monic_X_pow_sub_C 1 hM.ne', by simp [hd_pow i]⟩
  let ψ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let gen : Fin n → L := fun i ↦ ⟨d i, IntermediateField.subset_adjoin ℚ (Set.range d) ⟨i, rfl⟩⟩
  let z : Fin n → ℂ := fun i ↦ ψ (gen i)
  have hz_norm : ∀ i : Fin n, ‖z i‖ = 1 := fun i ↦ by
    have hnp : ‖z i‖ ^ M = 1 := by
      rw [← norm_pow, show z i ^ M = 1 by
        simpa [z, ← map_pow] using congrArg ψ (Subtype.ext (hd_pow i) : gen i ^ M = 1), norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hnp (pow_lt_one₀ (norm_nonneg _) hlt hM.ne').ne
    · exact absurd hnp (one_lt_pow₀ hgt hM.ne').ne'
  have hz_sum : ∑ i : Fin n, z i = (n : ℂ) := by
    have hL : ∑ i : Fin n, gen i = algebraMap ℚ L (n : ℚ) :=
      Subtype.ext (by simpa [gen] using hd_sum)
    rw [show ∑ i, z i = ψ (∑ i, gen i) from (map_sum ψ _ _).symm, hL, ψ.commutes]; simp
  have hz_eq_one : ∀ i : Fin n, z i = 1 := fun i ↦ by
    have hre_sum : ∑ j : Fin n, (z j).re = ∑ _j : Fin n, (1 : ℝ) := by
      simpa [Complex.re_sum] using congrArg Complex.re hz_sum
    have hre : (z i).re = 1 := (Finset.sum_eq_sum_iff_of_le fun j _ ↦
      (Complex.re_le_norm (z j)).trans (hz_norm j).le).mp hre_sum i (Finset.mem_univ i)
    have hsq : (z i).re ^ 2 + (z i).im ^ 2 = 1 := by
      have hn1 := congrArg (fun t : ℝ ↦ t ^ 2) (hz_norm i)
      rw [Complex.sq_norm, Complex.normSq_apply] at hn1; nlinarith
    exact Complex.ext hre (by simp only [Complex.one_im]; nlinarith)
  have hd_eq_one : d = fun _ ↦ 1 := funext fun i ↦
    congrArg Subtype.val (ψ.injective (by simpa [z] using hz_eq_one i : ψ (gen i) = ψ 1))
  have hSK_one : SK = 1 := by
    rw [hd_eq_one, Matrix.diagonal_one] at hPd
    calc SK = P.val * ((↑P⁻¹ : Matrix (Fin n) (Fin n) K) * SK * P.val) * (↑P⁻¹ : _) := by
          simp [mul_assoc]
      _ = 1 := by rw [hPd, mul_one, Units.mul_inv]
  ext i j
  apply (algebraMap F K).injective
  simpa [SK, Matrix.one_apply, apply_ite (algebraMap F K)] using
    congrArg (fun B : Matrix (Fin n) (Fin n) K ↦ B i j) hSK_one

/-- In characteristic zero, for `3 ≤ n`, a polynomial `p : F[X]` whose companion trace
`-p.coeff (n - 1)` equals `n * α` for a root of unity `α : F` has companion matrix admitting no
decomposition `T + N` with `T` torsion and `N ^ 2 = 0`. -/
theorem companion_not_decomp_two_of_trace_eq_nsmul_rootOfUnity
    {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 3 ≤ n) (p : F[X])
    {α : F} (hα : IsOfFinOrder α) (htrace : -p.coeff (n - 1) = (n : F) * α) :
    ¬ IsTorsionNilpotentDecomp (Matrix.companion n p) 2 := by
  rintro ⟨T, N, hT, hN2, hsum⟩
  obtain ⟨m, hm_pos, hm_T⟩ := isOfFinOrder_iff_pow_eq_one.mp hT
  obtain ⟨r, hr_pos, hr_α⟩ := isOfFinOrder_iff_pow_eq_one.mp hα
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0, zero_pow hr_pos.ne'] at hr_α
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hT_tr : T.trace = ((d + 1 : ℕ) : F) * α := by
    rw [← trace_eq_of_isNilpotent_sub hsum ⟨2, hN2⟩, Matrix.trace_companion]
    simpa [Nat.succ_sub_one] using htrace
  let S : Matrix (Fin (d + 1)) (Fin (d + 1)) F := α⁻¹ • T
  have hS_pow : S ^ (m * r) = 1 := by
    calc S ^ (m * r) = ((α ^ r) ^ m)⁻¹ • (T ^ m) ^ r := by
          rw [smul_pow, inv_pow, show α ^ (m * r) = (α ^ r) ^ m by rw [mul_comm, pow_mul], pow_mul]
      _ = 1 := by rw [hr_α, hm_T, one_pow, one_pow, inv_one, one_smul]
  have hS_tr : S.trace = ((d + 1 : ℕ) : F) := by
    rw [Matrix.trace_smul, smul_eq_mul, hT_tr, ← mul_assoc, mul_comm α⁻¹, mul_assoc,
      inv_mul_cancel₀ hα_ne, mul_one]
  have hT_eq : T = α • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := by
    have hS1 := eq_one_of_pow_eq_one_of_trace_eq_card (Nat.mul_pos hm_pos hr_pos) hS_pow hS_tr
    simpa [S, smul_smul, mul_inv_cancel₀ hα_ne] using congrArg (α • ·) hS1
  have hN_eq : N = Matrix.companion (d + 1) p - α • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) := by
    rw [← hT_eq]; exact eq_sub_of_add_eq' hsum.symm
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hN1 : N *ᵥ Pi.single i0.castSucc 1 = Pi.single i1.castSucc 1 - α • Pi.single i0.castSucc 1 :=
    by rw [hN_eq, Matrix.sub_mulVec, Matrix.companion_mulVec_single_castSucc,
      show i0.succ = i1.castSucc from Fin.ext rfl, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hN2_vec : (N ^ 2) *ᵥ Pi.single i0.castSucc 1 =
      Pi.single i1.succ 1 - α • Pi.single i1.castSucc 1 -
        α • (Pi.single i1.castSucc 1 - α • Pi.single i0.castSucc 1) := by
    rw [sq, ← Matrix.mulVec_mulVec, hN1, Matrix.mulVec_sub, Matrix.mulVec_smul, hN1, hN_eq,
      Matrix.sub_mulVec, Matrix.companion_mulVec_single_castSucc, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hzero : (N ^ 2 *ᵥ Pi.single i0.castSucc 1) i1.succ = 0 := by
    rw [hN2, Matrix.zero_mulVec, Pi.zero_apply]
  rw [hN2_vec] at hzero
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show i1.succ ≠ i1.castSucc by simp [Fin.ext_iff, i1]),
    Pi.single_eq_of_ne (show i1.succ ≠ i0.castSucc by simp [Fin.ext_iff, i0, i1]),
    smul_zero, sub_zero] at hzero
  exact one_ne_zero hzero

/-- Concrete characteristic-zero companion counterexample: `Matrix.companion 3 ((X - 1) ^ 3)` over
`ℚ` cannot be written as `T + N` with `T` torsion and `N ^ 2 = 0`. -/
theorem companion_X_sub_one_cube_not_decomp_two :
    ¬ IsTorsionNilpotentDecomp (Matrix.companion 3 ((Polynomial.X - 1 : ℚ[X]) ^ 3)) 2 := by
  have htr : -(((Polynomial.X - 1 : ℚ[X]) ^ 3).coeff (3 - 1)) = (3 : ℚ) * 1 := by
    rw [show (Polynomial.X - 1 : ℚ[X]) ^ 3 =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1 by ring]
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  exact companion_not_decomp_two_of_trace_eq_nsmul_rootOfUnity (by decide) _ IsOfFinOrder.one htr

end Counterexamples

end Papers.arxiv_2301_06106
