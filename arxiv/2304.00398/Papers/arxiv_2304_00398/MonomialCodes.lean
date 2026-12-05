module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Mouloua, Mustapha Najmeddine,
   Maria Isabel Garcia-Planas, Hassan Ouazzou, "Monomial codes under linear algebra point of
   view", arXiv:2304.00398 (v1), https://arxiv.org/abs/2304.00398. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.LinearAlgebra.End.CyclicKernel
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2304_00398.MonomialMatrices
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.LinearAlgebra.Charpoly.Quotient

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Separable
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Monomial Codes and Minimal Invariant Subspace Decomposition

Formalizes Section 2 (from Definition `\label{D4.1}` through Example 1) of E. M. Mouloua,
M. Najmeddine, M. I. Garcia-Planas, and H. Ouazzou, "Monomial codes under linear algebra point
of view" (`arXiv:2304.00398v1`):

1. Monomial codes `IsMonomialCode a C` (`TauCeti.LinearCode` invariant under `simpleMonomialLin a`),
   cyclic/constacyclic specializations, and equivalence with
   `C ∈ (simpleMonomialLin a).invtSubmodule`.
2. Characteristic polynomial divisibility and direct-sum multiplicativity on invariant subspaces
   (both monic `charpoly` and signed `signedCharpoly`).
3. Separable factorization `monomialIrreducibleFactors a` of `X ^ n - C (∏ i, a i)` when
   `(n : F) ≠ 0`, minimal invariant subspaces
   `minimalInvariantSubspace a p := LinearMap.ker (aeval (simpleMonomialLin a) p)`,
   direct-sum decomposition `F^n = ⨁ W_p` and `Z = ⨁ (Z ⊓ W_p)`, dimension `dim W_p = deg p`,
   restricted characteristic polynomial, and minimality.
4. Decomposition of any monomial code `C` as a direct sum of minimal invariant subspaces, its
   generator/annihilating polynomial `g = ∏ p ∈ t, p`, parity-check rank `n - k`, and the
   corrected computation for Example 1 over `ZMod 5`.

## Main declarations

* `Papers.arxiv_2304_00398.IsMonomialCode`,
  `Papers.arxiv_2304_00398.isMonomialCode_iff_mem_invtSubmodule`,
  `Papers.arxiv_2304_00398.isMonomialCode_one_iff_isCyclicCode`,
  `Papers.arxiv_2304_00398.isMonomialCode_update_last_iff_isConstacyclicCode`.
* `Papers.arxiv_2304_00398.charpoly_restrict_dvd`,
  `Papers.arxiv_2304_00398.charpoly_eq_charpoly_restrict_mul_of_isCompl`.
* `Papers.arxiv_2304_00398.minimalInvariantSubspace`,
  `Papers.arxiv_2304_00398.monomialIrreducibleFactors`,
  `Papers.arxiv_2304_00398.biSup_inter_minimalInvariantSubspace_eq`,
  `Papers.arxiv_2304_00398.finrank_minimalInvariantSubspace`,
  `Papers.arxiv_2304_00398.charpoly_restrict_minimalInvariantSubspace`,
  `Papers.arxiv_2304_00398.isMinimal_invtSubmodule_minimalInvariantSubspace`.
* `Papers.arxiv_2304_00398.codeIrreducibleFactors`,
  `Papers.arxiv_2304_00398.isMonomialCode_biSup_codeIrreducibleFactors`,
  `Papers.arxiv_2304_00398.charpoly_restrict_monomialCode`,
  `Papers.arxiv_2304_00398.monomialCode_eq_ker_aeval`,
  `Papers.arxiv_2304_00398.minpoly_restrict_monomialCode`,
  `Papers.arxiv_2304_00398.rank_aeval_monomialCode_poly`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2304.00398v1`),
  Section 2:
  * Definition (`\label{D4.1}`, L204-219) & Section 1 shifts (L111-114): `IsMonomialCode`,
    `isMonomialCode_one_iff_isCyclicCode`, `isMonomialCode_update_last_iff_isConstacyclicCode`.
  * Proposition 2 (L236-238): `isMonomialCode_iff_mem_invtSubmodule`.
  * Proposition 4 (`\label{prop}`, L292-295): `charpoly_restrict_dvd`,
    `charpoly_eq_charpoly_restrict_mul_of_isCompl`, `signedCharpoly_restrict_dvd`,
    `signedCharpoly_eq_signedCharpoly_restrict_mul_of_isCompl`.
  * Theorem 1 (`\label{theo 1}`, L298-381): items 1-6 via `minimalInvariantSubspace` and
    `monomialIrreducibleFactors`.
  * Proposition 5 (`\label{prop 1}`, L384-390):
    `exists_subset_supIndep_biSup_eq_of_mem_invtSubmodule`.
  * Theorem 2 (L394-449): items 1-5 via `codeIrreducibleFactors` and `codeAnnihilatorPoly`.
  * Example 1 (L454-476): corrected `ZMod 5` verification (`example1_charpoly`, `example1_code_eq`).

## Formalization Notes

* In Section 2 Example 1 (`Manuscript.tex:454-476`), the text states `a = (1, 1, 1, 3)` whereas
  the displayed matrix `A` corresponds to `a = (3, 4, 3, 1)`, and the claimed basis
  `⟨(1, 3, 2, 1), (0, 4, 1, 1)⟩` disagrees with `ker(A^2 + 3A + 2I) = ⟨(1, 2, 2, 4), (1, 1, 3, 3)⟩`.
  The explicit refutation is verified in `Errata.lean` and the corrected Example 1 is verified here.
-/

public section

open Matrix Polynomial Finset

namespace Papers.arxiv_2304_00398

/-! ### Monomial codes and invariant subspace characterization -/

section MonomialCodeDefs

/-- A linear code `C : TauCeti.LinearCode R (Fin n)` is a **monomial code** with respect to
`a : Fin n → R` if it is closed under the weighted cyclic shift `simpleMonomialLin a`. -/
def IsMonomialCode {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (C : TauCeti.LinearCode R (Fin n)) : Prop :=
  ∀ c ∈ C, simpleMonomialLin a c ∈ C

/-- Defining equation for `IsMonomialCode`. -/
theorem isMonomialCode_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (C : TauCeti.LinearCode R (Fin n)) :
    IsMonomialCode a C = ∀ c ∈ C, simpleMonomialLin a c ∈ C := by rfl

/-- Pointwise characterization of `IsMonomialCode`. -/
@[simp, grind =]
theorem isMonomialCode_iff {R : Type*} [CommRing R] {n : ℕ} {a : Fin n → R}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode a C ↔ ∀ c ∈ C, simpleMonomialLin a c ∈ C :=
  Iff.rfl

/-- Matrix-multiplication characterization of `IsMonomialCode`. -/
theorem isMonomialCode_iff_forall_mulVec {R : Type*} [CommRing R] {n : ℕ} {a : Fin n → R}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode a C ↔ ∀ c ∈ C, simpleMonomialMatrix a *ᵥ c ∈ C := by
  simp only [isMonomialCode_iff, simpleMonomialLin_def, Matrix.toLin'_apply]

/-- At coordinate `0`, `simpleMonomialLin a c` equals `a (Fin.last m) * c (Fin.last m)`. -/
theorem simpleMonomialLin_apply_zero {R : Type*} [CommRing R] {m : ℕ} (a c : Fin (m + 1) → R) :
    simpleMonomialLin a c 0 = a (Fin.last m) * c (Fin.last m) := by
  simp

/-- At coordinate `i.succ`, `simpleMonomialLin a c` equals `a i.castSucc * c i.castSucc`. -/
theorem simpleMonomialLin_apply_succ {R : Type*} [CommRing R] {m : ℕ} (a c : Fin (m + 1) → R)
    (i : Fin m) :
    simpleMonomialLin a c i.succ = a i.castSucc * c i.castSucc := by
  simp

/-- Monomial codes with `a = (1, …, 1)` coincide with cyclic codes (`TauCeti.IsCyclicCode`). -/
theorem isMonomialCode_one_iff_isCyclicCode {R : Type*} [CommRing R] {n : ℕ}
    {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode (fun _ : Fin n ↦ (1 : R)) C ↔ TauCeti.IsCyclicCode C := by
  have hlin : simpleMonomialLin (fun _ : Fin n ↦ (1 : R)) = TauCeti.cyclicShift R n := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [simpleMonomialLin_apply, one_mul, TauCeti.cyclicShift_apply]
  simp only [isMonomialCode_iff, TauCeti.isCyclicCode_iff, hlin]

/-- Monomial codes with `a = (1, …, 1, u)` coincide with `u`-constacyclic codes. -/
theorem isMonomialCode_update_last_iff_isConstacyclicCode {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (u : Rˣ) {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode
        (Function.update (fun _ : Fin n ↦ (1 : R))
          ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (u : R)) C ↔
      TauCeti.IsConstacyclicCode u C := by
  have hlin :
      simpleMonomialLin
          (Function.update (fun _ : Fin n ↦ (1 : R))
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (u : R)) =
        TauCeti.constacyclicShift R n u := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    rw [simpleMonomialLin_apply, TauCeti.constacyclicShift_apply]
    have hpos : 0 < n := NeZero.pos n
    have hiff : (TauCeti.cyclicShiftPerm n).symm i = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ ↔
        (i : ℕ) = 0 := by
      constructor
      · intro h
        have hi := congrArg (TauCeti.cyclicShiftPerm n) h
        rw [Equiv.apply_symm_apply] at hi
        have hv := congrArg Fin.val hi
        rw [TauCeti.cyclicShiftPerm_apply_val] at hv
        dsimp only at hv
        rw [Nat.sub_add_cancel hpos, Nat.mod_self] at hv
        exact hv
      · intro h0
        refine Fin.ext ?_
        rw [TauCeti.cyclicShiftPerm_symm_apply_val, h0, zero_add,
          Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
    by_cases hi0 : (i : ℕ) = 0
    · rw [ite_eq_left hi0, hiff.mpr hi0, Function.update_self, mul_comm]
    · rw [ite_eq_right hi0, Function.update_of_ne (mt hiff.mp hi0), one_mul]
  simp only [isMonomialCode_iff, TauCeti.isConstacyclicCode_iff, hlin]

/-- A linear code `C` is monomial wrt `a` iff `C ∈ (simpleMonomialLin a).invtSubmodule`. -/
theorem isMonomialCode_iff_mem_invtSubmodule {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R} {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode a C ↔ C ∈ (simpleMonomialLin a).invtSubmodule := by
  rw [isMonomialCode_iff, Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]

/-- A linear code `C` is monomial wrt `a` iff `C.map (simpleMonomialLin a) ≤ C`. -/
theorem isMonomialCode_iff_map_le {R : Type*} [CommRing R] {n : ℕ}
    {a : Fin n → R} {C : TauCeti.LinearCode R (Fin n)} :
    IsMonomialCode a C ↔ C.map (simpleMonomialLin a) ≤ C := by
  rw [isMonomialCode_iff_mem_invtSubmodule, Module.End.mem_invtSubmodule_iff_map_le]

end MonomialCodeDefs

/-! ### Characteristic polynomial restriction and direct sums -/

section InvariantCharpoly

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- If `U` is a `Φ`-invariant subspace, the characteristic polynomial of `Φ.restrict hU`
divides the characteristic polynomial of `Φ`. -/
theorem charpoly_restrict_dvd (Φ : Module.End F V) {U : Submodule F V}
    (hU : U ∈ Φ.invtSubmodule) :
    (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)).charpoly ∣
      Φ.charpoly := by
  refine ⟨(U.mapQ U Φ ((Module.End.mem_invtSubmodule Φ).mp hU)).charpoly, ?_⟩
  exact LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U Φ
    ((Module.End.mem_invtSubmodule Φ).mp hU)

/-- Signed characteristic polynomial divisibility on an invariant subspace. -/
theorem signedCharpoly_restrict_dvd (Φ : Module.End F V) {U : Submodule F V}
    (hU : U ∈ Φ.invtSubmodule) :
    signedCharpoly (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)) ∣
      signedCharpoly Φ := by
  obtain ⟨q, hq⟩ := charpoly_restrict_dvd Φ hU
  rw [signedCharpoly_def, signedCharpoly_def]
  refine ⟨(-1 : F[X]) ^ (Module.finrank F V - Module.finrank F U) * q, ?_⟩
  have hle : Module.finrank F U ≤ Module.finrank F V := Submodule.finrank_le U
  calc
    (-1 : F[X]) ^ Module.finrank F V * Φ.charpoly
        = (-1 : F[X]) ^ (Module.finrank F U + (Module.finrank F V - Module.finrank F U)) *
            ((Φ.restrict
                ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)).charpoly * q) := by
          rw [Nat.add_sub_cancel' hle, hq]
    _ = ((-1 : F[X]) ^ Module.finrank F U *
            (Φ.restrict
              ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)).charpoly) *
          ((-1 : F[X]) ^ (Module.finrank F V - Module.finrank F U) * q) := by
          rw [pow_add]
          ring

/-- If `V = U ⊕ W` with both `U` and `W` `Φ`-invariant, then
`Φ.charpoly = (Φ.restrict hU).charpoly * (Φ.restrict hW).charpoly`. -/
theorem charpoly_eq_charpoly_restrict_mul_of_isCompl (Φ : Module.End F V) {U W : Submodule F V}
    (hUW : IsCompl U W) (hU : U ∈ Φ.invtSubmodule) (hW : W ∈ Φ.invtSubmodule) :
    Φ.charpoly =
      (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)).charpoly *
        (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hW)).charpoly := by
  have hquot := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ U Φ
    ((Module.End.mem_invtSubmodule Φ).mp hU)
  rw [hquot]
  congr 1
  let e : W ≃ₗ[F] (V ⧸ U) := (U.quotientEquivOfIsCompl W hUW).symm
  have hconj :
      e.conj (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hW)) =
        U.mapQ U Φ ((Module.End.mem_invtSubmodule Φ).mp hU) := by
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨w, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have hew : ∀ x : W, e x = U.mkQ (x : V) := fun x ↦ by
      have hlm := congrArg (fun f : W →ₗ[F] V ⧸ U ↦ f x)
        (Submodule.toLinearMap_symm_quotientEquivOfIsCompl (p := U) (q := W) hUW)
      exact hlm
    simp only [hew, Submodule.mkQ_apply, Submodule.mapQ_apply]
    rfl
  rw [← hconj, LinearEquiv.charpoly_conj]

/-- Signed characteristic polynomial multiplicativity for a `Φ`-invariant direct sum `V = U ⊕ W`. -/
theorem signedCharpoly_eq_signedCharpoly_restrict_mul_of_isCompl (Φ : Module.End F V)
    {U W : Submodule F V} (hUW : IsCompl U W) (hU : U ∈ Φ.invtSubmodule)
    (hW : W ∈ Φ.invtSubmodule) :
    signedCharpoly Φ =
      signedCharpoly
          (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hU)) *
        signedCharpoly
          (Φ.restrict ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem Φ).mp hW)) := by
  have hdim : Module.finrank F V = Module.finrank F U + Module.finrank F W := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
    exact hsum
  rw [signedCharpoly_def, signedCharpoly_def, signedCharpoly_def,
    charpoly_eq_charpoly_restrict_mul_of_isCompl Φ hUW hU hW, hdim, pow_add]
  ring

end InvariantCharpoly

/-! ### Minimal invariant subspaces and irreducible factor decomposition -/

section MinimalInvariant

private lemma restrict_aeval_coe {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {U : Submodule R M} (hU : ∀ x ∈ U, f x ∈ U) (p : R[X]) (u : U) :
    (aeval (f.restrict hU) p u : M) = aeval f p (u : M) := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hq, hr]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, Submodule.coe_smul_of_tower]
    congr 1
    clear c
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      exact congrArg f ih

private lemma toLin'_aeval {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    Matrix.toLin' (aeval M p) = aeval (Matrix.toLin' M) p := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      map_smul, Matrix.toLin'_pow]

private lemma minpoly_eq_charpoly_of_squarefree_charpoly {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (f : Module.End F V) (hsq : Squarefree f.charpoly) :
    minpoly F f = f.charpoly := by
  by_cases h0 : Module.finrank F V = 0
  · have hdeg0 : f.charpoly.natDegree = 0 := by rw [LinearMap.charpoly_natDegree, h0]
    have hchar1 : f.charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic f) hdeg0
    have hdvd1 : minpoly F f ∣ 1 := hchar1 ▸ LinearMap.minpoly_dvd_charpoly f
    have hmin1 : minpoly F f = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (minpoly.monic (LinearMap.isIntegral f))
        (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdvd1))
    exact hmin1.trans hchar1.symm
  · have hpow := LinearMap.charpoly_dvd_minpoly_pow f
    have hdvd : f.charpoly ∣ minpoly F f := (hsq.dvd_pow_iff_dvd h0).mp hpow
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (LinearMap.charpoly_monic f) (minpoly.monic (LinearMap.isIntegral f)) hdvd
      (Polynomial.natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly f)
        (LinearMap.charpoly_monic f).ne_zero)

/-- The subspace `W_p = ker(p(Φ_a))` of `Fin n → R` annihilated by `p(simpleMonomialLin a)`. -/
noncomputable def minimalInvariantSubspace {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (p : R[X]) : Submodule R (Fin n → R) :=
  LinearMap.ker (aeval (simpleMonomialLin a) p)

/-- Defining equation for `minimalInvariantSubspace`. -/
theorem minimalInvariantSubspace_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (p : R[X]) :
    minimalInvariantSubspace a p = LinearMap.ker (aeval (simpleMonomialLin a) p) := by rfl

/-- Membership characterization for `minimalInvariantSubspace`. -/
@[simp, grind =]
theorem mem_minimalInvariantSubspace_iff {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (p : R[X]) (v : Fin n → R) :
    v ∈ minimalInvariantSubspace a p ↔ aeval (simpleMonomialLin a) p v = 0 := by
  rw [minimalInvariantSubspace_def, LinearMap.mem_ker]

/-- `minimalInvariantSubspace a p` is `simpleMonomialLin a`-invariant. -/
theorem minimalInvariantSubspace_mem_invtSubmodule {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (p : R[X]) :
    minimalInvariantSubspace a p ∈ (simpleMonomialLin a).invtSubmodule := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro w hw
  rw [mem_minimalInvariantSubspace_iff] at hw ⊢
  have hcomm : Commute (simpleMonomialLin a) (aeval (simpleMonomialLin a) p) := by
    simpa only [aeval_X] using (Commute.all (X : R[X]) p).map (aeval (simpleMonomialLin a))
  calc
    aeval (simpleMonomialLin a) p (simpleMonomialLin a w)
        = (aeval (simpleMonomialLin a) p * simpleMonomialLin a) w := rfl
    _ = (simpleMonomialLin a * aeval (simpleMonomialLin a) p) w := by rw [← hcomm.eq]
    _ = simpleMonomialLin a (aeval (simpleMonomialLin a) p w) := rfl
    _ = 0 := by rw [hw, map_zero]

/-- For a polynomial `p` and an invariant subspace `Z ∈ Φ.invtSubmodule`, `Z ⊓ W_p` is
`Φ`-invariant. -/
theorem inter_minimalInvariantSubspace_mem_invtSubmodule {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) {Z : Submodule R (Fin n → R)} (hZ : Z ∈ (simpleMonomialLin a).invtSubmodule)
    (p : R[X]) :
    Z ⊓ minimalInvariantSubspace a p ∈ (simpleMonomialLin a).invtSubmodule :=
  Module.End.invtSubmodule.inf_mem hZ (minimalInvariantSubspace_mem_invtSubmodule a p)

/-- The canonical finset of distinct monic irreducible factors of `X ^ n - C (∏ i, a i)`
over `F`. -/
noncomputable def monomialIrreducibleFactors {F : Type*} [Field F] {n : ℕ} (a : Fin n → F) :
    Finset F[X] := by
  classical
  exact (UniqueFactorizationMonoid.normalizedFactors (X ^ n - C (∏ i : Fin n, a i))).toFinset

/-- Membership characterization for `monomialIrreducibleFactors` when `n ≥ 1`. -/
@[simp, grind =]
theorem mem_monomialIrreducibleFactors_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (p : F[X]) :
    p ∈ monomialIrreducibleFactors a ↔
      Irreducible p ∧ p.Monic ∧ p ∣ X ^ n - C (∏ i : Fin n, a i) := by
  classical
  dsimp only [monomialIrreducibleFactors]
  rw [Multiset.mem_toFinset]
  exact Polynomial.mem_normalizedFactors_iff (monic_X_pow_sub_C _ (NeZero.ne n)).ne_zero

/-- Over a field `F` with `(n : F) ≠ 0` and `∀ i, a i ≠ 0`, `X ^ n - C (∏ i, a i)` is separable,
hence `monomialIrreducibleFactors a` consists of pairwise coprime monic irreducible polynomials
whose product equals `X ^ n - C (∏ i, a i)`. -/
theorem monomialIrreducibleFactors_spec {F : Type*} [Field F] {n : ℕ} (a : Fin n → F)
    (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0) :
    (∀ p ∈ monomialIrreducibleFactors a, p.Monic ∧ Irreducible p) ∧
      ((monomialIrreducibleFactors a : Set F[X]).Pairwise IsCoprime) ∧
      ∏ p ∈ monomialIrreducibleFactors a, p = X ^ n - C (∏ i : Fin n, a i) := by
  classical
  have hc_ne : (∏ i : Fin n, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact hn (by simp)
  have hsep : (X ^ n - C (∏ i : Fin n, a i) : F[X]).Separable :=
    Polynomial.separable_X_pow_sub_C _ hn hc_ne
  have hsq : Squarefree (X ^ n - C (∏ i : Fin n, a i) : F[X]) := hsep.squarefree
  have hnodup :
      (UniqueFactorizationMonoid.normalizedFactors
        (X ^ n - C (∏ i : Fin n, a i) : F[X])).Nodup :=
    UniqueFactorizationMonoid.normalizedFactors_nodup hsq.isRadical
  have hmon_prod : (X ^ n - C (∏ i : Fin n, a i) : F[X]).Monic :=
    monic_X_pow_sub_C _ hn_pos.ne'
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hmem_mon : ∀ p ∈ monomialIrreducibleFactors a, p.Monic ∧ Irreducible p := by
    intro p hp
    rw [mem_monomialIrreducibleFactors_iff] at hp
    exact ⟨hp.2.1, hp.1⟩
  have hcop : (monomialIrreducibleFactors a : Set F[X]).Pairwise IsCoprime := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, mem_monomialIrreducibleFactors_iff] at hp hq
    let f : F[X] := X ^ n - C (∏ i : Fin n, a i)
    let pf : f.Factors := ⟨p, hp⟩
    let qf : f.Factors := ⟨q, hq⟩
    exact Polynomial.Factors.isCoprime (fun h ↦ hpq (congrArg Subtype.val h) : pf ≠ qf)
  have hprod : ∏ p ∈ monomialIrreducibleFactors a, p = X ^ n - C (∏ i : Fin n, a i) := by
    have hfin_mon : (∏ p ∈ monomialIrreducibleFactors a, p).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun p hp ↦ (hmem_mon p hp).1
    have hassoc : Associated (∏ p ∈ monomialIrreducibleFactors a, p)
        (X ^ n - C (∏ i : Fin n, a i)) := by
      dsimp only [monomialIrreducibleFactors]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr (by convert hnodup)]
      exact UniqueFactorizationMonoid.prod_normalizedFactors hmon_prod.ne_zero
    exact Polynomial.eq_of_monic_of_associated hfin_mon hmon_prod hassoc
  exact ⟨hmem_mon, hcop, hprod⟩

private lemma aeval_simpleMonomialLin_eq_zero_of_prod {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (s : Finset F[X])
    (hs_prod : ∏ p ∈ s, p = X ^ n - C (∏ i : Fin n, a i)) :
    aeval (simpleMonomialLin a) (∏ p ∈ s, p) = 0 := by
  rw [hs_prod]
  refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
  rw [map_sub, map_pow, aeval_X, aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    LinearMap.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
  rw [simpleMonomialLin_def, ← Matrix.toLin'_pow, simpleMonomialMatrix_pow_self,
    Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- For any invariant subspace `Z` of `simpleMonomialLin a` and pairwise coprime factor set `s`
with `∏ p ∈ s, p = X ^ n - C (∏ i, a i)`, `Z = ⨆ p ∈ s, (Z ⊓ W_p)`. -/
theorem biSup_inter_minimalInvariantSubspace_eq {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (s : Finset F[X])
    (hcop : (s : Set F[X]).Pairwise IsCoprime)
    (hs_prod : ∏ p ∈ s, p = X ^ n - C (∏ i : Fin n, a i))
    {Z : Submodule F (Fin n → F)} (hZ : Z ∈ (simpleMonomialLin a).invtSubmodule) :
    (⨆ p ∈ s, Z ⊓ minimalInvariantSubspace a p) = Z := by
  have hZ' : ∀ x ∈ Z, simpleMonomialLin a x ∈ Z :=
    (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp hZ
  let ΦZ : Module.End F Z := (simpleMonomialLin a).restrict hZ'
  have haeval_Z : aeval ΦZ (∏ p ∈ s, p) = 0 := by
    refine LinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
    have h0 : aeval (simpleMonomialLin a) (∏ p ∈ s, p) z = 0 := by
      rw [aeval_simpleMonomialLin_eq_zero_of_prod a s hs_prod, LinearMap.zero_apply]
    change (aeval ΦZ (∏ p ∈ s, p) ⟨z, hz⟩ : Fin n → F) = (0 : Fin n → F)
    rw [restrict_aeval_coe hZ', h0]
  have hker_top : LinearMap.ker (aeval ΦZ (∏ p ∈ s, p)) = ⊤ := by
    rw [haeval_Z, LinearMap.ker_zero]
  have hdecomp : LinearMap.ker (aeval ΦZ (∏ p ∈ s, p)) =
      ⨆ p ∈ s, LinearMap.ker (aeval ΦZ p) :=
    ΦZ.ker_aeval_prod_eq_biSup_of_pairwise_isCoprime s id hcop
  rw [hker_top] at hdecomp
  refine le_antisymm (iSup₂_le fun p _ ↦ inf_le_left) fun z hz ↦ ?_
  have hz_mem : (⟨z, hz⟩ : Z) ∈ ⨆ p ∈ s, LinearMap.ker (aeval ΦZ p) := by
    rw [← hdecomp]; trivial
  have hmap :
      (⨆ p ∈ s, LinearMap.ker (aeval ΦZ p)).map Z.subtype =
        ⨆ p ∈ s, (Z ⊓ minimalInvariantSubspace a p) := by
    simp_rw [Submodule.map_iSup]
    refine biSup_congr fun p _ ↦ ?_
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
      Submodule.mem_inf, mem_minimalInvariantSubspace_iff]
    constructor
    · rintro ⟨w, hw, hw0, rfl⟩
      refine ⟨hw, ?_⟩
      have h0 := congrArg Subtype.val hw0
      rwa [restrict_aeval_coe hZ'] at h0
    · rintro ⟨hxZ, hx0⟩
      refine ⟨x, hxZ, Subtype.ext ?_, rfl⟩
      change (aeval ΦZ p ⟨x, hxZ⟩ : Fin n → F) = (0 : Fin n → F)
      rw [restrict_aeval_coe hZ', hx0]
  have hz_mapped : z ∈ (⨆ p ∈ s, LinearMap.ker (aeval ΦZ p)).map Z.subtype :=
    ⟨⟨z, hz⟩, hz_mem, rfl⟩
  rwa [hmap] at hz_mapped

/-- Direct-sum independence of `{Z ⊓ W_p | p ∈ s}` for any invariant subspace `Z`. -/
theorem iSupIndep_inter_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (s : Finset F[X])
    (hcop : (s : Set F[X]).Pairwise IsCoprime) (Z : Submodule F (Fin n → F)) :
    iSupIndep fun p : s ↦ Z ⊓ minimalInvariantSubspace a p.1 := by
  have hind := (simpleMonomialLin a).iSupIndep_ker_aeval_of_pairwise_isCoprime s id hcop
  exact hind.mono fun p ↦ inf_le_right

/-- Full-space direct sum `F^n = ⨁_{p ∈ s} W_p`. -/
theorem biSup_minimalInvariantSubspace_eq_top {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (s : Finset F[X])
    (hcop : (s : Set F[X]).Pairwise IsCoprime)
    (hs_prod : ∏ p ∈ s, p = X ^ n - C (∏ i : Fin n, a i)) :
    (⨆ p ∈ s, minimalInvariantSubspace a p) = ⊤ := by
  have h := biSup_inter_minimalInvariantSubspace_eq a s hcop hs_prod
    (Module.End.invtSubmodule.top_mem (simpleMonomialLin a))
  simpa only [top_inf_eq] using h

/-- Direct-sum independence of `{W_p | p ∈ s}`. -/
theorem iSupIndep_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (s : Finset F[X])
    (hcop : (s : Set F[X]).Pairwise IsCoprime) :
    iSupIndep fun p : s ↦ minimalInvariantSubspace a p.1 :=
  (simpleMonomialLin a).iSupIndep_ker_aeval_of_pairwise_isCoprime s id hcop

/-- Dimension of `W_p`: when `∀ i, a i ≠ 0` (`n ≥ 1`) and `p ∣ X ^ n - C (∏ i, a i)`,
`dim_F(W_p) = deg(p)`. -/
theorem finrank_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {p : F[X]}
    (hp : p ∣ X ^ n - C (∏ i : Fin n, a i)) :
    Module.finrank F (minimalInvariantSubspace a p) = p.natDegree := by
  rw [minimalInvariantSubspace_def]
  refine (isCyclicEnd_simpleMonomialLin a ha).finrank_ker_aeval_eq_natDegree ?_
  rwa [minpoly_simpleMonomialLin a ha]

/-- Characteristic polynomial of `Φ_a` restricted to `W_p` equals `p` when `p` is monic and
irreducible dividing `X ^ n - C (∏ i, a i)`. -/
theorem charpoly_restrict_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {p : F[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p)
    (hp : p ∣ X ^ n - C (∏ i : Fin n, a i)) :
    ((simpleMonomialLin a).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
          (minimalInvariantSubspace_mem_invtSubmodule a p))).charpoly =
      p := by
  let hW := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
    (minimalInvariantSubspace_mem_invtSubmodule a p)
  let ΦW := (simpleMonomialLin a).restrict hW
  have haeval : aeval ΦW p = 0 := by
    refine LinearMap.ext fun ⟨w, hw⟩ ↦ Subtype.ext ?_
    rw [mem_minimalInvariantSubspace_iff] at hw
    change (aeval ΦW p ⟨w, hw⟩ : Fin n → F) = (0 : Fin n → F)
    rw [restrict_aeval_coe hW, hw]
  have hdvd_min : minpoly F ΦW ∣ p := minpoly.dvd F ΦW haeval
  have hfin : Module.finrank F (minimalInvariantSubspace a p) = p.natDegree :=
    finrank_minimalInvariantSubspace a ha hp
  have hpos_deg : 0 < p.natDegree := hp_irr.natDegree_pos
  have : Nontrivial (minimalInvariantSubspace a p) :=
    Module.nontrivial_of_finrank_pos (hfin ▸ hpos_deg)
  have hmin_ne_one : minpoly F ΦW ≠ 1 := by
    intro h1
    have h0 := minpoly.aeval F ΦW
    rw [h1, map_one] at h0
    exact one_ne_zero h0
  have hmin_eq : minpoly F ΦW = p := by
    rcases hp_irr.dvd_iff.mp hdvd_min with hu | hassoc
    · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero
        (minpoly.monic (LinearMap.isIntegral ΦW)) (Polynomial.natDegree_eq_zero_of_isUnit hu))
        hmin_ne_one
    · exact Polynomial.eq_of_monic_of_associated (minpoly.monic (LinearMap.isIntegral ΦW))
        hp_mon hassoc.symm
  have hmin_dvd_char : minpoly F ΦW ∣ ΦW.charpoly := LinearMap.minpoly_dvd_charpoly ΦW
  have hchar_deg : ΦW.charpoly.natDegree = p.natDegree := by
    rw [LinearMap.charpoly_natDegree, hfin]
  have hchar_mon : ΦW.charpoly.Monic := LinearMap.charpoly_monic ΦW
  rw [hmin_eq] at hmin_dvd_char
  obtain ⟨q, hq⟩ := hmin_dvd_char
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hq
    exact hchar_mon.ne_zero hq
  have hdeg_sum : ΦW.charpoly.natDegree = p.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hp_mon.ne_zero hq_ne]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hq_mon : q.Monic := by
    have hlead := congrArg Polynomial.leadingCoeff hq
    rw [hchar_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at hlead
    exact hlead.symm
  have hq_one : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg0
  rw [hq, hq_one, mul_one]

/-- Signed characteristic polynomial of `Φ_a` restricted to `W_p`. -/
theorem signedCharpoly_restrict_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {p : F[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p)
    (hp : p ∣ X ^ n - C (∏ i : Fin n, a i)) :
    signedCharpoly ((simpleMonomialLin a).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
          (minimalInvariantSubspace_mem_invtSubmodule a p))) =
      (-1 : F[X]) ^ p.natDegree * p := by
  rw [signedCharpoly_def, finrank_minimalInvariantSubspace a ha hp,
    charpoly_restrict_minimalInvariantSubspace a ha hp_mon hp_irr hp]

/-- Minimality of `W_p`: no nonzero proper invariant subspace is contained in `W_p` when `p` is
irreducible dividing `X ^ n - C (∏ i, a i)`. -/
theorem isMinimal_invtSubmodule_minimalInvariantSubspace {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) {p : F[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p)
    (hp : p ∣ X ^ n - C (∏ i : Fin n, a i)) {W : Submodule F (Fin n → F)}
    (hW : W ∈ (simpleMonomialLin a).invtSubmodule) (hW_ne : W ≠ ⊥)
    (hW_le : W ≤ minimalInvariantSubspace a p) :
    W = minimalInvariantSubspace a p := by
  let hWp := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
    (minimalInvariantSubspace_mem_invtSubmodule a p)
  let ΦWp : Module.End F (minimalInvariantSubspace a p) := (simpleMonomialLin a).restrict hWp
  let Wsub : Submodule F (minimalInvariantSubspace a p) :=
    W.comap (minimalInvariantSubspace a p).subtype
  have hWsub_inv : Wsub ∈ ΦWp.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro ⟨w, hw⟩ hwm
    exact (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp hW w hwm
  have hWsub_ne : Wsub ≠ ⊥ := by
    intro hbot
    apply hW_ne
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_mem : (⟨w, hW_le hw⟩ : minimalInvariantSubspace a p) ∈ Wsub := hw
    rw [hbot, Submodule.mem_bot] at hw_mem
    exact congrArg Subtype.val hw_mem
  have : Nontrivial Wsub := Submodule.nontrivial_iff_ne_bot.mpr hWsub_ne
  have hdvd := charpoly_restrict_dvd ΦWp hWsub_inv
  rw [charpoly_restrict_minimalInvariantSubspace a ha hp_mon hp_irr hp] at hdvd
  let hΨ := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem ΦWp).mp hWsub_inv
  have hdeg_pos : 0 < (ΦWp.restrict hΨ).charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_pos
  have hnonunit : ¬IsUnit (ΦWp.restrict hΨ).charpoly := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rcases hp_irr.dvd_iff.mp hdvd with hu | hassoc
  · exact absurd hu hnonunit
  · have hchar_eq : (ΦWp.restrict hΨ).charpoly = p :=
      Polynomial.eq_of_monic_of_associated (LinearMap.charpoly_monic (ΦWp.restrict hΨ))
        hp_mon hassoc.symm
    have hfin_Wsub : Module.finrank F Wsub = p.natDegree := by
      rw [← LinearMap.charpoly_natDegree (ΦWp.restrict hΨ), hchar_eq]
    have hmap_eq : Wsub.map (minimalInvariantSubspace a p).subtype = W := by
      rw [Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hW_le)]
    have hfin_W : Module.finrank F W = p.natDegree := by
      rw [← hmap_eq, Submodule.finrank_map_subtype_eq, hfin_Wsub]
    refine Submodule.eq_of_le_of_finrank_eq hW_le ?_
    rw [hfin_W, finrank_minimalInvariantSubspace a ha hp]

end MinimalInvariant

/-! ### Decomposition of invariant subspaces and monomial codes -/

section CodeDecomposition

private lemma neZero_of_nat_cast_ne_zero {F : Type*} [Field F] {n : ℕ} (hn : (n : F) ≠ 0) :
    NeZero n := ⟨fun h0 ↦ hn (by simp [h0])⟩

/-- Every invariant subspace `U` of `simpleMonomialLin a` (`(n : F) ≠ 0`, `∀ i, a i ≠ 0`)
equals the direct sum of the minimal invariant subspaces `W_p` contained in `U`. -/
theorem exists_subset_supIndep_biSup_eq_of_mem_invtSubmodule {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {U : Submodule F (Fin n → F)} (hU : U ∈ (simpleMonomialLin a).invtSubmodule) :
    ∃ t ⊆ monomialIrreducibleFactors a,
      iSupIndep (fun p : t ↦ minimalInvariantSubspace a p.1) ∧
      ⨆ p ∈ t, minimalInvariantSubspace a p = U := by
  classical
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  obtain ⟨hf_irr, hcop, hprod⟩ := monomialIrreducibleFactors_spec a hn ha
  let t : Finset F[X] := (monomialIrreducibleFactors a).filter fun p ↦
    minimalInvariantSubspace a p ≤ U
  refine ⟨t, Finset.filter_subset _ _, ?_, ?_⟩
  · exact iSupIndep_minimalInvariantSubspace a t (hcop.mono (Finset.filter_subset _ _))
  · have hdecomp := biSup_inter_minimalInvariantSubspace_eq a (monomialIrreducibleFactors a) hcop
      hprod hU
    rw [← hdecomp]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_le := (Finset.mem_filter.mp hp).2
      have hinf : U ⊓ minimalInvariantSubspace a p = minimalInvariantSubspace a p :=
        inf_of_le_right hp_le
      rw [← hinf]
      exact le_biSup (fun q ↦ U ⊓ minimalInvariantSubspace a q) hp_mem
    · refine iSup₂_le fun p hp ↦ ?_
      have hmin_inv := inter_minimalInvariantSubspace_mem_invtSubmodule a hU p
      by_cases hbot : U ⊓ minimalInvariantSubspace a p = ⊥
      · rw [hbot]; exact bot_le
      · have hp_dvd : p ∣ X ^ n - C (∏ i : Fin n, a i) := by
          rw [← hprod]
          exact Finset.dvd_prod_of_mem _ hp
        have heq := isMinimal_invtSubmodule_minimalInvariantSubspace a ha
          (hf_irr p hp).1 (hf_irr p hp).2 hp_dvd hmin_inv hbot inf_le_right
        have hp_le : minimalInvariantSubspace a p ≤ U := by
          rw [← heq]; exact inf_le_left
        have hp_t : p ∈ t := Finset.mem_filter.mpr ⟨hp, hp_le⟩
        rw [heq]
        exact le_biSup (fun q ↦ minimalInvariantSubspace a q) hp_t

/-- The finset of monic irreducible factors `p` of `X ^ n - C (∏ i, a i)` whose minimal invariant
subspace `W_p` lies in `C`. -/
noncomputable def codeIrreducibleFactors {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (C : TauCeti.LinearCode F (Fin n)) : Finset F[X] := by
  classical
  exact (monomialIrreducibleFactors a).filter fun p ↦ minimalInvariantSubspace a p ≤ C

/-- Membership characterization for `codeIrreducibleFactors`. -/
@[simp, grind =]
theorem mem_codeIrreducibleFactors_iff {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (C : TauCeti.LinearCode F (Fin n)) (p : F[X]) :
    p ∈ codeIrreducibleFactors a C ↔
      p ∈ monomialIrreducibleFactors a ∧ minimalInvariantSubspace a p ≤ C := by
  classical
  dsimp only [codeIrreducibleFactors]
  exact Finset.mem_filter

/-- Inclusion `codeIrreducibleFactors a C ⊆ monomialIrreducibleFactors a`. -/
theorem codeIrreducibleFactors_subset {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (C : TauCeti.LinearCode F (Fin n)) :
    codeIrreducibleFactors a C ⊆ monomialIrreducibleFactors a := by
  classical
  dsimp only [codeIrreducibleFactors]
  exact Finset.filter_subset _ _

/-- The monic annihilator/generator polynomial `g(x) = ∏_{p ∈ codeIrreducibleFactors a C} p` of a
monomial code `C`. -/
noncomputable def codeAnnihilatorPoly {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (C : TauCeti.LinearCode F (Fin n)) : F[X] :=
  ∏ p ∈ codeIrreducibleFactors a C, p

/-- Defining equation for `codeAnnihilatorPoly`. -/
theorem codeAnnihilatorPoly_def {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (C : TauCeti.LinearCode F (Fin n)) :
    codeAnnihilatorPoly a C = ∏ p ∈ codeIrreducibleFactors a C, p := by rfl

/-- Every monomial code `C` (`(n : F) ≠ 0`, `∀ i, a i ≠ 0`) decomposes as the internal direct
sum `C = ⨁_{p ∈ codeIrreducibleFactors a C} W_p`. -/
theorem isMonomialCode_biSup_codeIrreducibleFactors {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    iSupIndep (fun p : codeIrreducibleFactors a C ↦ minimalInvariantSubspace a p.1) ∧
      ⨆ p ∈ codeIrreducibleFactors a C, minimalInvariantSubspace a p = C := by
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  obtain ⟨hf_irr, hcop, hprod⟩ := monomialIrreducibleFactors_spec a hn ha
  have hC_inv := isMonomialCode_iff_mem_invtSubmodule.mp hC
  refine ⟨iSupIndep_minimalInvariantSubspace a _ (hcop.mono (codeIrreducibleFactors_subset a C)),
    ?_⟩
  have hdecomp := biSup_inter_minimalInvariantSubspace_eq a (monomialIrreducibleFactors a) hcop
    hprod hC_inv
  have hsub_eq : (⨆ p ∈ codeIrreducibleFactors a C, minimalInvariantSubspace a p) =
      ⨆ p ∈ monomialIrreducibleFactors a, C ⊓ minimalInvariantSubspace a p := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun p hp ↦ ?_
      obtain ⟨hp_mem, hp_le⟩ := (mem_codeIrreducibleFactors_iff a C p).mp hp
      rw [← inf_of_le_right hp_le]
      exact le_biSup (fun q ↦ C ⊓ minimalInvariantSubspace a q) hp_mem
    · refine iSup₂_le fun p hp ↦ ?_
      have hmin_inv := inter_minimalInvariantSubspace_mem_invtSubmodule a hC_inv p
      by_cases hbot : C ⊓ minimalInvariantSubspace a p = ⊥
      · rw [hbot]; exact bot_le
      · have hp_dvd : p ∣ X ^ n - Polynomial.C (∏ i : Fin n, a i) := by
          rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp
        have heq := isMinimal_invtSubmodule_minimalInvariantSubspace a ha (hf_irr p hp).1
          (hf_irr p hp).2 hp_dvd hmin_inv hbot inf_le_right
        have hp_t : p ∈ codeIrreducibleFactors a C :=
          (mem_codeIrreducibleFactors_iff a C p).mpr ⟨hp, heq ▸ inf_le_left⟩
        rw [heq]
        exact le_biSup (fun q ↦ minimalInvariantSubspace a q) hp_t
  exact hsub_eq.trans hdecomp

/-- Dimension formula: `dim_F(C) = ∑_{p ∈ codeIrreducibleFactors a C} deg(p)` and equals
`natDegree (codeAnnihilatorPoly a C)`. -/
theorem finrank_monomialCode {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    Module.finrank F C = ∑ p ∈ codeIrreducibleFactors a C, p.natDegree ∧
      Module.finrank F C = (codeAnnihilatorPoly a C).natDegree := by
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  obtain ⟨hf_irr, _, hprod⟩ := monomialIrreducibleFactors_spec a hn ha
  obtain ⟨hind, hsup⟩ := isMonomialCode_biSup_codeIrreducibleFactors a hn ha hC
  have hbi : (⨆ p : codeIrreducibleFactors a C, minimalInvariantSubspace a p.1) = C := by
    simpa only [iSup_subtype'] using hsup
  have hfin_eq : Module.finrank F C =
      ∑ p : codeIrreducibleFactors a C, Module.finrank F (minimalInvariantSubspace a p.1) := by
    have hsum_iSup := TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind
    rw [hbi] at hsum_iSup
    exact hsum_iSup
  have hsum : Module.finrank F C = ∑ p ∈ codeIrreducibleFactors a C, p.natDegree := by
    rw [hfin_eq, ← Finset.sum_coe_sort (codeIrreducibleFactors a C)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hp_mem := ((mem_codeIrreducibleFactors_iff a C p.1).mp p.2).1
    have hp_dvd : p.1 ∣ X ^ n - Polynomial.C (∏ i : Fin n, a i) := by
      rw [← hprod]; exact Finset.dvd_prod_of_mem _ hp_mem
    exact finrank_minimalInvariantSubspace a ha hp_dvd
  have hdeg : (codeAnnihilatorPoly a C).natDegree =
      ∑ p ∈ codeIrreducibleFactors a C, p.natDegree := by
    rw [codeAnnihilatorPoly_def]
    refine Polynomial.natDegree_prod _ _ fun p hp ↦ ?_
    exact (hf_irr p ((mem_codeIrreducibleFactors_iff a C p).mp hp).1).2.ne_zero
  exact ⟨hsum, hsum.trans hdeg.symm⟩

/-- Kernel characterization of a monomial code:
`C = LinearMap.ker (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C))`. -/
theorem monomialCode_eq_ker_aeval {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    C = LinearMap.ker (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C)) := by
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  obtain ⟨_, hcop, _⟩ := monomialIrreducibleFactors_spec a hn ha
  obtain ⟨_, hsup⟩ := isMonomialCode_biSup_codeIrreducibleFactors a hn ha hC
  have hker := (simpleMonomialLin a).ker_aeval_prod_eq_biSup_of_pairwise_isCoprime
    (codeIrreducibleFactors a C) id (hcop.mono (codeIrreducibleFactors_subset a C))
  dsimp only [id_eq] at hker
  rw [codeAnnihilatorPoly_def, hker]
  exact hsup.symm

/-- Linear-map membership characterization of a monomial code via its annihilator polynomial. -/
theorem mem_monomialCode_iff_aeval_eq_zero {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) (c : Fin n → F) :
    c ∈ C ↔ aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C) c = 0 := by
  conv_lhs => rw [monomialCode_eq_ker_aeval a hn ha hC]
  exact LinearMap.mem_ker

/-- Matrix-vector membership characterization `c ∈ C ↔ g(A) *ᵥ c = 0`. -/
theorem mem_monomialCode_iff_mulVec_aeval_eq_zero {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) (c : Fin n → F) :
    c ∈ C ↔ (aeval (simpleMonomialMatrix a) (codeAnnihilatorPoly a C)) *ᵥ c = 0 := by
  rw [mem_monomialCode_iff_aeval_eq_zero a hn ha hC, simpleMonomialLin_def, ← toLin'_aeval,
    Matrix.toLin'_apply]

/-- The monic characteristic polynomial of `simpleMonomialLin a` restricted to `C` equals
`codeAnnihilatorPoly a C`. -/
theorem charpoly_restrict_monomialCode {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    ((simpleMonomialLin a).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
          (isMonomialCode_iff_mem_invtSubmodule.mp hC))).charpoly =
      codeAnnihilatorPoly a C := by
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  let hC_inv := isMonomialCode_iff_mem_invtSubmodule.mp hC
  let hC_sub := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp hC_inv
  let ΦC := (simpleMonomialLin a).restrict hC_sub
  have hcoe_aeval : aeval ΦC (codeAnnihilatorPoly a C) = 0 := by
    refine LinearMap.ext fun ⟨c, hc⟩ ↦ Subtype.ext ?_
    have hc0 := (mem_monomialCode_iff_aeval_eq_zero a hn ha hC c).mp hc
    change (aeval ΦC (codeAnnihilatorPoly a C) ⟨c, hc⟩ : Fin n → F) = (0 : Fin n → F)
    rw [restrict_aeval_coe hC_sub, hc0]
  have hchar_dvd : ΦC.charpoly ∣ codeAnnihilatorPoly a C := by
    have haeval_min : minpoly F ΦC ∣ codeAnnihilatorPoly a C := minpoly.dvd F ΦC hcoe_aeval
    have hchar_dvd_full : ΦC.charpoly ∣ (simpleMonomialLin a).charpoly :=
      charpoly_restrict_dvd (simpleMonomialLin a) hC_inv
    rw [simpleMonomialLin_def, Matrix.charpoly_toLin', charpoly_simpleMonomialMatrix a ha]
      at hchar_dvd_full
    have hsq : Squarefree ΦC.charpoly := by
      have hsep : (X ^ n - Polynomial.C (∏ i : Fin n, a i) : F[X]).Separable :=
        Polynomial.separable_X_pow_sub_C _ hn (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
      exact hsep.squarefree.squarefree_of_dvd hchar_dvd_full
    have hsplit : minpoly F ΦC = ΦC.charpoly :=
      minpoly_eq_charpoly_of_squarefree_charpoly ΦC hsq
    rwa [← hsplit]
  have hmon_g : (codeAnnihilatorPoly a C).Monic := by
    obtain ⟨hf_irr, _, _⟩ := monomialIrreducibleFactors_spec a hn ha
    rw [codeAnnihilatorPoly_def]
    exact Polynomial.monic_prod_of_monic _ _ fun p hp ↦
      (hf_irr p ((mem_codeIrreducibleFactors_iff a C p).mp hp).1).1
  have hdeg_char : ΦC.charpoly.natDegree = (codeAnnihilatorPoly a C).natDegree := by
    rw [LinearMap.charpoly_natDegree, (finrank_monomialCode a hn ha hC).2]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (LinearMap.charpoly_monic ΦC) hmon_g
    hchar_dvd hdeg_char.symm.le).symm

/-- Signed characteristic polynomial of `simpleMonomialLin a` restricted to `C`. -/
theorem signedCharpoly_restrict_monomialCode {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    signedCharpoly ((simpleMonomialLin a).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
          (isMonomialCode_iff_mem_invtSubmodule.mp hC))) =
      (-1 : F[X]) ^ Module.finrank F C * codeAnnihilatorPoly a C := by
  rw [signedCharpoly_def, charpoly_restrict_monomialCode a hn ha hC]

/-- `codeAnnihilatorPoly a C` equals the minimal polynomial of `simpleMonomialLin a` restricted to
`C`, and has minimal degree among all nonzero polynomials annihilating `C`. -/
theorem minpoly_restrict_monomialCode {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    minpoly F ((simpleMonomialLin a).restrict
        ((Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp
          (isMonomialCode_iff_mem_invtSubmodule.mp hC))) =
      codeAnnihilatorPoly a C ∧
    ∀ e : F[X], e ≠ 0 → (∀ c ∈ C, aeval (simpleMonomialLin a) e c = 0) →
      codeAnnihilatorPoly a C ∣ e ∧ (codeAnnihilatorPoly a C).natDegree ≤ e.natDegree := by
  have : NeZero n := neZero_of_nat_cast_ne_zero hn
  let hC_inv := isMonomialCode_iff_mem_invtSubmodule.mp hC
  let hC_sub := (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem (simpleMonomialLin a)).mp hC_inv
  let ΦC := (simpleMonomialLin a).restrict hC_sub
  have hchar := charpoly_restrict_monomialCode a hn ha hC
  have hsep : (X ^ n - Polynomial.C (∏ i : Fin n, a i) : F[X]).Separable :=
    Polynomial.separable_X_pow_sub_C _ hn (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i)
  have hchar_dvd_full : ΦC.charpoly ∣ (simpleMonomialLin a).charpoly :=
    charpoly_restrict_dvd (simpleMonomialLin a) hC_inv
  rw [simpleMonomialLin_def, Matrix.charpoly_toLin', charpoly_simpleMonomialMatrix a ha]
    at hchar_dvd_full
  have hsq : Squarefree ΦC.charpoly := hsep.squarefree.squarefree_of_dvd hchar_dvd_full
  have hmin_eq_char : minpoly F ΦC = ΦC.charpoly :=
    minpoly_eq_charpoly_of_squarefree_charpoly ΦC hsq
  have hmin_eq : minpoly F ΦC = codeAnnihilatorPoly a C := hmin_eq_char.trans hchar
  refine ⟨hmin_eq, ?_⟩
  intro e he_ne he_ann
  have haeval_e : aeval ΦC e = 0 := by
    refine LinearMap.ext fun ⟨c, hc⟩ ↦ Subtype.ext ?_
    change (aeval ΦC e ⟨c, hc⟩ : Fin n → F) = (0 : Fin n → F)
    rw [restrict_aeval_coe hC_sub, he_ann c hc]
  have hdvd : codeAnnihilatorPoly a C ∣ e := by
    rw [← hmin_eq]
    exact minpoly.dvd F ΦC haeval_e
  exact ⟨hdvd, Polynomial.natDegree_le_of_dvd hdvd he_ne⟩

/-- Parity-check rank formula: `rank(g(A)) = n - dim_F(C)` for a monomial code `C`. -/
theorem rank_aeval_monomialCode_poly {F : Type*} [Field F] {n : ℕ}
    (a : Fin n → F) (hn : (n : F) ≠ 0) (ha : ∀ i, a i ≠ 0)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsMonomialCode a C) :
    Module.finrank F (LinearMap.range (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C))) =
        n - Module.finrank F C ∧
      Matrix.rank (aeval (simpleMonomialMatrix a) (codeAnnihilatorPoly a C)) =
        n - Module.finrank F C := by
  have hker := monomialCode_eq_ker_aeval a hn ha hC
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C))
  rw [Module.finrank_fin_fun, ← hker] at hrk
  have hfin_range :
      Module.finrank F (LinearMap.range (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C))) =
        n - Module.finrank F C := by
    omega
  have hmat_rank : Matrix.rank (aeval (simpleMonomialMatrix a) (codeAnnihilatorPoly a C)) =
      Module.finrank F
        (LinearMap.range (aeval (simpleMonomialLin a) (codeAnnihilatorPoly a C))) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n)),
      Matrix.toLin_eq_toLin', toLin'_aeval, ← simpleMonomialLin_def]
  exact ⟨hfin_range, hmat_rank.trans hfin_range⟩

end CodeDecomposition

/-! ### Corrected Example 1 over `ZMod 5` -/

section Example1

/-- Concrete `4 × 4` simple monomial matrix `simpleMonomialMatrix ![3, 4, 3, 1]` over `ZMod 5`.
-/
def example1Matrix : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  simpleMonomialMatrix ![3, 4, 3, 1]

/-- Defining equation for `example1Matrix`. -/
theorem example1Matrix_def :
    example1Matrix = simpleMonomialMatrix ![3, 4, 3, 1] := by rfl

private lemma ex1_ha : ∀ i : Fin 4, (![3, 4, 3, 1] : Fin 4 → ZMod 5) i ≠ 0 := by
  intro i; fin_cases i <;> decide

private lemma ex1_prod : (∏ i : Fin 4, (![3, 4, 3, 1] : Fin 4 → ZMod 5) i) = 1 := by decide

private lemma ex1_v1_ne : (![1, 2, 2, 4] : Fin 4 → ZMod 5) ≠ 0 := by decide

private lemma ex1_v2_ne : (![1, 1, 3, 3] : Fin 4 → ZMod 5) ≠ 0 := by decide

private lemma ex1_zmod5_5 : (5 : ZMod 5) = 0 := by decide

/-- Characteristic polynomial of `example1Matrix` over `ZMod 5`:
`charpoly = X^4 - 1 = (X + 1)(X + 2)(X + 3)(X + 4)`. -/
theorem example1_charpoly :
    example1Matrix.charpoly = X ^ 4 - 1 ∧
      example1Matrix.charpoly = (X + 1) * (X + 2) * (X + 3) * (X + 4) := by
  have hchar : example1Matrix.charpoly = X ^ 4 - 1 := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [example1Matrix_def, charpoly_simpleMonomialMatrix (![3, 4, 3, 1] : Fin 4 → ZMod 5) ex1_ha,
      ex1_prod, map_one]
  refine ⟨hchar, ?_⟩
  rw [hchar]
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    change ((5 : ℕ) : (ZMod 5)[X]) = 0
    rw [← map_natCast Polynomial.C, show ((5 : ℕ) : ZMod 5) = 0 from ex1_zmod5_5, map_zero]
  calc
    (X ^ 4 - 1 : (ZMod 5)[X])
        = X ^ 4 - 1 + 5 * (2 * X ^ 3 + 7 * X ^ 2 + 10 * X + 5) := by
          rw [h5, zero_mul, add_zero]
    _ = (X + 1) * (X + 2) * (X + 3) * (X + 4) := by ring

/-- The corrected 2-dimensional monomial code `ker(A + I) ⊔ ker(A + 2I) = ker(A^2 + 3A + 2I)`
over `ZMod 5` for `example1Matrix`, spanned by `(1, 2, 2, 4)` and `(1, 1, 3, 3)`. -/
theorem example1_code_eq :
    let Φ : Module.End (ZMod 5) (Fin 4 → ZMod 5) := Matrix.toLin' example1Matrix
    let W₁ := LinearMap.ker (aeval Φ (X + 1 : (ZMod 5)[X]))
    let W₂ := LinearMap.ker (aeval Φ (X + 2 : (ZMod 5)[X]))
    let C := LinearMap.ker (aeval Φ (X ^ 2 + 3 * X + 2 : (ZMod 5)[X]))
    W₁ = Submodule.span (ZMod 5) {![1, 2, 2, 4]} ∧
      W₂ = Submodule.span (ZMod 5) {![1, 1, 3, 3]} ∧
      C = W₁ ⊔ W₂ ∧
      C = Submodule.span (ZMod 5) {![1, 2, 2, 4], ![1, 1, 3, 3]} ∧
      Module.finrank (ZMod 5) C = 2 := by
  intro Φ W₁ W₂ C
  have hΦ_eq : Φ = simpleMonomialLin (![3, 4, 3, 1] : Fin 4 → ZMod 5) := by
    rw [show Φ = Matrix.toLin' example1Matrix from rfl, example1Matrix_def, simpleMonomialLin_def]
  have hv₁ : ![1, 2, 2, 4] ∈ W₁ := by
    rw [LinearMap.mem_ker]
    ext i
    rw [map_add, aeval_X, map_one, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
      hΦ_eq, simpleMonomialLin_apply]
    fin_cases i <;> decide
  have hv₂ : ![1, 1, 3, 3] ∈ W₂ := by
    rw [LinearMap.mem_ker]
    ext i
    have h2 : (2 : (ZMod 5)[X]) = Polynomial.C (2 : ZMod 5) := (Polynomial.C_ofNat 2).symm
    rw [h2, map_add, aeval_X, aeval_C, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hΦ_eq, simpleMonomialLin_apply]
    fin_cases i <;> decide
  have hmul : (X ^ 2 + 3 * X + 2 : (ZMod 5)[X]) = (X + 1) * (X + 2) := by ring
  have hcop : IsCoprime (X + 1 : (ZMod 5)[X]) (X + 2) := ⟨-1, 1, by ring⟩
  have hC_sup : C = W₁ ⊔ W₂ := by
    change LinearMap.ker (aeval Φ (X ^ 2 + 3 * X + 2 : (ZMod 5)[X])) = W₁ ⊔ W₂
    rw [hmul, Φ.ker_aeval_mul_eq_sup_of_isCoprime hcop]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmin : minpoly (ZMod 5) Φ = X ^ 4 - 1 := by
    have heq := minpoly_simpleMonomialLin (![3, 4, 3, 1] : Fin 4 → ZMod 5) ex1_ha
    rw [ex1_prod, map_one] at heq
    rwa [hΦ_eq]
  have hcyc : Φ.IsCyclicEnd := by
    rw [hΦ_eq]
    exact isCyclicEnd_simpleMonomialLin (![3, 4, 3, 1] : Fin 4 → ZMod 5) ex1_ha
  have hdvd1 : (X + 1 : (ZMod 5)[X]) ∣ minpoly (ZMod 5) Φ := by
    rw [hmin]
    exact ⟨(X + 2) * (X + 3) * (X + 4), by
      have hf := example1_charpoly.2
      rw [example1_charpoly.1] at hf
      rw [hf]; ring⟩
  have hdvd2 : (X + 2 : (ZMod 5)[X]) ∣ minpoly (ZMod 5) Φ := by
    rw [hmin]
    exact ⟨(X + 1) * (X + 3) * (X + 4), by
      have hf := example1_charpoly.2
      rw [example1_charpoly.1] at hf
      rw [hf]; ring⟩
  have h1c : (X + 1 : (ZMod 5)[X]) = X + Polynomial.C 1 := by rw [map_one]
  have h2c : (X + 2 : (ZMod 5)[X]) = X + Polynomial.C 2 := by rw [Polynomial.C_ofNat 2]
  have hdim1 : Module.finrank (ZMod 5) W₁ = 1 := by
    dsimp only [W₁]
    rw [hcyc.finrank_ker_aeval_eq_natDegree hdvd1, h1c, Polynomial.natDegree_X_add_C]
  have hdim2 : Module.finrank (ZMod 5) W₂ = 1 := by
    dsimp only [W₂]
    rw [hcyc.finrank_ker_aeval_eq_natDegree hdvd2, h2c, Polynomial.natDegree_X_add_C]
  have hW₁ : W₁ = Submodule.span (ZMod 5) {![1, 2, 2, 4]} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₁) ?_).symm
    rw [finrank_span_singleton ex1_v1_ne, hdim1]
  have hW₂ : W₂ = Submodule.span (ZMod 5) {![1, 1, 3, 3]} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₂) ?_).symm
    rw [finrank_span_singleton ex1_v2_ne, hdim2]
  have hC_span : C = Submodule.span (ZMod 5) {![1, 2, 2, 4], ![1, 1, 3, 3]} := by
    rw [hC_sup, hW₁, hW₂, Submodule.span_insert, sup_comm]
  have hdvd12 : (X ^ 2 + 3 * X + 2 : (ZMod 5)[X]) ∣ minpoly (ZMod 5) Φ := by
    rw [hmin, hmul]
    exact ⟨(X + 3) * (X + 4), by
      have hf := example1_charpoly.2
      rw [example1_charpoly.1] at hf
      rw [hf]; ring⟩
  have hdimC : Module.finrank (ZMod 5) C = 2 := by
    dsimp only [C]
    rw [hcyc.finrank_ker_aeval_eq_natDegree hdvd12, hmul, h1c, h2c,
      Polynomial.natDegree_mul (Polynomial.X_add_C_ne_zero 1) (Polynomial.X_add_C_ne_zero 2),
      Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_add_C]
  exact ⟨hW₁, hW₂, hC_sup, hC_span, hdimC⟩

end Example1

end Papers.arxiv_2304_00398
