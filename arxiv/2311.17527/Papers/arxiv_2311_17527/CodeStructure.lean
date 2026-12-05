module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Mustapha Najmeddine, Nuh
   Aydin, "On $(n,\sigma)-$equivalence relation between skew constacyclic codes",
   arXiv:2311.17527 (v1), https://arxiv.org/abs/2311.17527. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2311.17527/README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2311_17527.SkewPolynomials
public import Papers.arxiv_2311_17527.SkewShift
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Algebraic Structure of Skew $(\sigma, \lambda)$-Constacyclic Codes

Skew polynomial representation, left-submodule characterization, unique monic right-divisor
generator polynomials, standard basis and dimension `k = n - deg(g)`, generator matrix
`\eqref{eq10}`, and one-to-one correspondence with monic right divisors of `x^n - λ`.

## Main declarations

* `skewPolyToCodeword`, `codewordToSkewPoly`: `F`-linear truncation and embedding between
  `SkewPoly F σ` and `Fin n → F`.
* `SkewQuot`, `skewQuotEquivFin`: the left `F`-vector space quotient
  `SkewPoly F σ ⧸ Ideal.span {X ^ n - C (lam : F)}` and its canonical `F`-linear isomorphism
  onto `Fin n → F`.
* `skewPolyModToCodeword`, `skewConstacyclicCodeOfGenPoly`, `skewGeneratorMatrix`:
  remainder-projection map, generator-polynomial skew constacyclic code, and `k × n` generator
  matrix `\eqref{eq10}`.
* `isSkewConstacyclicCode_iff_exists_leftSubmodule`, `existsUnique_monic_rightDvd_genPoly`,
  `natDegree_le_of_mem_skewConstacyclicCodeOfGenPoly`, `skewCodeBasis`,
  `finrank_skewConstacyclicCodeOfGenPoly`, `isGeneratorMatrix_skewGeneratorMatrix`,
  `rightDvdEquivSkewConstacyclicCode`: the left-submodule characterization and all four items of
  Theorem 1 (`\label{T2.3}`).

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 2, `\label{S2}`,
  lines 207–230):
  * Theorem 1 (`\label{T2.3}`, Almendras–Tironi 2018):
    * Left-ideal / left-submodule characterization:
      `isSkewConstacyclicCode_iff_exists_leftSubmodule`.
    * Item 1 (unique monic right-divisor generator polynomial of least degree):
      `skewConstacyclicCodeOfGenPoly`, `existsUnique_monic_rightDvd_genPoly`,
      `natDegree_le_of_mem_skewConstacyclicCodeOfGenPoly`.
    * Item 2 (basis `{g, x g, ..., x^{k-1} g}` and dimension `k = n - deg(g)`):
      `skewCodeBasisVecs`, `skewCodeBasis`, `finrank_skewConstacyclicCodeOfGenPoly`.
    * Item 3 & equation (4) (`\label{eq10}`, generator matrix `G`):
      `skewGeneratorMatrix`, `skewGeneratorMatrix_row_eq`,
      `isGeneratorMatrix_skewGeneratorMatrix`.
    * Item 4 (one-to-one correspondence with monic right divisors of `x^n - λ`):
      `rightDvdEquivSkewConstacyclicCode`, `skewConstacyclicCodeOfGenPoly_eq_iff_span_eq`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_17527

open TauCeti.OreExtension

/-! ### Skew polynomial to codeword bridge -/

section SkewPolyCodewordBridge

variable {F : Type*} [Semiring F] {σ : F ≃+* F}

/-- The left `F`-linear truncation map `SkewPoly F σ →ₗ[F] (Fin n → F)` extracting the first `n`
left coefficients. -/
def skewPolyToCodeword (n : ℕ) : SkewPoly F σ →ₗ[F] (Fin n → F) where
  toFun f i := coeff f (i : ℕ)
  map_add' f g := funext fun i ↦ coeff_add f g (i : ℕ)
  map_smul' c f := funext fun i ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, coeff_C_mul]

/-- Coordinate evaluation of `skewPolyToCodeword n`. -/
@[simp, grind =]
theorem skewPolyToCodeword_apply (n : ℕ) (f : SkewPoly F σ) (i : Fin n) :
    skewPolyToCodeword n f i = coeff f (i : ℕ) :=
  rfl

/-- The left `F`-linear embedding `(Fin n → F) →ₗ[F] SkewPoly F σ` sending `v` to
`∑ i : Fin n, monomial (i : ℕ) (v i)`. -/
def codewordToSkewPoly {n : ℕ} : (Fin n → F) →ₗ[F] SkewPoly F σ where
  toFun v := ∑ i : Fin n, monomial (i : ℕ) (v i)
  map_add' u v := by
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext m
    simp [coeff_monomial]
  map_smul' c v := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext m
    simp [smul_eq_C_mul, coeff_monomial]

/-- Defining equation for `codewordToSkewPoly`. -/
theorem codewordToSkewPoly_def {n : ℕ} (v : Fin n → F) :
    codewordToSkewPoly (σ := σ) v = ∑ i : Fin n, monomial (i : ℕ) (v i) :=
  rfl

/-- Coefficient evaluation of `codewordToSkewPoly v`. -/
@[simp, grind =]
theorem coeff_codewordToSkewPoly {n : ℕ} (v : Fin n → F) (j : ℕ) :
    coeff (codewordToSkewPoly (σ := σ) v) j = if hj : j < n then v ⟨j, hj⟩ else 0 := by
  rw [codewordToSkewPoly_def, finsetSum_coeff]
  by_cases hj : j < n
  · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j, hj⟩]
    · simp [coeff_monomial]
    · intro i _ hij
      have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp [coeff_monomial, hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hj]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ j := by omega
    simp [coeff_monomial, hne]

/-- Truncating `codewordToSkewPoly v` recovers `v`. -/
@[simp, grind =]
theorem skewPolyToCodeword_codewordToSkewPoly {n : ℕ} (v : Fin n → F) :
    skewPolyToCodeword n (codewordToSkewPoly (σ := σ) v) = v := by
  ext i
  simp

/-- `codewordToSkewPoly` is injective. -/
theorem codewordToSkewPoly_injective {n : ℕ} :
    Function.Injective (codewordToSkewPoly (F := F) (σ := σ) (n := n)) :=
  Function.LeftInverse.injective skewPolyToCodeword_codewordToSkewPoly

/-- `codewordToSkewPoly v = 0` if and only if `v = 0`. -/
@[simp]
theorem codewordToSkewPoly_eq_zero_iff {n : ℕ} (v : Fin n → F) :
    codewordToSkewPoly (σ := σ) v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ codewordToSkewPoly_injective (h.trans (map_zero _).symm), ?_⟩
  rintro rfl
  exact map_zero _

/-- For `v : Fin (m + 1) → F`, `codewordToSkewPoly v` has `natDegree < m + 1`. -/
theorem natDegree_codewordToSkewPoly_lt {m : ℕ} (v : Fin (m + 1) → F) :
    (codewordToSkewPoly (σ := σ) v).natDegree < m + 1 := by
  refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_) (Nat.lt_succ_self m)
  rw [coeff_codewordToSkewPoly, dite_eq_right (by omega)]

/-- For `0 < n` and `v : Fin n → F`, `codewordToSkewPoly v` has `natDegree < n`. -/
theorem natDegree_codewordToSkewPoly_lt_of_pos {n : ℕ} (hn : 0 < n) (v : Fin n → F) :
    (codewordToSkewPoly (σ := σ) v).natDegree < n := by
  cases n with
  | zero => omega
  | succ m => exact natDegree_codewordToSkewPoly_lt v

/-- Any skew polynomial of `natDegree < n` is recovered from its truncation `skewPolyToCodeword n`.
-/
theorem codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt {n : ℕ} {f : SkewPoly F σ}
    (hf : f.natDegree < n) :
    codewordToSkewPoly (σ := σ) (skewPolyToCodeword n f) = f := by
  ext j
  rw [coeff_codewordToSkewPoly]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hf (not_lt.mp hj))).symm

/-- The zero skew polynomial is recovered from its truncation `skewPolyToCodeword n`. -/
theorem codewordToSkewPoly_skewPolyToCodeword_of_eq_zero {n : ℕ} {f : SkewPoly F σ}
    (hf : f = 0) :
    codewordToSkewPoly (σ := σ) (skewPolyToCodeword n f) = f := by
  subst hf
  simp

/-- Coefficient formula for `X ^ m * g` in `SkewPoly F σ`. -/
theorem coeff_X_pow_mul (m : ℕ) (g : SkewPoly F σ) (j : ℕ) :
    coeff ((X : SkewPoly F σ) ^ m * g) j =
      if m ≤ j then (σ^[m]) (coeff g (j - m)) else 0 := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    cases j with
    | zero =>
      rw [skewPoly_coeff_X_mul_zero, ite_eq_right (by omega)]
    | succ k =>
      rw [skewPoly_coeff_X_mul_succ, ih k]
      by_cases hm : m ≤ k
      · rw [ite_eq_left hm, ite_eq_left (by omega),
          Function.iterate_succ_apply' σ m, Nat.succ_sub_succ]
      · rw [ite_eq_right hm, ite_eq_right (by omega), map_zero]

end SkewPolyCodewordBridge

/-! ### Left-submodule quotient `F[x, σ] / <x^n - λ>` and Theorem 1 (`\label{T2.3}`) -/

section SkewQuotient

/-- The left `SkewPoly F σ`-module quotient `SkewPoly F σ ⧸ Ideal.span {X ^ n - C (lam : F)}`. -/
abbrev SkewQuot (F : Type*) [Field F] (σ : F ≃+* F) (n : ℕ) (lam : Fˣ) :=
  SkewPoly F σ ⧸ Ideal.span ({X ^ n - C (lam : F)} : Set (SkewPoly F σ))

variable {F : Type*} [Field F] {σ : F ≃+* F}

/-- Canonical left `F`-linear isomorphism `SkewQuot F σ n lam ≃ₗ[F] (Fin n → F)` for `0 < n`. -/
def skewQuotEquivFin {n : ℕ} (hn : 0 < n) (lam : Fˣ) :
    SkewQuot F σ n lam ≃ₗ[F] (Fin n → F) :=
  (quotSpanEquivFin (X_pow_sub_C_ne_zero (σ := σ) hn (lam : F))).trans
    (LinearEquiv.funCongrLeft F F
      (finCongr (natDegree_X_pow_sub_C (σ := σ) hn (lam : F)).symm))

/-- `(skewQuotEquivFin hn lam).symm v` is the quotient class of `codewordToSkewPoly v`. -/
@[simp]
theorem skewQuotEquivFin_symm_apply {n : ℕ} (hn : 0 < n) (lam : Fˣ) (v : Fin n → F) :
    (skewQuotEquivFin (σ := σ) hn lam).symm v =
      Submodule.Quotient.mk (codewordToSkewPoly (σ := σ) v) := by
  change (quotSpanEquivFin (X_pow_sub_C_ne_zero (σ := σ) hn (lam : F))).symm
    (fun i ↦ v (finCongr (natDegree_X_pow_sub_C (σ := σ) hn (lam : F)) i)) =
      Submodule.Quotient.mk (codewordToSkewPoly (σ := σ) v)
  rw [quotSpanEquivFin_symm_apply]
  congr 1
  rw [codewordToSkewPoly_def]
  exact Fintype.sum_equiv (finCongr (natDegree_X_pow_sub_C (σ := σ) hn (lam : F))) _ _
    (fun _ ↦ rfl)

/-- `skewQuotEquivFin hn lam (Submodule.Quotient.mk f)` is the truncation of the right remainder
of `f` modulo `X ^ n - C (lam : F)`. -/
theorem skewQuotEquivFin_mk {n : ℕ} (hn : 0 < n) (lam : Fˣ) (f : SkewPoly F σ) :
    skewQuotEquivFin (σ := σ) hn lam (Submodule.Quotient.mk f) =
      skewPolyToCodeword n
        (modByUnit f (monic_X_pow_sub_C (σ := σ) hn (lam : F)).isUnit_leadingCoeff) := by
  set hu := (monic_X_pow_sub_C (σ := σ) hn (lam : F)).isUnit_leadingCoeff
  have hmk : (Submodule.Quotient.mk f : SkewQuot F σ n lam) =
      Submodule.Quotient.mk (modByUnit f hu) := by
    rw [Submodule.Quotient.eq]
    have hsub : f - modByUnit f hu = divByUnit f hu * (X ^ n - C (lam : F)) := by
      rw [sub_eq_iff_eq_add, divByUnit_mul_add_modByUnit]
    rw [hsub]
    exact Ideal.mem_span_singleton'.mpr ⟨divByUnit f hu, rfl⟩
  have hrec : codewordToSkewPoly (σ := σ) (skewPolyToCodeword n (modByUnit f hu)) =
      modByUnit f hu := by
    rcases modByUnit_eq_zero_or_natDegree_lt f hu with h0 | hlt
    · exact codewordToSkewPoly_skewPolyToCodeword_of_eq_zero h0
    · rw [natDegree_X_pow_sub_C hn] at hlt
      exact codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt hlt
  conv_lhs => rw [hmk, ← hrec]
  rw [← skewQuotEquivFin_symm_apply hn lam, LinearEquiv.apply_symm_apply]

/-- When `f` is already zero or has `natDegree < n`, `skewQuotEquivFin hn lam` evaluates on
`Submodule.Quotient.mk f` directly via `skewPolyToCodeword n f`. -/
theorem skewQuotEquivFin_mk_of_natDegree_lt {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {f : SkewPoly F σ} (hf : f.natDegree < n) :
    skewQuotEquivFin (σ := σ) hn lam (Submodule.Quotient.mk f) = skewPolyToCodeword n f := by
  have hrec := codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt (σ := σ) hf
  conv_lhs => rw [← hrec, ← skewQuotEquivFin_symm_apply hn lam]
  exact LinearEquiv.apply_symm_apply _ _

private lemma X_mul_codewordToSkewPoly_sub {m : ℕ} (σ : F ≃+* F) (lam : Fˣ)
    (v : Fin (m + 1) → F) :
    (X : SkewPoly F σ) * codewordToSkewPoly (σ := σ) v -
      codewordToSkewPoly (σ := σ) (skewConstacyclicShift F (m + 1) σ lam v) =
        C (σ (v (Fin.last m))) * (X ^ (m + 1) - C (lam : F)) := by
  ext j
  rw [coeff_sub, coeff_C_mul, coeff_sub, X_pow_eq_monomial, coeff_monomial, coeff_C]
  cases j with
  | zero =>
    rw [skewPoly_coeff_X_mul_zero, coeff_codewordToSkewPoly, dite_eq_left (Nat.succ_pos m)]
    have hzero : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
    rw [hzero, skewConstacyclicShift_apply_zero]
    simp [mul_comm]
  | succ k =>
    rw [skewPoly_coeff_X_mul_succ, coeff_codewordToSkewPoly, coeff_codewordToSkewPoly]
    by_cases hk : k < m
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have hsucc : (⟨k + 1, by omega⟩ : Fin (m + 1)) = (⟨k, hk⟩ : Fin m).succ := rfl
      rw [hsucc, skewConstacyclicShift_apply_succ]
      simp [show m ≠ k by omega]
    · by_cases hkm : k = m
      · subst hkm
        rw [dite_eq_left (Nat.lt_succ_self k), dite_eq_right (Nat.lt_irrefl _)]
        simp [Fin.last]
      · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        simp [show m ≠ k by omega]

/-- Left multiplication by `X` in `SkewQuot F σ n lam` corresponds under `skewQuotEquivFin` to
`skewConstacyclicShift F n σ lam`. -/
theorem skewQuotEquivFin_X_smul_symm {n : ℕ} (hn : 0 < n) (lam : Fˣ) (v : Fin n → F) :
    skewQuotEquivFin (σ := σ) hn lam
      ((X : SkewPoly F σ) • (skewQuotEquivFin (σ := σ) hn lam).symm v) =
        skewConstacyclicShift F n σ lam v := by
  cases n with
  | zero => omega
  | succ m =>
    rw [skewQuotEquivFin_symm_apply]
    change skewQuotEquivFin (σ := σ) (Nat.succ_pos m) lam
      (Submodule.Quotient.mk (X * codewordToSkewPoly (σ := σ) v)) = _
    have hmk : (Submodule.Quotient.mk (X * codewordToSkewPoly (σ := σ) v) :
        SkewQuot F σ (m + 1) lam) =
        Submodule.Quotient.mk
          (codewordToSkewPoly (σ := σ) (skewConstacyclicShift F (m + 1) σ lam v)) := by
      rw [Submodule.Quotient.eq, X_mul_codewordToSkewPoly_sub]
      exact Ideal.mem_span_singleton'.mpr ⟨C (σ (v (Fin.last m))), rfl⟩
    rw [hmk, ← skewQuotEquivFin_symm_apply (Nat.succ_pos m) lam, LinearEquiv.apply_symm_apply]

/-- The left `F`-linear map `SkewPoly F σ →ₗ[F] (Fin n → F)` taking a skew polynomial to the
codeword representing its remainder modulo `X ^ n - C (lam : F)`. -/
def skewPolyModToCodeword {n : ℕ} (hn : 0 < n) (lam : Fˣ) :
    SkewPoly F σ →ₗ[F] (Fin n → F) :=
  (skewQuotEquivFin (σ := σ) hn lam).toLinearMap.comp
    ((Submodule.mkQ (Ideal.span ({X ^ n - C (lam : F)} : Set (SkewPoly F σ)))).restrictScalars F)

/-- Evaluation of `skewPolyModToCodeword hn lam` on `f : SkewPoly F σ`. -/
theorem skewPolyModToCodeword_apply {n : ℕ} (hn : 0 < n) (lam : Fˣ) (f : SkewPoly F σ) :
    skewPolyModToCodeword (σ := σ) hn lam f =
      skewQuotEquivFin (σ := σ) hn lam (Submodule.Quotient.mk f) :=
  rfl

/-- `skewPolyModToCodeword hn lam f` is the truncation of the right remainder of `f` modulo
`X ^ n - C (lam : F)`. -/
theorem skewPolyModToCodeword_eq_skewPolyToCodeword_modByUnit {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (f : SkewPoly F σ) :
    skewPolyModToCodeword (σ := σ) hn lam f =
      skewPolyToCodeword n
        (modByUnit f (monic_X_pow_sub_C (σ := σ) hn (lam : F)).isUnit_leadingCoeff) :=
  skewQuotEquivFin_mk hn lam f

/-- On skew polynomials of `natDegree < n`, `skewPolyModToCodeword hn lam` agrees with
`skewPolyToCodeword n`. -/
theorem skewPolyModToCodeword_of_natDegree_lt {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {f : SkewPoly F σ} (hf : f.natDegree < n) :
    skewPolyModToCodeword (σ := σ) hn lam f = skewPolyToCodeword n f :=
  skewQuotEquivFin_mk_of_natDegree_lt hn lam hf

/-- `skewPolyModToCodeword hn lam` is a left inverse to `codewordToSkewPoly`. -/
@[simp]
theorem skewPolyModToCodeword_codewordToSkewPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (v : Fin n → F) :
    skewPolyModToCodeword (σ := σ) hn lam (codewordToSkewPoly (σ := σ) v) = v := by
  rw [skewPolyModToCodeword_of_natDegree_lt hn lam (natDegree_codewordToSkewPoly_lt_of_pos hn v),
    skewPolyToCodeword_codewordToSkewPoly]

/-- `skewPolyModToCodeword hn lam f = 0` if and only if `X ^ n - C (lam : F)` right-divides `f`.
-/
theorem skewPolyModToCodeword_eq_zero_iff_rightDvd {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (f : SkewPoly F σ) :
    skewPolyModToCodeword (σ := σ) hn lam f = 0 ↔
      TauCeti.OreExtension.RightDvd (X ^ n - C (lam : F)) f := by
  rw [skewPolyModToCodeword_apply, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero,
    rightDvd_iff_mem_span]

/-- Left multiplication by `X` under `skewPolyModToCodeword hn lam` is `skewConstacyclicShift`. -/
theorem skewPolyModToCodeword_X_mul {n : ℕ} (hn : 0 < n) (lam : Fˣ) (f : SkewPoly F σ) :
    skewPolyModToCodeword (σ := σ) hn lam (X * f) =
      skewConstacyclicShift F n σ lam (skewPolyModToCodeword (σ := σ) hn lam f) := by
  rw [skewPolyModToCodeword_apply, skewPolyModToCodeword_apply,
    ← skewQuotEquivFin_X_smul_symm hn lam, LinearEquiv.symm_apply_apply]
  rfl

/-- A linear code `K ⊆ F^n` (`0 < n`) is a skew `(σ, lam)`-constacyclic code if and only if it is
the image under `skewQuotEquivFin hn lam` of a left `SkewPoly F σ`-submodule of
`SkewQuot F σ n lam`. -/
theorem isSkewConstacyclicCode_iff_exists_leftSubmodule {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (K : TauCeti.LinearCode F (Fin n)) :
    IsSkewConstacyclicCode σ lam K ↔
      ∃ M : Submodule (SkewPoly F σ) (SkewQuot F σ n lam),
        (M.restrictScalars F).map (skewQuotEquivFin (σ := σ) hn lam).toLinearMap = K := by
  constructor
  · intro hK
    let Kq : Submodule F (SkewQuot F σ n lam) :=
      K.map (skewQuotEquivFin (σ := σ) hn lam).symm.toLinearMap
    let M : Submodule (SkewPoly F σ) (SkewQuot F σ n lam) :=
      { carrier := (Kq : Set (SkewQuot F σ n lam))
        zero_mem' := Kq.zero_mem
        add_mem' := fun hx hy ↦ Kq.add_mem hx hy
        smul_mem' := fun p {x} hx ↦ by
          induction p using induction_on_mul generalizing x with
          | C a =>
            obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
            have hsmul : (C a : SkewPoly F σ) •
                (Submodule.Quotient.mk q : SkewQuot F σ n lam) = a • Submodule.Quotient.mk q := by
              change Submodule.Quotient.mk (C a * q) = a • Submodule.Quotient.mk q
              rw [← smul_eq_C_mul, Submodule.Quotient.mk_smul]
            rw [hsmul]
            exact Kq.smul_mem a hx
          | X =>
            obtain ⟨v, hv, rfl⟩ := hx
            refine ⟨skewConstacyclicShift F n σ lam v, hK v hv, ?_⟩
            simp only [LinearEquiv.coe_coe]
            apply (skewQuotEquivFin (σ := σ) hn lam).injective
            rw [LinearEquiv.apply_symm_apply, skewQuotEquivFin_X_smul_symm]
          | add p₁ p₂ ih₁ ih₂ =>
            rw [add_smul]
            exact Kq.add_mem (ih₁ hx) (ih₂ hx)
          | mul p₁ p₂ ih₁ ih₂ =>
            rw [mul_smul]
            exact ih₁ (ih₂ hx) }
    refine ⟨M, ?_⟩
    ext v
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_coe]
    change (∃ x ∈ Kq, skewQuotEquivFin (σ := σ) hn lam x = v) ↔ v ∈ K
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hw
    · intro hv
      exact ⟨(skewQuotEquivFin (σ := σ) hn lam).symm v, ⟨v, hv, rfl⟩,
        LinearEquiv.apply_symm_apply _ v⟩
  · rintro ⟨M, rfl⟩ v hv
    obtain ⟨x, hx, rfl⟩ := hv
    refine ⟨(X : SkewPoly F σ) • x, M.smul_mem X hx, ?_⟩
    simp only [LinearEquiv.coe_coe]
    conv_lhs => rw [← LinearEquiv.symm_apply_apply (skewQuotEquivFin (σ := σ) hn lam) x]
    exact skewQuotEquivFin_X_smul_symm hn lam _

/-- The skew `(σ, lam)`-constacyclic code `⟨g(x)⟩ ⊆ F^n` generated by `g : SkewPoly F σ`. -/
def skewConstacyclicCodeOfGenPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ) (g : SkewPoly F σ) :
    TauCeti.LinearCode F (Fin n) :=
  ((Ideal.span ({g} : Set (SkewPoly F σ))).restrictScalars F).map
    (skewPolyModToCodeword (σ := σ) hn lam)

/-- Membership in `skewConstacyclicCodeOfGenPoly hn lam g` is representation as
`skewPolyModToCodeword hn lam (q * g)`. -/
theorem mem_skewConstacyclicCodeOfGenPoly_iff {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (g : SkewPoly F σ) (v : Fin n → F) :
    v ∈ skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g ↔
      ∃ q : SkewPoly F σ, skewPolyModToCodeword (σ := σ) hn lam (q * g) = v := by
  simp only [skewConstacyclicCodeOfGenPoly, Submodule.mem_map, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton']
  exact ⟨fun ⟨_, ⟨q, rfl⟩, hq⟩ ↦ ⟨q, hq⟩, fun ⟨q, hq⟩ ↦ ⟨q * g, ⟨q, rfl⟩, hq⟩⟩

/-- For every `g : SkewPoly F σ`, `skewConstacyclicCodeOfGenPoly hn lam g` is a skew
`(σ, lam)`-constacyclic code. -/
theorem isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (g : SkewPoly F σ) :
    IsSkewConstacyclicCode σ lam (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g) := by
  intro v hv
  rw [mem_skewConstacyclicCodeOfGenPoly_iff] at hv ⊢
  obtain ⟨q, rfl⟩ := hv
  exact ⟨X * q, by rw [mul_assoc, skewPolyModToCodeword_X_mul]⟩

/-- When `g` right-divides `X ^ n - C (lam : F)`, the preimage of
`skewConstacyclicCodeOfGenPoly hn lam g` under `skewPolyModToCodeword hn lam` is `Ideal.span {g}`.
-/
theorem comap_skewConstacyclicCodeOfGenPoly_eq_span {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g : SkewPoly F σ} (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) :
    (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g).comap
        (skewPolyModToCodeword (σ := σ) hn lam) =
      (Ideal.span ({g} : Set (SkewPoly F σ))).restrictScalars F := by
  ext p
  simp only [Submodule.mem_comap, mem_skewConstacyclicCodeOfGenPoly_iff,
    Submodule.restrictScalars_mem, ← rightDvd_iff_mem_span]
  constructor
  · rintro ⟨q, hq⟩
    have hzero : skewPolyModToCodeword (σ := σ) hn lam (p - q * g) = 0 := by
      rw [map_sub, hq, sub_self]
    have hdvd_sub : TauCeti.OreExtension.RightDvd (X ^ n - C (lam : F)) (p - q * g) :=
      (skewPolyModToCodeword_eq_zero_iff_rightDvd hn lam _).mp hzero
    obtain ⟨s, hs⟩ := hdvd.trans hdvd_sub
    exact ⟨q + s, by rw [add_mul, ← hs, add_sub_cancel]⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q, rfl⟩

/-- Two right divisors of `X ^ n - C (lam : F)` generate the same skew `(σ, lam)`-constacyclic
code if and only if they generate the same principal left ideal in `SkewPoly F σ`. -/
theorem skewConstacyclicCodeOfGenPoly_eq_iff_span_eq {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g₁ g₂ : SkewPoly F σ}
    (hdvd₁ : TauCeti.OreExtension.RightDvd g₁ (X ^ n - C (lam : F)))
    (hdvd₂ : TauCeti.OreExtension.RightDvd g₂ (X ^ n - C (lam : F))) :
    skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₁ =
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₂ ↔
        Ideal.span ({g₁} : Set (SkewPoly F σ)) = Ideal.span {g₂} := by
  constructor
  · intro heq
    have hcomap :
        (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₁).comap
            (skewPolyModToCodeword (σ := σ) hn lam) =
          (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₂).comap
            (skewPolyModToCodeword (σ := σ) hn lam) := by
      rw [heq]
    rw [comap_skewConstacyclicCodeOfGenPoly_eq_span hn lam hdvd₁,
      comap_skewConstacyclicCodeOfGenPoly_eq_span hn lam hdvd₂] at hcomap
    exact SetLike.ext fun p ↦ SetLike.ext_iff.mp hcomap p
  · intro hspan
    simp only [skewConstacyclicCodeOfGenPoly, hspan]

/-- Two monic right divisors of `X ^ n - C (lam : F)` generate the same skew `(σ, lam)`-constacyclic
code if and only if they are equal. -/
theorem skewConstacyclicCodeOfGenPoly_eq_iff_eq_of_monic {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g₁ g₂ : SkewPoly F σ} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hdvd₁ : TauCeti.OreExtension.RightDvd g₁ (X ^ n - C (lam : F)))
    (hdvd₂ : TauCeti.OreExtension.RightDvd g₂ (X ^ n - C (lam : F))) :
    skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₁ =
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g₂ ↔ g₁ = g₂ := by
  rw [skewConstacyclicCodeOfGenPoly_eq_iff_span_eq hn lam hdvd₁ hdvd₂]
  exact ⟨eq_of_monic_span_singleton_eq hg₁ hg₂, fun h ↦ by rw [h]⟩

/-- Every skew `(σ, lam)`-constacyclic code `K ⊆ F^n` (`0 < n`) is generated by a unique monic skew
polynomial `g : SkewPoly F σ` that right-divides `X ^ n - C (lam : F)`. -/
theorem existsUnique_monic_rightDvd_genPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {K : TauCeti.LinearCode F (Fin n)} (hK : IsSkewConstacyclicCode σ lam K) :
    ∃! g : SkewPoly F σ,
      g.Monic ∧ TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F)) ∧
        skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g = K := by
  obtain ⟨M, rfl⟩ := (isSkewConstacyclicCode_iff_exists_leftSubmodule hn lam K).mp hK
  let f : SkewPoly F σ := X ^ n - C (lam : F)
  let I : Ideal (SkewPoly F σ) := M.comap (Submodule.mkQ (Ideal.span ({f} : Set (SkewPoly F σ))))
  have hf_mem : f ∈ I := by
    change Submodule.Quotient.mk f ∈ M
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self f)]
    exact M.zero_mem
  have hI_ne : I ≠ ⊥ := fun hbot ↦
    X_pow_sub_C_ne_zero (σ := σ) hn (lam : F)
      ((Submodule.mem_bot _).mp (hbot ▸ hf_mem))
  obtain ⟨g, ⟨hg_monic, hI_span⟩, _⟩ := existsUnique_monic_leftIdeal_gen hI_ne
  have hdvd : TauCeti.OreExtension.RightDvd g f :=
    rightDvd_iff_mem_span.mpr (hI_span ▸ hf_mem)
  have hmap_I :
      Submodule.map (Submodule.mkQ (Ideal.span ({f} : Set (SkewPoly F σ)))) I = M :=
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) M
  have hgen :
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g =
        (M.restrictScalars F).map (skewQuotEquivFin (σ := σ) hn lam).toLinearMap := by
    rw [skewConstacyclicCodeOfGenPoly, ← hI_span, ← hmap_I]
    ext v
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mkQ_apply,
      LinearEquiv.coe_coe, skewPolyModToCodeword_apply]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Submodule.Quotient.mk p, ⟨p, hp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
  refine ⟨g, ⟨hg_monic, hdvd, hgen⟩, ?_⟩
  rintro g' ⟨hg'_monic, hdvd', hgen'⟩
  exact (skewConstacyclicCodeOfGenPoly_eq_iff_eq_of_monic hn lam hg'_monic hg_monic hdvd'
    hdvd).mp (hgen'.trans hgen.symm)

/-- If `g` right-divides `X ^ n - C (lam : F)` and `v` is a nonzero codeword in
`skewConstacyclicCodeOfGenPoly hn lam g`, then `g.natDegree < n`,
`skewPolyToCodeword n g ∈ skewConstacyclicCodeOfGenPoly hn lam g`, and
`g.natDegree ≤ (codewordToSkewPoly v).natDegree`. -/
theorem natDegree_le_of_mem_skewConstacyclicCodeOfGenPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g : SkewPoly F σ} (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F)))
    {v : Fin n → F} (hv : v ∈ skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g) (hv0 : v ≠ 0) :
    g.natDegree < n ∧
      skewPolyToCodeword n g ∈ skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g ∧
      g.natDegree ≤ (codewordToSkewPoly (σ := σ) v).natDegree := by
  have hcode_mem : codewordToSkewPoly (σ := σ) v ∈ Ideal.span ({g} : Set (SkewPoly F σ)) := by
    have hmem : skewPolyModToCodeword (σ := σ) hn lam (codewordToSkewPoly (σ := σ) v) ∈
        skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g := by
      rwa [skewPolyModToCodeword_codewordToSkewPoly]
    have hcomap := comap_skewConstacyclicCodeOfGenPoly_eq_span hn lam hdvd
    exact (SetLike.ext_iff.mp hcomap (codewordToSkewPoly (σ := σ) v)).mp hmem
  have hcode_ne : codewordToSkewPoly (σ := σ) v ≠ 0 :=
    mt (codewordToSkewPoly_eq_zero_iff v).mp hv0
  have hdvd_v : TauCeti.OreExtension.RightDvd g (codewordToSkewPoly (σ := σ) v) :=
    rightDvd_iff_mem_span.mpr hcode_mem
  have hdeg_le : g.natDegree ≤ (codewordToSkewPoly (σ := σ) v).natDegree :=
    hdvd_v.natDegree_le hcode_ne
  have hg_lt : g.natDegree < n :=
    lt_of_le_of_lt hdeg_le (natDegree_codewordToSkewPoly_lt_of_pos hn v)
  have hg_mem : skewPolyToCodeword n g ∈ skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g := by
    rw [← skewPolyModToCodeword_of_natDegree_lt hn lam hg_lt]
    rw [mem_skewConstacyclicCodeOfGenPoly_iff]
    exact ⟨1, by rw [one_mul]⟩
  exact ⟨hg_lt, hg_mem, hdeg_le⟩

/-! ### Standard basis, dimension `k = n - deg(g)`, generator matrix, and bijection -/

/-- The `k = n - g.natDegree` basis codewords `{g(x), x g(x), …, x^{k-1} g(x)}` of
`skewConstacyclicCodeOfGenPoly hn lam g` in `Fin n → F`. -/
def skewCodeBasisVecs (σ : F ≃+* F) (n : ℕ) (g : SkewPoly F σ) :
    Fin (n - g.natDegree) → (Fin n → F) :=
  fun r ↦ skewPolyToCodeword n ((X : SkewPoly F σ) ^ (r : ℕ) * g)

private lemma natDegree_X_pow_mul_lt_of_lt {n : ℕ} {g : SkewPoly F σ} (hg : g.Monic)
    {r : ℕ} (hr : r < n - g.natDegree) :
    ((X : SkewPoly F σ) ^ r * g).natDegree < n := by
  have hX : ((X : SkewPoly F σ) ^ r).Monic := monic_X_pow r
  rw [natDegree_mul σ.injective hX.ne_zero hg.ne_zero, natDegree_X_pow]
  omega

/-- Each vector `skewCodeBasisVecs σ n g r` belongs to `skewConstacyclicCodeOfGenPoly hn lam g`.
-/
theorem skewCodeBasisVecs_mem {n : ℕ} (hn : 0 < n) (lam : Fˣ) {g : SkewPoly F σ} (hg : g.Monic)
    (r : Fin (n - g.natDegree)) :
    skewCodeBasisVecs σ n g r ∈ skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g := by
  rw [skewCodeBasisVecs,
    ← skewPolyModToCodeword_of_natDegree_lt hn lam (natDegree_X_pow_mul_lt_of_lt hg r.isLt),
    mem_skewConstacyclicCodeOfGenPoly_iff]
  exact ⟨X ^ (r : ℕ), rfl⟩

/-- The `n - g.natDegree` vectors `skewCodeBasisVecs σ n g` are linearly independent over `F`. -/
theorem linearIndependent_skewCodeBasisVecs {n : ℕ} {g : SkewPoly F σ} (hg : g.Monic) :
    LinearIndependent F (skewCodeBasisVecs σ n g) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let q : SkewPoly F σ := ∑ r : Fin (n - g.natDegree), monomial (r : ℕ) (c r)
  have hsum :
      (∑ r : Fin (n - g.natDegree), c r • skewCodeBasisVecs σ n g r) =
        skewPolyToCodeword n (q * g) := by
    dsimp only [q]
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [skewCodeBasisVecs, ← map_smul, smul_eq_C_mul, ← mul_assoc, C_mul_X_pow_eq_monomial]
  by_cases hq0 : q = 0
  · intro r
    have hcoeff := congrArg (fun p ↦ coeff p (r : ℕ)) hq0
    rw [coeff_zero, finsetSum_coeff, Finset.sum_eq_single r] at hcoeff
    · simpa [coeff_monomial] using hcoeff
    · intro i _ hir
      have hne : (i : ℕ) ≠ (r : ℕ) := fun h ↦ hir (Fin.ext h)
      simp [coeff_monomial, hne]
    · intro hmem
      exact absurd (Finset.mem_univ r) hmem
  · exfalso
    have hq_deg : q.natDegree < n - g.natDegree := by
      have hk_pos : 0 < n - g.natDegree := by
        by_contra hk0
        apply hq0
        dsimp only [q]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have := r.isLt
        omega
      refine lt_of_le_of_lt ((natDegree_le_iff (n := n - g.natDegree - 1)).mpr fun j hj ↦ ?_)
        (by omega)
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have := r.isLt
      have hne : (r : ℕ) ≠ j := by omega
      simp [coeff_monomial, hne]
    have hqg_ne : q * g ≠ 0 := mul_ne_zero_of_injective σ.injective hq0 hg.ne_zero
    have hqg_deg : (q * g).natDegree < n := by
      rw [natDegree_mul σ.injective hq0 hg.ne_zero]
      omega
    have hrec := codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt (σ := σ) hqg_deg
    have hzero : skewPolyToCodeword n (q * g) = 0 := hsum.symm.trans hc
    rw [hzero, map_zero] at hrec
    exact hqg_ne hrec.symm

/-- The `F`-span of `skewCodeBasisVecs σ n g` equals `skewConstacyclicCodeOfGenPoly hn lam g`
whenever `g` is a monic right divisor of `X ^ n - C (lam : F)`. -/
theorem span_skewCodeBasisVecs {n : ℕ} (hn : 0 < n) (lam : Fˣ) {g : SkewPoly F σ} (hg : g.Monic)
    (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) :
    Submodule.span F (Set.range (skewCodeBasisVecs σ n g)) =
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨r, rfl⟩
    exact skewCodeBasisVecs_mem hn lam hg r
  · intro v hv
    rw [mem_skewConstacyclicCodeOfGenPoly_iff] at hv
    obtain ⟨p, rfl⟩ := hv
    obtain ⟨q₀, hq₀⟩ := hdvd
    have hf_ne : (X ^ n - C (lam : F) : SkewPoly F σ) ≠ 0 := X_pow_sub_C_ne_zero hn (lam : F)
    have hq₀_ne : q₀ ≠ 0 := left_ne_zero_of_mul (hq₀ ▸ hf_ne)
    have hq₀_deg : q₀.natDegree = n - g.natDegree := by
      have hdeg := natDegree_mul σ.injective hq₀_ne hg.ne_zero
      rw [← hq₀, natDegree_X_pow_sub_C hn] at hdeg
      omega
    obtain ⟨⟨s, r⟩, ⟨hdiv, hr_deg⟩, _⟩ := rightDivMod_skewPoly σ p q₀ hq₀_ne
    dsimp only at hdiv hr_deg
    have hmod_eq :
        skewPolyModToCodeword (σ := σ) hn lam (p * g) =
          skewPolyModToCodeword (σ := σ) hn lam (r * g) := by
      have hp : p * g = s * (X ^ n - C (lam : F)) + r * g := by
        rw [hdiv, add_mul, mul_assoc, ← hq₀]
      rw [hp, map_add,
        (skewPolyModToCodeword_eq_zero_iff_rightDvd hn lam _).mpr (rightDvd_mul_left s _),
        zero_add]
    rw [hmod_eq]
    rcases hr_deg with rfl | hr_lt
    · simp
    · rw [hq₀_deg] at hr_lt
      have hr_sum :
          r = ∑ i : Fin (n - g.natDegree), monomial (i : ℕ) (coeff r (i : ℕ)) := by
        ext j
        rw [finsetSum_coeff]
        by_cases hj : j < n - g.natDegree
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp [coeff_monomial]
          · intro i _ hij
            have hne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
            simp [coeff_monomial, hne]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr_lt (not_lt.mp hj))]
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
          have := i.isLt
          have hne : (i : ℕ) ≠ j := by omega
          simp [coeff_monomial, hne]
      have hrg_deg : (r * g).natDegree < n := by
        rcases eq_or_ne r 0 with rfl | hr0
        · simpa using hn
        · rw [natDegree_mul σ.injective hr0 hg.ne_zero]
          omega
      rw [skewPolyModToCodeword_of_natDegree_lt hn lam hrg_deg]
      have hrg_expand :
          skewPolyToCodeword n (r * g) =
            ∑ i : Fin (n - g.natDegree), coeff r (i : ℕ) • skewCodeBasisVecs σ n g i := by
        conv_lhs => rw [hr_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, skewCodeBasisVecs]
      rw [hrg_expand]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- The `k = n - g.natDegree` codewords `{g(x), x g(x), …, x^{k-1} g(x)}` form an `F`-basis of
`skewConstacyclicCodeOfGenPoly hn lam g` when `g` is a monic right divisor of
`X ^ n - C (lam : F)`. -/
def skewCodeBasis {n : ℕ} (hn : 0 < n) (lam : Fˣ) {g : SkewPoly F σ} (hg : g.Monic)
    (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) :
    Module.Basis (Fin (n - g.natDegree)) F (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g) :=
  (Module.Basis.span (linearIndependent_skewCodeBasisVecs hg)).map
    (LinearEquiv.ofEq _ _ (span_skewCodeBasisVecs hn lam hg hdvd))

/-- Evaluation of `skewCodeBasis` on `r : Fin (n - g.natDegree)`. -/
@[simp]
theorem skewCodeBasis_apply {n : ℕ} (hn : 0 < n) (lam : Fˣ) {g : SkewPoly F σ} (hg : g.Monic)
    (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) (r : Fin (n - g.natDegree)) :
    (skewCodeBasis hn lam hg hdvd r : Fin n → F) = skewCodeBasisVecs σ n g r := by
  change (Module.Basis.span (linearIndependent_skewCodeBasisVecs hg) r : Fin n → F) = _
  exact congrArg Subtype.val (Module.Basis.span_apply (linearIndependent_skewCodeBasisVecs hg) r)

/-- When `g` is a monic right divisor of `X ^ n - C (lam : F)` (`0 < n`), the dimension of
`skewConstacyclicCodeOfGenPoly hn lam g` over `F` is `n - g.natDegree`. -/
theorem finrank_skewConstacyclicCodeOfGenPoly {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g : SkewPoly F σ} (hg : g.Monic)
    (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) :
    Module.finrank F (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g) = n - g.natDegree := by
  rw [Module.finrank_eq_card_basis (skewCodeBasis hn lam hg hdvd), Fintype.card_fin]

/-- The `(n - g.natDegree) × n` generator matrix associated to `g : SkewPoly F σ`, whose `(r, j)`
entry is `σ^r(g_{j - r})` for `r ≤ j` and `0` otherwise. -/
def skewGeneratorMatrix (σ : F ≃+* F) (n : ℕ) (g : SkewPoly F σ) :
    Matrix (Fin (n - g.natDegree)) (Fin n) F :=
  Matrix.of fun r j ↦
    if (r : ℕ) ≤ (j : ℕ) then (σ^[(r : ℕ)]) (coeff g ((j : ℕ) - (r : ℕ))) else 0

/-- Coordinate evaluation of `skewGeneratorMatrix σ n g`. -/
@[simp, grind =]
theorem skewGeneratorMatrix_apply (σ : F ≃+* F) (n : ℕ) (g : SkewPoly F σ)
    (r : Fin (n - g.natDegree)) (j : Fin n) :
    skewGeneratorMatrix σ n g r j =
      if (r : ℕ) ≤ (j : ℕ) then (σ^[(r : ℕ)]) (coeff g ((j : ℕ) - (r : ℕ))) else 0 :=
  rfl

/-- The `r`-th row of `skewGeneratorMatrix σ n g` equals `skewCodeBasisVecs σ n g r`. -/
theorem skewGeneratorMatrix_row_eq (σ : F ≃+* F) (n : ℕ) (g : SkewPoly F σ)
    (r : Fin (n - g.natDegree)) :
    (skewGeneratorMatrix σ n g).row r = skewCodeBasisVecs σ n g r := by
  ext j
  simp [Matrix.row_apply, skewGeneratorMatrix_apply, skewCodeBasisVecs, coeff_X_pow_mul]

/-- When `g` is a monic right divisor of `X ^ n - C (lam : F)` (`0 < n`),
`skewGeneratorMatrix σ n g` is a generator matrix for `skewConstacyclicCodeOfGenPoly hn lam g`. -/
theorem isGeneratorMatrix_skewGeneratorMatrix {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    {g : SkewPoly F σ} (hg : g.Monic)
    (hdvd : TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F))) :
    (skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g).IsGeneratorMatrix
      (skewGeneratorMatrix σ n g) := by
  have hmat :
      skewGeneratorMatrix σ n g =
        Matrix.of fun r ↦ (skewCodeBasis hn lam hg hdvd r : Fin n → F) := by
    ext r j
    rw [Matrix.of_apply, skewCodeBasis_apply, ← skewGeneratorMatrix_row_eq, Matrix.row_apply]
  rw [hmat]
  exact TauCeti.LinearCode.isGeneratorMatrix_of_basis (skewCodeBasis hn lam hg hdvd)

/-- Canonical bijection between monic right divisors of `X ^ n - C (lam : F)` in `SkewPoly F σ`
and skew `(σ, lam)`-constacyclic codes of length `n` (`0 < n`) over `F`. -/
def rightDvdEquivSkewConstacyclicCode {n : ℕ} (hn : 0 < n) (lam : Fˣ) :
    { g : SkewPoly F σ // g.Monic ∧ TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F)) } ≃
      { K : TauCeti.LinearCode F (Fin n) // IsSkewConstacyclicCode σ lam K } where
  toFun g :=
    ⟨skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g.1,
      isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly hn lam g.1⟩
  invFun K :=
    ⟨(existsUnique_monic_rightDvd_genPoly hn lam K.2).choose,
      (existsUnique_monic_rightDvd_genPoly hn lam K.2).choose_spec.1.1,
      (existsUnique_monic_rightDvd_genPoly hn lam K.2).choose_spec.1.2.1⟩
  left_inv g :=
    Subtype.ext ((existsUnique_monic_rightDvd_genPoly hn lam
      (isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly hn lam g.1)).unique
      (existsUnique_monic_rightDvd_genPoly hn lam
        (isSkewConstacyclicCode_skewConstacyclicCodeOfGenPoly hn lam g.1)).choose_spec.1
      ⟨g.2.1, g.2.2, rfl⟩)
  right_inv K :=
    Subtype.ext (existsUnique_monic_rightDvd_genPoly hn lam K.2).choose_spec.1.2.2

/-- Forward evaluation of `rightDvdEquivSkewConstacyclicCode`. -/
@[simp]
theorem rightDvdEquivSkewConstacyclicCode_apply {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (g : { g : SkewPoly F σ // g.Monic ∧ TauCeti.OreExtension.RightDvd g (X ^ n - C (lam : F)) }) :
    (rightDvdEquivSkewConstacyclicCode hn lam g : TauCeti.LinearCode F (Fin n)) =
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam g.1 :=
  rfl

/-- Inverse evaluation of `rightDvdEquivSkewConstacyclicCode` produces the unique monic right
divisor generating `K`. -/
theorem rightDvdEquivSkewConstacyclicCode_symm_apply {n : ℕ} (hn : 0 < n) (lam : Fˣ)
    (K : { K : TauCeti.LinearCode F (Fin n) // IsSkewConstacyclicCode σ lam K }) :
    skewConstacyclicCodeOfGenPoly (σ := σ) hn lam
      ((rightDvdEquivSkewConstacyclicCode hn lam).symm K).1 = K.1 :=
  (existsUnique_monic_rightDvd_genPoly hn lam K.2).choose_spec.1.2.2

end SkewQuotient

end Papers.arxiv_2311_17527
