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

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2311_17527.CodeStructure
public import TauCeti.InformationTheory.Coding.Tetracode
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four
import TauCeti.InformationTheory.Hamming

/-!
# The $(n, \sigma)$-Equivalence Relation Between Skew Constacyclic Codes

Algebraic theory of the $(n, \sigma)$-equivalence relation on $F^\times$, five-way
characterization and exact class count $\gcd([n]_s, q - 1)$, quotient scaling isometry and
two-sided quotient ring isomorphism, diagonal monomial equivalence between skew
$(\sigma, \lambda)$- and $(\sigma, \mu)$-constacyclic codes, single-class corollaries when
$\gcd([n]_s, q - 1) = 1$, and repaired exponent criterion for skew cyclic equivalence.

## Main declarations

* `skewNormUnits`, `IsSkewNEquiv`, `equivalence_isSkewNEquiv`, `skewNEquivSetoid`,
  `quotientSkewNEquivEquivQuotientGroup`: unit-valued Lam–Leroy skew norm homomorphism and the
  $(n, \sigma)$-equivalence relation on $F^\times$ (Definition 4 and Proposition 2).
* `skewQuotRemMul`, `skewQuotScaleFinEquiv`, `skewQuotScaleMap`, `skewTwoSidedQuot`,
  `twoSidedQuotientScaleRingEquiv`: remainder multiplication on `SkewQuot`, diagonal scaling
  isometry, module/remainder-product intertwining under `lam * N_n(α) = μ`, and the induced
  `RingEquiv` on two-sided quotient rings `SkewPoly F σ ⧸ TwoSidedIdeal.span {X ^ n - C (μ : F)}`.
* `isSkewNEquiv_tfae`, `natCard_quotient_skewNEquivSetoid`,
  `exists_not_assoc_skewQuotRemMul_gf4`: five-way equivalence and class count
  `Nat.gcd (qBracket p s n) (Fintype.card F - 1)` (Theorem 4 `\label{Th.1}`), together with a
  non-associativity witness for `skewQuotRemMul` over `GaloisField 2 2`.
* `cor1_exists_monomialEquivalent_skewConstacyclicCode`, `remark3_equiv_skewCyclicCode`,
  `remark3_equiv_skewNegacyclicCode`, `cor2_isSkewNEquiv_of_coprime`,
  `cor3_equiv_skewCyclicCode_of_coprime`: diagonal monomial equivalence of skew constacyclic
  codes (Corollary 1 `\label{Cor.1}`, Remark 3, Corollary 2, Corollary 3).
* `repaired_prop3_isSkewNEquiv_one`, `repaired_prop3_equiv_skewCyclicCode`,
  `not_prop3_param_gf4`, `not_prop3_code_tetracode`: repaired Proposition 3 using exponent
  `(q - 1) / gcd([n]_s, q - 1)` together with counterexamples over `GaloisField 2 2` and the
  ternary `TauCeti.tetracode` over `ZMod 3`.

## Source correspondence

* `main.tex` (`arXiv:2311.17527v1`, Section 3, `\label{S3}`,
  lines 285–462):
  * Definition 4 (lines 289–291): `IsSkewNEquiv`, `isSkewNEquiv_iff_exists_rightEval_eq_zero`.
  * Proposition 2 (lines 293–309): `equivalence_isSkewNEquiv`, `skewNEquivSetoid`,
    `quotientSkewNEquivEquivQuotientGroup`.
  * Theorem 4 (`\label{Th.1}`, lines 314–336): `isSkewNEquiv_tfae`,
    `natCard_quotient_skewNEquivSetoid`.
  * Corollary 1 (`\label{Cor.1}`, lines 425–434):
    `isSkewConstacyclicCode_map_skewQuotScaleFinEquiv`,
    `map_skewQuotScaleFinEquiv_skewConstacyclicCodeOfGenPoly`,
    `cor1_exists_monomialEquivalent_skewConstacyclicCode`.
  * Remark 3 (lines 436–438): `remark3_isSkewNEquiv_one_iff`,
    `remark3_isSkewNEquiv_neg_one_iff`, `remark3_equiv_skewCyclicCode`,
    `remark3_equiv_skewNegacyclicCode`.
  * Corollary 2 (lines 441–446): `cor2_isSkewNEquiv_of_coprime`.
  * Corollary 3 (lines 448–450): `cor3_equiv_skewCyclicCode_of_coprime`.
  * Proposition 3 (lines 452–460): `repaired_prop3_isSkewNEquiv_one`,
    `repaired_prop3_equiv_skewCyclicCode`, `not_prop3_param_gf4`, `not_prop3_code_tetracode`.

## Formalization notes

* **Theorem 4 (`\label{Th.1}`), Item 2 & Corollary 1 (`\label{Cor.1}`)**: `SkewQuot F σ n μ` is
  not a ring or `F`-algebra in general because `Ideal.span {X ^ n - C (μ : F)}` is only a left
  ideal and remainder multiplication `skewQuotRemMul` is non-associative
  (`exists_not_assoc_skewQuotRemMul_gf4`). `skewQuotScaleMap` is formalized as an `F`-linear
  Hamming-weight isometry intertwining the left `SkewPoly F σ`-action and `skewQuotRemMul`,
  alongside the genuine `RingEquiv` `twoSidedQuotientScaleRingEquiv` on two-sided quotients.
* **Proposition 3**: the source uses `d = gcd([n]_s, q - 1)` instead of
  `d' = (q - 1) / gcd([n]_s, q - 1)`. Repaired in `repaired_prop3_isSkewNEquiv_one` and
  `repaired_prop3_equiv_skewCyclicCode`, with disproofs `not_prop3_param_gf4` and
  `not_prop3_code_tetracode`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_17527

open TauCeti.OreExtension

/-! ### Definition 4 and Proposition 2: `(n, σ)`-equivalence on `Fˣ` -/

section SkewNEquivDefs

variable {F : Type*} [CommRing F]

/-- The `n`-th Lam–Leroy truncated skew norm as a multiplicative homomorphism `Fˣ →* Fˣ` over a
commutative ring `F`. -/
def skewNormUnits (σ : F ≃+* F) (n : ℕ) : Fˣ →* Fˣ where
  toFun α :=
    { val := skewNorm σ (α : F) n
      inv := skewNorm σ (↑α⁻¹ : F) n
      val_inv := by rw [← skewNorm_mul, Units.mul_inv, skewNorm_one_base]
      inv_val := by rw [← skewNorm_mul, Units.inv_mul, skewNorm_one_base] }
  map_one' := Units.ext (skewNorm_one_base σ n)
  map_mul' α β := Units.ext (skewNorm_mul σ (α : F) (β : F) n)

@[simp, grind =]
theorem coe_skewNormUnits (σ : F ≃+* F) (n : ℕ) (α : Fˣ) :
    ((skewNormUnits σ n α : Fˣ) : F) = skewNorm σ (α : F) n :=
  rfl

@[simp]
theorem skewNormUnits_zero (σ : F ≃+* F) (α : Fˣ) :
    skewNormUnits σ 0 α = 1 :=
  Units.ext (skewNorm_zero σ (α : F))

@[simp]
theorem skewNormUnits_one (σ : F ≃+* F) (α : Fˣ) :
    skewNormUnits σ 1 α = α :=
  Units.ext (skewNorm_one σ (α : F))

@[simp]
theorem skewNormUnits_refl (n : ℕ) (α : Fˣ) :
    skewNormUnits (RingEquiv.refl F) n α = α ^ n :=
  Units.ext (skewNorm_refl (α : F) n)

/-- Units `lam, μ : Fˣ` over a commutative ring `F` are **`(n, σ)`-equivalent** (`lam ~_{n,σ} μ`)
if there exists `α : Fˣ` such that `(lam : F) * skewNorm σ (α : F) n = (μ : F)`. -/
def IsSkewNEquiv (n : ℕ) (σ : F ≃+* F) (lam μ : Fˣ) : Prop :=
  ∃ α : Fˣ, (lam : F) * skewNorm σ (α : F) n = (μ : F)

/-- Unfolding `IsSkewNEquiv n σ lam μ`. -/
theorem isSkewNEquiv_iff (n : ℕ) (σ : F ≃+* F) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔ ∃ α : Fˣ, (lam : F) * skewNorm σ (α : F) n = (μ : F) :=
  Iff.rfl

/-- Unit-group form of `IsSkewNEquiv n σ lam μ`. -/
theorem isSkewNEquiv_iff_units (n : ℕ) (σ : F ≃+* F) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔ ∃ α : Fˣ, lam * skewNormUnits σ n α = μ := by
  simp only [IsSkewNEquiv, Units.ext_iff, Units.val_mul, coe_skewNormUnits]

/-- Subgroup-coset form of `IsSkewNEquiv n σ lam μ`: `lam⁻¹ * μ ∈ (skewNormUnits σ n).range`. -/
theorem isSkewNEquiv_iff_mem_range (n : ℕ) (σ : F ≃+* F) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔ lam⁻¹ * μ ∈ (skewNormUnits σ n).range := by
  rw [isSkewNEquiv_iff_units, MonoidHom.mem_range]
  refine exists_congr fun α ↦ ?_
  rw [eq_inv_mul_iff_mul_eq]

/-- Right-root characterization of `IsSkewNEquiv n σ lam μ` in `Fˣ` via Lam–Leroy right
evaluation of `C (lam : F) * X ^ n - C (μ : F)`. -/
theorem isSkewNEquiv_iff_exists_unit_rightEval_eq_zero (n : ℕ) (σ : F ≃+* F) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔
      ∃ α : Fˣ, rightEval σ (α : F) (C (lam : F) * X ^ n - C (μ : F)) = 0 := by
  refine exists_congr fun α ↦ ?_
  rw [rightEval_C_mul_X_pow_sub_C, sub_eq_zero]

/-- Over a field `K` and `0 < n`, `lam` and `μ` are `(n, σ)`-equivalent if and only if
`C (lam : K) * X ^ n - C (μ : K)` has a right root in `K` (necessarily nonzero). -/
theorem isSkewNEquiv_iff_exists_rightEval_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (σ : K ≃+* K) (lam μ : Kˣ) :
    IsSkewNEquiv n σ lam μ ↔
      ∃ α : K, rightEval σ α (C (lam : K) * X ^ n - C (μ : K)) = 0 := by
  rw [isSkewNEquiv_iff_exists_unit_rightEval_eq_zero]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨(α : K), hα⟩
  · rintro ⟨α, hα⟩
    have hα_ne : α ≠ 0 := by
      rintro rfl
      rw [rightEval_C_mul_X_pow_sub_C, skewNorm_zero_base σ hn, mul_zero, zero_sub,
        neg_eq_zero] at hα
      exact μ.ne_zero hα
    exact ⟨Units.mk0 α hα_ne, hα⟩

@[refl]
theorem IsSkewNEquiv.refl (n : ℕ) (σ : F ≃+* F) (lam : Fˣ) :
    IsSkewNEquiv n σ lam lam :=
  ⟨1, by simp⟩

@[symm]
theorem IsSkewNEquiv.symm {n : ℕ} {σ : F ≃+* F} {lam μ : Fˣ}
    (h : IsSkewNEquiv n σ lam μ) : IsSkewNEquiv n σ μ lam := by
  obtain ⟨α, hα⟩ := (isSkewNEquiv_iff_units n σ lam μ).mp h
  rw [isSkewNEquiv_iff_units]
  refine ⟨α⁻¹, ?_⟩
  rw [map_inv, ← hα, mul_assoc, mul_inv_cancel, mul_one]

@[trans]
theorem IsSkewNEquiv.trans {n : ℕ} {σ : F ≃+* F} {lam μ ν : Fˣ}
    (h₁ : IsSkewNEquiv n σ lam μ) (h₂ : IsSkewNEquiv n σ μ ν) :
    IsSkewNEquiv n σ lam ν := by
  obtain ⟨α, hα⟩ := (isSkewNEquiv_iff_units n σ lam μ).mp h₁
  obtain ⟨β, hβ⟩ := (isSkewNEquiv_iff_units n σ μ ν).mp h₂
  rw [isSkewNEquiv_iff_units]
  exact ⟨α * β, by rw [map_mul, ← mul_assoc, hα, hβ]⟩

/-- `IsSkewNEquiv n σ` is an equivalence relation on `Fˣ`. -/
theorem equivalence_isSkewNEquiv (n : ℕ) (σ : F ≃+* F) :
    Equivalence (IsSkewNEquiv (F := F) n σ) where
  refl := IsSkewNEquiv.refl n σ
  symm := IsSkewNEquiv.symm
  trans := IsSkewNEquiv.trans

/-- The `Setoid Fˣ` induced by `(n, σ)`-equivalence. -/
def skewNEquivSetoid (n : ℕ) (σ : F ≃+* F) : Setoid Fˣ where
  r := IsSkewNEquiv n σ
  iseqv := equivalence_isSkewNEquiv n σ

/-- `skewNEquivSetoid n σ` coincides with the left coset relation of `(skewNormUnits σ n).range`.
-/
theorem skewNEquivSetoid_eq_leftRel (n : ℕ) (σ : F ≃+* F) :
    skewNEquivSetoid n σ = QuotientGroup.leftRel (skewNormUnits σ n).range := by
  ext lam μ
  rw [QuotientGroup.leftRel_apply]
  exact isSkewNEquiv_iff_mem_range n σ lam μ

/-- Canonical bijection between `(n, σ)`-equivalence classes in `Fˣ` and left cosets
`Fˣ ⧸ (skewNormUnits σ n).range`. -/
def quotientSkewNEquivEquivQuotientGroup (n : ℕ) (σ : F ≃+* F) :
    Quotient (skewNEquivSetoid n σ) ≃ Fˣ ⧸ (skewNormUnits σ n).range :=
  Equiv.cast (congrArg Quotient (skewNEquivSetoid_eq_leftRel n σ))

end SkewNEquivDefs

/-! ### Quotient scaling map, remainder multiplication, and two-sided quotient ring isomorphism -/

section QuotientScaling

variable {F : Type*} [Field F]

/-- Remainder multiplication on `SkewQuot F σ n lam`: multiplies the canonical degree-`< n`
skew polynomial representatives and reduces modulo `X ^ n - C (lam : F)`. -/
def skewQuotRemMul {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (lam : Fˣ)
    (x y : SkewQuot F σ n lam) : SkewQuot F σ n lam :=
  Submodule.Quotient.mk
    (codewordToSkewPoly (σ := σ) (skewQuotEquivFin (σ := σ) hn lam x) *
      codewordToSkewPoly (σ := σ) (skewQuotEquivFin (σ := σ) hn lam y))

/-- Evaluation of `skewQuotRemMul` on quotient classes of skew polynomials of degree `< n`. -/
theorem skewQuotRemMul_mk_of_natDegree_lt {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (lam : Fˣ)
    {f g : SkewPoly F σ} (hf : f.natDegree < n) (hg : g.natDegree < n) :
    skewQuotRemMul hn σ lam (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (f * g) := by
  simp only [skewQuotRemMul, skewQuotEquivFin_mk_of_natDegree_lt hn lam hf,
    skewQuotEquivFin_mk_of_natDegree_lt hn lam hg,
    codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt hf,
    codewordToSkewPoly_skewPolyToCodeword_of_natDegree_lt hg]

/-- Diagonal monomial equivalence on `Fin n → F` scaling coordinate `i` by `N_i(α)`. -/
def skewQuotScaleFinEquiv (n : ℕ) (σ : F ≃+* F) (α : Fˣ) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  TauCeti.monomialEquiv (fun i : Fin n ↦ skewNormUnits σ (i : ℕ) α) (Equiv.refl (Fin n))

@[simp, grind =]
theorem skewQuotScaleFinEquiv_apply (n : ℕ) (σ : F ≃+* F) (α : Fˣ) (v : Fin n → F) (i : Fin n) :
    skewQuotScaleFinEquiv n σ α v i = skewNorm σ (α : F) (i : ℕ) * v i := by
  simp [skewQuotScaleFinEquiv]

@[simp]
theorem skewQuotScaleFinEquiv_one (n : ℕ) (σ : F ≃+* F) :
    skewQuotScaleFinEquiv n σ 1 = LinearEquiv.refl F (Fin n → F) := by
  ext v i
  simp

theorem skewQuotScaleFinEquiv_mul (n : ℕ) (σ : F ≃+* F) (α β : Fˣ) (v : Fin n → F) :
    skewQuotScaleFinEquiv n σ (α * β) v =
      skewQuotScaleFinEquiv n σ α (skewQuotScaleFinEquiv n σ β v) := by
  ext i
  simp only [skewQuotScaleFinEquiv_apply, Units.val_mul, skewNorm_mul]
  ring

@[simp]
theorem skewQuotScaleFinEquiv_symm (n : ℕ) (σ : F ≃+* F) (α : Fˣ) :
    (skewQuotScaleFinEquiv n σ α).symm = skewQuotScaleFinEquiv n σ α⁻¹ := by
  ext v i
  exact congrFun ((skewQuotScaleFinEquiv n σ α).injective (by
    rw [LinearEquiv.apply_symm_apply]
    ext j
    simp only [skewQuotScaleFinEquiv_apply]
    rw [← mul_assoc, ← skewNorm_mul, Units.mul_inv, skewNorm_one_base, one_mul])) i

/-- `skewQuotScaleFinEquiv` corresponds on truncated polynomials to `skewPolyScaleAlgEquiv σ α`.
-/
theorem skewQuotScaleFinEquiv_skewPolyToCodeword (n : ℕ) (σ : F ≃+* F) (α : Fˣ)
    (f : SkewPoly F σ) :
    skewQuotScaleFinEquiv n σ α (skewPolyToCodeword n f) =
      skewPolyToCodeword n (skewPolyScaleAlgEquiv σ α f) := by
  ext i
  rw [skewQuotScaleFinEquiv_apply, skewPolyToCodeword_apply, skewPolyToCodeword_apply,
    coeff_skewPolyScaleAlgEquiv, mul_comm]

/-- The `F`-linear scaling isomorphism `φ_α : SkewQuot F σ n μ ≃ₗ[F] SkewQuot F σ n lam`
induced by `f(x) ↦ f(α x)` on canonical degree-`< n` representatives. -/
def skewQuotScaleMap {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ) (lam μ : Fˣ) :
    SkewQuot F σ n μ ≃ₗ[F] SkewQuot F σ n lam :=
  (skewQuotEquivFin (σ := σ) hn μ).trans
    ((skewQuotScaleFinEquiv n σ α).trans (skewQuotEquivFin (σ := σ) hn lam).symm)

theorem skewQuotEquivFin_skewQuotScaleMap {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ)
    (lam μ : Fˣ) (x : SkewQuot F σ n μ) :
    skewQuotEquivFin (σ := σ) hn lam (skewQuotScaleMap hn σ α lam μ x) =
      skewQuotScaleFinEquiv n σ α (skewQuotEquivFin (σ := σ) hn μ x) := by
  dsimp only [skewQuotScaleMap, LinearEquiv.trans_apply]
  exact (skewQuotEquivFin (σ := σ) hn lam).apply_symm_apply _

/-- `skewQuotScaleMap` is a Hamming-weight isometry with respect to the coordinate representation
`skewQuotEquivFin`. -/
theorem hammingNorm_skewQuotScaleMap [DecidableEq F] {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ)
    (lam μ : Fˣ) (x : SkewQuot F σ n μ) :
    hammingNorm
        (skewQuotEquivFin (σ := σ) hn lam (skewQuotScaleMap hn σ α lam μ x)) =
      hammingNorm (skewQuotEquivFin (σ := σ) hn μ x) := by
  rw [skewQuotEquivFin_skewQuotScaleMap, skewQuotScaleFinEquiv, TauCeti.hammingNorm_monomialEquiv]

/-- On quotient classes of skew polynomials of degree `< n`, `skewQuotScaleMap` acts directly by
`skewPolyScaleAlgEquiv σ α`. -/
theorem skewQuotScaleMap_mk_of_natDegree_lt {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ)
    (lam μ : Fˣ) {f : SkewPoly F σ} (hf : f.natDegree < n) :
    skewQuotScaleMap hn σ α lam μ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (skewPolyScaleAlgEquiv σ α f) := by
  have hdeg : (skewPolyScaleAlgEquiv σ α f).natDegree < n := by
    rwa [natDegree_skewPolyScaleAlgEquiv]
  apply (skewQuotEquivFin (σ := σ) hn lam).injective
  rw [skewQuotEquivFin_skewQuotScaleMap, skewQuotEquivFin_mk_of_natDegree_lt hn μ hf,
    skewQuotScaleFinEquiv_skewPolyToCodeword, skewQuotEquivFin_mk_of_natDegree_lt hn lam hdeg]

/-- When `(lam : F) * skewNorm σ (α : F) n = (μ : F)`, `skewQuotScaleMap` acts on ALL quotient
classes `Submodule.Quotient.mk f` by `skewPolyScaleAlgEquiv σ α`. -/
theorem skewQuotScaleMap_mk_of_eq {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) (f : SkewPoly F σ) :
    skewQuotScaleMap hn σ α lam μ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (skewPolyScaleAlgEquiv σ α f) := by
  set hu := (monic_X_pow_sub_C (σ := σ) hn (μ : F)).isUnit_leadingCoeff
  let r := modByUnit f hu
  let q := divByUnit f hu
  have hf_eq : f = q * (X ^ n - C (μ : F)) + r := (divByUnit_mul_add_modByUnit f hu).symm
  have hr_deg : r.natDegree < n := by
    rcases modByUnit_eq_zero_or_natDegree_lt f hu with h0 | hlt
    · simpa [r, h0] using hn
    · rwa [natDegree_X_pow_sub_C hn] at hlt
  have hmk_f : (Submodule.Quotient.mk f : SkewQuot F σ n μ) = Submodule.Quotient.mk r := by
    rw [Submodule.Quotient.eq, show f - r = q * (X ^ n - C (μ : F)) by rw [hf_eq]; abel]
    exact Ideal.mem_span_singleton'.mpr ⟨q, rfl⟩
  have hmk_scale :
      (Submodule.Quotient.mk (skewPolyScaleAlgEquiv σ α f) : SkewQuot F σ n lam) =
        Submodule.Quotient.mk (skewPolyScaleAlgEquiv σ α r) := by
    rw [Submodule.Quotient.eq]
    have hsub : skewPolyScaleAlgEquiv σ α f - skewPolyScaleAlgEquiv σ α r =
        (skewPolyScaleAlgEquiv σ α q * C (skewNorm σ (α : F) n)) * (X ^ n - C (lam : F)) := by
      rw [← map_sub, show f - r = q * (X ^ n - C (μ : F)) by rw [hf_eq]; abel, map_mul,
        skewPolyScaleAlgEquiv_X_pow_sub_C σ α n h, mul_assoc]
    rw [hsub]
    exact Ideal.mem_span_singleton'.mpr
      ⟨skewPolyScaleAlgEquiv σ α q * C (skewNorm σ (α : F) n), rfl⟩
  rw [hmk_f, skewQuotScaleMap_mk_of_natDegree_lt hn σ α lam μ hr_deg, hmk_scale]

/-- When `(lam : F) * skewNorm σ (α : F) n = (μ : F)`, `skewQuotScaleMap` intertwines the left
`SkewPoly F σ`-module action via `skewPolyScaleAlgEquiv σ α`. -/
theorem skewQuotScaleMap_smul_of_eq {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) (p : SkewPoly F σ)
    (x : SkewQuot F σ n μ) :
    skewQuotScaleMap hn σ α lam μ (p • x) =
      skewPolyScaleAlgEquiv σ α p • skewQuotScaleMap hn σ α lam μ x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change skewQuotScaleMap hn σ α lam μ (Submodule.Quotient.mk (p * f)) =
    skewPolyScaleAlgEquiv σ α p • skewQuotScaleMap hn σ α lam μ (Submodule.Quotient.mk f)
  rw [skewQuotScaleMap_mk_of_eq hn σ α h (p * f), skewQuotScaleMap_mk_of_eq hn σ α h f, map_mul]
  rfl

/-- When `(lam : F) * skewNorm σ (α : F) n = (μ : F)`, `skewQuotScaleMap` preserves remainder
multiplication `skewQuotRemMul`. -/
theorem skewQuotScaleMap_remMul_of_eq {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) (x y : SkewQuot F σ n μ) :
    skewQuotScaleMap hn σ α lam μ (skewQuotRemMul hn σ μ x y) =
      skewQuotRemMul hn σ lam (skewQuotScaleMap hn σ α lam μ x)
        (skewQuotScaleMap hn σ α lam μ y) := by
  let fx := codewordToSkewPoly (σ := σ) (skewQuotEquivFin (σ := σ) hn μ x)
  let fy := codewordToSkewPoly (σ := σ) (skewQuotEquivFin (σ := σ) hn μ y)
  have hfx_deg : fx.natDegree < n := natDegree_codewordToSkewPoly_lt_of_pos hn _
  have hfy_deg : fy.natDegree < n := natDegree_codewordToSkewPoly_lt_of_pos hn _
  have hx : (Submodule.Quotient.mk fx : SkewQuot F σ n μ) = x := by
    apply (skewQuotEquivFin (σ := σ) hn μ).injective
    rw [skewQuotEquivFin_mk_of_natDegree_lt hn μ hfx_deg, skewPolyToCodeword_codewordToSkewPoly]
  have hy : (Submodule.Quotient.mk fy : SkewQuot F σ n μ) = y := by
    apply (skewQuotEquivFin (σ := σ) hn μ).injective
    rw [skewQuotEquivFin_mk_of_natDegree_lt hn μ hfy_deg, skewPolyToCodeword_codewordToSkewPoly]
  have hsfx_deg : (skewPolyScaleAlgEquiv σ α fx).natDegree < n := by
    rwa [natDegree_skewPolyScaleAlgEquiv]
  have hsfy_deg : (skewPolyScaleAlgEquiv σ α fy).natDegree < n := by
    rwa [natDegree_skewPolyScaleAlgEquiv]
  rw [← hx, ← hy, skewQuotRemMul_mk_of_natDegree_lt hn σ μ hfx_deg hfy_deg,
    skewQuotScaleMap_mk_of_eq hn σ α h (fx * fy),
    skewQuotScaleMap_mk_of_natDegree_lt hn σ α lam μ hfx_deg,
    skewQuotScaleMap_mk_of_natDegree_lt hn σ α lam μ hfy_deg,
    skewQuotRemMul_mk_of_natDegree_lt hn σ lam hsfx_deg hsfy_deg, map_mul]

/-- Conversely, if `skewQuotScaleMap hn σ α lam μ` intertwines the left `SkewPoly F σ`-module
action via `skewPolyScaleAlgEquiv σ α`, then `(lam : F) * skewNorm σ (α : F) n = (μ : F)`. -/
theorem eq_of_skewQuotScaleMap_smul {n : ℕ} (hn : 0 < n) (σ : F ≃+* F) (α : Fˣ) (lam μ : Fˣ)
    (hsmul : ∀ (p : SkewPoly F σ) (x : SkewQuot F σ n μ),
      skewQuotScaleMap hn σ α lam μ (p • x) =
        skewPolyScaleAlgEquiv σ α p • skewQuotScaleMap hn σ α lam μ x) :
    (lam : F) * skewNorm σ (α : F) n = (μ : F) := by
  have h1_deg : (1 : SkewPoly F σ).natDegree < n := by simpa using hn
  have hCμ_deg : (C (μ : F) : SkewPoly F σ).natDegree < n := by simpa using hn
  have hC_deg : (C (skewNorm σ (α : F) n * (lam : F)) : SkewPoly F σ).natDegree < n := by
    rw [natDegree_C]
    exact hn
  have hstep := hsmul (X ^ n) (Submodule.Quotient.mk 1)
  have hlhs_mk :
      (X ^ n : SkewPoly F σ) • (Submodule.Quotient.mk 1 : SkewQuot F σ n μ) =
        Submodule.Quotient.mk (C (μ : F)) := by
    change (Submodule.Quotient.mk (X ^ n * 1) : SkewQuot F σ n μ) =
      Submodule.Quotient.mk (C (μ : F))
    rw [mul_one, Submodule.Quotient.eq]
    exact Ideal.mem_span_singleton_self _
  have hrhs_mk :
      skewPolyScaleAlgEquiv σ α (X ^ n) •
          skewQuotScaleMap hn σ α lam μ (Submodule.Quotient.mk 1) =
        (Submodule.Quotient.mk (C (skewNorm σ (α : F) n * (lam : F))) : SkewQuot F σ n lam) := by
    rw [skewQuotScaleMap_mk_of_natDegree_lt hn σ α lam μ h1_deg, map_one,
      skewPolyScaleAlgEquiv_X_pow]
    change (Submodule.Quotient.mk ((C (skewNorm σ (α : F) n) * X ^ n) * 1) :
      SkewQuot F σ n lam) = Submodule.Quotient.mk (C (skewNorm σ (α : F) n * (lam : F)))
    rw [mul_one, Submodule.Quotient.eq, C_mul, ← mul_sub]
    exact Ideal.mem_span_singleton'.mpr ⟨C (skewNorm σ (α : F) n), rfl⟩
  rw [hlhs_mk, skewQuotScaleMap_mk_of_natDegree_lt hn σ α lam μ hCμ_deg, skewPolyScaleAlgEquiv_C,
    hrhs_mk] at hstep
  have hcoord := congrFun (congrArg (skewQuotEquivFin (σ := σ) hn lam) hstep) ⟨0, hn⟩
  rw [skewQuotEquivFin_mk_of_natDegree_lt hn lam hCμ_deg,
    skewQuotEquivFin_mk_of_natDegree_lt hn lam hC_deg, skewPolyToCodeword_apply,
    skewPolyToCodeword_apply, coeff_C, coeff_C] at hcoord
  simpa [mul_comm] using hcoord.symm

end QuotientScaling

section TwoSidedQuotientScaling

/-- Two-sided quotient ring `SkewPoly F σ ⧸ TwoSidedIdeal.span {X ^ n - C (lam : F)}`. -/
abbrev skewTwoSidedQuot (F : Type*) [Field F] (σ : F ≃+* F) (n : ℕ) (lam : Fˣ) :=
  SkewPoly F σ ⧸ TwoSidedIdeal.span ({X ^ n - C (lam : F)} : Set (SkewPoly F σ))

/-- Unital ring homomorphism on two-sided quotient rings induced by `x ↦ α x` when
`(lam : F) * skewNorm σ (α : F) n = (μ : F)`. -/
def twoSidedQuotScaleHom {F : Type*} [Field F] (σ : F ≃+* F) (α : Fˣ) (n : ℕ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) :
    skewTwoSidedQuot F σ n μ →+* skewTwoSidedQuot F σ n lam :=
  let g : SkewPoly F σ →ₙ+* skewTwoSidedQuot F σ n lam :=
    { toFun := fun p ↦ TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {X ^ n - C (lam : F)})
        (skewPolyScaleAlgEquiv σ α p)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp
      map_mul' := fun x y ↦ by simp }
  have hvanish : ∀ a ∈ TwoSidedIdeal.span ({X ^ n - C (μ : F)} : Set (SkewPoly F σ)), g a = 0 := by
    have hle : TwoSidedIdeal.span ({X ^ n - C (μ : F)} : Set (SkewPoly F σ)) ≤
        TwoSidedIdeal.ker g := by
      refine TwoSidedIdeal.span_le.mpr ?_
      rintro _ rfl
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      change TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {X ^ n - C (lam : F)})
        (skewPolyScaleAlgEquiv σ α (X ^ n - C (μ : F))) = 0
      rw [skewPolyScaleAlgEquiv_X_pow_sub_C σ α n h,
        TwoSidedIdeal.Quotient.eq_zero_iff_mem]
      exact (TwoSidedIdeal.span {X ^ n - C (lam : F)}).mul_mem_left _ _
        (TwoSidedIdeal.subset_span (Set.mem_singleton _))
    exact fun a ha ↦ (TwoSidedIdeal.mem_ker _).mp (hle ha)
  { toFun := TwoSidedIdeal.Quotient.lift (TwoSidedIdeal.span {X ^ n - C (μ : F)}) g hvanish
    map_one' := by
      rw [← TwoSidedIdeal.Quotient.mk_one (TwoSidedIdeal.span {X ^ n - C (μ : F)}),
        TwoSidedIdeal.Quotient.lift_mk]
      change TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {X ^ n - C (lam : F)})
        (skewPolyScaleAlgEquiv σ α 1) = 1
      rw [map_one, TwoSidedIdeal.Quotient.mk_one]
    map_mul' := map_mul (TwoSidedIdeal.Quotient.lift
      (TwoSidedIdeal.span {X ^ n - C (μ : F)}) g hvanish)
    map_zero' := map_zero (TwoSidedIdeal.Quotient.lift
      (TwoSidedIdeal.span {X ^ n - C (μ : F)}) g hvanish)
    map_add' := map_add (TwoSidedIdeal.Quotient.lift
      (TwoSidedIdeal.span {X ^ n - C (μ : F)}) g hvanish) }

@[simp]
theorem twoSidedQuotScaleHom_mk {F : Type*} [Field F] (σ : F ≃+* F) (α : Fˣ) (n : ℕ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) (p : SkewPoly F σ) :
    twoSidedQuotScaleHom σ α n h
        (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {X ^ n - C (μ : F)}) p) =
      TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {X ^ n - C (lam : F)})
        (skewPolyScaleAlgEquiv σ α p) :=
  TwoSidedIdeal.Quotient.lift_mk _ _ _ p

/-- **Two-Sided Quotient Ring Isomorphism**: whenever `(lam : F) * skewNorm σ (α : F) n = (μ : F)`,
variable scaling `x ↦ α x` induces a genuine unital ring isomorphism between the two-sided
quotient rings `skewTwoSidedQuot F σ n μ` and `skewTwoSidedQuot F σ n lam`. -/
def twoSidedQuotientScaleRingEquiv {F : Type*} [Field F] (σ : F ≃+* F) (α : Fˣ) (n : ℕ)
    {lam μ : Fˣ} (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) :
    skewTwoSidedQuot F σ n μ ≃+* skewTwoSidedQuot F σ n lam :=
  have hinv : (μ : F) * skewNorm σ (↑α⁻¹ : F) n = (lam : F) := by
    rw [← h, mul_assoc, ← skewNorm_mul, Units.mul_inv, skewNorm_one_base, mul_one]
  RingEquiv.ofRingHom (twoSidedQuotScaleHom σ α n h) (twoSidedQuotScaleHom σ α⁻¹ n hinv)
    (by
      ext x
      refine TwoSidedIdeal.Quotient.induction_on x fun p ↦ ?_
      simp only [RingHom.comp_apply, RingHom.id_apply, twoSidedQuotScaleHom_mk]
      congr 1
      ext j
      simp only [coeff_skewPolyScaleAlgEquiv, mul_assoc, ← skewNorm_mul, Units.inv_mul,
        skewNorm_one_base, mul_one])
    (by
      ext x
      refine TwoSidedIdeal.Quotient.induction_on x fun p ↦ ?_
      simp only [RingHom.comp_apply, RingHom.id_apply, twoSidedQuotScaleHom_mk]
      congr 1
      ext j
      simp only [coeff_skewPolyScaleAlgEquiv, mul_assoc, ← skewNorm_mul, Units.mul_inv,
        skewNorm_one_base, mul_one])

end TwoSidedQuotientScaling

/-! ### Theorem 4 (`\label{Th.1}`): five-way characterization and class count -/

section Theorem4

variable {F : Type*} [Field F] [Fintype F]

private lemma card_units_pos : 0 < Fintype.card F - 1 := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  omega

private lemma orderOf_primitive_units {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) :
    orderOf ξ = Fintype.card F - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hξ ▸ Subgroup.mem_top x),
    Nat.card_eq_fintype_card, Fintype.card_units]

omit [Fintype F] in
private lemma range_skewNormUnits_eq_zpowers {σ : F ≃+* F} {p s n : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) :
    (skewNormUnits σ n).range = Subgroup.zpowers (ξ ^ qBracket p s n) := by
  have hpow : ∀ α : Fˣ, skewNormUnits σ n α = α ^ qBracket p s n := fun α ↦
    Units.ext (skewNorm_eq_pow_qBracket hσ (α : F) n)
  ext u
  rw [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hξ ▸ Subgroup.mem_top α)
    exact ⟨k, by rw [hpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ξ ^ k, by rw [hpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]⟩

private lemma mem_zpowers_pow_iff_pow_div_gcd_eq_one {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤)
    (m : ℕ) (u : Fˣ) :
    u ∈ Subgroup.zpowers (ξ ^ m) ↔
      u ^ ((Fintype.card F - 1) / Nat.gcd m (Fintype.card F - 1)) = 1 := by
  set Q := Fintype.card F - 1
  set g := Nat.gcd m Q
  set d := Q / g
  have hQ_pos : 0 < Q := card_units_pos (F := F)
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right m Q
  have hdg : d * g = Q := Nat.div_mul_cancel hg_dvd_Q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hQ_pos
  have hg_le_Q : g ≤ Q := Nat.le_of_dvd hQ_pos hg_dvd_Q
  have hd_pos : 0 < d := Nat.div_pos hg_le_Q hg_pos
  have hord_ξ : orderOf ξ = Q := orderOf_primitive_units hξ
  have hord_ξm : orderOf (ξ ^ m) = d := by
    rw [orderOf_pow, hord_ξ, Nat.gcd_comm]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rw [← zpow_natCast, ← zpow_mul, mul_comm k (d : ℤ), zpow_mul, zpow_natCast,
      ← hord_ξm, pow_orderOf_eq_one, one_zpow]
  · intro hud
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hξ ▸ Subgroup.mem_top u)
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord_ξ, ← hdg,
      Nat.cast_mul, mul_comm (d : ℤ) (g : ℤ)] at hud
    have hgk : (g : ℤ) ∣ k := by
      have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      exact (Int.mul_dvd_mul_iff_right hd_ne).mp hud
    obtain ⟨r, rfl⟩ := hgk
    have hbez : (g : ℤ) = (m : ℤ) * Nat.gcdA m Q + (Q : ℤ) * Nat.gcdB m Q :=
      Nat.gcd_eq_gcd_ab m Q
    have hξQ : ξ ^ (Q : ℤ) = 1 := by
      rw [zpow_natCast, ← hord_ξ, pow_orderOf_eq_one]
    have hξg : ξ ^ (g : ℤ) ∈ Subgroup.zpowers (ξ ^ m) := by
      refine ⟨Nat.gcdA m Q, ?_⟩
      rw [hbez, zpow_add, zpow_mul, zpow_mul, hξQ, one_zpow, mul_one, zpow_natCast]
    rw [zpow_mul]
    exact Subgroup.zpow_mem _ hξg r

/-- Five equivalent characterizations of `(n, σ)`-equivalence for `lam, μ : Fˣ` (`0 < n`) over a
finite field `F` when `σ(a) = a ^ (p ^ s)` and `ξ : Fˣ` is a primitive element of `F`. -/
theorem isSkewNEquiv_tfae [DecidableEq F] {n : ℕ} (hn : 0 < n) {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (lam μ : Fˣ) :
    List.TFAE
      [ IsSkewNEquiv n σ lam μ,
        ∃ α : Fˣ,
          (∀ (p : SkewPoly F σ) (x : SkewQuot F σ n μ),
            skewQuotScaleMap hn σ α lam μ (p • x) =
              skewPolyScaleAlgEquiv σ α p • skewQuotScaleMap hn σ α lam μ x) ∧
          (∀ x y : SkewQuot F σ n μ,
            skewQuotScaleMap hn σ α lam μ (skewQuotRemMul hn σ μ x y) =
              skewQuotRemMul hn σ lam (skewQuotScaleMap hn σ α lam μ x)
                (skewQuotScaleMap hn σ α lam μ y)) ∧
          (∀ x : SkewQuot F σ n μ,
            hammingNorm
                (skewQuotEquivFin (σ := σ) hn lam (skewQuotScaleMap hn σ α lam μ x)) =
              hammingNorm (skewQuotEquivFin (σ := σ) hn μ x)),
        lam⁻¹ * μ ∈ Subgroup.zpowers (skewNormUnits σ n ξ),
        lam⁻¹ * μ ∈ Subgroup.zpowers (ξ ^ qBracket p s n),
        (lam⁻¹ * μ) ^ ((Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)) = 1
      ] := by
  tfae_have 1 → 2 := by
    rintro ⟨α, hα⟩
    exact ⟨α,
      skewQuotScaleMap_smul_of_eq hn σ α hα,
      skewQuotScaleMap_remMul_of_eq hn σ α hα,
      hammingNorm_skewQuotScaleMap hn σ α lam μ⟩
  tfae_have 2 → 3 := by
    rintro ⟨α, hsmul, _, _⟩
    have hα : IsSkewNEquiv n σ lam μ := ⟨α, eq_of_skewQuotScaleMap_smul hn σ α lam μ hsmul⟩
    have hmem := (isSkewNEquiv_iff_mem_range n σ lam μ).mp hα
    rw [range_skewNormUnits_eq_zpowers hσ hξ] at hmem
    have hξ_pow : skewNormUnits σ n ξ = ξ ^ qBracket p s n :=
      Units.ext (skewNorm_eq_pow_qBracket hσ (ξ : F) n)
    rwa [hξ_pow]
  tfae_have 3 → 4 := by
    have hξ_pow : skewNormUnits σ n ξ = ξ ^ qBracket p s n :=
      Units.ext (skewNorm_eq_pow_qBracket hσ (ξ : F) n)
    rw [hξ_pow]
    exact id
  tfae_have 4 → 5 := (mem_zpowers_pow_iff_pow_div_gcd_eq_one hξ (qBracket p s n) (lam⁻¹ * μ)).mp
  tfae_have 5 → 1 := by
    intro hpow
    have hmem := (mem_zpowers_pow_iff_pow_div_gcd_eq_one hξ (qBracket p s n) (lam⁻¹ * μ)).mpr hpow
    rw [← range_skewNormUnits_eq_zpowers hσ hξ, ← isSkewNEquiv_iff_mem_range] at hmem
    exact hmem
  tfae_finish

/-- Equivalence between `IsSkewNEquiv n σ lam μ` and the cyclotomic-exponent condition
`(lam⁻¹ * μ) ^ ((q - 1) / gcd([n]_s, q - 1)) = 1`. -/
theorem isSkewNEquiv_iff_pow_div_gcd_eq_one (n : ℕ) {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔
      (lam⁻¹ * μ) ^ ((Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)) =
        1 := by
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hξ_top : Subgroup.zpowers ξ = ⊤ := eq_top_iff.mpr fun x _ ↦ hξ x
  rw [isSkewNEquiv_iff_mem_range, range_skewNormUnits_eq_zpowers hσ hξ_top,
    mem_zpowers_pow_iff_pow_div_gcd_eq_one hξ_top]

omit [Fintype F] in
/-- Equivalence between `IsSkewNEquiv n σ lam μ` and `lam⁻¹ * μ ∈ Subgroup.zpowers (ξ ^ [n]_s)`.
-/
theorem isSkewNEquiv_iff_mem_zpowers_pow_qBracket (n : ℕ) {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ↔ lam⁻¹ * μ ∈ Subgroup.zpowers (ξ ^ qBracket p s n) := by
  rw [isSkewNEquiv_iff_mem_range, range_skewNormUnits_eq_zpowers hσ hξ]

/-- Over a finite field `F` with `σ(a) = a ^ (p ^ s)`, the number of `(n, σ)`-equivalence classes
in `Fˣ` equals `Nat.gcd (qBracket p s n) (Fintype.card F - 1)`. -/
theorem natCard_quotient_skewNEquivSetoid (n : ℕ) {σ : F ≃+* F} {p s : ℕ}
    (hσ : ∀ a : F, σ a = a ^ (p ^ s)) :
    Nat.card (Quotient (skewNEquivSetoid n σ)) =
      Nat.gcd (qBracket p s n) (Fintype.card F - 1) := by
  classical
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hξ_top : Subgroup.zpowers ξ = ⊤ := eq_top_iff.mpr fun x _ ↦ hξ x
  let Q := Fintype.card F - 1
  let g := Nat.gcd (qBracket p s n) Q
  let d := Q / g
  have hQ_pos : 0 < Q := card_units_pos (F := F)
  have hg_dvd_Q : g ∣ Q := Nat.gcd_dvd_right (qBracket p s n) Q
  have hdg : d * g = Q := Nat.div_mul_cancel hg_dvd_Q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (qBracket p s n) hQ_pos
  have hg_le_Q : g ≤ Q := Nat.le_of_dvd hQ_pos hg_dvd_Q
  have hd_pos : 0 < d := Nat.div_pos hg_le_Q hg_pos
  have hcard_range : Nat.card (skewNormUnits σ n).range = d := by
    rw [range_skewNormUnits_eq_zpowers hσ hξ_top, Nat.card_zpowers, orderOf_pow,
      orderOf_primitive_units hξ_top, Nat.gcd_comm]
  have hlagrange := Subgroup.card_mul_index (skewNormUnits σ n).range
  rw [hcard_range, Nat.card_eq_fintype_card, Fintype.card_units] at hlagrange
  have hindex : (skewNormUnits σ n).range.index = g := by
    have heq : d * (skewNormUnits σ n).range.index = d * g := hlagrange.trans hdg.symm
    exact Nat.mul_left_cancel hd_pos heq
  rw [Nat.card_congr (quotientSkewNEquivEquivQuotientGroup n σ), ← Subgroup.index_eq_card]
  exact hindex

end Theorem4

/-! ### Non-associativity of remainder multiplication `skewQuotRemMul` over `𝔽_4` -/

section NonAssociativeWitness

/-- Over `GaloisField 2 2` with Frobenius `σ(a) = a ^ 2` and `n = 2`, there exists a unit `μ`
(`ω ^ 2 + ω + 1 = 0`) such that remainder multiplication `skewQuotRemMul` on `SkewQuot` is not
associative: `(x ⋆_μ x) ⋆_μ x ≠ x ⋆_μ (x ⋆_μ x)` for `x = Submodule.Quotient.mk X`. -/
theorem exists_not_assoc_skewQuotRemMul_gf4 :
    let F := GaloisField 2 2
    let σ : F ≃+* F := frobeniusEquiv F 2
    ∃ (μ : Fˣ) (x : SkewQuot F σ 2 μ),
      skewQuotRemMul (by omega) σ μ (skewQuotRemMul (by omega) σ μ x x) x ≠
        skewQuotRemMul (by omega) σ μ x (skewQuotRemMul (by omega) σ μ x x) := by
  dsimp only
  let F := GaloisField 2 2
  let σ : F ≃+* F := frobeniusEquiv F 2
  have hcard : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have hω_ne : ω ≠ 0 := ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard).mp
    hω).1
  have h2 : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  let μ : Fˣ := Units.mk0 ω hω_ne
  let x : SkewQuot F σ 2 μ := Submodule.Quotient.mk X
  refine ⟨μ, x, fun heq ↦ ?_⟩
  have hn : 0 < 2 := by omega
  have hX_deg : (X : SkewPoly F σ).natDegree < 2 := by simp
  have hCω_deg : (C ω : SkewPoly F σ).natDegree < 2 := by simp
  have hXX_mk :
      (Submodule.Quotient.mk ((X : SkewPoly F σ) * X) : SkewQuot F σ 2 μ) =
        Submodule.Quotient.mk (C ω) := by
    rw [Submodule.Quotient.eq, ← sq]
    exact Ideal.mem_span_singleton_self _
  have hxx : skewQuotRemMul hn σ μ x x = Submodule.Quotient.mk (C ω) := by
    dsimp only [x]
    rw [skewQuotRemMul_mk_of_natDegree_lt hn σ μ hX_deg hX_deg, hXX_mk]
  have hmon1 : ∀ c : F, (C c * X : SkewPoly F σ) = monomial 1 c := fun c ↦ by
    simpa only [pow_one] using C_mul_X_pow_eq_monomial (σ := twistAlgHom σ) (δ := 0) c 1
  have hCωX_deg : (C ω * X : SkewPoly F σ).natDegree < 2 := by
    rw [hmon1]
    exact Nat.lt_of_le_of_lt (natDegree_monomial_le 1 ω) (by omega)
  have hCω2X_deg : (C (ω ^ 2) * X : SkewPoly F σ).natDegree < 2 := by
    rw [hmon1]
    exact Nat.lt_of_le_of_lt (natDegree_monomial_le 1 (ω ^ 2)) (by omega)
  have hlhs :
      skewQuotRemMul hn σ μ (skewQuotRemMul hn σ μ x x) x =
        Submodule.Quotient.mk (C ω * X) := by
    rw [hxx]
    dsimp only [x]
    exact skewQuotRemMul_mk_of_natDegree_lt hn σ μ hCω_deg hX_deg
  have hrhs :
      skewQuotRemMul hn σ μ x (skewQuotRemMul hn σ μ x x) =
        Submodule.Quotient.mk (C (ω ^ 2) * X) := by
    rw [hxx]
    dsimp only [x]
    rw [skewQuotRemMul_mk_of_natDegree_lt hn σ μ hX_deg hCω_deg, skewPoly_X_mul_C]
    have hσω : σ ω = ω ^ 2 := frobeniusEquiv_def (R := F) (p := 2) ω
    rw [hσω]
  rw [hlhs, hrhs] at heq
  have hcoord := congrFun (congrArg (skewQuotEquivFin (σ := σ) hn μ) heq) ⟨1, by omega⟩
  rw [skewQuotEquivFin_mk_of_natDegree_lt hn μ hCωX_deg,
    skewQuotEquivFin_mk_of_natDegree_lt hn μ hCω2X_deg,
    skewPolyToCodeword_apply, skewPolyToCodeword_apply,
    hmon1 ω, hmon1 (ω ^ 2), coeff_monomial, coeff_monomial] at hcoord
  simp only [↓reduceIte] at hcoord
  have h1 : (1 : F) = 0 := by linear_combination hω + hcoord - ω * h2
  exact one_ne_zero h1

end NonAssociativeWitness

/-! ### Corollary 1, Remark 3, Corollary 2, and Corollary 3 -/

section Corollaries

variable {F : Type*} [Field F]

/-- Key shift-scaling commutation identity: when `(lam : F) * skewNorm σ (α : F) n = (μ : F)`,
the `(σ, lam)`-constacyclic shift of `skewQuotScaleFinEquiv n σ α v` equals `(↑α⁻¹ : F)` times
`skewQuotScaleFinEquiv n σ α` applied to the `(σ, μ)`-constacyclic shift of `v`. -/
theorem skewConstacyclicShift_skewQuotScaleFinEquiv (n : ℕ) (σ : F ≃+* F) (α : Fˣ) {lam μ : Fˣ}
    (h : (lam : F) * skewNorm σ (α : F) n = (μ : F)) (v : Fin n → F) :
    skewConstacyclicShift F n σ lam (skewQuotScaleFinEquiv n σ α v) =
      (↑α⁻¹ : F) • skewQuotScaleFinEquiv n σ α (skewConstacyclicShift F n σ μ v) := by
  cases n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m =>
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · rw [skewConstacyclicShift_apply_zero, Pi.smul_apply, smul_eq_mul,
        skewQuotScaleFinEquiv_apply, skewQuotScaleFinEquiv_apply,
        skewConstacyclicShift_apply_zero, Fin.val_zero, skewNorm_zero, one_mul, Fin.val_last,
        map_mul, ← h, skewNorm_succ]
      have hα_ne : (α : F) ≠ 0 := α.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hα_ne]
    · rw [skewConstacyclicShift_apply_succ, Pi.smul_apply, smul_eq_mul,
        skewQuotScaleFinEquiv_apply, skewQuotScaleFinEquiv_apply,
        skewConstacyclicShift_apply_succ, Fin.val_succ, skewNorm_succ, map_mul, Fin.val_castSucc]
      have hα_ne : (α : F) ≠ 0 := α.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp [hα_ne]

/-- If `(lam : F) * skewNorm σ (α : F) n = (μ : F)` and `C` is a skew `(σ, μ)`-constacyclic code of
length `n` over `F`, then `C.map (skewQuotScaleFinEquiv n σ α).toLinearMap` is a skew
`(σ, lam)`-constacyclic code of length `n` over `F`. -/
theorem isSkewConstacyclicCode_map_skewQuotScaleFinEquiv {n : ℕ} (σ : F ≃+* F) (α : Fˣ)
    {lam μ : Fˣ} (h : (lam : F) * skewNorm σ (α : F) n = (μ : F))
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode σ μ C) :
    IsSkewConstacyclicCode σ lam (C.map (skewQuotScaleFinEquiv n σ α).toLinearMap) := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [LinearEquiv.coe_coe]
  rw [skewConstacyclicShift_skewQuotScaleFinEquiv n σ α h v, ← map_smul]
  exact Submodule.mem_map_of_mem (C.smul_mem _ (hC v hv))

/-- `C` and `C.map (skewQuotScaleFinEquiv n σ α).toLinearMap` are monomially equivalent. -/
theorem isMonomialEquivalent_map_skewQuotScaleFinEquiv {n : ℕ} (σ : F ≃+* F) (α : Fˣ)
    (C : TauCeti.LinearCode F (Fin n)) :
    TauCeti.IsMonomialEquivalent C (C.map (skewQuotScaleFinEquiv n σ α).toLinearMap) :=
  TauCeti.isMonomialEquivalent_iff.mpr
    ⟨fun i : Fin n ↦ skewNormUnits σ (i : ℕ) α, Equiv.refl (Fin n), rfl⟩

/-- When `(lam : F) * skewNorm σ (α : F) n = (μ : F)`, `skewQuotScaleFinEquiv n σ α` maps
`skewConstacyclicCodeOfGenPoly hn μ g` onto
`skewConstacyclicCodeOfGenPoly hn lam (skewPolyScaleAlgEquiv σ α g)`. -/
theorem map_skewQuotScaleFinEquiv_skewConstacyclicCodeOfGenPoly {n : ℕ} (hn : 0 < n)
    (σ : F ≃+* F) (α : Fˣ) {lam μ : Fˣ} (h : (lam : F) * skewNorm σ (α : F) n = (μ : F))
    (g : SkewPoly F σ) :
    (skewConstacyclicCodeOfGenPoly (σ := σ) hn μ g).map
        (skewQuotScaleFinEquiv n σ α).toLinearMap =
      skewConstacyclicCodeOfGenPoly (σ := σ) hn lam (skewPolyScaleAlgEquiv σ α g) := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_skewConstacyclicCodeOfGenPoly_iff]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨skewPolyScaleAlgEquiv σ α q, ?_⟩
    rw [← map_mul, skewPolyModToCodeword_apply, skewPolyModToCodeword_apply,
      ← skewQuotScaleMap_mk_of_eq hn σ α h (q * g), skewQuotEquivFin_skewQuotScaleMap]
  · rintro ⟨q, rfl⟩
    obtain ⟨q₀, rfl⟩ := (skewPolyScaleAlgEquiv σ α).surjective q
    refine ⟨skewPolyModToCodeword (σ := σ) hn μ (q₀ * g), ⟨q₀, rfl⟩, ?_⟩
    rw [← map_mul, skewPolyModToCodeword_apply, skewPolyModToCodeword_apply,
      ← skewQuotScaleMap_mk_of_eq hn σ α h (q₀ * g), skewQuotEquivFin_skewQuotScaleMap]

/-- Whenever `IsSkewNEquiv n σ lam μ`, every skew `(σ, lam)`-constacyclic code `C` of length `n`
over `F` is monomially equivalent (via a diagonal monomial transformation) to a skew
`(σ, μ)`-constacyclic code `C'` of length `n` over `F`. -/
theorem cor1_exists_monomialEquivalent_skewConstacyclicCode {n : ℕ} {σ : F ≃+* F} {lam μ : Fˣ}
    (heq : IsSkewNEquiv n σ lam μ) {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode σ lam C) :
    ∃ C' : TauCeti.LinearCode F (Fin n),
      IsSkewConstacyclicCode σ μ C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  obtain ⟨α, hα⟩ := heq.symm
  exact ⟨C.map (skewQuotScaleFinEquiv n σ α).toLinearMap,
    isSkewConstacyclicCode_map_skewQuotScaleFinEquiv σ α hα hC,
    isMonomialEquivalent_map_skewQuotScaleFinEquiv σ α C⟩

/-- `IsSkewNEquiv n σ lam 1` holds if and only if `(lam : F) = skewNorm σ (↑α⁻¹ : F) n` for some
`α : Fˣ`. -/
theorem remark3_isSkewNEquiv_one_iff (n : ℕ) (σ : F ≃+* F) (lam : Fˣ) :
    IsSkewNEquiv n σ lam 1 ↔ ∃ α : Fˣ, (lam : F) = skewNorm σ (↑α⁻¹ : F) n := by
  rw [isSkewNEquiv_iff_units]
  refine exists_congr fun α ↦ ?_
  rw [mul_eq_one_iff_eq_inv, Units.ext_iff, Units.val_inv_eq_inv_val, coe_skewNormUnits,
    Units.val_inv_eq_inv_val, skewNorm_inv]

/-- `IsSkewNEquiv n σ lam (-1)` holds if and only if `(lam : F) = -skewNorm σ (↑α⁻¹ : F) n` for some
`α : Fˣ`. -/
theorem remark3_isSkewNEquiv_neg_one_iff (n : ℕ) (σ : F ≃+* F) (lam : Fˣ) :
    IsSkewNEquiv n σ lam (-1) ↔ ∃ α : Fˣ, (lam : F) = -skewNorm σ (↑α⁻¹ : F) n := by
  rw [isSkewNEquiv_iff_units]
  refine exists_congr fun α ↦ ?_
  rw [← eq_mul_inv_iff_mul_eq, neg_one_mul, Units.ext_iff, Units.val_neg, Units.val_inv_eq_inv_val,
    coe_skewNormUnits, Units.val_inv_eq_inv_val, skewNorm_inv]

/-- If `IsSkewNEquiv n σ lam 1`, every skew `(σ, lam)`-constacyclic code of length `n` over `F` is
monomially equivalent to a skew `σ`-cyclic code. -/
theorem remark3_equiv_skewCyclicCode {n : ℕ} {σ : F ≃+* F} {lam : Fˣ}
    (heq : IsSkewNEquiv n σ lam 1) {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode σ lam C) :
    ∃ C' : TauCeti.LinearCode F (Fin n),
      IsSkewCyclicCode σ C' ∧ TauCeti.IsMonomialEquivalent C C' :=
  cor1_exists_monomialEquivalent_skewConstacyclicCode heq hC

/-- If `IsSkewNEquiv n σ lam (-1)`, every skew `(σ, lam)`-constacyclic code of length `n` over `F`
is monomially equivalent to a skew `σ`-negacyclic code. -/
theorem remark3_equiv_skewNegacyclicCode {n : ℕ} {σ : F ≃+* F} {lam : Fˣ}
    (heq : IsSkewNEquiv n σ lam (-1)) {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsSkewConstacyclicCode σ lam C) :
    ∃ C' : TauCeti.LinearCode F (Fin n),
      IsSkewNegacyclicCode σ C' ∧ TauCeti.IsMonomialEquivalent C C' :=
  cor1_exists_monomialEquivalent_skewConstacyclicCode heq hC

/-- Over a finite field `F` with `σ(a) = a ^ (p ^ s)` and `0 < n`, if
`Nat.Coprime (qBracket p s n) (Fintype.card F - 1)`, then any two units `lam, μ : Fˣ` are
`(n, σ)`-equivalent and there exists `α : Fˣ` such that `(lam : F) * skewNorm σ (α : F) n = (μ : F)`
and `skewQuotScaleMap hn σ α lam μ` is an `F`-linear Hamming-weight isometry intertwining the left
module action and remainder multiplication. -/
theorem cor2_isSkewNEquiv_of_coprime [Fintype F] [DecidableEq F] {n : ℕ} (hn : 0 < n)
    {σ : F ≃+* F} {p s : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ s))
    (hcop : Nat.Coprime (qBracket p s n) (Fintype.card F - 1)) (lam μ : Fˣ) :
    IsSkewNEquiv n σ lam μ ∧
      ∃ α : Fˣ,
        (lam : F) * skewNorm σ (α : F) n = (μ : F) ∧
        (∀ (p : SkewPoly F σ) (x : SkewQuot F σ n μ),
          skewQuotScaleMap hn σ α lam μ (p • x) =
            skewPolyScaleAlgEquiv σ α p • skewQuotScaleMap hn σ α lam μ x) ∧
        (∀ x y : SkewQuot F σ n μ,
          skewQuotScaleMap hn σ α lam μ (skewQuotRemMul hn σ μ x y) =
            skewQuotRemMul hn σ lam (skewQuotScaleMap hn σ α lam μ x)
              (skewQuotScaleMap hn σ α lam μ y)) ∧
        (∀ x : SkewQuot F σ n μ,
          hammingNorm
              (skewQuotEquivFin (σ := σ) hn lam (skewQuotScaleMap hn σ α lam μ x)) =
            hammingNorm (skewQuotEquivFin (σ := σ) hn μ x)) := by
  have heq : IsSkewNEquiv n σ lam μ := by
    rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n hσ lam μ, hcop.gcd_eq_one, Nat.div_one,
      ← Fintype.card_units, pow_card_eq_one]
  rcases heq with ⟨α, hα⟩
  exact ⟨⟨α, hα⟩, α, hα,
    skewQuotScaleMap_smul_of_eq hn σ α hα,
    skewQuotScaleMap_remMul_of_eq hn σ α hα,
    hammingNorm_skewQuotScaleMap hn σ α lam μ⟩

/-- Over a finite field `F` with `σ(a) = a ^ (p ^ s)` and `0 < n`, if
`Nat.Coprime (qBracket p s n) (Fintype.card F - 1)`, then every skew `(σ, lam)`-constacyclic code
of length `n` over `F` is monomially equivalent to a skew `σ`-cyclic code of length `n` over `F`. -/
theorem cor3_equiv_skewCyclicCode_of_coprime [Fintype F] {n : ℕ} (hn : 0 < n) {σ : F ≃+* F}
    {p s : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ s))
    (hcop : Nat.Coprime (qBracket p s n) (Fintype.card F - 1)) (lam : Fˣ)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode σ lam C) :
    ∃ C' : TauCeti.LinearCode F (Fin n),
      IsSkewCyclicCode σ C' ∧ TauCeti.IsMonomialEquivalent C C' := by
  classical
  exact remark3_equiv_skewCyclicCode (cor2_isSkewNEquiv_of_coprime hn hσ hcop lam 1).1 hC

end Corollaries

/-! ### Repaired Proposition 3 and counterexamples over `𝔽_4` and `𝔽_3` -/

section Proposition3

/-- Over a finite field `F` with `σ(a) = a ^ (p ^ s)`, let
`d' = (Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)`. For every `lam : Fˣ`
with `lam ^ d' = 1`, we have `IsSkewNEquiv n σ lam 1`. -/
theorem repaired_prop3_isSkewNEquiv_one {F : Type*} [Field F] [Fintype F] (n : ℕ) {σ : F ≃+* F}
    {p s : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ s)) (lam : Fˣ)
    (hlam : lam ^ ((Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)) = 1) :
    IsSkewNEquiv n σ lam 1 := by
  rw [isSkewNEquiv_iff_pow_div_gcd_eq_one n hσ lam 1, mul_one, inv_pow, hlam, inv_one]

/-- Over a finite field `F` with `σ(a) = a ^ (p ^ s)` and
`lam ^ ((Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)) = 1`, every skew
`(σ, lam)`-constacyclic code of length `n` over `F` is monomially equivalent to a skew `σ`-cyclic
code of length `n` over `F`. -/
theorem repaired_prop3_equiv_skewCyclicCode {F : Type*} [Field F] [Fintype F] (n : ℕ)
    {σ : F ≃+* F} {p s : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ s)) (lam : Fˣ)
    (hlam : lam ^ ((Fintype.card F - 1) / Nat.gcd (qBracket p s n) (Fintype.card F - 1)) = 1)
    {C : TauCeti.LinearCode F (Fin n)} (hC : IsSkewConstacyclicCode σ lam C) :
    ∃ C' : TauCeti.LinearCode F (Fin n),
      IsSkewCyclicCode σ C' ∧ TauCeti.IsMonomialEquivalent C C' :=
  remark3_equiv_skewCyclicCode (repaired_prop3_isSkewNEquiv_one n hσ lam hlam) hC

/-- Over `F = GaloisField 2 2` (`q = 4`, `p = 2`, `s = 1`, `σ(a) = a ^ 2`) at length `n = 2`,
`d = Nat.gcd (qBracket 2 1 2) (Nat.card F - 1) = 3`, and a primitive unit `lam : Fˣ` satisfies
`lam ^ d = 1`, yet `¬ IsSkewNEquiv 2 σ lam 1`. -/
theorem not_prop3_param_gf4 :
    let F := GaloisField 2 2
    let σ : F ≃+* F := frobeniusEquiv F 2
    ∃ lam : Fˣ,
      (∀ a : F, σ a = a ^ (2 ^ 1)) ∧
      Nat.gcd (qBracket 2 1 2) (Nat.card F - 1) = 3 ∧
      lam ^ Nat.gcd (qBracket 2 1 2) (Nat.card F - 1) = 1 ∧
      ¬ IsSkewNEquiv 2 σ lam 1 := by
  dsimp only
  let F := GaloisField 2 2
  let σ : F ≃+* F := frobeniusEquiv F 2
  have hcard : Nat.card F = 4 := GaloisField.card 2 2 (by decide)
  let _ : Fintype F := Fintype.ofFinite F
  have hfcard : Fintype.card F = 4 := by simpa only [Nat.card_eq_fintype_card] using hcard
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  have hω_ne : ω ≠ 0 := ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard).mp
    hω).1
  have hω_ne_one : ω ≠ 1 := ((TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hcard).mp
    hω).2
  let lam : Fˣ := Units.mk0 ω hω_ne
  have hσ : ∀ a : F, σ a = a ^ (2 ^ 1) := fun a ↦ by
    simpa only [σ, pow_one] using frobeniusEquiv_def (R := F) (p := 2) a
  have hgcd : Nat.gcd (qBracket 2 1 2) (Nat.card F - 1) = 3 := by
    rw [hcard, qBracket_two_one]
    decide
  have hlam3 : lam ^ 3 = 1 :=
    Units.ext (TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω)
  refine ⟨lam, hσ, hgcd, by rw [hgcd]; exact hlam3, ?_⟩
  rintro ⟨α, hα⟩
  rw [skewNorm_eq_pow_qBracket hσ (α : F) 2, qBracket_two_one] at hα
  have hα3 : (α : F) ^ (2 ^ 2 - 1) = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one (α : F) α.ne_zero
    rwa [hfcard] at hpow
  rw [hα3, mul_one, Units.val_one] at hα
  exact hω_ne_one hα

private lemma isSkewConstacyclicCode_tetracode :
    IsSkewConstacyclicCode (RingEquiv.refl (ZMod 3)) (-1) TauCeti.tetracode := by
  intro x hx
  rw [TauCeti.mem_tetracode_iff] at hx ⊢
  obtain ⟨hx2, hx3⟩ := hx
  have h0 : skewConstacyclicShift (ZMod 3) 4 (RingEquiv.refl (ZMod 3)) (-1) x 0 = -x 3 := by
    rw [skewConstacyclicShift_apply_zero]
    simp [Fin.last]
  have h1 : skewConstacyclicShift (ZMod 3) 4 (RingEquiv.refl (ZMod 3)) (-1) x 1 = x 0 :=
    skewConstacyclicShift_apply_succ (RingEquiv.refl (ZMod 3)) (-1) x 0
  have h2 : skewConstacyclicShift (ZMod 3) 4 (RingEquiv.refl (ZMod 3)) (-1) x 2 = x 1 :=
    skewConstacyclicShift_apply_succ (RingEquiv.refl (ZMod 3)) (-1) x 1
  have h3 : skewConstacyclicShift (ZMod 3) 4 (RingEquiv.refl (ZMod 3)) (-1) x 3 = x 2 :=
    skewConstacyclicShift_apply_succ (RingEquiv.refl (ZMod 3)) (-1) x 2
  constructor
  · rw [h2, h0, h1, hx3]
    ring
  · rw [h3, h0, h1, hx2, hx3]
    have hchar : (3 : ZMod 3) = 0 := by decide
    linear_combination x 0 * hchar

private lemma zmod3_deg2_dvd_X_pow_four_sub_one_coeff_zero {a b c d : ZMod 3}
    (h : ((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C c * X + C d) *
        (X ^ 2 + C a * X + C b) = X ^ 4 - C 1) :
    a = 0 ∨ b = 0 := by
  have hc0 : coeff (((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C c * X + C d) *
      (X ^ 2 + C a * X + C b)) 0 = coeff (X ^ 4 - C 1 :
      SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) 0 := congrArg (fun p ↦ coeff p 0) h
  have hc1 : coeff (((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C c * X + C d) *
      (X ^ 2 + C a * X + C b)) 1 = coeff (X ^ 4 - C 1 :
      SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) 1 := congrArg (fun p ↦ coeff p 1) h
  have hc2 : coeff (((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C c * X + C d) *
      (X ^ 2 + C a * X + C b)) 2 = coeff (X ^ 4 - C 1 :
      SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) 2 := congrArg (fun p ↦ coeff p 2) h
  have hc3 : coeff (((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C c * X + C d) *
      (X ^ 2 + C a * X + C b)) 3 = coeff (X ^ 4 - C 1 :
      SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) 3 := congrArg (fun p ↦ coeff p 3) h
  clear h
  simp only [show ∀ u : ZMod 3,
      (C u * X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) = monomial 1 u from
      fun u ↦ by simpa only [pow_one] using C_mul_X_pow_eq_monomial u 1,
    X_pow_eq_monomial, coeff_add, coeff_sub, coeff_monomial, coeff_C, skewPoly_coeff_mul,
    show Finset.antidiagonal 0 = {(0, 0)} by decide,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
    Finset.sum_singleton] at hc0 hc1 hc2 hc3
  revert a b c d
  decide

private lemma exists_low_weight_of_cyclic_zmod3_fin4
    {C : TauCeti.LinearCode (ZMod 3) (Fin 4)}
    (hC : IsSkewCyclicCode (RingEquiv.refl (ZMod 3)) C)
    (hdim : Module.finrank (ZMod 3) C = 2) :
    ∃ v ∈ C, v ≠ 0 ∧ hammingNorm v ≤ 2 := by
  have hn : 0 < 4 := by omega
  obtain ⟨g, ⟨hg_monic, hdvd, rfl⟩, _⟩ :=
    existsUnique_monic_rightDvd_genPoly hn (1 : (ZMod 3)ˣ) (isSkewCyclicCode_iff.mp hC)
  have hg_deg : g.natDegree = 2 := by
    have hfr := finrank_skewConstacyclicCodeOfGenPoly hn (1 : (ZMod 3)ˣ) hg_monic hdvd
    rw [hdim] at hfr
    omega
  obtain ⟨q, hq⟩ := hdvd
  have hf_ne : (X ^ 4 - C ((1 : (ZMod 3)ˣ) : ZMod 3) :
      SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ≠ 0 :=
    X_pow_sub_C_ne_zero hn _
  have hq_ne : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hf_ne)
  have hq_deg : q.natDegree = 2 := by
    have hmul := natDegree_mul (RingEquiv.refl (ZMod 3)).injective hq_ne hg_monic.ne_zero
    rw [← hq, natDegree_X_pow_sub_C hn, hg_deg] at hmul
    omega
  have hq_monic : q.Monic := by
    have hlc := leadingCoeff_mul (RingEquiv.refl (ZMod 3)).injective (p := q) (q := g)
    rw [← hq, monic_iff.mp (monic_X_pow_sub_C hn _), monic_iff.mp hg_monic,
      Function.iterate_fixed (map_one _), mul_one] at hlc
    exact monic_iff.mpr hlc.symm
  have hmon1 : ∀ u : ZMod 3,
      (C u * X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) = monomial 1 u :=
    fun u ↦ by simpa only [pow_one] using C_mul_X_pow_eq_monomial u 1
  have hg_expand : g = X ^ 2 + C (coeff g 1) * X + C (coeff g 0) := by
    ext j
    rcases lt_trichotomy j 2 with hj | rfl | hj
    · interval_cases j <;> simp [hmon1, X_pow_eq_monomial, coeff_monomial]
    · have h2 : coeff g 2 = 1 := by
        rw [← hg_deg, ← leadingCoeff_def]
        exact monic_iff.mp hg_monic
      simp [h2, hmon1, X_pow_eq_monomial, coeff_monomial]
    · rw [coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hj)]
      simp [hmon1, X_pow_eq_monomial, coeff_monomial, show 2 ≠ j by omega, show 1 ≠ j by omega,
        show j ≠ 0 by omega]
  have hq_expand : q = X ^ 2 + C (coeff q 1) * X + C (coeff q 0) := by
    ext j
    rcases lt_trichotomy j 2 with hj | rfl | hj
    · interval_cases j <;> simp [hmon1, X_pow_eq_monomial, coeff_monomial]
    · have h2 : coeff q 2 = 1 := by
        rw [← hq_deg, ← leadingCoeff_def]
        exact monic_iff.mp hq_monic
      simp [h2, hmon1, X_pow_eq_monomial, coeff_monomial]
    · rw [coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hj)]
      simp [hmon1, X_pow_eq_monomial, coeff_monomial, show 2 ≠ j by omega, show 1 ≠ j by omega,
        show j ≠ 0 by omega]
  have hmul_eq :
      ((X : SkewPoly (ZMod 3) (RingEquiv.refl (ZMod 3))) ^ 2 + C (coeff q 1) * X +
          C (coeff q 0)) *
        (X ^ 2 + C (coeff g 1) * X + C (coeff g 0)) = X ^ 4 - C 1 := by
    rw [← hq_expand, ← hg_expand, ← hq]
    simp
  have hab : coeff g 1 = 0 ∨ coeff g 0 = 0 :=
    zmod3_deg2_dvd_X_pow_four_sub_one_coeff_zero hmul_eq
  let v := skewPolyToCodeword 4 g
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv2 := congrFun hv0 ⟨2, by omega⟩
    dsimp only [v] at hv2
    rw [skewPolyToCodeword_apply] at hv2
    have h2 : coeff g 2 = 1 := by
      rw [← hg_deg, ← leadingCoeff_def]
      exact monic_iff.mp hg_monic
    rw [h2] at hv2
    exact one_ne_zero hv2
  have hv_mem : v ∈ skewConstacyclicCodeOfGenPoly hn (1 : (ZMod 3)ˣ) g := by
    dsimp only [v]
    rw [← skewPolyModToCodeword_of_natDegree_lt hn (1 : (ZMod 3)ˣ) (by omega : g.natDegree < 4),
      mem_skewConstacyclicCodeOfGenPoly_iff]
    exact ⟨1, by rw [one_mul]⟩
  refine ⟨v, hv_mem, hv_ne, ?_⟩
  have hv3 : v ⟨3, by omega⟩ = 0 := by
    dsimp only [v]
    rw [skewPolyToCodeword_apply]
    exact coeff_eq_zero_of_natDegree_lt (show g.natDegree < 3 by omega)
  classical
  rcases hab with ha | hb
  · have hv1 : v ⟨1, by omega⟩ = 0 := ha
    have hsub :
        Finset.filter (fun i : Fin 4 ↦ v i ≠ 0) Finset.univ ⊆ ({0, 2} : Finset (Fin 4)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      fin_cases i
      · decide
      · exact absurd hv1 hi.2
      · decide
      · exact absurd hv3 hi.2
    exact le_trans (Finset.card_le_card hsub) (by decide)
  · have hv0' : v ⟨0, by omega⟩ = 0 := hb
    have hsub :
        Finset.filter (fun i : Fin 4 ↦ v i ≠ 0) Finset.univ ⊆ ({1, 2} : Finset (Fin 4)) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      fin_cases i
      · exact absurd hv0' hi.2
      · decide
      · decide
      · exact absurd hv3 hi.2
    exact le_trans (Finset.card_le_card hsub) (by decide)

/-- Over `ZMod 3` (`q = 3`, `p = 3`, `s = 0`, `σ = RingEquiv.refl (ZMod 3)`) at length `n = 4`,
`d = Nat.gcd (qBracket 3 0 4) (Fintype.card (ZMod 3) - 1) = 2` and `lam = (-1 : (ZMod 3)ˣ)`
satisfies `lam ^ d = 1`. The ternary `TauCeti.tetracode` is a skew `(σ, -1)`-constacyclic code of
length `4` over `ZMod 3`, yet it is not monomially equivalent to any skew `σ`-cyclic code of length
`4` over `ZMod 3`. -/
theorem not_prop3_code_tetracode :
    let F := ZMod 3
    let σ := RingEquiv.refl F
    let lam : Fˣ := -1
    (∀ a : F, σ a = a ^ (3 ^ 0)) ∧
      Nat.gcd (qBracket 3 0 4) (Fintype.card F - 1) = 2 ∧
      lam ^ Nat.gcd (qBracket 3 0 4) (Fintype.card F - 1) = 1 ∧
      IsSkewConstacyclicCode σ lam TauCeti.tetracode ∧
      ¬ ∃ C' : TauCeti.LinearCode F (Fin 4),
        IsSkewCyclicCode σ C' ∧ TauCeti.IsMonomialEquivalent TauCeti.tetracode C' := by
  dsimp only
  refine ⟨fun a ↦ by simp, by decide, by decide, isSkewConstacyclicCode_tetracode, ?_⟩
  rintro ⟨C', hC'_cyc, hmeq⟩
  have hdim : Module.finrank (ZMod 3) C' = 2 :=
    (monomialEquivalent_finrank_eq hmeq).symm.trans TauCeti.finrank_tetracode
  obtain ⟨v, hvC', hv0, hwt⟩ := exists_low_weight_of_cyclic_zmod3_fin4 hC'_cyc hdim
  obtain ⟨u, hu, hu_wt⟩ := hmeq.exists_mem_hammingNorm_eq hvC'
  have hu0 : u ≠ 0 := by
    intro hu_zero
    subst hu_zero
    rw [hammingNorm_zero] at hu_wt
    exact hv0 (hammingNorm_eq_zero.mp hu_wt.symm)
  have hu3 := TauCeti.hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hu hu0
  omega

end Proposition3

end Papers.arxiv_2311_17527
