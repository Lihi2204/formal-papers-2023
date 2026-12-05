module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.Legendre
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2310_03340.Transfer

import Mathlib.Tactic.IntervalCases

/-!
# Rational Degree-Four Witness: Maximum Dimension 3 in `Alt_4(ℚ)`

This module formalizes Section 6 of Ashish Gupta and Sugata Mandal, *Constant rank subspaces of
alternating bilinear forms from Galois Theory* (`arXiv:2310.03340v1`), constructing an explicit
$3$-dimensional $4$-subspace inside $A^\sigma \le \mathrm{Alt}_{\mathbb{Q}}(\mathbb{Q}(\zeta_5))$
and proving that $3$ is the maximum achievable dimension of a $4$-subspace in $A^\sigma$.

## Main declarations

* `Papers.«arxiv-2310.03340».ratFifthCyclotomic`,
  `Papers.«arxiv-2310.03340».ratFifthZeta`,
  `Papers.«arxiv-2310.03340».ratFifthGen`,
  `Papers.«arxiv-2310.03340».ratFifthBasis`:
  the cyclotomic field $\mathbb{Q}(\zeta_5)$ of degree $4$, a primitive $5$-th root $\zeta_5$,
  the Galois generator $\sigma : \zeta_5 \mapsto \zeta_5^3$ of order $4$, and the power basis
  $\{1, \zeta_5, \zeta_5^2, \zeta_5^3\}$.
* `Papers.«arxiv-2310.03340».ratFifthQuadForm`,
  `Papers.«arxiv-2310.03340».algebraMap_norm_fixedSubfield_two_ratFifthGen`,
  `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_ratFifthGen_iff`:
  the quadratic form $Q(x, y, z, w) = xy - xz - xw + yz - yw + zw$ governing the $\zeta_5^2 +
  \zeta_5^3$ component of $N_{L/L_2}(b)$ and degeneracy of $f_{b,\sigma}$.
* `Papers.«arxiv-2310.03340».exists_four_subspace_iff_exists_totally_anisotropic`,
  `Papers.«arxiv-2310.03340».sSup_dim_four_subspace_eq_sSup_dim_totally_anisotropic`:
  correspondence between $4$-subspaces of $A^\sigma$ and totally $Q$-anisotropic subspaces of
  $\mathbb{Q}(\zeta_5)$.
* `Papers.«arxiv-2310.03340».legendre_ternary_quadratic`:
  Legendre's ternary quadratic theorem exposed from
  `PaperLib.NumberTheory.QuadraticForm.Legendre`.
* `Papers.«arxiv-2310.03340».witnessBaseSubspace`,
  `Papers.«arxiv-2310.03340».witnessSkewSubspace`,
  `Papers.«arxiv-2310.03340».ratFifthQuadForm_witness_coords`,
  `Papers.«arxiv-2310.03340».four_mul_witness_quad_eq`,
  `Papers.«arxiv-2310.03340».four_mul_ratFifthQuadForm_witness_coords`,
  `Papers.«arxiv-2310.03340».max_dim_four_subspace_eq_three`,
  `Papers.«arxiv-2310.03340».sSup_dim_four_subspace_eq_three`,
  `Papers.«arxiv-2310.03340».max_dim_totally_anisotropic_eq_three`,
  `Papers.«arxiv-2310.03340».sSup_dim_totally_anisotropic_eq_three`:
  the explicit $3$-dimensional totally anisotropic subspace and the proof that the maximum
  dimension of a $4$-subspace inside $A^\sigma$ is $3$.

## Source correspondence

* Section 6 (`\label{totally isotropic}`, `\label{legendre}`, `\label{counter}`):
  * Cyclotomic setup and norm criterion: `ratFifthCyclotomic`, `ratFifthZeta`, `ratFifthGen`,
    `ratFifthBasis`, `ratFifthQuadForm`, `algebraMap_norm_fixedSubfield_two_ratFifthGen`,
    `not_nondegenerate_skewForm_ratFifthGen_iff`.
  * `\label{totally isotropic}`: `exists_four_subspace_iff_exists_totally_anisotropic`,
    `sSup_dim_four_subspace_eq_sSup_dim_totally_anisotropic`.
  * `\label{legendre}`: `legendre_ternary_quadratic`.
  * `\label{counter}`: `witnessBaseSubspace`, `witnessSkewSubspace`,
    `ratFifthQuadForm_witness_coords`, `four_mul_witness_quad_eq`,
    `four_mul_ratFifthQuadForm_witness_coords`, `isConstRankSubspace_witnessSkewSubspace`,
    `finrank_witnessSkewSubspace`, `finrank_le_three_of_isConstRankSubspace_four`,
    `max_dim_four_subspace_eq_three`, `sSup_dim_four_subspace_eq_three`,
    `max_dim_totally_anisotropic_eq_three`, `sSup_dim_totally_anisotropic_eq_three`.

-/

public section

namespace Papers.arxiv_2310_03340

section CyclotomicSetup

/-- The fifth cyclotomic field $L = \mathbb{Q}(\zeta_5)$ over $\mathbb{Q}$. -/
abbrev ratFifthCyclotomic : Type :=
  CyclotomicField 5 ℚ

/-- Definitional unfolding of `ratFifthCyclotomic`. -/
theorem ratFifthCyclotomic_def : ratFifthCyclotomic = CyclotomicField 5 ℚ :=
  rfl

/-- `ratFifthCyclotomic` is a $5$-th cyclotomic extension of $\mathbb{Q}$ for the canonical
$\mathbb{Q}$-algebra structure. -/
theorem isCyclotomicExtension_ratFifthCyclotomic :
    IsCyclotomicExtension {5} ℚ ratFifthCyclotomic := by
  have h : CyclotomicField.algebra 5 ℚ = DivisionRing.toRatAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun
      (Subsingleton.elim (α := ℚ →+* CyclotomicField 5 ℚ) _ _))
  exact h ▸ CyclotomicField.isCyclotomicExtension 5 ℚ

local instance instIsCyclotomicRatFifth : IsCyclotomicExtension {5} ℚ ratFifthCyclotomic :=
  isCyclotomicExtension_ratFifthCyclotomic

/-- A distinguished primitive $5$-th root of unity $\zeta_5$ in `ratFifthCyclotomic`. -/
@[expose] noncomputable def ratFifthZeta : ratFifthCyclotomic :=
  IsCyclotomicExtension.zeta 5 ℚ ratFifthCyclotomic

/-- Definitional unfolding of `ratFifthZeta`. -/
theorem ratFifthZeta_def :
    ratFifthZeta = IsCyclotomicExtension.zeta 5 ℚ ratFifthCyclotomic :=
  rfl

/-- `ratFifthZeta` is a primitive $5$-th root of unity. -/
theorem isPrimitiveRoot_ratFifthZeta : IsPrimitiveRoot ratFifthZeta 5 :=
  IsCyclotomicExtension.zeta_spec 5 ℚ ratFifthCyclotomic

/-- $\zeta_5^5 = 1$. -/
@[simp]
theorem ratFifthZeta_pow_five : ratFifthZeta ^ 5 = 1 :=
  isPrimitiveRoot_ratFifthZeta.pow_eq_one

/-- Cyclotomic relation $\zeta_5^4 = -1 - \zeta_5 - \zeta_5^2 - \zeta_5^3$. -/
theorem ratFifthZeta_pow_four :
    ratFifthZeta ^ 4 = -1 - ratFifthZeta - ratFifthZeta ^ 2 - ratFifthZeta ^ 3 := by
  have hsum : ∑ i ∈ Finset.range 5, ratFifthZeta ^ i = 0 :=
    isPrimitiveRoot_ratFifthZeta.geom_sum_eq_zero (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero] at hsum
  linear_combination hsum

/-- $\mathbb{Q}(\zeta_5)$ has degree $4$ over $\mathbb{Q}$. -/
theorem finrank_ratFifthCyclotomic : Module.finrank ℚ ratFifthCyclotomic = 4 := by
  have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide)
  rw [IsCyclotomicExtension.finrank ratFifthCyclotomic hirr]
  decide

/-- $\mathbb{Q}(\zeta_5) / \mathbb{Q}$ is Galois. -/
theorem isGalois_ratFifthCyclotomic : IsGalois ℚ ratFifthCyclotomic :=
  IsCyclotomicExtension.isGalois {5} ℚ ratFifthCyclotomic

/-- The Galois automorphism $\sigma \in \mathrm{Gal}(\mathbb{Q}(\zeta_5)/\mathbb{Q})$ sending
$\zeta_5 \mapsto \zeta_5^3$. -/
@[expose] noncomputable def ratFifthGen :
    ratFifthCyclotomic ≃ₐ[ℚ] ratFifthCyclotomic :=
  (IsCyclotomicExtension.autEquivPow (n := 5) ratFifthCyclotomic
    (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
    (ZMod.unitOfCoprime (n := 5) 3 (by decide))

/-- Definitional unfolding of `ratFifthGen`. -/
theorem ratFifthGen_def :
    ratFifthGen =
      (IsCyclotomicExtension.autEquivPow (n := 5) ratFifthCyclotomic
        (Polynomial.cyclotomic.irreducible_rat (by decide))).symm
        (ZMod.unitOfCoprime (n := 5) 3 (by decide)) :=
  rfl

/-- $\sigma(\zeta_5) = \zeta_5^3$. -/
@[simp, grind =]
theorem ratFifthGen_zeta : ratFifthGen ratFifthZeta = ratFifthZeta ^ 3 := by
  rw [ratFifthGen_def, ratFifthZeta_def,
    IsCyclotomicExtension.autEquivPow_symm_apply_zeta (n := 5) ratFifthCyclotomic
      (Polynomial.cyclotomic.irreducible_rat (by decide))
      (ZMod.unitOfCoprime (n := 5) 3 (by decide))]
  have hval :
      ((ZMod.unitOfCoprime (n := 5) 3 (by decide) : (ZMod 5)ˣ) : ZMod 5).val = 3 := by
    decide
  rw [hval]

private lemma orderOf_zmod5_unit_three :
    orderOf (ZMod.unitOfCoprime (n := 5) 3 (by decide) : (ZMod 5)ˣ) = 4 := by
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime (n := 5) 3 (by decide)
  refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hm4 ↦ ?_⟩
  interval_cases m <;> decide

/-- The automorphism $\sigma$ has order $4$. -/
theorem orderOf_ratFifthGen : orderOf ratFifthGen = 4 := by
  let e := IsCyclotomicExtension.autEquivPow (n := 5) ratFifthCyclotomic
    (Polynomial.cyclotomic.irreducible_rat (by decide))
  have hord : orderOf (e.symm (ZMod.unitOfCoprime (n := 5) 3 (by decide))) =
      orderOf (ZMod.unitOfCoprime (n := 5) 3 (by decide) : (ZMod 5)ˣ) :=
    orderOf_injective e.symm.toMonoidHom e.symm.injective _
  rw [ratFifthGen_def, hord, orderOf_zmod5_unit_three]

/-- $\sigma^2 \neq 1$. -/
theorem ratFifthGen_sq_ne_one : ratFifthGen ^ 2 ≠ 1 := by
  intro h
  have hdvd : orderOf ratFifthGen ∣ 2 := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_ratFifthGen] at hdvd
  omega

/-- Every $\mathbb{Q}$-automorphism of $\mathbb{Q}(\zeta_5)$ lies in $\langle \sigma \rangle$. -/
theorem mem_zpowers_ratFifthGen (τ : ratFifthCyclotomic ≃ₐ[ℚ] ratFifthCyclotomic) :
    τ ∈ Subgroup.zpowers ratFifthGen := by
  let e := IsCyclotomicExtension.autEquivPow (n := 5) ratFifthCyclotomic
    (Polynomial.cyclotomic.irreducible_rat (by decide))
  let u : (ZMod 5)ˣ := ZMod.unitOfCoprime (n := 5) 3 (by decide)
  have hall : ∀ t : (ZMod 5)ˣ, t = u ^ 0 ∨ t = u ^ 1 ∨ t = u ^ 2 ∨ t = u ^ 3 := by decide
  have hτ : ∀ k : ℕ, e τ = u ^ k → τ ∈ Subgroup.zpowers ratFifthGen := by
    intro k hk
    have hpow : τ = ratFifthGen ^ k := by
      have hk' := congrArg e.symm hk
      rw [e.symm_apply_apply, map_pow] at hk'
      exact hk'
    rw [hpow]
    exact pow_mem (Subgroup.mem_zpowers ratFifthGen) k
  rcases hall (e τ) with h | h | h | h
  · exact hτ 0 h
  · exact hτ 1 h
  · exact hτ 2 h
  · exact hτ 3 h

/-- The $\mathbb{Q}$-basis $\{1, \zeta_5, \zeta_5^2, \zeta_5^3\}$ of $\mathbb{Q}(\zeta_5)$. -/
@[expose] noncomputable def ratFifthBasis : Module.Basis (Fin 4) ℚ ratFifthCyclotomic :=
  (isPrimitiveRoot_ratFifthZeta.powerBasis ℚ).basis.reindex
    (finCongr (by rw [← (isPrimitiveRoot_ratFifthZeta.powerBasis ℚ).finrank,
      finrank_ratFifthCyclotomic]))

/-- Definitional unfolding of `ratFifthBasis`. -/
theorem ratFifthBasis_def :
    ratFifthBasis =
      (isPrimitiveRoot_ratFifthZeta.powerBasis ℚ).basis.reindex
        (finCongr (by rw [← (isPrimitiveRoot_ratFifthZeta.powerBasis ℚ).finrank,
          finrank_ratFifthCyclotomic])) :=
  rfl

/-- Evaluating `ratFifthBasis` at index `i : Fin 4` gives $\zeta_5^i$. -/
@[simp, grind =]
theorem ratFifthBasis_apply (i : Fin 4) : ratFifthBasis i = ratFifthZeta ^ (i : ℕ) := by
  simp only [ratFifthBasis_def, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    IsPrimitiveRoot.powerBasis_gen, finCongr_symm, finCongr_apply, Fin.val_cast]

/-- `ratFifthBasis 0 = 1`. -/
theorem ratFifthBasis_zero : ratFifthBasis 0 = 1 := by
  simp [ratFifthBasis_apply]

/-- `ratFifthBasis 1 = ratFifthZeta`. -/
theorem ratFifthBasis_one : ratFifthBasis 1 = ratFifthZeta := by
  simp [ratFifthBasis_apply]

/-- `ratFifthBasis 2 = ratFifthZeta ^ 2`. -/
theorem ratFifthBasis_two : ratFifthBasis 2 = ratFifthZeta ^ 2 := by
  simp [ratFifthBasis_apply]

/-- `ratFifthBasis 3 = ratFifthZeta ^ 3`. -/
theorem ratFifthBasis_three : ratFifthBasis 3 = ratFifthZeta ^ 3 := by
  simp [ratFifthBasis_apply]

/-- Any $b \in \mathbb{Q}(\zeta_5)$ expands in the power basis as
$x \cdot 1 + y \cdot \zeta_5 + z \cdot \zeta_5^2 + w \cdot \zeta_5^3$. -/
theorem ratFifthCyclotomic_eq_coords (b : ratFifthCyclotomic) :
    b = ratFifthBasis.repr b 0 • (1 : ratFifthCyclotomic) +
      ratFifthBasis.repr b 1 • ratFifthZeta +
      ratFifthBasis.repr b 2 • ratFifthZeta ^ 2 +
      ratFifthBasis.repr b 3 • ratFifthZeta ^ 3 := by
  conv_lhs => rw [← ratFifthBasis.sum_repr b, Fin.sum_univ_four]
  simp only [ratFifthBasis_zero, ratFifthBasis_one, ratFifthBasis_two, ratFifthBasis_three]
  abel

/-- Coordinate extraction on a linear combination of $\{1, \zeta_5, \zeta_5^2, \zeta_5^3\}$. -/
theorem ratFifthBasis_repr_coords (x y z w : ℚ) (i : Fin 4) :
    ratFifthBasis.repr
        (x • (1 : ratFifthCyclotomic) + y • ratFifthZeta +
          z • ratFifthZeta ^ 2 + w • ratFifthZeta ^ 3) i =
      ![x, y, z, w] i := by
  rw [← ratFifthBasis_three, ← ratFifthBasis_two, ← ratFifthBasis_one, ← ratFifthBasis_zero]
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Module.Basis.repr_self]
  fin_cases i <;> simp

end CyclotomicSetup

section QuadraticFormAndNorm

/-- The quadratic form $Q(x, y, z, w) = xy - xz - xw + yz - yw + zw$ on
$\mathbb{Q}(\zeta_5)$ in the power basis $\{1, \zeta_5, \zeta_5^2, \zeta_5^3\}$. -/
@[expose] noncomputable def ratFifthQuadForm : QuadraticForm ℚ ratFifthCyclotomic :=
  (QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 1 -
    QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 2 -
    QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 3 +
    QuadraticMap.proj (R := ℚ) (n := Fin 4) 1 2 -
    QuadraticMap.proj (R := ℚ) (n := Fin 4) 1 3 +
    QuadraticMap.proj (R := ℚ) (n := Fin 4) 2 3).comp ratFifthBasis.equivFun.toLinearMap

/-- Definitional unfolding of `ratFifthQuadForm`. -/
theorem ratFifthQuadForm_def :
    ratFifthQuadForm =
      (QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 1 -
        QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 2 -
        QuadraticMap.proj (R := ℚ) (n := Fin 4) 0 3 +
        QuadraticMap.proj (R := ℚ) (n := Fin 4) 1 2 -
        QuadraticMap.proj (R := ℚ) (n := Fin 4) 1 3 +
        QuadraticMap.proj (R := ℚ) (n := Fin 4) 2 3).comp ratFifthBasis.equivFun.toLinearMap :=
  rfl

/-- Evaluating `ratFifthQuadForm` at an arbitrary `b : ratFifthCyclotomic` in terms of
`ratFifthBasis.repr b`. -/
@[grind =]
theorem ratFifthQuadForm_apply (b : ratFifthCyclotomic) :
    ratFifthQuadForm b =
      ratFifthBasis.repr b 0 * ratFifthBasis.repr b 1 -
        ratFifthBasis.repr b 0 * ratFifthBasis.repr b 2 -
        ratFifthBasis.repr b 0 * ratFifthBasis.repr b 3 +
        ratFifthBasis.repr b 1 * ratFifthBasis.repr b 2 -
        ratFifthBasis.repr b 1 * ratFifthBasis.repr b 3 +
        ratFifthBasis.repr b 2 * ratFifthBasis.repr b 3 := by
  simp [ratFifthQuadForm_def]

/-- Evaluating `ratFifthQuadForm` on $x + y\zeta_5 + z\zeta_5^2 + w\zeta_5^3$. -/
theorem ratFifthQuadForm_apply_coords (x y z w : ℚ) :
    ratFifthQuadForm
        (x • (1 : ratFifthCyclotomic) + y • ratFifthZeta +
          z • ratFifthZeta ^ 2 + w • ratFifthZeta ^ 3) =
      x * y - x * z - x * w + y * z - y * w + z * w := by
  simp only [ratFifthQuadForm_apply, ratFifthBasis_repr_coords]
  simp

/-- `ratFifthQuadForm 1 = 0`. -/
@[simp]
theorem ratFifthQuadForm_one : ratFifthQuadForm 1 = 0 := by
  rw [← ratFifthBasis_zero, ratFifthQuadForm_apply, Module.Basis.repr_self]
  simp

private lemma ratFifth_smul_eq (c : ℚ) (x : ratFifthCyclotomic) :
    c • x = algebraMap ℚ ratFifthCyclotomic c * x := by
  have halg : CyclotomicField.algebra 5 ℚ = DivisionRing.toRatAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun
      (Subsingleton.elim (α := ℚ →+* CyclotomicField 5 ℚ) _ _))
  have hsmul : c • x =
      (@Algebra.toModule ℚ ratFifthCyclotomic _ _ (CyclotomicField.algebra 5 ℚ)).smul c x :=
    rfl
  rw [hsmul, halg]
  exact Algebra.smul_def c x

private lemma ratFifthGen_sq_zeta : (ratFifthGen ^ 2) ratFifthZeta = ratFifthZeta ^ 4 := by
  rw [sq, AlgEquiv.mul_apply, ratFifthGen_zeta, map_pow, ratFifthGen_zeta, ← pow_mul]
  have h9 : (ratFifthZeta : ratFifthCyclotomic) ^ 9 = ratFifthZeta ^ 5 * ratFifthZeta ^ 4 := by
    ring
  rw [h9, ratFifthZeta_pow_five, one_mul]

private lemma ratFifthGen_sq_zeta_sq :
    (ratFifthGen ^ 2) (ratFifthZeta ^ 2) = ratFifthZeta ^ 3 := by
  rw [map_pow, ratFifthGen_sq_zeta, ← pow_mul]
  have h8 : (ratFifthZeta : ratFifthCyclotomic) ^ 8 = ratFifthZeta ^ 5 * ratFifthZeta ^ 3 := by
    ring
  rw [h8, ratFifthZeta_pow_five, one_mul]

private lemma ratFifthGen_sq_zeta_cube :
    (ratFifthGen ^ 2) (ratFifthZeta ^ 3) = ratFifthZeta ^ 2 := by
  rw [map_pow, ratFifthGen_sq_zeta, ← pow_mul]
  have h12 : (ratFifthZeta : ratFifthCyclotomic) ^ 12 =
      (ratFifthZeta ^ 5) ^ 2 * ratFifthZeta ^ 2 := by
    ring
  rw [h12, ratFifthZeta_pow_five, one_pow, one_mul]

private lemma ratFifthGen_sq_smul (c : ℚ) (x : ratFifthCyclotomic) :
    (ratFifthGen ^ 2) (c • x) = c • (ratFifthGen ^ 2) x := by
  simp_rw [ratFifth_smul_eq, map_mul, AlgEquiv.commutes]

/-- Explicit expansion of the relative norm $N_{L/L_2}(b)$ in the basis $\{1, \zeta_5^2 +
\zeta_5^3\}$ of $L_2 / \mathbb{Q}$: the coefficient of $\zeta_5^2 + \zeta_5^3$ is
$-Q(x, y, z, w)$. -/
theorem algebraMap_norm_fixedSubfield_two_ratFifthGen (b : ratFifthCyclotomic) :
    (Algebra.norm (fixedSubfield ℚ ratFifthCyclotomic ratFifthGen 2) b : ratFifthCyclotomic) =
      (ratFifthBasis.repr b 0 ^ 2 + ratFifthBasis.repr b 1 ^ 2 +
          ratFifthBasis.repr b 2 ^ 2 + ratFifthBasis.repr b 3 ^ 2 -
          ratFifthBasis.repr b 0 * ratFifthBasis.repr b 1 -
          ratFifthBasis.repr b 1 * ratFifthBasis.repr b 2 -
          ratFifthBasis.repr b 2 * ratFifthBasis.repr b 3) •
          (1 : ratFifthCyclotomic) -
        (ratFifthQuadForm b) • (ratFifthZeta ^ 2 + ratFifthZeta ^ 3) := by
  have hgal : IsGalois ℚ ratFifthCyclotomic := isGalois_ratFifthCyclotomic
  have heven : Even (Module.finrank ℚ ratFifthCyclotomic) := by
    rw [finrank_ratFifthCyclotomic]
    exact ⟨2, rfl⟩
  rw [algebraMap_norm_fixedSubfield_two_eq_prod mem_zpowers_ratFifthGen heven b,
    finrank_ratFifthCyclotomic]
  norm_num only
  rw [Finset.prod_range_succ, Finset.prod_range_one, mul_zero, pow_zero, AlgEquiv.one_apply,
    mul_one]
  set c := ratFifthBasis.repr b
  have hb : b = c 0 • (1 : ratFifthCyclotomic) + c 1 • ratFifthZeta +
      c 2 • ratFifthZeta ^ 2 + c 3 • ratFifthZeta ^ 3 :=
    ratFifthCyclotomic_eq_coords b
  have hσ2b : (ratFifthGen ^ 2) b =
      c 0 • (1 : ratFifthCyclotomic) + c 1 • ratFifthZeta ^ 4 +
        c 2 • ratFifthZeta ^ 3 + c 3 • ratFifthZeta ^ 2 := by
    nth_rw 1 [hb]
    rw [map_add, map_add, map_add, ratFifthGen_sq_smul, ratFifthGen_sq_smul,
      ratFifthGen_sq_smul, ratFifthGen_sq_smul, map_one,
      ratFifthGen_sq_zeta, ratFifthGen_sq_zeta_sq, ratFifthGen_sq_zeta_cube]
  rw [ratFifthQuadForm_apply]
  change b * (ratFifthGen ^ 2) b = _
  rw [hσ2b]
  nth_rw 1 [hb]
  simp_rw [ratFifth_smul_eq, mul_one]
  set X : ratFifthCyclotomic := algebraMap ℚ ratFifthCyclotomic (c 0)
  set Y : ratFifthCyclotomic := algebraMap ℚ ratFifthCyclotomic (c 1)
  set Z : ratFifthCyclotomic := algebraMap ℚ ratFifthCyclotomic (c 2)
  set W : ratFifthCyclotomic := algebraMap ℚ ratFifthCyclotomic (c 3)
  simp only [map_sub, map_add, map_mul, map_pow]
  have hζ4 : ratFifthZeta ^ 4 = -1 - ratFifthZeta - ratFifthZeta ^ 2 - ratFifthZeta ^ 3 :=
    ratFifthZeta_pow_four
  have hζ5 : ratFifthZeta ^ 5 = 1 := ratFifthZeta_pow_five
  have hζ6 : ratFifthZeta ^ 6 = ratFifthZeta := by
    calc ratFifthZeta ^ 6 = ratFifthZeta ^ 5 * ratFifthZeta := by ring
      _ = ratFifthZeta := by rw [hζ5, one_mul]
  have hζ7 : ratFifthZeta ^ 7 = ratFifthZeta ^ 2 := by
    calc ratFifthZeta ^ 7 = ratFifthZeta ^ 5 * ratFifthZeta ^ 2 := by ring
      _ = ratFifthZeta ^ 2 := by rw [hζ5, one_mul]
  ring_nf
  rw [hζ7, hζ6, hζ5, hζ4]
  ring

/-- The skew-form $f_{b,\sigma}$ is degenerate if and only if $Q(b) = 0$. -/
theorem not_nondegenerate_skewForm_ratFifthGen_iff (b : ratFifthCyclotomic) :
    ¬ (skewForm ℚ ratFifthCyclotomic ratFifthGen b :
        LinearMap.BilinForm ℚ ratFifthCyclotomic).Nondegenerate ↔
      ratFifthQuadForm b = 0 := by
  have hgal : IsGalois ℚ ratFifthCyclotomic := isGalois_ratFifthCyclotomic
  rw [not_nondegenerate_skewForm_iff_norm_mem_range mem_zpowers_ratFifthGen b,
    algebraMap_norm_fixedSubfield_two_ratFifthGen]
  set c := ratFifthBasis.repr b
  set α : ℚ := c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 - c 0 * c 1 - c 1 * c 2 - c 2 * c 3
  have hα : α • (1 : ratFifthCyclotomic) = algebraMap ℚ ratFifthCyclotomic α := by
    rw [ratFifth_smul_eq, mul_one]
  rw [hα]
  constructor
  · rintro ⟨r, hr⟩
    have heq : (ratFifthQuadForm b) • (ratFifthZeta ^ 2 + ratFifthZeta ^ 3) =
        (α - r) • (1 : ratFifthCyclotomic) := by
      simp_rw [ratFifth_smul_eq, mul_one, map_sub]
      rw [ratFifth_smul_eq] at hr
      linear_combination hr
    have hcoeff := congrArg (fun x ↦ ratFifthBasis.repr x 2) heq
    rw [← ratFifthBasis_three, ← ratFifthBasis_two, ← ratFifthBasis_zero,
      map_smul, map_add, map_smul] at hcoeff
    simp only [Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      Module.Basis.repr_self] at hcoeff
    simpa using hcoeff
  · intro hq
    refine ⟨α, ?_⟩
    rw [hq, ratFifth_smul_eq, map_zero, zero_mul, sub_zero]

/-- The skew-form $f_{b,\sigma}$ is nondegenerate if and only if $Q(b) \neq 0$. -/
theorem nondegenerate_skewForm_ratFifthGen_iff (b : ratFifthCyclotomic) :
    (skewForm ℚ ratFifthCyclotomic ratFifthGen b :
        LinearMap.BilinForm ℚ ratFifthCyclotomic).Nondegenerate ↔
      ratFifthQuadForm b ≠ 0 :=
  not_iff_not.mp (by simpa using not_nondegenerate_skewForm_ratFifthGen_iff b)

end QuadraticFormAndNorm

section TotallyAnisotropicCorrespondence

/-- A subspace $U \le L$ is totally anisotropic for `ratFifthQuadForm` if and only if
`ratFifthQuadForm.restrict U` is anisotropic. -/
theorem anisotropic_restrict_ratFifthQuadForm_iff (U : Submodule ℚ ratFifthCyclotomic) :
    (ratFifthQuadForm.restrict U).Anisotropic ↔
      ∀ b ∈ U, ratFifthQuadForm b = 0 → b = 0 := by
  constructor
  · intro h b hb hqb
    exact congrArg Subtype.val (h ⟨b, hb⟩ hqb)
  · intro h ⟨b, hb⟩ hqb
    exact Subtype.ext (h b hb hqb)

/-- There exists a $d$-dimensional $4$-subspace of alternating forms inside $A^\sigma$ if and only
if there exists a $d$-dimensional totally $Q$-anisotropic $\mathbb{Q}$-subspace of
$\mathbb{Q}(\zeta_5)$. -/
theorem exists_four_subspace_iff_exists_totally_anisotropic (d : ℕ) :
    (∃ W : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ),
        W ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen ∧
        Module.finrank ℚ W = d ∧ IsConstRankSubspace 4 W) ↔
      (∃ U : Submodule ℚ ratFifthCyclotomic,
        Module.finrank ℚ U = d ∧ ∀ b ∈ U, ratFifthQuadForm b = 0 → b = 0) := by
  have hφ_inj :
      Function.Injective (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one ratFifthGen_sq_ne_one b).mp hb
  constructor
  · rintro ⟨W, hW_le, hW_dim, hW_rank⟩
    refine ⟨W.comap (skewFormMap ℚ ratFifthCyclotomic ratFifthGen), ?_, ?_⟩
    · have hmap :
          (W.comap (skewFormMap ℚ ratFifthCyclotomic ratFifthGen)).map
            (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) = W := by
        rw [Submodule.map_comap_eq, ← skewSubspace_def, inf_of_le_right hW_le]
      rw [← (Submodule.equivMapOfInjective
          (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) hφ_inj _).symm.finrank_eq,
        hmap, hW_dim]
    · intro b hb hqb
      by_contra hb0
      have hf_mem : skewForm ℚ ratFifthCyclotomic ratFifthGen b ∈ W := hb
      have hf_ne : skewForm ℚ ratFifthCyclotomic ratFifthGen b ≠ 0 := by
        intro h0
        exact hb0 ((skewForm_eq_zero_iff_of_sq_ne_one ratFifthGen_sq_ne_one b).mp h0)
      have hrk : bilinRank (skewForm ℚ ratFifthCyclotomic ratFifthGen b :
          LinearMap.BilinForm ℚ ratFifthCyclotomic) = Module.finrank ℚ ratFifthCyclotomic := by
        rw [finrank_ratFifthCyclotomic]
        exact hW_rank _ hf_mem hf_ne
      have hnd := (bilinRank_eq_finrank_iff_nondegenerate _).mp hrk
      exact ((nondegenerate_skewForm_ratFifthGen_iff b).mp hnd) hqb
  · rintro ⟨U, hU_dim, hU_aniso⟩
    refine ⟨U.map (skewFormMap ℚ ratFifthCyclotomic ratFifthGen),
      by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩, ?_, ?_⟩
    · rw [← (Submodule.equivMapOfInjective
          (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) hφ_inj U).finrank_eq, hU_dim]
    · rw [← finrank_ratFifthCyclotomic, isConstRankSubspace_finrank_iff_nondegenerate]
      rintro f ⟨b, hbU, rfl⟩ hf_ne
      have hb0 : b ≠ 0 := by
        rintro rfl
        exact hf_ne (map_zero (skewFormMap ℚ ratFifthCyclotomic ratFifthGen))
      have hqb : ratFifthQuadForm b ≠ 0 := fun hq ↦ hb0 (hU_aniso b hbU hq)
      exact (nondegenerate_skewForm_ratFifthGen_iff b).mpr hqb

/-- The supremum of dimensions of $4$-subspaces inside $A^\sigma$ equals the supremum of
dimensions of totally $Q$-anisotropic subspaces of $\mathbb{Q}(\zeta_5)$. -/
theorem sSup_dim_four_subspace_eq_sSup_dim_totally_anisotropic :
    sSup {d : ℕ | ∃ W : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ),
        W ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen ∧
        Module.finrank ℚ W = d ∧ IsConstRankSubspace 4 W} =
      sSup {d : ℕ | ∃ U : Submodule ℚ ratFifthCyclotomic,
        Module.finrank ℚ U = d ∧ ∀ b ∈ U, ratFifthQuadForm b = 0 → b = 0} := by
  congr 1
  ext d
  exact exists_four_subspace_iff_exists_totally_anisotropic d

end TotallyAnisotropicCorrespondence

section LegendreBridge

/-- **Legendre's Ternary Quadratic Theorem**: for integers $a, b, c$ with $abc$ squarefree
(in particular $abc \neq 0$), $a X^2 + b Y^2 + c Z^2 = 0$ has a nontrivial integer solution if
and only if $a, b, c$ do not all share the same strict sign and $-bc, -ac, -ab$ are squares modulo
$|a|, |b|, |c|$ respectively. -/
theorem legendre_ternary_quadratic {a b c : ℤ} (hsq : Squarefree (a * b * c)) :
    (∃ X Y Z : ℤ, (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ a * X ^ 2 + b * Y ^ 2 + c * Z ^ 2 = 0) ↔
      (¬ (0 < a ∧ 0 < b ∧ 0 < c) ∧ ¬ (a < 0 ∧ b < 0 ∧ c < 0)) ∧
      IsSquare (-(b * c) : ZMod a.natAbs) ∧
      IsSquare (-(a * c) : ZMod b.natAbs) ∧
      IsSquare (-(a * b) : ZMod c.natAbs) :=
  Int.exists_nontrivial_diagTernary_eq_zero_iff hsq

end LegendreBridge

section WitnessAndOptimality

/-- The $3$-dimensional $\mathbb{Q}$-subspace
$U = \mathrm{span}_{\mathbb{Q}}\{\zeta_5 + \zeta_5^2, -1 + \zeta_5^3, 1 + \zeta_5\}$
of $\mathbb{Q}(\zeta_5)$. -/
@[expose] noncomputable def witnessBaseSubspace : Submodule ℚ ratFifthCyclotomic :=
  Submodule.span ℚ
    {ratFifthZeta + ratFifthZeta ^ 2, -1 + ratFifthZeta ^ 3, 1 + ratFifthZeta}

/-- Definitional unfolding of `witnessBaseSubspace`. -/
theorem witnessBaseSubspace_def :
    witnessBaseSubspace =
      Submodule.span ℚ
        {ratFifthZeta + ratFifthZeta ^ 2, -1 + ratFifthZeta ^ 3, 1 + ratFifthZeta} :=
  rfl

/-- The $3$-dimensional $4$-subspace $\mathcal{W} = \{f_{b,\sigma} \mid b \in U\}$ inside
$A^\sigma$. -/
@[expose] noncomputable def witnessSkewSubspace :
    Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ) :=
  witnessBaseSubspace.map (skewFormMap ℚ ratFifthCyclotomic ratFifthGen)

/-- Definitional unfolding of `witnessSkewSubspace`. -/
theorem witnessSkewSubspace_def :
    witnessSkewSubspace =
      witnessBaseSubspace.map (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) :=
  rfl

/-- Restriction of `ratFifthQuadForm` to $U$:
$Q(c_1(\zeta_5 + \zeta_5^2) + c_2(-1 + \zeta_5^3) + c_3(1 + \zeta_5)) =
c_1^2 + c_2^2 + c_3^2 + c_1 c_3 - 3 c_2 c_3$. -/
theorem ratFifthQuadForm_witness_coords (c₁ c₂ c₃ : ℚ) :
    ratFifthQuadForm
        (c₁ • (ratFifthZeta + ratFifthZeta ^ 2) +
          c₂ • (-1 + ratFifthZeta ^ 3) +
          c₃ • (1 + ratFifthZeta)) =
      c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₁ * c₃ - 3 * c₂ * c₃ := by
  have heq :
      c₁ • (ratFifthZeta + ratFifthZeta ^ 2) +
          c₂ • (-1 + ratFifthZeta ^ 3) +
          c₃ • (1 + ratFifthZeta) =
        (-c₂ + c₃) • (1 : ratFifthCyclotomic) +
          (c₁ + c₃) • ratFifthZeta +
          c₁ • ratFifthZeta ^ 2 +
          c₂ • ratFifthZeta ^ 3 := by
    module
  rw [heq, ratFifthQuadForm_apply_coords]
  ring

/-- Diagonalization identity:
$4(c_1^2 + c_2^2 + c_3^2 + c_1 c_3 - 3 c_2 c_3) =
(2 c_1 + c_3)^2 + (2 c_2 - 3 c_3)^2 - 6 c_3^2$. -/
theorem four_mul_witness_quad_eq (c₁ c₂ c₃ : ℚ) :
    4 * (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₁ * c₃ - 3 * c₂ * c₃) =
      (2 * c₁ + c₃) ^ 2 + (2 * c₂ - 3 * c₃) ^ 2 - 6 * c₃ ^ 2 := by
  ring

/-- Diagonalization of `4 * ratFifthQuadForm` on the witness basis coordinates. -/
theorem four_mul_ratFifthQuadForm_witness_coords (c₁ c₂ c₃ : ℚ) :
    4 * ratFifthQuadForm
        (c₁ • (ratFifthZeta + ratFifthZeta ^ 2) +
          c₂ • (-1 + ratFifthZeta ^ 3) +
          c₃ • (1 + ratFifthZeta)) =
      (2 * c₁ + c₃) ^ 2 + (2 * c₂ - 3 * c₃) ^ 2 - 6 * c₃ ^ 2 := by
  rw [ratFifthQuadForm_witness_coords]
  exact four_mul_witness_quad_eq c₁ c₂ c₃

private lemma witnessVecs_linearIndependent :
    LinearIndependent ℚ
      ![ratFifthZeta + ratFifthZeta ^ 2, -1 + ratFifthZeta ^ 3, 1 + ratFifthZeta] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hc
  have heq :
      (-c 1 + c 2) • (1 : ratFifthCyclotomic) +
          (c 0 + c 2) • ratFifthZeta +
          c 0 • ratFifthZeta ^ 2 +
          c 1 • ratFifthZeta ^ 3 = 0 := by
    rw [← hc]
    module
  have h2 := congrArg (fun x ↦ ratFifthBasis.repr x 2) heq
  have h3 := congrArg (fun x ↦ ratFifthBasis.repr x 3) heq
  have h0 := congrArg (fun x ↦ ratFifthBasis.repr x 0) heq
  simp only [ratFifthBasis_repr_coords, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.tail_cons,
    Matrix.head_cons] at h2 h3 h0
  have hc0 : c 0 = 0 := h2
  have hc1 : c 1 = 0 := h3
  have hc2 : c 2 = 0 := by linarith
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2

/-- $\dim_{\mathbb{Q}}(U) = 3$. -/
theorem finrank_witnessBaseSubspace : Module.finrank ℚ witnessBaseSubspace = 3 := by
  have hset :
      Set.range ![ratFifthZeta + ratFifthZeta ^ 2, -1 + ratFifthZeta ^ 3, 1 + ratFifthZeta] =
        {ratFifthZeta + ratFifthZeta ^ 2, -1 + ratFifthZeta ^ 3, 1 + ratFifthZeta} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  rw [witnessBaseSubspace_def, ← hset, finrank_span_eq_card witnessVecs_linearIndependent,
    Fintype.card_fin]

/-- Every element of $U$ is a $\mathbb{Q}$-linear combination of the three basis vectors. -/
theorem mem_witnessBaseSubspace_iff (b : ratFifthCyclotomic) :
    b ∈ witnessBaseSubspace ↔
      ∃ c₁ c₂ c₃ : ℚ,
        b = c₁ • (ratFifthZeta + ratFifthZeta ^ 2) +
          c₂ • (-1 + ratFifthZeta ^ 3) +
          c₃ • (1 + ratFifthZeta) := by
  constructor
  · intro hb
    rw [witnessBaseSubspace_def, Submodule.mem_span_insert] at hb
    rcases hb with ⟨c₁, y, hy, rfl⟩
    rw [Submodule.mem_span_insert] at hy
    rcases hy with ⟨c₂, z, hz, rfl⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c₃, rfl⟩
    exact ⟨c₁, c₂, c₃, by module⟩
  · rintro ⟨c₁, c₂, c₃, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- The subspace $U$ is totally anisotropic with respect to `ratFifthQuadForm`. -/
theorem anisotropic_witnessBaseSubspace :
    ∀ b ∈ witnessBaseSubspace, ratFifthQuadForm b = 0 → b = 0 := by
  intro b hb hqb
  obtain ⟨c₁, c₂, c₃, rfl⟩ := (mem_witnessBaseSubspace_iff b).mp hb
  have h4 : (2 * c₁ + c₃) ^ 2 + (2 * c₂ - 3 * c₃) ^ 2 - 6 * c₃ ^ 2 = 0 := by
    rw [← four_mul_ratFifthQuadForm_witness_coords, hqb, mul_zero]
  have hdiag :
      QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1, -6]
        ![2 * c₁ + c₃, 2 * c₂ - 3 * c₃, c₃] = 0 := by
    rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul]
    linarith
  have hvec := QuadraticForm.anisotropic_weightedSumSquares_one_one_neg_six _ hdiag
  have h0 : 2 * c₁ + c₃ = 0 := congrFun hvec 0
  have h1 : 2 * c₂ - 3 * c₃ = 0 := congrFun hvec 1
  have h2 : c₃ = 0 := congrFun hvec 2
  have hc₁ : c₁ = 0 := by linarith
  have hc₂ : c₂ = 0 := by linarith
  rw [hc₁, hc₂, h2]
  module

/-- `witnessSkewSubspace` is contained in
$A^\sigma = \mathrm{skewSubspace}\;\mathbb{Q}\;L\;\sigma$. -/
theorem witnessSkewSubspace_le :
    witnessSkewSubspace ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen := by
  rintro _ ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

/-- $\dim_{\mathbb{Q}}(\mathcal{W}) = 3$. -/
theorem finrank_witnessSkewSubspace : Module.finrank ℚ witnessSkewSubspace = 3 := by
  have hφ_inj :
      Function.Injective (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one ratFifthGen_sq_ne_one b).mp hb
  rw [witnessSkewSubspace_def,
    ← (Submodule.equivMapOfInjective
      (skewFormMap ℚ ratFifthCyclotomic ratFifthGen) hφ_inj _).finrank_eq,
    finrank_witnessBaseSubspace]

/-- Every nonzero form in $\mathcal{W}$ has rank $4$, so $\mathcal{W}$ is a $4$-subspace. -/
theorem isConstRankSubspace_witnessSkewSubspace : IsConstRankSubspace 4 witnessSkewSubspace := by
  rw [← finrank_ratFifthCyclotomic, isConstRankSubspace_finrank_iff_nondegenerate]
  rintro f ⟨b, hbU, rfl⟩ hf_ne
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hf_ne (map_zero (skewFormMap ℚ ratFifthCyclotomic ratFifthGen))
  have hqb : ratFifthQuadForm b ≠ 0 := fun hq ↦ hb0 (anisotropic_witnessBaseSubspace b hbU hq)
  exact (nondegenerate_skewForm_ratFifthGen_iff b).mpr hqb

/-- Any $4$-subspace inside $A^\sigma$ has dimension at most $3$. -/
theorem finrank_le_three_of_isConstRankSubspace_four
    (W : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ))
    (hW_le : W ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen)
    (hW_rank : IsConstRankSubspace 4 W) :
    Module.finrank ℚ W ≤ 3 := by
  obtain ⟨U, hU_dim, hU_aniso⟩ :=
    (exists_four_subspace_iff_exists_totally_anisotropic (Module.finrank ℚ W)).mp
      ⟨W, hW_le, rfl, hW_rank⟩
  have h1_not_mem : (1 : ratFifthCyclotomic) ∉ U := fun hmem ↦
    one_ne_zero (hU_aniso 1 hmem ratFifthQuadForm_one)
  have hU_lt : U < ⊤ := lt_top_iff_ne_top.mpr fun hEq ↦ h1_not_mem (hEq ▸ Submodule.mem_top)
  have hfin_lt : Module.finrank ℚ U < Module.finrank ℚ (⊤ : Submodule ℚ ratFifthCyclotomic) :=
    Submodule.finrank_lt_finrank_of_lt hU_lt
  rw [finrank_top, finrank_ratFifthCyclotomic, hU_dim] at hfin_lt
  omega

/-- The maximum dimension of a $4$-subspace inside $A^\sigma \le \mathrm{Alt}_4(\mathbb{Q})$ is
$3$. -/
theorem max_dim_four_subspace_eq_three :
    IsGreatest
      {d : ℕ | ∃ W : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ),
        W ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen ∧
        Module.finrank ℚ W = d ∧ IsConstRankSubspace 4 W}
      3 := by
  refine ⟨⟨witnessSkewSubspace, witnessSkewSubspace_le, finrank_witnessSkewSubspace,
    isConstRankSubspace_witnessSkewSubspace⟩, ?_⟩
  rintro d ⟨W, hW_le, rfl, hW_rank⟩
  exact finrank_le_three_of_isConstRankSubspace_four W hW_le hW_rank

/-- The supremum of dimensions of $4$-subspaces inside
$A^\sigma \le \mathrm{Alt}_4(\mathbb{Q})$ equals $3$. -/
theorem sSup_dim_four_subspace_eq_three :
    sSup {d : ℕ | ∃ W : Submodule ℚ (LinearMap.BilinMap.altSubmodule ℚ ratFifthCyclotomic ℚ),
        W ≤ skewSubspace ℚ ratFifthCyclotomic ratFifthGen ∧
        Module.finrank ℚ W = d ∧ IsConstRankSubspace 4 W} = 3 :=
  max_dim_four_subspace_eq_three.csSup_eq

/-- The maximum dimension of a totally $Q$-anisotropic $\mathbb{Q}$-subspace of
$\mathbb{Q}(\zeta_5)$ is $3$. -/
theorem max_dim_totally_anisotropic_eq_three :
    IsGreatest
      {d : ℕ | ∃ U : Submodule ℚ ratFifthCyclotomic,
        Module.finrank ℚ U = d ∧ ∀ b ∈ U, ratFifthQuadForm b = 0 → b = 0}
      3 := by
  convert max_dim_four_subspace_eq_three using 1
  ext d
  exact (exists_four_subspace_iff_exists_totally_anisotropic d).symm

/-- The supremum of dimensions of totally $Q$-anisotropic $\mathbb{Q}$-subspaces of
$\mathbb{Q}(\zeta_5)$ equals $3$. -/
theorem sSup_dim_totally_anisotropic_eq_three :
    sSup {d : ℕ | ∃ U : Submodule ℚ ratFifthCyclotomic,
        Module.finrank ℚ U = d ∧ ∀ b ∈ U, ratFifthQuadForm b = 0 → b = 0} = 3 :=
  max_dim_totally_anisotropic_eq_three.csSup_eq

end WitnessAndOptimality

end Papers.arxiv_2310_03340
