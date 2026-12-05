module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Widmer, "On the Northcott property
   for infinite extensions", arXiv:2310.11337, https://arxiv.org/abs/2310.11337, DOI:
   https://doi.org/10.2140/ent.2023.2.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.BombieriZannierLocal
public import PaperLib.NumberTheory.Height.NorthcottProperty
public import PaperLib.NumberTheory.Height.Silverman
public import PaperLib.NumberTheory.NumberField.IdealDiscriminant
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.Galois.SubfieldDictionary
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.Height.ProjectiveTuple
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Widmer's Discriminant Criterion and Section 1–2 Foundations

This module formalizes the survey foundations of Section 1, the relative-discriminant height
inequalities of Section 2, Widmer's novel discriminant invariant $\gamma(M / K)$
(`\label{def: ga}`), and Widmer's refined discriminant criterion (`\label{prop:1}`) from Martin
Widmer's *"On the Northcott property for infinite extensions"* (`arXiv:2310.11337`, *Ess. Number
Th.* 2 (2023), 1–14) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Section 1 & Section 2 bridges**: Northcott's finiteness theorem on $\mathbb{P}^n(K)$, the
   coordinate ratio bound $H((1 : \alpha_1 : \dots : \alpha_n)) \ge H((1 : \alpha_i))$,
   equivalence of Property (N) with projective Northcott finiteness for all $n \ge 1$ and for
   $n = 1$, the field of definition $\mathbb{Q}(\alpha_i / \alpha_j; \alpha_j \ne 0)$ and degree
   of a projective point together with Northcott's Lemma 2 bounded-degree projective finiteness
   (`NforAb_rev.tex`, L349–354), Northcott's bounded-degree theorem (`\label{thm: 3}`), existence
   of an infinite quadratic Property (N) tower, Dvornicich–Zannier's relative Northcott theorem
   and finite-extension invariance, Bombieri–Zannier's open question (`\label{quest: 1}`),
   Bombieri–Zannier's local criterion (`\label{crit: 3}`), the ideal-discriminant norm identity
   (`\label{eq: disc}`), and Silverman's height lower bound (`\label{lem: Silverman}`) with its
   simplified form (`\label{ineq: Sil}`).
2. **Widmer's discriminant invariant (`\label{def: ga}`)**: `widmerDiscrTerm`,
   `widmerDiscrInvariant`, its non-emptiness, boundedness, positivity, trivial-extension value,
   height comparison bound $\gamma(M / K) \le (2 H(\alpha))^2$, and concrete witness on
   $\mathbb{Q}(i) / \mathbb{Q}$.
3. **Widmer's refined criterion (`\label{prop:1}`)**: finiteness of intermediate fields inside a
   finite extension (`finite_intermediateField_le_of_finiteDimensional`), equivalence between
   infinite degree $[L : K] = \infty$ and infinitude of finite subextensions $K \subseteq M$ in $L$
   (`infinite_subfields_iff_not_finiteDimensional`,
   `cofinite_neBot_subfields_iff_not_finiteDimensional`), and Widmer's criterion
   `hasPropertyN_of_liminf_widmerDiscrInvariant_eq_top` (together with its proper-subextension
   `⊥ < M`, `Filter.Tendsto`, and sublevel-finiteness variants).

## Main declarations

* `Papers.«arxiv-2310.11337».northcott_1950_numberField`,
  `Papers.«arxiv-2310.11337».algAbsMulHeight_cons_one_ge`,
  `Papers.«arxiv-2310.11337».hasPropertyN_iff_forall_projective`,
  `Papers.«arxiv-2310.11337».forall_projective_iff_projective_one`,
  `Papers.«arxiv-2310.11337».projectivePointField`,
  `Papers.«arxiv-2310.11337».projectivePointDegree`,
  `Papers.«arxiv-2310.11337».northcott_1950_lemma_two_degree_le`,
  `Papers.«arxiv-2310.11337».northcott_1950_lemma_two`,
  `Papers.«arxiv-2310.11337».hasPropertyN_bounded_degree_rat`,
  `Papers.«arxiv-2310.11337».exists_infinite_quadratic_tower_hasPropertyN`,
  `Papers.«arxiv-2310.11337».dvornicich_zannier_relative_northcott`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_finiteDimensional`,
  `Papers.«arxiv-2310.11337».bombieriZannierQuestion`,
  `Papers.«arxiv-2310.11337».bombieriZannier_local_criterion`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_not_summable_bzLocalTerm`,
  `Papers.«arxiv-2310.11337».idealDiscr_eq_relDiscr_mul_relNorm_sq`,
  `Papers.«arxiv-2310.11337».silverman_height_lower_bound`,
  `Papers.«arxiv-2310.11337».silverman_simplified_lower_bound`.
* `Papers.«arxiv-2310.11337».widmerDiscrTerm`, `Papers.«arxiv-2310.11337».widmerDiscrTerm_def`,
  `Papers.«arxiv-2310.11337».widmerDiscrTerm_eq`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_def`,
  `Papers.«arxiv-2310.11337».one_le_widmerDiscrTerm`,
  `Papers.«arxiv-2310.11337».nonempty_widmerDiscrTerm`,
  `Papers.«arxiv-2310.11337».widmerDiscrTerm_le_sq_two_mul_absMulHeight₁`,
  `Papers.«arxiv-2310.11337».bddAbove_widmerDiscrTerm`,
  `Papers.«arxiv-2310.11337».widmerDiscrTerm_le_widmerDiscrInvariant`,
  `Papers.«arxiv-2310.11337».one_le_widmerDiscrInvariant`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_self`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_le_sq_two_mul_absMulHeight₁`,
  `Papers.«arxiv-2310.11337».widmerDiscrInvariant_cyclotomicField_four_witness`.
* `Papers.«arxiv-2310.11337».finite_intermediateField_le_of_finiteDimensional`,
  `Papers.«arxiv-2310.11337».infinite_subfields_iff_not_finiteDimensional`,
  `Papers.«arxiv-2310.11337».cofinite_neBot_subfields_iff_not_finiteDimensional`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_liminf_widmerDiscrInvariant_eq_top`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_liminf_proper_widmerDiscrInvariant_eq_top`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_tendsto_widmerDiscrInvariant`,
  `Papers.«arxiv-2310.11337».hasPropertyN_of_finite_widmerDiscrInvariant_le`.

## Source correspondence

* `NforAb_rev.tex`:
  * Section 1 (L296–391, L478–565): `thm: 0`, L307–311, L349–354, `thm: 3`, L359–373,
    `quest: 1`, `ineq: Sil`, `def: ga`, `prop:1`, `crit: 3`.
  * Section 2 (L569–628): `eq: disc`, `lem: Silverman`.
-/

public section

open Filter IntermediateField IsDedekindDomain Module NumberField Polynomial
open scoped NumberField nonZeroDivisors

namespace Papers.arxiv_2310_11337

/-! ### 1. Section 1 and Section 2 Bridges -/

section SectionOneTwoBridges

/-- **Northcott (1950, `\label{thm: 0}`)**: for any number field `K`, `n : ℕ`, and `X : ℝ`,
there are only finitely many points `P ∈ ℙ^n(K)` with `P.absMulHeight ≤ X`. -/
theorem northcott_1950_numberField (K : Type*) [Field K] [NumberField K] (n : ℕ) (X : ℝ) :
    {P : Projectivization K (Fin (n + 1) → K) | P.absMulHeight ≤ X}.Finite :=
  Field.northcott_1950_numberField K n X

/-- **Coordinate lower bound (L307–309)**: for `P = (1 : α₁ : ... : αₙ) ∈ ℙ^n(F)` over an
algebraic extension `F / ℚ`, `H(P) ≥ H(1 : αᵢ)` for each `i`. -/
theorem algAbsMulHeight_cons_one_ge {F : Type*} [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {n : ℕ} (α : Fin n → F) (i : Fin n)
    (hcons : (Fin.cons (1 : F) α : Fin (n + 1) → F) ≠ 0) (hpair : ![(1 : F), α i] ≠ 0) :
    (Projectivization.mk F ![(1 : F), α i] hpair).algAbsMulHeight ≤
      (Projectivization.mk F (Fin.cons (1 : F) α : Fin (n + 1) → F) hcons).algAbsMulHeight := by
  have hswap : ![(1 : F), α i] = ![α i, (1 : F)] ∘ Equiv.swap 0 1 := by
    ext k
    fin_cases k <;> rfl
  rw [Projectivization.algAbsMulHeight_mk, hswap,
    TauCeti.absoluteProjectiveTupleHeight_comp_equiv,
    ← TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight]
  have hdiv := Projectivization.absMulHeight₁_div_le_algAbsMulHeight
    (Fin.cons (1 : F) α : Fin (n + 1) → F) hcons (i := i.succ) (j := 0) (by simp)
  simpa using hdiv

/-- **Projective–scalar equivalence (L309–311)**: an algebraic extension `F / ℚ` has Property (N)
if and only if Northcott's finiteness theorem holds on `ℙ^n(F)` for all `n ≥ 1`. -/
theorem hasPropertyN_iff_forall_projective
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    Field.HasPropertyN (Set.univ : Set F) ↔
      ∀ n : ℕ, 1 ≤ n → ∀ X : ℝ, 1 ≤ X →
        {P : Projectivization F (Fin (n + 1) → F) | P.algAbsMulHeight ≤ X}.Finite :=
  Field.hasPropertyN_univ_iff_forall_projectivization F

/-- **Northcott reduction to `n = 1` (L309–310)**: `ℙ^n(F)` has finitely many points of bounded
height for all `n ≥ 1` if and only if it does for `n = 1`. -/
theorem forall_projective_iff_projective_one
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] :
    (∀ n : ℕ, 1 ≤ n → ∀ X : ℝ, 1 ≤ X →
        {P : Projectivization F (Fin (n + 1) → F) | P.algAbsMulHeight ≤ X}.Finite) ↔
      (∀ X : ℝ, 1 ≤ X →
        {P : Projectivization F (Fin 2 → F) | P.algAbsMulHeight ≤ X}.Finite) :=
  (Field.hasPropertyN_univ_iff_forall_projectivization F).symm.trans
    (Field.hasPropertyN_univ_iff_projectivization_fin_two F)

/-- **Northcott's Theorem (`\label{thm: 3}`)**: for any algebraic extension `F / ℚ` and `d : ℕ`,
the set `{α ∈ F | [ℚ(α) : ℚ] ≤ d}` satisfies Property (N). -/
theorem hasPropertyN_bounded_degree_rat (F : Type*) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (d : ℕ) :
    Field.HasPropertyN {α : F | Module.finrank ℚ ℚ⟮α⟯ ≤ d} :=
  Field.hasPropertyN_bounded_degree_rat F d

private lemma ratioAdjoin_eq_of_smul {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (a b : {v : ι → F // v ≠ 0}) (t : F) (h : a.val = t • b.val) :
    IntermediateField.adjoin ℚ {x : F | ∃ i j : ι, a.val j ≠ 0 ∧ x = a.val i / a.val j} =
      IntermediateField.adjoin ℚ {x : F | ∃ i j : ι, b.val j ≠ 0 ∧ x = b.val i / b.val j} := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact a.prop (by simpa using h)
  congr 1
  ext x
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    have hbj : b.val j ≠ 0 := fun h0 ↦ hj (by rw [h, Pi.smul_apply, h0, smul_zero])
    refine ⟨i, j, hbj, ?_⟩
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ht]
  · rintro ⟨i, j, hbj, rfl⟩
    have haj : a.val j ≠ 0 := by
      rw [h, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero ht hbj
    refine ⟨i, j, haj, ?_⟩
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ht]

/-- **Field of definition of a projective point (L349–350)**: for `P = (α₀ : ... : αₙ) ∈ ℙ^n(F)`
over a characteristic-zero field `F`, the subfield `ℚ(αᵢ / αⱼ ; αⱼ ≠ 0)` of `F` generated by all
coordinate ratios with nonzero denominator. -/
noncomputable def projectivePointField {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (P : Projectivization F (ι → F)) : IntermediateField ℚ F :=
  P.lift (fun r : {v : ι → F // v ≠ 0} ↦ IntermediateField.adjoin ℚ
    {x : F | ∃ i j : ι, r.val j ≠ 0 ∧ x = r.val i / r.val j}) ratioAdjoin_eq_of_smul

/-- Value of `projectivePointField` on an explicit nonzero coordinate tuple `v`. -/
@[simp]
theorem projectivePointField_mk {F : Type*} [Field F] [CharZero F] {ι : Type*}
    {v : ι → F} (hv : v ≠ 0) :
    projectivePointField (Projectivization.mk F v hv) =
      IntermediateField.adjoin ℚ {x : F | ∃ i j : ι, v j ≠ 0 ∧ x = v i / v j} := by
  rw [projectivePointField, Projectivization.lift_mk]

/-- Characterization of `projectivePointField P` via the canonical representative `P.rep`. -/
theorem projectivePointField_eq_adjoin_rep {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (P : Projectivization F (ι → F)) :
    projectivePointField P =
      IntermediateField.adjoin ℚ {x : F | ∃ i j : ι, P.rep j ≠ 0 ∧ x = P.rep i / P.rep j} := by
  conv_lhs => rw [← Projectivization.mk_rep P]
  rw [projectivePointField_mk]

/-- **Degree of a projective point (L349–350)**: `[ℚ(αᵢ / αⱼ ; αⱼ ≠ 0) : ℚ]`. -/
noncomputable def projectivePointDegree {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (P : Projectivization F (ι → F)) : ℕ :=
  Module.finrank ℚ (projectivePointField P)

/-- Unfolding lemma for `projectivePointDegree`. -/
theorem projectivePointDegree_def {F : Type*} [Field F] [CharZero F] {ι : Type*}
    (P : Projectivization F (ι → F)) :
    projectivePointDegree P = Module.finrank ℚ (projectivePointField P) := by
  rw [projectivePointDegree]

private lemma projectivePointField_mk_eq_iSup_of_eq_one
    {F : Type*} [Field F] [CharZero F] {ι : Type*} {v : ι → F} (hv : v ≠ 0)
    {j₀ : ι} (hj₀ : v j₀ = 1) :
    projectivePointField (Projectivization.mk F v hv) = ⨆ i : ι, ℚ⟮v i⟯ := by
  rw [projectivePointField_mk]
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨i, j, _, rfl⟩
    exact div_mem
      (IsConcreteLE.le_iff.mp (le_iSup (fun k : ι ↦ ℚ⟮v k⟯) i)
        (IntermediateField.mem_adjoin_simple_self ℚ (v i)))
      (IsConcreteLE.le_iff.mp (le_iSup (fun k : ι ↦ ℚ⟮v k⟯) j)
        (IntermediateField.mem_adjoin_simple_self ℚ (v j)))
  · refine iSup_le fun i ↦ ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    refine IntermediateField.subset_adjoin ℚ _ ⟨i, j₀, ?_, ?_⟩
    · rw [hj₀]; exact one_ne_zero
    · rw [hj₀, div_one]

/-- Over an algebraic extension `F / ℚ` and finite index type `ι`, `projectivePointField P` is a
finite extension of `ℚ` (a number field, L349–350). -/
theorem finiteDimensional_projectivePointField
    {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {ι : Type*} [Finite ι]
    (P : Projectivization F (ι → F)) :
    FiniteDimensional ℚ (projectivePointField P) := by
  obtain ⟨v, hv, j₀, hj₀, -, rfl⟩ := Projectivization.exists_rep_apply_eq_one P
  rw [projectivePointField_mk_eq_iSup_of_eq_one hv hj₀]
  have _ : ∀ i : ι, FiniteDimensional ℚ ℚ⟮v i⟯ := fun i ↦
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (v i)).isIntegral
  exact IntermediateField.finiteDimensional_iSup_of_finite

/-- **Northcott (1950, Lemma 2, bounded-degree form, L349–354)**: for any algebraic extension
`F / ℚ`, `n, d : ℕ`, and `X : ℝ`, there are only finitely many points `P ∈ ℙ^n(F)` with
`projectivePointDegree P ≤ d` and `P.algAbsMulHeight ≤ X`. -/
theorem northcott_1950_lemma_two_degree_le
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n d : ℕ) (X : ℝ) :
    {P : Projectivization F (Fin (n + 1) → F) |
      projectivePointDegree P ≤ d ∧ P.algAbsMulHeight ≤ X}.Finite := by
  have ht : {α : F | α ∈ {x : F | Module.finrank ℚ ℚ⟮x⟯ ≤ d} ∧
      NumberField.absMulHeight₁ α ≤ X}.Finite :=
    (hasPropertyN_bounded_degree_rat F d).finite_le X
  have hpi : {v : Fin (n + 1) → F |
      ∀ i : Fin (n + 1),
        v i ∈ {α : F | α ∈ {x : F | Module.finrank ℚ ℚ⟮x⟯ ≤ d} ∧
          NumberField.absMulHeight₁ α ≤ X}}.Finite :=
    Set.Finite.pi'
      (t := fun _ : Fin (n + 1) ↦
        {α : F | α ∈ {x : F | Module.finrank ℚ ℚ⟮x⟯ ≤ d} ∧ NumberField.absMulHeight₁ α ≤ X})
      fun _ ↦ ht
  have hsub : (Subtype.val ⁻¹'
      {v : Fin (n + 1) → F |
        ∀ i : Fin (n + 1),
          v i ∈ {α : F | α ∈ {x : F | Module.finrank ℚ ℚ⟮x⟯ ≤ d} ∧
            NumberField.absMulHeight₁ α ≤ X}} :
      Set {w : Fin (n + 1) → F // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (Projectivization.mk' F)).subset fun P ⟨hdeg, hP⟩ ↦ ?_
  obtain ⟨v, hv, j₀, hj₀, -, rfl⟩ := Projectivization.exists_rep_apply_eq_one P
  have _ : FiniteDimensional ℚ (projectivePointField (Projectivization.mk F v hv)) :=
    finiteDimensional_projectivePointField (Projectivization.mk F v hv)
  have heq_sup := projectivePointField_mk_eq_iSup_of_eq_one hv hj₀
  rw [projectivePointDegree_def] at hdeg
  refine ⟨⟨v, hv⟩, fun i ↦ ⟨?_, ?_⟩, rfl⟩
  · change Module.finrank ℚ ℚ⟮v i⟯ ≤ d
    have hle_i : ℚ⟮v i⟯ ≤ projectivePointField (Projectivization.mk F v hv) := by
      rw [heq_sup]
      exact le_iSup (fun k : Fin (n + 1) ↦ ℚ⟮v k⟯) i
    exact (LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion hle_i).toLinearMap)
      (IntermediateField.inclusion_injective hle_i)).trans hdeg
  · have hdiv := Projectivization.absMulHeight₁_div_le_algAbsMulHeight v hv
      (i := i) (j := j₀) (by rw [hj₀]; exact one_ne_zero)
    rw [hj₀, div_one] at hdiv
    exact hdiv.trans hP

/-- **Northcott (1950, Lemma 2, exact-degree form, L351–354)**: for any algebraic extension
`F / ℚ`, `n, d : ℕ`, and `X : ℝ`, there are only finitely many points `P ∈ ℙ^n(F)` of degree `d`
(`projectivePointDegree P = d`) and height `P.algAbsMulHeight ≤ X`. -/
theorem northcott_1950_lemma_two
    (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (n d : ℕ) (X : ℝ) :
    {P : Projectivization F (Fin (n + 1) → F) |
      projectivePointDegree P = d ∧ P.algAbsMulHeight ≤ X}.Finite :=
  (northcott_1950_lemma_two_degree_le F n d X).subset fun _ ⟨heq, hle⟩ ↦ ⟨heq.le, hle⟩

/-- **Infinite quadratic tower with Property (N) (L359–364)**: any algebraically closed
algebraic extension `Ω / ℚ` contains an infinite subextension satisfying Property (N). -/
theorem exists_infinite_quadratic_tower_hasPropertyN
    (Ω : Type*) [Field Ω] [CharZero Ω] [Algebra.IsAlgebraic ℚ Ω] [IsAlgClosed Ω] :
    ∃ L : IntermediateField ℚ Ω, ¬ FiniteDimensional ℚ L ∧ Field.HasPropertyN (L : Set Ω) :=
  IntermediateField.exists_infinite_hasPropertyN Ω

/-- **Dvornicich–Zannier relative Northcott theorem (L367–371)**: if `L` has Property (N)
and `F / L` is algebraic over `ℚ`, then `{α ∈ F | [L(α) : L] ≤ d}` has Property (N). -/
theorem dvornicich_zannier_relative_northcott {L F : Type*} [Field L] [CharZero L]
    [Field F] [CharZero F] [Algebra L F] [Algebra.IsAlgebraic ℚ F]
    (hL : Field.HasPropertyN (Set.univ : Set L)) (d : ℕ) :
    Field.HasPropertyN {α : F | Module.finrank L L⟮α⟯ ≤ d} :=
  Field.hasPropertyN_bounded_degree_over hL d

/-- **Finite-extension invariance (L372)**: Property (N) is preserved under finite extensions of
algebraic extensions of `ℚ`. -/
theorem hasPropertyN_of_finiteDimensional {L F : Type*} [Field L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [Field F] [CharZero F] [Algebra L F] [FiniteDimensional L F]
    (hL : Field.HasPropertyN (Set.univ : Set L)) :
    Field.HasPropertyN (Set.univ : Set F) :=
  Field.hasPropertyN_of_finiteDimensional hL

/-- **Bombieri–Zannier Question (`\label{quest: 1}`, L379–381)**: does `ℚ^{(d)}` satisfy
Property (N)? Canonical alias for `Field.BombieriZannierQuestion`. -/
abbrev bombieriZannierQuestion (d : ℕ) : Prop := Field.BombieriZannierQuestion d

/-- Ambient-closure invariance of `bombieriZannierQuestion`. -/
theorem bombieriZannierQuestion_iff (d : ℕ) (Ω : Type*) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] :
    bombieriZannierQuestion d ↔
      Field.HasPropertyN (IntermediateField.boundedDegreeCompositum ℚ Ω d : Set Ω) := by
  rw [bombieriZannierQuestion, Field.bombieriZannierQuestion_def]
  exact Field.bombieriZannierQuestionFor_iff ℚ d Ω

/-- **Bombieri–Zannier local criterion (`\label{crit: 3}`, L554–560)**: for a Galois extension
`L / ℚ`, `liminf_{α ∈ L} H(α) ≥ exp((1/2) ∑_{p ∈ S(L)} log p / (e_p (p^{f_p} + 1)))` in `EReal`. -/
theorem bombieriZannier_local_criterion {L : Type*} [Field L]
    [CharZero L] [IsGalois ℚ L] :
    Field.erealExp (((2⁻¹ : ENNReal) *
        ∑' p : Field.bombieriZannierLocalPrimes L, ENNReal.ofReal (Field.bzLocalTerm L p.1) :
        ENNReal) : EReal) ≤
      Filter.liminf (fun α : L ↦ (NumberField.absMulHeight₁ α : EReal)) Filter.cofinite :=
  Field.erealExp_half_tsum_bzLocalTerm_le_liminf

/-- **Divergence implies Property (N) (L560)**: if `L / ℚ` is Galois and the local Bombieri–Zannier
series diverges, then `L` has Property (N). -/
theorem hasPropertyN_of_not_summable_bzLocalTerm {L : Type*} [Field L]
    [CharZero L] [IsGalois ℚ L]
    (hdiv : ¬ Summable (fun p : Field.bombieriZannierLocalPrimes L ↦ Field.bzLocalTerm L p.1)) :
    Field.HasPropertyN (Set.univ : Set L) := by
  refine Field.hasPropertyN_iff_forall.mpr ⟨fun α _ ↦ ?_, fun X ↦
    (Field.finite_setOfPred_absMulHeight₁_le_of_not_summable hdiv X).subset fun _ h ↦ h.2⟩
  exact Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α

/-- **Ideal discriminant norm identity (`\label{eq: disc}`, L583–585)**:
`D_{K/F}(𝔄) = D_{K/F} · N_{K/F}(𝔄)^2` for any ideal `𝔄` of `𝓞 K`. -/
theorem idealDiscr_eq_relDiscr_mul_relNorm_sq {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] (𝔄 : Ideal (𝓞 K)) :
    NumberField.idealDiscr F K (𝔄 : FractionalIdeal (𝓞 K)⁰ K) =
      ((TauCeti.relDiscr (𝓞 F) (𝓞 K) * Ideal.relNorm (𝓞 F) 𝔄 ^ 2 : Ideal (𝓞 F)) :
        FractionalIdeal (𝓞 F)⁰ F) :=
  NumberField.idealDiscr_coeIdeal_eq_relDiscr_mul_relNorm_sq 𝔄

/-- **Silverman's lower bound (`\label{lem: Silverman}`, L586–590)**: for a number field extension
`K = F(α)` with `α ∉ F`, `H(α) ≥ d^{-1/(2(d-1))} N_{F/ℚ}(D_{K/F})^{1/(2 m d (d-1))}`. -/
theorem silverman_height_lower_bound {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {α : K}
    (hα : F⟮α⟯ = ⊤) (hnot : α ∉ (algebraMap F K).range) :
    (Module.finrank F K : ℝ) ^ (-(1 : ℝ) / (2 * ((Module.finrank F K - 1 : ℕ) : ℝ))) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) *
          ((Module.finrank F K - 1 : ℕ) : ℝ))) ≤
      NumberField.absMulHeight₁ α :=
  NumberField.silverman_absMulHeight₁_ge_of_notMem_range hα hnot

/-- **Simplified Silverman bound (`\label{ineq: Sil}`, L480–483)**: for any finite extension
`K = F(α)`, `H(α) ≥ (1/2) N_{F/ℚ}(D_{K/F})^{1/(2 [F:ℚ] [K:F]^2)}`. -/
theorem silverman_simplified_lower_bound {F K : Type*} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra F K] {α : K} (hα : F⟮α⟯ = ⊤) :
    (1 / 2 : ℝ) *
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) ^ 2)) ≤
      NumberField.absMulHeight₁ α :=
  NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁ hα

end SectionOneTwoBridges

/-! ### 2. Widmer's Discriminant Invariant (`\label{def: ga}`) -/

section WidmerInvariant

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]

/-- Widmer's normalized relative discriminant term
$\mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{M F / F})^{\frac{1}{[M F : \mathbb{Q}][M F : F]}}$
attached to a pair of finite intermediate extensions `M, F` inside `Ω / K` (`\label{def: ga}`). -/
noncomputable def widmerDiscrTerm (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F] : ℝ :=
  let _ : NumberField F := NumberField.of_module_finite K F
  let _ : NumberField ↥(M ⊔ F) := NumberField.of_module_finite K ↥(M ⊔ F)
  let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    NumberField.of_ringEquiv ↥(M ⊔ F)
      ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  (Ideal.absNorm (TauCeti.relDiscr (𝓞 F)
    (𝓞 ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)))) : ℝ) ^
      ((1 : ℝ) / ((Module.finrank ℚ ↥(M ⊔ F) : ℝ) *
        (Module.finrank F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) : ℝ)))

/-- Defining unfolding of `widmerDiscrTerm`. -/
theorem widmerDiscrTerm_def (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F] :
    widmerDiscrTerm M F =
      let _ : NumberField F := NumberField.of_module_finite K F
      let _ : NumberField ↥(M ⊔ F) := NumberField.of_module_finite K ↥(M ⊔ F)
      let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
        NumberField.of_ringEquiv ↥(M ⊔ F)
          ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            invFun := fun x ↦ ⟨x.1, x.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl }
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F)
        (𝓞 ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)))) : ℝ) ^
          ((1 : ℝ) / ((Module.finrank ℚ ↥(M ⊔ F) : ℝ) *
            (Module.finrank F
              ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) : ℝ))) := by
  unfold widmerDiscrTerm; rfl

/-- Evaluation of `widmerDiscrTerm` when explicit `NumberField` instances are in scope. -/
theorem widmerDiscrTerm_eq (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F]
    [NumberField F]
    [NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))] :
    widmerDiscrTerm M F =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F)
        (𝓞 ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)))) : ℝ) ^
          ((1 : ℝ) / ((Module.finrank ℚ ↥(M ⊔ F) : ℝ) *
            (Module.finrank F
              ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) : ℝ))) := by
  unfold widmerDiscrTerm; rfl

omit [CharZero Ω] in
private lemma numberField_extendScalars_sup {M F : IntermediateField K Ω}
    [FiniteDimensional K M] [FiniteDimensional K F] :
    NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
  let _ : NumberField ↥(M ⊔ F) := NumberField.of_module_finite K ↥(M ⊔ F)
  NumberField.of_ringEquiv ↥(M ⊔ F)
    ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- **Widmer's discriminant invariant (`\label{def: ga}`, L506–508)**:
\[
  \gamma(M / K) := \sup_{K \subseteq F,\, [F:K] < \infty}
    \mathrm{N}_{F/\mathbb{Q}}(\mathfrak{d}_{M F / F})^{\frac{1}{[M F : \mathbb{Q}][M F : F]}}.
\] -/
noncomputable def widmerDiscrInvariant (M : IntermediateField K Ω) [FiniteDimensional K M] : ℝ :=
  sSup {x : ℝ | ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F), x = widmerDiscrTerm M F}

/-- Defining unfolding of `widmerDiscrInvariant`. -/
theorem widmerDiscrInvariant_def (M : IntermediateField K Ω) [FiniteDimensional K M] :
    widmerDiscrInvariant M =
      sSup {x : ℝ | ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F),
        x = widmerDiscrTerm M F} := by
  unfold widmerDiscrInvariant; rfl

/-- Every Widmer discriminant term satisfies `1 ≤ widmerDiscrTerm M F`. -/
theorem one_le_widmerDiscrTerm (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F] :
    1 ≤ widmerDiscrTerm M F := by
  let _ : NumberField F := NumberField.of_module_finite K F
  let _ : NumberField ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) :=
    numberField_extendScalars_sup
  rw [widmerDiscrTerm_eq]
  refine Real.one_le_rpow ?_ (by positivity)
  exact_mod_cast NumberField.one_le_absNorm_relDiscr F
    ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F))

/-- The set of Widmer discriminant terms for `M / K` is nonempty (witnessed by `F = ⊥`). -/
theorem nonempty_widmerDiscrTerm (M : IntermediateField K Ω) [FiniteDimensional K M] :
    {x : ℝ | ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F),
      x = widmerDiscrTerm M F}.Nonempty :=
  ⟨widmerDiscrTerm M ⊥, ⊥, inferInstance, rfl⟩

omit [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] in
private lemma widmer_ineq_of_adjoin_eq_top
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {γ : E} (hγ : F⟮γ⟯ = ⊤) :
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
        ((1 : ℝ) / ((Module.finrank ℚ E : ℝ) * (Module.finrank F E : ℝ))) ≤
      (2 * NumberField.absMulHeight₁ γ) ^ 2 := by
  have hsil := NumberField.half_mul_rpow_absNorm_relDiscr_le_absMulHeight₁ hγ
  have hsil2 :
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
          ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) ^ 2)) ≤
        2 * NumberField.absMulHeight₁ γ := by
    linarith [hsil]
  have hsq :
      ((Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) : ℝ) ^
          ((1 : ℝ) / (2 * (Module.finrank ℚ F : ℝ) * (Module.finrank F E : ℝ) ^ 2))) ^ 2 ≤
        (2 * NumberField.absMulHeight₁ γ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsil2 2
  refine le_trans (le_of_eq ?_) hsq
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Module.finrank_mul_finrank ℚ F E]
  congr 1
  have hm_ne : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hd_ne : (Module.finrank F E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  push_cast
  field_simp [hm_ne, hd_ne]

/-- **Pointwise Widmer–Silverman bound**: if `K⟮α⟯ = M`, then every term
`widmerDiscrTerm M F` is at most `(2 * absMulHeight₁ α) ^ 2`. -/
theorem widmerDiscrTerm_le_sq_two_mul_absMulHeight₁
    {M F : IntermediateField K Ω} [FiniteDimensional K M] [FiniteDimensional K F]
    {α : Ω} (hα : K⟮α⟯ = M) :
    widmerDiscrTerm M F ≤ (2 * NumberField.absMulHeight₁ α) ^ 2 := by
  let _ : NumberField F := NumberField.of_module_finite K F
  let E := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
  let _ : NumberField ↥E := numberField_extendScalars_sup
  have hα_mem : α ∈ E := by
    change α ∈ M ⊔ F
    exact le_sup_left (α := IntermediateField K Ω)
      (hα ▸ IntermediateField.mem_adjoin_simple_self K α)
  let γ : E := ⟨α, hα_mem⟩
  have hFα_eq : F⟮α⟯ = E := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hα_mem) ?_
    rw [← IntermediateField.restrictScalars_le_iff K,
      IntermediateField.extendScalars_restrictScalars]
    refine sup_le ?_ (fun y hy ↦ (F⟮α⟯).algebraMap_mem ⟨y, hy⟩)
    rw [← hα, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self F α
  have hγ_top : F⟮γ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : (x : Ω) ∈ (F⟮γ⟯).map E.val := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      change (x : Ω) ∈ F⟮(γ : Ω)⟯
      have hγ_coe : (γ : Ω) = α := rfl
      rw [hγ_coe, hFα_eq]
      exact x.2
    obtain ⟨y, hy, hyx⟩ := hx_mem
    rwa [Subtype.ext hyx] at hy
  have hH : NumberField.absMulHeight₁ γ = NumberField.absMulHeight₁ α := by
    simpa [γ] using (NumberField.absMulHeight₁_map (E.val : ↥E →+* Ω) γ).symm
  have hfin_eq : Module.finrank ℚ ↥(M ⊔ F) = Module.finrank ℚ ↥E := by
    let eQ : ↥(M ⊔ F) ≃ₗ[ℚ] ↥E :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact eQ.finrank_eq
  rw [widmerDiscrTerm_eq, hfin_eq, ← hH]
  exact widmer_ineq_of_adjoin_eq_top hγ_top

/-- The set of Widmer discriminant terms for `M / K` is bounded above. -/
theorem bddAbove_widmerDiscrTerm (M : IntermediateField K Ω) [FiniteDimensional K M] :
    BddAbove {x : ℝ | ∃ (F : IntermediateField K Ω) (_ : FiniteDimensional K F),
      x = widmerDiscrTerm M F} := by
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element K M
  have hα_top : K⟮(α₀ : Ω)⟯ = M := by
    calc K⟮(α₀ : Ω)⟯ = (K⟮α₀⟯).map M.val := by
          rw [IntermediateField.adjoin_map, Set.image_singleton]
          rfl
      _ = (⊤ : IntermediateField K M).map M.val := by rw [hα₀]
      _ = M := by ext x; simp [IntermediateField.mem_map]
  refine ⟨(2 * NumberField.absMulHeight₁ (α₀ : Ω)) ^ 2, ?_⟩
  rintro _ ⟨F, _, rfl⟩
  exact widmerDiscrTerm_le_sq_two_mul_absMulHeight₁ hα_top

/-- Every term `widmerDiscrTerm M F` is at most `widmerDiscrInvariant M`. -/
theorem widmerDiscrTerm_le_widmerDiscrInvariant (M F : IntermediateField K Ω)
    [FiniteDimensional K M] [FiniteDimensional K F] :
    widmerDiscrTerm M F ≤ widmerDiscrInvariant M :=
  le_csSup (bddAbove_widmerDiscrTerm M) ⟨F, inferInstance, rfl⟩

/-- For every finite extension `M / K`, `1 ≤ widmerDiscrInvariant M`. -/
theorem one_le_widmerDiscrInvariant (M : IntermediateField K Ω) [FiniteDimensional K M] :
    1 ≤ widmerDiscrInvariant M :=
  (one_le_widmerDiscrTerm M ⊥).trans (widmerDiscrTerm_le_widmerDiscrInvariant M ⊥)

omit [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] in
private lemma absNorm_relDiscr_eq_one_of_finrank_eq_one
    {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (h1 : Module.finrank F E = 1) :
    Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 E)) = 1 := by
  have hbot : (⊥ : IntermediateField F E) = ⊤ :=
    IntermediateField.bot_eq_top_iff_finrank_eq_one.mpr h1
  let e : F ≃+* E :=
    ((IntermediateField.botEquiv F E).symm.trans
      ((IntermediateField.equivOfEq hbot).trans IntermediateField.topEquiv)).toRingEquiv
  have hdiscr_eq : NumberField.discr E = NumberField.discr F :=
    (NumberField.discr_eq_discr_of_ringEquiv F e).symm
  have htower := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr F E
  rw [h1, pow_one, hdiscr_eq] at htower
  have hD_pos : 0 < (NumberField.discr F).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)
  exact (Nat.mul_left_cancel hD_pos ((mul_one _).trans htower)).symm

/-- For the trivial extension `K / K` (`⊥ : IntermediateField K Ω`), Widmer's invariant equals
`1`. -/
@[simp]
theorem widmerDiscrInvariant_self :
    widmerDiscrInvariant (⊥ : IntermediateField K Ω) = 1 := by
  refine le_antisymm ?_ (one_le_widmerDiscrInvariant ⊥)
  refine csSup_le (nonempty_widmerDiscrTerm ⊥) ?_
  rintro _ ⟨F, hF, rfl⟩
  let _ : NumberField F := NumberField.of_module_finite K F
  let E := IntermediateField.extendScalars (le_sup_right : F ≤ (⊥ : IntermediateField K Ω) ⊔ F)
  let _ : NumberField ↥E := numberField_extendScalars_sup
  have hE_eq : E = ⊥ := by
    ext x
    simp [E, IntermediateField.mem_bot]
  have hd_one : Module.finrank F ↥E = 1 := by
    rw [hE_eq, IntermediateField.finrank_bot]
  have hrel_one : Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 ↥E)) = 1 :=
    absNorm_relDiscr_eq_one_of_finrank_eq_one hd_one
  rw [widmerDiscrTerm_eq, hrel_one, Nat.cast_one, Real.one_rpow]

/-- If `K⟮α⟯ = M`, then `widmerDiscrInvariant M ≤ (2 * absMulHeight₁ α) ^ 2`. -/
theorem widmerDiscrInvariant_le_sq_two_mul_absMulHeight₁
    {M : IntermediateField K Ω} [FiniteDimensional K M]
    {α : Ω} (hα : K⟮α⟯ = M) :
    widmerDiscrInvariant M ≤ (2 * NumberField.absMulHeight₁ α) ^ 2 :=
  csSup_le (nonempty_widmerDiscrTerm M) fun _ ⟨_, _, hx⟩ ↦
    hx ▸ widmerDiscrTerm_le_sq_two_mul_absMulHeight₁ hα

omit [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω] in
private lemma widmerDiscrTerm_bot_top {K : Type*} [Field K] [NumberField K] :
    widmerDiscrTerm (⊤ : IntermediateField ℚ K) (⊥ : IntermediateField ℚ K) =
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) : ℝ) ^
        ((1 : ℝ) / ((Module.finrank ℚ K : ℝ) ^ 2)) := by
  let F := (⊥ : IntermediateField ℚ K)
  let E := IntermediateField.extendScalars (le_sup_right : F ≤ (⊤ : IntermediateField ℚ K) ⊔ F)
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : NumberField ↥E := numberField_extendScalars_sup
  have hE_top : E.restrictScalars ℚ = ⊤ := by
    rw [IntermediateField.extendScalars_restrictScalars, top_sup_eq]
  let heE : ↥E ≃ₐ[ℚ] K :=
    (IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv
  let heF : ℚ ≃ₐ[ℚ] ↥F := (IntermediateField.botEquiv ℚ K).symm
  have hfin_F : Module.finrank ℚ ↥F = 1 := IntermediateField.finrank_bot
  have hfin_E_Q : Module.finrank ℚ ↥E = Module.finrank ℚ K :=
    heE.toLinearEquiv.finrank_eq
  have hfin_sup : Module.finrank ℚ ↥((⊤ : IntermediateField ℚ K) ⊔ F) = Module.finrank ℚ K := by
    rw [top_sup_eq]
    exact IntermediateField.topEquiv.toLinearEquiv.finrank_eq
  have hfin_FE : Module.finrank ↥F ↥E = Module.finrank ℚ K := by
    have _ : IsScalarTower ℚ ↥F ↥E :=
      IsScalarTower.of_algebraMap_eq fun q ↦ by
        apply Subtype.ext
        simp
    let _ : Module.Free ↥F ↥E := Module.Free.of_divisionRing ↥F ↥E
    have hmul := Module.finrank_mul_finrank ℚ ↥F ↥E
    rw [hfin_F, one_mul, hfin_E_Q] at hmul
    exact hmul
  have hdiscr_E : (NumberField.discr ↥E).natAbs = (NumberField.discr K).natAbs := by
    rw [NumberField.discr_eq_discr_of_algEquiv ↥E heE]
  have hdiscr_F : (NumberField.discr ↥F).natAbs = 1 := by
    rw [← NumberField.discr_eq_discr_of_algEquiv ℚ heF, Rat.numberField_discr]
    norm_num
  have hrel_E :
      Ideal.absNorm (TauCeti.relDiscr (𝓞 ↥F) (𝓞 ↥E)) =
        Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 K)) := by
    have h1 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr ↥F ↥E
    have h2 := NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr ℚ K
    have hdiscr_Q : (NumberField.discr ℚ).natAbs = 1 := by
      rw [Rat.numberField_discr]; norm_num
    rw [hdiscr_E, hdiscr_F, one_pow, one_mul] at h1
    rw [hdiscr_Q, one_pow, one_mul] at h2
    rw [← h1, ← h2]
  rw [widmerDiscrTerm_eq, hrel_E, hfin_sup, hfin_FE]
  congr 1
  ring

/-- Concrete witness on $\mathbb{Q}(i) = \mathrm{CyclotomicField}\,4\,\mathbb{Q}$ over
$\mathbb{Q}$: $\sqrt{2} \le \gamma(\mathbb{Q}(i) / \mathbb{Q}) \le 4$ and in particular
$1 < \gamma(\mathbb{Q}(i) / \mathbb{Q})$. -/
theorem widmerDiscrInvariant_cyclotomicField_four_witness :
    let K := CyclotomicField 4 ℚ
    Real.sqrt 2 ≤ widmerDiscrInvariant (⊤ : IntermediateField ℚ K) ∧
      1 < widmerDiscrInvariant (⊤ : IntermediateField ℚ K) ∧
      widmerDiscrInvariant (⊤ : IntermediateField ℚ K) ≤ 4 := by
  intro K
  obtain ⟨ζ, _, hζ_top, hdeg, hdiscr_nat, _, hH_ζ⟩ :=
    NumberField.silverman_cyclotomicField_four_witness
  have hbot_term :
      Real.sqrt 2 ≤ widmerDiscrTerm (⊤ : IntermediateField ℚ K) (⊥ : IntermediateField ℚ K) := by
    rw [widmerDiscrTerm_bot_top, hdiscr_nat, hdeg, Real.sqrt_eq_rpow]
    norm_num
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt2 : Real.sqrt 2 ≤ widmerDiscrInvariant (⊤ : IntermediateField ℚ K) :=
    hbot_term.trans (widmerDiscrTerm_le_widmerDiscrInvariant _ _)
  have hgt1 : 1 < widmerDiscrInvariant (⊤ : IntermediateField ℚ K) := by
    have h1_lt : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact h1_lt.trans_le hsqrt2
  have hle4 : widmerDiscrInvariant (⊤ : IntermediateField ℚ K) ≤ 4 := by
    have hbound := widmerDiscrInvariant_le_sq_two_mul_absMulHeight₁ hζ_top
    rw [hH_ζ] at hbound
    linarith [hbound]
  exact ⟨hsqrt2, hgt1, hle4⟩

end WidmerInvariant

/-! ### 3. Widmer's Refined Criterion (`\label{prop:1}`) -/

section WidmerRefinedCriterion

/-- In characteristic zero, any finite-dimensional intermediate field `E / K` contains only
finitely many intermediate subextensions over `K`. -/
theorem finite_intermediateField_le_of_finiteDimensional
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] :
    {M : IntermediateField K Ω | FiniteDimensional K M ∧ M ≤ E}.Finite := by
  classical
  let φ : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let _ : FiniteDimensional K φ.fieldRange :=
    (AlgEquiv.ofInjectiveField φ).toLinearEquiv.finiteDimensional
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K φ.fieldRange (AlgebraicClosure K)
  let _ : FiniteDimensional K N := normalClosure.is_finiteDimensional K _ _
  let _ : Normal K N := inferInstance
  let _ : IsGalois K N := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let ψ : E →ₐ[K] N := φ.codRestrict N.toSubalgebra fun x ↦
    IntermediateField.le_normalClosure _ ⟨x, rfl⟩
  let _ : Finite (N ≃ₐ[K] N) := inferInstance
  let _ : Finite (Subgroup (N ≃ₐ[K] N)) := inferInstance
  let _ : Finite (Set.Ici ψ.fieldRange.fixingSubgroup)ᵒᵈ := inferInstance
  let _ : Finite (IntermediateField K E) :=
    Finite.of_equiv _ (AlgHom.intermediateFieldEquivSubgroup ψ).toEquiv.symm
  let _ : Finite (Set.Iic E) :=
    Finite.of_equiv _ (IntermediateField.liftOrderIso E).toEquiv
  exact (Set.toFinite (Set.Iic E)).subset fun _ hM ↦ hM.2

/-- For an algebraic extension `Ω / K` in characteristic zero, an intermediate field `L / K` has
infinitely many finite-dimensional subextensions `K ⊆ M ⊆ L` if and only if `[L : K] = ∞`
(`¬ FiniteDimensional K L`, cf. `NforAb_rev.tex`, L523–527). -/
theorem infinite_subfields_iff_not_finiteDimensional
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (L : IntermediateField K Ω) :
    Infinite {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} ↔
      ¬ FiniteDimensional K L := by
  refine ⟨fun hinf hfin ↦ ?_, fun hnot ↦ ?_⟩
  · have hS : {M : IntermediateField K Ω | FiniteDimensional K M ∧ M ≤ L}.Finite :=
      finite_intermediateField_le_of_finiteDimensional L
    let _ : Finite {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} := hS.to_subtype
    exact not_finite {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L}
  · rw [← not_finite_iff_infinite]
    intro hfin_sub
    have heq : L = ⨆ M : {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L}, M.1 := by
      refine le_antisymm (fun α hα ↦ ?_) (iSup_le fun M ↦ M.2.2)
      have hα_int : IsIntegral K α := (Algebra.IsAlgebraic.isAlgebraic (R := K) α).isIntegral
      have hfin_α : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
      exact IsConcreteLE.le_iff.mp
        (le_iSup (fun M : {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} ↦ M.1)
          ⟨K⟮α⟯, hfin_α, IntermediateField.adjoin_simple_le_iff.mpr hα⟩)
        (IntermediateField.mem_adjoin_simple_self K α)
    have _ : ∀ M : {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L},
        FiniteDimensional K M.1 := fun M ↦ M.2.1
    have hL_fin : FiniteDimensional K L := by
      rw [heq]
      exact IntermediateField.finiteDimensional_iSup_of_finite
    exact hnot hL_fin

/-- Consequently, `Filter.cofinite` on finite subextensions `K ⊆ M ⊆ L` is nontrivial (`NeBot`)
if and only if `¬ FiniteDimensional K L`. -/
theorem cofinite_neBot_subfields_iff_not_finiteDimensional
    {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (L : IntermediateField K Ω) :
    (Filter.cofinite (α := {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L})).NeBot ↔
      ¬ FiniteDimensional K L := by
  rw [← infinite_subfields_iff_not_finiteDimensional L]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun hbot ↦ ?_⟩⟩
  · rw [← not_finite_iff_infinite]
    intro hfin
    have hempty : (∅ : Set {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L}) ∈
        Filter.cofinite := by
      rw [Filter.mem_cofinite, Set.compl_empty]
      exact Set.toFinite Set.univ
    exact h.ne (Filter.empty_mem_iff_bot.mp hempty)
  · have hempty : (∅ : Set {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L}) ∈
        Filter.cofinite := by
      rw [hbot]
      exact Filter.mem_bot
    rw [Filter.mem_cofinite, Set.compl_empty] at hempty
    let _ : Finite {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} :=
      Set.finite_univ_iff.mp hempty
    exact not_finite {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L}

private lemma finite_setOfPred_absMulHeight₁_le_intermediateField
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (M : IntermediateField K Ω) [FiniteDimensional K M] (X : ℝ) :
    {α : Ω | α ∈ (M : Set Ω) ∧ NumberField.absMulHeight₁ α ≤ X}.Finite := by
  let _ : NumberField M := NumberField.of_module_finite K M
  have hM_prop : Field.HasPropertyN (M : Set Ω) := by
    have him : (M.val : M →+* Ω) '' Set.univ = (M : Set Ω) := by
      ext x
      simp
    rw [← him, Field.hasPropertyN_image_iff]
    exact Field.hasPropertyN_numberField M
  exact hM_prop.finite_le X

/-- **Widmer's refined criterion (`\label{prop:1}`, L522–538)**: let `K` be a number field and
`L / K` an algebraic extension. If `liminf_{K ⊆ M ⊆ L, [M : K] < ∞} γ(M / K) = ∞` along
`Filter.cofinite` in `EReal`, then `L` has Property (N). -/
theorem hasPropertyN_of_liminf_widmerDiscrInvariant_eq_top
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic ℚ Ω]
    (L : IntermediateField K Ω)
    (hlim : Filter.liminf (fun M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ M ≤ L} ↦
      (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal))) Filter.cofinite = ⊤) :
    Field.HasPropertyN (L : Set Ω) := by
  rw [Field.hasPropertyN_iff]
  refine ⟨fun α _ ↦ Algebra.IsAlgebraic.isAlgebraic α, fun X _ ↦ ?_⟩
  let B : ℝ := (2 * X) ^ 2
  have hlt : (B : EReal) <
      Filter.liminf (fun M : {M : IntermediateField K Ω //
          FiniteDimensional K M ∧ M ≤ L} ↦
        (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal))) Filter.cofinite := by
    rw [hlim]
    exact EReal.coe_lt_top B
  have hev := Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
  rw [Filter.eventually_cofinite] at hev
  let BadM : Set {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} :=
    {M | let _ := M.2.1; widmerDiscrInvariant M.1 ≤ B}
  have hBad_fin : BadM.Finite := hev.subset fun M hM ↦ by
    simpa [BadM, not_lt, EReal.coe_le_coe_iff] using hM
  let S₁ : Set Ω :=
    ⋃ M ∈ BadM, {α : Ω | α ∈ (M.1 : Set Ω) ∧ NumberField.absMulHeight₁ α ≤ X}
  have hS₁_fin : S₁.Finite := hBad_fin.biUnion fun M _ ↦ by
    let _ := M.2.1
    exact finite_setOfPred_absMulHeight₁_le_intermediateField M.1 X
  refine hS₁_fin.subset fun α ⟨hαL, hαX⟩ ↦ ?_
  have hα_int : IsIntegral K α := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α).isIntegral.tower_top
  have hfinM : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  let M : {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} :=
    ⟨K⟮α⟯, hfinM, IntermediateField.adjoin_simple_le_iff.mpr hαL⟩
  have hMBad : M ∈ BadM := by
    change widmerDiscrInvariant K⟮α⟯ ≤ B
    have hga := widmerDiscrInvariant_le_sq_two_mul_absMulHeight₁
      (K := K) (rfl : K⟮α⟯ = K⟮α⟯)
    have hpos : 0 ≤ NumberField.absMulHeight₁ α :=
      zero_le_one.trans (NumberField.one_le_absMulHeight₁ α)
    have hsq : (2 * NumberField.absMulHeight₁ α) ^ 2 ≤ B :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    exact hga.trans hsq
  exact Set.mem_biUnion hMBad ⟨IntermediateField.mem_adjoin_simple_self K α, hαX⟩

/-- **Widmer's refined criterion (`\label{prop:1}`, proper-subextension form)**: variant ranging
over strictly larger finite subextensions `K ⊊ M ⊆ L` (`⊥ < M`). -/
theorem hasPropertyN_of_liminf_proper_widmerDiscrInvariant_eq_top
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic ℚ Ω]
    (L : IntermediateField K Ω)
    (hlim : Filter.liminf (fun M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ ⊥ < M ∧ M ≤ L} ↦
      (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal))) Filter.cofinite = ⊤) :
    Field.HasPropertyN (L : Set Ω) := by
  refine hasPropertyN_of_liminf_widmerDiscrInvariant_eq_top L ?_
  refine top_unique ((Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_)
  intro b hb
  cases b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact absurd hb (not_lt_of_ge le_top)
  | coe r =>
    have hlt : (r : EReal) <
        Filter.liminf (fun M : {M : IntermediateField K Ω //
            FiniteDimensional K M ∧ ⊥ < M ∧ M ≤ L} ↦
          (let _ := M.2.1; (widmerDiscrInvariant M.1 : EReal))) Filter.cofinite := by
      rw [hlim]; exact EReal.coe_lt_top r
    have hev := Filter.eventually_lt_of_lt_liminf hlt (by isBoundedDefault)
    rw [Filter.eventually_cofinite] at hev ⊢
    let emb : {M : IntermediateField K Ω // FiniteDimensional K M ∧ ⊥ < M ∧ M ≤ L} →
        {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} :=
      fun M ↦ ⟨M.1, M.2.1, M.2.2.2⟩
    have hbot_fin : {M : {M : IntermediateField K Ω // FiniteDimensional K M ∧ M ≤ L} |
        M.1 = ⊥}.Finite :=
      Set.Subsingleton.finite fun M₁ h₁ M₂ h₂ ↦ Subtype.ext (h₁.trans h₂.symm)
    refine (hbot_fin.union (hev.image emb)).subset fun M hM ↦ ?_
    by_cases hbot : M.1 = ⊥
    · exact Or.inl hbot
    · refine Or.inr ⟨⟨M.1, M.2.1, lt_of_le_of_ne bot_le (Ne.symm hbot), M.2.2⟩, ?_, rfl⟩
      simpa [not_le] using mt le_of_lt hM

/-- **`Filter.Tendsto` form of Widmer's refined criterion (`\label{prop:1}`)**: if
`widmerDiscrInvariant M → ∞` along `Filter.cofinite` over finite subextensions `K ⊆ M ⊆ L`,
then `L` has Property (N). -/
theorem hasPropertyN_of_tendsto_widmerDiscrInvariant
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic ℚ Ω]
    (L : IntermediateField K Ω)
    (htend : Filter.Tendsto (fun M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ M ≤ L} ↦
      (let _ := M.2.1; widmerDiscrInvariant M.1)) Filter.cofinite Filter.atTop) :
    Field.HasPropertyN (L : Set Ω) := by
  refine hasPropertyN_of_liminf_widmerDiscrInvariant_eq_top L ?_
  refine top_unique ((Filter.le_liminf_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr ?_)
  intro b hb
  cases b with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
  | top => exact absurd hb (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [htend.eventually_ge_atTop r] with M hM
    exact EReal.coe_le_coe hM

/-- **Sublevel-finiteness form of Widmer's refined criterion (`\label{prop:1}`)**: if only
finitely many finite subextensions `K ⊆ M ⊆ L` have `γ(M / K) ≤ B` for every `B : ℝ`,
then `L` has Property (N). -/
theorem hasPropertyN_of_finite_widmerDiscrInvariant_le
    {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic ℚ Ω]
    (L : IntermediateField K Ω)
    (hfin : ∀ B : ℝ, {M : {M : IntermediateField K Ω //
        FiniteDimensional K M ∧ M ≤ L} |
      let _ := M.2.1; widmerDiscrInvariant M.1 ≤ B}.Finite) :
    Field.HasPropertyN (L : Set Ω) := by
  refine hasPropertyN_of_tendsto_widmerDiscrInvariant L (Filter.tendsto_atTop.mpr fun B ↦ ?_)
  rw [Filter.eventually_cofinite]
  exact (hfin B).subset fun M hM ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hM ⊢
    exact hM.le

end WidmerRefinedCriterion

end Papers.arxiv_2310_11337
