module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2301_01668.ParityRing
public import Papers.arxiv_2301_01668.StorageCode

import Mathlib.Tactic.Positivity

/-!
# Group-Algebra Correspondence and Barg–Zémor Necessary Conditions (`arxiv-2301.01668`)

This module formalizes the group-algebra dictionary for coset matrices in `ParityPolyRing ι` and
the Barg–Zémor necessary conditions for binary linear storage codes on additive Cayley graphs over
$\mathbb{F}_2^r$.

## Main declarations

* `Papers.«arxiv-2301.01668».ParityPolyRing.map_generatedBy_cosetMatrix`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.generatedByCosetMatrixEquivSpan`: isomorphism between
  the row space of `cosetMatrix S'` and the principal ideal `Ideal.span {polyOfSubset S'}`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.map_checkedBy_cosetMatrix`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.checkedByCosetMatrixEquivAnn`: isomorphism between the
  null space `(cosetMatrix S').checkedBy` and the annihilator ideal `annIdeal (polyOfSubset S')`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.codeRate_annIdeal_eq_one_sub`: code rate identities
  relating `(cosetMatrix S').checkedBy`, `annIdeal z`, and `Ideal.span {z}`.
* `Papers.«arxiv-2301.01668».ParityPolyRing.codeRate_annIdeal_le_of_odd_inter`,
  `Papers.«arxiv-2301.01668».codeRate_checkedBy_cosetMatrix_le_of_odd_inter`: algebraic rate upper
  bound $1 - 2^{-|T|}$ whenever the filtered subset has odd cardinality.
* `Papers.«arxiv-2301.01668».columnMatrix`, `Papers.«arxiv-2301.01668».columnMatrix_def`,
  `Papers.«arxiv-2301.01668».columnMatrix_apply`, `Papers.«arxiv-2301.01668».columnMatrixFin`,
  `Papers.«arxiv-2301.01668».columnMatrixFin_def`,
  `Papers.«arxiv-2301.01668».columnMatrixFin_apply`:
  the $r \times |S|$ matrix whose columns are the vectors of $S \subseteq \mathbb{F}_2^r$.
* `Papers.«arxiv-2301.01668».bargZemor_odd_card_and_even_rowWeight`,
  `Papers.«arxiv-2301.01668».bargZemor_odd_card_and_even_rowWeight_columnMatrixFin`: Barg–Zémor
  necessary condition for rate $> 1/2$.
* `Papers.«arxiv-2301.01668».bargZemor_even_intersection`,
  `Papers.«arxiv-2301.01668».bargZemor_even_intersection_filter`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.bargZemor_even_intersection_annIdeal`: Barg–Zémor
  $k$-row even intersection necessary condition for rate $> (2^k - 1)/2^k$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.01668`):
* Section 1 (`\label{NeceCon}`, lines 127–135): `Papers.«arxiv-2301.01668».columnMatrix`,
  `Papers.«arxiv-2301.01668».columnMatrixFin`,
  `Papers.«arxiv-2301.01668».bargZemor_odd_card_and_even_rowWeight`,
  `Papers.«arxiv-2301.01668».bargZemor_even_intersection`.
* Section 2 (Propositions at lines 195–240):
  `Papers.«arxiv-2301.01668».ParityPolyRing.map_generatedBy_cosetMatrix`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.generatedByCosetMatrixEquivSpan`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.map_checkedBy_cosetMatrix`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.checkedByCosetMatrixEquivAnn`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.codeRate_annIdeal_eq_one_sub`.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open scoped Matrix
open TauCeti (mem_singleParityCheckCode natCard_singleParityCheckCode singleParityCheckCode)

namespace ParityPolyRing

section GroupAlgebraCorrespondence

private lemma wordSpaceEquiv_vecMul_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : (ι → ZMod 2) → ZMod 2) (S' : Finset (ι → ZMod 2)) :
    wordSpaceEquiv ι (a ᵥ* cosetMatrix S') = wordSpaceEquiv ι a * polyOfSubset S' := by
  rw [show a ᵥ* cosetMatrix S' = fun u ↦ ∑ v, a v * (if u - v ∈ S' then 1 else 0) from
    funext fun u ↦ by
      rw [Matrix.vecMul_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.col_apply, cosetMatrix_apply]]
  exact wordSpaceEquiv_sum_mul_indicator a S'

private lemma wordSpaceEquiv_mulVec_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (c : (ι → ZMod 2) → ZMod 2) :
    wordSpaceEquiv ι (cosetMatrix S' *ᵥ c) = wordSpaceEquiv ι c * polyOfSubset S' := by
  rw [show cosetMatrix S' *ᵥ c = fun u ↦ ∑ v, (if v - u ∈ S' then 1 else 0) * c v from
    funext fun u ↦ by
      rw [Matrix.mulVec_apply]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Matrix.row_apply, cosetMatrix_apply]]
  exact wordSpaceEquiv_sum_indicator_mul c S'

/-- Under `wordSpaceEquiv ι`, the row space `(cosetMatrix S').generatedBy` maps onto the
principal ideal generated by `polyOfSubset S'`. -/
theorem map_generatedBy_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    (cosetMatrix S').generatedBy.map (wordSpaceEquiv ι).toLinearMap =
      (Ideal.span {polyOfSubset S'}).restrictScalars (ZMod 2) := by
  ext y
  rw [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton,
    dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
    exact ⟨wordSpaceEquiv ι a, wordSpaceEquiv_vecMul_cosetMatrix a S'⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := (wordSpaceEquiv ι).surjective q
    exact ⟨a ᵥ* cosetMatrix S', Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩,
      wordSpaceEquiv_vecMul_cosetMatrix a S'⟩

/-- Explicit $\mathbb{F}_2$-linear equivalence between `(cosetMatrix S').generatedBy` and the
principal ideal `Ideal.span {polyOfSubset S'}` in `ParityPolyRing ι`. -/
noncomputable def generatedByCosetMatrixEquivSpan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    (cosetMatrix S').generatedBy ≃ₗ[ZMod 2]
      (Ideal.span {polyOfSubset S'} : Ideal (ParityPolyRing ι)) where
  toFun c := ⟨wordSpaceEquiv ι c.1, by
    rw [← Submodule.restrictScalars_mem (ZMod 2), ← map_generatedBy_cosetMatrix]
    exact Submodule.mem_map_of_mem c.2⟩
  invFun q := ⟨(wordSpaceEquiv ι).symm q.1, by
    obtain ⟨c, hc, hce⟩ := Submodule.mem_map.mp
      (by rw [map_generatedBy_cosetMatrix]; exact q.2 :
        q.1 ∈ (cosetMatrix S').generatedBy.map (wordSpaceEquiv ι).toLinearMap)
    rwa [(wordSpaceEquiv ι).symm_apply_eq.mpr hce.symm]⟩
  left_inv c := Subtype.ext ((wordSpaceEquiv ι).symm_apply_apply c.1)
  right_inv q := Subtype.ext ((wordSpaceEquiv ι).apply_symm_apply q.1)
  map_add' c₁ c₂ := Subtype.ext (map_add (wordSpaceEquiv ι) c₁.1 c₂.1)
  map_smul' a c := Subtype.ext (map_smul (wordSpaceEquiv ι) a c.1)

@[simp, grind =]
theorem coe_generatedByCosetMatrixEquivSpan_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (c : (cosetMatrix S').generatedBy) :
    (generatedByCosetMatrixEquivSpan S' c : ParityPolyRing ι) = wordSpaceEquiv ι c.1 := rfl

@[simp, grind =]
theorem coe_generatedByCosetMatrixEquivSpan_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (q : (Ideal.span {polyOfSubset S'} : Ideal (ParityPolyRing ι))) :
    ((generatedByCosetMatrixEquivSpan S').symm q : (ι → ZMod 2) → ZMod 2) =
      (wordSpaceEquiv ι).symm q.1 := rfl

/-- Under `wordSpaceEquiv ι`, the null space `(cosetMatrix S').checkedBy` maps onto the
annihilator ideal `annIdeal (polyOfSubset S')`. -/
theorem map_checkedBy_cosetMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    (cosetMatrix S').checkedBy.map (wordSpaceEquiv ι).toLinearMap =
      (annIdeal (polyOfSubset S')).restrictScalars (ZMod 2) := by
  ext y
  rw [Submodule.mem_map, Submodule.restrictScalars_mem, mem_annIdeal_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [Matrix.mem_checkedBy_iff] at hc
    change wordSpaceEquiv ι c * polyOfSubset S' = 0
    rw [← wordSpaceEquiv_mulVec_cosetMatrix S' c, hc, map_zero]
  · intro hy
    refine ⟨(wordSpaceEquiv ι).symm y, ?_, (wordSpaceEquiv ι).apply_symm_apply y⟩
    rw [Matrix.mem_checkedBy_iff]; apply (wordSpaceEquiv ι).injective
    rw [wordSpaceEquiv_mulVec_cosetMatrix, (wordSpaceEquiv ι).apply_symm_apply, hy, map_zero]

/-- Explicit $\mathbb{F}_2$-linear equivalence between `(cosetMatrix S').checkedBy` and the
annihilator ideal `annIdeal (polyOfSubset S')` in `ParityPolyRing ι`. -/
noncomputable def checkedByCosetMatrixEquivAnn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    (cosetMatrix S').checkedBy ≃ₗ[ZMod 2]
      (annIdeal (polyOfSubset S') : Ideal (ParityPolyRing ι)) where
  toFun c := ⟨wordSpaceEquiv ι c.1, by
    rw [← Submodule.restrictScalars_mem (ZMod 2), ← map_checkedBy_cosetMatrix]
    exact Submodule.mem_map_of_mem c.2⟩
  invFun q := ⟨(wordSpaceEquiv ι).symm q.1, by
    obtain ⟨c, hc, hce⟩ := Submodule.mem_map.mp
      (by rw [map_checkedBy_cosetMatrix]; exact q.2 :
        q.1 ∈ (cosetMatrix S').checkedBy.map (wordSpaceEquiv ι).toLinearMap)
    rwa [(wordSpaceEquiv ι).symm_apply_eq.mpr hce.symm]⟩
  left_inv c := Subtype.ext ((wordSpaceEquiv ι).symm_apply_apply c.1)
  right_inv q := Subtype.ext ((wordSpaceEquiv ι).apply_symm_apply q.1)
  map_add' c₁ c₂ := Subtype.ext (map_add (wordSpaceEquiv ι) c₁.1 c₂.1)
  map_smul' a c := Subtype.ext (map_smul (wordSpaceEquiv ι) a c.1)

@[simp, grind =]
theorem coe_checkedByCosetMatrixEquivAnn_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (c : (cosetMatrix S').checkedBy) :
    (checkedByCosetMatrixEquivAnn S' c : ParityPolyRing ι) = wordSpaceEquiv ι c.1 := rfl

@[simp, grind =]
theorem coe_checkedByCosetMatrixEquivAnn_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (q : (annIdeal (polyOfSubset S') : Ideal (ParityPolyRing ι))) :
    ((checkedByCosetMatrixEquivAnn S').symm q : (ι → ZMod 2) → ZMod 2) =
      (wordSpaceEquiv ι).symm q.1 := rfl

/-- The code rate of `(cosetMatrix S').checkedBy` equals the $\mathbb{F}_2$-rate of the
annihilator ideal `annIdeal (polyOfSubset S')`. -/
theorem codeRate_checkedBy_cosetMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) :
    codeRate (ZMod 2) (cosetMatrix S').checkedBy =
      codeRate (ZMod 2) ((annIdeal (polyOfSubset S')).restrictScalars (ZMod 2)) := by
  rw [codeRate_def, codeRate_def, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card,
    finrank_parityPolyRing, (checkedByCosetMatrixEquivAnn S').finrank_eq,
    finrank_restrictScalars_eq]

/-- The $\mathbb{F}_2$-rate of `annIdeal z` equals `1` minus the $\mathbb{F}_2$-rate of the
principal ideal `Ideal.span {z}`. -/
theorem codeRate_annIdeal_eq_one_sub {ι : Type*} [Finite ι] (z : ParityPolyRing ι) :
    codeRate (ZMod 2) ((annIdeal z).restrictScalars (ZMod 2)) =
      1 - codeRate (ZMod 2) ((Ideal.span {z}).restrictScalars (ZMod 2)) := by
  have := Fintype.ofFinite ι
  rw [codeRate_def, codeRate_def, finrank_parityPolyRing, finrank_restrictScalars_eq,
    finrank_restrictScalars_eq]
  have hrnR : (Module.finrank (ZMod 2) (annIdeal z) : ℝ) +
      (Module.finrank (ZMod 2) (Ideal.span {z}) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    exact_mod_cast finrank_annIdeal_add_finrank_span z
  push_cast; rw [eq_sub_iff_add_eq, ← add_div, hrnR, div_self (by positivity)]

end GroupAlgebraCorrespondence

section AlgebraicRateBound

private noncomputable def spanMonomCompl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) : Submodule (ZMod 2) (ParityPolyRing ι) :=
  Submodule.span (ZMod 2) (Set.range fun s : {s : Finset ι // s ⊆ Tᶜ} ↦ monom s.1)

private lemma finrank_spanMonomCompl {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    Module.finrank (ZMod 2) (spanMonomCompl T) = 2 ^ (Fintype.card ι - T.card) := by
  have hli : LinearIndependent (ZMod 2) fun s : {s : Finset ι // s ⊆ Tᶜ} ↦ monom s.1 := by
    simpa only [Function.comp_def, monomBasis_apply] using
      (monomBasis ι).linearIndependent.comp (Subtype.val : {s : Finset ι // s ⊆ Tᶜ} → Finset ι)
        Subtype.coe_injective
  rw [spanMonomCompl, finrank_span_eq_card hli]
  have heqv : {s : Finset ι // s ⊆ Tᶜ} ≃ (Tᶜ : Finset ι).powerset :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powerset.mpr s.2⟩
      invFun := fun s ↦ ⟨s.1, Finset.mem_powerset.mp s.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powerset, Finset.card_compl]

private noncomputable def projT {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    ParityPolyRing ι →ₗ[ZMod 2] ParityPolyRing ι :=
  (monomBasis ι).constr (ZMod 2) fun s ↦ if T ⊆ s then monom (s \ T) else 0

private lemma projT_monom {ι : Type*} [Fintype ι] [DecidableEq ι] (T s : Finset ι) :
    projT T (monom s) = if T ⊆ s then monom (s \ T) else 0 := by
  rw [← monomBasis_apply s, projT, Module.Basis.constr_basis]

private lemma projT_monom_mul_monom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T s₂ : Finset ι} (hdisj : Disjoint s₂ T) (s₁ : Finset ι) :
    projT T (monom s₂ * monom s₁) = monom s₂ * projT T (monom s₁) := by
  rw [monom_mul_monom, projT_monom, projT_monom]
  have hsub : T ⊆ symmDiff s₂ s₁ ↔ T ⊆ s₁ := by
    simp only [Finset.subset_iff, Finset.mem_symmDiff]
    exact forall₂_congr fun i hi ↦ by simp [Finset.disjoint_right.mp hdisj hi]
  have hsdiff : (symmDiff s₂ s₁) \ T = symmDiff s₂ (s₁ \ T) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
    by_cases hiT : i ∈ T
    · simp [hiT, Finset.disjoint_right.mp hdisj hiT]
    · simp [hiT]
  split_ifs with h1 h2 h2
  · rw [monom_mul_monom, hsdiff]
  · exact absurd (hsub.mp h1) h2
  · exact absurd (hsub.mpr h2) h1
  · simp

private lemma projT_monom_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T s₂ : Finset ι} (hdisj : Disjoint s₂ T) (f : ParityPolyRing ι) :
    projT T (monom s₂ * f) = monom s₂ * projT T f := by
  conv_lhs => rw [← (monomBasis ι).sum_repr f]
  conv_rhs => rw [← (monomBasis ι).sum_repr f]
  simp_rw [monomBasis_apply, Finset.mul_sum, map_sum, mul_smul_comm, map_smul,
    projT_monom_mul_monom hdisj]
  simp_rw [Finset.mul_sum, mul_smul_comm]

private lemma projT_mul_eq_mul_projT {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Finset ι} {q : ParityPolyRing ι} (hq : q ∈ spanMonomCompl T)
    (f : ParityPolyRing ι) :
    projT T (q * f) = q * projT T f := by
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨s₂, hs₂⟩, rfl⟩ := hx
    exact projT_monom_mul (Finset.subset_compl_iff_disjoint_right.mp hs₂) f
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_mul]
  | smul a x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_mul_assoc]

private lemma augHom_monom {ι : Type*} (s : Finset ι) : augHom ι (monom s) = 1 := by
  rw [monom_def, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ augHom_genX i

private lemma augHom_projT_sigmaMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (w : ι → ZMod 2) :
    augHom ι (projT T (sigmaMap w)) = if ∀ i ∈ T, w i = 1 then 1 else 0 := by
  have hsigma : sigmaMap w = monom (Finset.univ.filter fun i ↦ w i = 1) := by
    rw [sigmaMap_eq_prod_support, monom_def]
  rw [hsigma, projT_monom]
  have hsub : T ⊆ Finset.univ.filter (fun i ↦ w i = 1) ↔ ∀ i ∈ T, w i = 1 := by
    simp [Finset.subset_iff]
  split_ifs with h1 h2 h2
  · rw [augHom_monom]
  · exact absurd (hsub.mp h1) h2
  · exact absurd (hsub.mpr h2) h1
  · simp

private lemma augHom_projT_polyOfSubset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (T : Finset ι)
    [DecidablePred fun w : ι → ZMod 2 ↦ ∀ i ∈ T, w i = 1] :
    augHom ι (projT T (polyOfSubset S')) =
      ((S'.filter fun w ↦ ∀ i ∈ T, w i = 1).card : ZMod 2) := by
  rw [polyOfSubset_def, map_sum, map_sum]; simp_rw [augHom_projT_sigmaMap]
  rw [← mul_one ((S'.filter fun w ↦ ∀ i ∈ T, w i = 1).card : ZMod 2), ← nsmul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> rfl

/-- If the vectors in `S'` having `1` on every coordinate of `T` have odd cardinality, then the
annihilator ideal `annIdeal (polyOfSubset S')` has $\mathbb{F}_2$-rate at most
$1 - 2^{-|T|}$. -/
theorem codeRate_annIdeal_le_of_odd_inter {ι : Type*} [Fintype ι]
    (S' : Finset (ι → ZMod 2)) (T : Finset ι)
    [DecidablePred fun w : ι → ZMod 2 ↦ ∀ i ∈ T, w i = 1]
    (hodd : Odd (S'.filter fun w ↦ ∀ i ∈ T, w i = 1).card) :
    codeRate (ZMod 2) ((annIdeal (polyOfSubset S')).restrictScalars (ZMod 2)) ≤
      1 - 1 / (2 : ℝ) ^ T.card := by
  classical
  let f : ParityPolyRing ι := polyOfSubset S'
  have hsq : projT T f ^ 2 = 1 := by
    rw [sq_eq_augHom_smul_one, augHom_projT_polyOfSubset, ← ZMod.natCast_mod,
      Nat.odd_iff.mp hodd]
    simp
  let φ : spanMonomCompl T →ₗ[ZMod 2] (Ideal.span {f}).restrictScalars (ZMod 2) :=
    { toFun := fun q ↦ ⟨q.1 * f, Ideal.mem_span_singleton.mpr ⟨q.1, mul_comm q.1 f⟩⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (add_mul q₁.1 q₂.1 f)
      map_smul' := fun a q ↦ Subtype.ext (smul_mul_assoc a q.1 f) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hmul : q.1 * f = 0 := congrArg Subtype.val hq
    have hproj : q.1 * projT T f = 0 := by
      rw [← projT_mul_eq_mul_projT q.2 f, hmul, map_zero]
    exact Subtype.ext <| calc q.1 = q.1 * 1 := (mul_one q.1).symm
      _ = q.1 * projT T f ^ 2 := by rw [hsq]
      _ = (q.1 * projT T f) * projT T f := by rw [sq, mul_assoc]
      _ = 0 := by rw [hproj, zero_mul]
  have hdim : 2 ^ (Fintype.card ι - T.card) ≤ Module.finrank (ZMod 2) (Ideal.span {f}) := by
    rw [← finrank_spanMonomCompl T, ← finrank_restrictScalars_eq (Ideal.span {f})]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rw [codeRate_annIdeal_eq_one_sub, codeRate_def, finrank_parityPolyRing,
    finrank_restrictScalars_eq]
  have hdiv : (2 : ℝ) ^ (Fintype.card ι - T.card) / (2 : ℝ) ^ Fintype.card ι ≤
      (Module.finrank (ZMod 2) (Ideal.span {f}) : ℝ) / (2 : ℝ) ^ Fintype.card ι :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdim) (by positivity)
  have hpow : (2 : ℝ) ^ (Fintype.card ι - T.card) / (2 : ℝ) ^ Fintype.card ι =
      1 / (2 : ℝ) ^ T.card := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel (Finset.card_le_univ T), pow_add]
    have h1 : (2 : ℝ) ^ (Fintype.card ι - T.card) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ T.card ≠ 0 := by positivity
    field_simp
  push_cast at hdiv ⊢; linarith

end AlgebraicRateBound

end ParityPolyRing

section BargZemor

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide

private lemma card_filter_coe {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun w : S ↦ p w.1).card = (S.filter p).card := by
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · rw [Finset.mem_filter] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw.2⟩
  · intro w hw; obtain ⟨hwS, hwp⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩, by simp [hwp], rfl⟩

private lemma card_filter_insert_zero {ι : Type*} [DecidableEq (ι → ZMod 2)]
    {S : Finset (ι → ZMod 2)} {T : Finset ι} (hT : T.Nonempty)
    [DecidablePred fun w : ι → ZMod 2 ↦ ∀ i ∈ T, w i = 1] :
    ((insert 0 S).filter fun w ↦ ∀ i ∈ T, w i = 1) = S.filter fun w ↦ ∀ i ∈ T, w i = 1 := by
  ext w; simp only [Finset.mem_filter, Finset.mem_insert]
  refine ⟨?_, fun ⟨hw, h⟩ ↦ ⟨Or.inr hw, h⟩⟩
  rintro ⟨rfl | hw, h⟩
  · obtain ⟨i, hi⟩ := hT; exact absurd (h i hi) (by simp)
  · exact ⟨hw, h⟩

private lemma cosetParityMatrix_addCayley_eq_cosetMatrix {ι : Type*} [Fintype ι]
    {S : Finset (ι → ZMod 2)} (h0 : (0 : ι → ZMod 2) ∉ S)
    [DecidableEq (ι → ZMod 2)]
    [DecidableRel (SimpleGraph.addCayley (S : Set (ι → ZMod 2))).Adj] :
    cosetParityMatrix (SimpleGraph.addCayley (S : Set (ι → ZMod 2))) =
      cosetMatrix (insert 0 S) := by
  convert (cosetMatrix_insert_zero_eq_cosetParityMatrix h0).symm

/-- Rate upper bound for `(cosetMatrix S').checkedBy`: if the vectors in `S'` having `1` on
every coordinate of `T` have odd cardinality, then the code rate is at most $1 - 2^{-|T|}$. -/
theorem codeRate_checkedBy_cosetMatrix_le_of_odd_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S' : Finset (ι → ZMod 2)) (T : Finset ι)
    [DecidablePred fun w : ι → ZMod 2 ↦ ∀ i ∈ T, w i = 1]
    (hodd : Odd (S'.filter fun w ↦ ∀ i ∈ T, w i = 1).card) :
    codeRate (ZMod 2) (cosetMatrix S').checkedBy ≤ 1 - 1 / (2 : ℝ) ^ T.card := by
  rw [ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq]
  exact ParityPolyRing.codeRate_annIdeal_le_of_odd_inter S' T hodd

/-- The $r \times |S|$ binary matrix whose columns are the elements of $S \subseteq \mathbb{F}_2^r$.
-/
def columnMatrix {r : ℕ} (S : Finset (Fin r → ZMod 2)) : Matrix (Fin r) S (ZMod 2) :=
  Matrix.of fun i w ↦ w.1 i

/-- Definitional unfolding of `Papers.«arxiv-2301.01668».columnMatrix`. -/
theorem columnMatrix_def {r : ℕ} (S : Finset (Fin r → ZMod 2)) :
    columnMatrix S = Matrix.of fun i w ↦ w.1 i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2301.01668».columnMatrix`. -/
@[simp, grind =]
theorem columnMatrix_apply {r : ℕ} (S : Finset (Fin r → ZMod 2)) (i : Fin r) (w : S) :
    columnMatrix S i w = w.1 i := rfl

/-- Reindexed $r \times |S|$ column matrix indexed by `Fin S.card` via an equivalence
`e : Fin S.card ≃ S`. -/
def columnMatrixFin {r : ℕ} (S : Finset (Fin r → ZMod 2)) (e : Fin S.card ≃ S) :
    Matrix (Fin r) (Fin S.card) (ZMod 2) :=
  Matrix.of fun i j ↦ (e j).1 i

/-- Definitional unfolding of `Papers.«arxiv-2301.01668».columnMatrixFin`. -/
theorem columnMatrixFin_def {r : ℕ} (S : Finset (Fin r → ZMod 2)) (e : Fin S.card ≃ S) :
    columnMatrixFin S e = Matrix.of fun i j ↦ (e j).1 i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2301.01668».columnMatrixFin`. -/
@[simp, grind =]
theorem columnMatrixFin_apply {r : ℕ} (S : Finset (Fin r → ZMod 2)) (e : Fin S.card ≃ S)
    (i : Fin r) (j : Fin S.card) :
    columnMatrixFin S e i j = (e j).1 i := rfl

/-- The Hamming weight of row `i` of `columnMatrix S` equals the number of vectors in `S` whose
`i`-th coordinate is `1`. -/
theorem hammingNorm_row_columnMatrix {r : ℕ} (S : Finset (Fin r → ZMod 2)) (i : Fin r) :
    hammingNorm ((columnMatrix S).row i) = (S.filter fun w ↦ w i = 1).card := by
  have hnorm : hammingNorm ((columnMatrix S).row i) =
      (Finset.univ.filter fun w : S ↦ w.1 i = 1).card := by
    change (Finset.univ.filter fun w : S ↦ (columnMatrix S).row i w ≠ 0).card = _; congr 1; ext w
    rw [Finset.mem_filter, Finset.mem_filter, Matrix.row_apply, columnMatrix_apply,
      zmod2_ne_zero_iff_eq_one]
  rw [hnorm, card_filter_coe S (fun w ↦ w i = 1)]

/-- The Hamming weight of row `i` of `columnMatrixFin S e` equals that of `columnMatrix S`. -/
theorem hammingNorm_row_columnMatrixFin {r : ℕ} (S : Finset (Fin r → ZMod 2))
    (e : Fin S.card ≃ S) (i : Fin r) :
    hammingNorm ((columnMatrixFin S e).row i) = hammingNorm ((columnMatrix S).row i) := by
  change (Finset.univ.filter fun j : Fin S.card ↦ (columnMatrixFin S e).row i j ≠ 0).card =
    (Finset.univ.filter fun w : S ↦ (columnMatrix S).row i w ≠ 0).card
  refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  · rw [Finset.mem_filter] at hj ⊢; rw [Matrix.row_apply, columnMatrixFin_apply] at hj
    rw [Matrix.row_apply, columnMatrix_apply]; exact ⟨Finset.mem_univ _, hj.2⟩
  · rw [Finset.mem_filter] at hw ⊢; rw [Matrix.row_apply, columnMatrix_apply] at hw
    rw [Matrix.row_apply, columnMatrixFin_apply, Equiv.apply_symm_apply]
    exact ⟨Finset.mem_univ _, hw.2⟩

private lemma bargZemor_odd_card_and_even_rowWeight_of_rate {r : ℕ}
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (hrate : 1 / 2 < codeRate (ZMod 2) (cosetMatrix (insert 0 S)).checkedBy) :
    Odd S.card ∧ ∀ i : Fin r, Even (hammingNorm ((columnMatrix S).row i)) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [← Nat.not_even_iff_odd]; intro hEven
    have hodd : Odd (((insert 0 S).filter fun w ↦
        ∀ i ∈ (∅ : Finset (Fin r)), w i = 1).card) := by
      rw [show ((insert 0 S).filter fun w ↦ ∀ i ∈ (∅ : Finset (Fin r)), w i = 1) = insert 0 S by
        ext w; simp, Finset.card_insert_of_notMem h0]
      exact hEven.add_one
    have hle := codeRate_checkedBy_cosetMatrix_le_of_odd_inter (insert 0 S) ∅ hodd
    rw [Finset.card_empty, pow_zero, div_one, sub_self] at hle; linarith
  · rw [← Nat.not_odd_iff_even]; intro hOdd
    have hodd' : Odd (((insert 0 S).filter fun w ↦
        ∀ j ∈ ({i} : Finset (Fin r)), w j = 1).card) := by
      rw [show ((insert 0 S).filter fun w ↦ ∀ j ∈ ({i} : Finset (Fin r)), w j = 1) =
        S.filter fun w ↦ w i = 1 by
          rw [card_filter_insert_zero (Finset.singleton_nonempty i)]; ext w; simp,
        ← hammingNorm_row_columnMatrix S i]
      exact hOdd
    have hle := codeRate_checkedBy_cosetMatrix_le_of_odd_inter (insert 0 S) {i} hodd'
    rw [Finset.card_singleton, pow_one] at hle; linarith

private lemma bargZemor_even_intersection_of_rate {r k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin r → ZMod 2)}
    (hrate : ((2 ^ k - 1 : ℝ) / (2 ^ k : ℝ)) <
      codeRate (ZMod 2) (cosetMatrix (insert 0 S)).checkedBy)
    (rows : Fin k → Fin r) :
    Even (S.filter fun w ↦ ∀ j, w (rows j) = 1).card := by
  rw [← Nat.not_odd_iff_even]; intro hOdd
  let T : Finset (Fin r) := Finset.univ.image rows
  have hT_ne : T.Nonempty := ⟨rows ⟨0, by omega⟩, Finset.mem_image_of_mem rows (Finset.mem_univ _)⟩
  have hT_card : T.card ≤ k := (Finset.card_image_le).trans_eq (Fintype.card_fin k)
  have hodd' : Odd (((insert 0 S).filter fun w ↦ ∀ i ∈ T, w i = 1).card) := by
    rwa [show ((insert 0 S).filter fun w ↦ ∀ i ∈ T, w i = 1) =
      S.filter fun w ↦ ∀ j, w (rows j) = 1 by rw [card_filter_insert_zero hT_ne]; ext w; simp [T]]
  have hle := codeRate_checkedBy_cosetMatrix_le_of_odd_inter (insert 0 S) T hodd'
  have hinv_le : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ T.card :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hT_card)
  have heq : 1 - 1 / (2 : ℝ) ^ k = (2 ^ k - 1 : ℝ) / (2 ^ k : ℝ) := by
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  linarith

/-- Necessary condition for binary linear storage codes on additive Cayley graphs over
$\mathbb{F}_2^r$: if the storage code checked by `cosetParityMatrix (SimpleGraph.addCayley S)`
has rate strictly greater than $1/2$, then $|S|$ is odd and every row of `columnMatrix S` has
even Hamming weight. -/
theorem bargZemor_odd_card_and_even_rowWeight {r : ℕ}
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (hrate : 1 / 2 < codeRate (ZMod 2)
      (cosetParityMatrix (SimpleGraph.addCayley (S : Set (Fin r → ZMod 2)))).checkedBy) :
    Odd S.card ∧ ∀ i : Fin r, Even (hammingNorm ((columnMatrix S).row i)) := by
  rw [cosetParityMatrix_addCayley_eq_cosetMatrix h0] at hrate
  exact bargZemor_odd_card_and_even_rowWeight_of_rate h0 hrate

/-- Variant of `Papers.«arxiv-2301.01668».bargZemor_odd_card_and_even_rowWeight` expressed using
`columnMatrixFin S e` for any enumeration `e : Fin S.card ≃ S`. -/
theorem bargZemor_odd_card_and_even_rowWeight_columnMatrixFin {r : ℕ}
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (e : Fin S.card ≃ S)
    (hrate : 1 / 2 < codeRate (ZMod 2)
      (cosetParityMatrix (SimpleGraph.addCayley (S : Set (Fin r → ZMod 2)))).checkedBy) :
    Odd S.card ∧ ∀ i : Fin r, Even (hammingNorm ((columnMatrixFin S e).row i)) := by
  obtain ⟨hodd, heven⟩ := bargZemor_odd_card_and_even_rowWeight h0 hrate
  exact ⟨hodd, fun i ↦ by rw [hammingNorm_row_columnMatrixFin]; exact heven i⟩

/-- Annihilator-ideal formulation of
`Papers.«arxiv-2301.01668».bargZemor_odd_card_and_even_rowWeight`: if
`annIdeal (polyOfSubset (insert 0 S))` has $\mathbb{F}_2$-rate strictly greater than $1/2$ and
$0 \notin S$, then $|S|$ is odd and every row of `columnMatrix S` has even Hamming weight. -/
theorem ParityPolyRing.bargZemor_odd_card_and_even_rowWeight_annIdeal {r : ℕ}
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (hrate : 1 / 2 < codeRate (ZMod 2) ((ParityPolyRing.annIdeal
      (ParityPolyRing.polyOfSubset (insert 0 S))).restrictScalars (ZMod 2))) :
    Odd S.card ∧ ∀ i : Fin r, Even (hammingNorm ((columnMatrix S).row i)) := by
  rw [← ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq] at hrate
  exact bargZemor_odd_card_and_even_rowWeight_of_rate h0 hrate

/-- Variant of `Papers.«arxiv-2301.01668».bargZemor_even_intersection` phrased directly with
`Finset.filter` on `S`. -/
theorem bargZemor_even_intersection_filter {r k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (hrate : ((2 ^ k - 1 : ℝ) / (2 ^ k : ℝ)) < codeRate (ZMod 2)
      (cosetParityMatrix (SimpleGraph.addCayley (S : Set (Fin r → ZMod 2)))).checkedBy) :
    ∀ rows : Fin k → Fin r, Even (S.filter fun w ↦ ∀ j, w (rows j) = 1).card := by
  rw [cosetParityMatrix_addCayley_eq_cosetMatrix h0] at hrate
  exact bargZemor_even_intersection_of_rate hk hrate

/-- Necessary condition for binary linear storage codes on additive Cayley graphs over
$\mathbb{F}_2^r$: if the storage code checked by `cosetParityMatrix (SimpleGraph.addCayley S)`
has rate strictly greater than $(2^k - 1)/2^k$ ($k \ge 2$), then any $k$ rows of `columnMatrix S`
have even intersection. -/
theorem bargZemor_even_intersection {r k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin r → ZMod 2)} (h0 : (0 : Fin r → ZMod 2) ∉ S)
    (hrate : ((2 ^ k - 1 : ℝ) / (2 ^ k : ℝ)) < codeRate (ZMod 2)
      (cosetParityMatrix (SimpleGraph.addCayley (S : Set (Fin r → ZMod 2)))).checkedBy) :
    ∀ rows : Fin k → Fin r,
      Even (Finset.univ.filter fun w : S ↦ ∀ j, columnMatrix S (rows j) w = 1).card := by
  intro rows
  change Even (Finset.univ.filter fun w : S ↦ ∀ j, w.1 (rows j) = 1).card
  rw [card_filter_coe S (fun w ↦ ∀ j, w (rows j) = 1)]
  exact bargZemor_even_intersection_filter hk h0 hrate rows

/-- Annihilator-ideal formulation of `Papers.«arxiv-2301.01668».bargZemor_even_intersection`: if
`annIdeal (polyOfSubset (insert 0 S))` has $\mathbb{F}_2$-rate strictly greater than
$(2^k - 1)/2^k$ ($k \ge 2$), then any $k$ rows of `columnMatrix S` have even intersection. -/
theorem ParityPolyRing.bargZemor_even_intersection_annIdeal {r k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin r → ZMod 2))
    (hrate : ((2 ^ k - 1 : ℝ) / (2 ^ k : ℝ)) <
      codeRate (ZMod 2) ((ParityPolyRing.annIdeal
        (ParityPolyRing.polyOfSubset (insert 0 S))).restrictScalars (ZMod 2))) :
    ∀ rows : Fin k → Fin r, Even (S.filter fun w ↦ ∀ j, w (rows j) = 1).card := by
  rw [← ParityPolyRing.codeRate_checkedBy_cosetMatrix_eq] at hrate
  exact bargZemor_even_intersection_of_rate hk hrate

end BargZemor

section Witnesses

private lemma codeRate_checkedBy_cosetMatrix_univ {r : ℕ} :
    codeRate (ZMod 2) (cosetMatrix (Finset.univ : Finset (Fin r → ZMod 2))).checkedBy =
      1 - 1 / (2 : ℝ) ^ r := by
  have hsum : ∀ c : (Fin r → ZMod 2) → ZMod 2, ∀ u : Fin r → ZMod 2,
      (cosetMatrix (Finset.univ : Finset (Fin r → ZMod 2)) *ᵥ c) u = ∑ i, c i := fun c u ↦ by
    rw [Matrix.mulVec_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [Matrix.row_apply, cosetMatrix_apply]
  have hcode : (cosetMatrix (Finset.univ : Finset (Fin r → ZMod 2))).checkedBy =
      singleParityCheckCode (ZMod 2) (Fin r → ZMod 2) := by
    ext c; rw [Matrix.mem_checkedBy_iff, mem_singleParityCheckCode, funext_iff]
    exact ⟨fun h ↦ by rw [← hsum c 0]; exact h 0, fun h u ↦ by rw [hsum c u]; exact h⟩
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := singleParityCheckCode (ZMod 2) (Fin r → ZMod 2))
  rw [Nat.card_zmod, natCard_singleParityCheckCode, Nat.card_zmod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin] at hpow
  rw [hcode, codeRate_linearCode_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.pow_right_injective (by decide : 1 < 2) hpow.symm,
    Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]
  push_cast; have hne : (2 : ℝ) ^ r ≠ 0 := by positivity
  field_simp

/-- Intended-domain witness on $\mathbb{F}_2^2$: taking $S = \{![1, 0], ![0, 1], ![1, 1]\}$
yields code rate $3 / 4 > 1 / 2$ (satisfying odd $|S| = 3$ and even row weights $2$), while the
two rows intersect in $1$ position, demonstrating sharpness of the strict bound $3 / 4 < R$. -/
theorem bargZemor_fin_two_witness :
    let S : Finset (Fin 2 → ZMod 2) := {![1, 0], ![0, 1], ![1, 1]}
    codeRate (ZMod 2) (cosetParityMatrix
        (SimpleGraph.addCayley (S : Set (Fin 2 → ZMod 2)))).checkedBy = 3 / 4 ∧
      (Odd S.card ∧ ∀ i : Fin 2, Even (hammingNorm ((columnMatrix S).row i))) ∧
      ¬ Even (Finset.univ.filter fun w : S ↦ ∀ j : Fin 2, columnMatrix S j w = 1).card := by
  intro S
  have h0 : (0 : Fin 2 → ZMod 2) ∉ S := by decide
  have hS_univ : insert (0 : Fin 2 → ZMod 2) S = Finset.univ := by decide
  have hrate : codeRate (ZMod 2) (cosetParityMatrix
      (SimpleGraph.addCayley (S : Set (Fin 2 → ZMod 2)))).checkedBy = 3 / 4 := by
    rw [cosetParityMatrix_addCayley_eq_cosetMatrix h0, hS_univ, codeRate_checkedBy_cosetMatrix_univ]
    norm_num
  refine ⟨hrate, bargZemor_odd_card_and_even_rowWeight h0 (by rw [hrate]; norm_num), ?_⟩
  change ¬ Even (Finset.univ.filter fun w : S ↦ ∀ j : Fin 2, w.1 j = 1).card
  rw [card_filter_coe S (fun w ↦ ∀ j : Fin 2, w j = 1)]; decide

/-- Sharpness witness on $\mathbb{F}_2^1$: for $S = \{![1]\}$, the storage code has rate
$1 / 2$ while row $0$ has odd weight $1$, showing that $1 / 2 < R$ cannot be weakened to
$1 / 2 \le R$. -/
theorem bargZemor_fin_one_sharpness_witness :
    let S : Finset (Fin 1 → ZMod 2) := {![1]}
    codeRate (ZMod 2) (cosetParityMatrix
        (SimpleGraph.addCayley (S : Set (Fin 1 → ZMod 2)))).checkedBy = 1 / 2 ∧
      ¬ Even (hammingNorm ((columnMatrix S).row 0)) := by
  intro S
  have h0 : (0 : Fin 1 → ZMod 2) ∉ S := by decide
  have hS_univ : insert (0 : Fin 1 → ZMod 2) S = Finset.univ := by decide
  refine ⟨?_, by rw [hammingNorm_row_columnMatrix]; decide⟩
  rw [cosetParityMatrix_addCayley_eq_cosetMatrix h0, hS_univ, codeRate_checkedBy_cosetMatrix_univ]
  norm_num

end Witnesses

end Papers.arxiv_2301_01668
