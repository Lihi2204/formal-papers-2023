module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2308_14580.UniformMoments

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Projective expected value and dimension ratio (`arXiv:2308.14580`, Section 5)

Formalization of `\label{que:projective}` (lines 544–552) and the dimension-ratio remark
(line 542) of *Distribution of the number of zeros of polynomials over a finite field*
(`arXiv:2308.14580`).

## Main declarations

- `Papers.arxiv_2308_14580.card_nonzeroHomogeneous`,
  `Papers.arxiv_2308_14580.card_projectivization_fin`,
  `Papers.arxiv_2308_14580.card_projectivization_fin_cast`
- `Papers.arxiv_2308_14580.projectiveZeroCount`,
  `Papers.arxiv_2308_14580.projectiveZeroCount_def`,
  `Papers.arxiv_2308_14580.projectiveZeroCount_eq_card_subtype`,
  `Papers.arxiv_2308_14580.projectiveZeroCount_smul`,
  `Papers.arxiv_2308_14580.projectiveZeroCount_mk_rep`,
  `Papers.arxiv_2308_14580.projectiveZeroCount_deg_zero_of_ne_zero`
- `Papers.arxiv_2308_14580.homogeneousEvalLinearMap`,
  `Papers.arxiv_2308_14580.homogeneousEvalLinearMap_def`,
  `Papers.arxiv_2308_14580.homogeneousEvalLinearMap_apply`,
  `Papers.arxiv_2308_14580.surjective_homogeneousEvalLinearMap`
- `Papers.arxiv_2308_14580.finrank_restrictDegree`,
  `Papers.arxiv_2308_14580.tendsto_choose_add_div_pow_zero`,
  `Papers.arxiv_2308_14580.tendsto_choose_sub_one_div_pow_zero`,
  `Papers.arxiv_2308_14580.tendsto_finrank_restrictTotalDegree_div_restrictDegree`,
  `Papers.arxiv_2308_14580.tendsto_log_card_restrictTotalDegree_div_restrictDegree`,
  `Papers.arxiv_2308_14580.tendsto_card_restrictTotalDegree_div_restrictDegree`,
  `Papers.arxiv_2308_14580.not_tendsto_finrank_restrictTotalDegree_div_restrictDegree_zero`,
  `Papers.arxiv_2308_14580.finrank_restrictTotalDegree_ne_choose_sub_one`
- `Papers.arxiv_2308_14580.uniformOn_univ_nonzeroHomogeneous_mem_zeroLocus`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_projectivization_eq`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_nonzeroHomogeneous`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_nonzeroHomogeneous_succ`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_projectivization_succ`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_nonzeroHomogeneous_deg_zero`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_fin_one_ne_succ_formula`
- `Papers.arxiv_2308_14580.tendsto_expectation_projectiveZeroCount_nonzeroHomogeneous_succ`,
  `Papers.arxiv_2308_14580.tendsto_expectation_projectiveZeroCount_div_pow`,
  `Papers.arxiv_2308_14580.not_tendsto_expectation_projectiveZeroCount_div_pow_one`,
  `Papers.arxiv_2308_14580.tendsto_projectiveExpectation_div_pow_atTop`,
  `Papers.arxiv_2308_14580.tendsto_expectation_projectiveZeroCount_div_pow_field`,
  `Papers.arxiv_2308_14580.expectation_projectiveZeroCount_witness_galoisField`

## Source correspondence

`Probability_distribution.tex`:
- Line 542: `finrank_restrictDegree`, `tendsto_choose_add_div_pow_zero`,
  `tendsto_choose_sub_one_div_pow_zero`,
  `tendsto_finrank_restrictTotalDegree_div_restrictDegree`,
  `tendsto_log_card_restrictTotalDegree_div_restrictDegree`,
  `tendsto_card_restrictTotalDegree_div_restrictDegree`,
  `not_tendsto_finrank_restrictTotalDegree_div_restrictDegree_zero`,
  `finrank_restrictTotalDegree_ne_choose_sub_one`.
- Lines 544–552: `card_nonzeroHomogeneous`,
  `card_projectivization_fin`, `card_projectivization_fin_cast`, `projectiveZeroCount`,
  `homogeneousEvalLinearMap`, `uniformOn_univ_nonzeroHomogeneous_mem_zeroLocus`,
  `expectation_projectiveZeroCount_projectivization_eq`,
  `expectation_projectiveZeroCount_nonzeroHomogeneous`,
  `expectation_projectiveZeroCount_nonzeroHomogeneous_succ`,
  `expectation_projectiveZeroCount_projectivization_succ`,
  `expectation_projectiveZeroCount_fin_one_ne_succ_formula`,
  `tendsto_expectation_projectiveZeroCount_nonzeroHomogeneous_succ`,
  `tendsto_projectiveExpectation_div_pow_atTop`.

## Formalization Notes

1. Line 542 writes `\binom{n+d-1}{d}/(d+1)^n` for `\FF_q[x_1,\cdots,x_n]_d` vs.
   `\FF_q[x_1,\cdots,x_n]_{(d,\cdots,d)}`; `restrictTotalDegree (Fin n) F d` has dimension
   `\binom{n+d}{d}` (`\binom{n+d-1}{d}` is the homogeneous dimension; disproved at `n = 1, d = 1`
   in `finrank_restrictTotalDegree_ne_choose_sub_one`). Both ratios tend to `0` for `1 ≤ d`,
   whereas at `d = 0` the ratio is identically `1`
   (`not_tendsto_finrank_restrictTotalDegree_div_restrictDegree_zero`).
2. Line 544 writes `n` variables `\FF_q[x_1,\cdots,x_n]_d^h` while line 547 uses `q^{n+1}-1` and
   `\binom{n+d}{d}`, matching `n + 1` variables (`ℙ^n`) and nonzero polynomials (`[f]` in `ℙ`;
   disproved for `Fin 1` at `d = 1` over `ZMod 2` in
   `expectation_projectiveZeroCount_fin_one_ne_succ_formula`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory MvPolynomial ProbabilityTheory
open scoped FiniteFieldPolyZeros

/-! ### 1. Projective cardinalities, zero counts, and evaluation linear maps -/

/-- Cardinality of nonzero homogeneous polynomials of degree `d` in `n` variables over a finite
field `F`. -/
theorem card_nonzeroHomogeneous (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Nat.card {f : homogeneousSubmodule (Fin n) F d // f ≠ 0} =
      Fintype.card F ^ n.multichoose d - 1 := by
  classical
  let e : {f : homogeneousSubmodule (Fin n) F d // f ≠ 0} ⊕ Unit ≃
      homogeneousSubmodule (Fin n) F d :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ 0)
      invFun := fun f ↦ if h : f = 0 then Sum.inr () else Sum.inl ⟨f, h⟩
      left_inv := by
        rintro (⟨f, hf⟩ | ⟨⟩)
        · simp [hf]
        · simp
      right_inv := fun f ↦ by
        by_cases h : f = 0 <;> simp [h] }
  let _ : Finite (homogeneousSubmodule (Fin n) F d) :=
    FiniteFieldPolyZeros.instFiniteHomogeneousSubmodule d
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_unique (α := Unit), card_homogeneousSubmodule,
    Nat.card_fin, Nat.card_eq_fintype_card (α := F)] at hsum
  omega

/-- Fraction-free cardinality relation for the projective space `Projectivization F (Fin n → F)`
over a finite field `F`. -/
theorem card_projectivization_fin (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype.card F ^ n - 1 = Nat.card (Projectivization F (Fin n → F)) * (Fintype.card F - 1) := by
  simpa [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] using
    Projectivization.card F (Fin n → F)

/-- Real-valued cardinality relation for the projective space `Projectivization F (Fin n → F)`
over a finite field `F`. -/
theorem card_projectivization_fin_cast (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (Fintype.card F : ℝ) ^ n - 1 =
      (Nat.card (Projectivization F (Fin n → F)) : ℝ) * ((Fintype.card F : ℝ) - 1) := by
  have hpow : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow _ _ Fintype.card_pos
  have hcard : 1 ≤ Fintype.card F := Fintype.card_pos
  have h := congrArg (Nat.cast (R := ℝ)) (card_projectivization_fin F n)
  rwa [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one, Nat.cast_mul,
    Nat.cast_sub hcard, Nat.cast_one] at h

/-- Number of projective zeros in `Projectivization F (Fin m → F)` of a degree-`d` homogeneous
polynomial `f : MvPolynomial.homogeneousSubmodule (Fin m) F d`. -/
def projectiveZeroCount {m : ℕ} (d : ℕ) (F : Type*) [Field F]
    (f : homogeneousSubmodule (Fin m) F d) : ℕ :=
  Nat.card {L : Projectivization F (Fin m → F) //
    L ∈ Projectivization.zeroLocus (fun _ : Unit ↦ f.1)}

/-- Defining cardinality formula for `projectiveZeroCount`. -/
theorem projectiveZeroCount_def {m d : ℕ} {F : Type*} [Field F]
    (f : homogeneousSubmodule (Fin m) F d) :
    projectiveZeroCount d F f = Nat.card {L : Projectivization F (Fin m → F) //
      L ∈ Projectivization.zeroLocus (fun _ : Unit ↦ f.1)} := (rfl)

/-- Projective zero count expressed via vanishing at projective representatives `L.rep`. -/
theorem projectiveZeroCount_eq_card_subtype {m d : ℕ} {F : Type*} [Field F]
    (f : homogeneousSubmodule (Fin m) F d) :
    projectiveZeroCount d F f =
      Nat.card {L : Projectivization F (Fin m → F) // eval L.rep f.1 = 0} := by
  rw [projectiveZeroCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun L ↦ ?_)
  have hp : ∀ _ : Unit, (f.1 : MvPolynomial (Fin m) F).IsHomogeneous d :=
    fun _ ↦ (mem_homogeneousSubmodule d f.1).mp f.2
  simp [Projectivization.mem_zeroLocus_iff_eval_rep hp L]

/-- Scaling a homogeneous polynomial by a nonzero scalar preserves its projective zero count. -/
@[simp]
theorem projectiveZeroCount_smul {m d : ℕ} {F : Type*} [Field F] {c : F} (hc : c ≠ 0)
    (f : homogeneousSubmodule (Fin m) F d) :
    projectiveZeroCount d F (c • f) = projectiveZeroCount d F f := by
  rw [projectiveZeroCount_eq_card_subtype, projectiveZeroCount_eq_card_subtype]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun L ↦ by simp [smul_eq_C_mul, hc])

@[simp]
theorem projectiveZeroCount_mk_rep {m d : ℕ} {F : Type*} [Field F]
    (f : homogeneousSubmodule (Fin m) F d) (hf : f ≠ 0) :
    projectiveZeroCount d F (Projectivization.mk F f hf).rep = projectiveZeroCount d F f := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F f hf
  exact hu ▸ projectiveZeroCount_smul u.ne_zero f

/-- A nonzero homogeneous polynomial of degree `0` has no projective zeros. -/
theorem projectiveZeroCount_deg_zero_of_ne_zero {m : ℕ} {F : Type*} [Field F]
    {f : homogeneousSubmodule (Fin m) F 0} (hf : f ≠ 0) : projectiveZeroCount 0 F f = 0 := by
  rw [projectiveZeroCount_eq_card_subtype]
  have hc : f.1 = C (f.1.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((mem_homogeneousSubmodule 0 f.1).mp f.2).totalDegree_le)
  have hc0 : f.1.coeff 0 ≠ 0 := fun h0 ↦ hf (Subtype.ext (by rw [hc, h0, map_zero]; rfl))
  exact @Nat.card_of_isEmpty _
    ⟨fun L ↦ hc0 (by simpa using (congrArg (eval L.1.rep) hc.symm).trans L.2)⟩

/-- Evaluation at `L.rep` as an `F`-linear map from
`MvPolynomial.homogeneousSubmodule (Fin m) F d` to `F`. -/
def homogeneousEvalLinearMap {m : ℕ} (d : ℕ) (F : Type*) [Field F]
    (L : Projectivization F (Fin m → F)) : homogeneousSubmodule (Fin m) F d →ₗ[F] F where
  toFun f := eval L.rep f.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp [smul_eq_C_mul]

/-- Underlying evaluation function of `homogeneousEvalLinearMap`. -/
theorem homogeneousEvalLinearMap_def {m d : ℕ} {F : Type*} [Field F]
    (L : Projectivization F (Fin m → F)) :
    (homogeneousEvalLinearMap d F L : homogeneousSubmodule (Fin m) F d → F) =
      fun f ↦ eval L.rep f.1 := (rfl)

@[simp]
theorem homogeneousEvalLinearMap_apply {m d : ℕ} {F : Type*} [Field F]
    (L : Projectivization F (Fin m → F)) (f : homogeneousSubmodule (Fin m) F d) :
    homogeneousEvalLinearMap d F L f = eval L.rep f.1 := (rfl)

/-- Point evaluation at any projective point `L : Projectivization F (Fin m → F)` is a surjective
`F`-linear map on `MvPolynomial.homogeneousSubmodule (Fin m) F d`. -/
theorem surjective_homogeneousEvalLinearMap {m : ℕ} (d : ℕ) (F : Type*) [Field F]
    (L : Projectivization F (Fin m → F)) :
    Function.Surjective (homogeneousEvalLinearMap d F L) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp L.rep_ne_zero
  have hmem : (X i ^ d : MvPolynomial (Fin m) F) ∈ homogeneousSubmodule (Fin m) F d :=
    (mem_homogeneousSubmodule d _).mpr (isHomogeneous_X_pow i d)
  intro y
  refine ⟨(y * ((L.rep i) ^ d)⁻¹) • ⟨X i ^ d, hmem⟩, ?_⟩
  simp [smul_eq_C_mul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hi)]

/-! ### 2. Point-vanishing probability and quotient equivalence -/

private theorem one_le_multichoose_of_pos {m : ℕ} (hm : 1 ≤ m) (d : ℕ) : 1 ≤ m.multichoose d := by
  rw [Nat.multichoose_eq]; exact Nat.choose_pos (by omega)

/-- Under `uniformOn Set.univ` on nonzero degree-`d` homogeneous polynomials over a finite field
`F` of order `q = Fintype.card F` in `m` variables, a fixed projective point `L` is a zero with
probability `(q^{m.multichoose d - 1} - 1) / (q^{m.multichoose d} - 1)`. -/
theorem uniformOn_univ_nonzeroHomogeneous_mem_zeroLocus {m d : ℕ} {F : Type*}
    [Field F] [Fintype F] (L : Projectivization F (Fin m → F)) :
    (uniformOn (Set.univ :
        Set {f : homogeneousSubmodule (Fin m) F d // f ≠ 0})).real
        {f | L ∈ Projectivization.zeroLocus (fun _ : Unit ↦ f.1.1)} =
      ((Fintype.card F : ℝ) ^ (m.multichoose d - 1) - 1) /
        ((Fintype.card F : ℝ) ^ m.multichoose d - 1) := by
  classical
  set V := homogeneousSubmodule (Fin m) F d
  obtain ⟨i, _⟩ := Function.ne_iff.mp L.rep_ne_zero
  have hmult : 1 ≤ m.multichoose d := one_le_multichoose_of_pos (by have := i.isLt; omega) d
  let φ := homogeneousEvalLinearMap d F L
  have hker : Nat.card φ.toAddMonoidHom.ker = Fintype.card F ^ (m.multichoose d - 1) := by
    have hmul := AddSubgroup.card_ker_mul_card_range φ.toAddMonoidHom
    have hrange : Nat.card φ.toAddMonoidHom.range = Fintype.card F :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv
        (surjective_homogeneousEvalLinearMap d F L))).trans Nat.card_eq_fintype_card
    have htot : Nat.card V = Fintype.card F ^ (m.multichoose d - 1) * Fintype.card F := by
      rw [card_homogeneousSubmodule, Nat.card_fin, Nat.card_eq_fintype_card,
        ← pow_succ, Nat.sub_add_cancel hmult]
    rw [hrange, htot] at hmul; exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul
  let e : {ω : {f : V // f ≠ 0} //
        ω ∈ {f | L ∈ Projectivization.zeroLocus (fun _ : Unit ↦ f.1.1)}} ⊕ Unit ≃
      φ.toAddMonoidHom.ker :=
    { toFun := Sum.elim
        (fun f ↦ ⟨f.1.1, (Projectivization.mem_zeroLocus_iff_eval_rep
          (fun _ ↦ (mem_homogeneousSubmodule d f.1.1.1).mp f.1.1.2) L).mp f.2 ()⟩)
        (fun _ ↦ ⟨0, map_zero φ.toAddMonoidHom⟩)
      invFun := fun g ↦ if hg : g.1 = 0 then Sum.inr () else Sum.inl ⟨⟨g.1, hg⟩,
        (Projectivization.mem_zeroLocus_iff_eval_rep
          (fun _ ↦ (mem_homogeneousSubmodule d g.1.1).mp g.1.2) L).mpr fun _ ↦ g.2⟩
      left_inv := by rintro (⟨⟨f, hf⟩, _⟩ | ⟨⟩) <;> simp [*]
      right_inv := fun ⟨g, _⟩ ↦ by by_cases h : g = 0 <;> simp [h] }
  have hsum := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_unique (α := Unit), hker] at hsum
  have hcardNum : Nat.card {ω : {f : V // f ≠ 0} //
      ω ∈ {f | L ∈ Projectivization.zeroLocus (fun _ : Unit ↦ f.1.1)}} =
      Fintype.card F ^ (m.multichoose d - 1) - 1 := by omega
  rw [uniformOn_univ_real, card_nonzeroHomogeneous, hcardNum,
    Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos),
    Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos), Nat.cast_pow, Nat.cast_pow, Nat.cast_one]

/-- On nonzero homogeneous polynomials of degree `d` over a finite field `F`, the uniform
expectation of `projectiveZeroCount` equals its uniform expectation over the projective quotient
space `Projectivization F (MvPolynomial.homogeneousSubmodule (Fin m) F d)`. -/
theorem expectation_projectiveZeroCount_projectivization_eq (m d : ℕ) (F : Type*)
    [Field F] [Finite F] :
    (uniformOn
        (Set.univ : Set (Projectivization F (homogeneousSubmodule (Fin m) F d))))[
        fun (P : Projectivization F (homogeneousSubmodule (Fin m) F d)) ↦
          (projectiveZeroCount d F P.rep : ℝ)] =
      (uniformOn
        (Set.univ : Set {f : homogeneousSubmodule (Fin m) F d // f ≠ 0}))[
        fun (f : {f : homogeneousSubmodule (Fin m) F d // f ≠ 0}) ↦
          (projectiveZeroCount d F f.1 : ℝ)] := by
  classical
  set V := homogeneousSubmodule (Fin m) F d
  cases nonempty_fintype F; cases nonempty_fintype V
  let _ : Finite (Projectivization F V) := Projectivization.finite_of_finite F V
  cases nonempty_fintype (Projectivization F V)
  let e := Projectivization.nonZeroEquivProjectivizationProdUnits F V
  have hL := expectation_natCast_uniformOn_univ
    (fun P : Projectivization F V ↦ projectiveZeroCount d F P.rep)
  have hR := expectation_natCast_uniformOn_univ
    (fun f : {f : V // f ≠ 0} ↦ projectiveZeroCount d F f.1)
  change _ = _ at hL hR; rw [hL, hR]
  have hsum : ∑ f : {f : V // f ≠ 0}, (projectiveZeroCount d F f.1 : ℝ) =
      (Fintype.card Fˣ : ℝ) *
        ∑ P : Projectivization F V, (projectiveZeroCount d F P.rep : ℝ) := by
    have h1 (f : {f : V // f ≠ 0}) :
        projectiveZeroCount d F f.1 = projectiveZeroCount d F (e f).1.rep :=
      (projectiveZeroCount_mk_rep f.1 f.2).symm
    simp_rw [h1]
    rw [Fintype.sum_equiv e _ (fun p ↦ (projectiveZeroCount d F p.1.rep : ℝ))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card {f : V // f ≠ 0} : ℝ) =
      (Fintype.card Fˣ : ℝ) * (Fintype.card (Projectivization F V) : ℝ) := by
    have h := Fintype.card_congr e; rw [Fintype.card_prod, mul_comm] at h; exact_mod_cast h
  rw [hsum, hcard, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

/-! ### 3. Exact projective expected-value formulas -/

/-- Exact projective expectation formula for nonzero degree-`d` homogeneous polynomials in
`1 ≤ m` variables over a finite field `F` of order `q = Fintype.card F`:
`E = (q^m - 1) * (q^{m.multichoose d - 1} - 1) / ((q - 1) * (q^{m.multichoose d} - 1))`. -/
theorem expectation_projectiveZeroCount_nonzeroHomogeneous {m d : ℕ} {F : Type*}
    [Field F] [Fintype F] (hm : 1 ≤ m) :
    (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin m) F d // f ≠ 0}))[
        fun (f : {f : homogeneousSubmodule (Fin m) F d // f ≠ 0}) ↦
          (projectiveZeroCount d F f.1 : ℝ)] =
      ((Fintype.card F : ℝ) ^ m - 1) * ((Fintype.card F : ℝ) ^ (m.multichoose d - 1) - 1) /
        (((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ m.multichoose d - 1)) := by
  classical
  let _ : Finite (Projectivization F (Fin m → F)) := Projectivization.finite_of_finite F _
  cases nonempty_fintype (Projectivization F (Fin m → F))
  have hm_pos : 1 ≤ m.multichoose d := one_le_multichoose_of_pos hm d
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq.ne'
  have hqD : (Fintype.card F : ℝ) ^ m.multichoose d - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ hq (Nat.pos_iff_ne_zero.mp hm_pos)).ne'
  simp_rw [projectiveZeroCount_def]
  rw [expectation_card_fiber_uniformOn_univ]
  simp_rw [uniformOn_univ_nonzeroHomogeneous_mem_zeroLocus, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_eq_fintype_card (α := Projectivization F (Fin m → F))]
  refine eq_div_of_mul_eq (mul_ne_zero hq1 hqD) ?_
  rw [show (Nat.card (Projectivization F (Fin m → F)) : ℝ) *
      (((Fintype.card F : ℝ) ^ (m.multichoose d - 1) - 1) /
        ((Fintype.card F : ℝ) ^ m.multichoose d - 1)) *
      (((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ m.multichoose d - 1)) =
    ((Nat.card (Projectivization F (Fin m → F)) : ℝ) * ((Fintype.card F : ℝ) - 1)) *
      ((((Fintype.card F : ℝ) ^ (m.multichoose d - 1) - 1) /
        ((Fintype.card F : ℝ) ^ m.multichoose d - 1)) *
        ((Fintype.card F : ℝ) ^ m.multichoose d - 1)) by ring,
    ← card_projectivization_fin_cast F m, div_mul_cancel₀ _ hqD]

/-- Projective expectation formula for nonzero degree-`d` homogeneous polynomials in `n + 1`
variables (`ℙ^n`) over a finite field `F`. -/
theorem expectation_projectiveZeroCount_nonzeroHomogeneous_succ {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    (uniformOn
        (Set.univ : Set {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}))[
        fun (f : {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}) ↦
          (projectiveZeroCount d F f.1 : ℝ)] =
      ((Fintype.card F : ℝ) ^ (n + 1) - 1) *
        ((Fintype.card F : ℝ) ^ ((n + d).choose d - 1) - 1) /
        (((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ (n + d).choose d - 1)) := by
  rw [expectation_projectiveZeroCount_nonzeroHomogeneous (Nat.succ_pos n)]
  rw [show (n + 1).multichoose d = (n + d).choose d by rw [Nat.multichoose_eq]; simp]

/-- Projective expectation formula over
`Projectivization F (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d)`. -/
theorem expectation_projectiveZeroCount_projectivization_succ {n d : ℕ} {F : Type*}
    [Field F] [Fintype F] :
    (uniformOn
        (Set.univ : Set (Projectivization F (homogeneousSubmodule (Fin (n + 1)) F d))))[
        fun (P : Projectivization F (homogeneousSubmodule (Fin (n + 1)) F d)) ↦
          (projectiveZeroCount d F P.rep : ℝ)] =
      ((Fintype.card F : ℝ) ^ (n + 1) - 1) *
        ((Fintype.card F : ℝ) ^ ((n + d).choose d - 1) - 1) /
        (((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) ^ (n + d).choose d - 1)) := by
  rw [expectation_projectiveZeroCount_projectivization_eq,
    expectation_projectiveZeroCount_nonzeroHomogeneous_succ]

/-- Degree-zero specialization: nonzero degree-`0` homogeneous polynomials have `0` expected
projective zeros. -/
theorem expectation_projectiveZeroCount_nonzeroHomogeneous_deg_zero {m : ℕ} {F : Type*}
    [Field F] [Finite F] :
    (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin m) F 0 // f ≠ 0}))[
        fun (f : {f : homogeneousSubmodule (Fin m) F 0 // f ≠ 0}) ↦
          (projectiveZeroCount 0 F f.1 : ℝ)] = 0 := by
  classical
  set S := {f : homogeneousSubmodule (Fin m) F 0 // f ≠ 0}
  cases nonempty_fintype S
  have hE := expectation_natCast_uniformOn_univ (fun f : S ↦ projectiveZeroCount 0 F f.1)
  change _ = _ at hE
  rw [hE, Finset.sum_eq_zero (fun f _ ↦ by
    rw [projectiveZeroCount_deg_zero_of_ne_zero f.2, Nat.cast_zero]), zero_div]

/-- Compiling separation witness for `1` vs. `n + 1` variables in projective zero counts: for
`1` variable (`Fin 1`, `ℙ^0`), `d = 1`, and `F = ZMod 2`, the projective expectation of nonzero
degree-`1` homogeneous polynomials equals `0`, whereas the `(n + 1)`-variable formula at `n = 1`
evaluates to `1`. -/
theorem expectation_projectiveZeroCount_fin_one_ne_succ_formula :
    (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin 1) (ZMod 2) 1 // f ≠ 0}))[
        fun (f : {f : homogeneousSubmodule (Fin 1) (ZMod 2) 1 // f ≠ 0}) ↦
          (projectiveZeroCount 1 (ZMod 2) f.1 : ℝ)] ≠
      ((Fintype.card (ZMod 2) : ℝ) ^ (1 + 1) - 1) *
        ((Fintype.card (ZMod 2) : ℝ) ^ ((1 + 1).choose 1 - 1) - 1) /
        (((Fintype.card (ZMod 2) : ℝ) - 1) *
          ((Fintype.card (ZMod 2) : ℝ) ^ (1 + 1).choose 1 - 1)) := by
  rw [expectation_projectiveZeroCount_nonzeroHomogeneous (m := 1) (d := 1) le_rfl, ZMod.card 2]
  norm_num

/-! ### 4. Asymptotic behavior and joint non-vacuity witness -/

private lemma add_one_le_choose_add {n d : ℕ} (hn : 1 ≤ n) : d + 1 ≤ (n + d).choose d := by
  have h1 : (1 + d).choose d = d + 1 := by rw [add_comm, Nat.choose_succ_self_right]
  exact h1 ▸ Nat.choose_le_choose d (by omega)

/-- For a fixed finite field `F` of order `q = Fintype.card F` and `1 ≤ n`, as `d → ∞` the
uniform expectation of `projectiveZeroCount d F f.1` on nonzero elements of
`MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d` converges to
`(q ^ (n + 1) - 1) / (q * (q - 1))`. -/
theorem tendsto_expectation_projectiveZeroCount_nonzeroHomogeneous_succ
    {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn
            (Set.univ : Set {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}))[
            fun (f : {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}) ↦
              (projectiveZeroCount d F f.1 : ℝ)])
      Filter.atTop
      (nhds (((Fintype.card F : ℝ) ^ (n + 1) - 1) /
        ((Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)))) := by
  simp_rw [expectation_projectiveZeroCount_nonzeroHomogeneous_succ]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 1 < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hD : Filter.Tendsto (fun d : ℕ ↦ (n + d).choose d) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun d hd ↦
      (by omega : N ≤ d + 1).trans (add_one_le_choose_add hn)⟩
  have hpow : Filter.Tendsto (fun d : ℕ ↦ (q⁻¹) ^ (n + d).choose d) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).comp hD
  have hfrac : Filter.Tendsto (fun d : ℕ ↦ (q⁻¹ - (q⁻¹) ^ (n + d).choose d) /
      (1 - (q⁻¹) ^ (n + d).choose d)) Filter.atTop (nhds q⁻¹) := by
    have h1 := ((tendsto_const_nhds (x := q⁻¹)).sub hpow).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow) (by norm_num)
    simpa [Pi.div_def, sub_zero, div_one] using h1
  have hlim : ((q ^ (n + 1) - 1) / (q - 1)) * q⁻¹ = (q ^ (n + 1) - 1) / (q * (q - 1)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  refine (hlim ▸ tendsto_const_nhds.mul hfrac).congr fun d ↦ ?_
  have hD1 : 1 ≤ (n + d).choose d := (Nat.succ_pos d).trans_le (add_one_le_choose_add hn)
  have hsub : q ^ ((n + d).choose d) = q ^ ((n + d).choose d - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hD1]
  simp only [inv_pow]; field_simp [hq0.ne']; rw [hsub]; ring

/-- For a fixed finite field `F` of order `q = Fintype.card F` and `1 ≤ n`, the uniform
expectation of `projectiveZeroCount d F f.1` on nonzero elements of
`MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d` divided by `q ^ (n - 1)` converges as
`d → ∞` to `(q ^ (n + 1) - 1) / (q ^ n * (q - 1))`. -/
theorem tendsto_expectation_projectiveZeroCount_div_pow
    {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] :
    Filter.Tendsto
      (fun d : ℕ ↦
        (uniformOn
            (Set.univ : Set {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}))[
            fun (f : {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}) ↦
              (projectiveZeroCount d F f.1 : ℝ)] /
          (Fintype.card F : ℝ) ^ (n - 1))
      Filter.atTop
      (nhds (((Fintype.card F : ℝ) ^ (n + 1) - 1) /
        ((Fintype.card F : ℝ) ^ n * ((Fintype.card F : ℝ) - 1)))) := by
  have h := (tendsto_expectation_projectiveZeroCount_nonzeroHomogeneous_succ hn F).div_const
    ((Fintype.card F : ℝ) ^ (n - 1))
  have hpow : (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (n - 1) =
      (Fintype.card F : ℝ) ^ n * ((Fintype.card F : ℝ) - 1) := by
    rw [mul_right_comm, ← pow_succ', Nat.sub_add_cancel hn]
  rwa [div_div, hpow] at h

/-- Contrast between the fixed-field `d → ∞` and large-field `q → ∞` regimes: for any fixed
finite field `F` of order `q = Fintype.card F` and `1 ≤ n`, the normalized projective expectation
does not converge to `1` as `d → ∞`, because its limit `(q ^ (n + 1) - 1) / (q ^ n * (q - 1))` is
strictly greater than `1` (whereas convergence to `1` holds as `q → ∞` in
`tendsto_expectation_projectiveZeroCount_div_pow_field`). -/
theorem not_tendsto_expectation_projectiveZeroCount_div_pow_one
    {n : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] [Fintype F] :
    ¬ Filter.Tendsto
        (fun d : ℕ ↦
          (uniformOn
              (Set.univ : Set {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}))[
              fun (f : {f : homogeneousSubmodule (Fin (n + 1)) F d // f ≠ 0}) ↦
                (projectiveZeroCount d F f.1 : ℝ)] /
            (Fintype.card F : ℝ) ^ (n - 1))
        Filter.atTop (nhds (1 : ℝ)) := by
  intro h1
  have hlim := tendsto_nhds_unique (tendsto_expectation_projectiveZeroCount_div_pow hn F) h1
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ (zero_lt_one.trans hq).ne')
    (sub_ne_zero.mpr hq.ne'))] at hlim
  have hsucc : (Fintype.card F : ℝ) ^ (n + 1) = (Fintype.card F : ℝ) ^ n * Fintype.card F :=
    pow_succ _ _
  have hgt : (1 : ℝ) < (Fintype.card F : ℝ) ^ n := one_lt_pow₀ hq (Nat.pos_iff_ne_zero.mp hn)
  linarith

/-- For `1 ≤ n` and `1 ≤ d`, the projective expectation formula
`((q ^ (n + 1) - 1) * (q ^ ((n + d).choose d - 1) - 1)) / ((q - 1) * (q ^ (n + d).choose d - 1))`
divided by `q ^ (n - 1)` converges to `1` as `q : ℕ` tends to `∞`. -/
theorem tendsto_projectiveExpectation_div_pow_atTop {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun q : ℕ ↦
        (((q : ℝ) ^ (n + 1) - 1) * ((q : ℝ) ^ ((n + d).choose d - 1) - 1) /
          (((q : ℝ) - 1) * ((q : ℝ) ^ ((n + d).choose d) - 1))) / (q : ℝ) ^ (n - 1))
      Filter.atTop (nhds (1 : ℝ)) := by
  set D := (n + d).choose d
  have hD2 : 2 ≤ D := (by omega : 2 ≤ d + 1).trans (add_one_le_choose_add hn)
  have hinv : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsub (k : ℕ) (hk : k ≠ 0) :
      Filter.Tendsto (fun q : ℕ ↦ (1 : ℝ) - (q : ℝ)⁻¹ ^ k) Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) := by
      simpa [zero_pow hk] using hinv.pow k
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
  have hprod :
      Filter.Tendsto (fun q : ℕ ↦ ((1 - (q : ℝ)⁻¹ ^ (n + 1)) / (1 - (q : ℝ)⁻¹)) *
        ((1 - (q : ℝ)⁻¹ ^ (D - 1)) / (1 - (q : ℝ)⁻¹ ^ D))) Filter.atTop (nhds 1) := by
    have hf1 := (hsub (n + 1) (Nat.succ_ne_zero n)).div (by simpa using hsub 1 one_ne_zero)
      (by norm_num)
    have hf2 := (hsub (D - 1) (by omega)).div (hsub D (by omega)) (by norm_num)
    simpa [Pi.mul_def, Pi.div_def, div_one, mul_one] using hf1.mul hf2
  refine hprod.congr' (Filter.eventually_atTop.mpr ⟨2, fun q hq2 ↦ ?_⟩)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hqn : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hD_eq : (q : ℝ) ^ D = (q : ℝ) ^ (D - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hqn1 : (q : ℝ) ^ (n + 1) = (q : ℝ) ^ n * (q : ℝ) := pow_succ _ _
  dsimp only; simp only [inv_pow]; field_simp [hq0]; rw [hqn1, hD_eq, hqn]; ring

/-- Along any family of finite fields `F i` with `Fintype.card (F i) → ∞`, for fixed `1 ≤ n` and
`1 ≤ d`, the uniform expectation of `projectiveZeroCount d (F i) f.1` on nonzero elements of
`MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (F i) d` divided by
`(Fintype.card (F i) : ℝ) ^ (n - 1)` converges to `1`. -/
theorem tendsto_expectation_projectiveZeroCount_div_pow_field {ι : Type*}
    {l : Filter ι} {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hcard : Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop)
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    Filter.Tendsto (fun i ↦
      (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin (n + 1)) (F i) d //
          f ≠ 0}))[fun (f : {f : homogeneousSubmodule (Fin (n + 1)) (F i) d //
          f ≠ 0}) ↦ (projectiveZeroCount d (F i) f.1 : ℝ)] /
        (Fintype.card (F i) : ℝ) ^ (n - 1)) l (nhds (1 : ℝ)) := by
  simp_rw [expectation_projectiveZeroCount_nonzeroHomogeneous_succ]
  exact (tendsto_projectiveExpectation_div_pow_atTop hn hd).comp hcard

/-- Joint intended-domain non-vacuity witness for `n = 2` (`Fin 3` variables, `ℙ^2`) and degree
`d = 2` over `GaloisField 2 2` (order `4`) and `ZMod 3` (order `3`), giving `341 / 65` and
`121 / 28`. -/
theorem expectation_projectiveZeroCount_witness_galoisField :
    (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin 3)
        (GaloisField 2 2) 2 // f ≠ 0}))[fun (f : {f : homogeneousSubmodule
        (Fin 3) (GaloisField 2 2) 2 // f ≠ 0}) ↦
        (projectiveZeroCount 2 (GaloisField 2 2) f.1 : ℝ)] = (341 / 65 : ℝ) ∧
      (uniformOn (Set.univ : Set {f : homogeneousSubmodule (Fin 3)
        (ZMod 3) 2 // f ≠ 0}))[fun (f : {f : homogeneousSubmodule (Fin 3)
        (ZMod 3) 2 // f ≠ 0}) ↦
        (projectiveZeroCount 2 (ZMod 3) f.1 : ℝ)] = (121 / 28 : ℝ) := by
  have hch : (2 + 2).choose 2 = 6 := by decide
  constructor
  · let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
    rw [expectation_projectiveZeroCount_nonzeroHomogeneous_succ, hcard, hch]; norm_num
  · rw [expectation_projectiveZeroCount_nonzeroHomogeneous_succ, ZMod.card 3, hch]; norm_num

/-! ### 5. Total-degree vs. partial-degree dimension ratio remark (line 542) -/

/-- Dimension of `MvPolynomial.restrictDegree σ F d` over a field `F` in finitely many variables. -/
theorem finrank_restrictDegree (σ F : Type*) [Finite σ] [Field F] (d : ℕ) :
    Module.finrank F (restrictDegree σ F d) = (d + 1) ^ Nat.card σ := by
  cases nonempty_fintype σ
  classical
  rw [(restrictDegreeLinearEquiv σ F d).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Module.finrank_self, smul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]

/-- For `1 ≤ d`, `(d + n).choose d / (d + 1) ^ n → 0` as `n → ∞`. -/
theorem tendsto_choose_add_div_pow_zero {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ ((d + n).choose d : ℝ) / ((d + 1 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
  have hr : (1 : ℝ) < (d : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hd
  have hupper : Filter.Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ d) * ((n : ℝ) ^ d / ((d + 1 : ℝ) ^ n)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_const_div_const_pow_of_one_lt d hr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.eventually_atTop.mpr ⟨d, fun n hn ↦ ?_⟩)
  have hle : ((d + n).choose d : ℝ) ≤ (2 : ℝ) ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]
    exact_mod_cast (Nat.choose_le_pow (d + n) d).trans (Nat.pow_le_pow_left (by omega) d)
  calc ((d + n).choose d : ℝ) / (d + 1 : ℝ) ^ n
      ≤ ((2 : ℝ) ^ d * (n : ℝ) ^ d) / (d + 1 : ℝ) ^ n := by gcongr
    _ = (2 : ℝ) ^ d * ((n : ℝ) ^ d / (d + 1 : ℝ) ^ n) := by ring

/-- For `1 ≤ d`, the shifted binomial ratio `(n + d - 1).choose d / (d + 1) ^ n` also converges
to `0` as `n → ∞`. -/
theorem tendsto_choose_sub_one_div_pow_zero {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + d - 1).choose d : ℝ) / ((d + 1 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_choose_add_div_pow_zero hd) (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun n ↦ by
      have : ((n + d - 1).choose d : ℝ) ≤ ((d + n).choose d : ℝ) := by
        exact_mod_cast Nat.choose_le_choose d (by omega)
      gcongr)

/-- For `1 ≤ d`, the ratio of `F`-vector-space dimensions of
`MvPolynomial.restrictTotalDegree (Fin n) F d` to `MvPolynomial.restrictDegree (Fin n) F d`
converges to `0` as `n → ∞`. -/
theorem tendsto_finrank_restrictTotalDegree_div_restrictDegree (F : Type*) [Field F]
    {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ (Module.finrank F (restrictTotalDegree (Fin n) F d) : ℝ) /
      (Module.finrank F (restrictDegree (Fin n) F d) : ℝ)) Filter.atTop (nhds 0) := by
  refine (tendsto_choose_add_div_pow_zero hd).congr fun n ↦ ?_
  rw [TauCeti.finrank_restrictTotalDegree (Fin n) F d, finrank_restrictDegree (Fin n) F d,
    Fintype.card_fin, Nat.card_fin, ← Nat.choose_symm_add, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]

/-- For `1 ≤ d` over a finite field `F`, the ratio of log-cardinalities
`log |restrictTotalDegree (Fin n) F d| / log |restrictDegree (Fin n) F d|` converges to `0` as
`n → ∞`. -/
theorem tendsto_log_card_restrictTotalDegree_div_restrictDegree (F : Type*)
    [Field F] [Finite F] {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Nat.card (restrictTotalDegree (Fin n) F d) : ℝ) /
      Real.log (Nat.card (restrictDegree (Fin n) F d) : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Real.log (Nat.card F : ℝ) ≠ 0 :=
    (Real.log_pos (Nat.one_lt_cast.mpr Finite.one_lt_card)).ne'
  refine (tendsto_choose_add_div_pow_zero hd).congr fun n ↦ ?_
  rw [card_restrictTotalDegree, card_restrictDegree, Nat.card_fin, ← Nat.choose_symm_add,
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, mul_div_mul_right _ _ hlog]

private lemma le_choose_add {d n : ℕ} (hd : 1 ≤ d) : n ≤ (d + n).choose d := by
  induction d, hd using Nat.le_induction with
  | base => simp [Nat.add_comm]
  | succ k _ ih => rw [Nat.add_right_comm, Nat.choose_succ_succ]; omega

/-- For `1 ≤ d` over a finite field `F`, the ratio of sample-space cardinalities
`Nat.card (restrictTotalDegree (Fin n) F d) / Nat.card (restrictDegree (Fin n) F d)` converges
to `0` as `n → ∞`. -/
theorem tendsto_card_restrictTotalDegree_div_restrictDegree (F : Type*)
    [Field F] [Finite F] {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.card (restrictTotalDegree (Fin n) F d) : ℝ) /
      (Nat.card (restrictDegree (Fin n) F d) : ℝ)) Filter.atTop (nhds 0) := by
  have hq : (1 : ℝ) < Nat.card F := Nat.one_lt_cast.mpr Finite.one_lt_card
  have hq0 : 0 < (Nat.card F : ℝ) := zero_lt_one.trans hq
  have hpowinv : Filter.Tendsto (fun n : ℕ ↦ ((Nat.card F : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((d + n).choose d : ℝ) / ((d + 1 : ℝ) ^ n) ≤ 1 / 2 :=
    (tendsto_choose_add_div_pow_zero hd).eventually (Iic_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpowinv
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hev] with n hn
  have hle2 : 2 * (d + n).choose d ≤ (d + 1) ^ n := by
    have h1 : ((d + n).choose d : ℝ) ≤ (1 / 2 : ℝ) * (d + 1 : ℝ) ^ n :=
      (div_le_iff₀ (by positivity)).mp hn
    exact_mod_cast (by linarith : (2 * ((d + n).choose d : ℝ)) ≤ (d + 1 : ℝ) ^ n)
  have hsum_le : (d + n).choose d + n ≤ (d + 1) ^ n :=
    (Nat.add_le_add_left (le_choose_add hd) _).trans (by omega)
  rw [card_restrictTotalDegree, card_restrictDegree, Nat.card_fin, ← Nat.choose_symm_add,
    Nat.cast_pow, Nat.cast_pow]
  have hpow_le : (Nat.card F : ℝ) ^ (d + n).choose d * (Nat.card F : ℝ) ^ n ≤
      (Nat.card F : ℝ) ^ ((d + 1) ^ n) := by rw [← pow_add]; exact pow_le_pow_right₀ hq.le hsum_le
  calc (Nat.card F : ℝ) ^ (d + n).choose d / (Nat.card F : ℝ) ^ (d + 1) ^ n
      ≤ (Nat.card F : ℝ) ^ (d + n).choose d /
          ((Nat.card F : ℝ) ^ (d + n).choose d * (Nat.card F : ℝ) ^ n) := by gcongr
    _ = ((Nat.card F : ℝ)⁻¹) ^ n := by
        rw [inv_pow, div_mul_eq_div_div, div_self (pow_ne_zero _ hq0.ne'), one_div]

/-- Compiling counterexample at `d = 0`: for every field `F`, the dimension ratio of
`MvPolynomial.restrictTotalDegree (Fin n) F 0` to `MvPolynomial.restrictDegree (Fin n) F 0` is
identically `1` and does not converge to `0` as `n → ∞`. -/
theorem not_tendsto_finrank_restrictTotalDegree_div_restrictDegree_zero (F : Type*) [Field F] :
    ¬ Filter.Tendsto (fun n : ℕ ↦ (Module.finrank F (restrictTotalDegree (Fin n) F 0) : ℝ) /
        (Module.finrank F (restrictDegree (Fin n) F 0) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 (n : ℕ) :
      (Module.finrank F (restrictTotalDegree (Fin n) F 0) : ℝ) /
        (Module.finrank F (restrictDegree (Fin n) F 0) : ℝ) = 1 := by
    rw [TauCeti.finrank_restrictTotalDegree, finrank_restrictDegree]
    simp
  simp_rw [h1]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- Compiling counterexample against the `(n + d - 1).choose d` dimension formula: for `n = 1`,
`d = 1`, and any field `F`, `Module.finrank F (restrictTotalDegree (Fin 1) F 1) = 2 ≠ 1 =
(1 + 1 - 1).choose 1`. -/
theorem finrank_restrictTotalDegree_ne_choose_sub_one (F : Type*) [Field F] :
    Module.finrank F (restrictTotalDegree (Fin 1) F 1) ≠ (1 + 1 - 1).choose 1 := by
  rw [TauCeti.finrank_restrictTotalDegree]
  simp

end Papers.arxiv_2308_14580
