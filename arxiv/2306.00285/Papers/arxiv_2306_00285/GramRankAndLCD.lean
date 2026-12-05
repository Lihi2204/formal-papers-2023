module

/-
Source paper attribution (adapted work):
- Authors: Maouche Youcef
- Title: Linear codes with arbitrary dimensional hull and pure LCD code
- Source: arXiv:2306.00285 (v1), https://arxiv.org/abs/2306.00285v1
- Copyright: Copyright © 2023 Maouche Youcef. Retained under the license below.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "as-is" without representations or warranties of any kind
  (see Section 5 of the CC BY 4.0 legalcode).
- Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
  mathematical content of the source preprint.
- Non-endorsement notice: Adaptation does not imply endorsement by the original author(s) or
  attribution parties.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_00285.MatrixMinors
public import Papers.arxiv_2306_00285.Preliminaries

/-!
# Massey's LCD Criterion, Gram-Matrix Rank Formulas, and Monomial LCD Equivalence

Formalization of Section 2 (*Preliminaries*, lines 150–212) of Maouche Youcef's paper
*Linear codes with arbitrary dimensional hull and pure LCD code* (`arXiv:2306.00285v1`) on
canonical `TauCeti.LinearCode F n` and `Matrix` carriers under standard Lean axioms, building
on `Papers.arxiv_2306_00285.MatrixMinors` and `Papers.arxiv_2306_00285.Preliminaries`.

## Source correspondence (`main.tex`, Section 2)

* Theorem 2.3 (`\label{th23}`, lines 150–152): `isLCD_iff_isUnit_mul_transpose`,
  `isLCD_iff_det_mul_transpose_ne_zero`, `isLCD_iff_det_mul_transpose_ne_zero_of_card_eq`,
  `isLCD_iff_isUnit_parityCheck_mul_transpose`,
  `isLCD_iff_det_parityCheck_mul_transpose_ne_zero`, `massey_isLCD_tfae`.
* Proposition 2.4 (`\label{guenda}`, lines 156–175):
  `rank_mul_transpose_eq_of_isGeneratorMatrix`,
  `rank_mul_transpose_eq_of_isGeneratorMatrix_of_card_eq`,
  `rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix`,
  `rank_mul_transpose_eq_of_isParityCheckMatrix`,
  `rank_mul_transpose_eq_of_isParityCheckMatrix_of_card_eq`,
  `rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix`,
  `hullDim_eq_finrank_sub_rank_mul_transpose_of_isGeneratorMatrix`,
  `hullDim_eq_card_sub_rank_mul_transpose_of_isGeneratorMatrix`,
  `rank_mul_transpose_eq_of_isGeneratorMatrix_eq`,
  `rank_mul_transpose_eq_of_isParityCheckMatrix_eq`,
  `proposition24_gram_rank_formulas`.
* Theorem 2.5 (`\label{carlthe}`, lines 180–182):
  `mul_diagonal_mul_transpose_eq_add_diagonal_of_submatrix_eq_one`,
  `exists_systematic_isGeneratorMatrix`, `exists_unitDiagScale_isLCD`,
  `exists_isMonomialEquivalent_isLCD`.
* Non-vacuity witnesses over `ZMod 5`: `isMonomialMatrix_witness_zmod_five`,
  `lemma26_witness_zmod_five`, `lemma27_witness_zmod_five`, `preliminaries_nonvacuity_witness`.

## Formalization Notes

* Proposition 2.4 (`\label{guenda}`, line 157): `$rank(GG)$` is a notation typo for
  `$\mathrm{rank}(G G^T)$`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00285

open scoped Matrix

/-! ### 3. Massey's Criterion for LCD Codes (Theorem 2.3) -/

private theorem linearIndependent_row_of_isGeneratorMatrix_of_card_eq
    {F n κ : Type*} [Field F] [Fintype κ]
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hk : Fintype.card κ = Module.finrank F C) :
    LinearIndependent F G.row := by
  classical
  have hspan : Submodule.span F (Set.range G.row) = C := by
    rw [← Matrix.generatedBy_eq_span_rows, ← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (hk.trans (congrArg (fun S : Submodule F (n → F) ↦ Module.finrank F S) hspan).symm)

section MasseysCriterion

variable {F n κ μ : Type*} [Field F] [Fintype n] [Fintype κ] [DecidableEq κ]

/-- **Theorem 2.3 (Massey's Criterion, unit form)** (`\label{th23}`, lines 150–152). -/
theorem isLCD_iff_isUnit_mul_transpose {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.IsLCD ↔ IsUnit (G * Gᵀ) :=
  TauCeti.LinearCode.isLCD_iff_isUnit_mul_transpose hG hli

/-- **Theorem 2.3 (Massey's Criterion, determinant form)** (`\label{th23}`, lines 150–152). -/
theorem isLCD_iff_det_mul_transpose_ne_zero {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.IsLCD ↔ (G * Gᵀ).det ≠ 0 :=
  TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero hG hli

/-- **Theorem 2.3 (Massey's Criterion, `k × n` generator matrix form)** (`\label{th23}`,
lines 150–152): derives row independence from `Fintype.card κ = Module.finrank F C`. -/
theorem isLCD_iff_det_mul_transpose_ne_zero_of_card_eq
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hk : Fintype.card κ = Module.finrank F C) :
    C.IsLCD ↔ (G * Gᵀ).det ≠ 0 :=
  isLCD_iff_det_mul_transpose_ne_zero hG
    (linearIndependent_row_of_isGeneratorMatrix_of_card_eq hG hk)

/-- **Massey's Criterion for parity-check matrices (unit form)**: `C.IsLCD ↔ IsUnit (H * Hᵀ)`. -/
theorem isLCD_iff_isUnit_parityCheck_mul_transpose [Fintype μ] [DecidableEq μ]
    {C : TauCeti.LinearCode F n} {H : Matrix μ n F}
    (hH : C.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row) :
    C.IsLCD ↔ IsUnit (H * Hᵀ) := by
  rw [← Submodule.isLCD_euclideanDual_iff]
  exact TauCeti.LinearCode.isLCD_iff_isUnit_mul_transpose
    (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH) hliH

/-- **Massey's Criterion for parity-check matrices (determinant form)**:
`C.IsLCD ↔ (H * Hᵀ).det ≠ 0`. -/
theorem isLCD_iff_det_parityCheck_mul_transpose_ne_zero [Fintype μ] [DecidableEq μ]
    {C : TauCeti.LinearCode F n} {H : Matrix μ n F}
    (hH : C.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row) :
    C.IsLCD ↔ (H * Hᵀ).det ≠ 0 := by
  rw [← Submodule.isLCD_euclideanDual_iff]
  exact TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero
    (TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH) hliH

/-- **Theorem 2.3 (Massey's Criterion, `List.TFAE` synthesis)** (`\label{th23}`, lines 150–152). -/
theorem massey_isLCD_tfae [Fintype μ] [DecidableEq μ]
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F} {H : Matrix μ n F}
    (hG : C.IsGeneratorMatrix G) (hliG : LinearIndependent F G.row)
    (hH : C.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row) :
    List.TFAE [C.IsLCD, C.euclideanDual.IsLCD,
      IsUnit (G * Gᵀ), (G * Gᵀ).det ≠ 0, IsUnit (H * Hᵀ), (H * Hᵀ).det ≠ 0] := by
  tfae_have 1 ↔ 2 := Submodule.isLCD_euclideanDual_iff.symm
  tfae_have 1 ↔ 3 := isLCD_iff_isUnit_mul_transpose hG hliG
  tfae_have 1 ↔ 4 := isLCD_iff_det_mul_transpose_ne_zero hG hliG
  tfae_have 1 ↔ 5 := isLCD_iff_isUnit_parityCheck_mul_transpose hH hliH
  tfae_have 1 ↔ 6 := isLCD_iff_det_parityCheck_mul_transpose_ne_zero hH hliH
  tfae_finish

end MasseysCriterion

/-! ### 4. Guenda–Jitman–Gulliver Gram-Matrix Rank Formulas (Proposition 2.4) -/

section GramRankFormulas

variable {F n κ μ : Type*} [Field F] [Fintype n] [Fintype κ]

/-- **Proposition 2.4 (Generator Gram-matrix rank formula)** (`\label{guenda}`, line 160). -/
theorem rank_mul_transpose_eq_of_isGeneratorMatrix
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank = Module.finrank F C - C.hullDim :=
  TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix hG hli

/-- **Proposition 2.4 (Generator Gram-matrix rank formula, `k × n` form)** (`\label{guenda}`,
line 160): derives row independence from `Fintype.card κ = Module.finrank F C`. -/
theorem rank_mul_transpose_eq_of_isGeneratorMatrix_of_card_eq
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hk : Fintype.card κ = Module.finrank F C) :
    (G * Gᵀ).rank = Module.finrank F C - C.hullDim :=
  rank_mul_transpose_eq_of_isGeneratorMatrix hG
    (linearIndependent_row_of_isGeneratorMatrix_of_card_eq hG hk)

/-- **Proposition 2.4 (Generator Gram rank, dual hull form)** (`\label{guenda}`, line 160). -/
theorem rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    (G * Gᵀ).rank = Module.finrank F C - C.euclideanDual.hullDim :=
  TauCeti.LinearCode.rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix hG hli

/-- **Proposition 2.4 (Parity-check Gram-matrix rank formula)** (`\label{guenda}`, line 158). -/
theorem rank_mul_transpose_eq_of_isParityCheckMatrix [Fintype μ]
    {C : TauCeti.LinearCode F n} {H : Matrix μ n F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    (H * Hᵀ).rank = Fintype.card n - Module.finrank F C - C.hullDim :=
  TauCeti.LinearCode.rank_mul_transpose_eq_of_isParityCheckMatrix hH hli

/-- **Proposition 2.4 (Parity-check Gram-matrix rank formula, `(n - k) × n` form)**
(`\label{guenda}`, line 158): derives row independence from
`Fintype.card μ = Fintype.card n - Module.finrank F C`. -/
theorem rank_mul_transpose_eq_of_isParityCheckMatrix_of_card_eq [Fintype μ]
    {C : TauCeti.LinearCode F n} {H : Matrix μ n F}
    (hH : C.IsParityCheckMatrix H) (hm : Fintype.card μ = Fintype.card n - Module.finrank F C) :
    (H * Hᵀ).rank = Fintype.card n - Module.finrank F C - C.hullDim := by
  have hH' : TauCeti.LinearCode.IsGeneratorMatrix C.euclideanDual H :=
    TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual.mp hH
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card n - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C; omega
  exact rank_mul_transpose_eq_of_isParityCheckMatrix hH
    (linearIndependent_row_of_isGeneratorMatrix_of_card_eq hH' (hm.trans hdual_dim.symm))

/-- **Proposition 2.4 (Parity-check Gram rank, dual hull form)** (`\label{guenda}`, line 158). -/
theorem rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix [Fintype μ]
    {C : TauCeti.LinearCode F n} {H : Matrix μ n F}
    (hH : C.IsParityCheckMatrix H) (hli : LinearIndependent F H.row) :
    (H * Hᵀ).rank = Fintype.card n - Module.finrank F C - C.euclideanDual.hullDim :=
  TauCeti.LinearCode.rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix hH hli

/-- **Proposition 2.4 (Hull dimension via generator Gram rank)**
(`\label{guenda}`, lines 160–173). -/
theorem hullDim_eq_finrank_sub_rank_mul_transpose_of_isGeneratorMatrix
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.hullDim = Module.finrank F C - (G * Gᵀ).rank := by
  have h1 := TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix hG hli
  have h2 := C.hullDim_le_finrank
  omega

/-- **Proposition 2.4 (Hull dimension via row count and Gram rank)** (`\label{guenda}`,
lines 160–173). -/
theorem hullDim_eq_card_sub_rank_mul_transpose_of_isGeneratorMatrix
    {C : TauCeti.LinearCode F n} {G : Matrix κ n F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    C.hullDim = Fintype.card κ - (G * Gᵀ).rank := by
  rw [TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli,
    hullDim_eq_finrank_sub_rank_mul_transpose_of_isGeneratorMatrix hG hli]

/-- **Proposition 2.4 (Generator Gram-rank invariance)** (`\label{guenda}`, line 157). -/
theorem rank_mul_transpose_eq_of_isGeneratorMatrix_eq [Fintype μ]
    {C : TauCeti.LinearCode F n} {G₁ : Matrix κ n F} {G₂ : Matrix μ n F}
    (hG₁ : C.IsGeneratorMatrix G₁) (hli₁ : LinearIndependent F G₁.row)
    (hG₂ : C.IsGeneratorMatrix G₂) (hli₂ : LinearIndependent F G₂.row) :
    (G₁ * G₁ᵀ).rank = (G₂ * G₂ᵀ).rank :=
  TauCeti.LinearCode.rank_mul_transpose_eq_of_isGeneratorMatrix_eq hG₁ hli₁ hG₂ hli₂

/-- **Proposition 2.4 (Parity-check Gram-rank invariance)** (`\label{guenda}`, line 157). -/
theorem rank_mul_transpose_eq_of_isParityCheckMatrix_eq [Fintype μ]
    {C : TauCeti.LinearCode F n} {H₁ : Matrix κ n F} {H₂ : Matrix μ n F}
    (hH₁ : C.IsParityCheckMatrix H₁) (hli₁ : LinearIndependent F H₁.row)
    (hH₂ : C.IsParityCheckMatrix H₂) (hli₂ : LinearIndependent F H₂.row) :
    (H₁ * H₁ᵀ).rank = (H₂ * H₂ᵀ).rank :=
  TauCeti.LinearCode.rank_mul_transpose_eq_of_isParityCheckMatrix_eq hH₁ hli₁ hH₂ hli₂

/-- **Proposition 2.4 (Combined Guenda–Jitman–Gulliver Gram-matrix rank formulas and
invariance)** (`\label{guenda}`, lines 156–161 of `arXiv:2306.00285v1`): `(H * Hᵀ).rank` and
`(G * Gᵀ).rank` are independent of the choice of full-row-rank parity-check matrix `H` and
generator matrix `G`, and satisfy
`(H * Hᵀ).rank = Fintype.card n - Module.finrank F C - C.euclideanDual.hullDim =`
`Fintype.card n - Module.finrank F C - C.hullDim` and
`(G * Gᵀ).rank = Module.finrank F C - C.euclideanDual.hullDim =`
`Module.finrank F C - C.hullDim`. -/
theorem proposition24_gram_rank_formulas {κ' μ' : Type*} [Fintype μ] [Fintype κ'] [Fintype μ']
    {C : TauCeti.LinearCode F n}
    {H : Matrix μ n F} (hH : C.IsParityCheckMatrix H) (hliH : LinearIndependent F H.row)
    {G : Matrix κ n F} (hG : C.IsGeneratorMatrix G) (hliG : LinearIndependent F G.row) :
    (∀ {H' : Matrix μ' n F}, C.IsParityCheckMatrix H' → LinearIndependent F H'.row →
      (H * Hᵀ).rank = (H' * H'ᵀ).rank) ∧
    (∀ {G' : Matrix κ' n F}, C.IsGeneratorMatrix G' → LinearIndependent F G'.row →
      (G * Gᵀ).rank = (G' * G'ᵀ).rank) ∧
    (H * Hᵀ).rank = Fintype.card n - Module.finrank F C - C.euclideanDual.hullDim ∧
    Fintype.card n - Module.finrank F C - C.euclideanDual.hullDim =
      Fintype.card n - Module.finrank F C - C.hullDim ∧
    (G * Gᵀ).rank = Module.finrank F C - C.euclideanDual.hullDim ∧
    Module.finrank F C - C.euclideanDual.hullDim = Module.finrank F C - C.hullDim :=
  ⟨fun hH' hliH' ↦ rank_mul_transpose_eq_of_isParityCheckMatrix_eq hH hliH hH' hliH',
   fun hG' hliG' ↦ rank_mul_transpose_eq_of_isGeneratorMatrix_eq hG hliG hG' hliG',
   rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix hH hliH,
   (rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isParityCheckMatrix hH hliH).symm.trans
     (rank_mul_transpose_eq_of_isParityCheckMatrix hH hliH),
   rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix hG hliG,
   (rank_mul_transpose_eq_sub_hullDim_euclideanDual_of_isGeneratorMatrix hG hliG).symm.trans
     (rank_mul_transpose_eq_of_isGeneratorMatrix hG hliG)⟩

end GramRankFormulas

/-! ### 5. Carlet–Mesnager–Tang–Qi–Pellikaan LCD Equivalence for $q > 3$ (Theorem 2.5) -/

section CarletLCDTheorem

variable {F n κ : Type*} [Field F]

/-- **Scaled Gram-matrix perturbation identity for a systematic matrix**: if `G.submatrix id e = 1`
and `a j = 1` outside `Set.range e`, then `(G * Matrix.diagonal a) * (G * Matrix.diagonal a)ᵀ`
equals `G * Gᵀ + Matrix.diagonal (fun i ↦ a (e i) ^ 2 - 1)`. -/
theorem mul_diagonal_mul_transpose_eq_add_diagonal_of_submatrix_eq_one
    [Fintype n] [DecidableEq κ] [DecidableEq n]
    {G : Matrix κ n F} {e : κ ↪ n} (hG : G.submatrix id e = 1)
    {a : n → F} (ha : ∀ j ∉ Set.range e, a j = 1) :
    (G * Matrix.diagonal a) * (G * Matrix.diagonal a)ᵀ =
      G * Gᵀ + Matrix.diagonal (fun i : κ ↦ a (e i) ^ 2 - 1) := by
  have hentry : ∀ i k : κ, G i (e k) = (1 : Matrix κ κ F) i k := fun i k ↦
    congrFun (congrFun hG i) k
  ext r₁ r₂
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsum_split :
      (∑ j : n, (G * Matrix.diagonal a) r₁ j * (G * Matrix.diagonal a)ᵀ j r₂) =
        (∑ j : n, G r₁ j * Gᵀ j r₂) + ∑ j : n, G r₁ j * G r₂ j * (a j ^ 2 - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  rw [hsum_split]; congr 1
  rw [Finset.sum_eq_single (e r₁)]
  · rw [hentry r₁ r₁, hentry r₂ r₁, Matrix.one_apply_eq, one_mul, Matrix.one_apply,
      Matrix.diagonal_apply]
    by_cases hr : r₁ = r₂
    · subst hr; simp
    · simp [hr, Ne.symm hr]
  · intro j _ hjne
    by_cases hj : j ∈ Set.range e
    · rcases hj with ⟨k, rfl⟩
      rw [hentry r₁ k, Matrix.one_apply_ne (fun h ↦ hjne (congrArg e h).symm), zero_mul, zero_mul]
    · rw [ha j hj, one_pow, sub_self, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ (e r₁)))

/-- Every linear code `C : TauCeti.LinearCode F n` admits a full-row-rank systematic generator
matrix `G` and information-column embedding `e` with `G.submatrix id e = 1`. -/
theorem exists_systematic_isGeneratorMatrix [Finite n] (C : TauCeti.LinearCode F n) :
    ∃ (G : Matrix (Fin (Module.finrank F C)) n F) (e : Fin (Module.finrank F C) ↪ n),
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧ G.submatrix id e = 1 := by
  classical
  cases nonempty_fintype n
  obtain ⟨s, -, hs⟩ := TauCeti.exists_isInformationSet C
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card s = Module.finrank F C := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  let e₀ : Fin (Module.finrank F C) ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let φ : (Fin (Module.finrank F C) → F) ≃ₗ[F] C :=
    (LinearEquiv.funCongrLeft F F e₀.symm).trans hs.equiv.symm
  let b : Module.Basis (Fin (Module.finrank F C)) F C :=
    (Pi.basisFun F (Fin (Module.finrank F C))).map φ
  let G : Matrix (Fin (Module.finrank F C)) n F := Matrix.of fun i ↦ (b i : n → F)
  let e : Fin (Module.finrank F C) ↪ n :=
    e₀.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨G, e, TauCeti.LinearCode.isGeneratorMatrix_of_basis b,
    TauCeti.LinearCode.linearIndependent_row_of_basis b, ?_⟩
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, G, Matrix.of_apply, b, Module.Basis.map_apply,
    Pi.basisFun_apply, φ, LinearEquiv.trans_apply, e, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
  rw [hs.equiv_symm_apply]
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Pi.single_apply, Matrix.one_apply, eq_comm]

/-- **Theorem 2.5 (Carlet–Mesnager–Tang–Qi–Pellikaan LCD Equivalence for $q > 3$)**
(`\label{carlthe}`, lines 180–182): over any finite field `F` with `3 < Fintype.card F`, every
linear code `C` admits `a : n → Fˣ` such that `C.unitDiagScale a` ($C_a$) is LCD. -/
theorem exists_unitDiagScale_isLCD [Fintype F] [Fintype n] (hF : 3 < Fintype.card F)
    (C : TauCeti.LinearCode F n) : ∃ a : n → Fˣ, (C.unitDiagScale a).IsLCD := by
  classical
  obtain ⟨G, e, hG, hli, hsub⟩ := exists_systematic_isGeneratorMatrix C
  obtain ⟨b, hb⟩ := exists_unit_sq_sub_one_ne_zero hF
  obtain ⟨u, hu, hdet⟩ := exists_add_diagonal_det_ne_zero (G * Gᵀ) hb
  let a : n → Fˣ := fun j ↦
    if hj : j ∈ Set.range e then if u hj.choose = 0 then 1 else b else 1
  have ha_out : ∀ j ∉ Set.range e, (a j : F) = 1 := fun j hj ↦ by
    dsimp only [a]; simp only [hj, ↓reduceDIte, Units.val_one]
  have ha_in : ∀ i : Fin (Module.finrank F C), (a (e i) : F) ^ 2 - 1 = u i := by
    intro i; have hmem : e i ∈ Set.range e := ⟨i, rfl⟩
    have hae : a (e i) = if u i = 0 then 1 else b := by
      dsimp only [a]; simp only [hmem, ↓reduceDIte, e.injective hmem.choose_spec]
    rcases hu i with hui | hui <;> simp [hae, hui, hb]
  have hgram :
      (G * Matrix.diagonal fun j ↦ (a j : F)) * (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ =
        G * Gᵀ + Matrix.diagonal u := by
    rw [mul_diagonal_mul_transpose_eq_add_diagonal_of_submatrix_eq_one hsub ha_out]
    congr 1; ext i j; simp [ha_in]
  refine ⟨a, ?_⟩
  rw [TauCeti.LinearCode.isLCD_iff_det_mul_transpose_ne_zero
    (isGeneratorMatrix_mul_diagonal_units hG a)
    ((Matrix.linearIndependent_row_mul_diagonal_units_iff G a).mpr hli), hgram]
  exact hdet

/-- **Corollary of Theorem 2.5** (`\label{carlthe}`, lines 180–182): over any finite field `F`
with `3 < Fintype.card F`, every linear code `C` is monomially equivalent to an LCD code `C'`. -/
theorem exists_isMonomialEquivalent_isLCD [Fintype F] [Fintype n] (hF : 3 < Fintype.card F)
    (C : TauCeti.LinearCode F n) :
    ∃ C' : TauCeti.LinearCode F n, TauCeti.IsMonomialEquivalent C C' ∧ C'.IsLCD := by
  obtain ⟨a, ha⟩ := exists_unitDiagScale_isLCD hF C
  exact ⟨C.unitDiagScale a, Submodule.isMonomialEquivalent_unitDiagScale C a, ha⟩

end CarletLCDTheorem

/-! ### 6. Concrete Non-Vacuity Witnesses over $\mathbb{F}_5$ -/

section NonVacuityWitnesses

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity witness for `IsMonomialMatrix`: a non-diagonal $2 \times 2$ monomial matrix
over `ZMod 5`. -/
theorem isMonomialMatrix_witness_zmod_five :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 5),
      IsMonomialMatrix M ∧ M 0 1 ≠ 0 ∧ ∀ d : Fin 2 → ZMod 5, M ≠ Matrix.diagonal d := by
  refine ⟨![![0, 2], ![3, 0]], (isMonomialMatrix_def _).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩,
    by decide, fun d hd ↦ ?_⟩
  · fin_cases i
    · exact ⟨1, by decide, fun j hj ↦ by fin_cases j <;> revert hj <;> decide⟩
    · exact ⟨0, by decide, fun j hj ↦ by fin_cases j <;> revert hj <;> decide⟩
  · fin_cases j
    · exact ⟨1, by decide, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
    · exact ⟨0, by decide, fun i hi ↦ by fin_cases i <;> revert hi <;> decide⟩
  · have h01 : (![![(0 : ZMod 5), 2], ![3, 0]] : Matrix (Fin 2) (Fin 2) (ZMod 5)) 0 1 =
        Matrix.diagonal d 0 1 := congrFun (congrFun hd 0) 1
    simp only [Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)] at h01; revert h01; decide

/-- Non-vacuity witness for Lemma 2.6 (`det_add_diagonal_of_det_principalDelete_eq_zero`) over
`ZMod 5` on a rank-$1$ matrix perturbed on support `J = {0}`. -/
theorem lemma26_witness_zmod_five :
    ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) (u : Fin 2 → ZMod 5) (J : Finset (Fin 2)),
      (∀ I : Finset (Fin 2), I.card ≤ 0 → (principalDelete M I).det = 0) ∧
      (∀ i, i ∈ J ↔ u i ≠ 0) ∧ J.card ≤ 1 ∧
      (M + Matrix.diagonal u).det = (∏ i ∈ J, u i) * (principalDelete M J).det ∧
      (M + Matrix.diagonal u).det = 2 := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 2], ![2, 4]]
  let u : Fin 2 → ZMod 5 := ![3, 0]
  let J : Finset (Fin 2) := {0}
  have ht : ∀ I : Finset (Fin 2), I.card ≤ 0 → (principalDelete M I).det = 0 := fun I hI ↦ by
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hI), det_principalDelete_empty]; decide
  have hJ : ∀ i, i ∈ J ↔ u i ≠ 0 := by intro i; fin_cases i <;> decide
  refine ⟨M, u, J, ht, hJ, by decide,
    det_add_diagonal_of_det_principalDelete_eq_zero ht hJ (by decide), by decide⟩

/-- Non-vacuity witness for Lemma 2.7 (`det_add_diagonal_of_det_principalDelete_subset_eq_zero`)
over `ZMod 5` on a nonsingular anti-diagonal matrix whose $1 \times 1$ principal minors vanish. -/
theorem lemma27_witness_zmod_five :
    ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 5)) (u : Fin 2 → ZMod 5) (J : Finset (Fin 2)),
      M.det ≠ 0 ∧ (∀ i, i ∈ J ↔ u i ≠ 0) ∧ J.Nonempty ∧
      (∀ I ⊆ J, 1 ≤ I.card → I.card < J.card → (principalDelete M I).det = 0) ∧
      (M + Matrix.diagonal u).det = M.det + (∏ i ∈ J, u i) * (principalDelete M J).det ∧
      (M + Matrix.diagonal u).det = 2 := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![0, 1], ![1, 0]]
  let u : Fin 2 → ZMod 5 := ![2, 4]
  let J : Finset (Fin 2) := Finset.univ
  have hJ : ∀ i, i ∈ J ↔ u i ≠ 0 := by intro i; fin_cases i <;> decide
  have hne : J.Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hsub : ∀ I ⊆ J, 1 ≤ I.card → I.card < J.card → (principalDelete M I).det = 0 := by
    intro I _ h1 hlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by have : J.card = 2 := rfl; omega : I.card = 1)
    let e : {x : Fin 2 // x ∉ ({a} : Finset (Fin 2))} ≃ Fin 1 :=
      Fintype.equivFinOfCardEq (by fin_cases a <;> decide)
    rw [← Matrix.det_submatrix_equiv_self e.symm (principalDelete M {a}), Matrix.det_fin_one,
      Matrix.submatrix_apply, principalDelete_apply]
    have hval : (e.symm 0).1 = 1 - a := by
      have hne_a : (e.symm 0).1 ≠ a := Finset.notMem_singleton.mp (e.symm 0).2
      have hlt2 := (e.symm 0).1.2; fin_cases a <;> omega
    rw [hval]; fin_cases a <;> decide
  refine ⟨M, u, J, by decide, hJ, hne, hsub,
    det_add_diagonal_of_det_principalDelete_subset_eq_zero hJ hne hsub, by decide⟩

/-- Combined non-vacuity witness instantiating Theorem 2.1, Corollary 2.2, Theorem 2.3,
Proposition 2.4, and Theorem 2.5 on a $[3, 2]$ linear code over `ZMod 5` with $1$-dimensional
Euclidean hull. -/
theorem preliminaries_nonvacuity_witness :
    ∃ (C : TauCeti.LinearCode (ZMod 5) (Fin 3))
      (G : Matrix (Fin 2) (Fin 3) (ZMod 5)) (H : Matrix (Fin 1) (Fin 3) (ZMod 5)),
      Module.finrank (ZMod 5) C = 2 ∧ C.hullDim = 1 ∧
      C.IsGeneratorMatrix G ∧ C.IsParityCheckMatrix H ∧
      (∃ b : Module.Basis (Fin (Module.finrank (ZMod 5) C)) (ZMod 5) C,
        (⨆ i : Fin (Module.finrank (ZMod 5) C),
          Submodule.span (ZMod 5) {(b i : Fin 3 → ZMod 5)}) = C ∧
        (⨆ i : {i : Fin (Module.finrank (ZMod 5) C) // i.1 < C.hullDim},
          Submodule.span (ZMod 5) {(b i.1 : Fin 3 → ZMod 5)}) = C.euclideanHull) ∧
      (∃ (G_diag : Matrix (Fin (Module.finrank (ZMod 5) C)) (Fin 3) (ZMod 5))
         (d : Fin (Module.finrank (ZMod 5) C) → ZMod 5),
        C.IsGeneratorMatrix G_diag ∧ G_diag * G_diagᵀ = Matrix.diagonal d) ∧
      (¬ C.IsLCD ∧ (G * Gᵀ).det = 0) ∧ ((G * Gᵀ).rank = 1 ∧ (H * Hᵀ).rank = 0) ∧
      (∃ (a : Fin 3 → (ZMod 5)ˣ) (C' : TauCeti.LinearCode (ZMod 5) (Fin 3)),
        (C.unitDiagScale a).IsLCD ∧ TauCeti.IsMonomialEquivalent C C' ∧ C'.IsLCD) := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 5) := ![![1, 2, 0], ![0, 0, 1]]
  let H : Matrix (Fin 1) (Fin 3) (ZMod 5) := ![![3, 1, 0]]
  let C : TauCeti.LinearCode (ZMod 5) (Fin 3) := G.generatedBy
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hliG : LinearIndependent (ZMod 5) G.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 = 0 := by have h := congrFun hc 0; dsimp [Matrix.row, G] at h; simpa using h
    have h2 : c 1 = 0 := by have h := congrFun hc 2; dsimp [Matrix.row, G] at h; simpa using h
    intro i; fin_cases i <;> assumption
  have hdim : Module.finrank (ZMod 5) C = 2 := by
    change Module.finrank (ZMod 5) G.generatedBy = 2
    rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hliG]; rfl
  have hH : C.IsParityCheckMatrix H := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]; intro x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · change x ∈ G.generatedBy at hx; rw [Matrix.generatedBy_eq_span_rows] at hx
      induction hx using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨i, rfl⟩; fin_cases i <;> decide
      | zero => simp
      | add u v _ _ hu hv => simp [Matrix.mulVec_add, hu, hv]
      | smul r u _ hu => simp [Matrix.mulVec_smul, hu]
    · have h0 : (3 : ZMod 5) * x 0 + x 1 = 0 := by
        simpa [H, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
      have hx_eq : x = x 0 • G.row 0 + x 2 • G.row 1 := by
        ext j; dsimp [Matrix.row, G]; fin_cases j
        · simp
        · have hG01 : (![![(1 : ZMod 5), 2, 0], ![0, 0, 1]] :
              Matrix (Fin 2) (Fin 3) (ZMod 5)) 0 1 = 2 := by decide
          have hG11 : (![![(1 : ZMod 5), 2, 0], ![0, 0, 1]] :
              Matrix (Fin 2) (Fin 3) (ZMod 5)) 1 1 = 0 := by decide
          change x 1 = x 0 * (![![(1 : ZMod 5), 2, 0], ![0, 0, 1]] :
              Matrix (Fin 2) (Fin 3) (ZMod 5)) 0 1 +
            x 2 * (![![(1 : ZMod 5), 2, 0], ![0, 0, 1]] :
              Matrix (Fin 2) (Fin 3) (ZMod 5)) 1 1
          rw [hG01, hG11, mul_zero, add_zero]; have h5 : (5 : ZMod 5) = 0 := rfl
          calc x 1 = (3 : ZMod 5) * x 0 + x 1 + x 0 * 2 - x 0 * 5 := by ring
            _ = 0 + x 0 * 2 - x 0 * 0 := by rw [h0, h5]
            _ = x 0 * 2 := by ring
        · simp
      rw [hx_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Matrix.row_mem_generatedBy G 0))
        (Submodule.smul_mem _ _ (Matrix.row_mem_generatedBy G 1))
  have hGGt : G * Gᵀ = Matrix.diagonal (Pi.single 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hGGt_rank : (G * Gᵀ).rank = 1 := by
    rw [hGGt]
    have hle : (Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ZMod 5))).rank ≤ 1 :=
      rank_diagonal_single_le 1 1
    have hpos : 0 < (Matrix.diagonal (Pi.single (1 : Fin 2) (1 : ZMod 5))).rank := by
      rw [Matrix.rank, Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨⟨Pi.single 1 1, ⟨Pi.single 1 1, ?_⟩⟩, ?_⟩
      · ext i; fin_cases i <;> decide
      · intro h; have h1 := congrFun (congrArg Subtype.val h) 1; revert h1; decide
    omega
  have hhull : C.hullDim = 1 := by
    rw [hullDim_eq_finrank_sub_rank_mul_transpose_of_isGeneratorMatrix hG hliG, hdim, hGGt_rank]
  have hodd : Odd (Fintype.card (ZMod 5)) := by decide
  obtain ⟨b₀, hspan₀, -, -, -, -⟩ := exists_orthogonal_basis_euclideanHull_of_odd_card C hodd
  obtain ⟨hsupC, hsupH⟩ := iSup_span_singleton_eq_of_basis C b₀ hspan₀
  obtain ⟨G₀, d₀, hG₀, -, hdiag₀, -, -⟩ :=
    exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_odd_card C hodd
  have hmassey := isLCD_iff_det_mul_transpose_ne_zero_of_card_eq hG (by simp [hdim])
  have hdet0 : (G * Gᵀ).det = 0 := by rw [hGGt]; decide
  have hguendaG := rank_mul_transpose_eq_of_isGeneratorMatrix_of_card_eq hG (by simp [hdim])
  have hguendaH := rank_mul_transpose_eq_of_isParityCheckMatrix_of_card_eq hH (by simp [hdim])
  simp only [hdim, hhull, Fintype.card_fin] at hguendaG hguendaH
  have hF3 : 3 < Fintype.card (ZMod 5) := by decide
  obtain ⟨a, ha⟩ := exists_unitDiagScale_isLCD hF3 C
  obtain ⟨C', hC'eq, hC'lcd⟩ := exists_isMonomialEquivalent_isLCD hF3 C
  exact ⟨C, G, H, hdim, hhull, hG, hH, ⟨b₀, hsupC, hsupH⟩, ⟨G₀, d₀, hG₀, hdiag₀⟩,
    ⟨fun h ↦ hmassey.mp h hdet0, hdet0⟩, ⟨hguendaG, hguendaH⟩, ⟨a, C', ha, hC'eq, hC'lcd⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_00285

end
