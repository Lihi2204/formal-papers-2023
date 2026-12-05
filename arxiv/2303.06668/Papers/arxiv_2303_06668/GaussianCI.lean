module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangying Chen, "An Axiomatization of
   Matroids and Oriented Matroids as Conditional Independence Models", arXiv:2303.06668,
   https://arxiv.org/abs/2303.06668, DOI: https://doi.org/10.1137/23m1558653. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06668.CIStructure
public import PaperLib.Probability.GraphicalModel.Gaussian
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Gaussoid Axioms and Gaussian Conditional Independence Models

This module formalizes the gaussoid axioms `(Int)`, `(Comp)`, and `(WT)` from Section 4 of Chen
(`arXiv:2303.06668`, lines 337–342), the Gaussian conditional independence structure `[[\Sigma]]`
defined by vanishing almost-principal minors `\det \Sigma_{iK, jK} = 0` (paper line 343) and its
equivalence with precision zeros and measure-theoretic `ProbabilityTheory.CondIndepFun` for
`ProbabilityTheory.multivariateGaussian`, explicit covariance witnesses for `U_{1,1}` and
`U_{1,2}` (paper lines 349–352), and the block-diagonal Gaussian CI-structure identity
`[[\Sigma_1 \oplus \Sigma_2]] = [[\Sigma_1]] \oplus [[\Sigma_2]]` (paper line 352).

## Main declarations

- `Papers.«arxiv-2303.06668».CIStructure.SatisfiesInt`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesComp`,
  `Papers.«arxiv-2303.06668».CIStructure.SatisfiesWT`,
  `Papers.«arxiv-2303.06668».CIStructure.IsGaussoid`:
  the gaussoid axioms `(Int)`, `(Comp)`, `(WT)`.
- `Papers.«arxiv-2303.06668».covMinor`,
  `Papers.«arxiv-2303.06668».gaussianCI`,
  `Papers.«arxiv-2303.06668».gaussianCI_indep_compl_pair_iff_prec_eq_zero`,
  `Papers.«arxiv-2303.06668».gaussianCI_indep_compl_pair_iff_condIndepFun`:
  Gaussian CI-structures via almost-principal minors and bridge to `multivariateGaussian`.
- `Papers.«arxiv-2303.06668».matroidCI_unif_one_one`,
  `Papers.«arxiv-2303.06668».unifOneTwoCov`,
  `Papers.«arxiv-2303.06668».matroidCI_unif_one_two`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_unif_one_one`,
  `Papers.«arxiv-2303.06668».isGaussoid_matroidCI_unif_one_two`,
  `Papers.«arxiv-2303.06668».gaussianCI_fromBlocks_zero`:
  covariance witnesses for `U_{1,1}` and `U_{1,2}` and block-diagonal Gaussian additivity.

## Source correspondence

In `matroidci.tex`:

- Section 4 (lines 337–343): `CIStructure.SatisfiesInt`, `CIStructure.SatisfiesComp`,
  `CIStructure.SatisfiesWT`, `CIStructure.IsGaussoid`, `covMinor`, `gaussianCI`.
- Section 4 (lines 349–352): `matroidCI_unif_one_one`, `unifOneTwoCov`, `matroidCI_unif_one_two`,
  `isGaussoid_matroidCI_unif_one_one`, `isGaussoid_matroidCI_unif_one_two`,
  `gaussianCI_fromBlocks_zero`.
-/

@[expose] public section

open Set Matroid Matrix ProbabilityTheory

namespace Papers.arxiv_2303_06668

/-! ### 1. Gaussoid Axioms `(Int)`, `(Comp)`, and `(WT)` -/

section GaussoidAxioms

variable {α : Type*}

/-- The intersection axiom `(Int)` for a CI-structure `𝒢`:
`i ⊥⊥ j | kL ∧ i ⊥⊥ k | jL ⇒ i ⊥⊥ j | L ∧ i ⊥⊥ k | L` for distinct `i, j, k ∈ E \ L`
(paper line 339). -/
def CIStructure.SatisfiesInt (𝒢 : CIStructure α) : Prop :=
  ∀ ⦃i j k : α⦄ ⦃L : Set α⦄,
    i ≠ j → i ≠ k → j ≠ k →
    i ∈ 𝒢.ground → j ∈ 𝒢.ground → k ∈ 𝒢.ground →
    L ⊆ 𝒢.ground → i ∉ L → j ∉ L → k ∉ L →
    𝒢.Indep i j (insert k L) → 𝒢.Indep i k (insert j L) →
    𝒢.Indep i j L ∧ 𝒢.Indep i k L

/-- The composition axiom `(Comp)` for a CI-structure `𝒢`:
`i ⊥⊥ j | L ∧ i ⊥⊥ k | L ⇒ i ⊥⊥ j | kL ∧ i ⊥⊥ k | jL` for distinct `i, j, k ∈ E \ L`
(paper line 340). -/
def CIStructure.SatisfiesComp (𝒢 : CIStructure α) : Prop :=
  ∀ ⦃i j k : α⦄ ⦃L : Set α⦄,
    i ≠ j → i ≠ k → j ≠ k →
    i ∈ 𝒢.ground → j ∈ 𝒢.ground → k ∈ 𝒢.ground →
    L ⊆ 𝒢.ground → i ∉ L → j ∉ L → k ∉ L →
    𝒢.Indep i j L → 𝒢.Indep i k L →
    𝒢.Indep i j (insert k L) ∧ 𝒢.Indep i k (insert j L)

/-- The weak transitivity axiom `(WT)` for a CI-structure `𝒢`:
`i ⊥⊥ j | L ∧ i ⊥⊥ j | kL ⇒ i ⊥⊥ k | L ∨ j ⊥⊥ k | L` for distinct `i, j, k ∈ E \ L`
(paper line 341). -/
def CIStructure.SatisfiesWT (𝒢 : CIStructure α) : Prop :=
  ∀ ⦃i j k : α⦄ ⦃L : Set α⦄,
    i ≠ j → i ≠ k → j ≠ k →
    i ∈ 𝒢.ground → j ∈ 𝒢.ground → k ∈ 𝒢.ground →
    L ⊆ 𝒢.ground → i ∉ L → j ∉ L → k ∉ L →
    𝒢.Indep i j L → 𝒢.Indep i j (insert k L) →
    𝒢.Indep i k L ∨ 𝒢.Indep j k L

/-- A CI-structure `𝒢` is a **gaussoid** if it is a semigraphoid satisfying `(Int)`, `(Comp)`,
and `(WT)` (paper lines 337–342). -/
def CIStructure.IsGaussoid (𝒢 : CIStructure α) : Prop :=
  𝒢.IsSemiGraphoid ∧ 𝒢.SatisfiesInt ∧ 𝒢.SatisfiesComp ∧ 𝒢.SatisfiesWT

/-- Unfolded definition of `CIStructure.IsGaussoid`. -/
lemma CIStructure.isGaussoid_def (𝒢 : CIStructure α) :
    𝒢.IsGaussoid =
      (𝒢.IsSemiGraphoid ∧ 𝒢.SatisfiesInt ∧ 𝒢.SatisfiesComp ∧ 𝒢.SatisfiesWT) := rfl

end GaussoidAxioms

/-! ### 2. Gaussian Conditional Independence `[[\Sigma]]` and Block-Diagonal Additivity -/

section GaussianModel

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- Determinant of an `ℝ`-valued matrix on a finite index type. -/
noncomputable def detR {n : Type*} [Finite n] (M : Matrix n n ℝ) : ℝ := by
  classical
  let := Fintype.ofFinite n
  exact M.det

lemma detR_eq_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    detR M = M.det := by
  unfold detR
  congr!

lemma detR_transpose {n : Type*} [Finite n] (M : Matrix n n ℝ) :
    detR Mᵀ = detR M := by
  classical
  let := Fintype.ofFinite n
  simp [detR_eq_det]

lemma detR_submatrix_equiv_self {n m : Type*} [Finite n] [Finite m]
    (e : n ≃ m) (M : Matrix m m ℝ) :
    detR (M.submatrix e e) = detR M := by
  classical
  let := Fintype.ofFinite n
  let := Fintype.ofFinite m
  simp [detR_eq_det]

/-- The almost-principal submatrix `Σ_{iK, jK}` indexed by `Option K` with rows `i :: K` and
columns `j :: K` (paper line 343). -/
def covMinor (S : Matrix V V ℝ) (i j : V) (K : Set V) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun r c ↦ S (r.elim i Subtype.val) (c.elim j Subtype.val)

@[simp]
lemma covMinor_apply (S : Matrix V V ℝ) (i j : V) (K : Set V) (r c : Option K) :
    covMinor S i j K r c = S (r.elim i Subtype.val) (c.elim j Subtype.val) := rfl

/-- The almost-principal minor `det Σ_{iK, jK}` parameterized directly by `[Finite V]` and
`K : Set V` without dependent subtype typeclass parameters. -/
noncomputable def covMinorDet [Finite V] (S : Matrix V V ℝ) (i j : V) (K : Set V) : ℝ :=
  detR (covMinor S i j K)

/-- The Gaussian conditional independence structure `[[\Sigma]]` on `Set.univ` of a covariance
matrix `S : Matrix V V ℝ`, defined by `(ij|K) ∈ [[\Sigma]] ↔ det S_{iK, jK} = 0`
(paper line 343). -/
noncomputable def gaussianCI [Finite V] (S : Matrix V V ℝ) : CIStructure V where
  ground := Set.univ
  carrier := {s ∈ ciStatements Set.univ |
    ∀ i j : V, s.pair = s(i, j) → covMinorDet S i j s.cond = 0}
  subset_ciStatements _ hs := hs.1

@[simp]
lemma gaussianCI_ground [Finite V] (S : Matrix V V ℝ) :
    (gaussianCI S).ground = Set.univ := rfl

@[simp]
lemma gaussianCI_indep_iff [Finite V] {S : Matrix V V ℝ} (hS : S.IsSymm)
    (i j : V) (K : Set V) :
    (gaussianCI S).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements Set.univ ∧ covMinorDet S i j K = 0 := by
  rw [CIStructure.indep_def]
  simp only [gaussianCI, mem_ofPred_eq, CIStatement.mkStmt_pair,
    CIStatement.mkStmt_cond]
  refine ⟨fun ⟨hs, h⟩ ↦ ⟨hs, h i j rfl⟩, fun ⟨hs, h⟩ ↦ ⟨hs, fun a b hp ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · have htr : (covMinor S j i K)ᵀ = covMinor S i j K := by
      ext r c
      simp [hS.apply]
    unfold covMinorDet
    rw [← detR_transpose (covMinor S j i K), htr]
    exact h

/-- For a positive-definite covariance matrix `S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ` and
`i ≠ j`, the full-conditioning almost-principal minor `det S_{iK, jK}` (`K = univ \ {i, j}`)
vanishes if and only if the precision entry `(S⁻¹) i j` vanishes. -/
theorem gaussianCI_indep_compl_pair_iff_prec_eq_zero {n : ℕ}
    {S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hS : S.PosDef)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    (gaussianCI S).Indep i j (Set.univ \ ({i, j} : Set (Fin (n + 2)))) ↔ S⁻¹ i j = 0 := by
  let K : Set (Fin (n + 2)) := Set.univ \ ({i, j} : Set (Fin (n + 2)))
  have hmem : CIStatement.mkStmt i j K ∈ ciStatements Set.univ := by
    rw [mem_ciStatements_mkStmt_iff]
    exact ⟨hij, mem_univ i, mem_univ j, subset_univ K, by simp [K], by simp [K]⟩
  change (gaussianCI S).Indep i j K ↔ S⁻¹ i j = 0
  rw [gaussianCI_indep_iff hS.isHermitian.isSymm, and_iff_right hmem]
  let rowEmb : Fin (n + 1) ↪ Fin (n + 2) := Fin.succAboveEmb j
  let colEmb : Fin (n + 1) ↪ Fin (n + 2) := Fin.succAboveEmb i
  have h_adj : S.adjugate i j = (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) *
      (S.submatrix rowEmb colEmb).det := by
    simpa [rowEmb, colEmb] using Matrix.adjugate_fin_succ_eq_det_submatrix S i j
  have h_inv_eq : S⁻¹ i j = (S.det)⁻¹ * S.adjugate i j := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  have h_row_range : Set.range rowEmb = {v : Fin (n + 2) | v ≠ j} := by
    ext v
    simp [rowEmb, Fin.range_succAbove]
  have h_col_range : Set.range colEmb = {v : Fin (n + 2) | v ≠ i} := by
    ext v
    simp [colEmb, Fin.range_succAbove]
  let fRow : Option K ≃ Set.range rowEmb :=
    { toFun := fun x ↦ ⟨x.elim i Subtype.val, by
        rw [h_row_range]
        rcases x with _ | ⟨k, hk⟩
        · exact hij
        · exact fun h ↦ hk.2 (Or.inr h)⟩
      invFun := fun y ↦
        if hy : y.1 = i then none
        else some ⟨y.1, ⟨mem_univ _, fun h ↦ by
          rcases h with h | h
          · exact hy h
          · have hy' := y.2
            simp only [h_row_range, mem_ofPred_eq] at hy'
            exact hy' h⟩⟩
      left_inv := fun x ↦ by
        rcases x with _ | ⟨k, hk⟩
        · simp
        · have hki : k ≠ i := fun h ↦ hk.2 (Or.inl h)
          simp [hki]
      right_inv := fun y ↦ by
        rcases y with ⟨v, hv⟩
        dsimp only
        split_ifs with hy
        · exact Subtype.ext hy.symm
        · rfl }
  let fCol : Option K ≃ Set.range colEmb :=
    { toFun := fun x ↦ ⟨x.elim j Subtype.val, by
        rw [h_col_range]
        rcases x with _ | ⟨k, hk⟩
        · exact hij.symm
        · exact fun h ↦ hk.2 (Or.inl h)⟩
      invFun := fun y ↦
        if hy : y.1 = j then none
        else some ⟨y.1, ⟨mem_univ _, fun h ↦ by
          rcases h with h | h
          · have hy' := y.2
            simp only [h_col_range, mem_ofPred_eq] at hy'
            exact hy' h
          · exact hy h⟩⟩
      left_inv := fun x ↦ by
        rcases x with _ | ⟨k, hk⟩
        · simp
        · have hkj : k ≠ j := fun h ↦ hk.2 (Or.inr h)
          simp [hkj]
      right_inv := fun y ↦ by
        rcases y with ⟨v, hv⟩
        dsimp only
        split_ifs with hy
        · exact Subtype.ext hy.symm
        · rfl }
  let eRow : Fin (n + 1) ≃ Option K := (Equiv.ofInjective _ rowEmb.injective).trans fRow.symm
  let eCol : Fin (n + 1) ≃ Option K := (Equiv.ofInjective _ colEmb.injective).trans fCol.symm
  have heRow_val : ∀ a : Fin (n + 1), (eRow a).elim i Subtype.val = rowEmb a := fun a ↦
    congr_arg Subtype.val (fRow.apply_symm_apply _)
  have heCol_val : ∀ b : Fin (n + 1), (eCol b).elim j Subtype.val = colEmb b := fun b ↦
    congr_arg Subtype.val (fCol.apply_symm_apply _)
  have h_sub : (covMinor S i j K).submatrix eRow eCol = S.submatrix rowEmb colEmb := by
    ext a b
    simp only [Matrix.submatrix_apply, covMinor_apply, heRow_val, heCol_val]
  have h_det_eq : (S.submatrix rowEmb colEmb).det =
      Equiv.Perm.sign (eCol.symm.trans eRow) * covMinorDet S i j K := by
    unfold covMinorDet
    rw [← h_sub, detR_eq_det]
    simpa [Matrix.reindex] using Matrix.det_reindex eRow.symm eCol.symm (covMinor S i j K)
  have hdet_ne : S.det ≠ 0 := hS.det_pos.ne'
  rw [h_inv_eq, h_adj, h_det_eq]
  have hpow_ne : ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ))) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [hdet_ne, hpow_ne, Units.ne_zero]

/-- Bridge to `ProbabilityTheory.condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero`:
for `S.PosDef` on `Fin (n + 2)` and `i ≠ j`, `(ij | univ \ {i, j}) ∈ [[S]]` holds if and
only if the coordinates `x i` and `x j` are conditionally independent given `restCoords i j x`
under `multivariateGaussian m S`. -/
theorem gaussianCI_indep_compl_pair_iff_condIndepFun {n : ℕ}
    (m : EuclideanSpace ℝ (Fin (n + 2)))
    {S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hS : S.PosDef)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    (gaussianCI S).Indep i j (Set.univ \ ({i, j} : Set (Fin (n + 2)))) ↔
      CondIndepFun (MeasurableSpace.comap (restCoords i j) inferInstance)
        (measurable_restCoords i j).comap_le
        (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ x i)
        (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ x j)
        (multivariateGaussian m S) := by
  rw [gaussianCI_indep_compl_pair_iff_prec_eq_zero hS hij,
    condIndepFun_eval_multivariateGaussian_iff_prec_eq_zero m hS hij]

/-- Witness for `U_{1,1}` (paper line 349): `[[U_{1,1}]] = [[(1)]]`. -/
theorem matroidCI_unif_one_one :
    matroidCI (Matroid.unif 1 1) = gaussianCI (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  fin_cases i; fin_cases j
  simp

/-- The positive-definite `2 × 2` covariance matrix `![![1, 0.1], ![0.1, 1]]` representing
`U_{1,2}` (paper lines 349–352). -/
noncomputable def unifOneTwoCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else (1 / 10 : ℝ)

/-- `unifOneTwoCov` is positive definite. -/
theorem posDef_unifOneTwoCov : unifOneTwoCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [unifOneTwoCov], fun x hx ↦ ?_⟩
  simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, unifOneTwoCov,
    Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! hall
    apply hx
    ext i; fin_cases i <;> simp [hall]
  rcases hne with h0 | h1
  · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 0 + x 1 / 10), sq_nonneg (x 1)]
  · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    nlinarith [sq_nonneg (x 0 + x 1 / 10), sq_nonneg (x 0)]

/-- Witness for `U_{1,2}` (paper lines 349–352): `[[U_{1,2}]] = [[unifOneTwoCov]]`. -/
theorem matroidCI_unif_one_two :
    matroidCI (Matroid.unif 1 2) = gaussianCI unifOneTwoCov := by
  refine CIStructure.ext_indep rfl fun i j K ↦ ?_
  rw [matroidCI_indep_iff, gaussianCI_indep_iff posDef_unifOneTwoCov.isHermitian.isSymm,
    unif_ground]
  refine and_congr_right fun hmem ↦ ?_
  rw [mem_ciStatements_mkStmt_iff] at hmem
  rcases hmem with ⟨hij, _, _, _, hiK, hjK⟩
  have hK_empty : K = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hxK
    fin_cases i <;> fin_cases j <;> fin_cases x <;> simp_all
  subst hK_empty
  have hdet : covMinorDet unifOneTwoCov i j ∅ ≠ 0 := by
    unfold covMinorDet
    rw [detR_eq_det, Matrix.det_unique]
    rcases (default : Option (∅ : Set (Fin 2))) with _ | ⟨_, h⟩
    · simp [covMinor, unifOneTwoCov, hij]
    · exact False.elim h
  have hrk : (Matroid.unif 1 2).rk (insert i ∅) + (Matroid.unif 1 2).rk (insert j ∅) ≠
      (Matroid.unif 1 2).rk (insert i (insert j ∅)) + (Matroid.unif 1 2).rk ∅ := by
    have h1 : insert i (∅ : Set (Fin 2)) = {i} := insert_empty_eq i
    have h2 : insert j (∅ : Set (Fin 2)) = {j} := insert_empty_eq j
    have h3 : insert i ({j} : Set (Fin 2)) = {i, j} := rfl
    rw [h1, h2, h3, unif_rk_eq, unif_rk_eq, unif_rk_eq, unif_rk_eq,
      ncard_singleton, ncard_singleton, ncard_pair hij, ncard_empty]
    omega
  exact ⟨fun h ↦ (hrk h).elim, fun h ↦ (hdet h).elim⟩

/-- Any CI-structure on a ground set of cardinality `≤ 2` is vacuously a gaussoid (in particular
`[[U_{1,1}]]` and `[[U_{1,2}]]` are gaussoids). -/
theorem CIStructure.isGaussoid_of_subsingleton_or_pair {α : Type*} {𝒢 : CIStructure α}
    (hcard : ∀ i j k : α, i ∈ 𝒢.ground → j ∈ 𝒢.ground → k ∈ 𝒢.ground → i = j ∨ i = k ∨ j = k) :
    𝒢.IsGaussoid := by
  refine ⟨fun i j k _ hij hik hjk hi hj hk _ _ _ _ _ _ ↦ ?_,
    fun i j k _ hij hik hjk hi hj hk _ _ _ _ _ _ ↦ ?_,
    fun i j k _ hij hik hjk hi hj hk _ _ _ _ _ _ ↦ ?_,
    fun i j k _ hij hik hjk hi hj hk _ _ _ _ _ _ ↦ ?_⟩
  all_goals
    rcases hcard i j k hi hj hk with h | h | h
    · exact (hij h).elim
    · exact (hik h).elim
    · exact (hjk h).elim

/-- `[[U_{1,1}]]` is a gaussoid. -/
theorem isGaussoid_matroidCI_unif_one_one : (matroidCI (Matroid.unif 1 1)).IsGaussoid := by
  apply CIStructure.isGaussoid_of_subsingleton_or_pair
  intro i j k _ _ _
  fin_cases i; fin_cases j; fin_cases k; exact Or.inl rfl

/-- `[[U_{1,2}]]` is a gaussoid. -/
theorem isGaussoid_matroidCI_unif_one_two : (matroidCI (Matroid.unif 1 2)).IsGaussoid := by
  apply CIStructure.isGaussoid_of_subsingleton_or_pair
  intro i j k _ _ _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private def blockRowEquiv {V₁ V₂ : Type*} (K : Set (V₁ ⊕ V₂)) :
    Option {k₁ : V₁ | Sum.inl k₁ ∈ K} ⊕ {k₂ : V₂ | Sum.inr k₂ ∈ K} ≃ Option K where
  toFun
    | Sum.inl none => none
    | Sum.inl (some ⟨k₁, hk₁⟩) => some ⟨Sum.inl k₁, hk₁⟩
    | Sum.inr ⟨k₂, hk₂⟩ => some ⟨Sum.inr k₂, hk₂⟩
  invFun
    | none => Sum.inl none
    | some ⟨Sum.inl k₁, hk₁⟩ => Sum.inl (some ⟨k₁, hk₁⟩)
    | some ⟨Sum.inr k₂, hk₂⟩ => Sum.inr ⟨k₂, hk₂⟩
  left_inv x := by rcases x with (_ | ⟨k₁, hk₁⟩) | ⟨k₂, hk₂⟩ <;> rfl
  right_inv x := by rcases x with _ | ⟨k₁ | k₂, hk⟩ <;> rfl

private lemma covMinorDet_fromBlocks_inl_inr {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (S₁ : Matrix V₁ V₁ ℝ) (S₂ : Matrix V₂ V₂ ℝ)
    (i₁ : V₁) (j₂ : V₂) (K : Set (V₁ ⊕ V₂)) :
    covMinorDet (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl i₁) (Sum.inr j₂) K = 0 := by
  classical
  let := Fintype.ofFinite V₁
  let := Fintype.ofFinite V₂
  let K₁ : Set V₁ := {k₁ | Sum.inl k₁ ∈ K}
  let K₂ : Set V₂ := {k₂ | Sum.inr k₂ ∈ K}
  let C := covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl i₁) (Sum.inr j₂) K
  let M : Matrix (Option K₁ ⊕ K₂) (Option K₁ ⊕ K₂) ℝ :=
    C.submatrix (blockRowEquiv K) (blockRowEquiv K)
  unfold covMinorDet
  rw [← detR_submatrix_equiv_self (blockRowEquiv K) C, detR_eq_det]
  change M.det = 0
  let A : Matrix (Option K₁) K₁ ℝ := Matrix.of fun r c ↦ M (Sum.inl r) (Sum.inl (some c))
  have hnot_li : ¬ LinearIndependent ℝ (fun r : Option K₁ ↦ A r) := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_option, Module.finrank_pi] at hcard
    omega
  rw [not_linearIndependent_iff] at hnot_li
  obtain ⟨s, g, hsum, r₀, hr₀s, hr₀ne⟩ := hnot_li
  let v : Option K₁ ⊕ K₂ → ℝ := Sum.elim (fun r ↦ if r ∈ s then g r else 0) 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := congr_fun hv0 (Sum.inl r₀)
    simp [v, hr₀s, hr₀ne] at this
  have hzero_none : ∀ r : Option K₁, M (Sum.inl r) (Sum.inl none) = 0 := by
    rintro (_ | ⟨k₁, hk₁⟩) <;>
      dsimp only [M, C, Matrix.submatrix_apply, blockRowEquiv, covMinor_apply, Option.elim] <;>
      exact Matrix.fromBlocks_apply₁₂ S₁ 0 0 S₂ _ j₂
  have hzero_inr : ∀ (r : Option K₁) (c₂ : K₂), M (Sum.inl r) (Sum.inr c₂) = 0 := by
    rintro (_ | ⟨k₁, hk₁⟩) ⟨k₂, hk₂⟩ <;>
      dsimp only [M, C, Matrix.submatrix_apply, blockRowEquiv, covMinor_apply, Option.elim] <;>
      exact Matrix.fromBlocks_apply₁₂ S₁ 0 0 S₂ _ k₂
  have hmul : Mᵀ.mulVec v = 0 := by
    ext c
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rcases c with (_ | c₁) | c₂
    · simp only [Matrix.transpose_apply, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hzero_none, zero_mul]
    · simp only [Matrix.transpose_apply, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h1 : (∑ r : Option K₁, M (Sum.inl r) (Sum.inl (some c₁)) *
          (if r ∈ s then g r else 0)) = ∑ r ∈ s, g r * A r c₁ := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
          exact mul_comm _ _
        · intro r _ hrs
          rw [ite_eq_right_iff.mpr (fun h ↦ (hrs h).elim), mul_zero]
      rw [h1]
      have h2 := congr_fun hsum c₁
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      exact h2
    · simp only [Matrix.transpose_apply, v, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hzero_inr, zero_mul]
  rw [← Matrix.det_transpose]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩

private lemma covMinorDet_fromBlocks_inl_inl {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} (hS₂ : S₂.PosDef)
    (i₁ j₁ : V₁) (K : Set (V₁ ⊕ V₂)) :
    covMinorDet (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl i₁) (Sum.inl j₁) K = 0 ↔
      covMinorDet S₁ i₁ j₁ {k₁ : V₁ | Sum.inl k₁ ∈ K} = 0 := by
  classical
  let := Fintype.ofFinite V₁
  let := Fintype.ofFinite V₂
  let K₁ : Set V₁ := {k₁ | Sum.inl k₁ ∈ K}
  let K₂ : Set V₂ := {k₂ | Sum.inr k₂ ∈ K}
  let C := covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl i₁) (Sum.inl j₁) K
  let M := C.submatrix (blockRowEquiv K) (blockRowEquiv K)
  have hM_eq : M = Matrix.fromBlocks (covMinor S₁ i₁ j₁ K₁) 0 0
      (S₂.submatrix (Subtype.val : K₂ → V₂) Subtype.val) := by
    ext r c
    rcases r with (_ | ⟨k₁, hk₁⟩) | ⟨k₂, hk₂⟩ <;>
      rcases c with (_ | ⟨l₁, hl₁⟩) | ⟨l₂, hl₂⟩ <;>
      simp [M, C, blockRowEquiv, covMinor]
  have hdet_sub : M.det =
      covMinorDet (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl i₁) (Sum.inl j₁) K := by
    unfold covMinorDet
    rw [← detR_eq_det]
    exact detR_submatrix_equiv_self (blockRowEquiv K) C
  have hdet_blk : M.det =
      (covMinor S₁ i₁ j₁ K₁).det * (S₂.submatrix (Subtype.val : K₂ → V₂) Subtype.val).det := by
    rw [hM_eq, Matrix.det_fromBlocks_zero₁₂]
  have hpos : (S₂.submatrix (Subtype.val : K₂ → V₂) Subtype.val).PosDef :=
    hS₂.submatrix Subtype.val_injective
  unfold covMinorDet at hdet_sub ⊢
  rw [← hdet_sub, hdet_blk, detR_eq_det, mul_eq_zero, or_iff_left hpos.det_pos.ne']

/-- **Block-diagonal Gaussian CI-structure identity** (paper line 352): for positive-definite
covariance matrices `S₁, S₂`, `(i, j | K) ∈ [[S₁ ⊕ S₂]]` iff `i, j` lie in
different blocks, or both lie in `V₁` with `(i₁, j₁ | K ∩ V₁) ∈ [[S₁]]`, or both lie in
`V₂` with `(i₂, j₂ | K ∩ V₂) ∈ [[S₂]]`. -/
theorem gaussianCI_fromBlocks_zero {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {S₁ : Matrix V₁ V₁ ℝ} {S₂ : Matrix V₂ V₂ ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (i j : V₁ ⊕ V₂) (K : Set (V₁ ⊕ V₂)) :
    (gaussianCI (Matrix.fromBlocks S₁ 0 0 S₂)).Indep i j K ↔
      CIStatement.mkStmt i j K ∈ ciStatements Set.univ ∧
        ((∃ i₁ j₂, i = Sum.inl i₁ ∧ j = Sum.inr j₂) ∨
         (∃ i₂ j₁, i = Sum.inr i₂ ∧ j = Sum.inl j₁) ∨
         (∃ i₁ j₁, i = Sum.inl i₁ ∧ j = Sum.inl j₁ ∧
           (gaussianCI S₁).Indep i₁ j₁ {k₁ : V₁ | Sum.inl k₁ ∈ K}) ∨
         (∃ i₂ j₂, i = Sum.inr i₂ ∧ j = Sum.inr j₂ ∧
           (gaussianCI S₂).Indep i₂ j₂ {k₂ : V₂ | Sum.inr k₂ ∈ K})) := by
  have hBlkSymm : (Matrix.fromBlocks (S₁ : Matrix V₁ V₁ ℝ) 0 0 (S₂ : Matrix V₂ V₂ ℝ)).IsSymm := by
    ext r c
    rcases r with r₁ | r₂ <;> rcases c with c₁ | c₂ <;>
      simp [hS₁.isHermitian.isSymm.apply, hS₂.isHermitian.isSymm.apply]
  rw [gaussianCI_indep_iff hBlkSymm]
  refine and_congr_right fun hmem ↦ ?_
  rw [mem_ciStatements_mkStmt_iff] at hmem
  rcases hmem with ⟨hij, _, _, _, hiK, hjK⟩
  rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂
  · have hij₁ : i₁ ≠ j₁ := fun h ↦ hij (congr_arg Sum.inl h)
    have hmem₁ : CIStatement.mkStmt i₁ j₁ {k₁ : V₁ | Sum.inl k₁ ∈ K} ∈ ciStatements Set.univ := by
      rw [mem_ciStatements_mkStmt_iff]
      exact ⟨hij₁, mem_univ _, mem_univ _, subset_univ _, hiK, hjK⟩
    have hind₁ : (gaussianCI S₁).Indep i₁ j₁ {k₁ : V₁ | Sum.inl k₁ ∈ K} ↔
        covMinorDet S₁ i₁ j₁ {k₁ : V₁ | Sum.inl k₁ ∈ K} = 0 := by
      rw [gaussianCI_indep_iff hS₁.isHermitian.isSymm, and_iff_right hmem₁]
    rw [covMinorDet_fromBlocks_inl_inl hS₂, ← hind₁]
    simp
  · exact ⟨fun _ ↦ Or.inl ⟨i₁, j₂, rfl, rfl⟩,
      fun _ ↦ covMinorDet_fromBlocks_inl_inr S₁ S₂ i₁ j₂ K⟩
  · have htr : (covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inr i₂) (Sum.inl j₁) K)ᵀ =
        covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inl j₁) (Sum.inr i₂) K := by
      ext r c
      simp [hBlkSymm.apply]
    refine ⟨fun _ ↦ Or.inr (Or.inl ⟨i₂, j₁, rfl, rfl⟩), fun _ ↦ ?_⟩
    unfold covMinorDet
    rw [← detR_transpose (covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inr i₂) (Sum.inl j₁) K), htr]
    exact covMinorDet_fromBlocks_inl_inr S₁ S₂ j₁ i₂ K
  · have hij₂ : i₂ ≠ j₂ := fun h ↦ hij (congr_arg Sum.inr h)
    have hmem₂ : CIStatement.mkStmt i₂ j₂ {k₂ : V₂ | Sum.inr k₂ ∈ K} ∈ ciStatements Set.univ := by
      rw [mem_ciStatements_mkStmt_iff]
      exact ⟨hij₂, mem_univ _, mem_univ _, subset_univ _, hiK, hjK⟩
    let e : V₂ ⊕ V₁ ≃ V₁ ⊕ V₂ := Equiv.sumComm V₂ V₁
    have hswap_det :
        covMinorDet (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inr i₂) (Sum.inr j₂) K = 0 ↔
        covMinorDet (Matrix.fromBlocks S₂ 0 0 S₁) (Sum.inl i₂) (Sum.inl j₂) (e ⁻¹' K) = 0 := by
      let eqK : Option (e ⁻¹' K) ≃ Option K :=
        { toFun := Option.map fun k ↦ ⟨e k.1, k.2⟩
          invFun := Option.map fun k ↦ ⟨e.symm k.1, by simp [e]⟩
          left_inv := fun x ↦ by rcases x with _ | ⟨k, hk⟩ <;> simp [e]
          right_inv := fun x ↦ by rcases x with _ | ⟨k, hk⟩ <;> simp [e] }
      have hsub' : (covMinor (Matrix.fromBlocks S₁ 0 0 S₂) (Sum.inr i₂) (Sum.inr j₂) K).submatrix
          eqK eqK =
          covMinor (Matrix.fromBlocks S₂ 0 0 S₁) (Sum.inl i₂) (Sum.inl j₂) (e ⁻¹' K) := by
        ext r c
        rcases r with _ | ⟨k₁ | k₂, hk⟩ <;> rcases c with _ | ⟨l₁ | l₂, hl⟩ <;>
          simp [eqK, covMinor, e, Matrix.fromBlocks]
      unfold covMinorDet
      rw [← detR_submatrix_equiv_self eqK, hsub']
    have heK : {k₂ : V₂ | Sum.inl k₂ ∈ e ⁻¹' K} = {k₂ : V₂ | Sum.inr k₂ ∈ K} := by
      ext k₂; simp [e]
    have hind₂ : (gaussianCI S₂).Indep i₂ j₂ {k₂ : V₂ | Sum.inr k₂ ∈ K} ↔
        covMinorDet S₂ i₂ j₂ {k₂ : V₂ | Sum.inr k₂ ∈ K} = 0 := by
      rw [gaussianCI_indep_iff hS₂.isHermitian.isSymm, and_iff_right hmem₂]
    rw [hswap_det, covMinorDet_fromBlocks_inl_inl hS₁, heK, ← hind₂]
    simp

end GaussianModel

end Papers.arxiv_2303_06668
