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
public import Papers.arxiv_2306_00285.GramRankAndLCD
public import Papers.arxiv_2306_00285.MatrixMinors
public import Papers.arxiv_2306_00285.Preliminaries

/-!
# Linear Codes with Arbitrary Hull Dimension (`arXiv:2306.00285v1`, Section 3)

Formalization of Section 3 (*Arbitrary Hull dimension*, lines 214–298, excluding the asymptotic
Gilbert–Varshamov block-code theorems formalized separately) of Maouche Youcef's paper
*Linear codes with arbitrary dimensional hull and pure LCD code* (`arXiv:2306.00285v1`) on
canonical `TauCeti.LinearCode F ι` and `Matrix` carriers under standard Lean axioms.

## Source correspondence (`main.tex`, Section 3)

* Lemma 3.1 (`\label{lemma1}`, lines 218–233): `mul_transpose_mul_diagonal_eq_add`,
  `mul_transpose_mul_diagonal_eq_add_diagonal`, `mul_transpose_mul_diagonal_eq_add_single`,
  `hullDim_le_unitDiagScale_add_one_of_eq_one_of_ne`,
  `hullDim_unitDiagScale_le_add_one_of_eq_one_of_ne`,
  `hullDim_unitDiagScale_bounds_of_eq_one_of_ne`,
  `abs_hullDim_unitDiagScale_sub_le_one_of_eq_one_of_ne`,
  `natAbs_hullDim_unitDiagScale_sub_le_one_of_eq_one_of_ne`,
  `hullDim_unitDiagScale_update_one_bounds`, `hullDim_unitDiagScale_one_fromCols_bounds`.
* Lemma 3.2 (`\label{lemma2}`, lines 235–245): `exists_unitDiagScale_hullDim_eq_sub_one`,
  `exists_unitDiagScale_hullDim_eq_sub_one_nat`, `exists_isMonomialEquivalent_hullDim_eq_sub_one`.
* Theorem 3.3 (`\label{theorm31}`, lines 248–254) & Corollary 3.4 (`\label{corollaryself}`,
  lines 257–259): `exists_unitDiagScale_hullDim_eq`, `exists_isMonomialEquivalent_hullDim_eq`,
  `exists_unitDiagScale_hullDim_eq_of_isSelfOrthogonal`,
  `exists_isMonomialEquivalent_hullDim_eq_of_isSelfOrthogonal`,
  `exists_unitDiagScale_hullDim_eq_of_isSelfDual`,
  `exists_isMonomialEquivalent_hullDim_eq_of_isSelfDual`.
* Self-orthogonal distance bounds: `two_le_hammingNorm_of_isSelfOrthogonal`,
  `two_le_hammingMinDist_of_isSelfOrthogonal`.
* Proposition 3.7 (lines 276–278) & Corollary 3.8 (lines 282–284): `cssEAQECC_parameters`,
  `cssEAQECC_euclideanDual_parameters`, `exists_eaqecc_of_linearCode`,
  `exists_unitDiagScale_cssEAQECC_of_le_hullDim`, `exists_eaqecc_of_le_hullDim`,
  `exists_eaqecc_of_one_le_le_hullDim`.
* Example 3.9 (lines 286–296) & witness: `example39Matrix`, `example39Code`, `example39Units0`..`3`,
  `example39_hullDim_unitDiagScale`, `arbitraryHull_nonvacuity_witness`.

## Formalization Notes

* Lemma 3.1 (`main.tex:219`): states $q > 3$ and $G = [I_k : P]$ with $i \le k$; the bound holds
  over any field $F$, for any code $\mathcal{C}$, and at any coordinate $i_0$.
* Lemma 3.2 (`main.tex:236`): requires $1 \le h$ (`exists_unitDiagScale_hullDim_eq_sub_one`); at
  $h = 0$, truncated `ℕ` subtraction $0 - 1 = 0$ holds via $a = 1$
  (`exists_unitDiagScale_hullDim_eq_sub_one_nat`).
* Theorem 3.3 (`main.tex:250`): prints $\dim(\mathrm{Hull}(\mathcal{C}_j)) = h$ for $= j$.
* Corollary 3.8 (`main.tex:283`): states $1 \le l \le h$ (`exists_eaqecc_of_one_le_le_hullDim`),
  and the construction also holds for $l = 0$ (`exists_eaqecc_of_le_hullDim`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00285

open scoped Matrix

/-! ### 1. Matrix rank helpers and Lemma 3.1 (Single-coordinate scaling hull change $\le 1$) -/

section SingleCoordinateScaling

variable {F ι κ μ : Type*} [Field F]

private theorem rank_mul_le_right [Fintype κ] [Fintype ι]
    (A : Matrix μ κ F) (B : Matrix κ ι F) : (A * B).rank ≤ B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul,
    LinearMap.range_comp B.mulVecLin A.mulVecLin]
  exact Submodule.finrank_map_le A.mulVecLin (LinearMap.range B.mulVecLin)

private theorem rank_mul_le_left [Fintype κ] [Fintype ι]
    (A : Matrix μ κ F) (B : Matrix κ ι F) : (A * B).rank ≤ A.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin)

/-- Every linear code `C : TauCeti.LinearCode F ι` admits an information-set generator matrix
`G : Matrix s ι F` with linearly independent rows whose `s × s` restriction is the identity. -/
theorem exists_systematic_isGeneratorMatrix_of_isInformationSet
    {C : TauCeti.LinearCode F ι} {s : Set ι} [Fintype s] [DecidableEq s]
    (hs : TauCeti.IsInformationSet C s) :
    ∃ G : Matrix s ι F, C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
      ∀ r₁ r₂ : s, G r₁ r₂.1 = (1 : Matrix s s F) r₁ r₂ := by
  let b : Module.Basis s F C := (Pi.basisFun F s).map hs.equiv.symm
  let G : Matrix s ι F := Matrix.of fun r ↦ (b r : ι → F)
  refine ⟨G, TauCeti.LinearCode.isGeneratorMatrix_of_basis b,
    TauCeti.LinearCode.linearIndependent_row_of_basis b, fun r₁ r₂ ↦ ?_⟩
  change (hs.equiv.symm (Pi.basisFun F s r₁) : ι → F) r₂.1 = (1 : Matrix s s F) r₁ r₂
  rw [hs.equiv_symm_apply, Pi.basisFun_apply]
  by_cases h : r₁ = r₂
  · subst h; simp
  · simp [h, Ne.symm h]

variable [Fintype ι]

/-- Universal Gram-matrix identity under right multiplication by a diagonal matrix:
$(G\,\mathrm{diag}(a))(G\,\mathrm{diag}(a))^T = G G^T + G\,\mathrm{diag}(a^2 - 1)\,G^T$. -/
theorem mul_transpose_mul_diagonal_eq_add [DecidableEq ι] (G : Matrix κ ι F) (a : ι → Fˣ) :
    (G * Matrix.diagonal fun j ↦ (a j : F)) * (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ =
      G * Gᵀ + G * Matrix.diagonal (fun j ↦ (a j : F) ^ 2 - 1) * Gᵀ := by
  have hdiag : (Matrix.diagonal fun j ↦ (a j : F)) * Matrix.diagonal (fun j ↦ (a j : F)) =
      1 + Matrix.diagonal (fun j ↦ (a j : F) ^ 2 - 1) := by
    ext i j; by_cases h : i = j <;> simp [h, sq]
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc G,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_assoc]

/-- **Systematic Gram-matrix diagonal perturbation formula** (`main.tex:224–225`): if `G` satisfies
`G r₁ (f r₂) = (1 : Matrix κ κ F) r₁ r₂` along `f : κ → ι`, and `a : ι → Fˣ` equals `1` outside
the range of `f`, then `(G * diag(a)) * (G * diag(a))ᵀ = G * Gᵀ + diag(a (f r)^2 - 1)`. -/
theorem mul_transpose_mul_diagonal_eq_add_diagonal [DecidableEq κ] [DecidableEq ι]
    (G : Matrix κ ι F) (f : κ → ι) (hsys : ∀ r₁ r₂ : κ, G r₁ (f r₂) = (1 : Matrix κ κ F) r₁ r₂)
    (a : ι → Fˣ) (ha : ∀ j : ι, (∀ r : κ, j ≠ f r) → a j = 1) :
    (G * Matrix.diagonal fun j ↦ (a j : F)) * (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ =
      G * Gᵀ + Matrix.diagonal fun r : κ ↦ (a (f r) : F) ^ 2 - 1 := by
  have hf_inj : Function.Injective f := fun r₁ r₂ hfr ↦ by
    have h1 : G r₁ (f r₂) = 1 := by rw [← hfr, hsys r₁ r₁, Matrix.one_apply_eq]
    rw [hsys r₁ r₂] at h1
    by_contra hne
    rw [Matrix.one_apply_ne hne] at h1
    exact zero_ne_one h1
  let emb : κ ↪ ι := ⟨f, hf_inj⟩
  exact mul_diagonal_mul_transpose_eq_add_diagonal_of_submatrix_eq_one
    (G := G) (e := emb) (by ext r₁ r₂; exact hsys r₁ r₂)
    fun j hj ↦ congrArg Units.val (ha j fun r h ↦ hj ⟨r, h.symm⟩)

/-- Single-coordinate Gram-matrix perturbation identity for `a : ι → Fˣ` equal to `1` outside
`i₀ : ι`. -/
theorem mul_transpose_mul_diagonal_eq_add_single [DecidableEq ι]
    (G : Matrix κ ι F) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    (G * Matrix.diagonal fun i ↦ (a i : F)) * (G * Matrix.diagonal fun i ↦ (a i : F))ᵀ =
      G * Gᵀ + G * Matrix.diagonal (Pi.single i₀ ((a i₀ : F) ^ 2 - 1)) * Gᵀ := by
  rw [mul_transpose_mul_diagonal_eq_add,
    show (fun j ↦ (a j : F) ^ 2 - 1) = Pi.single i₀ ((a i₀ : F) ^ 2 - 1) from
      funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj, ha j]]

/-- **Lemma 3.1 (lower hull bound)** (`\label{lemma1}`, `main.tex:218–233`):
if `a : ι → Fˣ` equals `1` outside `i₀ : ι`, then `C.hullDim ≤ (C.unitDiagScale a).hullDim + 1`. -/
theorem hullDim_le_unitDiagScale_add_one_of_eq_one_of_ne
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    C.hullDim ≤ (C.unitDiagScale a).hullDim + 1 := by
  classical
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hrankG := rank_mul_transpose_eq_of_isGeneratorMatrix hG hli
  have hrankG' := rank_mul_transpose_eq_of_isGeneratorMatrix
    (isGeneratorMatrix_mul_diagonal_units hG a)
    ((Matrix.linearIndependent_row_mul_diagonal_units_iff G a).mpr hli)
  rw [Submodule.finrank_unitDiagScale] at hrankG'
  have hpert : (G * Matrix.diagonal (Pi.single i₀ ((a i₀ : F) ^ 2 - 1)) * Gᵀ).rank ≤ 1 :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_diagonal_single_le _ _))
  have hrank_le : ((G * Matrix.diagonal fun i ↦ (a i : F)) *
      (G * Matrix.diagonal fun i ↦ (a i : F))ᵀ).rank ≤ (G * Gᵀ).rank + 1 := by
    rw [mul_transpose_mul_diagonal_eq_add_single G i₀ a ha]
    exact (rank_add_le (G * Gᵀ) _).trans (Nat.add_le_add_left hpert _)
  have hhull₁ := C.hullDim_le_finrank
  have hhull₂ : (C.unitDiagScale a).hullDim ≤ Module.finrank F C := by
    simpa only [Submodule.finrank_unitDiagScale] using (C.unitDiagScale a).hullDim_le_finrank
  omega

/-- **Lemma 3.1 (upper hull bound)** (`\label{lemma1}`, `main.tex:218–233`):
if `a : ι → Fˣ` equals `1` outside `i₀ : ι`, then `(C.unitDiagScale a).hullDim ≤ C.hullDim + 1`. -/
theorem hullDim_unitDiagScale_le_add_one_of_eq_one_of_ne
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    (C.unitDiagScale a).hullDim ≤ C.hullDim + 1 := by
  simpa only [Submodule.unitDiagScale_mul, mul_inv_cancel, Submodule.unitDiagScale_one] using
    hullDim_le_unitDiagScale_add_one_of_eq_one_of_ne (C.unitDiagScale a) i₀ a⁻¹
      fun i hi ↦ by simp [ha i hi]

/-- **Lemma 3.1** (`\label{lemma1}`, `main.tex:218–233`):
if `a : ι → Fˣ` differs from `1` in at most coordinate `i₀ : ι`, then
`C.hullDim - 1 ≤ (C.unitDiagScale a).hullDim ≤ C.hullDim + 1`. -/
theorem hullDim_unitDiagScale_bounds_of_eq_one_of_ne
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    C.hullDim - 1 ≤ (C.unitDiagScale a).hullDim ∧
      C.hullDim ≤ (C.unitDiagScale a).hullDim + 1 ∧
      (C.unitDiagScale a).hullDim ≤ C.hullDim + 1 := by
  have h1 := hullDim_le_unitDiagScale_add_one_of_eq_one_of_ne C i₀ a ha
  have h2 := hullDim_unitDiagScale_le_add_one_of_eq_one_of_ne C i₀ a ha
  exact ⟨by omega, h1, h2⟩

/-- Integer absolute-difference form of **Lemma 3.1**:
`|((C.unitDiagScale a).hullDim : ℤ) - (C.hullDim : ℤ)| ≤ 1`. -/
theorem abs_hullDim_unitDiagScale_sub_le_one_of_eq_one_of_ne
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    |((C.unitDiagScale a).hullDim : ℤ) - (C.hullDim : ℤ)| ≤ 1 := by
  obtain ⟨_, h1, h2⟩ := hullDim_unitDiagScale_bounds_of_eq_one_of_ne C i₀ a ha
  rw [abs_le]; omega

/-- `Int.natAbs` form of **Lemma 3.1**:
`(((C.unitDiagScale a).hullDim : ℤ) - (C.hullDim : ℤ)).natAbs ≤ 1`. -/
theorem natAbs_hullDim_unitDiagScale_sub_le_one_of_eq_one_of_ne
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (a : ι → Fˣ) (ha : ∀ i ≠ i₀, a i = 1) :
    (((C.unitDiagScale a).hullDim : ℤ) - (C.hullDim : ℤ)).natAbs ≤ 1 := by
  obtain ⟨_, h1, h2⟩ := hullDim_unitDiagScale_bounds_of_eq_one_of_ne C i₀ a ha
  omega

/-- **Lemma 3.1** specialized to a single-coordinate update `Function.update 1 i₀ α`. -/
theorem hullDim_unitDiagScale_update_one_bounds [DecidableEq ι]
    (C : TauCeti.LinearCode F ι) (i₀ : ι) (α : Fˣ) :
    C.hullDim - 1 ≤ (C.unitDiagScale (Function.update 1 i₀ α)).hullDim ∧
      C.hullDim ≤ (C.unitDiagScale (Function.update 1 i₀ α)).hullDim + 1 ∧
      (C.unitDiagScale (Function.update 1 i₀ α)).hullDim ≤ C.hullDim + 1 :=
  hullDim_unitDiagScale_bounds_of_eq_one_of_ne C i₀ (Function.update 1 i₀ α) fun i hi ↦ by
    simp [hi]

/-- **Lemma 3.1 (systematic generator matrix `G = [I_k : P]` form)** (`\label{lemma1}`,
`main.tex:218–233`): for a linear code `C : TauCeti.LinearCode F (κ ⊕ ν)` with systematic generator
matrix `G = Matrix.fromCols (1 : Matrix κ κ F) P` and any single systematic coordinate `i : κ`
scaled by `α : Fˣ`, `C.hullDim - 1 ≤ (C.unitDiagScale a).hullDim ≤ C.hullDim + 1`. -/
theorem hullDim_unitDiagScale_one_fromCols_bounds
    {ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq κ]
    {C : TauCeti.LinearCode F (κ ⊕ ν)} {P : Matrix κ ν F}
    (hG : C.IsGeneratorMatrix (Matrix.fromCols (1 : Matrix κ κ F) P)) (i : κ) (α : Fˣ) :
    C.hullDim - 1 ≤
        (C.unitDiagScale (Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ))).hullDim ∧
      C.hullDim ≤
        (C.unitDiagScale (Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ))).hullDim +
          1 ∧
      (C.unitDiagScale (Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ))).hullDim ≤
        C.hullDim + 1 := by
  classical
  let G := Matrix.fromCols (1 : Matrix κ κ F) P
  let a : κ ⊕ ν → Fˣ := Sum.elim (Function.update (1 : κ → Fˣ) i α) (1 : ν → Fˣ)
  change C.hullDim - 1 ≤ (C.unitDiagScale a).hullDim ∧
    C.hullDim ≤ (C.unitDiagScale a).hullDim + 1 ∧ (C.unitDiagScale a).hullDim ≤ C.hullDim + 1
  have hli := Matrix.linearIndependent_row_one_fromCols P
  have hgram := mul_transpose_mul_diagonal_eq_add_diagonal G Sum.inl
    (fun r₁ r₂ ↦ by simp [G]) a fun j hj ↦ match j with
      | Sum.inl r => False.elim (hj r rfl)
      | Sum.inr _ => rfl
  rw [show (fun r : κ ↦ (a (Sum.inl r) : F) ^ 2 - 1) = Pi.single i ((α : F) ^ 2 - 1) from
    funext fun r ↦ by by_cases hr : r = i <;> simp [a, hr]] at hgram
  have hrank_le : ((G * Matrix.diagonal fun j ↦ (a j : F)) *
      (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ).rank ≤ (G * Gᵀ).rank + 1 :=
    hgram ▸ rank_add_diagonal_single_le (G * Gᵀ) i ((α : F) ^ 2 - 1)
  have hle_rank : (G * Gᵀ).rank ≤ ((G * Matrix.diagonal fun j ↦ (a j : F)) *
      (G * Matrix.diagonal fun j ↦ (a j : F))ᵀ).rank + 1 :=
    hgram ▸ rank_le_add_diagonal_single (G * Gᵀ) i ((α : F) ^ 2 - 1)
  dsimp only [G] at hrank_le hle_rank
  have hG_rank := rank_mul_transpose_eq_of_isGeneratorMatrix hG hli
  have hGa_rank := rank_mul_transpose_eq_of_isGeneratorMatrix
    (isGeneratorMatrix_mul_diagonal_units hG a)
    ((Matrix.linearIndependent_row_mul_diagonal_units_iff G a).mpr hli)
  rw [Submodule.finrank_unitDiagScale] at hGa_rank
  have hhull₁ := C.hullDim_le_finrank
  have hhull₂ : (C.unitDiagScale a).hullDim ≤ Module.finrank F C := by
    simpa only [Submodule.finrank_unitDiagScale] using (C.unitDiagScale a).hullDim_le_finrank
  exact ⟨by omega, by omega, by omega⟩

end SingleCoordinateScaling

/-! ### 2. Theorem 2.5, Lemma 3.2, Theorem 3.3, and Corollary 3.4 -/

section ArbitraryHullConstruction

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

/-- Hull-dimension form of **Theorem 2.5**: over any finite field `F` with `3 < Fintype.card F`,
every linear code `C` admits `a : ι → Fˣ` with `(C.unitDiagScale a).hullDim = 0`. -/
theorem exists_unitDiagScale_hullDim_eq_zero
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) :
    ∃ a : ι → Fˣ, (C.unitDiagScale a).hullDim = 0 := by
  obtain ⟨a, ha⟩ := exists_unitDiagScale_isLCD hF C
  exact ⟨a, ha.hullDim_eq_zero⟩

private theorem exists_le_and_eq_of_step_le_add_one
    {f : ℕ → ℕ} {m j : ℕ} (hstep : ∀ t < m, f t ≤ f (t + 1) + 1)
    (hm : f m ≤ j) (h0 : j ≤ f 0) : ∃ t ≤ m, f t = j := by
  induction m with
  | zero => exact ⟨0, le_rfl, le_antisymm hm h0⟩
  | succ m ih =>
    by_cases hjm : f m ≤ j
    · obtain ⟨t, htm, hft⟩ := ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)) hjm
      exact ⟨t, Nat.le_succ_of_le htm, hft⟩
    · have hlast := hstep m (Nat.lt_succ_self m)
      exact ⟨m + 1, le_rfl, by omega⟩

/-- **Lemma 3.2** (`\label{lemma2}`, `main.tex:235–245`): over any finite field `F` with
`3 < Fintype.card F`, if `1 ≤ C.hullDim`, then there exists `a : ι → Fˣ` such that
`(C.unitDiagScale a).hullDim = C.hullDim - 1`. -/
theorem exists_unitDiagScale_hullDim_eq_sub_one
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : 1 ≤ C.hullDim) :
    ∃ a : ι → Fˣ, (C.unitDiagScale a).hullDim = C.hullDim - 1 := by
  classical
  obtain ⟨a, ha0⟩ := exists_unitDiagScale_hullDim_eq_zero hF C
  let m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let u : ℕ → ι → Fˣ := fun t i ↦ if (e.symm i).1 < t then a i else 1
  have hstep : ∀ t < m,
      (C.unitDiagScale (u t)).hullDim ≤ (C.unitDiagScale (u (t + 1))).hullDim + 1 := by
    intro t ht
    let w : ι → Fˣ := fun i ↦ if i = e ⟨t, ht⟩ then a i else 1
    have hu_succ : u (t + 1) = u t * w := by
      ext i; by_cases hi : i = e ⟨t, ht⟩
      · subst hi; simp [u, w]
      · have hfin : e.symm i ≠ ⟨t, ht⟩ := fun h ↦ hi (by rw [← h, e.apply_symm_apply])
        have hne : (e.symm i).1 ≠ t := fun hval ↦ hfin (Fin.ext hval)
        simp [u, w, hi, (by omega : (e.symm i).1 < t + 1 ↔ (e.symm i).1 < t)]
    rw [hu_succ, ← Submodule.unitDiagScale_mul]
    exact hullDim_le_unitDiagScale_add_one_of_eq_one_of_ne
      (C.unitDiagScale (u t)) (e ⟨t, ht⟩) w fun i hi ↦ by simp [w, hi]
  have hf0 : (C.unitDiagScale (u 0)).hullDim = C.hullDim := by
    rw [show u 0 = 1 from funext fun i ↦ by simp [u], Submodule.unitDiagScale_one]
  have hfm : (C.unitDiagScale (u m)).hullDim = 0 := by
    rw [show u m = a from funext fun i ↦ by simp [u, (e.symm i).2], ha0]
  obtain ⟨t, -, hft⟩ :=
    exists_le_and_eq_of_step_le_add_one (f := fun t ↦ (C.unitDiagScale (u t)).hullDim)
      (j := C.hullDim - 1) hstep (by omega) (by omega)
  exact ⟨u t, hft⟩

/-- **Lemma 3.2 (`ℕ`-subtraction form)** (`\label{lemma2}`, `main.tex:235–245`): over any finite
field `F` with `3 < Fintype.card F` and any linear code `C` (using `a = 1` when `C.hullDim = 0`),
there exists `a : ι → Fˣ` such that `(C.unitDiagScale a).hullDim = C.hullDim - 1`. -/
theorem exists_unitDiagScale_hullDim_eq_sub_one_nat
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) :
    ∃ a : ι → Fˣ, (C.unitDiagScale a).hullDim = C.hullDim - 1 := by
  by_cases h0 : C.hullDim = 0
  · exact ⟨1, by rw [Submodule.unitDiagScale_one, h0]⟩
  · exact exists_unitDiagScale_hullDim_eq_sub_one hF (Nat.one_le_iff_ne_zero.mpr h0)

/-- Monomial-equivalence form of **Lemma 3.2** (`\label{lemma2}`, `main.tex:235–245`). -/
theorem exists_isMonomialEquivalent_hullDim_eq_sub_one
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : 1 ≤ C.hullDim) :
    ∃ C' : TauCeti.LinearCode F ι,
      TauCeti.IsMonomialEquivalent C C' ∧ C'.hullDim = C.hullDim - 1 := by
  obtain ⟨a, ha⟩ := exists_unitDiagScale_hullDim_eq_sub_one hF hC
  exact ⟨C.unitDiagScale a, C.isMonomialEquivalent_unitDiagScale a, ha⟩

private theorem exists_unitDiagScale_hullDim_eq_sub
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) :
    ∀ k ≤ C.hullDim, ∃ a : ι → Fˣ, (C.unitDiagScale a).hullDim = C.hullDim - k
  | 0, _ => ⟨1, by simp⟩
  | k + 1, hk => by
    obtain ⟨a₁, ha₁⟩ := exists_unitDiagScale_hullDim_eq_sub hF C k (Nat.le_of_succ_le hk)
    have hpos : 1 ≤ (C.unitDiagScale a₁).hullDim := by omega
    obtain ⟨a₂, ha₂⟩ := exists_unitDiagScale_hullDim_eq_sub_one hF hpos
    exact ⟨a₁ * a₂, by rw [← Submodule.unitDiagScale_mul, ha₂, ha₁]; omega⟩

/-- **Theorem 3.3** (`\label{theorm31}`, `main.tex:248–254`): over any finite field `F` with
`3 < Fintype.card F`, for any linear code `C` and any `j ≤ C.hullDim`, there exists `a : ι → Fˣ`
with `(C.unitDiagScale a).hullDim = j` preserving dimension and minimum Hamming distance. -/
theorem exists_unitDiagScale_hullDim_eq [DecidableEq F]
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) {j : ℕ} (hj : j ≤ C.hullDim) :
    ∃ a : ι → Fˣ,
      (C.unitDiagScale a).hullDim = j ∧
        Module.finrank F (C.unitDiagScale a) = Module.finrank F C ∧
        ((C.unitDiagScale a : Set (ι → F))).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨a, ha⟩ := exists_unitDiagScale_hullDim_eq_sub hF C (C.hullDim - j) (Nat.sub_le _ _)
  exact ⟨a, by omega, C.finrank_unitDiagScale a, C.hammingMinDist_unitDiagScale a⟩

/-- Monomial-equivalence form of **Theorem 3.3** (`\label{theorm31}`, `main.tex:248–254`). -/
theorem exists_isMonomialEquivalent_hullDim_eq [DecidableEq F]
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) {j : ℕ} (hj : j ≤ C.hullDim) :
    ∃ C' : TauCeti.LinearCode F ι,
      TauCeti.IsMonomialEquivalent C C' ∧ C'.hullDim = j ∧
        Module.finrank F C' = Module.finrank F C ∧
        (C' : Set (ι → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist := by
  obtain ⟨a, hdim_hull, hdim, hdist⟩ := exists_unitDiagScale_hullDim_eq hF C hj
  exact ⟨C.unitDiagScale a, C.isMonomialEquivalent_unitDiagScale a, hdim_hull, hdim, hdist⟩

/-- **Corollary 3.4 (self-orthogonal case, unit-scaling form)** (`\label{corollaryself}`,
`main.tex:257–259`). -/
theorem exists_unitDiagScale_hullDim_eq_of_isSelfOrthogonal [DecidableEq F]
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : C.IsSelfOrthogonal)
    {j : ℕ} (hj : j ≤ Module.finrank F C) :
    ∃ a : ι → Fˣ,
      (C.unitDiagScale a).hullDim = j ∧
        Module.finrank F (C.unitDiagScale a) = Module.finrank F C ∧
        ((C.unitDiagScale a : Set (ι → F))).hammingMinDist = (C : Set (ι → F)).hammingMinDist :=
  exists_unitDiagScale_hullDim_eq hF C (by rwa [hC.hullDim_eq_finrank])

/-- **Corollary 3.4 (self-orthogonal case, monomial-equivalence form)** (`\label{corollaryself}`,
`main.tex:257–259`). -/
theorem exists_isMonomialEquivalent_hullDim_eq_of_isSelfOrthogonal [DecidableEq F]
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : C.IsSelfOrthogonal)
    {j : ℕ} (hj : j ≤ Module.finrank F C) :
    ∃ C' : TauCeti.LinearCode F ι,
      TauCeti.IsMonomialEquivalent C C' ∧ C'.hullDim = j ∧
        Module.finrank F C' = Module.finrank F C ∧
        (C' : Set (ι → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist :=
  exists_isMonomialEquivalent_hullDim_eq hF C (by rwa [hC.hullDim_eq_finrank])

/-- **Corollary 3.4 (self-dual case, unit-scaling form)** (`\label{corollaryself}`,
`main.tex:257–259`). -/
theorem exists_unitDiagScale_hullDim_eq_of_isSelfDual [DecidableEq F]
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : C.IsSelfDual)
    {j : ℕ} (hj : j ≤ Module.finrank F C) :
    ∃ a : ι → Fˣ,
      (C.unitDiagScale a).hullDim = j ∧
        Module.finrank F (C.unitDiagScale a) = Module.finrank F C ∧
        ((C.unitDiagScale a : Set (ι → F))).hammingMinDist = (C : Set (ι → F)).hammingMinDist :=
  exists_unitDiagScale_hullDim_eq_of_isSelfOrthogonal hF hC.isSelfOrthogonal hj

/-- **Corollary 3.4 (self-dual case, monomial-equivalence form)** (`\label{corollaryself}`,
`main.tex:257–259`). -/
theorem exists_isMonomialEquivalent_hullDim_eq_of_isSelfDual [DecidableEq F]
    (hF : 3 < Fintype.card F) {C : TauCeti.LinearCode F ι} (hC : C.IsSelfDual)
    {j : ℕ} (hj : j ≤ Module.finrank F C) :
    ∃ C' : TauCeti.LinearCode F ι,
      TauCeti.IsMonomialEquivalent C C' ∧ C'.hullDim = j ∧
        Module.finrank F C' = Module.finrank F C ∧
        (C' : Set (ι → F)).hammingMinDist = (C : Set (ι → F)).hammingMinDist :=
  exists_isMonomialEquivalent_hullDim_eq_of_isSelfOrthogonal hF hC.isSelfOrthogonal hj

end ArbitraryHullConstruction

/-! ### 3. Self-Orthogonal Minimum Hamming Distance Lower Bounds -/

section SelfOrthogonalMinDist

variable {F ι : Type*} [Field F]

/-- Every nonzero codeword of a self-orthogonal linear code over a field has Hamming weight at
least `2`. -/
theorem two_le_hammingNorm_of_isSelfOrthogonal [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} (hSO : C.IsSelfOrthogonal)
    {x : ι → F} (hx : x ∈ C) (hx0 : x ≠ 0) : 2 ≤ hammingNorm x := by
  by_contra hlt
  have hpos := hammingNorm_pos_iff.mpr hx0
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by change hammingNorm x = 1; omega)
  have hmem : i₀ ∈ Finset.univ.filter (fun i : ι ↦ x i ≠ 0) :=
    hi₀ ▸ Finset.mem_singleton_self i₀
  have hxi₀ : x i₀ ≠ 0 := (Finset.mem_filter.mp hmem).2
  have hx_eq_zero : ∀ i ≠ i₀, x i = 0 := fun i hi ↦ by
    by_contra hne
    exact hi (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
  have hdot : x ⬝ᵥ x = x i₀ * x i₀ := by
    change ∑ i : ι, x i * x i = x i₀ * x i₀
    exact Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hx_eq_zero i hi, zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ i₀)))
  have hzero : x ⬝ᵥ x = 0 := Submodule.isSelfOrthogonal_iff.mp hSO x hx x hx
  exact hxi₀ (mul_self_eq_zero.mp (hdot ▸ hzero))

/-- Every nonzero self-orthogonal linear code over a field has minimum Hamming distance at least
`2`. -/
theorem two_le_hammingMinDist_of_isSelfOrthogonal [Fintype ι] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) (hSO : C.IsSelfOrthogonal) :
    2 ≤ (C : Set (ι → F)).hammingMinDist := by
  have hne : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  exact (Set.le_hammingMinDist_iff_hammingNorm (E := C.toAddSubgroup) hne).mpr
    fun _ hx hx0 ↦ two_le_hammingNorm_of_isSelfOrthogonal hSO hx hx0

end SelfOrthogonalMinDist

/-! ### 4. Proposition 3.7 and Corollary 3.8 (Entanglement-Assisted Quantum Codes) -/

section EAQECC

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- **Proposition 3.7 (explicit CSS EAQECC form)** (`main.tex:276–278`): `TauCeti.cssEAQECC C` is an
`[[n, k - dim(Hull(C)), d; n - k - dim(Hull(C))]]` EAQECC, which is MDS iff `C` is MDS. -/
theorem cssEAQECC_parameters (C : TauCeti.LinearCode F ι) :
    TauCeti.eaqeccLogicalDim (TauCeti.cssEAQECC C) = Module.finrank F C - C.hullDim ∧
      TauCeti.eaqeccEbits (TauCeti.cssEAQECC C) =
        Fintype.card ι - Module.finrank F C - C.hullDim ∧
      TauCeti.eaqeccMinDist (TauCeti.cssEAQECC C) = (C : Set (ι → F)).hammingMinDist ∧
      (TauCeti.IsEAQECCMDS (TauCeti.cssEAQECC C) ↔ TauCeti.IsMDS C) :=
  ⟨TauCeti.eaqeccLogicalDim_cssEAQECC C, TauCeti.eaqeccEbits_cssEAQECC C,
    TauCeti.eaqeccMinDist_cssEAQECC C, TauCeti.isEAQECCMDS_cssEAQECC_iff C⟩

/-- **Proposition 3.7 (dual CSS EAQECC form)** (`main.tex:276–278`):
`TauCeti.cssEAQECC C.euclideanDual` is an `[[n, n - k - dim(Hull(C)), d^⊥; k - dim(Hull(C))]]`
EAQECC. -/
theorem cssEAQECC_euclideanDual_parameters (C : TauCeti.LinearCode F ι) :
    TauCeti.eaqeccLogicalDim (TauCeti.cssEAQECC C.euclideanDual) =
        Fintype.card ι - Module.finrank F C - C.hullDim ∧
      TauCeti.eaqeccEbits (TauCeti.cssEAQECC C.euclideanDual) =
        Module.finrank F C - C.hullDim ∧
      TauCeti.eaqeccMinDist (TauCeti.cssEAQECC C.euclideanDual) =
        (C.euclideanDual : Set (ι → F)).hammingMinDist ∧
      (TauCeti.IsEAQECCMDS (TauCeti.cssEAQECC C.euclideanDual) ↔
        TauCeti.IsMDS C.euclideanDual) := by
  have hdim := Submodule.finrank_add_finrank_euclideanDual C
  have h1 := TauCeti.eaqeccLogicalDim_cssEAQECC C.euclideanDual
  have h2 := TauCeti.eaqeccEbits_cssEAQECC C.euclideanDual
  rw [Submodule.hullDim_euclideanDual] at h1 h2
  refine ⟨?_, ?_, TauCeti.eaqeccMinDist_cssEAQECC C.euclideanDual,
    TauCeti.isEAQECCMDS_cssEAQECC_iff C.euclideanDual⟩ <;> omega

/-- **Proposition 3.7 (existential form)** (`main.tex:276–278`). -/
theorem exists_eaqecc_of_linearCode (C : TauCeti.LinearCode F ι) :
    ∃ S : Submodule F ((ι → F) × (ι → F)),
      TauCeti.eaqeccLogicalDim S = Module.finrank F C - C.hullDim ∧
        TauCeti.eaqeccEbits S = Fintype.card ι - Module.finrank F C - C.hullDim ∧
        TauCeti.eaqeccMinDist S = (C : Set (ι → F)).hammingMinDist ∧
        (TauCeti.IsMDS C → TauCeti.IsEAQECCMDS S) :=
  ⟨TauCeti.cssEAQECC C, TauCeti.eaqeccLogicalDim_cssEAQECC C, TauCeti.eaqeccEbits_cssEAQECC C,
    TauCeti.eaqeccMinDist_cssEAQECC C, TauCeti.IsMDS.isEAQECCMDS_cssEAQECC⟩

/-- **Corollary 3.8 (unit-scaling CSS form)** (`main.tex:282–284`): over any finite field `F` with
`3 < Fintype.card F`, for any linear code `C` and any `l ≤ C.hullDim`, there exists `a : ι → Fˣ`
giving both `[[n, k - l, d; n - k - l]]_q` and `[[n, n - k - l, d^⊥; k - l]]_q` CSS EAQECCs. -/
theorem exists_unitDiagScale_cssEAQECC_of_le_hullDim [Fintype F]
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) {l : ℕ} (hl : l ≤ C.hullDim) :
    ∃ a : ι → Fˣ,
      (C.unitDiagScale a).hullDim = l ∧
        TauCeti.eaqeccLogicalDim (TauCeti.cssEAQECC (C.unitDiagScale a)) =
          Module.finrank F C - l ∧
        TauCeti.eaqeccEbits (TauCeti.cssEAQECC (C.unitDiagScale a)) =
          Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist (TauCeti.cssEAQECC (C.unitDiagScale a)) =
          (C : Set (ι → F)).hammingMinDist ∧
        (TauCeti.IsEAQECCMDS (TauCeti.cssEAQECC (C.unitDiagScale a)) ↔ TauCeti.IsMDS C) ∧
        TauCeti.eaqeccLogicalDim (TauCeti.cssEAQECC (C.unitDiagScale a).euclideanDual) =
          Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccEbits (TauCeti.cssEAQECC (C.unitDiagScale a).euclideanDual) =
          Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist (TauCeti.cssEAQECC (C.unitDiagScale a).euclideanDual) =
          ((C.euclideanDual : Set (ι → F))).hammingMinDist ∧
        (TauCeti.IsEAQECCMDS (TauCeti.cssEAQECC (C.unitDiagScale a).euclideanDual) ↔
          TauCeti.IsMDS C.euclideanDual) := by
  obtain ⟨a, hhull, hdim, hdist⟩ := exists_unitDiagScale_hullDim_eq hF C hl
  have hdual_dim : Module.finrank F (C.unitDiagScale a).euclideanDual =
      Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (C.unitDiagScale a); omega
  have hdual_equiv := (C.isMonomialEquivalent_unitDiagScale a).euclideanDual
  have hle : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  refine ⟨a, hhull, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.eaqeccLogicalDim_cssEAQECC, hdim, hhull]
  · rw [TauCeti.eaqeccEbits_cssEAQECC, hdim, hhull]
  · rw [TauCeti.eaqeccMinDist_cssEAQECC, hdist]
  · rw [TauCeti.isEAQECCMDS_cssEAQECC_iff, (C.isMonomialEquivalent_unitDiagScale a).isMDS_iff]
  · rw [TauCeti.eaqeccLogicalDim_cssEAQECC, Submodule.hullDim_euclideanDual, hdual_dim, hhull]
  · rw [TauCeti.eaqeccEbits_cssEAQECC, Submodule.hullDim_euclideanDual, hdual_dim, hhull]; omega
  · rw [TauCeti.eaqeccMinDist_cssEAQECC, hdual_equiv.hammingMinDist_eq]
  · rw [TauCeti.isEAQECCMDS_cssEAQECC_iff, hdual_equiv.isMDS_iff]

/-- **Corollary 3.8 (existential EAQECC form, `l ≤ h`)** (`main.tex:282–284`). -/
theorem exists_eaqecc_of_le_hullDim [Fintype F]
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) {l : ℕ} (hl : l ≤ C.hullDim) :
    ∃ S : Submodule F ((ι → F) × (ι → F)),
      TauCeti.eaqeccLogicalDim S = Module.finrank F C - l ∧
        TauCeti.eaqeccEbits S = Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist S = (C : Set (ι → F)).hammingMinDist ∧
        (TauCeti.IsMDS C → TauCeti.IsEAQECCMDS S) := by
  obtain ⟨a, -, hlog, hebits, hdist, hmds, -⟩ :=
    exists_unitDiagScale_cssEAQECC_of_le_hullDim hF C hl
  exact ⟨TauCeti.cssEAQECC (C.unitDiagScale a), hlog, hebits, hdist, hmds.mpr⟩

/-- **Corollary 3.8 (positive-hull `1 ≤ l ≤ h` form)** (`main.tex:282–284`): over any finite
field `F` with `3 < Fintype.card F`, for any linear code `C` and `1 ≤ l` with `l ≤ C.hullDim`,
there exists an `[[n, k - l, d; n - k - l]]_q` EAQECC over `F`. -/
theorem exists_eaqecc_of_one_le_le_hullDim [Fintype F]
    (hF : 3 < Fintype.card F) (C : TauCeti.LinearCode F ι) {l : ℕ}
    (hl1 : 1 ≤ l) (hl : l ≤ C.hullDim) :
    ∃ S : Submodule F ((ι → F) × (ι → F)),
      TauCeti.eaqeccLogicalDim S = Module.finrank F C - l ∧
        TauCeti.eaqeccEbits S = Fintype.card ι - Module.finrank F C - l ∧
        TauCeti.eaqeccMinDist S = (C : Set (ι → F)).hammingMinDist ∧
        (TauCeti.IsMDS C → TauCeti.IsEAQECCMDS S) := by
  rcases l with _ | k
  · exact absurd hl1 (by decide)
  · exact exists_eaqecc_of_le_hullDim hF C hl

end EAQECC

/-! ### 5. Example 3.9 ($[7, 3, 2]$ Self-Orthogonal Code over $\mathbb{F}_5$) -/

section Example39

local instance instFactPrimeFiveEx39 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The $3 \times 7$ generator matrix $G$ over $\mathbb{F}_5$ from Example 3.9 (`main.tex:287`). -/
@[expose]
def example39Matrix : Matrix (Fin 3) (Fin 7) (ZMod 5) :=
  Matrix.of ![![1, 0, 0, 0, 0, 2, 0], ![0, 1, 0, 2, 2, 0, 4], ![0, 0, 1, 1, 3, 0, 3]]

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Matrix`. -/
theorem example39Matrix_def :
    example39Matrix =
      Matrix.of ![![1, 0, 0, 0, 0, 2, 0], ![0, 1, 0, 2, 2, 0, 4], ![0, 0, 1, 1, 3, 0, 3]] := rfl

/-- The rows of `example39Matrix` are linearly independent over `ZMod 5`. -/
theorem linearIndependent_row_example39Matrix :
    LinearIndependent (ZMod 5) example39Matrix.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg ⟨i.1, by omega⟩
  fin_cases i <;> simpa [example39Matrix, Matrix.row, Fin.sum_univ_three] using h

/-- The $[7, 3, 2]$ self-orthogonal linear code over $\mathbb{F}_5$ from Example 3.9. -/
@[expose]
def example39Code : TauCeti.LinearCode (ZMod 5) (Fin 7) := example39Matrix.generatedBy

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Code`. -/
theorem example39Code_def : example39Code = example39Matrix.generatedBy := rfl

/-- The unit `2 ∈ (ZMod 5)ˣ` with inverse `3`. -/
@[expose]
def unitTwoZMod5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Definitional unfolding of `Papers.arxiv_2306_00285.unitTwoZMod5`. -/
theorem unitTwoZMod5_def : unitTwoZMod5 = ⟨2, 3, by decide, by decide⟩ := rfl

/-- The unit scaling vector $a_0 = (2, 2, 2, 1, 1, 1, 1) \in (\mathbb{F}_5^\times)^7$. -/
@[expose]
def example39Units0 : Fin 7 → (ZMod 5)ˣ :=
  ![unitTwoZMod5, unitTwoZMod5, unitTwoZMod5, 1, 1, 1, 1]

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Units0`. -/
theorem example39Units0_def :
    example39Units0 = ![unitTwoZMod5, unitTwoZMod5, unitTwoZMod5, 1, 1, 1, 1] := rfl

/-- The unit scaling vector $a_1 = (2, 2, 1, 1, 1, 1, 1) \in (\mathbb{F}_5^\times)^7$. -/
@[expose]
def example39Units1 : Fin 7 → (ZMod 5)ˣ := ![unitTwoZMod5, unitTwoZMod5, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Units1`. -/
theorem example39Units1_def :
    example39Units1 = ![unitTwoZMod5, unitTwoZMod5, 1, 1, 1, 1, 1] := rfl

/-- The unit scaling vector $a_2 = (2, 1, 1, 1, 1, 1, 1) \in (\mathbb{F}_5^\times)^7$. -/
@[expose]
def example39Units2 : Fin 7 → (ZMod 5)ˣ := ![unitTwoZMod5, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Units2`. -/
theorem example39Units2_def : example39Units2 = ![unitTwoZMod5, 1, 1, 1, 1, 1, 1] := rfl

/-- The unit scaling vector $a_3 = (1, 1, 1, 1, 1, 1, 1) \in (\mathbb{F}_5^\times)^7$. -/
@[expose]
def example39Units3 : Fin 7 → (ZMod 5)ˣ := ![1, 1, 1, 1, 1, 1, 1]

/-- Definitional unfolding of `Papers.arxiv_2306_00285.example39Units3`. -/
theorem example39Units3_def : example39Units3 = ![1, 1, 1, 1, 1, 1, 1] := rfl

/-- The code `example39Code` has dimension `3`. -/
@[simp]
theorem finrank_example39Code : Module.finrank (ZMod 5) example39Code = 3 := by
  rw [example39Code_def, Matrix.finrank_generatedBy,
    linearIndependent_row_example39Matrix.rank_matrix, Fintype.card_fin]

/-- The code `example39Code` is self-orthogonal. -/
theorem isSelfOrthogonal_example39Code : example39Code.IsSelfOrthogonal := by
  rw [example39Code_def, Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero]
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The code `example39Code` has hull dimension `3`. -/
@[simp]
theorem hullDim_example39Code : example39Code.hullDim = 3 := by
  rw [isSelfOrthogonal_example39Code.hullDim_eq_finrank, finrank_example39Code]

/-- The code `example39Code` has minimum Hamming distance `2`. -/
@[simp]
theorem hammingMinDist_example39Code :
    (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist = 2 := by
  have hne : example39Code ≠ ⊥ := fun h0 ↦ by
    have hdim := finrank_example39Code; rw [h0, finrank_bot] at hdim; omega
  apply le_antisymm
  · have hmem : example39Matrix.row 0 ∈ example39Code := example39Matrix.row_mem_generatedBy 0
    have hne0 : example39Matrix.row 0 ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    exact (Set.hammingMinDist_le_hammingNorm example39Code.zero_mem hmem hne0).trans_eq
      (by decide : hammingNorm (example39Matrix.row 0) = 2)
  · exact two_le_hammingMinDist_of_isSelfOrthogonal hne isSelfOrthogonal_example39Code

private theorem hullDim_example39Code_unitDiagScale_of_diag
    (u : Fin 7 → (ZMod 5)ˣ) (d : Fin 3 → ZMod 5)
    (hgram : (example39Matrix * Matrix.diagonal fun i ↦ (u i : ZMod 5)) *
      (example39Matrix * Matrix.diagonal fun i ↦ (u i : ZMod 5))ᵀ = Matrix.diagonal d := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_seven]
      fin_cases i <;> fin_cases j <;> decide) :
    (example39Code.unitDiagScale u).hullDim = 3 - (Matrix.diagonal d).rank := by
  have hli := (Matrix.linearIndependent_row_mul_diagonal_units_iff
    example39Matrix u).mpr linearIndependent_row_example39Matrix
  have hsum := Matrix.rank_mul_transpose_add_hullDim_generatedBy hli
  rw [Matrix.generatedBy_mul_diagonal_units, ← example39Code_def, hgram, Fintype.card_fin] at hsum
  omega

/-- Scaling `example39Code` by `example39Units0 = (2,2,2,1,1,1,1)` yields hull dimension `0`. -/
@[simp]
theorem hullDim_example39Code_unitDiagScale_units0 :
    (example39Code.unitDiagScale example39Units0).hullDim = 0 := by
  rw [hullDim_example39Code_unitDiagScale_of_diag example39Units0 ![3, 3, 3], Matrix.rank_diagonal]
  decide

/-- In Example 3.9, `example39Code.unitDiagScale example39Units0` is an LCD code. -/
theorem isLCD_example39Code_unitDiagScale_units0 :
    (example39Code.unitDiagScale example39Units0).IsLCD :=
  (Submodule.isLCD_iff_hullDim_eq_zero _).mpr hullDim_example39Code_unitDiagScale_units0

/-- Scaling `example39Code` by `example39Units1 = (2,2,1,1,1,1,1)` yields hull dimension `1`. -/
@[simp]
theorem hullDim_example39Code_unitDiagScale_units1 :
    (example39Code.unitDiagScale example39Units1).hullDim = 1 := by
  rw [hullDim_example39Code_unitDiagScale_of_diag example39Units1 ![3, 3, 0], Matrix.rank_diagonal]
  decide

/-- Scaling `example39Code` by `example39Units2 = (2,1,1,1,1,1,1)` yields hull dimension `2`. -/
@[simp]
theorem hullDim_example39Code_unitDiagScale_units2 :
    (example39Code.unitDiagScale example39Units2).hullDim = 2 := by
  rw [hullDim_example39Code_unitDiagScale_of_diag example39Units2 ![3, 0, 0], Matrix.rank_diagonal]
  decide

/-- Scaling `example39Code` by `example39Units3 = (1,1,1,1,1,1,1)` yields hull dimension `3`. -/
@[simp]
theorem hullDim_example39Code_unitDiagScale_units3 :
    (example39Code.unitDiagScale example39Units3).hullDim = 3 := by
  have h1 : example39Units3 = 1 := by ext i; fin_cases i <;> rfl
  rw [h1, Submodule.unitDiagScale_one, hullDim_example39Code]

/-- **Example 3.9** (`main.tex:286–296`): the four unit scalings `example39Units0`..`3` of
`example39Code` have hull dimensions `0, 1, 2, 3` respectively. -/
theorem example39_hullDim_unitDiagScale :
    (example39Code.unitDiagScale example39Units0).hullDim = 0 ∧
      (example39Code.unitDiagScale example39Units1).hullDim = 1 ∧
      (example39Code.unitDiagScale example39Units2).hullDim = 2 ∧
      (example39Code.unitDiagScale example39Units3).hullDim = 3 :=
  ⟨hullDim_example39Code_unitDiagScale_units0, hullDim_example39Code_unitDiagScale_units1,
    hullDim_example39Code_unitDiagScale_units2, hullDim_example39Code_unitDiagScale_units3⟩

/-- Combined non-vacuity witness over `ZMod 5` instantiating Lemma 3.1, Lemma 3.2, Theorem 3.3,
Corollary 3.4, Proposition 3.7, and Corollary 3.8 jointly on `example39Code`. -/
theorem arbitraryHull_nonvacuity_witness :
    Module.finrank (ZMod 5) example39Code = 3 ∧ example39Code.IsSelfOrthogonal ∧
    example39Code.hullDim = 3 ∧ (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist = 2 ∧
    (∃ P : Matrix (Fin 3) (Fin 4) (ZMod 5),
      let C' := TauCeti.reindex example39Code (finSumFinEquiv (m := 3) (n := 4))
      let u := Sum.elim (Function.update (1 : Fin 3 → (ZMod 5)ˣ) 0 unitTwoZMod5) 1
      C'.IsGeneratorMatrix (Matrix.fromCols 1 P) ∧ C'.hullDim - 1 ≤ (C'.unitDiagScale u).hullDim ∧
        C'.hullDim ≤ (C'.unitDiagScale u).hullDim + 1 ∧
        (C'.unitDiagScale u).hullDim ≤ C'.hullDim + 1) ∧
    (let v := Function.update (1 : Fin 7 → (ZMod 5)ˣ) 0 unitTwoZMod5;
      example39Code.hullDim - 1 ≤ (example39Code.unitDiagScale v).hullDim ∧
        example39Code.hullDim ≤ (example39Code.unitDiagScale v).hullDim + 1 ∧
        (example39Code.unitDiagScale v).hullDim ≤ example39Code.hullDim + 1) ∧
    (∃ a : Fin 7 → (ZMod 5)ˣ, (example39Code.unitDiagScale a).hullDim = example39Code.hullDim - 1) ∧
    (∀ j ≤ example39Code.hullDim, ∃ a : Fin 7 → (ZMod 5)ˣ,
      (example39Code.unitDiagScale a).hullDim = j ∧
      Module.finrank (ZMod 5) (example39Code.unitDiagScale a) =
        Module.finrank (ZMod 5) example39Code ∧
      ((example39Code.unitDiagScale a : Set (Fin 7 → ZMod 5))).hammingMinDist =
        (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist) ∧
    (∀ j ≤ Module.finrank (ZMod 5) example39Code,
      ∃ C' : TauCeti.LinearCode (ZMod 5) (Fin 7),
        TauCeti.IsMonomialEquivalent example39Code C' ∧ C'.hullDim = j ∧
        Module.finrank (ZMod 5) C' = Module.finrank (ZMod 5) example39Code ∧
        (C' : Set (Fin 7 → ZMod 5)).hammingMinDist =
          (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist) ∧
    (∃ S : Submodule (ZMod 5) ((Fin 7 → ZMod 5) × (Fin 7 → ZMod 5)),
      TauCeti.eaqeccLogicalDim S =
        Module.finrank (ZMod 5) example39Code - example39Code.hullDim ∧
      TauCeti.eaqeccEbits S =
        Fintype.card (Fin 7) - Module.finrank (ZMod 5) example39Code - example39Code.hullDim ∧
      TauCeti.eaqeccMinDist S = (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist ∧
      (TauCeti.IsMDS example39Code → TauCeti.IsEAQECCMDS S)) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ example39Code.hullDim →
      ∃ S : Submodule (ZMod 5) ((Fin 7 → ZMod 5) × (Fin 7 → ZMod 5)),
        TauCeti.eaqeccLogicalDim S = Module.finrank (ZMod 5) example39Code - l ∧
        TauCeti.eaqeccEbits S =
          Fintype.card (Fin 7) - Module.finrank (ZMod 5) example39Code - l ∧
        TauCeti.eaqeccMinDist S = (example39Code : Set (Fin 7 → ZMod 5)).hammingMinDist ∧
        (TauCeti.IsMDS example39Code → TauCeti.IsEAQECCMDS S)) := by
  have hF : 3 < Fintype.card (ZMod 5) := by decide
  let P : Matrix (Fin 3) (Fin 4) (ZMod 5) := ![![0, 0, 2, 0], ![2, 2, 0, 4], ![1, 3, 0, 3]]
  have hsub : example39Matrix.submatrix id (finSumFinEquiv (m := 3) (n := 4)) =
      Matrix.fromCols 1 P := by ext i (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  have hG_sys : (TauCeti.reindex example39Code (finSumFinEquiv (m := 3) (n := 4))).IsGeneratorMatrix
      (Matrix.fromCols 1 P) := by
    rw [TauCeti.reindex_def, example39Code_def, ← Matrix.generatedBy_submatrix_equiv, hsub]
    exact Matrix.isGeneratorMatrix_generatedBy _
  exact ⟨finrank_example39Code, isSelfOrthogonal_example39Code, hullDim_example39Code,
    hammingMinDist_example39Code,
    ⟨P, hG_sys, hullDim_unitDiagScale_one_fromCols_bounds hG_sys 0 unitTwoZMod5⟩,
    hullDim_unitDiagScale_update_one_bounds example39Code 0 unitTwoZMod5,
    exists_unitDiagScale_hullDim_eq_sub_one hF (by rw [hullDim_example39Code]; decide),
    fun j hj ↦ exists_unitDiagScale_hullDim_eq hF example39Code hj,
    fun j hj ↦ exists_isMonomialEquivalent_hullDim_eq_of_isSelfOrthogonal
      hF isSelfOrthogonal_example39Code hj,
    exists_eaqecc_of_linearCode example39Code,
    fun l hl1 hl ↦ exists_eaqecc_of_one_le_le_hullDim hF example39Code hl1 hl⟩

end Example39

end Papers.arxiv_2306_00285

end
