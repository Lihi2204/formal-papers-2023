module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2307_07900.Defs

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Block Determinant Factorization, Laplace Expansion, and Average Tile Weight

This module formalizes in Lean under standard Lean axioms Section 4 of Joseph Doolittle and Alex
McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Block structure and determinant of fragment matrices**: shuffling the columns of a fragment
   matrix $S_\sigma(M)$ by `twoPartPerm rfl σ` yields the block-diagonal matrix
   $\mathrm{diag}(C_\sigma(M), \overline{C}_{\widehat{\sigma}}(M))$, giving compatible block
   projection formulas for $S_\sigma(M)\mathbf{x}$ and $S_\sigma(M)^{-1}\mathbf{w}$ together with
   $\det(S_\sigma(M)) = \det(C_\sigma(M)) \cdot \det(\overline{C}_{\widehat{\sigma}}(M)) \cdot
   \mathrm{sgn}(\sigma, \widehat{\sigma})$.
2. **Multiple-row Laplace expansion**: negating the bottom `k` rows of `M` and expanding along the
   initial `r` rows establishes
   $(-1)^k \det(M) = \sum_\sigma \det(S_\sigma(M)) =
   \sum_\sigma \det(C_\sigma(M)) \det(\overline{C}_{\widehat{\sigma}}(M))
   \mathrm{sgn}(\sigma, \widehat{\sigma})$.
3. **Lebesgue measure and fundamental-domain folding**: measurability and exact Lebesgue volume
   $\mathrm{vol}(\Pi(N)) = |\det(N)|$ of half-open parallelepipeds under column genericity, plus
   lattice folding of indicator set integrals over $\Pi(M)$ onto $\mathbb{R}^d$.
4. **Integral and average value of the signed tile count**: integrating $f(\mathbf{x})$ over the
   fundamental half-open parallelepiped $\Pi(M)$ yields $(-1)^k \det(M)$, so the average weight of
   $f$ on $\Pi(M)$ for invertible $M$ equals $(-1)^k \mathrm{sgn}(\det(M))$.

## Main declarations

* `Papers.arxiv_2307_07900.fragmentMatrix_submatrix_twoPartPerm`,
  `det_fragmentMatrix`, `isUnit_det_fragmentMatrix_iff`,
  `topSubmatrix_mulVec_fragmentMatrix_inv_mulVec`,
  `botSubmatrix_mulVec_fragmentMatrix_inv_mulVec`,
  `fragmentMatrix_inv_mulVec_orderEmbOfFin_top`,
  `fragmentMatrix_inv_mulVec_orderEmbOfFin_bot`
* `Papers.arxiv_2307_07900.neg_one_pow_mul_det_eq_sum_topSubmatrix_mul_botSubmatrix`,
  `neg_one_pow_mul_det_eq_sum_det_fragmentMatrix`
* `Papers.arxiv_2307_07900.measurableSet_halfOpenCoordBox`,
  `measurableSet_halfOpenParallelepiped`, `volume_halfOpenParallelepiped`,
  `setIntegral_supportInd_halfOpenParallelepiped`,
  `tsum_setIntegral_supportInd_add_mulVec_intVec`,
  `tsum_setIntegral_supportInd_tile`
* `Papers.arxiv_2307_07900.setIntegral_signedTileCount_halfOpenParallelepiped`,
  `average_signedTileCount_halfOpenParallelepiped`

## Source correspondence

* Section 4:
  - `\label{lem:SandC}` -> `fragmentMatrix_submatrix_twoPartPerm`, `det_fragmentMatrix`,
    `isUnit_det_fragmentMatrix_iff`
  - `\label{lem:laplace}` -> `neg_one_pow_mul_det_eq_sum_det_fragmentMatrix`,
    `neg_one_pow_mul_det_eq_sum_topSubmatrix_mul_botSubmatrix`
  - `\label{thm:integralf}` -> `volume_halfOpenParallelepiped`,
    `tsum_setIntegral_supportInd_add_mulVec_intVec`, `tsum_setIntegral_supportInd_tile`,
    `setIntegral_signedTileCount_halfOpenParallelepiped`
  - `\label{cor:avgvalue}` -> `setIntegral_supportInd_halfOpenParallelepiped`,
    `average_signedTileCount_halfOpenParallelepiped`
* Section 5.5 (`\label{lem:restrictedLambda}` block-inverse bridge) ->
  `topSubmatrix_mulVec_fragmentMatrix_inv_mulVec`,
  `botSubmatrix_mulVec_fragmentMatrix_inv_mulVec`,
  `fragmentMatrix_inv_mulVec_orderEmbOfFin_top`,
  `fragmentMatrix_inv_mulVec_orderEmbOfFin_bot`
-/

@[expose] public section

open Function Matrix MeasureTheory

namespace Papers.arxiv_2307_07900

/-! ### 1. Block Structure and Determinant of Fragment Matrices -/

section FragmentBlock
variable {r k : ℕ}

/-- Permuting the columns of $S_\sigma(M)$ by `twoPartPerm rfl σ` and splitting `Fin (r + k)` via
`finSumFinEquiv` yields the block-diagonal matrix $\mathrm{diag}(C_\sigma(M),
\overline{C}_{\widehat{\sigma}}(M))$. -/
theorem fragmentMatrix_submatrix_twoPartPerm (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    (fragmentMatrix M σ).submatrix finSumFinEquiv
        (finSumFinEquiv.trans (twoPartPerm rfl σ)) =
      Matrix.fromBlocks (topSubmatrix M σ) 0 0 (botSubmatrix M (complFragment σ)) := by
  ext row col
  rcases row with row | row <;> rcases col with col | col
  · have hcol : twoPartPerm rfl σ (Fin.castAdd k col) = σ.val.orderEmbOfFin σ.prop col := by
      simpa using twoPartPerm_cast_castAdd (h := (rfl : r + k = r + k)) σ col
    have hmem : σ.val.orderEmbOfFin σ.prop col ∈ σ.val := Finset.orderEmbOfFin_mem σ.val σ.prop col
    simp [Matrix.submatrix_apply, hcol, hmem]
  · have hcol : twoPartPerm rfl σ (Fin.natAdd r col) =
        σ.valᶜ.orderEmbOfFin (complFragment σ).prop col := by
      simpa using twoPartPerm_cast_natAdd (h := (rfl : r + k = r + k)) σ col
    have hnot : σ.valᶜ.orderEmbOfFin (complFragment σ).prop col ∉ σ.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem σ.valᶜ (complFragment σ).prop col)
    simp [Matrix.submatrix_apply, hcol, hnot]
  · have hcol : twoPartPerm rfl σ (Fin.castAdd k col) = σ.val.orderEmbOfFin σ.prop col := by
      simpa using twoPartPerm_cast_castAdd (h := (rfl : r + k = r + k)) σ col
    have hmem : σ.val.orderEmbOfFin σ.prop col ∈ σ.val := Finset.orderEmbOfFin_mem σ.val σ.prop col
    simp [Matrix.submatrix_apply, hcol, hmem]
  · have hcol : twoPartPerm rfl σ (Fin.natAdd r col) =
        σ.valᶜ.orderEmbOfFin (complFragment σ).prop col := by
      simpa using twoPartPerm_cast_natAdd (h := (rfl : r + k = r + k)) σ col
    have hnot : σ.valᶜ.orderEmbOfFin (complFragment σ).prop col ∉ σ.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem σ.valᶜ (complFragment σ).prop col)
    simp [Matrix.submatrix_apply, hcol, hnot]

private theorem projFirst_fragmentMatrix_mulVec (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (x : Fin (r + k) → ℝ) :
    projFirst (fragmentMatrix M σ *ᵥ x) =
      topSubmatrix M σ *ᵥ fun a ↦ x (σ.val.orderEmbOfFin σ.prop a) := by
  ext row
  have hperm := Equiv.sum_comp (twoPartPerm (h := (rfl : r + k = r + k)) σ)
    fun col ↦ fragmentMatrix M σ (Fin.castAdd k row) col * x col
  simp only [projFirst_apply, Matrix.mulVec, dotProduct]
  rw [← hperm, ← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hleft : ∀ a : Fin r,
      fragmentMatrix M σ (Fin.castAdd k row) (twoPartPerm rfl σ (Fin.castAdd k a)) *
          x (twoPartPerm rfl σ (Fin.castAdd k a)) =
        topSubmatrix M σ row a * x (σ.val.orderEmbOfFin σ.prop a) := fun a ↦ by
    have ha : twoPartPerm rfl σ (Fin.castAdd k a) = σ.val.orderEmbOfFin σ.prop a := by
      simpa using twoPartPerm_cast_castAdd (h := (rfl : r + k = r + k)) σ a
    have hmem : σ.val.orderEmbOfFin σ.prop a ∈ σ.val := Finset.orderEmbOfFin_mem σ.val σ.prop a
    simp [ha, hmem]
  have hright : ∀ b : Fin k,
      fragmentMatrix M σ (Fin.castAdd k row) (twoPartPerm rfl σ (Fin.natAdd r b)) *
          x (twoPartPerm rfl σ (Fin.natAdd r b)) = 0 := fun b ↦ by
    have hb : twoPartPerm rfl σ (Fin.natAdd r b) =
        σ.valᶜ.orderEmbOfFin (complFragment σ).prop b := by
      simpa using twoPartPerm_cast_natAdd (h := (rfl : r + k = r + k)) σ b
    have hnot : σ.valᶜ.orderEmbOfFin (complFragment σ).prop b ∉ σ.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem σ.valᶜ (complFragment σ).prop b)
    simp [hb, hnot]
  simp_rw [hleft, hright]; simp

private theorem projLast_fragmentMatrix_mulVec (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) (x : Fin (r + k) → ℝ) :
    projLast (fragmentMatrix M σ *ᵥ x) =
      botSubmatrix M (complFragment σ) *ᵥ
        fun b ↦ x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) := by
  ext row
  have hperm := Equiv.sum_comp (twoPartPerm (h := (rfl : r + k = r + k)) σ)
    fun col ↦ fragmentMatrix M σ (Fin.natAdd r row) col * x col
  simp only [projLast_apply, Matrix.mulVec, dotProduct]
  rw [← hperm, ← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hleft : ∀ a : Fin r,
      fragmentMatrix M σ (Fin.natAdd r row) (twoPartPerm rfl σ (Fin.castAdd k a)) *
          x (twoPartPerm rfl σ (Fin.castAdd k a)) = 0 := fun a ↦ by
    have ha : twoPartPerm rfl σ (Fin.castAdd k a) = σ.val.orderEmbOfFin σ.prop a := by
      simpa using twoPartPerm_cast_castAdd (h := (rfl : r + k = r + k)) σ a
    have hmem : σ.val.orderEmbOfFin σ.prop a ∈ σ.val := Finset.orderEmbOfFin_mem σ.val σ.prop a
    simp [ha, hmem]
  have hright : ∀ b : Fin k,
      fragmentMatrix M σ (Fin.natAdd r row) (twoPartPerm rfl σ (Fin.natAdd r b)) *
          x (twoPartPerm rfl σ (Fin.natAdd r b)) =
        botSubmatrix M (complFragment σ) row b *
          x ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) := fun b ↦ by
    have hb : twoPartPerm rfl σ (Fin.natAdd r b) =
        σ.valᶜ.orderEmbOfFin (complFragment σ).prop b := by
      simpa using twoPartPerm_cast_natAdd (h := (rfl : r + k = r + k)) σ b
    have hnot : σ.valᶜ.orderEmbOfFin (complFragment σ).prop b ∉ σ.val :=
      Finset.mem_compl.mp (Finset.orderEmbOfFin_mem σ.valᶜ (complFragment σ).prop b)
    simp [hb, hnot]
  simp_rw [hleft, hright]; simp

/-- Determinant factorization of a fragment matrix:
$\det(S_\sigma(M)) = \det(C_\sigma(M)) \cdot \det(\overline{C}_{\widehat{\sigma}}(M)) \cdot
\mathrm{sgn}(\sigma, \widehat{\sigma})$. -/
theorem det_fragmentMatrix (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    (fragmentMatrix M σ).det =
      (topSubmatrix M σ).det * (botSubmatrix M (complFragment σ)).det *
        ((Set.powersetCard.sign σ : ℤ) : ℝ) := by
  have hblock := congrArg Matrix.det (fragmentMatrix_submatrix_twoPartPerm M σ)
  rw [Matrix.det_fromBlocks_zero₂₁] at hblock
  have hsub :
      ((fragmentMatrix M σ).submatrix finSumFinEquiv
          (finSumFinEquiv.trans (twoPartPerm rfl σ))).det =
        ((Set.powersetCard.sign σ : ℤ) : ℝ) * (fragmentMatrix M σ).det := by
    have heq :
        (fragmentMatrix M σ).submatrix finSumFinEquiv
            (finSumFinEquiv.trans (twoPartPerm rfl σ)) =
          ((fragmentMatrix M σ).submatrix id (twoPartPerm rfl σ)).submatrix
            finSumFinEquiv finSumFinEquiv := by
      ext i j; rfl
    rw [heq, Matrix.det_submatrix_equiv_self finSumFinEquiv, Matrix.det_permute', sign_twoPartPerm]
  rw [hsub] at hblock
  have hsq :
      ((Set.powersetCard.sign σ : ℤ) : ℝ) * ((Set.powersetCard.sign σ : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc (fragmentMatrix M σ).det
      = (((Set.powersetCard.sign σ : ℤ) : ℝ) * (fragmentMatrix M σ).det) *
          ((Set.powersetCard.sign σ : ℤ) : ℝ) := by
        rw [mul_right_comm, hsq, one_mul]
    _ = (topSubmatrix M σ).det * (botSubmatrix M (complFragment σ)).det *
          ((Set.powersetCard.sign σ : ℤ) : ℝ) := by
        rw [hblock]

/-- A fragment matrix $S_\sigma(M)$ is invertible if and only if both $C_\sigma(M)$ and
$\overline{C}_{\widehat{\sigma}}(M)$ are invertible. -/
theorem isUnit_det_fragmentMatrix_iff (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    IsUnit (fragmentMatrix M σ).det ↔
      IsUnit (topSubmatrix M σ).det ∧ IsUnit (botSubmatrix M (complFragment σ)).det := by
  have hsign : IsUnit (((Set.powersetCard.sign σ : ℤ) : ℝ)) :=
    (Set.powersetCard.sign σ).isUnit.map (Int.castRingHom ℝ)
  rw [det_fragmentMatrix, IsUnit.mul_iff, IsUnit.mul_iff, and_iff_left hsign]

private theorem mulVec_nonsing_inv_apply {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec_apply {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

/-- When $S_\sigma(M)$ is invertible, restricting $S_\sigma(M)^{-1}\mathbf{w}$ to $\sigma$ solves
$C_\sigma(M)\bm{\lambda}^\sigma_\sigma = \mathbf{w}'$. -/
theorem topSubmatrix_mulVec_fragmentMatrix_inv_mulVec
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hS : IsUnit (fragmentMatrix M σ).det) (w : Fin (r + k) → ℝ) :
    topSubmatrix M σ *ᵥ
        (fun a ↦ ((fragmentMatrix M σ)⁻¹ *ᵥ w) (σ.val.orderEmbOfFin σ.prop a)) =
      wFirst w := by
  rw [← projFirst_fragmentMatrix_mulVec, mulVec_nonsing_inv_apply (fragmentMatrix M σ) w hS,
    wFirst_def]

/-- When $S_\sigma(M)$ is invertible, restricting $S_\sigma(M)^{-1}\mathbf{w}$ to
$\widehat{\sigma}$ solves $\overline{C}_{\widehat{\sigma}}(M)\bm{\lambda}^\sigma_{\widehat{\sigma}}
= \mathbf{w}''$. -/
theorem botSubmatrix_mulVec_fragmentMatrix_inv_mulVec
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hS : IsUnit (fragmentMatrix M σ).det) (w : Fin (r + k) → ℝ) :
    botSubmatrix M (complFragment σ) *ᵥ
        (fun b ↦ ((fragmentMatrix M σ)⁻¹ *ᵥ w)
          ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b)) =
      wLast w := by
  rw [← projLast_fragmentMatrix_mulVec, mulVec_nonsing_inv_apply (fragmentMatrix M σ) w hS,
    wLast_def]

/-- Explicit coordinates of $S_\sigma(M)^{-1}\mathbf{w}$ on $\sigma$ in terms of
$C_\sigma(M)^{-1}\mathbf{w}'$. -/
theorem fragmentMatrix_inv_mulVec_orderEmbOfFin_top
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hS : IsUnit (fragmentMatrix M σ).det) (w : Fin (r + k) → ℝ) (a : Fin r) :
    ((fragmentMatrix M σ)⁻¹ *ᵥ w) (σ.val.orderEmbOfFin σ.prop a) =
      ((topSubmatrix M σ)⁻¹ *ᵥ wFirst w) a := by
  have htop : IsUnit (topSubmatrix M σ).det := ((isUnit_det_fragmentMatrix_iff M σ).mp hS).1
  have heq := congrArg ((topSubmatrix M σ)⁻¹ *ᵥ ·)
    (topSubmatrix_mulVec_fragmentMatrix_inv_mulVec hS w)
  rw [nonsing_inv_mulVec_apply _ _ htop] at heq
  exact congrFun heq a

/-- Explicit coordinates of $S_\sigma(M)^{-1}\mathbf{w}$ on $\widehat{\sigma}$ in terms of
$\overline{C}_{\widehat{\sigma}}(M)^{-1}\mathbf{w}''$. -/
theorem fragmentMatrix_inv_mulVec_orderEmbOfFin_bot
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {σ : Set.powersetCard (Fin (r + k)) r}
    (hS : IsUnit (fragmentMatrix M σ).det) (w : Fin (r + k) → ℝ) (b : Fin k) :
    ((fragmentMatrix M σ)⁻¹ *ᵥ w)
        ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) =
      ((botSubmatrix M (complFragment σ))⁻¹ *ᵥ wLast w) b := by
  have hbot : IsUnit (botSubmatrix M (complFragment σ)).det :=
    ((isUnit_det_fragmentMatrix_iff M σ).mp hS).2
  have heq := congrArg ((botSubmatrix M (complFragment σ))⁻¹ *ᵥ ·)
    (botSubmatrix_mulVec_fragmentMatrix_inv_mulVec hS w)
  rw [nonsing_inv_mulVec_apply _ _ hbot] at heq
  exact congrFun heq b

end FragmentBlock

/-! ### 2. Multiple-Row Laplace Expansion -/

/-- Multiple-row Laplace expansion of $(-1)^k \det(M)$ into complementary top and negated-bottom
minors weighted by the shuffle sign $\mathrm{sgn}(\sigma, \widehat{\sigma})$. -/
theorem neg_one_pow_mul_det_eq_sum_topSubmatrix_mul_botSubmatrix {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) :
    (-1 : ℝ) ^ k * M.det =
      ∑ σ : Set.powersetCard (Fin (r + k)) r,
        (topSubmatrix M σ).det * (botSubmatrix M (complFragment σ)).det *
          ((Set.powersetCard.sign σ : ℤ) : ℝ) := by
  let dVec : Fin (r + k) → ℝ := Fin.addCases (fun _ : Fin r ↦ (1 : ℝ)) (fun _ : Fin k ↦ (-1 : ℝ))
  let A : Matrix (Fin (r + k)) (Fin (r + k)) ℝ := Matrix.diagonal dVec * M
  have hAdet : A.det = (-1 : ℝ) ^ k * M.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, ← finSumFinEquiv.prod_comp]
    simp [dVec, Fintype.prod_sum_type]
  let H : Finset (Fin (r + k)) := Finset.univ.map ⟨Fin.castAdd k, Fin.castAdd_injective r k⟩
  have hH : H.card = r := by simp [H]
  have hinit : ∀ i : Fin (r + k), i ∈ H ↔ i.val < r := fun i ↦ by
    simp only [H, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    refine ⟨?_, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
    rintro ⟨a, rfl⟩; exact a.isLt
  have hH_emb : ∀ a : Fin r, H.orderEmbOfFin hH a = Fin.castAdd k a := fun a ↦ by
    have huniq :
        OrderEmbedding.ofStrictMono (Fin.castAdd k) (fun x y hxy ↦ hxy) = H.orderEmbOfFin hH :=
      Finset.orderEmbOfFin_unique' hH fun a' ↦
        Finset.mem_map.mpr ⟨a', Finset.mem_univ a', rfl⟩
    exact (congrFun (congrArg DFunLike.coe huniq) a).symm
  have hHc_card : Hᶜ.card = k := by rw [Finset.card_compl, Fintype.card_fin, hH]; omega
  have hHc_emb : ∀ b : Fin k, Hᶜ.orderEmbOfFin hHc_card b = Fin.natAdd r b := fun b ↦ by
    have hmono : StrictMono (Fin.natAdd r : Fin k → Fin (r + k)) :=
      fun x y hxy ↦ Nat.add_lt_add_left hxy r
    have huniq : OrderEmbedding.ofStrictMono (Fin.natAdd r) hmono = Hᶜ.orderEmbOfFin hHc_card :=
      Finset.orderEmbOfFin_unique' hHc_card fun b' ↦ by
        rw [Finset.mem_compl, hinit]
        change ¬ (Fin.natAdd r b').val < r
        rw [Fin.val_natAdd]; omega
    exact (congrFun (congrArg DFunLike.coe huniq) b).symm
  rw [← hAdet, Matrix.det_eq_rowMinorSum_of_forall_mem_iff_lt A H hH hinit, Matrix.rowMinorSum_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htop_eq :
      A.submatrix (H.orderEmbOfFin hH) (σ.val.orderEmbOfFin σ.prop) = topSubmatrix M σ := by
    ext row col
    simp [A, dVec, hH_emb, Matrix.diagonal_mul]
  let e : Fin k ≃ Fin (r + k - r) := finCongr (by omega)
  have hbot_eq :
      (A.submatrix
          (Hᶜ.orderEmbOfFin (k := r + k - r) (by rw [Finset.card_compl, Fintype.card_fin, hH]))
          (σ.valᶜ.orderEmbOfFin (k := r + k - r)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq σ]))).det =
        (botSubmatrix M (complFragment σ)).det := by
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext row col
    simp only [Matrix.submatrix_apply]
    have hrow :
        Hᶜ.orderEmbOfFin (k := r + k - r)
            (by rw [Finset.card_compl, Fintype.card_fin, hH]) (e row) = Fin.natAdd r row := by
      rw [← hHc_emb row]
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [e])
    have hcol :
        σ.valᶜ.orderEmbOfFin (k := r + k - r)
            (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq σ]) (e col) =
          (complFragment σ).val.orderEmbOfFin (complFragment σ).prop col :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr (by simp [e])
    rw [hrow, hcol]
    simp [A, dVec, Matrix.diagonal_mul]
  rw [htop_eq, hbot_eq, Units.smul_def, zsmul_eq_mul, mul_comm]

/-- Multiple-row Laplace expansion expressing $(-1)^k \det(M)$ as the sum of fragment determinants
$\sum_\sigma \det(S_\sigma(M))$. -/
theorem neg_one_pow_mul_det_eq_sum_det_fragmentMatrix {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) :
    (-1 : ℝ) ^ k * M.det = ∑ σ : Set.powersetCard (Fin (r + k)) r, (fragmentMatrix M σ).det := by
  rw [neg_one_pow_mul_det_eq_sum_topSubmatrix_mul_botSubmatrix]
  exact Finset.sum_congr rfl fun σ _ ↦ (det_fragmentMatrix M σ).symm

/-! ### 3. Lebesgue Measure of Half-Open Parallelepipeds and Fundamental-Domain Folding -/

/-- For every `c : Fin d → ℝ`, the half-open unit coordinate box `halfOpenCoordBox c` is Borel
measurable. -/
theorem measurableSet_halfOpenCoordBox {d : ℕ} (c : Fin d → ℝ) :
    MeasurableSet (halfOpenCoordBox c) := by
  have heq :
      halfOpenCoordBox c =
        Set.univ.pi fun i : Fin d ↦
          {t : ℝ | (c i < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i → 0 ≤ t ∧ t < 1)} := by
    ext x; simp [halfOpenCoordBox_def]
  rw [heq]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  rcases lt_trichotomy (c i) 0 with hneg | hzero | hpos
  · have hset :
        {t : ℝ | (c i < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i → 0 ≤ t ∧ t < 1)} = Set.Ioc 0 1 := by
      ext t; simp [hneg, not_lt_of_gt hneg, Set.mem_Ioc]
    rw [hset]; exact measurableSet_Ioc
  · have hset :
        {t : ℝ | (c i < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i → 0 ≤ t ∧ t < 1)} = Set.univ := by
      ext t; simp [hzero]
    rw [hset]; exact MeasurableSet.univ
  · have hset :
        {t : ℝ | (c i < 0 → 0 < t ∧ t ≤ 1) ∧ (0 < c i → 0 ≤ t ∧ t < 1)} = Set.Ico 0 1 := by
      ext t; simp [hpos, not_lt_of_gt hpos, Set.mem_Ico]
    rw [hset]; exact measurableSet_Ico

private theorem volume_halfOpenCoordBox {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, c i ≠ 0) :
    (volume : Measure (Fin d → ℝ)) (halfOpenCoordBox c) = 1 := by
  have heq :
      halfOpenCoordBox c =
        Set.univ.pi fun i : Fin d ↦ if c i < 0 then Set.Ioc (0 : ℝ) 1 else Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_halfOpenCoordBox_iff, Set.mem_pi, Set.mem_univ, forall_const]
    refine forall_congr' fun i ↦ ?_
    rcases lt_or_gt_of_ne (hc i) with hneg | hpos
    · simp [hneg, not_lt_of_gt hneg, Set.mem_Ioc]
    · simp [hpos, not_lt_of_gt hpos, Set.mem_Ico]
  rw [heq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  split_ifs <;> simp [Real.volume_Ioc, Real.volume_Ico]

/-- When `w` is column-generic for `N`, the half-open parallelepiped $\Pi(N)$ is measurable. -/
theorem measurableSet_halfOpenParallelepiped {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) :
    MeasurableSet (halfOpenParallelepiped N w) := by
  by_cases hN : IsUnit N.det
  · rw [halfOpenParallelepiped_eq_of_isUnit_det hw hN]
    have hpre :
        (N *ᵥ ·) '' halfOpenCoordBox (N⁻¹ *ᵥ w) =
          (fun p : Fin d → ℝ ↦ N⁻¹ *ᵥ p) ⁻¹' halfOpenCoordBox (N⁻¹ *ᵥ w) := by
      ext p
      simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨?_, fun hp ↦ ⟨N⁻¹ *ᵥ p, hp, mulVec_nonsing_inv_apply N p hN⟩⟩
      rintro ⟨x, hx, rfl⟩
      rwa [nonsing_inv_mulVec_apply N x hN]
    rw [hpre]
    exact (measurableSet_halfOpenCoordBox _).preimage
      (LinearMap.continuous_of_finiteDimensional (N⁻¹).mulVecLin).measurable
  · have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hN <| by
      have : IsEmpty (Fin d) := by rw [hd0]; infer_instance
      simp
    rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hd hw hN]
    exact MeasurableSet.empty

/-- When `w` is column-generic for `N`, the Lebesgue measure of $\Pi(N)$ equals $|\det(N)|$. -/
theorem volume_halfOpenParallelepiped {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) :
    (volume : Measure (Fin d → ℝ)) (halfOpenParallelepiped N w) = ENNReal.ofReal |N.det| := by
  by_cases hN : IsUnit N.det
  · have hc : ∀ i : Fin d, (N⁻¹ *ᵥ w) i ≠ 0 :=
      (isColGeneric_iff_inv_mulVec_ne_zero N hN w).mp hw
    rw [halfOpenParallelepiped_eq_of_isUnit_det hw hN]
    change (volume : Measure (Fin d → ℝ)) (N.toLin' '' halfOpenCoordBox (N⁻¹ *ᵥ w)) = _
    rw [(volume : Measure (Fin d → ℝ)).addHaar_image_linearMap N.toLin' _, LinearMap.det_toLin',
      volume_halfOpenCoordBox hc, mul_one]
  · have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ hN <| by
      have : IsEmpty (Fin d) := by rw [hd0]; infer_instance
      simp
    have hdet0 : N.det = 0 := by by_contra hne; exact hN (Ne.isUnit hne)
    rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hd hw hN, measure_empty, hdet0, abs_zero,
      ENNReal.ofReal_zero]

@[simp] private theorem cast_supportInd_eq_indicator {α : Type*} (S : Set α) (x : α) :
    (supportInd S x : ℝ) = S.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ S <;> simp [hx]

private theorem setIntegral_supportInd_eq_volume_toReal {d : ℕ} (K : Set (Fin d → ℝ))
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    (∫ x in K, (supportInd S x : ℝ)) =
      ((volume : Measure (Fin d → ℝ)) (K ∩ S)).toReal := by
  simp_rw [cast_supportInd_eq_indicator]
  rw [setIntegral_indicator hS, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]

/-- Set integral of the indicator of $\Pi(N)$ over $\Pi(N)$ equals $|\det(N)|$ under column
genericity. -/
theorem setIntegral_supportInd_halfOpenParallelepiped {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hw : IsColGeneric N w) :
    (∫ x in halfOpenParallelepiped N w, (supportInd (halfOpenParallelepiped N w) x : ℝ)) =
      |N.det| := by
  rw [setIntegral_supportInd_eq_volume_toReal _ (measurableSet_halfOpenParallelepiped hw),
    Set.inter_self, volume_halfOpenParallelepiped hw, ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem measurableSet_image_add_right {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (v : Fin d → ℝ) :
    MeasurableSet ((· + v) '' S) := by
  have hpre : (· + v) '' S = (fun y : Fin d → ℝ ↦ y - v) ⁻¹' S := by
    ext y; simp [sub_eq_add_neg]
  rw [hpre]
  exact hS.preimage (continuous_id.sub continuous_const).measurable

private theorem preimage_add_right_image_inter {d : ℕ} (B P : Set (Fin d → ℝ))
    (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℤ) :
    (fun x : Fin d → ℝ ↦ x + M *ᵥ intVec z) ⁻¹' (((· + M *ᵥ intVec z) '' B) ∩ P) =
      B ∩ ((· + M *ᵥ intVec (-z)) '' P) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, intVec_neg, Matrix.mulVec_neg]
  refine ⟨fun ⟨⟨b, hb, hbx⟩, hp⟩ ↦ ⟨add_right_cancel hbx ▸ hb, ⟨x + M *ᵥ intVec z, hp, by abel⟩⟩,
    fun ⟨hb, ⟨p, hp, hpx⟩⟩ ↦ ⟨⟨x, hb, rfl⟩, ?_⟩⟩
  have hx : x + M *ᵥ intVec z = p := by
    calc x + M *ᵥ intVec z = (p + -(M *ᵥ intVec z)) + M *ᵥ intVec z := by rw [hpx]
      _ = p := by abel
  rwa [hx]

/-- **Fundamental-domain folding**: for an invertible matrix `M`, a column-generic direction `w`,
and any bounded measurable set `B`, summing the set integrals of $\mathbbm{1}_{B + M\mathbf{z}}$
over $\Pi(M)$ across all $\mathbf{z} \in \mathbb{Z}^d$ recovers $\mathrm{vol}(B)$. -/
theorem tsum_setIntegral_supportInd_add_mulVec_intVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hM : IsUnit M.det) (hw : IsColGeneric M w) {B : Set (Fin d → ℝ)}
    (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    (∑' z : Fin d → ℤ,
      ∫ x in halfOpenParallelepiped M w, (supportInd ((· + M *ᵥ intVec z) '' B) x : ℝ)) =
      ((volume : Measure (Fin d → ℝ)) B).toReal := by
  let P : Set (Fin d → ℝ) := halfOpenParallelepiped M w
  have hPm : MeasurableSet P := measurableSet_halfOpenParallelepiped hw
  have hterm : ∀ z : Fin d → ℤ,
      (∫ x in P, (supportInd ((· + M *ᵥ intVec z) '' B) x : ℝ)) =
        ((volume : Measure (Fin d → ℝ)) (B ∩ ((· + M *ᵥ intVec (-z)) '' P))).toReal := fun z ↦ by
    rw [setIntegral_supportInd_eq_volume_toReal P (measurableSet_image_add_right hBm _),
      Set.inter_comm, ← measure_preimage_add_right volume (M *ᵥ intVec z),
      preimage_add_right_image_inter]
  change (∑' z : Fin d → ℤ,
    ∫ x in P, (supportInd ((· + M *ᵥ intVec z) '' B) x : ℝ)) = _
  simp_rw [hterm]
  have hneg_tsum :
      (∑' z : Fin d → ℤ,
          ((volume : Measure (Fin d → ℝ)) (B ∩ ((· + M *ᵥ intVec (-z)) '' P))).toReal) =
        ∑' z : Fin d → ℤ,
          ((volume : Measure (Fin d → ℝ)) (B ∩ ((· + M *ᵥ intVec z) '' P))).toReal :=
    Equiv.tsum_eq (Equiv.neg (Fin d → ℤ)) fun z ↦
      ((volume : Measure (Fin d → ℝ)) (B ∩ ((· + M *ᵥ intVec z) '' P))).toReal
  rw [hneg_tsum]
  have hB_fin : (volume : Measure (Fin d → ℝ)) B < ⊤ := hBb.measure_lt_top
  have hne_top : ∀ z : Fin d → ℤ,
      (volume : Measure (Fin d → ℝ)) (B ∩ ((· + M *ᵥ intVec z) '' P)) ≠ ⊤ := fun z ↦
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hB_fin)
  rw [← ENNReal.tsum_toReal_eq hne_top]
  congr 1
  have hdisj : Pairwise (Disjoint on fun z : Fin d → ℤ ↦ B ∩ ((· + M *ᵥ intVec z) '' P)) :=
    fun z₁ z₂ hne ↦
      ((pairwise_disjoint_halfOpenParallelepiped_add hM hw hne).inter_left' B).inter_right' B
  have hmeas : ∀ z : Fin d → ℤ, MeasurableSet (B ∩ ((· + M *ᵥ intVec z) '' P)) := fun z ↦
    hBm.inter (measurableSet_image_add_right hPm _)
  rw [← MeasureTheory.measure_iUnion hdisj hmeas, ← Set.inter_iUnion,
    iUnion_halfOpenParallelepiped_add_eq_univ hM hw, Set.inter_univ]

/-- Specialization of fundamental-domain folding to fragment tiles
$\mathcal{T}(\mathbf{z}, \sigma) = \Pi(S_\sigma(M)) + M\mathbf{z}$. -/
theorem tsum_setIntegral_supportInd_tile {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    (∑' z : Fin (r + k) → ℤ,
      ∫ x in halfOpenParallelepiped M w, (supportInd (tile M w z σ) x : ℝ)) =
      |(fragmentMatrix M σ).det| := by
  simp_rw [tile_def]
  rw [tsum_setIntegral_supportInd_add_mulVec_intVec hM hw.matrix
    (measurableSet_halfOpenParallelepiped (hw.fragmentMatrix σ))
    (isBounded_halfOpenParallelepiped (fragmentMatrix M σ) w),
    volume_halfOpenParallelepiped (hw.fragmentMatrix σ), ENNReal.toReal_ofReal (abs_nonneg _)]

/-! ### 4. Integral and Average Value of the Signed Tile Count -/

private theorem integrableOn_supportInd_tile {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    IntegrableOn (fun x ↦ (supportInd (tile M w z σ) x : ℝ))
      (halfOpenParallelepiped M w) volume := by
  simp_rw [cast_supportInd_eq_indicator]
  have hfin : (volume : Measure (Fin (r + k) → ℝ)) (halfOpenParallelepiped M w) ≠ ⊤ :=
    ne_of_lt (isBounded_halfOpenParallelepiped M w).measure_lt_top
  exact (integrableOn_const (hs := hfin) (C := (1 : ℝ))).indicator
    (measurableSet_image_add_right (measurableSet_halfOpenParallelepiped (hw.fragmentMatrix σ)) _)

/-- Integrating the signed tile count $f(\mathbf{x})$ over $\Pi(M)$ yields $(-1)^k \det(M)$ for
every generic direction `w`. -/
theorem setIntegral_signedTileCount_halfOpenParallelepiped {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) :
    (∫ x in halfOpenParallelepiped M w, (signedTileCount M w x : ℝ)) = (-1 : ℝ) ^ k * M.det := by
  classical
  by_cases hM : IsUnit M.det
  · let P : Set (Fin (r + k) → ℝ) := halfOpenParallelepiped M w
    have hPm : MeasurableSet P := measurableSet_halfOpenParallelepiped hw.matrix
    have hPb : Bornology.IsBounded P := isBounded_halfOpenParallelepiped M w
    let hfinZ := fun σ : Set.powersetCard (Fin (r + k)) r ↦
      finite_intVec_translates_inter_of_isBounded hM
        (isBounded_halfOpenParallelepiped (fragmentMatrix M σ) w) hPb
    let Zfin : Finset (Fin (r + k) → ℤ) :=
      Finset.univ.biUnion fun σ : Set.powersetCard (Fin (r + k)) r ↦ (hfinZ σ).toFinset
    have hZfin : ∀ (σ : Set.powersetCard (Fin (r + k)) r) (z : Fin (r + k) → ℤ),
        z ∉ Zfin → tile M w z σ ∩ P = ∅ := fun σ z hz ↦ by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      apply hz
      exact Finset.mem_biUnion.mpr
        ⟨σ, Finset.mem_univ σ, (hfinZ σ).mem_toFinset.mpr ⟨x, hx⟩⟩
    let Spos : Finset (PosTileIndex M) := Zfin ×ˢ Finset.univ
    let Sneg : Finset (NegTileIndex M) := Zfin ×ˢ Finset.univ
    have hcongr : Set.EqOn (fun x ↦ (signedTileCount M w x : ℝ))
        (fun x ↦ (∑ idx ∈ Spos, (supportInd (posTile M w idx) x : ℝ)) -
          (∑ idx ∈ Sneg, (supportInd (negTile M w idx) x : ℝ))) P := fun x hxP ↦ by
      have hpos : ∀ idx ∉ Spos, x ∉ posTile M w idx := fun idx hnot hx ↦ by
        have hz : idx.1 ∉ Zfin := fun hz ↦ hnot (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)
        exact Set.eq_empty_iff_forall_notMem.mp (hZfin idx.2.val idx.1 hz) x ⟨hx, hxP⟩
      have hneg : ∀ idx ∉ Sneg, x ∉ negTile M w idx := fun idx hnot hx ↦ by
        have hz : idx.1 ∉ Zfin := fun hz ↦ hnot (Finset.mem_product.mpr ⟨hz, Finset.mem_univ _⟩)
        exact Set.eq_empty_iff_forall_notMem.mp (hZfin idx.2.val idx.1 hz) x ⟨hx, hxP⟩
      dsimp only
      rw [signedTileCount_eq_finset_sum w x Spos Sneg hpos hneg]
      push_cast; rfl
    change (∫ x in P, (signedTileCount M w x : ℝ)) = _
    rw [setIntegral_congr_fun hPm hcongr]
    have hint_pos : IntegrableOn
        (fun x ↦ ∑ idx ∈ Spos, (supportInd (posTile M w idx) x : ℝ)) P volume :=
      integrable_finsetSum Spos fun idx _ ↦ integrableOn_supportInd_tile hw idx.1 idx.2.val
    have hint_neg : IntegrableOn
        (fun x ↦ ∑ idx ∈ Sneg, (supportInd (negTile M w idx) x : ℝ)) P volume :=
      integrable_finsetSum Sneg fun idx _ ↦ integrableOn_supportInd_tile hw idx.1 idx.2.val
    rw [integral_sub hint_pos hint_neg,
      integral_finsetSum Spos (f := fun idx x ↦ (supportInd (posTile M w idx) x : ℝ))
        (fun idx _ ↦ integrableOn_supportInd_tile hw idx.1 idx.2.val),
      integral_finsetSum Sneg (f := fun idx x ↦ (supportInd (negTile M w idx) x : ℝ))
        (fun idx _ ↦ integrableOn_supportInd_tile hw idx.1 idx.2.val)]
    have hzero_out : ∀ (σ : Set.powersetCard (Fin (r + k)) r) (z : Fin (r + k) → ℤ),
        z ∉ Zfin → (∫ x in P, (supportInd (tile M w z σ) x : ℝ)) = 0 := fun σ z hz ↦ by
      have hm : MeasurableSet (tile M w z σ) :=
        measurableSet_image_add_right
          (measurableSet_halfOpenParallelepiped (hw.fragmentMatrix σ)) _
      rw [setIntegral_supportInd_eq_volume_toReal P hm,
        Set.inter_comm, hZfin σ z hz, measure_empty, ENNReal.toReal_zero]
    have hsum_z : ∀ σ : Set.powersetCard (Fin (r + k)) r,
        (∑ z ∈ Zfin, ∫ x in P, (supportInd (tile M w z σ) x : ℝ)) =
          |(fragmentMatrix M σ).det| := fun σ ↦ by
      rw [← tsum_setIntegral_supportInd_tile hM hw σ]
      exact (tsum_eq_sum (hzero_out σ)).symm
    have hpos_eval :
        (∑ idx ∈ Spos, ∫ x in P, (supportInd (posTile M w idx) x : ℝ)) =
          ∑ σ ∈ Finset.univ.filter (fun σ : Set.powersetCard (Fin (r + k)) r ↦
            0 < (fragmentMatrix M σ).det), (fragmentMatrix M σ).det := by
      dsimp only [Spos, posTile_def]
      rw [Finset.sum_product_right]
      simp_rw [hsum_z]
      have hsub :
          (∑ σ : {σ : Set.powersetCard (Fin (r + k)) r // 0 < (fragmentMatrix M σ).det},
              |(fragmentMatrix M σ.val).det|) =
            ∑ σ : {σ : Set.powersetCard (Fin (r + k)) r // 0 < (fragmentMatrix M σ).det},
              (fragmentMatrix M σ.val).det :=
        Finset.sum_congr rfl fun σ _ ↦ abs_of_pos σ.prop
      rw [hsub]
      exact (Finset.sum_subtype _ (fun _ ↦ by simp)
        (fun σ ↦ (fragmentMatrix M σ).det)).symm
    have hneg_eval :
        (∑ idx ∈ Sneg, ∫ x in P, (supportInd (negTile M w idx) x : ℝ)) =
          -(∑ σ ∈ Finset.univ.filter (fun σ : Set.powersetCard (Fin (r + k)) r ↦
            (fragmentMatrix M σ).det < 0), (fragmentMatrix M σ).det) := by
      dsimp only [Sneg, negTile_def]
      rw [Finset.sum_product_right]
      simp_rw [hsum_z]
      have hsub :
          (∑ σ : {σ : Set.powersetCard (Fin (r + k)) r // (fragmentMatrix M σ).det < 0},
              |(fragmentMatrix M σ.val).det|) =
            ∑ σ : {σ : Set.powersetCard (Fin (r + k)) r // (fragmentMatrix M σ).det < 0},
              -(fragmentMatrix M σ.val).det :=
        Finset.sum_congr rfl fun σ _ ↦ abs_of_neg σ.prop
      rw [hsub, Finset.sum_neg_distrib]
      exact congrArg Neg.neg ((Finset.sum_subtype _ (fun _ ↦ by simp)
        (fun σ ↦ (fragmentMatrix M σ).det)).symm)
    rw [hpos_eval, hneg_eval, sub_neg_eq_add]
    have htotal :
        (∑ σ ∈ Finset.univ.filter (fun σ : Set.powersetCard (Fin (r + k)) r ↦
            0 < (fragmentMatrix M σ).det), (fragmentMatrix M σ).det) +
          (∑ σ ∈ Finset.univ.filter (fun σ : Set.powersetCard (Fin (r + k)) r ↦
            (fragmentMatrix M σ).det < 0), (fragmentMatrix M σ).det) =
          ∑ σ : Set.powersetCard (Fin (r + k)) r, (fragmentMatrix M σ).det := by
      have hdisj : Disjoint
          (Finset.univ.filter fun σ : Set.powersetCard (Fin (r + k)) r ↦
            0 < (fragmentMatrix M σ).det)
          (Finset.univ.filter fun σ : Set.powersetCard (Fin (r + k)) r ↦
            (fragmentMatrix M σ).det < 0) := by
        rw [Finset.disjoint_filter]
        intro σ _ hpos hneg; exact lt_asymm hpos hneg
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt] at hnot
      exact le_antisymm hnot.1 hnot.2
    rw [htotal, ← neg_one_pow_mul_det_eq_sum_det_fragmentMatrix]
  · have hrk : 0 < r + k := Nat.pos_of_ne_zero fun h0 ↦ hM <| by
      have : IsEmpty (Fin (r + k)) := by rw [h0]; infer_instance
      simp
    have hdet0 : M.det = 0 := by by_contra hne; exact hM (Ne.isUnit hne)
    rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hrk hw.matrix hM, setIntegral_empty,
      hdet0, mul_zero]

/-- For invertible `M` and generic direction `w`, the average value of $f(\mathbf{x})$ over
$\Pi(M)$ equals $(-1)^k \mathrm{sgn}(\det(M))$. -/
theorem average_signedTileCount_halfOpenParallelepiped {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w) :
    (∫ x in halfOpenParallelepiped M w, (signedTileCount M w x : ℝ)) /
      (∫ x in halfOpenParallelepiped M w, (supportInd (halfOpenParallelepiped M w) x : ℝ)) =
      (-1 : ℝ) ^ k * Real.sign M.det := by
  rw [setIntegral_signedTileCount_halfOpenParallelepiped hw,
    setIntegral_supportInd_halfOpenParallelepiped hw.matrix, mul_div_assoc]
  congr 1
  rcases lt_or_gt_of_ne hM.ne_zero with hneg | hpos
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, div_neg, div_self hM.ne_zero]
  · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_self hM.ne_zero]

end Papers.arxiv_2307_07900
