module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Michal Klein, Giovanni
   Palla, Marco Cuturi, "Unbalanced Low-rank Optimal Transport Solvers", arXiv:2305.19727 (v1),
   https://arxiv.org/abs/2305.19727v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NonnegRank
public import Papers.arxiv_2305_19727.Carriers

/-!
# Low-Rank Coupling Factorizations and Nonnegative Matrix Rank

This module defines the factored coupling `Q diag(1 / g) Rᵀ`, the low-rank factor sets `Π_r`
and `Π_r⁺`, and the nonnegative rank bound `HasNonnegRankLe` (bridging to `Matrix.nonnegRank`),
together with marginal identities and the equivalence
`rk₊(P) ≤ r ↔ ∃ (Q, R, g) ∈ Π_r, P = Q D(1/g) Rᵀ` from Section 3.1 (`sections/contrib.tex`) of
*Unbalanced Low-rank Optimal Transport Solvers* (`arXiv:2305.19727v1`).

## Source correspondence

- `sections/background.tex`:
  - Factored coupling $Q \mathrm{Diag}(1 / g) R^{\top}$ (line 22): `factoredCoupling`.
- `sections/contrib.tex`:
  - Nonnegative rank $\mathrm{rk}_+(P) \le r$ and factor set $\Pi_r$ (lines 10–25):
    `HasNonnegRankLe`, `lowRankFactorSet`, `posLowRankFactorSet`, `rowSum_factoredCoupling`,
    `colSum_factoredCoupling`, `matMass_factoredCoupling`,
    `hasNonnegRankLe_iff_exists_mem_lowRankFactorSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2305_19727

/-! ### 1. Factored Couplings, Low-Rank Factor Sets, and Nonnegative Rank -/

section FactoredMatrix

variable {ι κ ρ : Type*} [Fintype ρ]

/-- The low-rank factored coupling matrix `P = Q diag(1 / g) Rᵀ` with `(i, j)`-entry
`∑ l, Q i l * (g l)⁻¹ * R j l`. -/
def factoredCoupling (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ ∑ l, Q i l * (g l)⁻¹ * R j l

theorem factoredCoupling_def (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    factoredCoupling Q R g = Matrix.of fun i j ↦ ∑ l, Q i l * (g l)⁻¹ * R j l := (rfl)

@[simp, grind =]
theorem factoredCoupling_apply (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ)
    (i : ι) (j : κ) :
    factoredCoupling Q R g i j = ∑ l, Q i l * (g l)⁻¹ * R j l := (rfl)

/-- Matrix-product representation `factoredCoupling Q R g = Q * diagonal (g⁻¹) * Rᵀ`. -/
theorem factoredCoupling_eq_mul_diagonal_transpose [DecidableEq ρ]
    (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ) :
    factoredCoupling Q R g = Q * Matrix.diagonal (fun l ↦ (g l)⁻¹) * Rᵀ := by
  ext i j
  rw [factoredCoupling_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal]
  rfl

/-- Nonnegativity of `factoredCoupling Q R g` when `Q, R, g` are nonnegative. -/
theorem isNonnegMat_factoredCoupling {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hQ : IsNonnegMat Q) (hR : IsNonnegMat R) (hg : IsNonnegVec g) :
    IsNonnegMat (factoredCoupling Q R g) :=
  isNonnegMat_iff.mpr fun i j ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (isNonnegMat_iff.mp hQ i l) (inv_nonneg.mpr (isNonnegVec_iff.mp hg l)))
      (isNonnegMat_iff.mp hR j l)

/-- Strict positivity of `factoredCoupling Q R g` when `Q, R, g` are strictly positive and `ρ` is
nonempty. -/
theorem isPosMat_factoredCoupling [Nonempty ρ] {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hQ : IsPosMat Q) (hR : IsPosMat R) (hg : IsPosVec g) :
    IsPosMat (factoredCoupling Q R g) :=
  isPosMat_iff.mpr fun i j ↦ Finset.sum_pos (fun l _ ↦
    mul_pos (mul_pos (isPosMat_iff.mp hQ i l) (inv_pos.mpr (isPosVec_iff.mp hg l)))
      (isPosMat_iff.mp hR j l)) Finset.univ_nonempty

end FactoredMatrix

section LowRankFactorSet

/-- The set `Π_r = {(Q, R, g) ∈ ℝ₊^{n × r} × ℝ₊^{m × r} × ℝ₊^r | Qᵀ 1_n = Rᵀ 1_m = g}`
of unbalanced low-rank coupling factorizations. -/
def lowRankFactorSet (ι κ ρ : Type*) [Fintype ι] [Fintype κ] :
    Set (Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :=
  {ζ | IsNonnegMat ζ.1 ∧ IsNonnegMat ζ.2.1 ∧ IsNonnegVec ζ.2.2 ∧
    ζ.1.colSum = ζ.2.2 ∧ ζ.2.1.colSum = ζ.2.2}

theorem lowRankFactorSet_def (ι κ ρ : Type*) [Fintype ι] [Fintype κ] :
    lowRankFactorSet ι κ ρ =
      {ζ | IsNonnegMat ζ.1 ∧ IsNonnegMat ζ.2.1 ∧ IsNonnegVec ζ.2.2 ∧
        ζ.1.colSum = ζ.2.2 ∧ ζ.2.1.colSum = ζ.2.2} := (rfl)

@[simp, grind =]
theorem mem_lowRankFactorSet_iff {ι κ ρ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ} :
    (Q, R, g) ∈ lowRankFactorSet ι κ ρ ↔
      IsNonnegMat Q ∧ IsNonnegMat R ∧ IsNonnegVec g ∧ Q.colSum = g ∧ R.colSum = g := Iff.rfl

/-- The strictly positive subset `Π_r⁺` of `Π_r` where `Q > 0`, `R > 0`, and `g > 0`. -/
def posLowRankFactorSet (ι κ ρ : Type*) [Fintype ι] [Fintype κ] :
    Set (Matrix ι ρ ℝ × Matrix κ ρ ℝ × (ρ → ℝ)) :=
  {ζ | (ζ.1, ζ.2.1, ζ.2.2) ∈ lowRankFactorSet ι κ ρ ∧
    IsPosMat ζ.1 ∧ IsPosMat ζ.2.1 ∧ IsPosVec ζ.2.2}

theorem posLowRankFactorSet_def (ι κ ρ : Type*) [Fintype ι] [Fintype κ] :
    posLowRankFactorSet ι κ ρ =
      {ζ | (ζ.1, ζ.2.1, ζ.2.2) ∈ lowRankFactorSet ι κ ρ ∧
        IsPosMat ζ.1 ∧ IsPosMat ζ.2.1 ∧ IsPosVec ζ.2.2} := (rfl)

@[simp, grind =]
theorem mem_posLowRankFactorSet_iff {ι κ ρ : Type*} [Fintype ι] [Fintype κ]
    {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ} :
    (Q, R, g) ∈ posLowRankFactorSet ι κ ρ ↔
      (Q, R, g) ∈ lowRankFactorSet ι κ ρ ∧ IsPosMat Q ∧ IsPosMat R ∧ IsPosVec g := Iff.rfl

end LowRankFactorSet

section NonnegRank

variable {ι κ : Type*} [Finite κ]

/-- Nonnegative rank bound `rk₊(P) ≤ |ρ|` defined directly via the canonical `PaperLib`
carrier `Matrix.nonnegRank`. -/
def HasNonnegRankLe (ρ : Type*) [Fintype ρ] (P : Matrix ι κ ℝ) : Prop :=
  IsNonnegMat P ∧ (P.map Real.toNNReal).nonnegRank ≤ Fintype.card ρ

theorem hasNonnegRankLe_def (ρ : Type*) [Fintype ρ] (P : Matrix ι κ ℝ) :
    HasNonnegRankLe ρ P =
      (IsNonnegMat P ∧ (P.map Real.toNNReal).nonnegRank ≤ Fintype.card ρ) := (rfl)

/-- Every matrix with `rk₊(P) ≤ r` has nonnegative entries. -/
theorem HasNonnegRankLe.isNonnegMat {ρ : Type*} [Fintype ρ] {P : Matrix ι κ ℝ}
    (hP : HasNonnegRankLe ρ P) : IsNonnegMat P := hP.1

/-- Equivalence between `HasNonnegRankLe ρ P` (canonical `Matrix.nonnegRank`) and existence of
entrywise-nonnegative real factors `U ∈ ℝ₊^{n × r}, V ∈ ℝ₊^{m × r}` with `P = U Vᵀ`. -/
theorem hasNonnegRankLe_iff_exists_real_factorization {ρ : Type*} [Fintype ρ]
    (P : Matrix ι κ ℝ) :
    HasNonnegRankLe ρ P ↔
      ∃ (U : Matrix ι ρ ℝ) (V : Matrix κ ρ ℝ),
        IsNonnegMat U ∧ IsNonnegMat V ∧ P = Matrix.of fun i j ↦ ∑ l, U i l * V j l := by
  let e : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  constructor
  · rintro ⟨hP0, hrank⟩
    obtain ⟨B, C, hB, hC, hBC⟩ :=
      (Matrix.nonnegRank_map_toNNReal_le_iff_exists_real_factorization
        (isNonnegMat_iff.mp hP0) (Fintype.card ρ)).mp hrank
    refine ⟨Matrix.of fun i l ↦ B (e l) i, Matrix.of fun j l ↦ C (e l) j,
      isNonnegMat_iff.mpr fun i l ↦ hB (e l) i,
      isNonnegMat_iff.mpr fun j l ↦ hC (e l) j, ?_⟩
    ext i j
    rw [Matrix.of_apply, ← hBC, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact (e.sum_comp fun k ↦ B k i * C k j).symm
  · rintro ⟨U, V, hU, hV, rfl⟩
    have hP0 : IsNonnegMat (Matrix.of fun i j ↦ ∑ l, U i l * V j l) :=
      isNonnegMat_iff.mpr fun i j ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (isNonnegMat_iff.mp hU i l) (isNonnegMat_iff.mp hV j l)
    refine ⟨hP0, ?_⟩
    rw [Matrix.nonnegRank_map_toNNReal_le_iff_exists_real_factorization (isNonnegMat_iff.mp hP0)]
    refine ⟨Matrix.of fun k i ↦ U i (e.symm k), Matrix.of fun k j ↦ V j (e.symm k),
      fun k i ↦ isNonnegMat_iff.mp hU i (e.symm k),
      fun k j ↦ isNonnegMat_iff.mp hV j (e.symm k), ?_⟩
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact e.symm.sum_comp fun l ↦ U i l * V j l

end NonnegRank

/-! ### 2. Marginal Identities and Nonnegative Rank Characterization via `Π_r` -/

section LowRankFactorizationIdentities

/-- If a nonnegative matrix `M` has column sum `0` at column `l`, then every entry `M i l = 0`. -/
theorem entry_eq_zero_of_colSum_eq_zero {α β : Type*} [Fintype α] {M : Matrix α β ℝ}
    (hM : IsNonnegMat M) {l : β} (hl : M.colSum l = 0) (i : α) : M i l = 0 := by
  have hsum : ∑ i', M i' l = 0 := by simpa [Matrix.colSum_apply] using hl
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ isNonnegMat_iff.mp hM i' l).mp hsum i
    (Finset.mem_univ i)

variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- For `(Q, R, g) ∈ Π_r`, the row sum of `Q diag(1 / g) Rᵀ` equals `Q 1_r`. -/
theorem rowSum_factoredCoupling {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    (factoredCoupling Q R g).rowSum = Q.rowSum := by
  rcases hζ with ⟨hQ, _, _, hcolQ, hcolR⟩
  funext i
  simp only [Matrix.rowSum_apply, factoredCoupling_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum]
  have hRl : ∑ j, R j l = g l := by
    have := congr_fun hcolR l
    simpa [Matrix.colSum_apply] using this
  rw [hRl]
  by_cases hgl : g l = 0
  · have hQil : Q i l = 0 :=
      entry_eq_zero_of_colSum_eq_zero hQ (by simpa [hgl] using congr_fun hcolQ l) i
    simp [hQil]
  · rw [mul_assoc, inv_mul_cancel₀ hgl, mul_one]

/-- For `(Q, R, g) ∈ Π_r`, the column sum of `Q diag(1 / g) Rᵀ` equals `R 1_r`. -/
theorem colSum_factoredCoupling {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    (factoredCoupling Q R g).colSum = R.rowSum := by
  rcases hζ with ⟨_, hR, _, hcolQ, hcolR⟩
  funext j
  simp only [Matrix.colSum_apply, Matrix.rowSum_apply, factoredCoupling_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsum : (∑ i, Q i l * (g l)⁻¹ * R j l) = (∑ i, Q i l) * (g l)⁻¹ * R j l := by
    simp_rw [← Finset.sum_mul]
  rw [hsum]
  have hQl : ∑ i, Q i l = g l := by
    have := congr_fun hcolQ l
    simpa [Matrix.colSum_apply] using this
  rw [hQl]
  by_cases hgl : g l = 0
  · have hRjl : R j l = 0 :=
      entry_eq_zero_of_colSum_eq_zero hR (by simpa [hgl] using congr_fun hcolR l) j
    simp [hRjl]
  · rw [mul_inv_cancel₀ hgl, one_mul]

/-- For `(Q, R, g) ∈ Π_r`, the total mass of `P = Q diag(1 / g) Rᵀ` equals `|g|`. -/
theorem matMass_factoredCoupling {Q : Matrix ι ρ ℝ} {R : Matrix κ ρ ℝ} {g : ρ → ℝ}
    (hζ : (Q, R, g) ∈ lowRankFactorSet ι κ ρ) :
    matMass (factoredCoupling Q R g) = vecMass g := by
  rw [matMass_eq_vecMass_rowSum, rowSum_factoredCoupling hζ, ← matMass_eq_vecMass_rowSum,
    matMass_eq_vecMass_colSum, hζ.2.2.2.1]

/-- **Characterization of Non-Negative Rank via `Π_r`**:
A matrix `P` satisfies `rk₊(P) ≤ r` if and only if `P = Q diag(1 / g) Rᵀ` for some
`(Q, R, g) ∈ Π_r`. -/
theorem hasNonnegRankLe_iff_exists_mem_lowRankFactorSet (P : Matrix ι κ ℝ) :
    HasNonnegRankLe ρ P ↔
      ∃ (Q : Matrix ι ρ ℝ) (R : Matrix κ ρ ℝ) (g : ρ → ℝ),
        (Q, R, g) ∈ lowRankFactorSet ι κ ρ ∧ P = factoredCoupling Q R g := by
  rw [hasNonnegRankLe_iff_exists_real_factorization]
  constructor
  · rintro ⟨U, V, hU, hV, rfl⟩
    let α : ρ → ℝ := U.colSum
    let β : ρ → ℝ := V.colSum
    let Q : Matrix ι ρ ℝ := Matrix.of fun i l ↦ U i l * β l
    let R : Matrix κ ρ ℝ := Matrix.of fun j l ↦ V j l * α l
    let g : ρ → ℝ := fun l ↦ α l * β l
    have hα : IsNonnegVec α := isNonnegVec_colSum hU
    have hβ : IsNonnegVec β := isNonnegVec_colSum hV
    refine ⟨Q, R, g, mem_lowRankFactorSet_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact isNonnegMat_iff.mpr fun i l ↦
        mul_nonneg (isNonnegMat_iff.mp hU i l) (isNonnegVec_iff.mp hβ l)
    · exact isNonnegMat_iff.mpr fun j l ↦
        mul_nonneg (isNonnegMat_iff.mp hV j l) (isNonnegVec_iff.mp hα l)
    · exact isNonnegVec_iff.mpr fun l ↦
        mul_nonneg (isNonnegVec_iff.mp hα l) (isNonnegVec_iff.mp hβ l)
    · funext l
      simp only [Matrix.colSum_apply, Q, Matrix.of_apply, ← Finset.sum_mul]
      simp only [α, Matrix.colSum_apply, g]
    · funext l
      simp only [Matrix.colSum_apply, R, Matrix.of_apply, ← Finset.sum_mul]
      simp only [g, β, Matrix.colSum_apply]
      exact mul_comm _ _
    · ext i j
      simp only [Matrix.of_apply, factoredCoupling_apply, Q, R, g]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hαl : α l = 0
      · have hUil : U i l = 0 := entry_eq_zero_of_colSum_eq_zero hU hαl i
        simp [hUil]
      · by_cases hβl : β l = 0
        · have hVjl : V j l = 0 := entry_eq_zero_of_colSum_eq_zero hV hβl j
          simp [hVjl]
        · have hgl : α l * β l ≠ 0 := mul_ne_zero hαl hβl
          calc
            U i l * V j l = (U i l * β l) * (V j l * α l) * (α l * β l)⁻¹ := by
              rw [show (U i l * β l) * (V j l * α l) = (U i l * V j l) * (α l * β l) by ring,
                mul_inv_cancel_right₀ hgl]
            _ = U i l * β l * (α l * β l)⁻¹ * (V j l * α l) := by ring
  · rintro ⟨Q, R, g, hζ, rfl⟩
    rcases mem_lowRankFactorSet_iff.mp hζ with ⟨hQ, hR, hg, _, _⟩
    refine ⟨Matrix.of fun i l ↦ Q i l * (g l)⁻¹, R, ?_, hR, ?_⟩
    · exact isNonnegMat_iff.mpr fun i l ↦
        mul_nonneg (isNonnegMat_iff.mp hQ i l) (inv_nonneg.mpr (isNonnegVec_iff.mp hg l))
    · ext i j; simp [factoredCoupling_apply]

end LowRankFactorizationIdentities

end Papers.arxiv_2305_19727
